/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Invertible.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Asymmetric two-cut crossing rank, odd diagonal lower bounds, and `8 × 8` completeness

This module develops a self-contained, pure-Mathlib theory of two-cut decompositions of the
four-party crossing identity tensor `δ_{i, i'} δ_{j, j'}` on `Fin dX × Fin dY × Fin dX × Fin dY`
into `rA` terms across cut `{0, 1} | {2, 3}` plus `rB` terms across cut `{0, 3} | {1, 2}`. All
definitions and theorems below are original to this formalization:

1. **Definitions, symmetries, and exact sharpness witnesses
   (`IsAsymTwoCutSplit`, `twoCutCrossingRank`):**
   Monotonicity in `(rA, rB)` and `(dX, dY)`, ring-homomorphism pushforward, cut-swap and transpose
   symmetries (`cutSwap`, `transpose`), the trivial bound `twoCutCrossingRank R dX dY ≤ dX * dY`,
   and exact all-ring sharpness families `IsAsymTwoCutSplit R 2 (2 * k) k k` (`∀ k : ℕ`) and
   `IsAsymTwoCutSplit R 3 3 1 3` achieving `dX + dY = rA + rB + 2`.
2. **Universal all-field asymmetric rank-sum law (`add_le_rank_sum_of_isAsymTwoCutSplit`):**
   Over **every** field `K` (of arbitrary characteristic and cardinality, without `IsAlgClosed`),
   every decomposition `IsAsymTwoCutSplit K dX dY rA rB` with `1 ≤ dX` and `1 ≤ dY` satisfies
   `dX + dY ≤ rA + rB + 2`. Immediate corollaries give the off-diagonal exact minimum bound
   `min dX dY ≤ twoCutCrossingRank K dX dY` whenever `dX ≠ dY` (`min_le_twoCutCrossingRank_of_ne`,
   with `twoCutCrossingRank K 2 (2 * k) = k` holding for all `k : ℕ` and
   `5 ≤ twoCutCrossingRank K 7 4`) and the universal diagonal bound
   `q - 1 ≤ twoCutCrossingRank K q q` (`sub_one_le_twoCutCrossingRank`).
3. **All-field odd diagonal lower bound (`odd_le_twoCutCrossingRank`):**
   Pushing forward to `AlgebraicClosure K` and applying a two-step minimal-rank subspace reduction
   proves `2 * k + 1 ≤ twoCutCrossingRank K (2 * k + 1) (2 * k + 1)` for every `k : ℕ` and every
   field `K` (including `ZMod 2`), establishing `twoCutCrossingRank K 1 1 = 1`,
   `twoCutCrossingRank K 3 3 = 3`, `5 ≤ twoCutCrossingRank K 5 5`, and
   `7 ≤ twoCutCrossingRank K 7 7`.
4. **Exact all-field `8 × 8` two-cut crossing rank (`twoCutCrossingRank_eight_eight`):**
   Over **every** field `K` (including `ZMod 2`), `twoCutCrossingRank K 8 8 = 8`; paired with
   `twoCutCrossingRank K 1 1 = 1`, `twoCutCrossingRank K 2 2 = 1`, and `4 × 4` composition bounds,
   this covers all four normed-division-algebra dimensions `1, 2, 4, 8` (after Hurwitz 1898 and
   Radon 1922 for composition-of-squares dimensions; exact locator not verified offline). The lower
   bound refutes `r ≤ 7` via a bilinear-annihilator rank bound on a `20 × 21` matrix pencil combined
   with a characteristic-free nilpotent cascade (Case A) and minimal-degree `L[X]` syzygy chain
   (Case B); the upper bound combines the polarized `Spin(7)` / octonion `8 + 8` decomposition when
   `(2 : K) ≠ 0` with an explicit `ZMod 2` majority-split `8 + 8` witness when `(2 : K) = 0`.

## Architectural layer note

`IsAsymTwoCutSplit` and `twoCutCrossingRank` are defined here in
`CslibFrontier/Foundations/LinearAlgebra/Tensor/` over any `[CommSemiring R]` (`R : Type*`) with
asymmetric rank budgets `(rA, rB)` using only Mathlib and `CslibFrontier.Init`, while
`IsAsymTwoCutSplit` parallels `PartialTransposeCrossing.HasTransposeSplit`.

**Open problems:** Proving `twoCutCrossingRank K 4 4 = 4` inside this pure-Mathlib module,
determining the exact values of `twoCutCrossingRank K 5 5 ∈ {5, 6}` and `twoCutCrossingRank K 6 6`,
whether `2 * m ≤ twoCutCrossingRank K (2 * m) (2 * m)` holds for even `2 * m` (`m ≥ 3`), whether
`17 ≤ twoCutCrossingRank K 16 16` holds beyond the Hurwitz–Radon threshold `8`, and whether
`twoCutCrossingRank K q q` grows superlinearly in `q` remain open.

## Main definitions

* `Cslib.Tensor.IsAsymTwoCutSplit`
* `Cslib.Tensor.twoCutCrossingRank`

## Main results

* `Cslib.Tensor.add_le_rank_sum_of_isAsymTwoCutSplit`
* `Cslib.Tensor.min_le_twoCutCrossingRank_of_ne`
* `Cslib.Tensor.sub_one_le_twoCutCrossingRank`
* `Cslib.Tensor.exists_nonzero_span_pair_le_one`
* `Cslib.Tensor.odd_le_twoCutCrossingRank`
* `Cslib.Tensor.isAsymTwoCutSplit_zmod2_eight_eight`
* `Cslib.Tensor.isAsymTwoCutSplit_eight_eight_of_invertibleTwo`
* `Cslib.Tensor.twoCutCrossingRank_eight_eight`
-/

public section

namespace Cslib.Tensor

open Finset _root_.Matrix

/-! ### Section 1: Definitions, basic properties, symmetries, and sharpness witnesses -/

/-- Asymmetric two-cut crossing decomposition `IsAsymTwoCutSplit R dX dY rA rB`: the crossing
identity tensor `δ_{i, i'} δ_{j, j'}` over `R` decomposes into `rA` rank-one terms across cut
`{0, 1} | {2, 3}` plus `rB` rank-one terms across cut `{0, 3} | {1, 2}`. -/
@[expose] def IsAsymTwoCutSplit (R : Type*) [CommSemiring R] (dX dY rA rB : ℕ) : Prop :=
  ∃ (u v : Fin rA → Fin dX → Fin dY → R) (p q : Fin rB → Fin dX → Fin dY → R),
    ∀ (i i' : Fin dX) (j j' : Fin dY),
      (∑ α : Fin rA, u α i j * v α i' j') + (∑ β : Fin rB, p β i j' * q β i' j) =
        if i = i' ∧ j = j' then 1 else 0

/-- Minimum symmetric two-cut crossing rank `twoCutCrossingRank R dX dY`: the least `r : ℕ`
admitting an `(r, r)` two-cut decomposition `IsAsymTwoCutSplit R dX dY r r`. -/
@[expose] noncomputable def twoCutCrossingRank (R : Type*) [CommSemiring R] (dX dY : ℕ) : ℕ :=
  sInf {r : ℕ | IsAsymTwoCutSplit R dX dY r r}

/-- Zero-padding monotonicity of `IsAsymTwoCutSplit` in the rank budgets `(rA, rB)`. -/
theorem IsAsymTwoCutSplit.mono_rank {R : Type*} [CommSemiring R] {dX dY rA rB rA' rB' : ℕ}
    (h : IsAsymTwoCutSplit R dX dY rA rB) (hA : rA ≤ rA') (hB : rB ≤ rB') :
    IsAsymTwoCutSplit R dX dY rA' rB' := by
  obtain ⟨u, v, p, q, hsplit⟩ := h
  let u' (α : Fin rA') (i : Fin dX) (j : Fin dY) : R :=
    if hα : α.val < rA then u ⟨α.val, hα⟩ i j else 0
  let v' (α : Fin rA') (i : Fin dX) (j : Fin dY) : R :=
    if hα : α.val < rA then v ⟨α.val, hα⟩ i j else 0
  let p' (β : Fin rB') (i : Fin dX) (j : Fin dY) : R :=
    if hβ : β.val < rB then p ⟨β.val, hβ⟩ i j else 0
  let q' (β : Fin rB') (i : Fin dX) (j : Fin dY) : R :=
    if hβ : β.val < rB then q ⟨β.val, hβ⟩ i j else 0
  have hsum_pad : ∀ {m m' : ℕ} (hm : m ≤ m') (f g : Fin m → R),
      (∑ k : Fin m', (if hk : k.val < m then f ⟨k.val, hk⟩ else 0) *
          (if hk : k.val < m then g ⟨k.val, hk⟩ else 0)) =
        ∑ k : Fin m, f k * g k := by
    intro m m' hm f g
    let term (n : ℕ) : R := if hn : n < m then f ⟨n, hn⟩ * g ⟨n, hn⟩ else 0
    have h1 : (∑ k : Fin m', (if hk : k.val < m then f ⟨k.val, hk⟩ else 0) *
          (if hk : k.val < m then g ⟨k.val, hk⟩ else 0)) =
        ∑ k : Fin m', term k.val := by
      refine sum_congr rfl fun k _ => ?_
      dsimp only [term]
      split_ifs <;> simp
    rw [h1, Fin.sum_univ_eq_sum_range term m', ← sum_subset (range_mono hm)]
    · rw [← Fin.sum_univ_eq_sum_range term m]
      exact sum_congr rfl fun k _ => dite_eq_left k.isLt
    · intro n _ hn
      exact dite_eq_right fun hlt => hn (mem_range.mpr hlt)
  refine ⟨u', v', p', q', fun i i' j j' => ?_⟩
  rw [hsum_pad hA (fun α => u α i j) (fun α => v α i' j'),
    hsum_pad hB (fun β => p β i j') (fun β => q β i' j), hsplit]

/-- Dimension restriction of `IsAsymTwoCutSplit` to `dX' ≤ dX` and `dY' ≤ dY`. -/
theorem IsAsymTwoCutSplit.anti_dim {R : Type*} [CommSemiring R] {dX dY dX' dY' rA rB : ℕ}
    (h : IsAsymTwoCutSplit R dX dY rA rB) (hX : dX' ≤ dX) (hY : dY' ≤ dY) :
    IsAsymTwoCutSplit R dX' dY' rA rB := by
  obtain ⟨u, v, p, q, hsplit⟩ := h
  let embX (i : Fin dX') : Fin dX := ⟨i.val, i.isLt.trans_le hX⟩
  let embY (j : Fin dY') : Fin dY := ⟨j.val, j.isLt.trans_le hY⟩
  refine ⟨fun α i j => u α (embX i) (embY j),
    fun α i' j' => v α (embX i') (embY j'),
    fun β i j' => p β (embX i) (embY j'),
    fun β i' j => q β (embX i') (embY j), fun i i' j j' => ?_⟩
  rw [hsplit]
  have hiff : (embX i = embX i' ∧ embY j = embY j') ↔ (i = i' ∧ j = j') := by
    simp [embX, embY, Fin.ext_iff]
  exact if_congr hiff rfl rfl

/-- Ring-homomorphism pushforward of `IsAsymTwoCutSplit`. -/
theorem IsAsymTwoCutSplit.map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {dX dY rA rB : ℕ} (h : IsAsymTwoCutSplit R dX dY rA rB) :
    IsAsymTwoCutSplit S dX dY rA rB := by
  obtain ⟨u, v, p, q, hsplit⟩ := h
  refine ⟨fun α i j => φ (u α i j), fun α i' j' => φ (v α i' j'),
    fun β i j' => φ (p β i j'), fun β i' j => φ (q β i' j), fun i i' j j' => ?_⟩
  have hφ := congrArg φ (hsplit i i' j j')
  simp only [map_add, map_sum, map_mul, apply_ite φ, map_one, map_zero] at hφ
  exact hφ

/-- Cut-swap symmetry exchanging `rA` and `rB` (`(u, v) ↔ (p, q)`, `j ↔ j'`). -/
theorem IsAsymTwoCutSplit.cutSwap {R : Type*} [CommSemiring R] {dX dY rA rB : ℕ}
    (h : IsAsymTwoCutSplit R dX dY rA rB) :
    IsAsymTwoCutSplit R dX dY rB rA := by
  obtain ⟨u, v, p, q, hsplit⟩ := h
  refine ⟨p, q, u, v, fun i i' j j' => ?_⟩
  rw [add_comm, hsplit i i' j' j]
  exact if_congr (and_congr_right fun _ => eq_comm) rfl rfl

/-- Transpose symmetry exchanging `dX` and `dY` (`(uᵀ, vᵀ, qᵀ, pᵀ)`). -/
theorem IsAsymTwoCutSplit.transpose {R : Type*} [CommSemiring R] {dX dY rA rB : ℕ}
    (h : IsAsymTwoCutSplit R dX dY rA rB) :
    IsAsymTwoCutSplit R dY dX rA rB := by
  obtain ⟨u, v, p, q, hsplit⟩ := h
  refine ⟨fun α j i => u α i j, fun α j' i' => v α i' j',
    fun β j i' => q β i' j, fun β j' i => p β i j', fun j j' i i' => ?_⟩
  have h2 : (∑ β : Fin rB, q β i' j * p β i j') = ∑ β : Fin rB, p β i j' * q β i' j :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2, hsplit i i' j j']
  exact if_congr and_comm rfl rfl

/-- Trivial `(dX * dY, 0)` decomposition on Cut A alone over any commutative semiring `R`. -/
theorem isAsymTwoCutSplit_mul_zero (R : Type*) [CommSemiring R] (dX dY : ℕ) :
    IsAsymTwoCutSplit R dX dY (dX * dY) 0 := by
  classical
  let e : Fin dX × Fin dY ≃ Fin (dX * dY) := finProdFinEquiv
  refine ⟨fun α i j => if e (i, j) = α then 1 else 0,
    fun α i' j' => if e (i', j') = α then 1 else 0,
    Fin.elim0, Fin.elim0, fun i i' j j' => ?_⟩
  rw [Fin.sum_univ_zero, add_zero, sum_eq_single (e (i, j))]
  · simp only [↓reduceIte, one_mul, e.apply_eq_iff_eq, Prod.mk.injEq, eq_comm]
  · intro α _ hα
    dsimp only
    rw [ite_eq_right hα.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- `twoCutCrossingRank R dX dY` is achieved by a two-cut split. -/
theorem isAsymTwoCutSplit_twoCutCrossingRank (R : Type*) [CommSemiring R] (dX dY : ℕ) :
    IsAsymTwoCutSplit R dX dY (twoCutCrossingRank R dX dY) (twoCutCrossingRank R dX dY) :=
  show twoCutCrossingRank R dX dY ∈ {r : ℕ | IsAsymTwoCutSplit R dX dY r r} from
    Nat.sInf_mem ⟨dX * dY, (isAsymTwoCutSplit_mul_zero R dX dY).mono_rank le_rfl (Nat.zero_le _)⟩

/-- Threshold characterization `twoCutCrossingRank R dX dY ≤ r ↔ IsAsymTwoCutSplit R dX dY r r`. -/
theorem twoCutCrossingRank_le_iff {R : Type*} [CommSemiring R] {dX dY r : ℕ} :
    twoCutCrossingRank R dX dY ≤ r ↔ IsAsymTwoCutSplit R dX dY r r :=
  ⟨fun h => (isAsymTwoCutSplit_twoCutCrossingRank R dX dY).mono_rank h h, fun h => Nat.sInf_le h⟩

/-- Trivial upper bound `twoCutCrossingRank R dX dY ≤ dX * dY`. -/
theorem twoCutCrossingRank_le_mul (R : Type*) [CommSemiring R] (dX dY : ℕ) :
    twoCutCrossingRank R dX dY ≤ dX * dY :=
  twoCutCrossingRank_le_iff.mpr
    ((isAsymTwoCutSplit_mul_zero R dX dY).mono_rank le_rfl (Nat.zero_le _))

/-- Symmetry `twoCutCrossingRank R dX dY = twoCutCrossingRank R dY dX`. -/
theorem twoCutCrossingRank_comm (R : Type*) [CommSemiring R] (dX dY : ℕ) :
    twoCutCrossingRank R dX dY = twoCutCrossingRank R dY dX :=
  le_antisymm
    (twoCutCrossingRank_le_iff.mpr (isAsymTwoCutSplit_twoCutCrossingRank R dY dX).transpose)
    (twoCutCrossingRank_le_iff.mpr (isAsymTwoCutSplit_twoCutCrossingRank R dX dY).transpose)

/-- Dimension monotonicity of `twoCutCrossingRank`. -/
theorem twoCutCrossingRank_mono {R : Type*} [CommSemiring R] {dX₁ dY₁ dX₂ dY₂ : ℕ}
    (hX : dX₁ ≤ dX₂) (hY : dY₁ ≤ dY₂) :
    twoCutCrossingRank R dX₁ dY₁ ≤ twoCutCrossingRank R dX₂ dY₂ :=
  twoCutCrossingRank_le_iff.mpr
    ((isAsymTwoCutSplit_twoCutCrossingRank R dX₂ dY₂).anti_dim hX hY)

/-- Ring-homomorphism monotonicity of `twoCutCrossingRank`. -/
theorem twoCutCrossingRank_le_of_ringHom {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (dX dY : ℕ) :
    twoCutCrossingRank S dX dY ≤ twoCutCrossingRank R dX dY :=
  twoCutCrossingRank_le_iff.mpr ((isAsymTwoCutSplit_twoCutCrossingRank R dX dY).map φ)

private def symp2Z (a b : Fin 2) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private def id2Z (a b : Fin 2) : ℤ :=
  if a = b then 1 else 0

private theorem split_two_two_int (a a' b b' : Fin 2) :
    symp2Z a b * symp2Z a' b' + id2Z a b' * id2Z a' b =
      if a = a' ∧ b = b' then 1 else 0 := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> decide

/-- Exact sharpness family `(2, 2 * k; k, k)` over **every** commutative ring `R`: for all `k : ℕ`,
`IsAsymTwoCutSplit R 2 (2 * k) k k` holds (`dX + dY = 2 + 2 * k = k + k + 2`). -/
theorem isAsymTwoCutSplit_two_two_mul (R : Type*) [CommRing R] (k : ℕ) :
    IsAsymTwoCutSplit R 2 (2 * k) k k := by
  have h_int : IsAsymTwoCutSplit ℤ 2 (2 * k) k k := by
    refine ⟨fun α i j => if j.val / 2 = α.val then symp2Z i ⟨j.val % 2,
        Nat.mod_lt _ (by decide)⟩ else 0,
      fun α i' j' => if j'.val / 2 = α.val then symp2Z i' ⟨j'.val % 2,
          Nat.mod_lt _ (by decide)⟩ else 0,
      fun β i j' => if j'.val / 2 = β.val then id2Z i ⟨j'.val % 2, Nat.mod_lt _ (by decide)⟩ else 0,
      fun β i' j => if j.val / 2 = β.val then id2Z i' ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ else 0,
      fun i i' j j' => ?_⟩
    by_cases hdiv : j.val / 2 = j'.val / 2
    · have hj_lt : j.val / 2 < k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by have := j.isLt; omega)
      let b0 : Fin k := ⟨j.val / 2, hj_lt⟩
      have hblock : ∀ {c d : ℕ} (_ : c = b0.val) (_ : d = b0.val) (x y : ℤ),
          (∑ α : Fin k, (if c = α.val then x else 0) * (if d = α.val then y else 0)) = x * y := by
        intro c d hc hd x y
        rw [sum_eq_single b0]
        · simp [hc, hd]
        · intro α _ hα
          have hne : c ≠ α.val := fun h => hα (Fin.ext (hc.symm.trans h).symm)
          rw [ite_eq_right hne, zero_mul]
        · exact fun h => absurd (mem_univ b0) h
      have hA := hblock rfl hdiv.symm
        (symp2Z i ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
        (symp2Z i' ⟨j'.val % 2, Nat.mod_lt _ (by decide)⟩)
      have hB := hblock hdiv.symm rfl
        (id2Z i ⟨j'.val % 2, Nat.mod_lt _ (by decide)⟩)
        (id2Z i' ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
      rw [hA, hB, split_two_two_int]
      have hj_eq : (⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
          ⟨j'.val % 2, Nat.mod_lt _ (by decide)⟩ ↔ j = j' := by
        simp only [Fin.ext_iff]
        constructor
        · intro hmod
          have d1 := Nat.div_add_mod j.val 2
          have d2 := Nat.div_add_mod j'.val 2
          omega
        · intro hval; rw [hval]
      exact if_congr (and_congr_right fun _ => hj_eq) rfl rfl
    · have hA0 : (∑ α : Fin k,
          (if j.val / 2 = α.val then symp2Z i ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
          (if j'.val / 2 = α.val then symp2Z i' ⟨j'.val % 2,
              Nat.mod_lt _ (by decide)⟩ else 0)) = 0 := by
        refine sum_eq_zero fun α _ => ?_
        by_cases h1 : j.val / 2 = α.val
        · have h2 : j'.val / 2 ≠ α.val := fun h => hdiv (h1.trans h.symm)
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      have hB0 : (∑ β : Fin k,
          (if j'.val / 2 = β.val then id2Z i ⟨j'.val % 2, Nat.mod_lt _ (by decide)⟩ else 0) *
          (if j.val / 2 = β.val then id2Z i' ⟨j.val % 2,
              Nat.mod_lt _ (by decide)⟩ else 0)) = 0 := by
        refine sum_eq_zero fun β _ => ?_
        by_cases h1 : j.val / 2 = β.val
        · have h2 : j'.val / 2 ≠ β.val := fun h => hdiv (h1.trans h.symm)
          rw [ite_eq_right h2, zero_mul]
        · rw [ite_eq_right h1, mul_zero]
      have hj_ne : j ≠ j' := fun h => hdiv (by rw [h])
      rw [hA0, hB0, add_zero, ite_eq_right (fun h => hj_ne h.2)]
  exact h_int.map (Int.castRingHom R)

private def wedge3Z (α i j : Fin 3) : ℤ :=
  match α with
  | ⟨0, _⟩ => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  | ⟨1, _⟩ => if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0
  | ⟨2, _⟩ => if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0

private theorem wedge3_int_identity (i i' j j' : Fin 3) :
    (wedge3Z 0 i j * wedge3Z 0 i' j' + wedge3Z 1 i j * wedge3Z 1 i' j' +
      wedge3Z 2 i j * wedge3Z 2 i' j') +
      (if i = j' then 1 else 0) * (if i' = j then 1 else 0) =
      if i = i' ∧ j = j' then 1 else 0 := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> decide

/-- Exact asymmetric sharpness witness `(3, 3; 1, 3)` over **every** commutative ring `R`
(`dX + dY = 6 = 1 + 3 + 2`), obtained from `I₃ ⊗ I₃` plus the `3`-dimensional exterior square
`Λ²(R³)`. -/
theorem isAsymTwoCutSplit_three_three_one_three (R : Type*) [CommRing R] :
    IsAsymTwoCutSplit R 3 3 1 3 := by
  have h31 : IsAsymTwoCutSplit ℤ 3 3 3 1 := by
    refine ⟨wedge3Z, wedge3Z,
      fun _ i j' => if i = j' then 1 else 0,
      fun _ i' j => if i' = j then 1 else 0, fun i i' j j' => ?_⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_one]
    exact wedge3_int_identity i i' j j'
  exact h31.cutSwap.map (Int.castRingHom R)

/-! ### Section 2: Propagator lemma and asymmetric rank-sum law (`dX + dY ≤ rA + rB + 2`) -/

section PropagatorAndRankSum

private theorem dot_mulVec_transpose {R : Type*} [CommSemiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (x : Fin m → R) (y : Fin n → R) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (Mᵀ *ᵥ x) := by
  simp only [dotProduct, mulVec, transpose_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem eq_zero_of_forall_dotProduct_eq_zero {K : Type*} [Semiring K] {n : ℕ}
    {w : Fin n → K} (h : ∀ z : Fin n → K, z ⬝ᵥ w = 0) : w = 0 := by
  classical
  ext i
  have hi := h (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using hi

private theorem eq_of_linear_on_single {K : Type*} [CommSemiring K] {n : ℕ}
    (f g : (Fin n → K) →ₗ[K] K)
    (h : ∀ i : Fin n, f (Pi.single i 1) = g (Pi.single i 1)) (v : Fin n → K) :
    f v = g v := by
  classical
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, map_smul, h i]

/-- Bilinear form identity derived from a coordinate two-cut split witness `(U, V, P, Q)`. -/
theorem bilinear_of_coord_split {K : Type*} [CommSemiring K] {dX dY rA rB : ℕ}
    {U V : Fin rA → Matrix (Fin dX) (Fin dY) K}
    {P Q : Fin rB → Matrix (Fin dX) (Fin dY) K}
    (hcoord : ∀ (i i' : Fin dX) (j j' : Fin dY),
      (∑ α : Fin rA, U α i j * V α i' j') + (∑ β : Fin rB, P β i j' * Q β i' j) =
        if i = i' ∧ j = j' then 1 else 0)
    (x₀ x₂ : Fin dX → K) (x₁ x₃ : Fin dY → K) :
    (∑ α : Fin rA, (x₀ ⬝ᵥ (U α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α *ᵥ x₃))) +
      (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
      (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃) := by
  classical
  have hdot_mul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (a : Fin m) (b : Fin n),
      (Pi.single a (1 : K)) ⬝ᵥ (M *ᵥ Pi.single b (1 : K)) = M a b := fun M a b => by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hdot_id : ∀ {m : ℕ} (a a' : Fin m),
      (Pi.single a (1 : K)) ⬝ᵥ (Pi.single a' (1 : K)) = if a = a' then 1 else 0 := fun a a' => by
    simp [dotProduct, Pi.single_apply, eq_comm]
  have hbase : ∀ (i i' : Fin dX) (j j' : Fin dY),
      (∑ α : Fin rA, (Pi.single i (1 : K) ⬝ᵥ (U α *ᵥ Pi.single j 1)) *
          (Pi.single i' 1 ⬝ᵥ (V α *ᵥ Pi.single j' 1))) +
        (∑ β : Fin rB, (Pi.single i 1 ⬝ᵥ (P β *ᵥ Pi.single j' 1)) *
          (Pi.single i' 1 ⬝ᵥ (Q β *ᵥ Pi.single j 1))) =
        (Pi.single i 1 ⬝ᵥ Pi.single i' 1) * (Pi.single j 1 ⬝ᵥ Pi.single j' 1) := by
    intro i i' j j'
    simp only [hdot_mul, hdot_id, hcoord]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  let lhsX0 (a b : Fin dX → K) (c d : Fin dY → K) : (Fin dX → K) →ₗ[K] K :=
    { toFun := fun v =>
        (∑ α : Fin rA, (v ⬝ᵥ (U α *ᵥ c)) * (b ⬝ᵥ (V α *ᵥ d))) +
          (∑ β : Fin rB, (v ⬝ᵥ (P β *ᵥ d)) * (b ⬝ᵥ (Q β *ᵥ c)))
      map_add' := fun v₁ v₂ => by
        simp only [add_dotProduct, add_mul, sum_add_distrib]; ring
      map_smul' := fun r v => by
        simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring }
  let rhsX0 (b : Fin dX → K) (c d : Fin dY → K) : (Fin dX → K) →ₗ[K] K :=
    { toFun := fun v => (v ⬝ᵥ b) * (c ⬝ᵥ d)
      map_add' := fun v₁ v₂ => by rw [add_dotProduct, add_mul]
      map_smul' := fun r v => by simp [smul_dotProduct, smul_eq_mul, mul_assoc] }
  let lhsX2 (v : Fin dX → K) (c d : Fin dY → K) : (Fin dX → K) →ₗ[K] K :=
    { toFun := fun b => lhsX0 v b c d v
      map_add' := fun b₁ b₂ => by
        dsimp only [lhsX0, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [add_dotProduct, mul_add, sum_add_distrib]; ring
      map_smul' := fun r b => by
        dsimp only [lhsX0, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring }
  let rhsX2 (v : Fin dX → K) (c d : Fin dY → K) : (Fin dX → K) →ₗ[K] K :=
    { toFun := fun b => (v ⬝ᵥ b) * (c ⬝ᵥ d)
      map_add' := fun b₁ b₂ => by rw [dotProduct_add, add_mul]
      map_smul' := fun r b => by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
  let lhsX1 (v b : Fin dX → K) (d : Fin dY → K) : (Fin dY → K) →ₗ[K] K :=
    { toFun := fun c => lhsX0 v b c d v
      map_add' := fun c₁ c₂ => by
        dsimp only [lhsX0, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mulVec_add, dotProduct_add, add_mul, mul_add, sum_add_distrib]; ring
      map_smul' := fun r c => by
        dsimp only [lhsX0, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring }
  let rhsX1 (v b : Fin dX → K) (d : Fin dY → K) : (Fin dY → K) →ₗ[K] K :=
    { toFun := fun c => (v ⬝ᵥ b) * (c ⬝ᵥ d)
      map_add' := fun c₁ c₂ => by rw [add_dotProduct, mul_add]
      map_smul' := fun r c => by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring }
  let lhsX3 (v b : Fin dX → K) (c : Fin dY → K) : (Fin dY → K) →ₗ[K] K :=
    { toFun := fun d => lhsX0 v b c d v
      map_add' := fun d₁ d₂ => by
        dsimp only [lhsX0, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mulVec_add, dotProduct_add, add_mul, mul_add, sum_add_distrib]; ring
      map_smul' := fun r d => by
        dsimp only [lhsX0, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => by ring }
  let rhsX3 (v b : Fin dX → K) (c : Fin dY → K) : (Fin dY → K) →ₗ[K] K :=
    { toFun := fun d => (v ⬝ᵥ b) * (c ⬝ᵥ d)
      map_add' := fun d₁ d₂ => by rw [dotProduct_add, mul_add]
      map_smul' := fun r d => by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have step3 : ∀ (i i' : Fin dX) (j : Fin dY) (d : Fin dY → K),
      lhsX3 (Pi.single i 1) (Pi.single i' 1) (Pi.single j 1) d =
        rhsX3 (Pi.single i 1) (Pi.single i' 1) (Pi.single j 1) d :=
    fun i i' j d => eq_of_linear_on_single _ _ (fun j' => hbase i i' j j') d
  have step1 : ∀ (i i' : Fin dX) (c d : Fin dY → K),
      lhsX1 (Pi.single i 1) (Pi.single i' 1) d c =
        rhsX1 (Pi.single i 1) (Pi.single i' 1) d c :=
    fun i i' c d => eq_of_linear_on_single _ _ (fun j => step3 i i' j d) c
  have step2 : ∀ (i : Fin dX) (b : Fin dX → K) (c d : Fin dY → K),
      lhsX2 (Pi.single i 1) c d b = rhsX2 (Pi.single i 1) c d b :=
    fun i b c d => eq_of_linear_on_single _ _ (fun i' => step1 i i' c d) b
  exact eq_of_linear_on_single (lhsX0 x₀ x₂ x₁ x₃) (rhsX0 x₂ x₁ x₃)
    (fun i => step2 i x₂ x₁ x₃) x₀

/-- `IsAsymTwoCutSplit K dX dY rA rB` holds iff there exist matrix families `(U, V, P, Q)`
satisfying the bilinear two-cut identity for all test vectors `(x₀, x₂, x₁, x₃)`. -/
theorem isAsymTwoCutSplit_iff_bilinear {K : Type*} [CommSemiring K]
    {dX dY rA rB : ℕ} :
    IsAsymTwoCutSplit K dX dY rA rB ↔
      ∃ (U V : Fin rA → Matrix (Fin dX) (Fin dY) K)
        (P Q : Fin rB → Matrix (Fin dX) (Fin dY) K),
        ∀ (x₀ x₂ : Fin dX → K) (x₁ x₃ : Fin dY → K),
          (∑ α : Fin rA, (x₀ ⬝ᵥ (U α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α *ᵥ x₃))) +
            (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
            (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃) := by
  classical
  constructor
  · rintro ⟨u, v, p, q, hsplit⟩
    exact ⟨fun α => Matrix.of (u α), fun α => Matrix.of (v α),
      fun β => Matrix.of (p β), fun β => Matrix.of (q β),
      bilinear_of_coord_split hsplit⟩
  · rintro ⟨U, V, P, Q, hbil⟩
    refine ⟨fun α i j => U α i j, fun α i' j' => V α i' j',
      fun β i j' => P β i j', fun β i' j => Q β i' j, fun i i' j j' => ?_⟩
    have h := hbil (Pi.single i 1) (Pi.single i' 1) (Pi.single j 1) (Pi.single j' 1)
    have hdot_mul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (a : Fin m) (b : Fin n),
        (Pi.single a (1 : K)) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := fun M a b => by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hdot_id : ∀ {m : ℕ} (a a' : Fin m),
        (Pi.single a (1 : K)) ⬝ᵥ (Pi.single a' (1 : K)) = if a = a' then 1 else 0 := fun a a' => by
      simp [dotProduct, Pi.single_apply, eq_comm]
    simp only [hdot_mul, hdot_id] at h
    rw [h]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

private noncomputable def spanVec {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (v : ι → Fin m → K) : Submodule K (Fin m → K) :=
  Submodule.span K (Set.range v)

private noncomputable def rkVec {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (v : ι → Fin m → K) : ℕ :=
  Module.finrank K (spanVec v)

private def leftKerVec {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (v : ι → Fin m → K) : Submodule K (Fin m → K) where
  carrier := {x | ∀ α : ι, x ⬝ᵥ v α = 0}
  add_mem' ha hb α := by rw [add_dotProduct, ha α, hb α, add_zero]
  zero_mem' _ := zero_dotProduct _
  smul_mem' c _ hx α := by rw [smul_dotProduct, hx α, smul_eq_mul, mul_zero]

private theorem dot_repr_functional {K : Type*} [Field K] {m : ℕ}
    (φ : (Fin m → K) →ₗ[K] K) (y : Fin m → K) :
    (fun i => φ (Pi.single i 1)) ⬝ᵥ y = φ y := by
  classical
  have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul, mul_comm]

private theorem finrank_leftKerVec_add_rkVec {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (v : ι → Fin m → K) :
    Module.finrank K (leftKerVec v) + rkVec v = m := by
  classical
  let W := spanVec v
  let resW : (Fin m → K) →ₗ[K] Module.Dual K W :=
    { toFun := fun x =>
        { toFun := fun w => x ⬝ᵥ w.val
          map_add' := fun w₁ w₂ => dotProduct_add x w₁.val w₂.val
          map_smul' := fun c w => by simp [dotProduct_smul] }
      map_add' := fun x₁ x₂ => by ext w; exact add_dotProduct x₁ x₂ w.val
      map_smul' := fun c x => by ext w; simp [smul_dotProduct] }
  have hker : LinearMap.ker resW = leftKerVec v := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, resW,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h α
      exact h ⟨v α, Submodule.subset_span ⟨α, rfl⟩⟩
    · intro h ⟨w, hw⟩
      refine Submodule.span_induction (p := fun u _ => x ⬝ᵥ u = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨α, rfl⟩; exact h α
      · exact dotProduct_zero x
      · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
      · intro c a _ ha; rw [dotProduct_smul, ha, smul_eq_mul, mul_zero]
  have hsurj : Function.Surjective resW := by
    intro ψ
    obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    let φ : (Fin m → K) →ₗ[K] K := ψ.comp g
    refine ⟨fun i => φ (Pi.single i 1), ?_⟩
    ext w
    change (fun i => φ (Pi.single i 1)) ⬝ᵥ w.val = ψ w
    rw [dot_repr_functional]
    have hgw : g w.val = w := LinearMap.congr_fun hg w
    simp [φ, hgw]
  have hrange : LinearMap.range resW = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hnull := LinearMap.finrank_range_add_finrank_ker resW
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, hker, Module.finrank_fin_fun] at hnull
  dsimp only [rkVec, W] at hnull ⊢
  omega

/-- Rank-nullity identity between `LinearMap.ker (Matrix.mulVecLin (Matrix.of v))` and
`Submodule.span K (Set.range v)` for a finite family `v : Fin s → Fin m → K`. -/
theorem finrank_ker_mulVecLin_add_finrank_span {K : Type*} [Field K] {s m : ℕ}
    (v : Fin s → Fin m → K) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin (Matrix.of v))) +
      Module.finrank K (Submodule.span K (Set.range v)) = m := by
  have hker : LinearMap.ker (Matrix.mulVecLin (Matrix.of v)) = leftKerVec v := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec,
      Matrix.of_apply, Pi.zero_apply]
    exact ⟨fun h α => (dotProduct_comm _ _).trans (h α),
      fun h α => (dotProduct_comm _ _).trans (h α)⟩
  rw [hker]
  exact finrank_leftKerVec_add_rkVec v

/-- If `x₀` is orthogonal (under `dotProduct`) to every vector orthogonal to all `v α`, then `x₀`
lies in `Submodule.span K (Set.range v)`. -/
theorem mem_span_range_of_forall_dotProduct_eq_zero {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    {v : ι → Fin m → K} {x₀ : Fin m → K}
    (h : ∀ z : Fin m → K, (∀ α : ι, z ⬝ᵥ v α = 0) → x₀ ⬝ᵥ z = 0) :
    x₀ ∈ Submodule.span K (Set.range v) := by
  classical
  by_contra hx₀
  have hproj : Module.Projective K ((Fin m → K) ⧸ spanVec v) :=
    Module.Projective.of_basis (Module.finBasis K _)
  obtain ⟨φ, hφx, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx₀ hproj
  let z : Fin m → K := fun i => φ (Pi.single i 1)
  have hz : ∀ α : ι, z ⬝ᵥ v α = 0 := by
    intro α
    rw [dot_repr_functional]
    have hmem : v α ∈ spanVec v := Submodule.subset_span ⟨α, rfl⟩
    exact (Submodule.eq_bot_iff _).mp hφW (φ (v α)) ⟨v α, hmem, rfl⟩
  have hzx : x₀ ⬝ᵥ z = 0 := h z hz
  rw [dotProduct_comm, dot_repr_functional] at hzx
  exact hφx hzx

private theorem mem_spanVec_of_forall_leftKerVec {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    {v : ι → Fin m → K} {x₀ : Fin m → K}
    (h : ∀ z ∈ leftKerVec v, x₀ ⬝ᵥ z = 0) : x₀ ∈ spanVec v :=
  mem_span_range_of_forall_dotProduct_eq_zero h

/-- Any linearly independent finite family `e : ι → Fin m → K` admits a biorthogonal dual family
`z : ι → Fin m → K` with `z α ⬝ᵥ e α' = if α = α' then 1 else 0`. -/
theorem exists_dual_dotProduct_of_linearIndependent {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    [Finite ι] [DecidableEq ι] {e : ι → Fin m → K} (hlin : LinearIndependent K e) :
    ∃ z : ι → Fin m → K, ∀ α α' : ι, z α ⬝ᵥ e α' = if α = α' then 1 else 0 := by
  cases nonempty_fintype ι
  let f : (ι → K) →ₗ[K] (Fin m → K) := Fintype.linearCombination K e
  have hinj : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ α : ι, c α • e α = 0 := by
      simpa [f, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hc
    exact funext (Fintype.linearIndependent_iff.mp hlin c hsum)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hinj
  refine ⟨fun α i => g (Pi.single i 1) α, fun α α' => ?_⟩
  let φ : (Fin m → K) →ₗ[K] K := (LinearMap.proj (R := K) α).comp g
  change (fun i => φ (Pi.single i 1)) ⬝ᵥ e α' = if α = α' then 1 else 0
  rw [dot_repr_functional]
  have hf_single : f (Pi.single α' 1) = e α' := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have hg_e : g (e α') = Pi.single α' 1 := by
    rw [← hf_single]
    exact LinearMap.congr_fun hg (Pi.single α' 1)
  simp [φ, hg_e, Pi.single_apply]

private theorem exists_basis_finset {K : Type*} [Field K] {m s : ℕ}
    (v : Fin s → Fin m → K) :
    ∃ I : Finset (Fin s), #I = rkVec v ∧
      LinearIndependent K (fun α : I => v α.val) ∧
      ∀ β : Fin s, v β ∈ Submodule.span K (Set.range fun α : I => v α.val) := by
  classical
  let Ind : Finset (Finset (Fin s)) :=
    univ.filter fun J => LinearIndependent K (fun α : J => v α.val)
  have h_emp : (∅ : Finset (Fin s)) ∈ Ind :=
    mem_filter.mpr ⟨mem_univ _, linearIndependent_empty_type⟩
  obtain ⟨I, hI_mem, hI_max⟩ := exists_max_image Ind Finset.card ⟨∅, h_emp⟩
  have hI_lin : LinearIndependent K (fun α : I => v α.val) := (mem_filter.mp hI_mem).2
  have hspan_all : ∀ β : Fin s, v β ∈ Submodule.span K (Set.range fun α : I => v α.val) := by
    intro β
    by_contra hnot
    have hβ_not_I : β ∉ I := fun hβ =>
      hnot (Submodule.subset_span ⟨⟨β, hβ⟩, rfl⟩)
    have hins_lin : LinearIndependent K (fun α : ↥(insert β I) => v α.val) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsplit : c ⟨β, mem_insert_self β I⟩ • v β +
          ∑ α : I, c ⟨α.val, mem_insert_of_mem α.property⟩ • v α.val = 0 := by
        have h1 : (∑ x : ↥(insert β I), c x • v x.val) =
            (insert β I).attach.sum (fun x => c x • v x.val) := rfl
        rw [h1, attach_insert, sum_insert (by simp [hβ_not_I]),
          sum_image fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h)] at hc
        exact hc
      have hcβ0 : c ⟨β, mem_insert_self β I⟩ = 0 := by
        by_contra hcβ_ne
        apply hnot
        have hvβ : v β = -(c ⟨β, mem_insert_self β I⟩)⁻¹ •
            ∑ α : I, c ⟨α.val, mem_insert_of_mem α.property⟩ • v α.val := by
          have hneg := eq_neg_of_add_eq_zero_left hsplit
          have := congrArg ((c ⟨β, mem_insert_self β I⟩)⁻¹ • ·) hneg
          simpa [inv_smul_smul₀ hcβ_ne, neg_smul] using this
        rw [hvβ]
        exact Submodule.smul_mem _ _ (sum_mem fun α _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
      rw [hcβ0, zero_smul, zero_add] at hsplit
      have hcI0 := Fintype.linearIndependent_iff.mp hI_lin
        (fun α : I => c ⟨α.val, mem_insert_of_mem α.property⟩) hsplit
      rintro ⟨x, hx⟩
      rcases mem_insert.mp hx with rfl | hxI
      · exact hcβ0
      · exact hcI0 ⟨x, hxI⟩
    have hins_mem : insert β I ∈ Ind := mem_filter.mpr ⟨mem_univ _, hins_lin⟩
    have hle := hI_max (insert β I) hins_mem
    rw [card_insert_of_notMem hβ_not_I] at hle
    omega
  have hspan_eq : Submodule.span K (Set.range fun α : I => v α.val) = spanVec v := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact Submodule.subset_span ⟨α.val, rfl⟩
    · rw [spanVec, Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      exact hspan_all β
  have hcard : #I = rkVec v := by
    dsimp only [rkVec]
    rw [← hspan_eq, finrank_span_eq_card hI_lin, Fintype.card_coe]
  exact ⟨I, hcard, hI_lin, hspan_all⟩

/-- The `K`-span of a family `v : Fin s → Fin m → K` has `finrank` at most `s`. -/
theorem finrank_span_range_le_card {K : Type*} [Field K] {m s : ℕ} (v : Fin s → Fin m → K) :
    Module.finrank K (Submodule.span K (Set.range v)) ≤ s := by
  obtain ⟨I, hcard, _, _⟩ := exists_basis_finset v
  change rkVec v ≤ s
  rw [← hcard]
  exact (card_le_univ I).trans_eq (Fintype.card_fin s)

private theorem rkVec_le_card {K : Type*} [Field K] {m s : ℕ} (v : Fin s → Fin m → K) :
    rkVec v ≤ s :=
  finrank_span_range_le_card v

private theorem smul_mulVec_eq {R : Type*} [CommSemiring R] {m n : ℕ} (c : R)
    (M : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    (c • M) *ᵥ x = c • (M *ᵥ x) := by
  ext i
  simp [mulVec, dotProduct, mul_sum, mul_assoc]

private theorem dot_sum_smul_mulVec {R ι : Type*} [CommSemiring R] {m n : ℕ}
    (s : Finset ι) (c : ι → R) (M : ι → Matrix (Fin m) (Fin n) R)
    (x : Fin m → R) (y : Fin n → R) :
    x ⬝ᵥ ((∑ k ∈ s, c k • M k) *ᵥ y) = ∑ k ∈ s, c k * (x ⬝ᵥ (M k *ᵥ y)) := by
  rw [sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun _ _ => by rw [smul_mulVec_eq, dotProduct_smul, smul_eq_mul]

private theorem sum_mul_indicator_eq {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (f g : ι → R) (α : ι) (hg : ∀ α' : ι, g α' = if α = α' then 1 else 0) :
    ∑ α' : ι, f α' * g α' = f α := by
  rw [sum_eq_single α]
  · rw [hg α, ite_eq_left rfl, mul_one]
  · intro α' _ hα'
    rw [hg α', ite_eq_right hα'.symm, mul_zero]
  · exact fun h => absurd (mem_univ α) h

private theorem finset_recomb_sum {R : Type*} [CommRing R] {n t : ℕ}
    (I : Finset (Fin n)) (eJ : Fin t ≃ ↥(univ \ I)) (lam : Fin t → I → R)
    (u v : Fin n → R) :
    (∑ α : I, (u α.val + ∑ γ : Fin t, lam γ α * u (eJ γ).val) * v α.val) +
      (∑ γ : Fin t, u (eJ γ).val * (v (eJ γ).val - ∑ α : I, lam γ α * v α.val)) =
      ∑ α : Fin n, u α * v α := by
  have hlhs1 : (∑ α : I, (u α.val + ∑ γ : Fin t, lam γ α * u (eJ γ).val) * v α.val) =
      (∑ α ∈ I, u α * v α) + ∑ α : I, ∑ γ : Fin t, lam γ α * u (eJ γ).val * v α.val := by
    have hterm : ∀ α : I, (u α.val + ∑ γ : Fin t, lam γ α * u (eJ γ).val) * v α.val =
        u α.val * v α.val + ∑ γ : Fin t, lam γ α * u (eJ γ).val * v α.val :=
      fun α => by rw [add_mul, sum_mul]
    simp_rw [hterm]
    rw [sum_add_distrib]
    congr 1
    exact sum_coe_sort I (fun α => u α * v α)
  have hlhs2 : (∑ γ : Fin t, u (eJ γ).val * (v (eJ γ).val - ∑ α : I, lam γ α * v α.val)) =
      (∑ α ∈ univ \ I, u α * v α) - ∑ α : I, ∑ γ : Fin t, lam γ α * u (eJ γ).val * v α.val := by
    have hterm : ∀ γ : Fin t, u (eJ γ).val * (v (eJ γ).val - ∑ α : I, lam γ α * v α.val) =
        u (eJ γ).val * v (eJ γ).val - ∑ α : I, lam γ α * u (eJ γ).val * v α.val := fun γ => by
      rw [mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun α _ => by ring
    simp_rw [hterm]
    rw [sum_sub_distrib, sum_comm (s := univ) (t := univ)]
    congr 1
    rw [← sum_coe_sort (univ \ I) (fun α => u α * v α)]
    exact Equiv.sum_comp eJ (fun j : ↥(univ \ I) => u j.val * v j.val)
  have hIJ : (∑ α ∈ I, u α * v α) + (∑ α ∈ univ \ I, u α * v α) = ∑ α : Fin n, u α * v α := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ I)]
  rw [hlhs1, hlhs2, ← hIJ]
  ring

private theorem spanVec_le_sup_of_recomb {K : Type*} [Field K] {m n t : ℕ}
    (I : Finset (Fin n)) (eJ : Fin t ≃ ↥(univ \ I)) (lam : Fin t → I → K)
    (w : Fin n → Fin m → K) (u₀ : Fin m → K)
    (htilde : ∀ α : I, w α.val + ∑ γ : Fin t, lam γ α • w (eJ γ).val ∈ K ∙ u₀) :
    spanVec w ≤ (K ∙ u₀) ⊔ spanVec (fun γ : Fin t => w (eJ γ).val) := by
  rw [spanVec, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  by_cases hαI : α ∈ I
  · have hw_eq : w α = (w α + ∑ γ : Fin t, lam γ ⟨α, hαI⟩ • w (eJ γ).val) -
        ∑ γ : Fin t, lam γ ⟨α, hαI⟩ • w (eJ γ).val := (add_sub_cancel_right _ _).symm
    rw [hw_eq]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left (htilde ⟨α, hαI⟩)) ?_
    refine Submodule.mem_sup_right (sum_mem fun γ _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨γ, rfl⟩
  · have hαJ : α ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ α, hαI⟩
    let γ := eJ.symm ⟨α, hαJ⟩
    have heJ : (eJ γ).val = α := congrArg Subtype.val (eJ.apply_symm_apply ⟨α, hαJ⟩)
    have hmem : w (eJ γ).val ∈ spanVec (fun γ' : Fin t => w (eJ γ').val) :=
      Submodule.subset_span ⟨γ, rfl⟩
    rw [heJ] at hmem
    exact Submodule.mem_sup_right hmem

private theorem bilinear_modeSwap {K : Type*} [CommSemiring K] {dX dY rA rB : ℕ}
    {U V : Fin rA → Matrix (Fin dX) (Fin dY) K}
    {P Q : Fin rB → Matrix (Fin dX) (Fin dY) K}
    (hbil : ∀ (a b : Fin dX → K) (c d : Fin dY → K),
      (∑ α : Fin rA, (a ⬝ᵥ (U α *ᵥ c)) * (b ⬝ᵥ (V α *ᵥ d))) +
        (∑ β : Fin rB, (a ⬝ᵥ (P β *ᵥ d)) * (b ⬝ᵥ (Q β *ᵥ c))) =
        (a ⬝ᵥ b) * (c ⬝ᵥ d))
    (a b : Fin dX → K) (c d : Fin dY → K) :
    (∑ α : Fin rA, (a ⬝ᵥ (V α *ᵥ c)) * (b ⬝ᵥ (U α *ᵥ d))) +
      (∑ β : Fin rB, (a ⬝ᵥ (Q β *ᵥ d)) * (b ⬝ᵥ (P β *ᵥ c))) =
      (a ⬝ᵥ b) * (c ⬝ᵥ d) := by
  have h1 : (∑ α : Fin rA, (a ⬝ᵥ (V α *ᵥ c)) * (b ⬝ᵥ (U α *ᵥ d))) =
      ∑ α : Fin rA, (b ⬝ᵥ (U α *ᵥ d)) * (a ⬝ᵥ (V α *ᵥ c)) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : (∑ β : Fin rB, (a ⬝ᵥ (Q β *ᵥ d)) * (b ⬝ᵥ (P β *ᵥ c))) =
      ∑ β : Fin rB, (b ⬝ᵥ (P β *ᵥ c)) * (a ⬝ᵥ (Q β *ᵥ d)) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2, hbil b a d c, dotProduct_comm b a, dotProduct_comm d c]

/-- Propagator and basis-elimination lemma (Lemma 1.1): given a bilinear crossing split
`(U, V, P, Q)` and a nonzero `y : Fin dY → K`, setting `A = leftKerVec (fun β => P β *ᵥ y)`,
`r = rkVec (fun α => V α *ᵥ y)`, and `t = rA - r`, we have `dX ≤ rkVec (fun β => P β *ᵥ y) + r`
and an eliminated family `(U', V')` of size `t` controlling `rkVec (fun α => (U α)ᵀ *ᵥ x₀) ≤ 1 + t`
on `A` and reducing the crossing identity onto `A × (K ∙ y)⊥`. -/
private theorem propagator_elimination {K : Type*} [Field K] {dX dY rA rB : ℕ}
    {U V : Fin rA → Matrix (Fin dX) (Fin dY) K}
    {P Q : Fin rB → Matrix (Fin dX) (Fin dY) K}
    (hbil : ∀ (x₀ x₂ : Fin dX → K) (x₁ x₃ : Fin dY → K),
      (∑ α : Fin rA, (x₀ ⬝ᵥ (U α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α *ᵥ x₃))) +
        (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
        (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃))
    {y : Fin dY → K} (hy : y ≠ 0) :
    let A := leftKerVec (fun β : Fin rB => P β *ᵥ y)
    let r := rkVec (fun α : Fin rA => V α *ᵥ y)
    dX ≤ rkVec (fun β : Fin rB => P β *ᵥ y) + r ∧
    ∃ (U' V' : Fin (rA - r) → Matrix (Fin dX) (Fin dY) K),
      (∀ x₀ ∈ A, spanVec (fun α : Fin rA => (U α)ᵀ *ᵥ x₀) ≤
        (K ∙ y) ⊔ spanVec (fun γ : Fin (rA - r) => (U' γ)ᵀ *ᵥ x₀)) ∧
      (∀ x₀ ∈ A, rkVec (fun α : Fin rA => (U α)ᵀ *ᵥ x₀) ≤ 1 + (rA - r)) ∧
      (∀ x₀ ∈ A, ∀ x₁ : Fin dY → K, x₁ ⬝ᵥ y = 0 →
        ∀ (x₂ : Fin dX → K) (x₃ : Fin dY → K),
          (∑ γ : Fin (rA - r), (x₀ ⬝ᵥ (U' γ *ᵥ x₁)) * (x₂ ⬝ᵥ (V' γ *ᵥ x₃))) +
            (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
            (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃)) := by
  classical
  intro A r
  have hy_ex : ∃ j₀ : Fin dY, y j₀ ≠ 0 := Function.ne_iff.mp hy
  obtain ⟨j₀, hj₀⟩ := hy_ex
  let x₁_dual : Fin dY → K := Pi.single j₀ (y j₀)⁻¹
  have hx₁_dot_y : x₁_dual ⬝ᵥ y = 1 := by
    simp [x₁_dual, dotProduct, Pi.single_apply, inv_mul_cancel₀ hj₀]
  have hA_sub : A ≤ spanVec (fun α : Fin rA => V α *ᵥ y) := by
    intro x₀ hx₀
    refine mem_spanVec_of_forall_leftKerVec fun x₂ hx₂ => ?_
    have hev := hbil x₀ x₂ x₁_dual y
    have h1 : (∑ α : Fin rA, (x₀ ⬝ᵥ (U α *ᵥ x₁_dual)) * (x₂ ⬝ᵥ (V α *ᵥ y))) = 0 :=
      sum_eq_zero fun α _ => by rw [hx₂ α, mul_zero]
    have h2 : (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ y)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁_dual))) = 0 :=
      sum_eq_zero fun β _ => by rw [hx₀ β, zero_mul]
    rw [h1, h2, add_zero, hx₁_dot_y, mul_one] at hev
    exact hev.symm
  have hdX_le : dX ≤ rkVec (fun β : Fin rB => P β *ᵥ y) + r := by
    have hnull := finrank_leftKerVec_add_rkVec (fun β : Fin rB => P β *ᵥ y)
    have hmon : Module.finrank K A ≤ r := Submodule.finrank_mono hA_sub
    dsimp only [A, r] at hmon ⊢
    omega
  refine ⟨hdX_le, ?_⟩
  obtain ⟨I, hI_card, hI_lin, hI_span⟩ := exists_basis_finset (fun α : Fin rA => V α *ᵥ y)
  let t : ℕ := rA - r
  let J : Finset (Fin rA) := univ \ I
  have hJ_card : #J = t := by
    dsimp only [J, t]
    rw [card_sdiff, inter_eq_left.mpr (subset_univ I), card_univ, Fintype.card_fin, hI_card]
  let eJ : Fin t ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ_card])).symm
  have hexp : ∀ γ : Fin t, ∃ lam : I → K,
      V (eJ γ).val *ᵥ y = ∑ α : I, lam α • (V α.val *ᵥ y) := by
    intro γ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hI_span (eJ γ).val)
    exact ⟨c, hc.symm⟩
  choose lam hlam using hexp
  let U_tilde (α : I) : Matrix (Fin dX) (Fin dY) K :=
    U α.val + ∑ γ : Fin t, lam γ α • U (eJ γ).val
  let U' (γ : Fin t) : Matrix (Fin dX) (Fin dY) K := U (eJ γ).val
  let V' (γ : Fin t) : Matrix (Fin dX) (Fin dY) K :=
    V (eJ γ).val - ∑ α : I, lam γ α • V α.val
  have hV'_y : ∀ γ : Fin t, V' γ *ᵥ y = 0 := by
    intro γ
    dsimp only [V']
    rw [sub_mulVec, hlam γ, sum_mulVec]
    have hsm : (∑ α : I, (lam γ α • V α.val) *ᵥ y) = ∑ α : I, lam γ α • (V α.val *ᵥ y) :=
      sum_congr rfl fun α _ => smul_mulVec_eq _ _ _
    rw [hsm, sub_self]
  have hsplit_A : ∀ (x₀ x₂ : Fin dX → K) (x₁ x₃ : Fin dY → K),
      (∑ α : I, (x₀ ⬝ᵥ (U_tilde α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α.val *ᵥ x₃))) +
        (∑ γ : Fin t, (x₀ ⬝ᵥ (U' γ *ᵥ x₁)) * (x₂ ⬝ᵥ (V' γ *ᵥ x₃))) =
        ∑ α : Fin rA, (x₀ ⬝ᵥ (U α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α *ᵥ x₃)) := by
    intro x₀ x₂ x₁ x₃
    have h1 : (∑ α : I, (x₀ ⬝ᵥ (U_tilde α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α.val *ᵥ x₃))) =
        ∑ α : I, ((x₀ ⬝ᵥ (U α.val *ᵥ x₁)) +
          ∑ γ : Fin t, lam γ α * (x₀ ⬝ᵥ (U (eJ γ).val *ᵥ x₁))) * (x₂ ⬝ᵥ (V α.val *ᵥ x₃)) :=
      sum_congr rfl fun α _ => by
        dsimp only [U_tilde]
        rw [add_mulVec, dotProduct_add, dot_sum_smul_mulVec]
    have h2 : (∑ γ : Fin t, (x₀ ⬝ᵥ (U' γ *ᵥ x₁)) * (x₂ ⬝ᵥ (V' γ *ᵥ x₃))) =
        ∑ γ : Fin t, (x₀ ⬝ᵥ (U (eJ γ).val *ᵥ x₁)) *
          ((x₂ ⬝ᵥ (V (eJ γ).val *ᵥ x₃)) - ∑ α : I, lam γ α * (x₂ ⬝ᵥ (V α.val *ᵥ x₃))) :=
      sum_congr rfl fun γ _ => by
        dsimp only [U', V']
        rw [sub_mulVec, dotProduct_sub, dot_sum_smul_mulVec]
    rw [h1, h2]
    exact finset_recomb_sum I eJ lam
      (fun α => x₀ ⬝ᵥ (U α *ᵥ x₁)) (fun α => x₂ ⬝ᵥ (V α *ᵥ x₃))
  obtain ⟨z, hz⟩ := exists_dual_dotProduct_of_linearIndependent hI_lin
  have hU_tilde_col : ∀ x₀ ∈ A, ∀ α : I,
      (U_tilde α)ᵀ *ᵥ x₀ = (x₀ ⬝ᵥ z α) • y := by
    intro x₀ hx₀ α
    apply eq_of_sub_eq_zero
    refine eq_zero_of_forall_dotProduct_eq_zero fun x₁ => ?_
    rw [dotProduct_sub, ← dot_mulVec_transpose, dotProduct_smul, smul_eq_mul]
    have hev := hbil x₀ (z α) x₁ y
    rw [← hsplit_A] at hev
    have hγ0 : (∑ γ : Fin t, (x₀ ⬝ᵥ (U' γ *ᵥ x₁)) * (z α ⬝ᵥ (V' γ *ᵥ y))) = 0 :=
      sum_eq_zero fun γ _ => by rw [hV'_y γ, dotProduct_zero, mul_zero]
    have hβ0 : (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ y)) * (z α ⬝ᵥ (Q β *ᵥ x₁))) = 0 :=
      sum_eq_zero fun β _ => by rw [hx₀ β, zero_mul]
    have hI_single : (∑ α' : I, (x₀ ⬝ᵥ (U_tilde α' *ᵥ x₁)) * (z α ⬝ᵥ (V α'.val *ᵥ y))) =
        x₀ ⬝ᵥ (U_tilde α *ᵥ x₁) :=
      sum_mul_indicator_eq _ _ α (hz α)
    rw [hI_single, hγ0, hβ0, add_zero, add_zero] at hev
    rw [hev]
    ring
  have hspan_bound : ∀ x₀ ∈ A, spanVec (fun α : Fin rA => (U α)ᵀ *ᵥ x₀) ≤
      (K ∙ y) ⊔ spanVec (fun γ : Fin t => (U' γ)ᵀ *ᵥ x₀) := by
    intro x₀ hx₀
    refine spanVec_le_sup_of_recomb I eJ lam (fun α => (U α)ᵀ *ᵥ x₀) y fun α => ?_
    have hsm : ((U α.val)ᵀ *ᵥ x₀ + ∑ γ : Fin t, lam γ α • ((U (eJ γ).val)ᵀ *ᵥ x₀)) =
        (U_tilde α)ᵀ *ᵥ x₀ := by
      dsimp only [U_tilde]
      rw [transpose_add, add_mulVec, transpose_sum, sum_mulVec]
      congr 1
      exact sum_congr rfl fun _ _ => by rw [transpose_smul, smul_mulVec_eq]
    rw [hsm, hU_tilde_col x₀ hx₀ α]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  refine ⟨U', V', hspan_bound, ?_, ?_⟩
  · intro x₀ hx₀
    calc rkVec (fun α : Fin rA => (U α)ᵀ *ᵥ x₀)
        ≤ Module.finrank K ((K ∙ y) ⊔ spanVec (fun γ : Fin t => (U' γ)ᵀ *ᵥ x₀) :
            Submodule K (Fin dY → K)) := Submodule.finrank_mono (hspan_bound x₀ hx₀)
      _ ≤ Module.finrank K (K ∙ y) + rkVec (fun γ : Fin t => (U' γ)ᵀ *ᵥ x₀) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ 1 + t := Nat.add_le_add (finrank_span_le_card ({y} : Set _)) (rkVec_le_card _)
  · intro x₀ hx₀ x₁ hx₁y x₂ x₃
    have hev := hbil x₀ x₂ x₁ x₃
    rw [← hsplit_A] at hev
    have hI0 : (∑ α : I, (x₀ ⬝ᵥ (U_tilde α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α.val *ᵥ x₃))) = 0 := by
      refine sum_eq_zero fun α _ => ?_
      rw [dot_mulVec_transpose, hU_tilde_col x₀ hx₀ α, dotProduct_smul, hx₁y, smul_eq_mul,
        mul_zero, zero_mul]
    rw [hI0, zero_add] at hev
    exact hev

private theorem exists_nonzero_mem_submodule {K : Type*} [Field K] {m : ℕ}
    (W : Submodule K (Fin m → K)) (hpos : 0 < Module.finrank K W) :
    ∃ x ∈ W, x ≠ 0 := by
  have hbot : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx, hx0⟩ := W.ne_bot_iff.mp hbot
  exact ⟨x, hx, hx0⟩

/-- **Universal all-field asymmetric rank-sum law** (original to this formalization): over **every**
field `K` (of arbitrary characteristic and cardinality, without `IsAlgClosed`), if `1 ≤ dX`,
`1 ≤ dY`, and `IsAsymTwoCutSplit K dX dY rA rB` holds, then `dX + dY ≤ rA + rB + 2`. -/
theorem add_le_rank_sum_of_isAsymTwoCutSplit {K : Type*} [Field K]
    {dX dY rA rB : ℕ} (hdX : 1 ≤ dX) (hdY : 1 ≤ dY)
    (h : IsAsymTwoCutSplit K dX dY rA rB) :
    dX + dY ≤ rA + rB + 2 := by
  classical
  suffices hle_case : ∀ {dX dY rA rB : ℕ}, 1 ≤ dX → dX ≤ dY →
      IsAsymTwoCutSplit K dX dY rA rB → dX + dY ≤ rA + rB + 2 by
    rcases le_total dX dY with hXY | hYX
    · exact hle_case hdX hXY h
    · have := hle_case hdY hYX h.transpose
      omega
  intro dX dY rA rB hdX1 hXY hsplit
  by_contra! hlt
  -- Minimize `rkVec (Mᵀ *ᵥ x)` across all `(rA', rB')` with `rA' + rB' = rA + rB`, all witnesses,
  -- and all nonzero `x ∈ K^{dX}`.
  let Adm (m : ℕ) : Prop :=
    ∃ (rA' rB' : ℕ) (U V : Fin rA' → Matrix (Fin dX) (Fin dY) K)
      (P Q : Fin rB' → Matrix (Fin dX) (Fin dY) K) (x₀ : Fin dX → K),
      rA' + rB' = rA + rB ∧
      (∀ (a b : Fin dX → K) (c d : Fin dY → K),
        (∑ α : Fin rA', (a ⬝ᵥ (U α *ᵥ c)) * (b ⬝ᵥ (V α *ᵥ d))) +
          (∑ β : Fin rB', (a ⬝ᵥ (P β *ᵥ d)) * (b ⬝ᵥ (Q β *ᵥ c))) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d)) ∧
      x₀ ≠ 0 ∧ rkVec (fun α : Fin rA' => (U α)ᵀ *ᵥ x₀) = m
  have hAdm_nonempty : {m : ℕ | Adm m}.Nonempty := by
    obtain ⟨U₀, V₀, P₀, Q₀, hbil₀⟩ := isAsymTwoCutSplit_iff_bilinear.mp hsplit
    let e0 : Fin dX → K := Pi.single ⟨0, hdX1⟩ (1 : K)
    have he0 : e0 ≠ 0 := fun h0 =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa [e0] using congrFun h0 ⟨0, hdX1⟩)
    exact ⟨_, rA, rB, U₀, V₀, P₀, Q₀, e0, rfl, hbil₀, he0, rfl⟩
  let mStar : ℕ := sInf {m : ℕ | Adm m}
  obtain ⟨rA', rB', U, V, P, Q, x₀, hsum_r, hbil, hx₀, hmStar⟩ :=
    show Adm mStar from Nat.sInf_mem hAdm_nonempty
  have hmStar_eq_U : rkVec (fun α : Fin rA' => (U α)ᵀ *ᵥ x₀) = mStar := hmStar
  have hmStar_le_V : ∀ x : Fin dX → K, x ≠ 0 →
      mStar ≤ rkVec (fun α : Fin rA' => (V α)ᵀ *ᵥ x) :=
    fun x hx => Nat.sInf_le ⟨rA', rB', V, U, Q, P, x, hsum_r, bilinear_modeSwap hbil, hx, rfl⟩
  have hmStar_le_P : ∀ x : Fin dX → K, x ≠ 0 →
      mStar ≤ rkVec (fun β : Fin rB' => (P β)ᵀ *ᵥ x) := by
    intro x hx
    refine Nat.sInf_le ⟨rB', rA', P, Q, U, V, x, by omega, fun a b c d => ?_, hx, rfl⟩
    rw [add_comm, hbil a b d c, dotProduct_comm d c]
  have hmStar_le_rA' : mStar ≤ rA' := hmStar_eq_U ▸ rkVec_le_card _
  have hmStar_le_rB' : mStar ≤ rB' := (hmStar_le_P x₀ hx₀).trans (rkVec_le_card _)
  have hmStar_le_dY2 : mStar + 2 ≤ dY := by omega
  -- Step 1: Apply propagator to `(Qᵀ, Pᵀ, Uᵀ, Vᵀ)` (`dY × dX`, ranks `(rB', rA')`) at `x₀`.
  have hbil_ct : ∀ (y₀ y₂ : Fin dY → K) (y₁ y₃ : Fin dX → K),
      (∑ β : Fin rB', (y₀ ⬝ᵥ ((Q β)ᵀ *ᵥ y₁)) * (y₂ ⬝ᵥ ((P β)ᵀ *ᵥ y₃))) +
        (∑ α : Fin rA', (y₀ ⬝ᵥ ((U α)ᵀ *ᵥ y₃)) * (y₂ ⬝ᵥ ((V α)ᵀ *ᵥ y₁))) =
        (y₀ ⬝ᵥ y₂) * (y₁ ⬝ᵥ y₃) := by
    intro y₀ y₂ y₁ y₃
    have h1 : (∑ β : Fin rB', (y₀ ⬝ᵥ ((Q β)ᵀ *ᵥ y₁)) * (y₂ ⬝ᵥ ((P β)ᵀ *ᵥ y₃))) =
        ∑ β : Fin rB', (y₃ ⬝ᵥ (P β *ᵥ y₂)) * (y₁ ⬝ᵥ (Q β *ᵥ y₀)) :=
      sum_congr rfl fun β _ => by
        rw [← dot_mulVec_transpose, ← dot_mulVec_transpose, mul_comm]
    have h2 : (∑ α : Fin rA', (y₀ ⬝ᵥ ((U α)ᵀ *ᵥ y₃)) * (y₂ ⬝ᵥ ((V α)ᵀ *ᵥ y₁))) =
        ∑ α : Fin rA', (y₃ ⬝ᵥ (U α *ᵥ y₀)) * (y₁ ⬝ᵥ (V α *ᵥ y₂)) :=
      sum_congr rfl fun α _ => by
        rw [← dot_mulVec_transpose, ← dot_mulVec_transpose]
    rw [h1, h2, add_comm, hbil y₃ y₁ y₀ y₂, dotProduct_comm y₃ y₁, mul_comm]
  obtain ⟨hdY_le1, _, _, _, hrkQ_le, _⟩ := propagator_elimination hbil_ct hx₀
  let A₁ := leftKerVec (fun α : Fin rA' => (U α)ᵀ *ᵥ x₀)
  have hdim_A₁ : 0 < Module.finrank K A₁ := by
    have hnull := finrank_leftKerVec_add_rkVec (fun α : Fin rA' => (U α)ᵀ *ᵥ x₀)
    dsimp only [A₁]
    omega
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := exists_nonzero_mem_submodule A₁ hdim_A₁
  have hrkQ : rkVec (fun β : Fin rB' => Q β *ᵥ x₁) ≤ 1 + (rB' - rkVec (fun β => (P β)ᵀ *ᵥ x₀)) := by
    have h := hrkQ_le x₁ hx₁_mem
    simpa [transpose_transpose] using h
  -- Step 2: Apply propagator to `(V, U, Q, P)` (`dX × dY`, ranks `(rA', rB')`) at `x₁`.
  obtain ⟨hdX_le2, _, _, _, hrkV_le, _⟩ :=
    propagator_elimination (bilinear_modeSwap hbil) hx₁_ne
  let A₂ := leftKerVec (fun β : Fin rB' => Q β *ᵥ x₁)
  have hr1_le : rkVec (fun β : Fin rB' => (P β)ᵀ *ᵥ x₀) ≤ rB' := rkVec_le_card _
  have hr2_le : rkVec (fun α : Fin rA' => U α *ᵥ x₁) ≤ rA' := rkVec_le_card _
  have hdim_A₂ : 0 < Module.finrank K A₂ := by
    have hnull := finrank_leftKerVec_add_rkVec (fun β : Fin rB' => Q β *ᵥ x₁)
    dsimp only [A₂]
    omega
  obtain ⟨x₂, hx₂_mem, hx₂_ne⟩ := exists_nonzero_mem_submodule A₂ hdim_A₂
  have hrkV := hrkV_le x₂ hx₂_mem
  have hmStar_V := hmStar_le_V x₂ hx₂_ne
  omega

/-- **Off-diagonal exact minimum law** (original to this formalization): over every field `K`,
whenever `dX ≠ dY`, `min dX dY ≤ twoCutCrossingRank K dX dY`. -/
theorem min_le_twoCutCrossingRank_of_ne (K : Type*) [Field K] {dX dY : ℕ} (hne : dX ≠ dY) :
    min dX dY ≤ twoCutCrossingRank K dX dY := by
  suffices hlt_case : ∀ {a b : ℕ}, a < b → a ≤ twoCutCrossingRank K a b by
    rcases lt_trichotomy dX dY with hlt | rfl | hgt
    · rw [min_eq_left hlt.le]; exact hlt_case hlt
    · exact absurd rfl hne
    · rw [min_eq_right hgt.le, twoCutCrossingRank_comm]; exact hlt_case hgt
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · exact Nat.zero_le _
  · have hsum := add_le_rank_sum_of_isAsymTwoCutSplit ha_pos (by omega : 1 ≤ b)
      (isAsymTwoCutSplit_twoCutCrossingRank K a b)
    omega

/-- **Universal `q - 1` diagonal crossing-rank lower bound** (original to this formalization): over
every field `K` and every `q : ℕ`, `q - 1 ≤ twoCutCrossingRank K q q`. -/
theorem sub_one_le_twoCutCrossingRank (K : Type*) [Field K] (q : ℕ) :
    q - 1 ≤ twoCutCrossingRank K q q := by
  rcases q with _ | q
  · simp
  · calc q = min q (q + 1) := (min_eq_left (Nat.le_succ q)).symm
      _ ≤ twoCutCrossingRank K q (q + 1) := min_le_twoCutCrossingRank_of_ne K (by omega)
      _ ≤ twoCutCrossingRank K (q + 1) (q + 1) := twoCutCrossingRank_mono (Nat.le_succ q) le_rfl

/-- Exact crossing rank on `2 × (2 * k)` over every field `K` and all `k : ℕ`:
`twoCutCrossingRank K 2 (2 * k) = k`. -/
theorem twoCutCrossingRank_two_two_mul (K : Type*) [Field K] (k : ℕ) :
    twoCutCrossingRank K 2 (2 * k) = k := by
  rcases k with _ | k
  · exact Nat.eq_zero_of_le_zero (twoCutCrossingRank_le_iff.mpr (isAsymTwoCutSplit_two_two_mul K 0))
  · refine le_antisymm (twoCutCrossingRank_le_iff.mpr (isAsymTwoCutSplit_two_two_mul K (k + 1))) ?_
    have hsum := add_le_rank_sum_of_isAsymTwoCutSplit (by decide : 1 ≤ 2)
      (by omega : 1 ≤ 2 * (k + 1)) (isAsymTwoCutSplit_twoCutCrossingRank K 2 (2 * (k + 1)))
    omega

/-- Exact crossing rank `twoCutCrossingRank K 1 1 = 1` over every field `K`. -/
theorem twoCutCrossingRank_one_one (K : Type*) [Field K] :
    twoCutCrossingRank K 1 1 = 1 := by
  refine le_antisymm (by simpa using twoCutCrossingRank_le_mul K 1 1) ?_
  by_contra! hlt
  have h0 : twoCutCrossingRank K 1 1 ≤ 0 := by omega
  obtain ⟨u, v, p, q, hsplit⟩ := twoCutCrossingRank_le_iff.mp h0
  have h1 := hsplit 0 0 0 0
  simp at h1

/-- Exact crossing rank `twoCutCrossingRank K 2 2 = 1` over every field `K`. -/
theorem twoCutCrossingRank_two_two (K : Type*) [Field K] :
    twoCutCrossingRank K 2 2 = 1 := by
  simpa using twoCutCrossingRank_two_two_mul K 1

end PropagatorAndRankSum

/-! ### Section 3: Minimal-rank diagonal reduction and all-field odd diagonal lower bound -/

section OddDiagonal

/-- Over any algebraically closed field `L`, any two `q × q` matrices (`1 ≤ q`) admit a nonzero
vector `y` whose images span a subspace of dimension at most `1`. -/
theorem exists_nonzero_span_pair_le_one {L : Type*} [Field L] [IsAlgClosed L] {q : ℕ}
    (hq : 1 ≤ q) (P₀ P₁ : Matrix (Fin q) (Fin q) L) :
    ∃ y : Fin q → L, y ≠ 0 ∧
      Module.finrank L (Submodule.span L ({P₀ *ᵥ y, P₁ *ᵥ y} : Set (Fin q → L))) ≤ 1 := by
  classical
  by_cases hker : LinearMap.ker (mulVecLin P₁) = ⊥
  · have hinj : Function.Injective (mulVecLin P₁) := LinearMap.ker_eq_bot.mp hker
    let e₁ : (Fin q → L) ≃ₗ[L] (Fin q → L) := LinearEquiv.ofInjectiveEndo (mulVecLin P₁) hinj
    let f : Module.End L (Fin q → L) := e₁.symm.toLinearMap.comp (mulVecLin P₀)
    have : Nontrivial (Fin q → L) := by
      have i0 : Fin q := ⟨0, by omega⟩
      exact ⟨0, Pi.single i0 (1 : L), fun h =>
        (one_ne_zero : (1 : L) ≠ 0) (by simpa using (congrFun h i0).symm)⟩
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f
    obtain ⟨y, hy_mem, hy_ne⟩ := hμ₀.exists_hasEigenvector
    have hfy : f y = μ₀ • y := Module.End.mem_eigenspace_iff.mp hy_mem
    have hP₀y : P₀ *ᵥ y = μ₀ • (P₁ *ᵥ y) := by
      have := congrArg e₁ hfy
      simpa [f, e₁] using this
    refine ⟨y, hy_ne, ?_⟩
    have hsub : Submodule.span L ({P₀ *ᵥ y, P₁ *ᵥ y} : Set (Fin q → L)) ≤ L ∙ (P₁ *ᵥ y) := by
      rw [Submodule.span_le]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · rw [hP₀y]; exact Submodule.smul_mem _ μ₀ (Submodule.mem_span_singleton_self _)
      · rw [Set.mem_singleton_iff.mp hw']; exact Submodule.mem_span_singleton_self _
    exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card ({_} : Set _))
  · obtain ⟨y, hy_mem, hy_ne⟩ := (LinearMap.ker (mulVecLin P₁)).ne_bot_iff.mp hker
    have hP₁y : P₁ *ᵥ y = 0 := LinearMap.mem_ker.mp hy_mem
    refine ⟨y, hy_ne, ?_⟩
    have hsub : Submodule.span L ({P₀ *ᵥ y, P₁ *ᵥ y} : Set (Fin q → L)) ≤ L ∙ (P₀ *ᵥ y) := by
      rw [Submodule.span_le]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact Submodule.mem_span_singleton_self _
      · rw [Set.mem_singleton_iff.mp hw', hP₁y]; exact Submodule.zero_mem _
    exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card ({_} : Set _))

private theorem exists_linearIndependent_in_submodule {K : Type*} [Field K] {m : ℕ}
    (W : Submodule K (Fin m → K)) {k : ℕ} (hk : k ≤ Module.finrank K W) :
    ∃ f : Fin k → Fin m → K, (∀ i, f i ∈ W) ∧ LinearIndependent K f := by
  let b := Module.finBasis K W
  have hcard : k ≤ Fintype.card (Fin (Module.finrank K W)) := by simpa using hk
  let emb : Fin k ↪ Fin (Module.finrank K W) :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le hk⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  refine ⟨fun i => (b (emb i)).val, fun i => (b (emb i)).property, ?_⟩
  have hlinW : LinearIndependent K (fun i : Fin k => b (emb i)) :=
    b.linearIndependent.comp emb emb.injective
  exact hlinW.map' W.subtype W.ker_subtype

/-- Minimal-rank diagonal reduction (Lemma 1.4): over an algebraically closed field `L` with
`3 ≤ q`, any `(q - 1, q - 1)` crossing split of `q × q` admits a minimal rank parameter `mStar`
with `1 ≤ mStar`, `2 * mStar ≤ q`, `IsAsymTwoCutSplit L (q - mStar - 1) (q - mStar) (mStar - 1)
(mStar - 1)`, and—when `q = 2 * m` and `mStar = m` (`3 ≤ m`)—an asymmetric `(m - 1, 2 * m - 1)`
split of `m × (2 * m - 1)` whose `(m - 1)` Cut-A matrices `W` have left-independent transposes and
trivial common right kernel. -/
private theorem minimal_rank_diag_reduction {L : Type*} [Field L] [IsAlgClosed L] {q : ℕ}
    (hq : 3 ≤ q) (hsplit : IsAsymTwoCutSplit L q q (q - 1) (q - 1)) :
    ∃ mStar : ℕ, 1 ≤ mStar ∧ 2 * mStar ≤ q ∧
      IsAsymTwoCutSplit L (q - mStar - 1) (q - mStar) (mStar - 1) (mStar - 1) ∧
      (∀ m : ℕ, 3 ≤ m → q = 2 * m → mStar = m →
        ∃ (W V_hat : Fin (m - 1) → Matrix (Fin m) (Fin (2 * m - 1)) L)
          (P_hat Q_hat : Fin (2 * m - 1) → Matrix (Fin m) (Fin (2 * m - 1)) L),
          (∀ (x₀ x₂ : Fin m → L) (x₁ x₃ : Fin (2 * m - 1) → L),
            (∑ γ : Fin (m - 1), (x₀ ⬝ᵥ (W γ *ᵥ x₁)) * (x₂ ⬝ᵥ (V_hat γ *ᵥ x₃))) +
              (∑ β : Fin (2 * m - 1), (x₀ ⬝ᵥ (P_hat β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q_hat β *ᵥ x₁))) =
              (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃)) ∧
          (∀ c : Fin m → L, c ≠ 0 →
            LinearIndependent L (fun γ : Fin (m - 1) => (W γ)ᵀ *ᵥ c)) ∧
          (∀ v : Fin (2 * m - 1) → L, (∀ γ : Fin (m - 1), W γ *ᵥ v = 0) → v = 0)) := by
  classical
  let R : ℕ := q - 1
  have hR2 : 2 ≤ R := by dsimp only [R]; omega
  -- Minimize `rkVec (fun β => P β *ᵥ y)` over all `D_4`-equivalent `(R, R)` witnesses and `y ≠ 0`.
  let Adm (m : ℕ) : Prop :=
    ∃ (U V P Q : Fin R → Matrix (Fin q) (Fin q) L) (y : Fin q → L),
      (∀ a b c d : Fin q → L,
        (∑ α : Fin R, (a ⬝ᵥ (U α *ᵥ c)) * (b ⬝ᵥ (V α *ᵥ d))) +
          (∑ β : Fin R, (a ⬝ᵥ (P β *ᵥ d)) * (b ⬝ᵥ (Q β *ᵥ c))) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d)) ∧
      y ≠ 0 ∧ rkVec (fun β : Fin R => P β *ᵥ y) = m
  have hAdm_ne : {m : ℕ | Adm m}.Nonempty := by
    obtain ⟨U₀, V₀, P₀, Q₀, hbil₀⟩ := isAsymTwoCutSplit_iff_bilinear.mp hsplit
    let e0 : Fin q → L := Pi.single ⟨0, by omega⟩ (1 : L)
    have he0 : e0 ≠ 0 := fun h0 =>
      (one_ne_zero : (1 : L) ≠ 0) (by simpa [e0] using congrFun h0 ⟨0, by omega⟩)
    exact ⟨_, U₀, V₀, P₀, Q₀, e0, hbil₀, he0, rfl⟩
  let mStar : ℕ := sInf {m : ℕ | Adm m}
  obtain ⟨U, V, P, Q, y, hbil, hy, hmStar⟩ := show Adm mStar from Nat.sInf_mem hAdm_ne
  -- Symmetries placing `Uᵀ`, `Pᵀ`, `Q` into the `P`-slot:
  have hbil_mode := bilinear_modeSwap hbil
  have hbil_tr : ∀ a b c d : Fin q → L,
      (∑ α : Fin R, (a ⬝ᵥ ((U α)ᵀ *ᵥ c)) * (b ⬝ᵥ ((V α)ᵀ *ᵥ d))) +
        (∑ β : Fin R, (a ⬝ᵥ ((Q β)ᵀ *ᵥ d)) * (b ⬝ᵥ ((P β)ᵀ *ᵥ c))) = (a ⬝ᵥ b) * (c ⬝ᵥ d) := by
    intro a b c d
    have h1 : (∑ α : Fin R, (a ⬝ᵥ ((U α)ᵀ *ᵥ c)) * (b ⬝ᵥ ((V α)ᵀ *ᵥ d))) =
        ∑ α : Fin R, (c ⬝ᵥ (U α *ᵥ a)) * (d ⬝ᵥ (V α *ᵥ b)) :=
      sum_congr rfl fun _ _ => by rw [← dot_mulVec_transpose, ← dot_mulVec_transpose]
    have h2 : (∑ β : Fin R, (a ⬝ᵥ ((Q β)ᵀ *ᵥ d)) * (b ⬝ᵥ ((P β)ᵀ *ᵥ c))) =
        ∑ β : Fin R, (c ⬝ᵥ (P β *ᵥ b)) * (d ⬝ᵥ (Q β *ᵥ a)) :=
      sum_congr rfl fun _ _ => by rw [← dot_mulVec_transpose, ← dot_mulVec_transpose, mul_comm]
    rw [h1, h2, hbil c d a b, mul_comm]
  have hmStar_le_Q : ∀ v : Fin q → L, v ≠ 0 → mStar ≤ rkVec (fun β : Fin R => Q β *ᵥ v) :=
    fun v hv => Nat.sInf_le ⟨V, U, Q, P, v, hbil_mode, hv, rfl⟩
  have hmStar_le_UT : ∀ v : Fin q → L, v ≠ 0 → mStar ≤ rkVec (fun α : Fin R => (U α)ᵀ *ᵥ v) := by
    intro v hv
    refine Nat.sInf_le ⟨fun β => (Q β)ᵀ, fun β => (P β)ᵀ, fun α => (U α)ᵀ, fun α => (V α)ᵀ,
      v, fun a b c d => ?_, hv, rfl⟩
    rw [add_comm, hbil_tr a b d c, dotProduct_comm d c]
  have hmStar_le_PT : ∀ v : Fin q → L, v ≠ 0 → mStar ≤ rkVec (fun β : Fin R => (P β)ᵀ *ᵥ v) := by
    intro v hv
    refine Nat.sInf_le ⟨fun α => (V α)ᵀ, fun α => (U α)ᵀ, fun β => (P β)ᵀ, fun β => (Q β)ᵀ,
      v, fun a b c d => ?_, hv, rfl⟩
    have h1 : (∑ α : Fin R, (a ⬝ᵥ ((V α)ᵀ *ᵥ c)) * (b ⬝ᵥ ((U α)ᵀ *ᵥ d))) =
        ∑ α : Fin R, (b ⬝ᵥ ((U α)ᵀ *ᵥ d)) * (a ⬝ᵥ ((V α)ᵀ *ᵥ c)) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : (∑ β : Fin R, (a ⬝ᵥ ((P β)ᵀ *ᵥ d)) * (b ⬝ᵥ ((Q β)ᵀ *ᵥ c))) =
        ∑ β : Fin R, (b ⬝ᵥ ((Q β)ᵀ *ᵥ c)) * (a ⬝ᵥ ((P β)ᵀ *ᵥ d)) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, h2, hbil_tr b a d c, dotProduct_comm b a, dotProduct_comm d c]
  -- Eigenvalue bound `mStar ≤ q - 2`:
  have hmStar_le_q2 : mStar ≤ q - 2 := by
    let idx0 : Fin R := ⟨0, by omega⟩
    let idx1 : Fin R := ⟨1, by omega⟩
    obtain ⟨y', hy'_ne, hpair⟩ := exists_nonzero_span_pair_le_one (by omega : 1 ≤ q)
      (P idx0) (P idx1)
    have hm_le : mStar ≤ rkVec (fun β : Fin R => P β *ᵥ y') :=
      Nat.sInf_le ⟨U, V, P, Q, y', hbil, hy'_ne, rfl⟩
    let S01 : Submodule L (Fin q → L) := Submodule.span L ({P idx0 *ᵥ y', P idx1 *ᵥ y'} : Set _)
    let rest : Fin (R - 2) → Fin q → L := fun k => P ⟨k.val + 2, by omega⟩ *ᵥ y'
    have hsub : spanVec (fun β : Fin R => P β *ᵥ y') ≤ S01 ⊔ spanVec rest := by
      rw [spanVec, Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      rcases lt_or_ge β.val 2 with hlt2 | hge2
      · have h01 : β = idx0 ∨ β = idx1 := by
          rcases β with ⟨b, hb⟩
          interval_cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases h01 with rfl | rfl
        · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
        · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
      · have hβ_lt : β.val < R := β.isLt
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨⟨β.val - 2, by omega⟩, ?_⟩)
        dsimp only [rest]
        congr 2
        exact Fin.ext (by dsimp only; omega)
    have hrk_le : rkVec (fun β : Fin R => P β *ᵥ y') ≤ 1 + (R - 2) :=
      (Submodule.finrank_mono hsub).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (Nat.add_le_add hpair (rkVec_le_card rest)))
    have hR_def : R = q - 1 := rfl
    omega
  -- First elimination at `y`:
  obtain ⟨hq_le1, U', V', hspan_UT, hrk_UT, hbil_sub⟩ := propagator_elimination hbil hy
  let A := leftKerVec (fun β : Fin R => P β *ᵥ y)
  let r := rkVec (fun α : Fin R => V α *ᵥ y)
  have hr_le_R : r ≤ R := rkVec_le_card _
  have hfin_A : Module.finrank L A = q - mStar := by
    have hnull := finrank_leftKerVec_add_rkVec (fun β : Fin R => P β *ᵥ y)
    dsimp only [A]
    omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_nonzero_mem_submodule A (by omega)
  have hm_le_UT := hmStar_le_UT u₀ hu₀_ne
  have hrk_u₀ := hrk_UT u₀ hu₀_mem
  have hmStar_pos : 1 ≤ mStar := by
    have hR_def : R = q - 1 := rfl
    omega
  have ht_eq : R - r = mStar - 1 := by
    have hR_def : R = q - 1 := rfl
    omega
  let B := leftKerVec (fun _ : Fin 1 => y)
  have hfin_B : Module.finrank L B = q - 1 := by
    have hnull := finrank_leftKerVec_add_rkVec (fun _ : Fin 1 => y)
    have hrk_y : rkVec (fun _ : Fin 1 => y) = 1 := by
      have hset : Set.range (fun _ : Fin 1 => y) = {y} := by ext z; simp
      have hspan_eq : spanVec (fun _ : Fin 1 => y) = L ∙ y := congrArg (Submodule.span L) hset
      rw [rkVec, congrArg (fun W : Submodule L (Fin q → L) => Module.finrank L W) hspan_eq,
        finrank_span_singleton hy]
    dsimp only [B]
    omega
  -- Second elimination at `u₀ ∈ A \ {0}`:
  let A₁' := leftKerVec (fun s : Fin 1 ⊕ Fin (R - r) =>
    match s with
    | Sum.inl _ => y
    | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀)
  have hfin_A₁' : q - mStar ≤ Module.finrank L A₁' := by
    have hnull := finrank_leftKerVec_add_rkVec (fun s : Fin 1 ⊕ Fin (R - r) =>
      match s with
      | Sum.inl _ => y
      | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀)
    have hcard_le : rkVec (fun s : Fin 1 ⊕ Fin (R - r) =>
        match s with
        | Sum.inl _ => y
        | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀) ≤ 1 + (R - r) := by
      let eSum : Fin (1 + (R - r)) ≃ Fin 1 ⊕ Fin (R - r) := finSumFinEquiv.symm
      have hset : Set.range (fun s : Fin 1 ⊕ Fin (R - r) =>
          match s with
          | Sum.inl _ => y
          | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀) =
          Set.range (fun k : Fin (1 + (R - r)) =>
            match eSum k with
            | Sum.inl _ => y
            | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀) := by
        ext w; constructor
        · rintro ⟨s, rfl⟩; exact ⟨eSum.symm s, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨eSum k, rfl⟩
      have hspan_eq := congrArg (Submodule.span L) hset
      calc rkVec (fun s : Fin 1 ⊕ Fin (R - r) =>
            match s with
            | Sum.inl _ => y
            | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀)
          = rkVec (fun k : Fin (1 + (R - r)) =>
            match eSum k with
            | Sum.inl _ => y
            | Sum.inr γ => (U' γ)ᵀ *ᵥ u₀) :=
            congrArg (fun W : Submodule L (Fin q → L) => Module.finrank L W) hspan_eq
        _ ≤ 1 + (R - r) := rkVec_le_card _
    dsimp only [A₁']
    omega
  have hbil_u₀ : ∀ x₁ ∈ A₁', ∀ x₂ x₃ : Fin q → L,
      (∑ β : Fin R, (x₃ ⬝ᵥ ((P β)ᵀ *ᵥ u₀)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
        (u₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃) := by
    intro x₁ hx₁ x₂ x₃
    have hx₁_y : x₁ ⬝ᵥ y = 0 := hx₁ (Sum.inl 0)
    have hev := hbil_sub u₀ hu₀_mem x₁ hx₁_y x₂ x₃
    have hU0 : (∑ γ : Fin (R - r), (u₀ ⬝ᵥ (U' γ *ᵥ x₁)) * (x₂ ⬝ᵥ (V' γ *ᵥ x₃))) = 0 := by
      refine sum_eq_zero fun γ _ => ?_
      rw [dot_mulVec_transpose, hx₁ (Sum.inr γ), zero_mul]
    rw [hU0, zero_add] at hev
    have hcongr : (∑ β : Fin R, (u₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
        ∑ β : Fin R, (x₃ ⬝ᵥ ((P β)ᵀ *ᵥ u₀)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁)) :=
      sum_congr rfl fun β _ => by rw [dot_mulVec_transpose]
    rwa [hcongr] at hev
  obtain ⟨j_u0, hju0⟩ := Function.ne_iff.mp hu₀_ne
  let x₂_dual : Fin q → L := Pi.single j_u0 (u₀ j_u0)⁻¹
  have hu₀_x₂ : u₀ ⬝ᵥ x₂_dual = 1 := by
    simp [x₂_dual, dotProduct, Pi.single_apply, mul_inv_cancel₀ hju0]
  have hA₁'_sub : A₁' ≤ spanVec (fun β : Fin R => (P β)ᵀ *ᵥ u₀) := by
    intro x₁ hx₁
    refine mem_spanVec_of_forall_leftKerVec fun x₃ hx₃ => ?_
    have hev := hbil_u₀ x₁ hx₁ x₂_dual x₃
    have h0 : (∑ β : Fin R, (x₃ ⬝ᵥ ((P β)ᵀ *ᵥ u₀)) * (x₂_dual ⬝ᵥ (Q β *ᵥ x₁))) = 0 :=
      sum_eq_zero fun β _ => by rw [hx₃ β, zero_mul]
    rw [h0, hu₀_x₂, one_mul] at hev
    exact hev.symm
  let r' := rkVec (fun β : Fin R => (P β)ᵀ *ᵥ u₀)
  have hr'_ge : q - mStar ≤ r' := hfin_A₁'.trans (Submodule.finrank_mono hA₁'_sub)
  have hr'_le_R : r' ≤ R := rkVec_le_card _
  obtain ⟨I', hI'_card, hI'_lin, hI'_span⟩ :=
    exists_basis_finset (fun β : Fin R => (P β)ᵀ *ᵥ u₀)
  let t' : ℕ := R - r'
  let J' : Finset (Fin R) := univ \ I'
  have hJ'_card : #J' = t' := by
    dsimp only [J', t']
    rw [card_sdiff, inter_eq_left.mpr (subset_univ I'), card_univ, Fintype.card_fin, hI'_card]
  let eJ' : Fin t' ≃ J' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ'_card])).symm
  have hexp' : ∀ δ : Fin t', ∃ mu : I' → L,
      (P (eJ' δ).val)ᵀ *ᵥ u₀ = ∑ β : I', mu β • ((P β.val)ᵀ *ᵥ u₀) := by
    intro δ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hI'_span (eJ' δ).val)
    exact ⟨c, hc.symm⟩
  choose mu hmu using hexp'
  let P_tilde (δ : Fin t') : Matrix (Fin q) (Fin q) L :=
    P (eJ' δ).val - ∑ β : I', mu δ β • P β.val
  let Q_tilde (β : I') : Matrix (Fin q) (Fin q) L :=
    Q β.val + ∑ δ : Fin t', mu δ β • Q (eJ' δ).val
  have hP_tilde_u₀ : ∀ δ : Fin t', (P_tilde δ)ᵀ *ᵥ u₀ = 0 := by
    intro δ
    dsimp only [P_tilde]
    rw [transpose_sub, sub_mulVec, hmu δ, transpose_sum, sum_mulVec]
    have hsm : (∑ β : I', (mu δ β • P β.val)ᵀ *ᵥ u₀) = ∑ β : I', mu δ β • ((P β.val)ᵀ *ᵥ u₀) :=
      sum_congr rfl fun β _ => by rw [transpose_smul, smul_mulVec_eq]
    rw [hsm, sub_self]
  have hsplit_B : ∀ (x₀ x₂ x₁ x₃ : Fin q → L),
      (∑ β : I', (x₀ ⬝ᵥ (P β.val *ᵥ x₃)) * (x₂ ⬝ᵥ (Q_tilde β *ᵥ x₁))) +
        (∑ δ : Fin t', (x₀ ⬝ᵥ (P_tilde δ *ᵥ x₃)) * (x₂ ⬝ᵥ (Q (eJ' δ).val *ᵥ x₁))) =
        ∑ β : Fin R, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁)) := by
    intro x₀ x₂ x₁ x₃
    have h1 : (∑ β : I', (x₀ ⬝ᵥ (P β.val *ᵥ x₃)) * (x₂ ⬝ᵥ (Q_tilde β *ᵥ x₁))) =
        ∑ β : I', ((x₂ ⬝ᵥ (Q β.val *ᵥ x₁)) +
          ∑ δ : Fin t', mu δ β * (x₂ ⬝ᵥ (Q (eJ' δ).val *ᵥ x₁))) * (x₀ ⬝ᵥ (P β.val *ᵥ x₃)) :=
      sum_congr rfl fun β _ => by
        dsimp only [Q_tilde]
        rw [add_mulVec, dotProduct_add, dot_sum_smul_mulVec, mul_comm]
    have h2 : (∑ δ : Fin t', (x₀ ⬝ᵥ (P_tilde δ *ᵥ x₃)) * (x₂ ⬝ᵥ (Q (eJ' δ).val *ᵥ x₁))) =
        ∑ δ : Fin t', (x₂ ⬝ᵥ (Q (eJ' δ).val *ᵥ x₁)) *
          ((x₀ ⬝ᵥ (P (eJ' δ).val *ᵥ x₃)) - ∑ β : I', mu δ β * (x₀ ⬝ᵥ (P β.val *ᵥ x₃))) :=
      sum_congr rfl fun δ _ => by
        dsimp only [P_tilde]
        rw [sub_mulVec, dotProduct_sub, dot_sum_smul_mulVec, mul_comm]
    have h3 : (∑ β : Fin R, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
        ∑ β : Fin R, (x₂ ⬝ᵥ (Q β *ᵥ x₁)) * (x₀ ⬝ᵥ (P β *ᵥ x₃)) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, h2, h3]
    exact finset_recomb_sum I' eJ' mu
      (fun β => x₂ ⬝ᵥ (Q β *ᵥ x₁)) (fun β => x₀ ⬝ᵥ (P β *ᵥ x₃))
  obtain ⟨w_dual, hw_dual⟩ := exists_dual_dotProduct_of_linearIndependent hI'_lin
  have hQ_tilde_col : ∀ x₁ ∈ A₁', ∀ β : I',
      Q_tilde β *ᵥ x₁ = (x₁ ⬝ᵥ w_dual β) • u₀ := by
    intro x₁ hx₁ β
    apply eq_of_sub_eq_zero
    refine eq_zero_of_forall_dotProduct_eq_zero fun x₂ => ?_
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hev := hbil_u₀ x₁ hx₁ x₂ (w_dual β)
    have hcongr : (∑ β' : Fin R, (w_dual β ⬝ᵥ ((P β')ᵀ *ᵥ u₀)) * (x₂ ⬝ᵥ (Q β' *ᵥ x₁))) =
        ∑ β' : Fin R, (u₀ ⬝ᵥ (P β' *ᵥ w_dual β)) * (x₂ ⬝ᵥ (Q β' *ᵥ x₁)) :=
      sum_congr rfl fun β' _ => by rw [← dot_mulVec_transpose]
    rw [hcongr, ← hsplit_B] at hev
    have hδ0 : (∑ δ : Fin t', (u₀ ⬝ᵥ (P_tilde δ *ᵥ w_dual β)) *
        (x₂ ⬝ᵥ (Q (eJ' δ).val *ᵥ x₁))) = 0 :=
      sum_eq_zero fun δ _ => by rw [dot_mulVec_transpose, hP_tilde_u₀ δ, dotProduct_zero, zero_mul]
    have hI_single : (∑ β' : I', (u₀ ⬝ᵥ (P β'.val *ᵥ w_dual β)) * (x₂ ⬝ᵥ (Q_tilde β' *ᵥ x₁))) =
        x₂ ⬝ᵥ (Q_tilde β *ᵥ x₁) := by
      have hcomm : (∑ β' : I', (u₀ ⬝ᵥ (P β'.val *ᵥ w_dual β)) * (x₂ ⬝ᵥ (Q_tilde β' *ᵥ x₁))) =
          ∑ β' : I', (x₂ ⬝ᵥ (Q_tilde β' *ᵥ x₁)) * (u₀ ⬝ᵥ (P β'.val *ᵥ w_dual β)) :=
        sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      exact sum_mul_indicator_eq _ _ β fun β' => by rw [dot_mulVec_transpose, hw_dual β β']
    rw [hI_single, hδ0, add_zero, dotProduct_comm u₀ x₂] at hev
    rw [hev]
    ring
  obtain ⟨x₁_0, hx₁_0_mem, hx₁_0_ne⟩ := exists_nonzero_mem_submodule A₁' (by omega)
  have hrk_Q_le : rkVec (fun β : Fin R => Q β *ᵥ x₁_0) ≤ 1 + t' := by
    have hsub : spanVec (fun β : Fin R => Q β *ᵥ x₁_0) ≤
        (L ∙ u₀) ⊔ spanVec (fun δ : Fin t' => Q (eJ' δ).val *ᵥ x₁_0) := by
      refine spanVec_le_sup_of_recomb I' eJ' mu (fun β => Q β *ᵥ x₁_0) u₀ fun β => ?_
      have hsm : (Q β.val *ᵥ x₁_0 + ∑ δ : Fin t', mu δ β • (Q (eJ' δ).val *ᵥ x₁_0)) =
          Q_tilde β *ᵥ x₁_0 := by
        dsimp only [Q_tilde]
        rw [add_mulVec, sum_mulVec]
        congr 1
        exact sum_congr rfl fun _ _ => (smul_mulVec_eq _ _ _).symm
      rw [hsm, hQ_tilde_col x₁_0 hx₁_0_mem β]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    exact (Submodule.finrank_mono hsub).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add (finrank_span_le_card ({u₀} : Set _)) (rkVec_le_card _)))
  have hm_le_Q := hmStar_le_Q x₁_0 hx₁_0_ne
  have hr'_eq : r' = q - mStar := by
    have ht'_def : t' = R - r' := rfl
    have hR_def : R = q - 1 := rfl
    omega
  have ht'_eq : t' = mStar - 1 := by
    have ht'_def : t' = R - r' := rfl
    have hR_def : R = q - 1 := rfl
    omega
  have h2mStar : 2 * mStar ≤ q := by
    have hm_PT : mStar ≤ r' := hmStar_le_PT u₀ hu₀_ne
    omega
  -- Part (2): Reduced split on `(q - mStar - 1) × (q - mStar)`:
  have hred_split :
      IsAsymTwoCutSplit L (q - mStar - 1) (q - mStar) (mStar - 1) (mStar - 1) := by
    let dX' : ℕ := q - mStar - 1
    let dY' : ℕ := q - mStar
    -- Build `u₀` + `e_0, ..., e_{dX'-1}` linearly independent in `A` via quotient by `L ∙ u₀`:
    let U0_sub : Submodule L A := L ∙ (⟨u₀, hu₀_mem⟩ : A)
    have hU0_fin : Module.finrank L U0_sub = 1 :=
      finrank_span_singleton (Subtype.coe_ne_coe.mp hu₀_ne)
    have hquot_fin : Module.finrank L (A ⧸ U0_sub) = dX' := by
      have hadd := Submodule.finrank_quotient_add_finrank U0_sub
      dsimp only [dX']
      omega
    let bQuot := Module.finBasis L (A ⧸ U0_sub)
    let eQ_idx : Fin dX' ≃ Fin (Module.finrank L (A ⧸ U0_sub)) :=
      Fintype.equivFinOfCardEq (by simp [hquot_fin])
    have hex_lift : ∀ i : Fin dX', ∃ a : A, Submodule.Quotient.mk a = bQuot (eQ_idx i) :=
      fun i => Submodule.Quotient.mk_surjective U0_sub (bQuot (eQ_idx i))
    choose aLift haLift using hex_lift
    let fullX : Option (Fin dX') → Fin q → L
      | none => u₀
      | some i => (aLift i).val
    have hfullX_lin : LinearIndependent L fullX := by
      rw [Fintype.linearIndependent_iff]
      intro c hc opt
      have hsumA : c none • (⟨u₀, hu₀_mem⟩ : A) + ∑ i : Fin dX', c (some i) • aLift i = 0 := by
        apply Subtype.ext
        have h1 : (c none • (⟨u₀, hu₀_mem⟩ : A) + ∑ i : Fin dX', c (some i) • aLift i).val =
            ∑ o : Option (Fin dX'), c o • fullX o := by
          rw [Fintype.sum_option]
          simp [fullX]
        rw [h1, hc]
        rfl
      have hquot0 : ∑ i : Fin dX', c (some i) • bQuot (eQ_idx i) = 0 := by
        have hmk := congrArg U0_sub.mkQ hsumA
        have hmk_u0 : U0_sub.mkQ ⟨u₀, hu₀_mem⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero U0_sub).mpr (Submodule.mem_span_singleton_self _)
        rw [map_add, map_smul, hmk_u0, smul_zero, zero_add, map_sum, map_zero] at hmk
        have hcongr : (∑ i : Fin dX', U0_sub.mkQ (c (some i) • aLift i)) =
            ∑ i : Fin dX', c (some i) • bQuot (eQ_idx i) :=
          sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c (some i) • ·) (haLift i)
        rwa [hcongr] at hmk
      have hc_some : ∀ i : Fin dX', c (some i) = 0 := by
        have hlin_b : LinearIndependent L (fun i : Fin dX' => bQuot (eQ_idx i)) :=
          bQuot.linearIndependent.comp eQ_idx eQ_idx.injective
        exact Fintype.linearIndependent_iff.mp hlin_b (fun i => c (some i)) hquot0
      cases opt with
      | some i => exact hc_some i
      | none =>
        have hsum0 : ∑ i : Fin dX', c (some i) • aLift i = 0 :=
          sum_eq_zero fun i _ => by rw [hc_some i, zero_smul]
        rw [hsum0, add_zero] at hsumA
        have hval := congrArg Subtype.val hsumA
        change c none • u₀ = 0 at hval
        exact (smul_eq_zero.mp hval).resolve_right hu₀_ne
    obtain ⟨zX, hzX⟩ := exists_dual_dotProduct_of_linearIndependent hfullX_lin
    obtain ⟨fY, hfY_mem, hfY_lin⟩ :=
      exists_linearIndependent_in_submodule A₁' (by omega)
    obtain ⟨zY, hzY⟩ := exists_dual_dotProduct_of_linearIndependent hfY_lin
    let e_t : Fin (mStar - 1) ≃ Fin (R - r) := finCongr ht_eq.symm
    let e_t' : Fin (mStar - 1) ≃ Fin t' := finCongr ht'_eq.symm
    refine ⟨fun γ i j => fullX (some i) ⬝ᵥ (U' (e_t γ) *ᵥ fY j),
      fun γ i' j' => zX (some i') ⬝ᵥ (V' (e_t γ) *ᵥ zY j'),
      fun δ i j' => fullX (some i) ⬝ᵥ (P_tilde (e_t' δ) *ᵥ zY j'),
      fun δ i' j => zX (some i') ⬝ᵥ (Q (eJ' (e_t' δ)).val *ᵥ fY j), fun i i' j j' => ?_⟩
    have hx₀_A : fullX (some i) ∈ A := (aLift i).property
    have hx₁_y : fY j ⬝ᵥ y = 0 := hfY_mem j (Sum.inl 0)
    have hx₂_u₀ : zX (some i') ⬝ᵥ u₀ = 0 := by
      simpa [fullX] using hzX (some i') none
    have hev := hbil_sub (fullX (some i)) hx₀_A (fY j) hx₁_y (zX (some i')) (zY j')
    rw [← hsplit_B] at hev
    have hI'0 : (∑ β : I', (fullX (some i) ⬝ᵥ (P β.val *ᵥ zY j')) *
        (zX (some i') ⬝ᵥ (Q_tilde β *ᵥ fY j))) = 0 := by
      refine sum_eq_zero fun β _ => ?_
      rw [hQ_tilde_col (fY j) (hfY_mem j) β, dotProduct_smul, hx₂_u₀, smul_eq_mul,
        mul_zero, mul_zero]
    rw [hI'0, zero_add] at hev
    have hsum1 : (∑ γ : Fin (mStar - 1),
        (fullX (some i) ⬝ᵥ (U' (e_t γ) *ᵥ fY j)) *
          (zX (some i') ⬝ᵥ (V' (e_t γ) *ᵥ zY j'))) =
        ∑ γ : Fin (R - r),
          (fullX (some i) ⬝ᵥ (U' γ *ᵥ fY j)) * (zX (some i') ⬝ᵥ (V' γ *ᵥ zY j')) :=
      Equiv.sum_comp e_t fun γ =>
        (fullX (some i) ⬝ᵥ (U' γ *ᵥ fY j)) * (zX (some i') ⬝ᵥ (V' γ *ᵥ zY j'))
    have hsum2 : (∑ δ : Fin (mStar - 1),
        (fullX (some i) ⬝ᵥ (P_tilde (e_t' δ) *ᵥ zY j')) *
          (zX (some i') ⬝ᵥ (Q (eJ' (e_t' δ)).val *ᵥ fY j))) =
        ∑ δ : Fin t',
          (fullX (some i) ⬝ᵥ (P_tilde δ *ᵥ zY j')) *
            (zX (some i') ⬝ᵥ (Q (eJ' δ).val *ᵥ fY j)) :=
      Equiv.sum_comp e_t' fun δ =>
        (fullX (some i) ⬝ᵥ (P_tilde δ *ᵥ zY j')) * (zX (some i') ⬝ᵥ (Q (eJ' δ).val *ᵥ fY j))
    rw [hsum1, hsum2, hev, dotProduct_comm (fullX (some i)), hzX (some i') (some i),
      dotProduct_comm (fY j), hzY j' j]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]
  refine ⟨mStar, hmStar_pos, h2mStar, hred_split, ?_⟩
  -- Part (3): Even half-rank case `q = 2 * m`, `mStar = m`, `3 ≤ m`:
  intro m hm3 hq_eq hm_eq
  have hfin_A_m : m ≤ Module.finrank L A := by omega
  have hfin_B_m : 2 * m - 1 ≤ Module.finrank L B := by omega
  obtain ⟨eA, heA_mem, heA_lin⟩ := exists_linearIndependent_in_submodule A hfin_A_m
  obtain ⟨eA_dual, heA_dual⟩ := exists_dual_dotProduct_of_linearIndependent heA_lin
  obtain ⟨bB, hbB_mem, hbB_lin⟩ := exists_linearIndependent_in_submodule B hfin_B_m
  obtain ⟨bB_dual, hbB_dual⟩ := exists_dual_dotProduct_of_linearIndependent hbB_lin
  let e_tm : Fin (m - 1) ≃ Fin (R - r) := finCongr (by omega)
  let e_Rm : Fin (2 * m - 1) ≃ Fin R := finCongr (by dsimp [R]; omega)
  let W (γ : Fin (m - 1)) : Matrix (Fin m) (Fin (2 * m - 1)) L :=
    Matrix.of fun i j => eA i ⬝ᵥ (U' (e_tm γ) *ᵥ bB j)
  let V_hat (γ : Fin (m - 1)) : Matrix (Fin m) (Fin (2 * m - 1)) L :=
    Matrix.of fun i' j' => eA_dual i' ⬝ᵥ (V' (e_tm γ) *ᵥ bB_dual j')
  let P_hat (β : Fin (2 * m - 1)) : Matrix (Fin m) (Fin (2 * m - 1)) L :=
    Matrix.of fun i j' => eA i ⬝ᵥ (P (e_Rm β) *ᵥ bB_dual j')
  let Q_hat (β : Fin (2 * m - 1)) : Matrix (Fin m) (Fin (2 * m - 1)) L :=
    Matrix.of fun i' j => eA_dual i' ⬝ᵥ (Q (e_Rm β) *ᵥ bB j)
  have hbil_hat : ∀ (x₀ x₂ : Fin m → L) (x₁ x₃ : Fin (2 * m - 1) → L),
      (∑ γ : Fin (m - 1), (x₀ ⬝ᵥ (W γ *ᵥ x₁)) * (x₂ ⬝ᵥ (V_hat γ *ᵥ x₃))) +
        (∑ β : Fin (2 * m - 1), (x₀ ⬝ᵥ (P_hat β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q_hat β *ᵥ x₁))) =
        (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃) := by
    refine bilinear_of_coord_split fun i i' j j' => ?_
    dsimp only [W, V_hat, P_hat, Q_hat, Matrix.of_apply]
    have h1 := Equiv.sum_comp e_tm fun γ =>
      (eA i ⬝ᵥ (U' γ *ᵥ bB j)) * (eA_dual i' ⬝ᵥ (V' γ *ᵥ bB_dual j'))
    have h2 := Equiv.sum_comp e_Rm fun β =>
      (eA i ⬝ᵥ (P β *ᵥ bB_dual j')) * (eA_dual i' ⬝ᵥ (Q β *ᵥ bB j))
    rw [h1, h2, hbil_sub (eA i) (heA_mem i) (bB j) (hbB_mem j 0) (eA_dual i') (bB_dual j'),
      dotProduct_comm (eA i), heA_dual i' i, dotProduct_comm (bB j), hbB_dual j' j]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]
  refine ⟨W, V_hat, P_hat, Q_hat, hbil_hat, ?_, ?_⟩
  · -- (ii) Left-independence of `{(W γ)ᵀ *ᵥ c}_{γ < m - 1}` for every `c ≠ 0`:
    intro c hc_ne
    by_contra hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨lam_c, hsum0, γ₀, hγ₀⟩ := hdep
    let x₀_c : Fin q → L := ∑ i : Fin m, c i • eA i
    have hx₀_A : x₀_c ∈ A := sum_mem fun i _ => Submodule.smul_mem _ _ (heA_mem i)
    have hx₀_ne : x₀_c ≠ 0 := fun h0 =>
      hc_ne (funext fun i => Fintype.linearIndependent_iff.mp heA_lin c h0 i)
    let z_vec : Fin q → L := ∑ γ : Fin (m - 1), lam_c γ • ((U' (e_tm γ))ᵀ *ᵥ x₀_c)
    have hz_orth : ∀ w ∈ B, z_vec ⬝ᵥ w = 0 := by
      have hspan_B : Submodule.span L (Set.range bB) = B := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hbB_mem j
        · exact Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hbB_mem j))
            (by rw [finrank_span_eq_card hbB_lin, Fintype.card_fin]; omega) |>.ge
      intro w hw
      rw [← hspan_B] at hw
      refine Submodule.span_induction (p := fun u _ => z_vec ⬝ᵥ u = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        have hj0 := congrFun hsum0 j
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec,
          transpose_apply, W, Matrix.of_apply] at hj0
        have heq : z_vec ⬝ᵥ bB j = ∑ γ : Fin (m - 1), lam_c γ *
            ((fun i => eA i ⬝ᵥ (U' (e_tm γ) *ᵥ bB j)) ⬝ᵥ c) := by
          dsimp only [z_vec, x₀_c]
          rw [sum_dotProduct]
          refine sum_congr rfl fun γ _ => ?_
          rw [smul_dotProduct, dotProduct_comm _ (bB j), ← dot_mulVec_transpose,
            sum_dotProduct, smul_eq_mul]
          congr 1
          change ∑ i : Fin m, (c i • eA i) ⬝ᵥ (U' (e_tm γ) *ᵥ bB j) =
            ∑ i : Fin m, (eA i ⬝ᵥ (U' (e_tm γ) *ᵥ bB j)) * c i
          exact sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul, mul_comm]
        exact heq.trans hj0
      · exact dotProduct_zero z_vec
      · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
      · intro s a _ ha; rw [dotProduct_smul, ha, smul_eq_mul, mul_zero]
    -- Since `B = leftKerVec (fun _ : Fin 1 => y)`, `z_vec ∈ span {y}`:
    have hz_in_y : z_vec ∈ L ∙ y := by
      have hmem := mem_spanVec_of_forall_leftKerVec (v := fun _ : Fin 1 => y) fun w hw =>
        hz_orth w hw
      have hset : Set.range (fun _ : Fin 1 => y) = {y} := by ext u; simp
      dsimp only [spanVec] at hmem
      rwa [hset] at hmem
    -- Therefore `(U' (e_tm γ₀))ᵀ *ᵥ x₀_c` lies in `(L ∙ y) ⊔ span_{γ ≠ γ₀}`:
    let restIdx := univ.erase γ₀
    let restSpan : Submodule L (Fin q → L) :=
      Submodule.span L ((fun γ : Fin (m - 1) => (U' (e_tm γ))ᵀ *ᵥ x₀_c) '' (restIdx : Set _))
    have hγ₀_in : (U' (e_tm γ₀))ᵀ *ᵥ x₀_c ∈ (L ∙ y) ⊔ restSpan := by
      have hsplit_z : z_vec = lam_c γ₀ • ((U' (e_tm γ₀))ᵀ *ᵥ x₀_c) +
          ∑ γ ∈ restIdx, lam_c γ • ((U' (e_tm γ))ᵀ *ᵥ x₀_c) := by
        dsimp only [z_vec]
        rw [← add_sum_erase _ _ (mem_univ γ₀)]
      have hsolve : (U' (e_tm γ₀))ᵀ *ᵥ x₀_c = (lam_c γ₀)⁻¹ • z_vec -
          (lam_c γ₀)⁻¹ • ∑ γ ∈ restIdx, lam_c γ • ((U' (e_tm γ))ᵀ *ᵥ x₀_c) := by
        rw [hsplit_z, smul_add, inv_smul_smul₀ hγ₀, add_sub_cancel_right]
      rw [hsolve]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ hz_in_y)
      · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ (sum_mem fun γ hγ => ?_))
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, rfl⟩)
    have hU'_le : spanVec (fun δ : Fin (R - r) => (U' δ)ᵀ *ᵥ x₀_c) ≤ (L ∙ y) ⊔ restSpan := by
      rw [spanVec, Submodule.span_le]
      rintro _ ⟨δ, rfl⟩
      let γ := e_tm.symm δ
      have he_γ : e_tm γ = δ := e_tm.apply_symm_apply δ
      rw [← he_γ]
      by_cases hγ : γ = γ₀
      · rw [hγ]; exact hγ₀_in
      · exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨γ, mem_erase.mpr ⟨hγ, mem_univ γ⟩, rfl⟩)
    have htot_sub : spanVec (fun α : Fin R => (U α)ᵀ *ᵥ x₀_c) ≤ (L ∙ y) ⊔ restSpan :=
      (hspan_UT x₀_c hx₀_A).trans (sup_le le_sup_left hU'_le)
    have hrest_dim : Module.finrank L restSpan ≤ m - 2 := by
      have hcard_rest : #restIdx = m - 2 := by
        dsimp only [restIdx]
        rw [card_erase_of_mem (mem_univ γ₀), card_univ, Fintype.card_fin]
        omega
      let er : Fin (m - 2) ≃ restIdx :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_rest])).symm
      have hset : ((fun γ : Fin (m - 1) => (U' (e_tm γ))ᵀ *ᵥ x₀_c) '' (restIdx : Set _)) =
          Set.range (fun k : Fin (m - 2) => (U' (e_tm (er k).val))ᵀ *ᵥ x₀_c) := by
        ext w; constructor
        · rintro ⟨γ, hγ, rfl⟩; exact ⟨er.symm ⟨γ, hγ⟩, by simp⟩
        · rintro ⟨k, rfl⟩; exact ⟨(er k).val, (er k).property, rfl⟩
      have hspan_eq_r := congrArg (Submodule.span L) hset
      calc Module.finrank L restSpan
          = rkVec (fun k : Fin (m - 2) => (U' (e_tm (er k).val))ᵀ *ᵥ x₀_c) :=
            congrArg (fun W : Submodule L (Fin q → L) => Module.finrank L W) hspan_eq_r
        _ ≤ m - 2 := rkVec_le_card _
    have hrk_lt : rkVec (fun α : Fin R => (U α)ᵀ *ᵥ x₀_c) ≤ 1 + (m - 2) :=
      (Submodule.finrank_mono htot_sub).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (Nat.add_le_add (finrank_span_le_card ({y} : Set _)) hrest_dim))
    have hm_le := hmStar_le_UT x₀_c hx₀_ne
    omega
  · -- (iii) Trivial common right kernel of `W` for `3 ≤ m`:
    intro v hv_ker
    by_contra hv_ne
    -- Apply `propagator_elimination` to cut-swapped `(P_hat, Q_hat, W, V_hat)` at `v ≠ 0`:
    have hbil_swap : ∀ (x₀ x₂ : Fin m → L) (x₁ x₃ : Fin (2 * m - 1) → L),
        (∑ β : Fin (2 * m - 1), (x₀ ⬝ᵥ (P_hat β *ᵥ x₁)) * (x₂ ⬝ᵥ (Q_hat β *ᵥ x₃))) +
          (∑ γ : Fin (m - 1), (x₀ ⬝ᵥ (W γ *ᵥ x₃)) * (x₂ ⬝ᵥ (V_hat γ *ᵥ x₁))) =
          (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃) := by
      intro x₀ x₂ x₁ x₃
      rw [add_comm, hbil_hat x₀ x₂ x₃ x₁, dotProduct_comm x₃ x₁]
    obtain ⟨hm_le_rkQ, P', Q', _, _, hbil_v⟩ := propagator_elimination hbil_swap hv_ne
    have hrkW0 : rkVec (fun γ : Fin (m - 1) => W γ *ᵥ v) = 0 := by
      have hset : Submodule.span L (Set.range fun γ : Fin (m - 1) => W γ *ᵥ v) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨γ, rfl⟩
        exact hv_ker γ
      exact (congrArg (fun S : Submodule L (Fin m → L) => Module.finrank L S) hset).trans
        (finrank_bot L (Fin m → L))
    rw [hrkW0, zero_add] at hm_le_rkQ
    let tQ : ℕ := (2 * m - 1) - rkVec (fun β : Fin (2 * m - 1) => Q_hat β *ᵥ v)
    have htQ_le : tQ ≤ m - 1 := by dsimp only [tQ]; omega
    let Bv := leftKerVec (fun _ : Fin 1 => v)
    have hfin_Bv : 2 * m - 2 ≤ Module.finrank L Bv := by
      have hnull := finrank_leftKerVec_add_rkVec (fun _ : Fin 1 => v)
      have hrk_v : rkVec (fun _ : Fin 1 => v) ≤ 1 := rkVec_le_card _
      dsimp only [Bv]
      omega
    obtain ⟨fBv, hfBv_mem, hfBv_lin⟩ := exists_linearIndependent_in_submodule Bv hfin_Bv
    obtain ⟨zBv, hzBv⟩ := exists_dual_dotProduct_of_linearIndependent hfBv_lin
    have hsplit_m : IsAsymTwoCutSplit L m (2 * m - 2) tQ (m - 1) := by
      refine ⟨fun δ i j => Pi.single i (1 : L) ⬝ᵥ (P' δ *ᵥ fBv j),
        fun δ i' j' => Pi.single i' (1 : L) ⬝ᵥ (Q' δ *ᵥ zBv j'),
        fun γ i j' => Pi.single i (1 : L) ⬝ᵥ (W γ *ᵥ zBv j'),
        fun γ i' j => Pi.single i' (1 : L) ⬝ᵥ (V_hat γ *ᵥ fBv j), fun i i' j j' => ?_⟩
      have hx₀_mem : Pi.single i (1 : L) ∈ leftKerVec (fun γ : Fin (m - 1) => W γ *ᵥ v) :=
        fun γ => by dsimp only; rw [hv_ker γ, dotProduct_zero]
      have hev := hbil_v (Pi.single i (1 : L)) hx₀_mem (fBv j) (hfBv_mem j 0)
        (Pi.single i' (1 : L)) (zBv j')
      rw [hev]
      have hdi : (Pi.single i (1 : L)) ⬝ᵥ (Pi.single i' (1 : L)) = if i = i' then 1 else 0 := by
        simp [dotProduct, Pi.single_apply, eq_comm]
      rw [hdi, dotProduct_comm (fBv j), hzBv j' j]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]
    have hsym_m : twoCutCrossingRank L m (2 * m - 2) ≤ m - 1 :=
      twoCutCrossingRank_le_iff.mpr (hsplit_m.mono_rank htQ_le le_rfl)
    have hmin_m : min m (2 * m - 2) ≤ twoCutCrossingRank L m (2 * m - 2) :=
      min_le_twoCutCrossingRank_of_ne L (by omega)
    rw [min_eq_left (by omega)] at hmin_m
    omega

private theorem not_isAsymTwoCutSplit_succ_sub_one {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsAsymTwoCutSplit K m (m + 1) (m - 1) (m - 1) := by
  intro hsub
  have hrk_le : twoCutCrossingRank K m (m + 1) ≤ m - 1 :=
    twoCutCrossingRank_le_iff.mpr hsub
  have hrk_ge : min m (m + 1) ≤ twoCutCrossingRank K m (m + 1) :=
    min_le_twoCutCrossingRank_of_ne K (by omega)
  rw [min_eq_left (Nat.le_succ m)] at hrk_ge
  omega

/-- **Universal all-field odd diagonal crossing-rank lower bound** (original to this
formalization): for every field `K` (including `ZMod 2`) and every `k : ℕ`,
`2 * k + 1 ≤ twoCutCrossingRank K (2 * k + 1) (2 * k + 1)`. -/
theorem odd_le_twoCutCrossingRank (K : Type*) [Field K] (k : ℕ) :
    2 * k + 1 ≤ twoCutCrossingRank K (2 * k + 1) (2 * k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [twoCutCrossingRank_one_one]
  · by_contra! hlt
    let L := AlgebraicClosure K
    have hL_le : twoCutCrossingRank L (2 * k + 1) (2 * k + 1) ≤ 2 * k :=
      (twoCutCrossingRank_le_of_ringHom (algebraMap K L) (2 * k + 1) (2 * k + 1)).trans
        (by omega : twoCutCrossingRank K (2 * k + 1) (2 * k + 1) ≤ 2 * k)
    have hsplitL : IsAsymTwoCutSplit L (2 * k + 1) (2 * k + 1) (2 * k) (2 * k) :=
      twoCutCrossingRank_le_iff.mp hL_le
    obtain ⟨mStar, hm1, h2m, hred, _⟩ :=
      minimal_rank_diag_reduction (q := 2 * k + 1) (by omega) hsplitL
    exact not_isAsymTwoCutSplit_succ_sub_one hm1 (hred.anti_dim (by omega) (by omega))

/-- Exact crossing rank `twoCutCrossingRank K 3 3 = 3` over every field `K`. -/
theorem twoCutCrossingRank_three_three (K : Type*) [Field K] :
    twoCutCrossingRank K 3 3 = 3 :=
  le_antisymm
    (twoCutCrossingRank_le_iff.mpr
      ((isAsymTwoCutSplit_three_three_one_three K).mono_rank (by decide) le_rfl))
    (odd_le_twoCutCrossingRank K 1)

end OddDiagonal

/-! ### Section 4: Exact all-field `8 × 8` crossing rank (`twoCutCrossingRank K 8 8 = 8`) -/

section EightByEight

/-- Self-contained bilinear-annihilator rank bound: if `(U, V, P, Q)` witnesses an `(rA, rB)`
crossing split of `dX × dY` over `L` and tuples `X : Fin a → Fin k → Fin dX → L`,
`Y : Fin b → Fin k → Fin dY → L` annihilate all Cut-B matrices `P γ`, then the `(b * dX) × (a * dY)`
contraction matrix `H ((β, i'), (α, j)) = ∑ c, X α c i' * Y β c j` factors through `Fin k × Fin rA`
and hence satisfies `H.rank ≤ k * rA`. -/
private theorem bilinear_annihilator_rank_le {L : Type*} [Field L] {dX dY rA rB a b k : ℕ}
    {U V : Fin rA → Matrix (Fin dX) (Fin dY) L}
    {P Q : Fin rB → Matrix (Fin dX) (Fin dY) L}
    (hbil : ∀ (x₀ x₂ : Fin dX → L) (x₁ x₃ : Fin dY → L),
      (∑ α : Fin rA, (x₀ ⬝ᵥ (U α *ᵥ x₁)) * (x₂ ⬝ᵥ (V α *ᵥ x₃))) +
        (∑ β : Fin rB, (x₀ ⬝ᵥ (P β *ᵥ x₃)) * (x₂ ⬝ᵥ (Q β *ᵥ x₁))) =
        (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃))
    (X : Fin a → Fin k → Fin dX → L) (Y : Fin b → Fin k → Fin dY → L)
    (hann : ∀ (α : Fin a) (β : Fin b) (γ : Fin rB),
      ∑ c : Fin k, (X α c ⬝ᵥ (P γ *ᵥ Y β c)) = 0) :
    (Matrix.of fun (row : Fin b × Fin dX) (col : Fin a × Fin dY) =>
      ∑ c : Fin k, X col.1 c row.2 * Y row.1 c col.2).rank ≤ k * rA := by
  let M₁ : Matrix (Fin b × Fin dX) (Fin k × Fin rA) L :=
    Matrix.of fun row mid => (Pi.single row.2 (1 : L)) ⬝ᵥ (V mid.2 *ᵥ Y row.1 mid.1)
  let M₂ : Matrix (Fin k × Fin rA) (Fin a × Fin dY) L :=
    Matrix.of fun mid col => X col.1 mid.1 ⬝ᵥ (U mid.2 *ᵥ Pi.single col.2 (1 : L))
  have hH_eq : (Matrix.of fun (row : Fin b × Fin dX) (col : Fin a × Fin dY) =>
      ∑ c : Fin k, X col.1 c row.2 * Y row.1 c col.2) = M₁ * M₂ := by
    classical
    ext ⟨β, i'⟩ ⟨α, j⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, M₁, M₂]
    have hsum_c : (∑ c : Fin k, X α c i' * Y β c j) =
        ∑ c : Fin k, ((X α c ⬝ᵥ Pi.single i' (1 : L)) * (Pi.single j (1 : L) ⬝ᵥ Y β c)) := by
      refine sum_congr rfl fun c _ => ?_
      simp [dotProduct, Pi.single_apply]
    rw [hsum_c]
    have hstep : ∀ c : Fin k,
        (X α c ⬝ᵥ Pi.single i' (1 : L)) * (Pi.single j (1 : L) ⬝ᵥ Y β c) =
          (∑ γ : Fin rA, ((Pi.single i' (1 : L)) ⬝ᵥ (V γ *ᵥ Y β c)) *
              (X α c ⬝ᵥ (U γ *ᵥ Pi.single j (1 : L)))) +
            ∑ δ : Fin rB, (X α c ⬝ᵥ (P δ *ᵥ Y β c)) *
              ((Pi.single i' (1 : L)) ⬝ᵥ (Q δ *ᵥ Pi.single j (1 : L))) := by
      intro c
      rw [← hbil (X α c) (Pi.single i' (1 : L)) (Pi.single j (1 : L)) (Y β c)]
      congr 1
      exact sum_congr rfl fun γ _ => mul_comm _ _
    simp_rw [hstep]
    rw [sum_add_distrib]
    have hB0 : (∑ c : Fin k, ∑ δ : Fin rB,
        (X α c ⬝ᵥ (P δ *ᵥ Y β c)) * ((Pi.single i' (1 : L)) ⬝ᵥ (Q δ *ᵥ Pi.single j (1 : L)))) =
        0 := by
      rw [sum_comm]
      refine sum_eq_zero fun δ _ => ?_
      rw [← sum_mul, hann α β δ, zero_mul]
    rw [hB0, add_zero, Fintype.sum_prod_type]
  rw [hH_eq]
  exact (Matrix.rank_mul_le_left M₁ M₂).trans
    ((Matrix.rank_le_card_width M₁).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]))

private theorem exists_col_subbasis_of_rank_eq {K : Type*} [Field K] {m n k : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (hrk : M.rank = k) :
    ∃ σ : Fin k → Fin n, LinearIndependent K (fun s : Fin k => M.col (σ s)) := by
  obtain ⟨I, hcard, hlin, _⟩ := exists_basis_finset M.col
  have hk : #I = k := hcard.trans ((Matrix.finrank_span_range_col M).trans hrk)
  let e : Fin k ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk])).symm
  exact ⟨fun s => (e s).val, hlin.comp e e.injective⟩

private theorem eight_eight_caseA_false {L : Type*} [Field L]
    (u w : Fin 5 → Fin 7 → L)
    {H : Matrix (Fin 5 × Fin 4) (Fin 3 × Fin 7) L}
    (hH_def : ∀ (row : Fin 5 × Fin 4) (col : Fin 3 × Fin 7),
      H row col =
        (if row.2 = ⟨col.1.val, by omega⟩ then (1 : L) else 0) * u row.1 col.2 +
        (if row.2 = ⟨col.1.val + 1, by omega⟩ then (1 : L) else 0) * w row.1 col.2)
    (hH_rank : H.rank ≤ 14)
    {lam mu : L} (h_ne : lam ≠ 0 ∨ mu ≠ 0)
    (hF_lin : LinearIndependent L (fun β : Fin 5 => lam • u β + mu • w β)) : False := by
  classical
  let F : Matrix (Fin 5) (Fin 7) L := Matrix.of fun β j => lam * u β j + mu * w β j
  have hF_rank : F.rank = 5 := by
    have hT : Fᵀ.rank = F.rank := Matrix.rank_transpose F
    rw [← hT, ← Matrix.finrank_span_range_col]
    have hcol : Fᵀ.col = fun β : Fin 5 => lam • u β + mu • w β := by
      ext β j; simp [F, Matrix.col_apply]
    rw [hcol, finrank_span_eq_card hF_lin, Fintype.card_fin]
  obtain ⟨σ, hσ_lin⟩ := exists_col_subbasis_of_rank_eq hF_rank
  let F_hat : Matrix (Fin 5) (Fin 5) L := F.submatrix id σ
  let U_hat : Matrix (Fin 5) (Fin 5) L := Matrix.of fun β s => u β (σ s)
  let W_hat : Matrix (Fin 5) (Fin 5) L := Matrix.of fun β s => w β (σ s)
  have hF_hat_inj : Function.Injective (mulVecLin F_hat) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hcomb : ∑ s : Fin 5, z s • F.col (σ s) = 0 := by
      ext β
      have hβ := congrFun (LinearMap.mem_ker.mp hz) β
      simpa [Finset.sum_apply, mulVec, dotProduct, F_hat, mul_comm] using hβ
    exact funext (Fintype.linearIndependent_iff.mp hσ_lin z hcomb)
  let eF : (Fin 5 → L) ≃ₗ[L] (Fin 5 → L) :=
    LinearEquiv.ofInjectiveEndo (mulVecLin F_hat) hF_hat_inj
  let fA : Module.End L (Fin 5 → L) := eF.symm.toLinearMap.comp (mulVecLin U_hat)
  let fB : Module.End L (Fin 5 → L) := eF.symm.toLinearMap.comp (mulVecLin W_hat)
  have hid_AB : ∀ v : Fin 5 → L, lam • fA v + mu • fB v = v := by
    intro v
    apply eF.injective
    simp only [map_add, map_smul, fA, fB, LinearMap.comp_apply]
    change lam • eF (eF.symm (U_hat *ᵥ v)) + mu • eF (eF.symm (W_hat *ᵥ v)) = eF v
    rw [eF.apply_symm_apply, eF.apply_symm_apply]
    change lam • (U_hat *ᵥ v) + mu • (W_hat *ᵥ v) = F_hat *ᵥ v
    ext β
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F_hat, submatrix_apply, id_eq, F,
      U_hat, W_hat, Matrix.of_apply, mulVec, dotProduct, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hcomm_AB : ∀ v : Fin 5 → L, fA (fB v) = fB (fA v) := by
    intro v
    rcases h_ne with hlam | hmu
    · have hfA_eq : ∀ x, fA x = lam⁻¹ • (x - mu • fB x) := fun x => by
        have h := hid_AB x
        have hsub : lam • fA x = x - mu • fB x := eq_sub_of_add_eq h
        rw [← hsub, inv_smul_smul₀ hlam]
      rw [hfA_eq (fB v), hfA_eq v, map_smul, map_sub, map_smul]
    · have hfB_eq : ∀ x, fB x = mu⁻¹ • (x - lam • fA x) := fun x => by
        have h := hid_AB x
        have hsub : mu • fB x = x - lam • fA x := eq_sub_of_add_eq' h
        rw [← hsub, inv_smul_smul₀ hmu]
      rw [hfB_eq v, hfB_eq (fA v), map_smul, map_sub, map_smul]
  have h15_lin : LinearIndependent L (fun p : Fin 3 × Fin 5 => H.col (p.1, σ p.2)) := by
    rw [Fintype.linearIndependent_iff]
    intro z hz
    let z0 : Fin 5 → L := fun s => z (0, s)
    let z1 : Fin 5 → L := fun s => z (1, s)
    let z2 : Fin 5 → L := fun s => z (2, s)
    have hrow : ∀ (β : Fin 5) (i : Fin 4),
        ∑ α : Fin 3, ∑ s : Fin 5, z (α, s) * H (β, i) (α, σ s) = 0 := by
      intro β i
      have h := congrFun hz (β, i)
      simpa [Finset.sum_apply, Fintype.sum_prod_type, H.col_apply] using h
    have hUz0 : U_hat *ᵥ z0 = 0 := by
      ext β
      have h := hrow β 0
      rw [Fin.sum_univ_three] at h
      simpa [hH_def, U_hat, z0, mulVec, dotProduct, mul_comm] using h
    have hWz0_Uz1 : W_hat *ᵥ z0 + U_hat *ᵥ z1 = 0 := by
      ext β
      have h := hrow β 1
      rw [Fin.sum_univ_three] at h
      simpa [hH_def, U_hat, W_hat, z0, z1, mulVec, dotProduct, mul_comm] using h
    have hWz1_Uz2 : W_hat *ᵥ z1 + U_hat *ᵥ z2 = 0 := by
      ext β
      have h := hrow β 2
      rw [Fin.sum_univ_three] at h
      simpa [hH_def, U_hat, W_hat, z1, z2, mulVec, dotProduct, mul_comm] using h
    have hWz2 : W_hat *ᵥ z2 = 0 := by
      ext β
      have h := hrow β 3
      rw [Fin.sum_univ_three] at h
      simpa [hH_def, W_hat, z2, mulVec, dotProduct, mul_comm] using h
    have hfAz0 : fA z0 = 0 := by simp [fA, hUz0]
    have hfAz1 : fA z1 = -fB z0 := eq_neg_of_add_eq_zero_right (by
      have := congrArg eF.symm hWz0_Uz1
      simpa [fA, fB] using this)
    have hfAz2 : fA z2 = -fB z1 := eq_neg_of_add_eq_zero_right (by
      have := congrArg eF.symm hWz1_Uz2
      simpa [fA, fB] using this)
    have hfBz2 : fB z2 = 0 := by simp [fB, hWz2]
    have hfB3_z0 : fB (fB (fB z0)) = 0 := by
      have h1 : fB z0 = -fA z1 := by rw [hfAz1, neg_neg]
      have h2 : fB z1 = -fA z2 := by rw [hfAz2, neg_neg]
      rw [h1, map_neg, map_neg, ← hcomm_AB, h2, map_neg, map_neg, neg_neg,
        ← hcomm_AB, ← hcomm_AB, hfBz2, map_zero, map_zero]
    have hfA_Bz0 : fA (fB z0) = 0 := by rw [hcomm_AB, hfAz0, map_zero]
    have hfA_B2z0 : fA (fB (fB z0)) = 0 := by rw [hcomm_AB, hfA_Bz0, map_zero]
    have hfB2_z0 : fB (fB z0) = 0 := by
      rw [← hid_AB (fB (fB z0)), hfA_B2z0, hfB3_z0, smul_zero, smul_zero, add_zero]
    have hfB_z0 : fB z0 = 0 := by
      rw [← hid_AB (fB z0), hfA_Bz0, hfB2_z0, smul_zero, smul_zero, add_zero]
    have hz0_eq : z0 = 0 := by
      rw [← hid_AB z0, hfAz0, hfB_z0, smul_zero, smul_zero, add_zero]
    have hfAz1_0 : fA z1 = 0 := by rw [hfAz1, hfB_z0, neg_zero]
    have hfA_Bz1 : fA (fB z1) = 0 := by rw [hcomm_AB, hfAz1_0, map_zero]
    have hfB2_z1 : fB (fB z1) = 0 := by
      have h2 : fB z1 = -fA z2 := by rw [hfAz2, neg_neg]
      rw [h2, map_neg, ← hcomm_AB, hfBz2, map_zero, neg_zero]
    have hfB_z1 : fB z1 = 0 := by
      rw [← hid_AB (fB z1), hfA_Bz1, hfB2_z1, smul_zero, smul_zero, add_zero]
    have hz1_eq : z1 = 0 := by
      rw [← hid_AB z1, hfAz1_0, hfB_z1, smul_zero, smul_zero, add_zero]
    have hfAz2_0 : fA z2 = 0 := by rw [hfAz2, hfB_z1, neg_zero]
    have hz2_eq : z2 = 0 := by
      rw [← hid_AB z2, hfAz2_0, hfBz2, smul_zero, smul_zero, add_zero]
    rintro ⟨α, s⟩
    fin_cases α
    · exact congrFun hz0_eq s
    · exact congrFun hz1_eq s
    · exact congrFun hz2_eq s
  have h15_le : 15 ≤ H.rank := by
    rw [← Matrix.finrank_span_range_col]
    have hsub : Submodule.span L (Set.range fun p : Fin 3 × Fin 5 => H.col (p.1, σ p.2)) ≤
        Submodule.span L (Set.range H.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨(p.1, σ p.2), rfl⟩
    have hcard : Module.finrank L
        (Submodule.span L (Set.range fun p : Fin 3 × Fin 5 => H.col (p.1, σ p.2))) = 15 := by
      rw [finrank_span_eq_card h15_lin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard ▸ Submodule.finrank_mono hsub
  omega

private theorem eight_eight_exists_poly_syzygy {L : Type*} [Field L] [IsAlgClosed L]
    (u w : Fin 5 → Fin 7 → L)
    (hCaseB : ∀ lam mu : L, lam ≠ 0 ∨ mu ≠ 0 →
      ¬ LinearIndependent L (fun β : Fin 5 => lam • u β + mu • w β)) :
    ∃ q : Fin 5 → Polynomial L, q ≠ 0 ∧ ∀ j : Fin 7,
      (∑ β : Fin 5, q β * Polynomial.C (u β j)) =
        Polynomial.X * ∑ β : Fin 5, q β * Polynomial.C (w β j) := by
  classical
  by_contra hno_q
  let A_poly : Matrix (Fin 7) (Fin 5) (Polynomial L) :=
    Matrix.of fun j β => Polynomial.C (u β j) - Polynomial.X * Polynomial.C (w β j)
  let K_X := RatFunc L
  let A_X : Matrix (Fin 7) (Fin 5) K_X := A_poly.map (algebraMap (Polynomial L) K_X)
  have hAX_lin : LinearIndependent K_X A_X.col := by
    by_contra hdep_X
    rw [Fintype.not_linearIndependent_iff] at hdep_X
    obtain ⟨r, hr0, β₀, hβ₀⟩ := hdep_X
    obtain ⟨d, hd⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial L)) r
    choose q hq using hd
    apply hno_q
    refine ⟨q, ?_, ?_⟩
    · intro hq0
      have hqβ0 : q β₀ = 0 := congrFun hq0 β₀
      have hd_ne : (d : Polynomial L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
      have halg_d : algebraMap (Polynomial L) K_X (d : Polynomial L) ≠ 0 := fun hd0 =>
        hd_ne (IsFractionRing.injective (Polynomial L) K_X (hd0.trans (map_zero _).symm))
      have hsmul : (d : Polynomial L) • r β₀ = 0 := by rw [← hq β₀, hqβ0, map_zero]
      rw [Algebra.smul_def] at hsmul
      exact (mul_eq_zero.mp hsmul).elim halg_d hβ₀
    · intro j
      have hj0 := congrFun hr0 j
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A_X,
        Matrix.col_apply, Matrix.map_apply, A_poly, Matrix.of_apply] at hj0
      have hmul_d : algebraMap (Polynomial L) K_X (d : Polynomial L) *
          (∑ β : Fin 5, r β * (algebraMap (Polynomial L) K_X)
            (Polynomial.C (u β j) - Polynomial.X * Polynomial.C (w β j))) = 0 := by
        rw [hj0, mul_zero]
      rw [mul_sum] at hmul_d
      have hcongr : (∑ β : Fin 5, algebraMap (Polynomial L) K_X (d : Polynomial L) *
            (r β * (algebraMap (Polynomial L) K_X)
              (Polynomial.C (u β j) - Polynomial.X * Polynomial.C (w β j)))) =
          (algebraMap (Polynomial L) K_X)
            ((∑ β : Fin 5, q β * Polynomial.C (u β j)) -
              Polynomial.X * ∑ β : Fin 5, q β * Polynomial.C (w β j)) := by
        rw [map_sub, map_mul, map_sum, map_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun β _ => ?_
        have hqβ := hq β
        rw [Algebra.smul_def] at hqβ
        rw [← mul_assoc, ← hqβ, map_sub, map_mul, map_mul, map_mul]
        ring
      rw [hcongr] at hmul_d
      exact sub_eq_zero.mp (IsFractionRing.injective (Polynomial L) K_X
        (hmul_d.trans (map_zero _).symm))
  have hAXT_rank : A_Xᵀ.rank = 5 := by
    rw [Matrix.rank_transpose, ← Matrix.finrank_span_range_col, finrank_span_eq_card hAX_lin,
      Fintype.card_fin]
  obtain ⟨rows, hBX_rows_lin⟩ := exists_col_subbasis_of_rank_eq hAXT_rank
  let B_poly : Matrix (Fin 5) (Fin 5) (Polynomial L) := A_poly.submatrix rows id
  let B_X : Matrix (Fin 5) (Fin 5) K_X := A_X.submatrix rows id
  have hBX_inj : Function.Injective (mulVecLin B_Xᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hcomb : ∑ s : Fin 5, v s • B_X.row s = 0 := by
      ext β
      have hβ := congrFun (LinearMap.mem_ker.mp hv) β
      simpa [Finset.sum_apply, mulVec, vecMul, dotProduct, mul_comm] using hβ
    exact funext (Fintype.linearIndependent_iff.mp hBX_rows_lin v hcomb)
  let eBX : (Fin 5 → K_X) ≃ₗ[K_X] (Fin 5 → K_X) :=
    LinearEquiv.ofInjectiveEndo (mulVecLin B_Xᵀ) hBX_inj
  let C_X : Matrix (Fin 5) (Fin 5) K_X :=
    Matrix.of fun i s => eBX.symm (Pi.single i (1 : K_X)) s
  have hCB_one : C_X * B_X = 1 := by
    ext i β
    have h := congrFun (eBX.apply_symm_apply (Pi.single i (1 : K_X))) β
    change (B_Xᵀ *ᵥ eBX.symm (Pi.single i (1 : K_X))) β =
      (Pi.single i (1 : K_X) : Fin 5 → K_X) β at h
    simp only [Matrix.mul_apply, C_X, Matrix.of_apply, Matrix.one_apply, mulVec, dotProduct,
      transpose_apply, Pi.single_apply] at h ⊢
    trans (if β = i then (1 : K_X) else 0)
    · rw [← h]
      exact sum_congr rfl fun s _ => mul_comm _ _
    · exact if_congr eq_comm rfl rfl
  have hBX_det : B_X.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hCB_one
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hBpoly_det : B_poly.det ≠ 0 := by
    intro h0
    apply hBX_det
    have hmap : B_X = (algebraMap (Polynomial L) K_X).mapMatrix B_poly := rfl
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  have hex_t : ∃ t : L, B_poly.det.eval t ≠ 0 := by
    by_contra! hall0
    have hsub : (Set.univ : Set L) ⊆ ↑(B_poly.det.roots.toFinset) := by
      intro t _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hBpoly_det]
      exact hall0 t
    exact Set.infinite_univ (B_poly.det.roots.toFinset.finite_toSet.subset hsub)
  obtain ⟨t, ht_ne⟩ := hex_t
  let B_t : Matrix (Fin 5) (Fin 5) L :=
    Matrix.of fun s β => u β (rows s) - t * w β (rows s)
  have hBt_det : B_t.det ≠ 0 := by
    have hmap : B_t = (Polynomial.evalRingHom t).mapMatrix B_poly := by
      ext s β
      simp [B_t, B_poly, A_poly]
      ring
    rw [hmap, ← RingHom.map_det]
    exact ht_ne
  have hlin_1t : LinearIndependent L (fun β : Fin 5 => (1 : L) • u β + (-t) • w β) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul0 : B_t *ᵥ c = 0 := by
      ext s
      have hs := congrFun hc (rows s)
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, one_mul, B_t, Matrix.of_apply, mulVec, dotProduct] at hs ⊢
      rw [← hs]
      exact sum_congr rfl fun _ _ => by ring
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 5) (Fin 5) L) *ᵥ c := (one_mulVec c).symm
        _ = (B_t⁻¹ * B_t) *ᵥ c := by rw [Matrix.nonsing_inv_mul B_t hBt_det.isUnit]
        _ = B_t⁻¹ *ᵥ (B_t *ᵥ c) := (mulVec_mulVec c B_t⁻¹ B_t).symm
        _ = 0 := by rw [hmul0, mulVec_zero]
    exact congrFun hc0
  exact hCaseB 1 (-t) (Or.inl one_ne_zero) hlin_1t

private theorem eight_eight_caseB_false {L : Type*} [Field L]
    (W : Fin 3 → Matrix (Fin 4) (Fin 7) L)
    (hW_left : ∀ c : Fin 4 → L, c ≠ 0 → LinearIndependent L (fun γ : Fin 3 => (W γ)ᵀ *ᵥ c))
    (hW_right : ∀ v : Fin 7 → L, (∀ γ : Fin 3, W γ *ᵥ v = 0) → v = 0)
    (u w : Fin 5 → Fin 7 → L)
    (huw_lin : LinearIndependent L (fun β : Fin 5 => (u β, w β)))
    (huw_ker : ∀ (β : Fin 5) (α γ : Fin 3),
      (W γ *ᵥ u β) ⟨α.val, by omega⟩ + (W γ *ᵥ w β) ⟨α.val + 1, by omega⟩ = 0)
    (hex_Rel : ∃ q : Fin 5 → Polynomial L, q ≠ 0 ∧ ∀ j : Fin 7,
      (∑ β : Fin 5, q β * Polynomial.C (u β j)) =
        Polynomial.X * ∑ β : Fin 5, q β * Polynomial.C (w β j)) : False := by
  classical
  let Rel (q : Fin 5 → Polynomial L) : Prop :=
    q ≠ 0 ∧ ∀ j : Fin 7,
      (∑ β : Fin 5, q β * Polynomial.C (u β j)) =
        Polynomial.X * ∑ β : Fin 5, q β * Polynomial.C (w β j)
  let DegSet : Set ℕ := {d | ∃ q : Fin 5 → Polynomial L, Rel q ∧
    univ.sup (fun β => (q β).natDegree) = d}
  have hDeg_ne : DegSet.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hex_Rel
    exact ⟨_, q₀, hq₀, rfl⟩
  let ε : ℕ := sInf DegSet
  obtain ⟨q, ⟨hq_ne, hq_rel⟩, hε_eq⟩ := show ε ∈ DegSet from Nat.sInf_mem hDeg_ne
  have hε_min : ∀ q' : Fin 5 → Polynomial L, Rel q' →
      ε ≤ univ.sup (fun β => (q' β).natDegree) :=
    fun q' hq' => Nat.sInf_le
      (show univ.sup (fun β => (q' β).natDegree) ∈ DegSet from ⟨q', hq', rfl⟩)
  let c_coeff (r : ℕ) (β : Fin 5) : L := (q β).coeff r
  let y_u (r : ℕ) : Fin 7 → L := ∑ β : Fin 5, c_coeff r β • u β
  let y_w (r : ℕ) : Fin 7 → L := ∑ β : Fin 5, c_coeff r β • w β
  have hc_gt : ∀ r > ε, c_coeff r = 0 := by
    intro r hr
    ext β
    dsimp only [c_coeff]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle : (q β).natDegree ≤ ε :=
      hε_eq ▸ Finset.le_sup (f := fun β : Fin 5 => (q β).natDegree) (mem_univ β)
    omega
  have hc_ε_ne : c_coeff ε ≠ 0 := by
    intro hc0
    obtain ⟨β_ne, hqβ_ne⟩ := Function.ne_iff.mp hq_ne
    by_cases hε0 : ε = 0
    · apply hqβ_ne
      ext r
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simpa [hε0, c_coeff] using congrFun hc0 β_ne
      · simpa [c_coeff] using congrFun (hc_gt r (by omega)) β_ne
    · have hsup_lt : univ.sup (fun β => (q β).natDegree) < ε := by
        rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hε0)]
        intro β _
        have hle : (q β).natDegree ≤ ε :=
          hε_eq ▸ Finset.le_sup (f := fun β : Fin 5 => (q β).natDegree) (mem_univ β)
        rcases eq_or_lt_of_le hle with hdeg_eq | hlt_β
        · by_cases hqβ0 : q β = 0
          · rw [hqβ0, Polynomial.natDegree_zero]; exact Nat.pos_of_ne_zero hε0
          · exfalso
            have hlc : (q β).coeff (q β).natDegree ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr hqβ0
            rw [hdeg_eq] at hlc
            exact hlc (congrFun hc0 β)
        · exact hlt_β
      omega
  have hy_u_zero : y_u 0 = 0 := by
    ext j
    have hj := congrArg (fun p => p.coeff 0) (hq_rel j)
    simpa [y_u, c_coeff, Finset.sum_apply, Polynomial.coeff_sum, Polynomial.coeff_mul_C] using hj
  have hy_u_succ : ∀ r : ℕ, y_u (r + 1) = y_w r := by
    intro r
    ext j
    have hj := congrArg (fun p => p.coeff (r + 1)) (hq_rel j)
    simpa [y_u, y_w, c_coeff, Finset.sum_apply, Polynomial.coeff_sum, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_mul] using hj
  have hy_w_ε : y_w ε = 0 := by
    rw [← hy_u_succ ε]
    dsimp only [y_u]
    rw [hc_gt (ε + 1) (Nat.lt_succ_self ε)]
    simp
  have hε_pos : 1 ≤ ε := by
    by_contra! h0
    have hε0 : ε = 0 := Nat.lt_one_iff.mp h0
    have hpair0 : ∑ β : Fin 5, c_coeff 0 β • (u β, w β) = 0 := by
      apply Prod.ext
      · simpa [y_u, Prod.fst_sum] using hy_u_zero
      · have hw0 : y_w 0 = 0 := hε0 ▸ hy_w_ε
        simpa [y_w, Prod.snd_sum] using hw0
    exact hc_ε_ne (hε0 ▸ funext (Fintype.linearIndependent_iff.mp huw_lin (c_coeff 0) hpair0))
  let f_vec (r : ℕ) : Fin 7 → L :=
    if r = 0 then 0 else if r ≤ ε then y_w (r - 1) else 0
  have hf_zero : f_vec 0 = 0 := rfl
  have hf_gt : ∀ r > ε, f_vec r = 0 := fun r hr => by
    dsimp only [f_vec]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hy_pair : ∀ r ≤ ε, (y_u r, y_w r) = (f_vec r, f_vec (r + 1)) := by
    intro r hr
    apply Prod.ext
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exact hy_u_zero
      · dsimp only [f_vec]
        rw [ite_eq_right hr_pos.ne', ite_eq_left hr, ← hy_u_succ (r - 1),
          show r - 1 + 1 = r by omega]
    · rcases eq_or_lt_of_le hr with rfl | hlt_r
      · rw [hy_w_ε, hf_gt (ε + 1) (Nat.lt_succ_self ε)]
      · dsimp only [f_vec]
        rw [ite_eq_right (Nat.succ_ne_zero r), ite_eq_left (by omega : r + 1 ≤ ε),
          Nat.add_sub_cancel]
  -- Claim 1: `(f_vec 1, ..., f_vec ε)` are linearly independent in `L^7`:
  have hf_lin : LinearIndependent L (fun s : Fin ε => f_vec (s.val + 1)) := by
    by_contra hdep_f
    let DepAt (k : ℕ) : Prop :=
      1 ≤ k ∧ k ≤ ε ∧ ∃ a : ℕ → L, f_vec k = ∑ i ∈ Ico 1 k, a i • f_vec i
    have hex_Dep : {k : ℕ | DepAt k}.Nonempty := by
      rw [Fintype.not_linearIndependent_iff] at hdep_f
      obtain ⟨g, hg0, s₀, hs₀⟩ := hdep_f
      let S_supp := univ.filter fun s : Fin ε => g s ≠ 0
      have hS_ne : S_supp.Nonempty := ⟨s₀, mem_filter.mpr ⟨mem_univ s₀, hs₀⟩⟩
      let s_max := S_supp.max' hS_ne
      have hs_max_ne : g s_max ≠ 0 := (mem_filter.mp (max'_mem S_supp hS_ne)).2
      let a_fn (i : ℕ) : L :=
        if hi : 1 ≤ i ∧ i ≤ s_max.val then -(g s_max)⁻¹ * g ⟨i - 1, by omega⟩ else 0
      refine ⟨s_max.val + 1, by omega, by omega, a_fn, ?_⟩
      let S_low := univ.filter fun s : Fin ε => s.val < s_max.val
      have hsplit_max := add_sum_erase univ (fun s : Fin ε => g s • f_vec (s.val + 1))
        (mem_univ s_max)
      rw [hg0] at hsplit_max
      have herase_eq : (∑ s ∈ univ.erase s_max, g s • f_vec (s.val + 1)) =
          ∑ s ∈ S_low, g s • f_vec (s.val + 1) := by
        refine (sum_subset ?_ ?_).symm
        · intro s hs
          have hslt : s.val < s_max.val := (mem_filter.mp hs).2
          exact mem_erase.mpr ⟨fun heq => by subst heq; omega, mem_univ s⟩
        · intro s hs hnot
          have hne_max : s ≠ s_max := (mem_erase.mp hs).1
          have hnlt : ¬ s.val < s_max.val := fun h => hnot (mem_filter.mpr ⟨mem_univ s, h⟩)
          have hgs0 : g s = 0 := by
            by_contra hg_ne
            have hle : s ≤ s_max := le_max' S_supp s (mem_filter.mpr ⟨mem_univ s, hg_ne⟩)
            have hval_le : s.val ≤ s_max.val := hle
            exact hne_max (Fin.ext (by omega))
          rw [hgs0, zero_smul]
      rw [herase_eq] at hsplit_max
      have hsolve : g s_max • f_vec (s_max.val + 1) = -∑ s ∈ S_low, g s • f_vec (s.val + 1) :=
        eq_neg_of_add_eq_zero_left hsplit_max
      have hf_eq : f_vec (s_max.val + 1) = -(g s_max)⁻¹ • ∑ s ∈ S_low, g s • f_vec (s.val + 1) := by
        have := congrArg ((g s_max)⁻¹ • ·) hsolve
        simpa [inv_smul_smul₀ hs_max_ne] using this
      rw [hf_eq, neg_smul, smul_sum, ← sum_neg_distrib]
      refine sum_bij (fun s _ => s.val + 1) ?_ ?_ ?_ ?_
      · intro s hs
        have hslt : s.val < s_max.val := (mem_filter.mp hs).2
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro s₁ _ s₂ _ heq
        exact Fin.ext (by omega)
      · intro i hi
        obtain ⟨hi1, his⟩ := mem_Ico.mp hi
        have hs_lt : s_max.val < ε := s_max.isLt
        exact ⟨⟨i - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro s hs
        have hslt : s.val < s_max.val := (mem_filter.mp hs).2
        have hcond : 1 ≤ s.val + 1 ∧ s.val + 1 ≤ s_max.val := ⟨by omega, by omega⟩
        dsimp only [a_fn]
        rw [dite_eq_left hcond, neg_mul, neg_smul, smul_smul]
        congr 2
    let k : ℕ := sInf {m | DepAt m}
    obtain ⟨hk1, hkε, a, ha⟩ := show DepAt k from Nat.sInf_mem hex_Dep
    have hk_min : ∀ m < k, ¬ DepAt m := fun m hm => Nat.notMem_of_lt_sInf hm
    rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
    · rw [← hk_eq1, Ico_self, sum_empty] at ha
      have hyw0 : y_w 0 = 0 := by
        have hf1 : f_vec 1 = y_w 0 := by
          dsimp only [f_vec]
          rw [ite_eq_right one_ne_zero, ite_eq_left hε_pos]
        exact hf1 ▸ ha
      let q' (β : Fin 5) : Polynomial L := (q β).divX
      have hq'_rel : Rel q' := by
        refine ⟨?_, ?_⟩
        · intro hq'0
          apply hc_ε_ne
          ext β
          have h0 := congrArg (fun p => p.coeff (ε - 1)) (congrFun hq'0 β)
          rw [Pi.zero_apply, Polynomial.coeff_zero, Polynomial.coeff_divX,
            show ε - 1 + 1 = ε by omega] at h0
          simpa [c_coeff] using h0
        · intro j
          ext r
          have hj := congrArg (fun p => p.coeff (r + 1)) (hq_rel j)
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
            Polynomial.coeff_X_mul] at hj ⊢
          have hlhs : (∑ β : Fin 5, (q' β).coeff r * u β j) =
              ∑ β : Fin 5, (q β).coeff (r + 1) * u β j :=
            sum_congr rfl fun β _ => by rw [Polynomial.coeff_divX]
          rw [hlhs, hj]
          rcases r with _ | r'
          · have hrhs0 : (Polynomial.X * ∑ β : Fin 5, q' β * Polynomial.C (w β j)).coeff 0 =
                0 := Polynomial.coeff_X_mul_zero _
            rw [hrhs0]
            exact congrFun hyw0 j
          · dsimp only [q']
            simp only [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff,
              Polynomial.coeff_mul_C, Polynomial.coeff_divX]
      have hdeg_q' : univ.sup (fun β => (q' β).natDegree) ≤ ε - 1 := by
        rw [Finset.sup_le_iff]
        intro β _
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro r hr
        rw [Polynomial.coeff_divX]
        exact congrFun (hc_gt (r + 1) (by omega)) β
      have hmin := hε_min q' hq'_rel
      omega
    · have hf1_ne : f_vec 1 ≠ 0 := by
        intro hf1_0
        exact hk_min 1 hk2 ⟨le_rfl, hε_pos, fun _ => 0, by simp [hf1_0]⟩
      have hc0_ne : c_coeff 0 ≠ 0 := by
        intro hc0
        apply hf1_ne
        have hf1 : f_vec 1 = y_w 0 := by
          dsimp only [f_vec]
          rw [ite_eq_right one_ne_zero, ite_eq_left hε_pos]
        rw [hf1]
        dsimp only [y_w]
        rw [hc0]
        simp
      let d_coord (r : ℕ) (β : Fin 5) : L :=
        if r < k then
          c_coeff r β - ∑ j ∈ Ico 1 (r + 1), a (k - j) * c_coeff (r - j) β
        else 0
      let q' (β : Fin 5) : Polynomial L :=
        ∑ r ∈ range k, Polynomial.monomial r (d_coord r β)
      have hq'_coeff : ∀ (β : Fin 5) (r : ℕ), (q' β).coeff r = d_coord r β := by
        intro β r
        dsimp only [q']
        rw [Polynomial.finsetSum_coeff]
        by_cases hrk : r < k
        · rw [sum_eq_single r]
          · simp
          · intro r' _ hr'
            simp [hr'.symm]
          · exact fun h => absurd (mem_range.mpr hrk) h
        · have h0 : d_coord r β = 0 := by simp [d_coord, hrk]
          rw [h0]
          refine sum_eq_zero fun r' hr' => ?_
          have hne : r ≠ r' := by have := mem_range.mp hr'; omega
          simp [hne]
      have hz_sum : ∀ (v_fn : Fin 5 → Fin 7 → L) (r : ℕ), r < k →
          (∑ β : Fin 5, d_coord r β • v_fn β) =
            (∑ β : Fin 5, c_coeff r β • v_fn β) -
              ∑ j ∈ Ico 1 (r + 1), a (k - j) • ∑ β : Fin 5, c_coeff (r - j) β • v_fn β := by
        intro v_fn r hrk
        have hd : ∀ β : Fin 5, d_coord r β • v_fn β =
            c_coeff r β • v_fn β -
              ∑ j ∈ Ico 1 (r + 1), a (k - j) • (c_coeff (r - j) β • v_fn β) := by
          intro β
          dsimp only [d_coord]
          rw [ite_eq_left hrk, sub_smul, sum_smul]
          congr 1
          exact sum_congr rfl fun j _ => mul_smul _ _ _
        simp_rw [hd]
        rw [sum_sub_distrib, sum_comm (s := univ)]
        congr 1
        exact sum_congr rfl fun j _ => (smul_sum).symm
      have hq'_rel : Rel q' := by
        refine ⟨?_, ?_⟩
        · intro hq'0
          apply hc0_ne
          ext β
          have h0 := congrArg (fun p => p.coeff 0) (congrFun hq'0 β)
          rw [Pi.zero_apply, Polynomial.coeff_zero, hq'_coeff] at h0
          simpa [d_coord, show 0 < k by omega] using h0
        · intro j_col
          ext r
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, hq'_coeff]
          rcases r with _ | r
          · rw [Polynomial.coeff_X_mul_zero]
            have hu0 := congrFun (hz_sum u 0 (by omega)) j_col
            simpa [Finset.sum_apply, y_u, hy_u_zero] using hu0
          · simp only [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff,
              Polynomial.coeff_mul_C, hq'_coeff]
            by_cases hr1 : r + 1 < k
            · have hlhs := hz_sum u (r + 1) hr1
              have hrhs := hz_sum w r (by omega)
              have hpair_step : ∀ m ≤ ε,
                  (∑ β : Fin 5, c_coeff m β • u β) = f_vec m ∧
                  (∑ β : Fin 5, c_coeff m β • w β) = f_vec (m + 1) := fun m hm =>
                Prod.mk.inj (hy_pair m hm)
              have hu_r1 : (∑ β : Fin 5, c_coeff (r + 1) β • u β) = f_vec (r + 1) :=
                (hpair_step (r + 1) (by omega)).1
              have hw_r : (∑ β : Fin 5, c_coeff r β • w β) = f_vec (r + 1) :=
                (hpair_step r (by omega)).2
              have hsum_eq :
                  (∑ j ∈ Ico 1 (r + 2), a (k - j) • ∑ β : Fin 5, c_coeff (r + 1 - j) β • u β) =
                    ∑ j ∈ Ico 1 (r + 1), a (k - j) • ∑ β : Fin 5, c_coeff (r - j) β • w β := by
                rw [show r + 2 = (r + 1) + 1 by omega, sum_Ico_succ_top (by omega),
                  Nat.sub_self, show (∑ β : Fin 5, c_coeff 0 β • u β) = 0 from hy_u_zero,
                  smul_zero, add_zero]
                refine sum_congr rfl fun j hj => ?_
                congr 1
                have hj_le : j ≤ r := by have := (mem_Ico.mp hj).2; omega
                rw [show r + 1 - j = (r - j) + 1 by omega,
                  (hpair_step (r - j + 1) (by omega)).1, (hpair_step (r - j) (by omega)).2]
              rw [hu_r1, hsum_eq] at hlhs
              rw [hw_r] at hrhs
              have heq_vec := hlhs.trans hrhs.symm
              simpa [Finset.sum_apply] using congrFun heq_vec j_col
            · by_cases hr_eq : r + 1 = k
              · have hd_k : ∀ β, d_coord (r + 1) β = 0 := fun β => by simp [d_coord, hr1]
                simp only [hd_k, zero_mul, sum_const_zero]
                have hr_lt : r < k := by omega
                have hrhs := hz_sum w r hr_lt
                have hpair_step : ∀ m ≤ ε,
                    (∑ β : Fin 5, c_coeff m β • w β) = f_vec (m + 1) := fun m hm =>
                  (Prod.mk.inj (hy_pair m hm)).2
                have hw_r : (∑ β : Fin 5, c_coeff r β • w β) = f_vec k := by
                  rw [hpair_step r (by omega), hr_eq]
                have hrefl : (∑ j ∈ Ico 1 (r + 1),
                    a (k - j) • ∑ β : Fin 5, c_coeff (r - j) β • w β) =
                    ∑ i ∈ Ico 1 k, a i • f_vec i := by
                  rw [hr_eq]
                  refine sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
                  · intro j hj
                    obtain ⟨hj1, hjk⟩ := mem_Ico.mp hj
                    exact mem_Ico.mpr ⟨by omega, by omega⟩
                  · intro j₁ hj₁ j₂ hj₂ heq
                    have := (mem_Ico.mp hj₁).2
                    have := (mem_Ico.mp hj₂).2
                    omega
                  · intro i hi
                    obtain ⟨hi1, hik⟩ := mem_Ico.mp hi
                    exact ⟨k - i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro j hj
                    obtain ⟨hj1, hjk⟩ := mem_Ico.mp hj
                    rw [show r - j = k - 1 - j by omega,
                      hpair_step (k - 1 - j) (by omega),
                      show k - 1 - j + 1 = k - j by omega]
                rw [hw_r, hrefl, ← ha, sub_self] at hrhs
                simpa [Finset.sum_apply] using (congrFun hrhs j_col).symm
              · have hr_nk : ¬ r < k := by omega
                simp [d_coord, hr1, hr_nk]
      have hdeg_q' : univ.sup (fun β => (q' β).natDegree) ≤ k - 1 := by
        rw [Finset.sup_le_iff]
        intro β _
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro r hr
        rw [hq'_coeff]
        simp [d_coord, show ¬ r < k by omega]
      have hmin := hε_min q' hq'_rel
      omega
  -- Claim 2: `c_coeff 0, ..., c_coeff ε` are linearly independent in `Fin 5 → L`, hence `ε ≤ 4`:
  have hf1_ne : f_vec 1 ≠ 0 := by
    have h := hf_lin.ne_zero ⟨0, hε_pos⟩
    simpa using h
  have hc0_ne : c_coeff 0 ≠ 0 := by
    intro hc0
    apply hf1_ne
    have hf1 : f_vec 1 = y_w 0 := by
      dsimp only [f_vec]
      rw [ite_eq_right one_ne_zero, ite_eq_left hε_pos]
    rw [hf1]
    dsimp only [y_w]
    rw [hc0]
    simp
  have hc_lin : LinearIndependent L (fun r : Fin (ε + 1) => c_coeff r.val) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hu_comb : ∑ s : Fin ε, a ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ • f_vec (s.val + 1) = 0 := by
      have hmap : (∑ r : Fin (ε + 1), a r • y_u r.val) = 0 := by
        ext j
        have h1 : (∑ r : Fin (ε + 1), a r • y_u r.val) j =
            ∑ β : Fin 5, (∑ r : Fin (ε + 1), a r • c_coeff r.val) β * u β j := by
          simp only [y_u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
        rw [h1, ha]
        simp
      rw [Fin.sum_univ_succ, Fin.val_zero, hy_u_zero, smul_zero, zero_add] at hmap
      have hcongr : (∑ s : Fin ε, a s.succ • y_u s.succ.val) =
          ∑ s : Fin ε, a ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ • f_vec (s.val + 1) := by
        refine sum_congr rfl fun s _ => ?_
        have hp := (Prod.mk.inj (hy_pair (s.val + 1) (by omega))).1
        dsimp only [y_u] at hp ⊢
        rw [Fin.val_succ, hp]
        rfl
      rwa [hcongr] at hmap
    have ha_succ : ∀ s : Fin ε, a ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hf_lin _ hu_comb
    have ha0 : a 0 = 0 := by
      rw [Fin.sum_univ_succ] at ha
      have hrest0 : (∑ s : Fin ε, a s.succ • c_coeff s.succ.val) = 0 :=
        sum_eq_zero fun s _ => by
          have hs : a s.succ = 0 := ha_succ s
          rw [hs, zero_smul]
      rw [hrest0, add_zero, Fin.val_zero] at ha
      exact (smul_eq_zero.mp ha).resolve_right hc0_ne
    intro r
    refine Fin.cases ha0 (fun s => ha_succ s) r
  have hε_le4 : ε ≤ 4 := by
    have hfr := hc_lin.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hfr
    omega
  have hW_step : ∀ r ≤ ε, ∀ (α γ : Fin 3),
      (W γ *ᵥ f_vec r) ⟨α.val, by omega⟩ + (W γ *ᵥ f_vec (r + 1)) ⟨α.val + 1, by omega⟩ = 0 := by
    intro r hr α γ
    obtain ⟨hfu, hfw⟩ := Prod.mk.inj (hy_pair r hr)
    rw [← hfu, ← hfw]
    dsimp only [y_u, y_w]
    rw [mulVec_sum, mulVec_sum]
    simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun β _ => ?_
    rw [← mul_add, huw_ker β α γ, mul_zero]
  have hpair_neg : ∀ {a b : L}, a + b = 0 → a = -b ∧ b = -a :=
    fun h => ⟨eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_right h⟩
  have hs0 : ∀ r ≤ ε, ∀ γ : Fin 3,
      (W γ *ᵥ f_vec r) 0 = -(W γ *ᵥ f_vec (r + 1)) 1 ∧
      (W γ *ᵥ f_vec (r + 1)) 1 = -(W γ *ᵥ f_vec r) 0 :=
    fun r hr γ => hpair_neg (hW_step r hr 0 γ)
  have hs1 : ∀ r ≤ ε, ∀ γ : Fin 3,
      (W γ *ᵥ f_vec r) 1 = -(W γ *ᵥ f_vec (r + 1)) 2 ∧
      (W γ *ᵥ f_vec (r + 1)) 2 = -(W γ *ᵥ f_vec r) 1 :=
    fun r hr γ => hpair_neg (hW_step r hr 1 γ)
  have hs2 : ∀ r ≤ ε, ∀ γ : Fin 3,
      (W γ *ᵥ f_vec r) 2 = -(W γ *ᵥ f_vec (r + 1)) 3 ∧
      (W γ *ᵥ f_vec (r + 1)) 3 = -(W γ *ᵥ f_vec r) 2 :=
    fun r hr γ => hpair_neg (hW_step r hr 2 γ)
  have hWf0 : ∀ (γ : Fin 3) (i : Fin 4), (W γ *ᵥ f_vec 0) i = 0 := fun γ i => by
    rw [hf_zero, mulVec_zero, Pi.zero_apply]
  have hWf_top : ∀ (γ : Fin 3) (i : Fin 4), (W γ *ᵥ f_vec (ε + 1)) i = 0 := fun γ i => by
    rw [hf_gt (ε + 1) (Nat.lt_succ_self ε), mulVec_zero, Pi.zero_apply]
  have hWf1_pos : ∀ (γ : Fin 3) {i : Fin 4}, i ≠ 0 → (W γ *ᵥ f_vec 1) i = 0 := by
    intro γ i hi
    fin_cases i
    · exact absurd rfl hi
    · change (W γ *ᵥ f_vec 1) 1 = 0
      rw [(hs0 0 (Nat.zero_le ε) γ).2, hWf0 γ 0, neg_zero]
    · change (W γ *ᵥ f_vec 1) 2 = 0
      rw [(hs1 0 (Nat.zero_le ε) γ).2, hWf0 γ 1, neg_zero]
    · change (W γ *ᵥ f_vec 1) 3 = 0
      rw [(hs2 0 (Nat.zero_le ε) γ).2, hWf0 γ 2, neg_zero]
  have hWf1_zero_of_zero : ∀ (h0 : ∀ γ : Fin 3, (W γ *ᵥ f_vec 1) 0 = 0), False := fun h0 =>
    hf1_ne (hW_right (f_vec 1) fun γ => funext fun i =>
      if hi : i = 0 then hi ▸ h0 γ else hWf1_pos γ hi)
  interval_cases ε
  · exact hWf1_zero_of_zero fun γ => by
      rw [(hs0 1 (by decide) γ).1, hWf_top γ 1, neg_zero]
  · exact hWf1_zero_of_zero fun γ => by
      rw [(hs0 1 (by decide) γ).1, (hs1 2 (by decide) γ).1, hWf_top γ 2, neg_zero, neg_zero]
  · exact hWf1_zero_of_zero fun γ => by
      rw [(hs0 1 (by decide) γ).1, (hs1 2 (by decide) γ).1, (hs2 3 (by decide) γ).1,
        hWf_top γ 3, neg_zero, neg_zero, neg_zero]
  · let c_diag (γ : Fin 3) : L := (W γ *ᵥ f_vec 1) 0
    have hdiag : ∀ (γ : Fin 3) (s i : Fin 4),
        (W γ *ᵥ f_vec (s.val + 1)) i =
          if i = s then (-1 : L) ^ i.val * c_diag γ else 0 := by
      intro γ s i
      have h11 : (W γ *ᵥ f_vec 1) 1 = 0 := hWf1_pos γ (by decide)
      have h12 : (W γ *ᵥ f_vec 1) 2 = 0 := hWf1_pos γ (by decide)
      have h13 : (W γ *ᵥ f_vec 1) 3 = 0 := hWf1_pos γ (by decide)
      have h20 : (W γ *ᵥ f_vec 2) 0 = 0 := by
        rw [(hs0 2 (by decide) γ).1, (hs1 3 (by decide) γ).1, (hs2 4 (by decide) γ).1,
          hWf_top γ 3, neg_zero, neg_zero, neg_zero]
      have h21 : (W γ *ᵥ f_vec 2) 1 = -c_diag γ := (hs0 1 (by decide) γ).2
      have h22 : (W γ *ᵥ f_vec 2) 2 = 0 := by rw [(hs1 1 (by decide) γ).2, h11, neg_zero]
      have h23 : (W γ *ᵥ f_vec 2) 3 = 0 := by rw [(hs2 1 (by decide) γ).2, h12, neg_zero]
      have h30 : (W γ *ᵥ f_vec 3) 0 = 0 := by
        rw [(hs0 3 (by decide) γ).1, (hs1 4 (by decide) γ).1, hWf_top γ 2, neg_zero, neg_zero]
      have h31 : (W γ *ᵥ f_vec 3) 1 = 0 := by rw [(hs0 2 (by decide) γ).2, h20, neg_zero]
      have h32 : (W γ *ᵥ f_vec 3) 2 = c_diag γ := by rw [(hs1 2 (by decide) γ).2, h21, neg_neg]
      have h33 : (W γ *ᵥ f_vec 3) 3 = 0 := by rw [(hs2 2 (by decide) γ).2, h22, neg_zero]
      have h40 : (W γ *ᵥ f_vec 4) 0 = 0 := by
        rw [(hs0 4 (by decide) γ).1, hWf_top γ 1, neg_zero]
      have h41 : (W γ *ᵥ f_vec 4) 1 = 0 := by rw [(hs0 3 (by decide) γ).2, h30, neg_zero]
      have h42 : (W γ *ᵥ f_vec 4) 2 = 0 := by rw [(hs1 3 (by decide) γ).2, h31, neg_zero]
      have h43 : (W γ *ᵥ f_vec 4) 3 = -c_diag γ := by rw [(hs2 3 (by decide) γ).2, h32]
      (fin_cases s <;> fin_cases i <;>
        simp [c_diag, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42,
          h43])
      ring
    have hex_mu : ∃ mu : Fin 3 → L, mu ≠ 0 ∧ ∑ γ : Fin 3, mu γ * c_diag γ = 0 := by
      by_cases hc0 : c_diag 0 = 0
      · refine ⟨![1, 0, 0], ?_, ?_⟩
        · intro h0; exact (one_ne_zero : (1 : L) ≠ 0) (congrFun h0 0)
        · rw [Fin.sum_univ_three]; simp [hc0]
      · refine ⟨![-c_diag 1, c_diag 0, 0], ?_, ?_⟩
        · intro h0; exact hc0 (congrFun h0 1)
        · rw [Fin.sum_univ_three]; simp; ring
    obtain ⟨mu, hmu_ne, hmu_sum⟩ := hex_mu
    let M : Matrix (Fin 4) (Fin 7) L := ∑ γ : Fin 3, mu γ • W γ
    have hM_ker : ∀ s : Fin 4, M *ᵥ f_vec (s.val + 1) = 0 := by
      intro s
      ext i
      dsimp only [M]
      rw [sum_mulVec]
      simp only [Pi.zero_apply, Finset.sum_apply, smul_mulVec_eq, Pi.smul_apply, smul_eq_mul,
        hdiag]
      by_cases his : i = s
      · subst his
        simp only [↓reduceIte]
        have hfac : (∑ γ : Fin 3, mu γ * ((-1 : L) ^ i.val * c_diag γ)) =
            (-1 : L) ^ i.val * ∑ γ : Fin 3, mu γ * c_diag γ := by
          rw [mul_sum]
          exact sum_congr rfl fun γ _ => by ring
        rw [hfac, hmu_sum, mul_zero]
      · simp [his]
    have hkerM_ge4 : 4 ≤ Module.finrank L (LinearMap.ker (mulVecLin M)) := by
      have hsub : Submodule.span L (Set.range fun s : Fin 4 => f_vec (s.val + 1)) ≤
          LinearMap.ker (mulVecLin M) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        exact LinearMap.mem_ker.mpr (hM_ker s)
      have hdim4 : Module.finrank L
          (Submodule.span L (Set.range fun s : Fin 4 => f_vec (s.val + 1))) = 4 := by
        rw [finrank_span_eq_card hf_lin, Fintype.card_fin]
      have hle := Submodule.finrank_mono hsub
      omega
    have hM_rank_le3 : Mᵀ.rank ≤ 3 := by
      rw [Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
      have hnull := LinearMap.finrank_range_add_finrank_ker (mulVecLin M)
      rw [Module.finrank_fin_fun] at hnull
      omega
    have hMT_dep : ¬ LinearIndependent L Mᵀ.col := by
      intro hlin_MT
      rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hlin_MT,
        Fintype.card_fin] at hM_rank_le3
      omega
    rw [Fintype.not_linearIndependent_iff] at hMT_dep
    obtain ⟨c_vec, hc_sum0, i₀, hi₀⟩ := hMT_dep
    have hc_ne : c_vec ≠ 0 := fun h0 => hi₀ (congrFun h0 i₀)
    have hW_comb0 : ∑ γ : Fin 3, mu γ • ((W γ)ᵀ *ᵥ c_vec) = 0 := by
      have hMTc : Mᵀ *ᵥ c_vec = 0 := by
        ext j
        have hj := congrFun hc_sum0 j
        simpa [Finset.sum_apply, mulVec, dotProduct, mul_comm] using hj
      rw [← hMTc]
      dsimp only [M]
      rw [transpose_sum, sum_mulVec]
      exact sum_congr rfl fun γ _ => by rw [transpose_smul, smul_mulVec_eq]
    obtain ⟨γ_nz, hmu_nz⟩ := Function.ne_iff.mp hmu_ne
    exact hmu_nz (Fintype.linearIndependent_iff.mp (hW_left c_vec hc_ne) mu hW_comb0 γ_nz)

private theorem eight_le_twoCutCrossingRank_eight_eight (K : Type*) [Field K] :
    8 ≤ twoCutCrossingRank K 8 8 := by
  classical
  by_contra! hlt
  let L := AlgebraicClosure K
  have hL_le : twoCutCrossingRank L 8 8 ≤ 7 :=
    (twoCutCrossingRank_le_of_ringHom (algebraMap K L) 8 8).trans
      (by omega : twoCutCrossingRank K 8 8 ≤ 7)
  have hsplitL : IsAsymTwoCutSplit L 8 8 7 7 := twoCutCrossingRank_le_iff.mp hL_le
  obtain ⟨mStar, hm1, h2m, hred, heven⟩ := minimal_rank_diag_reduction (by decide : 3 ≤ 8) hsplitL
  have hmStar_eq : mStar = 4 := by
    by_contra hne4
    exact not_isAsymTwoCutSplit_succ_sub_one hm1 (hred.anti_dim (by omega) (by omega))
  obtain ⟨W, V_hat, P_hat, Q_hat, hbil_hat, hW_left, hW_right⟩ :=
    heven 4 (by decide) rfl hmStar_eq
  let Θ : ((Fin 7 → L) × (Fin 7 → L)) →ₗ[L] (Fin 3 × Fin 3 → L) :=
    { toFun := fun uw p =>
        (W p.2 *ᵥ uw.1) ⟨p.1.val, by omega⟩ + (W p.2 *ᵥ uw.2) ⟨p.1.val + 1, by omega⟩
      map_add' := fun x y => by ext p; simp [mulVec_add]; ring
      map_smul' := fun c x => by ext p; simp [mulVec_smul, smul_eq_mul]; ring }
  have hker_dim : 5 ≤ Module.finrank L (LinearMap.ker Θ) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Θ
    have hdom : Module.finrank L ((Fin 7 → L) × (Fin 7 → L)) = 14 := by
      simp [Module.finrank_prod]
    have hran : Module.finrank L (LinearMap.range Θ) ≤ 9 :=
      (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_prod,
        Fintype.card_fin])
    omega
  let bKer := Module.finBasis L (LinearMap.ker Θ)
  let emb5 : Fin 5 ↪ Fin (Module.finrank L (LinearMap.ker Θ)) :=
    ⟨fun β => ⟨β.val, β.isLt.trans_le hker_dim⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let u (β : Fin 5) : Fin 7 → L := (bKer (emb5 β)).val.1
  let w (β : Fin 5) : Fin 7 → L := (bKer (emb5 β)).val.2
  have huw_lin : LinearIndependent L (fun β : Fin 5 => (u β, w β)) :=
    (bKer.linearIndependent.comp emb5 emb5.injective).map'
      (LinearMap.ker Θ).subtype (LinearMap.ker Θ).ker_subtype
  have huw_ker : ∀ (β : Fin 5) (α γ : Fin 3),
      (W γ *ᵥ u β) ⟨α.val, by omega⟩ + (W γ *ᵥ w β) ⟨α.val + 1, by omega⟩ = 0 := fun β α γ => by
    have hmem := (bKer (emb5 β)).property
    exact congrFun (LinearMap.mem_ker.mp hmem) (α, γ)
  have hbil_swap : ∀ (x₀ x₂ : Fin 4 → L) (x₁ x₃ : Fin 7 → L),
      (∑ β : Fin 7, (x₀ ⬝ᵥ (P_hat β *ᵥ x₁)) * (x₂ ⬝ᵥ (Q_hat β *ᵥ x₃))) +
        (∑ γ : Fin 3, (x₀ ⬝ᵥ (W γ *ᵥ x₃)) * (x₂ ⬝ᵥ (V_hat γ *ᵥ x₁))) =
        (x₀ ⬝ᵥ x₂) * (x₁ ⬝ᵥ x₃) := by
    intro x₀ x₂ x₁ x₃
    rw [add_comm, hbil_hat x₀ x₂ x₃ x₁, dotProduct_comm x₃ x₁]
  let X_tup (α : Fin 3) (c : Fin 2) : Fin 4 → L :=
    if c = 0 then Pi.single ⟨α.val, by omega⟩ (1 : L) else Pi.single ⟨α.val + 1, by omega⟩ (1 : L)
  let Y_tup (β : Fin 5) (c : Fin 2) : Fin 7 → L :=
    if c = 0 then u β else w β
  have hann : ∀ (α : Fin 3) (β : Fin 5) (γ : Fin 3),
      ∑ c : Fin 2, (X_tup α c ⬝ᵥ (W γ *ᵥ Y_tup β c)) = 0 := by
    intro α β γ
    dsimp only [X_tup, Y_tup]
    rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have h0 : (Pi.single (⟨α.val, by omega⟩ : Fin 4) (1 : L)) ⬝ᵥ (W γ *ᵥ u β) =
        (W γ *ᵥ u β) ⟨α.val, by omega⟩ := by simp [dotProduct, Pi.single_apply]
    have h1 : (Pi.single (⟨α.val + 1, by omega⟩ : Fin 4) (1 : L)) ⬝ᵥ (W γ *ᵥ w β) =
        (W γ *ᵥ w β) ⟨α.val + 1, by omega⟩ := by simp [dotProduct, Pi.single_apply]
    rw [h0, h1]
    exact huw_ker β α γ
  let H : Matrix (Fin 5 × Fin 4) (Fin 3 × Fin 7) L :=
    Matrix.of fun row col => ∑ c : Fin 2, X_tup col.1 c row.2 * Y_tup row.1 c col.2
  have hH_rank : H.rank ≤ 14 :=
    (bilinear_annihilator_rank_le hbil_swap X_tup Y_tup hann).trans_eq (by decide)
  have hH_def : ∀ (row : Fin 5 × Fin 4) (col : Fin 3 × Fin 7),
      H row col =
        (if row.2 = ⟨col.1.val, by omega⟩ then (1 : L) else 0) * u row.1 col.2 +
        (if row.2 = ⟨col.1.val + 1, by omega⟩ then (1 : L) else 0) * w row.1 col.2 := by
    intro row col
    dsimp only [H, Matrix.of_apply, X_tup, Y_tup]
    rw [Fin.sum_univ_two]
    simp [Pi.single_apply, eq_comm]
  by_cases hCaseA : ∃ lam mu : L, (lam ≠ 0 ∨ mu ≠ 0) ∧
      LinearIndependent L (fun β : Fin 5 => lam • u β + mu • w β)
  · obtain ⟨lam, mu, h_ne, hF_lin⟩ := hCaseA
    exact eight_eight_caseA_false u w hH_def hH_rank h_ne hF_lin
  · push Not at hCaseA
    exact eight_eight_caseB_false W hW_left hW_right u w huw_lin huw_ker
      (eight_eight_exists_poly_syzygy u w hCaseA)

/-! ### Self-contained all-field upper bound `twoCutCrossingRank K 8 8 ≤ 8` -/

private def bit8 (i : Fin 8) (k : Fin 3) : Fin 2 :=
  ⟨(i.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩

private theorem fin8_eq_iff_bit8 (i i' : Fin 8) :
    i = i' ↔ bit8 i 0 = bit8 i' 0 ∧ bit8 i 1 = bit8 i' 1 ∧ bit8 i 2 = bit8 i' 2 := by
  fin_cases i <;> fin_cases i' <;> decide

private def prod3Ring {R : Type*} [Semiring R] (f0 f1 f2 : Fin 2 → Fin 2 → R)
    (i j : Fin 8) : R :=
  f0 (bit8 i 0) (bit8 j 0) * f1 (bit8 i 1) (bit8 j 1) * f2 (bit8 i 2) (bit8 j 2)

private def pauliI (a b : Fin 2) : ℤ := if a = b then 1 else 0
private def pauliX (a b : Fin 2) : ℤ := if a ≠ b then 1 else 0
private def pauliZ (a b : Fin 2) : ℤ :=
  if a = 0 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then -1 else 0
private def pauliJ (a b : Fin 2) : ℤ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private def octMatZ (r : Fin 8) (i j : Fin 8) : ℤ :=
  match r with
  | ⟨0, _⟩ => prod3Ring pauliI pauliI pauliI i j
  | ⟨1, _⟩ => prod3Ring pauliI pauliI pauliJ i j
  | ⟨2, _⟩ => prod3Ring pauliI pauliJ pauliX i j
  | ⟨3, _⟩ => prod3Ring pauliX pauliJ pauliZ i j
  | ⟨4, _⟩ => prod3Ring pauliZ pauliJ pauliZ i j
  | ⟨5, _⟩ => prod3Ring pauliJ pauliI pauliZ i j
  | ⟨6, _⟩ => prod3Ring pauliJ pauliX pauliX i j
  | ⟨7, _⟩ => prod3Ring pauliJ pauliZ pauliX i j

private def q00 (a a' b b' : Fin 2) : ℤ := if a = a' ∧ b = b' ∧ a = b then 1 else 0
private def q01 (a a' b b' : Fin 2) : ℤ := if a = a' ∧ b = b' ∧ a ≠ b then 1 else 0
private def q10 (a a' b b' : Fin 2) : ℤ := if a ≠ a' ∧ b ≠ b' ∧ a = b then 1 else 0
private def q11 (a a' b b' : Fin 2) : ℤ := if a ≠ a' ∧ b ≠ b' ∧ a ≠ b then 1 else 0

private theorem oct_pair_cutA (a a' b b' : Fin 2) :
    pauliI a b * pauliI a' b' = q00 a a' b b' + q10 a a' b b' ∧
    pauliJ a b * pauliJ a' b' = q01 a a' b b' - q11 a a' b b' ∧
    pauliX a b * pauliX a' b' = q01 a a' b b' + q11 a a' b b' ∧
    pauliZ a b * pauliZ a' b' = q00 a a' b b' - q10 a a' b b' := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> decide

private theorem oct_pair_cutB (a a' b b' : Fin 2) :
    pauliI a b' * pauliI a' b = q00 a a' b b' + q11 a a' b b' ∧
    pauliJ a b' * pauliJ a' b = q01 a a' b b' - q10 a a' b b' ∧
    pauliX a b' * pauliX a' b = q01 a a' b b' + q10 a a' b b' ∧
    pauliZ a b' * pauliZ a' b = q00 a a' b b' - q11 a a' b b' := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> decide

private theorem q00_add_q01 (a a' b b' : Fin 2) :
    q00 a a' b b' + q01 a a' b b' = if a = a' ∧ b = b' then 1 else 0 := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> decide

private theorem two_mul_ite_three (p0 p1 p2 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] :
    2 * (if p0 then (1 : ℤ) else 0) * (if p1 then 1 else 0) * (if p2 then 1 else 0) =
      if p0 ∧ p1 ∧ p2 then 2 else 0 := by
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> simp [h0, h1, h2]

private theorem ite_mul_three {R : Type*} [Semiring R] (p0 p1 p2 : Prop)
    [Decidable p0] [Decidable p1] [Decidable p2] :
    (if p0 then (1 : R) else 0) * (if p1 then 1 else 0) * (if p2 then 1 else 0) =
      if p0 ∧ p1 ∧ p2 then 1 else 0 := by
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> simp [h0, h1, h2]

private theorem fin8_pair_eq_iff_bit8 (i i' j j' : Fin 8) :
    (i = i' ∧ j = j') ↔
      (bit8 i 0 = bit8 i' 0 ∧ bit8 j 0 = bit8 j' 0) ∧
      (bit8 i 1 = bit8 i' 1 ∧ bit8 j 1 = bit8 j' 1) ∧
      (bit8 i 2 = bit8 i' 2 ∧ bit8 j 2 = bit8 j' 2) := by
  rw [fin8_eq_iff_bit8 i i', fin8_eq_iff_bit8 j j']
  tauto

private theorem prod3Ring_mul_prod3Ring {R : Type*} [CommRing R]
    (f0 f1 f2 : Fin 2 → Fin 2 → R) (i i' j₁ j₂ : Fin 8) :
    prod3Ring f0 f1 f2 i j₁ * prod3Ring f0 f1 f2 i' j₂ =
      (f0 (bit8 i 0) (bit8 j₁ 0) * f0 (bit8 i' 0) (bit8 j₂ 0)) *
      (f1 (bit8 i 1) (bit8 j₁ 1) * f1 (bit8 i' 1) (bit8 j₂ 1)) *
      (f2 (bit8 i 2) (bit8 j₁ 2) * f2 (bit8 i' 2) (bit8 j₂ 2)) := by
  dsimp only [prod3Ring]
  ring

private theorem octMatZ_polarized_identity (i i' j j' : Fin 8) :
    (∑ r : Fin 8, octMatZ r i j * octMatZ r i' j') +
      (∑ r : Fin 8, octMatZ r i j' * octMatZ r i' j) =
      if i = i' ∧ j = j' then 2 else 0 := by
  obtain ⟨cA0_I, cA0_J, cA0_X, cA0_Z⟩ :=
    oct_pair_cutA (bit8 i 0) (bit8 i' 0) (bit8 j 0) (bit8 j' 0)
  obtain ⟨cA1_I, cA1_J, cA1_X, cA1_Z⟩ :=
    oct_pair_cutA (bit8 i 1) (bit8 i' 1) (bit8 j 1) (bit8 j' 1)
  obtain ⟨cA2_I, cA2_J, cA2_X, cA2_Z⟩ :=
    oct_pair_cutA (bit8 i 2) (bit8 i' 2) (bit8 j 2) (bit8 j' 2)
  obtain ⟨cB0_I, cB0_J, cB0_X, cB0_Z⟩ :=
    oct_pair_cutB (bit8 i 0) (bit8 i' 0) (bit8 j 0) (bit8 j' 0)
  obtain ⟨cB1_I, cB1_J, cB1_X, cB1_Z⟩ :=
    oct_pair_cutB (bit8 i 1) (bit8 i' 1) (bit8 j 1) (bit8 j' 1)
  obtain ⟨cB2_I, cB2_J, cB2_X, cB2_Z⟩ :=
    oct_pair_cutB (bit8 i 2) (bit8 i' 2) (bit8 j 2) (bit8 j' 2)
  have hsum : (∑ r : Fin 8, octMatZ r i j * octMatZ r i' j') +
      (∑ r : Fin 8, octMatZ r i j' * octMatZ r i' j) =
      2 * (q00 (bit8 i 0) (bit8 i' 0) (bit8 j 0) (bit8 j' 0) +
            q01 (bit8 i 0) (bit8 i' 0) (bit8 j 0) (bit8 j' 0)) *
          (q00 (bit8 i 1) (bit8 i' 1) (bit8 j 1) (bit8 j' 1) +
            q01 (bit8 i 1) (bit8 i' 1) (bit8 j 1) (bit8 j' 1)) *
          (q00 (bit8 i 2) (bit8 i' 2) (bit8 j 2) (bit8 j' 2) +
            q01 (bit8 i 2) (bit8 i' 2) (bit8 j 2) (bit8 j' 2)) := by
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    dsimp only [octMatZ]
    simp only [prod3Ring_mul_prod3Ring, cA0_I, cA0_J, cA0_X, cA0_Z,
      cA1_I, cA1_J, cA1_X, cA1_Z,
      cA2_I, cA2_J, cA2_X, cA2_Z,
      cB0_I, cB0_J, cB0_X, cB0_Z,
      cB1_I, cB1_J, cB1_X, cB1_Z,
      cB2_I, cB2_J, cB2_X, cB2_Z]
    ring
  rw [hsum, q00_add_q01, q00_add_q01, q00_add_q01, two_mul_ite_three]
  exact if_congr (fin8_pair_eq_iff_bit8 i i' j j').symm rfl rfl

private def p0F2 (a b : Fin 2) : ZMod 2 := if a = 0 ∧ b = 0 then 1 else 0
private def p1F2 (a b : Fin 2) : ZMod 2 := if a = 1 ∧ b = 1 then 1 else 0
private def e01F2 (a b : Fin 2) : ZMod 2 := if a = 0 ∧ b = 1 then 1 else 0
private def e10F2 (a b : Fin 2) : ZMod 2 := if a = 1 ∧ b = 0 then 1 else 0
private def gF2 (a b : Fin 2) : ZMod 2 := e01F2 a b + e10F2 a b
private def idF2 (a b : Fin 2) : ZMod 2 := p0F2 a b + p1F2 a b

private def maj3F2 (p0 p1 e g : Fin 2 → Fin 2 → ZMod 2) (isRight : Bool)
    (r : Fin 8) (i j : Fin 8) : ZMod 2 :=
  match r with
  | ⟨0, _⟩ => prod3Ring p0 g g i j
  | ⟨1, _⟩ => prod3Ring p1 g g i j
  | ⟨2, _⟩ => prod3Ring g p0 g i j
  | ⟨3, _⟩ => prod3Ring g p1 g i j
  | ⟨4, _⟩ => prod3Ring g g p0 i j
  | ⟨5, _⟩ => prod3Ring g g p1 i j
  | ⟨6, _⟩ =>
      match isRight with
      | true => prod3Ring g g g i j
      | false => prod3Ring e g g i j + prod3Ring g e g i j + prod3Ring g g e i j
  | ⟨7, _⟩ =>
      match isRight with
      | true =>
          prod3Ring g g g i j + prod3Ring e g g i j + prod3Ring g e g i j + prod3Ring g g e i j
      | false => prod3Ring g g g i j

private theorem f2_pair_identities (a b a' b' : Fin 2) :
    p0F2 a b * p0F2 a' b' + p1F2 a b * p1F2 a' b' +
        e01F2 a b * gF2 a' b' + gF2 a b * e01F2 a' b' = idF2 a b' * idF2 a' b ∧
    e01F2 a b' * e01F2 a' b + e10F2 a b' * e10F2 a' b +
        p0F2 a b' * idF2 a' b + idF2 a b' * p0F2 a' b = gF2 a b * gF2 a' b' ∧
    gF2 a b * gF2 a' b' + idF2 a b' * idF2 a' b = if a = a' ∧ b = b' then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> decide

private theorem f2_cube_sum {R : Type*} [CommRing R]
    (p0_0 p1_0 e0_0 g0 p0_0' p1_0' e0_0' g0'
     p0_1 p1_1 e0_1 g1 p0_1' p1_1' e0_1' g1'
     p0_2 p1_2 e0_2 g2 p0_2' p1_2' e0_2' g2' : R) :
    (p0_0 * g1 * g2) * (p0_0' * g1' * g2') +
    (p1_0 * g1 * g2) * (p1_0' * g1' * g2') +
    (g0 * p0_1 * g2) * (g0' * p0_1' * g2') +
    (g0 * p1_1 * g2) * (g0' * p1_1' * g2') +
    (g0 * g1 * p0_2) * (g0' * g1' * p0_2') +
    (g0 * g1 * p1_2) * (g0' * g1' * p1_2') +
    (e0_0 * g1 * g2 + g0 * e0_1 * g2 + g0 * g1 * e0_2) * (g0' * g1' * g2') +
    (g0 * g1 * g2) *
      (g0' * g1' * g2' + e0_0' * g1' * g2' + g0' * e0_1' * g2' + g0' * g1' * e0_2') =
    (p0_0 * p0_0' + p1_0 * p1_0' + e0_0 * g0' + g0 * e0_0') * (g1 * g1') * (g2 * g2') +
    (g0 * g0') * (p0_1 * p0_1' + p1_1 * p1_1' + e0_1 * g1' + g1 * e0_1') * (g2 * g2') +
    (g0 * g0') * (g1 * g1') * (p0_2 * p0_2' + p1_2 * p1_2' + e0_2 * g2' + g2 * e0_2') +
    (g0 * g0') * (g1 * g1') * (g2 * g2') := by
  ring

private theorem f2_cube_combine {R : Type*} [CommRing R] (g0 g1 g2 d0 d1 d2 : R) :
    (d0 * g1 * g2 + g0 * d1 * g2 + g0 * g1 * d2 + g0 * g1 * g2) +
    (g0 * d1 * d2 + d0 * g1 * d2 + d0 * d1 * g2 + d0 * d1 * d2) =
    (g0 + d0) * (g1 + d1) * (g2 + d2) := by
  ring

/-- Explicit `ZMod 2` `8 × 8` two-cut crossing split of rank `(8, 8)` via the collapsed
majority-split cube identity. -/
theorem isAsymTwoCutSplit_zmod2_eight_eight :
    IsAsymTwoCutSplit (ZMod 2) 8 8 8 8 := by
  refine ⟨maj3F2 p0F2 p1F2 e01F2 gF2 false, maj3F2 p0F2 p1F2 e01F2 gF2 true,
    maj3F2 e01F2 e10F2 p0F2 idF2 false, maj3F2 e01F2 e10F2 p0F2 idF2 true, fun i i' j j' => ?_⟩
  obtain ⟨id0_A, id0_B, id0_sum⟩ :=
    f2_pair_identities (bit8 i 0) (bit8 j 0) (bit8 i' 0) (bit8 j' 0)
  obtain ⟨id1_A, id1_B, id1_sum⟩ :=
    f2_pair_identities (bit8 i 1) (bit8 j 1) (bit8 i' 1) (bit8 j' 1)
  obtain ⟨id2_A, id2_B, id2_sum⟩ :=
    f2_pair_identities (bit8 i 2) (bit8 j 2) (bit8 i' 2) (bit8 j' 2)
  have hsumA : (∑ r : Fin 8,
        maj3F2 p0F2 p1F2 e01F2 gF2 false r i j * maj3F2 p0F2 p1F2 e01F2 gF2 true r i' j') =
      (idF2 (bit8 i 0) (bit8 j' 0) * idF2 (bit8 i' 0) (bit8 j 0)) *
        (gF2 (bit8 i 1) (bit8 j 1) * gF2 (bit8 i' 1) (bit8 j' 1)) *
        (gF2 (bit8 i 2) (bit8 j 2) * gF2 (bit8 i' 2) (bit8 j' 2)) +
      (gF2 (bit8 i 0) (bit8 j 0) * gF2 (bit8 i' 0) (bit8 j' 0)) *
        (idF2 (bit8 i 1) (bit8 j' 1) * idF2 (bit8 i' 1) (bit8 j 1)) *
        (gF2 (bit8 i 2) (bit8 j 2) * gF2 (bit8 i' 2) (bit8 j' 2)) +
      (gF2 (bit8 i 0) (bit8 j 0) * gF2 (bit8 i' 0) (bit8 j' 0)) *
        (gF2 (bit8 i 1) (bit8 j 1) * gF2 (bit8 i' 1) (bit8 j' 1)) *
        (idF2 (bit8 i 2) (bit8 j' 2) * idF2 (bit8 i' 2) (bit8 j 2)) +
      (gF2 (bit8 i 0) (bit8 j 0) * gF2 (bit8 i' 0) (bit8 j' 0)) *
        (gF2 (bit8 i 1) (bit8 j 1) * gF2 (bit8 i' 1) (bit8 j' 1)) *
        (gF2 (bit8 i 2) (bit8 j 2) * gF2 (bit8 i' 2) (bit8 j' 2)) := by
    rw [Fin.sum_univ_eight]
    dsimp only [maj3F2, prod3Ring]
    rw [f2_cube_sum, id0_A, id1_A, id2_A]
  have hsumB : (∑ r : Fin 8,
        maj3F2 e01F2 e10F2 p0F2 idF2 false r i j' * maj3F2 e01F2 e10F2 p0F2 idF2 true r i' j) =
      (gF2 (bit8 i 0) (bit8 j 0) * gF2 (bit8 i' 0) (bit8 j' 0)) *
        (idF2 (bit8 i 1) (bit8 j' 1) * idF2 (bit8 i' 1) (bit8 j 1)) *
        (idF2 (bit8 i 2) (bit8 j' 2) * idF2 (bit8 i' 2) (bit8 j 2)) +
      (idF2 (bit8 i 0) (bit8 j' 0) * idF2 (bit8 i' 0) (bit8 j 0)) *
        (gF2 (bit8 i 1) (bit8 j 1) * gF2 (bit8 i' 1) (bit8 j' 1)) *
        (idF2 (bit8 i 2) (bit8 j' 2) * idF2 (bit8 i' 2) (bit8 j 2)) +
      (idF2 (bit8 i 0) (bit8 j' 0) * idF2 (bit8 i' 0) (bit8 j 0)) *
        (idF2 (bit8 i 1) (bit8 j' 1) * idF2 (bit8 i' 1) (bit8 j 1)) *
        (gF2 (bit8 i 2) (bit8 j 2) * gF2 (bit8 i' 2) (bit8 j' 2)) +
      (idF2 (bit8 i 0) (bit8 j' 0) * idF2 (bit8 i' 0) (bit8 j 0)) *
        (idF2 (bit8 i 1) (bit8 j' 1) * idF2 (bit8 i' 1) (bit8 j 1)) *
        (idF2 (bit8 i 2) (bit8 j' 2) * idF2 (bit8 i' 2) (bit8 j 2)) := by
    rw [Fin.sum_univ_eight]
    dsimp only [maj3F2, prod3Ring]
    rw [f2_cube_sum, id0_B, id1_B, id2_B]
  rw [hsumA, hsumB, f2_cube_combine, id0_sum, id1_sum, id2_sum, ite_mul_three]
  exact if_congr (fin8_pair_eq_iff_bit8 i i' j j').symm rfl rfl

/-- Explicit `Spin(7)` / octonion `8 × 8` two-cut crossing split of rank `(8, 8)` over any
commutative ring `K` in which `2` is invertible. -/
theorem isAsymTwoCutSplit_eight_eight_of_invertibleTwo (K : Type*) [CommRing K]
    [Invertible (2 : K)] :
    IsAsymTwoCutSplit K 8 8 8 8 := by
  refine ⟨fun r i j => ⅟(2 : K) * (octMatZ r i j : K),
    fun r i' j' => (octMatZ r i' j' : K),
    fun r i j' => ⅟(2 : K) * (octMatZ r i j' : K),
    fun r i' j => (octMatZ r i' j : K), fun i i' j j' => ?_⟩
  have hid := congrArg (Int.castRingHom K) (octMatZ_polarized_identity i i' j j')
  simp only [map_add, map_sum, map_mul, apply_ite (Int.castRingHom K), map_ofNat, map_zero,
    Int.coe_castRingHom] at hid
  have hmul : ⅟(2 : K) *
      ((∑ r : Fin 8, (octMatZ r i j : K) * (octMatZ r i' j' : K)) +
        ∑ r : Fin 8, (octMatZ r i j' : K) * (octMatZ r i' j : K)) =
      if i = i' ∧ j = j' then 1 else 0 := by
    rw [hid]
    split_ifs
    · exact invOf_mul_self (2 : K)
    · exact mul_zero _
  rw [← hmul, mul_add, mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun r _ => by
    dsimp only
    exact mul_assoc (⅟(2 : K)) _ _

private theorem twoCutCrossingRank_eight_eight_le (K : Type*) [Field K] :
    twoCutCrossingRank K 8 8 ≤ 8 := by
  rw [twoCutCrossingRank_le_iff]
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact isAsymTwoCutSplit_zmod2_eight_eight.map (ZMod.castHom (dvd_refl 2) K)
  · have : Invertible (2 : K) := invertibleOfNonzero h2
    exact isAsymTwoCutSplit_eight_eight_of_invertibleTwo K

/-- **Exact all-field `8 × 8` two-cut crossing rank** (original to this formalization; after
Hurwitz 1898 and Radon 1922 for composition-of-squares dimensions; exact locator not verified
offline): over **every** field `K` (including `ZMod 2`), `twoCutCrossingRank K 8 8 = 8`. -/
theorem twoCutCrossingRank_eight_eight (K : Type*) [Field K] :
    twoCutCrossingRank K 8 8 = 8 :=
  le_antisymm (twoCutCrossingRank_eight_eight_le K) (eight_le_twoCutCrossingRank_eight_eight K)

end EightByEight

end Cslib.Tensor
