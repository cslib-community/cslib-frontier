/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
# Computable Rational Fourier–Motzkin Engine and Zonotope Fiber Intervals

Purely algebraic, zero-`Real` (`assert_not_exists Real`) formalization of a computable rational
Fourier–Motzkin elimination engine (`FMConstraint`, `fmElimLast`, `fmFeasible`) and its
application to closed and relative-interior lattice points of integer zonotopes `t · Z(V) ⊂ ℚ^d`:

1. **Zonotope membership & computable lattice-point enumerators:** `InZonotope`, `InZonotopeRelInt`,
   computable Fourier–Motzkin decidability instances (`zonotopeFMFeasible`,
   `zonotopeFMFeasible_eq_true_iff`), and computable finite sets `zonotopeLatticePts` and
   `zonotopeRelIntLatticePts` with exact membership characterization (`mem_zonotopeLatticePts_iff`).
2. **Fiber interval projection:** multi-variable Fourier–Motzkin elimination (`fmElimMany`) proves
   that every projected zonotope fiber over `x' ∈ ℤ^{d'}` is an exact rational interval `[a, b]`
   (closed case) or `(a, b)` (non-coloop relative-interior case).

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.InZonotope`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InZonotopeRelInt`: closed and strict open-coefficient
  (relative-interior for `1 ≤ t`) membership in the `t`-dilated integer zonotope `t · Z(V) ⊂ ℚ^d`.
* `Cslib.Combinatorics.OrderedFieldConvexity.FMConstraint`,
  `Cslib.Combinatorics.OrderedFieldConvexity.fmElimLast`,
  `Cslib.Combinatorics.OrderedFieldConvexity.fmFeasible`: computable rational Fourier–Motzkin
  inequality constraints and feasibility decision procedure.
* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeConstraints`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeFMFeasible`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeLatticePts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeRelIntLatticePts`: computable Fourier–Motzkin
  zonotope membership test and lattice-point enumerators.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.zonotopeFMFeasible_eq_true_iff`: soundness and
  completeness of computable Fourier–Motzkin decidability for `InZonotope` and `InZonotopeRelInt`.
* `Cslib.Combinatorics.OrderedFieldConvexity.mem_zonotopeLatticePts_iff`: exact membership
  characterization for `zonotopeLatticePts` and `zonotopeRelIntLatticePts`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_zonotope_fiber_closed_bounds`,
  `Cslib.Combinatorics.OrderedFieldConvexity.exists_zonotope_fiber_open_bounds_noncoloop`: exact
  rational interval characterizations of 1D zonotope fibers.

## Implementation notes

Normal-form lemmas for `FMConstraint.holds` (`FMConstraint.holds_nonstrict_iff`,
`FMConstraint.holds_neg_unit`, `FMConstraint.holds_pos_unit`) and list membership in `fmElimLast`
keep both the feasibility soundness proof and the fiber-constraint projections short and
structured without large `simp only` expansions.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### Closed and Relative-Interior Zonotope Membership -/

/-- Membership in the closed `t`-dilated zonotope `t · Z(V) ⊂ ℚ^d`. -/
@[expose] def InZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ lam : Fin m → ℚ, (∀ i : Fin m, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
    ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)

/-- Strict open-coefficient zonotope membership `∃ lam, (∀ i, 0 < lam i ∧ lam i < t) ∧ ...`
matching the relative interior `(t · Z(V))° ⊂ ℚ^d` when `1 ≤ t` (at `t = 0`, this holds iff
`m = 0 ∧ z = 0`). -/
@[expose] def InZonotopeRelInt {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) : Prop :=
  ∃ lam : Fin m → ℚ, (∀ i : Fin m, 0 < lam i ∧ lam i < (t : ℚ)) ∧
    ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ)

/-! ### Computable Rational Fourier–Motzkin Decision Engine -/

/-- A rational linear inequality `∑ i, coeff i * x i ≤ rhs` (or `< rhs` when `strict = true`). -/
structure FMConstraint (n : ℕ) where
  /-- Rational coefficient vector. -/
  coeff : Fin n → ℚ
  /-- Rational right-hand side. -/
  rhs : ℚ
  /-- Whether the inequality is strict (`<`) rather than nonstrict (`≤`). -/
  strict : Bool

private def FMConstraint.holds {n : ℕ} (c : FMConstraint n) (x : Fin n → ℚ) : Prop :=
  let lhs := ∑ i : Fin n, c.coeff i * x i
  if c.strict then lhs < c.rhs else lhs ≤ c.rhs

private def fmSat {n : ℕ} (cs : List (FMConstraint n)) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ cs, c.holds x

/-- Single-variable Fourier–Motzkin elimination of the last coordinate `Fin.last n`. -/
@[expose] def fmElimLast {n : ℕ} (cs : List (FMConstraint (n + 1))) : List (FMConstraint n) :=
  let zeros := cs.filterMap fun c =>
    if c.coeff (Fin.last n) = 0 then
      some ⟨fun i => c.coeff i.castSucc, c.rhs, c.strict⟩
    else none
  let pos := cs.filter fun c => decide (0 < c.coeff (Fin.last n))
  let neg := cs.filter fun c => decide (c.coeff (Fin.last n) < 0)
  let pairs := neg.flatMap fun l =>
    pos.map fun u =>
      let a := -l.coeff (Fin.last n)
      let b := u.coeff (Fin.last n)
      ⟨fun i => a * u.coeff i.castSucc + b * l.coeff i.castSucc,
        a * u.rhs + b * l.rhs, l.strict || u.strict⟩
  zeros ++ pairs

/-- Computable Fourier–Motzkin feasibility test for a finite system of rational linear
inequalities. -/
@[expose] def fmFeasible : ∀ {n : ℕ}, List (FMConstraint n) → Bool
  | 0, cs => cs.all fun c => if c.strict then decide (0 < c.rhs) else decide (0 ≤ c.rhs)
  | _ + 1, cs => fmFeasible (fmElimLast cs)

section FourierMotzkinCore

private theorem FMConstraint.holds_nonstrict_iff {n : ℕ} (coeff : Fin n → ℚ) (rhs : ℚ)
    (x : Fin n → ℚ) :
    FMConstraint.holds ⟨coeff, rhs, false⟩ x ↔ (∑ i : Fin n, coeff i * x i) ≤ rhs := by
  simp [FMConstraint.holds]

private theorem FMConstraint.holds_neg_unit {n : ℕ} (i : Fin n) (strict : Bool) (x : Fin n → ℚ) :
    FMConstraint.holds ⟨fun k => if k = i then -1 else 0, 0, strict⟩ x ↔
      if strict then 0 < x i else 0 ≤ x i := by
  cases strict <;> simp [FMConstraint.holds]

private theorem FMConstraint.holds_pos_unit {n : ℕ} (i : Fin n) (rhs : ℚ) (strict : Bool)
    (x : Fin n → ℚ) :
    FMConstraint.holds ⟨fun k => if k = i then 1 else 0, rhs, strict⟩ x ↔
      if strict then x i < rhs else x i ≤ rhs := by
  cases strict <;> simp [FMConstraint.holds]

private theorem mem_fmElimLast_iff {n : ℕ} {cs : List (FMConstraint (n + 1))} {c : FMConstraint n} :
    c ∈ fmElimLast cs ↔
      (∃ c₀ ∈ cs, c₀.coeff (Fin.last n) = 0 ∧
        c = ⟨fun i => c₀.coeff i.castSucc, c₀.rhs, c₀.strict⟩) ∨
      (∃ l ∈ cs, l.coeff (Fin.last n) < 0 ∧
        ∃ u ∈ cs, 0 < u.coeff (Fin.last n) ∧
          c = ⟨fun i => (-l.coeff (Fin.last n)) * u.coeff i.castSucc +
              u.coeff (Fin.last n) * l.coeff i.castSucc,
            (-l.coeff (Fin.last n)) * u.rhs + u.coeff (Fin.last n) * l.rhs,
            l.strict || u.strict⟩) := by
  unfold fmElimLast
  rw [List.mem_append, List.mem_filterMap, List.mem_flatMap]
  constructor
  · rintro (⟨c₀, hc₀, hmatch⟩ | ⟨l, hl, hc_map⟩)
    · split_ifs at hmatch with h0
      cases hmatch
      exact Or.inl ⟨c₀, hc₀, h0, rfl⟩
    · rw [List.mem_filter, decide_eq_true_eq] at hl
      rw [List.mem_map] at hc_map
      obtain ⟨u, hu, rfl⟩ := hc_map
      rw [List.mem_filter, decide_eq_true_eq] at hu
      exact Or.inr ⟨l, hl.left, hl.right, u, hu.left, hu.right, rfl⟩
  · rintro (⟨c₀, hc₀, h0, rfl⟩ | ⟨l, hl_mem, hl_neg, u, hu_mem, hu_pos, rfl⟩)
    · exact Or.inl ⟨c₀, hc₀, by simp [h0]⟩
    · refine Or.inr ⟨l, List.mem_filter.mpr ⟨hl_mem, decide_eq_true hl_neg⟩, ?_⟩
      exact List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_pos⟩, rfl⟩

/-- Forward soundness of single-variable Fourier–Motzkin elimination. -/
private theorem fmSat_elimLast_of_exists {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (x' : Fin n → ℚ) (y : ℚ) (hy : fmSat cs (Fin.snoc x' y)) :
    fmSat (fmElimLast cs) x' := by
  intro c hc
  rcases mem_fmElimLast_iff.mp hc with
    ⟨c₀, hc₀, h0, rfl⟩ | ⟨l, hl_mem, hl_neg, u, hu_mem, hu_pos, rfl⟩
  · have hholds := hy c₀ hc₀
    have hsum : ∑ i : Fin (n + 1), c₀.coeff i * (Fin.snoc x' y : Fin (n + 1) → ℚ) i =
        ∑ i : Fin n, c₀.coeff i.castSucc * x' i := by
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, h0, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
    simpa only [FMConstraint.holds, hsum] using hholds
  · have hl := hy l hl_mem
    have hu := hy u hu_mem
    simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      at hl hu ⊢
    set a := -l.coeff (Fin.last n)
    set b := u.coeff (Fin.last n)
    have ha : 0 < a := neg_pos.mpr hl_neg
    have hcomb : ∑ i : Fin n, (a * u.coeff i.castSucc + b * l.coeff i.castSucc) * x' i =
        a * (∑ i : Fin n, u.coeff i.castSucc * x' i + b * y) +
          b * (∑ i : Fin n, l.coeff i.castSucc * x' i + l.coeff (Fin.last n) * y) := by
      sum_ring [a]
    rw [hcomb]
    cases hls : l.strict <;> cases hus : u.strict <;>
      simp only [hls, hus, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hl hu ⊢
    · linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_left hl hu_pos.le]
    · linarith [mul_lt_mul_of_pos_left hu ha, mul_le_mul_of_nonneg_left hl hu_pos.le]
    · linarith [mul_le_mul_of_nonneg_left hu ha.le, mul_lt_mul_of_pos_left hl hu_pos]
    · linarith [mul_lt_mul_of_pos_left hu ha, mul_lt_mul_of_pos_left hl hu_pos]

/-- Choosing a rational number satisfying finitely many pairwise-consistent strict/nonstrict lower
and upper bounds. -/
private theorem exists_rat_between_fm_bounds {α : Type*} (L U : List α)
    (loVal hiVal : α → ℚ) (isStrict : α → Bool)
    (hpair : ∀ l ∈ L, ∀ u ∈ U,
      if isStrict l || isStrict u then loVal l < hiVal u else loVal l ≤ hiVal u) :
    ∃ y : ℚ,
      (∀ l ∈ L, if isStrict l then loVal l < y else loVal l ≤ y) ∧
      (∀ u ∈ U, if isStrict u then y < hiVal u else y ≤ hiVal u) := by
  let _ : DecidableEq α := Classical.decEq α
  let Lset : Finset α := L.toFinset
  let Uset : Finset α := U.toFinset
  by_cases hL : Lset.Nonempty
  · obtain ⟨l₀, hl₀L, hl₀_max⟩ := Finset.exists_max_image Lset loVal hL
    have hl₀ : l₀ ∈ L := List.mem_toFinset.mp hl₀L
    by_cases hU : Uset.Nonempty
    · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image Uset hiVal hU
      have hu₀ : u₀ ∈ U := List.mem_toFinset.mp hu₀U
      by_cases hlt : loVal l₀ < hiVal u₀
      · -- Strict gap `loVal l₀ < hiVal u₀`: the midpoint strictly separates all bounds.
        refine ⟨(loVal l₀ + hiVal u₀) / 2, fun l hl => ?_, fun u hu => ?_⟩
        · have hle := hl₀_max l (List.mem_toFinset.mpr hl)
          cases isStrict l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
        · have hle := hu₀_min u (List.mem_toFinset.mpr hu)
          cases isStrict u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
      · -- Tight boundary `loVal l₀ = hiVal u₀`: pairwise consistency guarantees no strict clash.
        have hle0 : loVal l₀ ≤ hiVal u₀ := by
          have hp := hpair l₀ hl₀ u₀ hu₀
          cases hst : isStrict l₀ || isStrict u₀ <;>
            simp only [hst, Bool.false_eq_true, ↓reduceIte] at hp <;> linarith
        have heq : loVal l₀ = hiVal u₀ := le_antisymm hle0 (not_lt.mp hlt)
        refine ⟨loVal l₀, fun l hl => ?_, fun u hu => ?_⟩
        · have hle := hl₀_max l (List.mem_toFinset.mpr hl)
          cases hls : isStrict l
          · simpa using hle
          · simp only [↓reduceIte]
            have hp := hpair l hl u₀ hu₀
            simp only [hls, Bool.true_or, ↓reduceIte] at hp
            linarith
        · have hle := hu₀_min u (List.mem_toFinset.mpr hu)
          cases hus : isStrict u
          · simp only [Bool.false_eq_true, ↓reduceIte]
            linarith
          · simp only [↓reduceIte]
            have hp := hpair l₀ hl₀ u hu
            simp only [hus, Bool.or_true, ↓reduceIte] at hp
            exact hp
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      refine ⟨loVal l₀ + 1, fun l hl => ?_, fun u hu => ?_⟩
      · have hle := hl₀_max l (List.mem_toFinset.mpr hl)
        cases isStrict l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
      · have hmem : u ∈ Uset := List.mem_toFinset.mpr hu
        rw [hU] at hmem
        exact (Finset.notMem_empty _ hmem).elim
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    by_cases hU : Uset.Nonempty
    · obtain ⟨u₀, hu₀U, hu₀_min⟩ := Finset.exists_min_image Uset hiVal hU
      refine ⟨hiVal u₀ - 1, fun l hl => ?_, fun u hu => ?_⟩
      · have hmem : l ∈ Lset := List.mem_toFinset.mpr hl
        rw [hL] at hmem
        exact (Finset.notMem_empty _ hmem).elim
      · have hle := hu₀_min u (List.mem_toFinset.mpr hu)
        cases isStrict u <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      refine ⟨0, fun l hl => ?_, fun u hu => ?_⟩
      · have hmem : l ∈ Lset := List.mem_toFinset.mpr hl
        rw [hL] at hmem
        exact (Finset.notMem_empty _ hmem).elim
      · have hmem : u ∈ Uset := List.mem_toFinset.mpr hu
        rw [hU] at hmem
        exact (Finset.notMem_empty _ hmem).elim

private theorem fmSat_elimLast_iff {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (x' : Fin n → ℚ) :
    (∃ y : ℚ, fmSat cs (Fin.snoc x' y)) ↔ fmSat (fmElimLast cs) x' := by
  refine ⟨fun ⟨y, hy⟩ => fmSat_elimLast_of_exists cs x' y hy, fun helim => ?_⟩
  let pos := cs.filter fun c => decide (0 < c.coeff (Fin.last n))
  let neg := cs.filter fun c => decide (c.coeff (Fin.last n) < 0)
  let loVal (l : FMConstraint (n + 1)) : ℚ :=
    ((∑ i : Fin n, l.coeff i.castSucc * x' i) - l.rhs) / (-l.coeff (Fin.last n))
  let hiVal (u : FMConstraint (n + 1)) : ℚ :=
    (u.rhs - ∑ i : Fin n, u.coeff i.castSucc * x' i) / u.coeff (Fin.last n)
  -- Every eliminated pair keeps each lower bound from `neg` below each upper bound from `pos`.
  have hpair_ineq : ∀ l ∈ neg, ∀ u ∈ pos,
      (if l.strict || u.strict then loVal l < hiVal u else loVal l ≤ hiVal u) := by
    intro l hl u hu
    have hl' := List.mem_filter.mp hl
    have hu' := List.mem_filter.mp hu
    have hl_neg : l.coeff (Fin.last n) < 0 := of_decide_eq_true hl'.right
    have hu_pos : 0 < u.coeff (Fin.last n) := of_decide_eq_true hu'.right
    have ha : 0 < -l.coeff (Fin.last n) := neg_pos.mpr hl_neg
    have hmem : (⟨fun i => (-l.coeff (Fin.last n)) * u.coeff i.castSucc +
          u.coeff (Fin.last n) * l.coeff i.castSucc,
        (-l.coeff (Fin.last n)) * u.rhs + u.coeff (Fin.last n) * l.rhs,
        l.strict || u.strict⟩ : FMConstraint n) ∈ fmElimLast cs :=
      mem_fmElimLast_iff.mpr (Or.inr ⟨l, hl'.left, hl_neg, u, hu'.left, hu_pos, rfl⟩)
    have hcond := helim _ hmem
    simp only [FMConstraint.holds] at hcond
    have hsum_eq : ∑ i : Fin n, ((-l.coeff (Fin.last n)) * u.coeff i.castSucc +
          u.coeff (Fin.last n) * l.coeff i.castSucc) * x' i =
        (-l.coeff (Fin.last n)) * (∑ i : Fin n, u.coeff i.castSucc * x' i) +
          u.coeff (Fin.last n) * (∑ i : Fin n, l.coeff i.castSucc * x' i) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum_eq] at hcond
    dsimp only [loVal, hiVal]
    cases hst : l.strict || u.strict <;>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
    · rw [div_le_div_iff₀ ha hu_pos]
      linarith
    · rw [div_lt_div_iff₀ ha hu_pos]
      linarith
  obtain ⟨y, hy_lo, hy_hi⟩ :=
    exists_rat_between_fm_bounds neg pos loVal hiVal FMConstraint.strict hpair_ineq
  refine ⟨y, fun c hc => ?_⟩
  simp only [FMConstraint.holds, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rcases lt_trichotomy (c.coeff (Fin.last n)) 0 with hneg | hzero | hpos
  · have hlo := hy_lo c (List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩)
    have ha : 0 < -c.coeff (Fin.last n) := neg_pos.mpr hneg
    cases hcs : c.strict
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte, loVal] at hlo ⊢
      linarith [(div_le_iff₀ ha).mp hlo]
    · simp only [hcs, ↓reduceIte, loVal] at hlo ⊢
      linarith [(div_lt_iff₀ ha).mp hlo]
  · have hmem : (⟨fun i => c.coeff i.castSucc, c.rhs, c.strict⟩ : FMConstraint n) ∈
        fmElimLast cs :=
      mem_fmElimLast_iff.mpr (Or.inl ⟨c, hc, hzero, rfl⟩)
    have hcond := helim _ hmem
    simp only [FMConstraint.holds] at hcond
    simpa [hzero] using hcond
  · have hhi := hy_hi c (List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩)
    cases hcs : c.strict
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte, hiVal] at hhi ⊢
      linarith [(le_div_iff₀ hpos).mp hhi]
    · simp only [hcs, ↓reduceIte, hiVal] at hhi ⊢
      linarith [(lt_div_iff₀ hpos).mp hhi]

private theorem fmFeasible_iff : ∀ {n : ℕ} (cs : List (FMConstraint n)),
    fmFeasible cs = true ↔ ∃ x : Fin n → ℚ, fmSat cs x
  | 0, cs => by
    simp only [fmFeasible, List.all_eq_true]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun c hc => ?_⟩
      have h1 := h c hc
      simp only [FMConstraint.holds, Finset.univ_eq_empty, Finset.sum_empty]
      cases hcs : c.strict
      · simpa only [hcs, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using h1
      · simpa only [hcs, ↓reduceIte, decide_eq_true_eq] using h1
    · rintro ⟨x, hx⟩ c hc
      have h1 := hx c hc
      simp only [FMConstraint.holds, Finset.univ_eq_empty, Finset.sum_empty] at h1
      cases hcs : c.strict
      · simpa only [hcs, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using h1
      · simpa only [hcs, ↓reduceIte, decide_eq_true_eq] using h1
  | n + 1, cs => by
    rw [fmFeasible, fmFeasible_iff]
    constructor
    · rintro ⟨x', hx'⟩
      obtain ⟨y, hy⟩ := (fmSat_elimLast_iff cs x').mpr hx'
      exact ⟨Fin.snoc x' y, hy⟩
    · rintro ⟨x, hx⟩
      refine ⟨fun i => x i.castSucc, (fmSat_elimLast_iff cs _).mp ⟨x (Fin.last n), ?_⟩⟩
      have hsnoc : Fin.snoc (fun i : Fin n => x i.castSucc) (x (Fin.last n)) = x := by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rwa [hsnoc]

end FourierMotzkinCore

/-! ### Zonotope Decidability and Computable Lattice-Point Enumerators -/

/-- Rational linear inequality system encoding membership of `z` in the closed (`strict = false`)
`t`-dilated zonotope of `V` or the strict open-coefficient `InZonotopeRelInt V t z`
(`strict = true`, equal to `(t · Z(V))°` for `1 ≤ t`). -/
@[expose] def zonotopeConstraints {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ)
    (strict : Bool) : List (FMConstraint m) :=
  let loBounds := (List.finRange m).map fun i =>
    ⟨fun k => if k = i then -1 else 0, 0, strict⟩
  let hiBounds := (List.finRange m).map fun i =>
    ⟨fun k => if k = i then 1 else 0, (t : ℚ), strict⟩
  let eqPos := (List.finRange d).map fun j =>
    ⟨fun i => (V i j : ℚ), (z j : ℚ), false⟩
  let eqNeg := (List.finRange d).map fun j =>
    ⟨fun i => -(V i j : ℚ), -(z j : ℚ), false⟩
  loBounds ++ hiBounds ++ eqPos ++ eqNeg

private theorem fmSat_zonotopeConstraints {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) (lam : Fin m → ℚ) :
    fmSat (zonotopeConstraints V t z strict) lam ↔
      (∀ i : Fin m, if strict then 0 < lam i ∧ lam i < (t : ℚ)
        else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
      ∀ j : Fin d, (z j : ℚ) = ∑ i : Fin m, lam i * (V i j : ℚ) := by
  simp only [fmSat, zonotopeConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  have hcomm : ∀ j : Fin d,
      ∑ i : Fin m, (V i j : ℚ) * lam i = ∑ i : Fin m, lam i * (V i j : ℚ) := fun j =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have h1 := (FMConstraint.holds_neg_unit i strict lam).mp
        (h _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      have h2 := (FMConstraint.holds_pos_unit i (t : ℚ) strict lam).mp
        (h _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
      cases strict <;> simpa using And.intro h1 h2
    · have hp := (FMConstraint.holds_nonstrict_iff _ _ lam).mp (h _ (Or.inl (Or.inr ⟨j, rfl⟩)))
      have hn := (FMConstraint.holds_nonstrict_iff _ _ lam).mp (h _ (Or.inr ⟨j, rfl⟩))
      simp only [neg_mul, Finset.sum_neg_distrib] at hn
      rw [← hcomm j]
      linarith
  · rintro ⟨hlam, heq⟩ c hc
    rcases hc with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [FMConstraint.holds_neg_unit]
      have hi := hlam i
      cases strict <;> simpa using hi.left
    · rw [FMConstraint.holds_pos_unit]
      have hi := hlam i
      cases strict <;> simpa using hi.right
    · rw [FMConstraint.holds_nonstrict_iff, hcomm j, ← heq j]
    · rw [FMConstraint.holds_nonstrict_iff]
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hcomm j, ← heq j]

/-- Computable Fourier–Motzkin feasibility test for membership in the closed (`strict = false`)
`t`-dilated zonotope or strict open-coefficient `InZonotopeRelInt V t z` (`strict = true`, equal
to `(t · Z(V))°` for `1 ≤ t`). -/
@[expose] def zonotopeFMFeasible {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) : Bool :=
  fmFeasible (zonotopeConstraints V t z strict)

/-- Soundness and completeness of `zonotopeFMFeasible`: it returns `true` iff `InZonotope V t z`
(`strict = false`) or `InZonotopeRelInt V t z` (`strict = true`, matching `(t · Z(V))°` for
`1 ≤ t`). -/
theorem zonotopeFMFeasible_eq_true_iff {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) (strict : Bool) :
    zonotopeFMFeasible V t z strict = true ↔
      if strict then InZonotopeRelInt V t z else InZonotope V t z := by
  unfold zonotopeFMFeasible
  rw [fmFeasible_iff]
  cases strict with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, InZonotope]
    exact exists_congr fun lam => by
      simpa only [Bool.false_eq_true, ↓reduceIte] using fmSat_zonotopeConstraints V t z false lam
  | true =>
    simp only [↓reduceIte, InZonotopeRelInt]
    exact exists_congr fun lam => by
      simpa only [↓reduceIte] using fmSat_zonotopeConstraints V t z true lam

/-- Computable Fourier–Motzkin decidability of `InZonotope V t z`. -/
instance instDecidableInZonotope {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) : Decidable (InZonotope V t z) :=
  decidable_of_iff (zonotopeFMFeasible V t z false = true) (by
    simpa using zonotopeFMFeasible_eq_true_iff V t z false)

/-- Computable Fourier–Motzkin decidability of `InZonotopeRelInt V t z`. -/
instance instDecidableInZonotopeRelInt {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ)
    (z : Fin d → ℤ) : Decidable (InZonotopeRelInt V t z) :=
  decidable_of_iff (zonotopeFMFeasible V t z true = true) (by
    simpa using zonotopeFMFeasible_eq_true_iff V t z true)

/-- Computable finite set of integer lattice points in the closed `t`-dilated zonotope. -/
@[expose] def zonotopeLatticePts {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    Finset (Fin d → ℤ) :=
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d =>
      let B : ℤ := (t : ℤ) * ∑ i : Fin m, |V i j|
      Finset.Icc (-B) B
  box.filter fun z => decide (InZonotope V t z)

/-- Computable finite set of integer lattice points satisfying `InZonotopeRelInt V t z` (equal to
the relative-interior lattice points `(t · Z(V))° ∩ ℤ^d` for `1 ≤ t`). -/
@[expose] def zonotopeRelIntLatticePts {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) :
    Finset (Fin d → ℤ) :=
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j : Fin d =>
      let B : ℤ := (t : ℤ) * ∑ i : Fin m, |V i j|
      Finset.Icc (-B) B
  box.filter fun z => decide (InZonotopeRelInt V t z)

private theorem abs_le_zonotope_box {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ)
    (hz : InZonotope V t z) (j : Fin d) :
    -(t : ℤ) * ∑ i : Fin m, |V i j| ≤ z j ∧ z j ≤ (t : ℤ) * ∑ i : Fin m, |V i j| := by
  obtain ⟨lam, hlam, heq⟩ := hz
  have hQ : |(z j : ℚ)| ≤ ((t : ℤ) * ∑ i : Fin m, |V i j| : ℚ) := by
    rw [heq j]
    calc |∑ i : Fin m, lam i * (V i j : ℚ)|
        ≤ ∑ i : Fin m, |lam i * (V i j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, lam i * |(V i j : ℚ)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hlam i).left]
      _ ≤ ∑ i : Fin m, (t : ℚ) * |(V i j : ℚ)| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlam i).right (abs_nonneg _)
      _ = ((t : ℤ) * ∑ i : Fin m, |V i j| : ℚ) := by
          rw [← Finset.mul_sum]
          push_cast
          rfl
  have hZ : |z j| ≤ (t : ℤ) * ∑ i : Fin m, |V i j| := by
    have h1 : ((|z j| : ℤ) : ℚ) ≤ (((t : ℤ) * ∑ i : Fin m, |V i j| : ℤ) : ℚ) := by
      simpa using hQ
    exact_mod_cast h1
  have hpair := abs_le.mp hZ
  exact ⟨by linarith [hpair.left], hpair.right⟩

/-- Exact membership characterization for `zonotopeLatticePts` and `zonotopeRelIntLatticePts`. -/
theorem mem_zonotopeLatticePts_iff {m d : ℕ} (V : Fin m → Fin d → ℤ) (t : ℕ) (z : Fin d → ℤ) :
    (z ∈ zonotopeLatticePts V t ↔ InZonotope V t z) ∧
    (z ∈ zonotopeRelIntLatticePts V t ↔ InZonotopeRelInt V t z) := by
  constructor
  · unfold zonotopeLatticePts
    rw [Finset.mem_filter, Fintype.mem_piFinset, decide_eq_true_eq]
    refine ⟨fun h => h.right, fun hz => ⟨fun j => ?_, hz⟩⟩
    rw [Finset.mem_Icc]
    have hb := abs_le_zonotope_box V t z hz j
    exact ⟨by linarith [hb.left], hb.right⟩
  · unfold zonotopeRelIntLatticePts
    rw [Finset.mem_filter, Fintype.mem_piFinset, decide_eq_true_eq]
    refine ⟨fun h => h.right, fun hz => ⟨fun j => ?_, hz⟩⟩
    rw [Finset.mem_Icc]
    have hz_cl : InZonotope V t z := by
      obtain ⟨lam, hlam, heq⟩ := hz
      exact ⟨lam, fun i => ⟨(hlam i).left.le, (hlam i).right.le⟩, heq⟩
    have hb := abs_le_zonotope_box V t z hz_cl j
    exact ⟨by linarith [hb.left], hb.right⟩

/-! ### Multi-Variable Elimination and 1D Zonotope Fiber Intervals -/

section ZonotopeFiberIntervals

private def fmElimMany {k : ℕ} : ∀ {n : ℕ}, List (FMConstraint (k + n)) → List (FMConstraint k)
  | 0, cs => cs
  | _ + 1, cs => fmElimMany (fmElimLast cs)

private theorem fmElimLast_all_nonstrict {n : ℕ} (cs : List (FMConstraint (n + 1)))
    (hns : ∀ c ∈ cs, c.strict = false) :
    ∀ c ∈ fmElimLast cs, c.strict = false := by
  intro c hc
  rcases mem_fmElimLast_iff.mp hc with
    ⟨c₀, hc₀, _, rfl⟩ | ⟨l, hl_mem, _, u, hu_mem, _, rfl⟩
  · exact hns c₀ hc₀
  · simp [hns l hl_mem, hns u hu_mem]

private theorem fmElimMany_all_nonstrict {k : ℕ} :
    ∀ {n : ℕ} (cs : List (FMConstraint (k + n))),
      (∀ c ∈ cs, c.strict = false) → ∀ c ∈ fmElimMany cs, c.strict = false
  | 0, _, hns => hns
  | _ + 1, cs, hns => fmElimMany_all_nonstrict (fmElimLast cs) (fmElimLast_all_nonstrict cs hns)

private def fmAppend {k : ℕ} : ∀ {n : ℕ}, (Fin k → ℚ) → (Fin n → ℚ) → Fin (k + n) → ℚ
  | 0, x, _ => x
  | _ + 1, x, w => Fin.snoc (fmAppend x fun i => w i.castSucc) (w (Fin.last _))

private theorem fmAppend_castAdd {k : ℕ} :
    ∀ {n : ℕ} (x : Fin k → ℚ) (w : Fin n → ℚ) (j : Fin k),
      fmAppend x w (Fin.castAdd n j) = x j
  | 0, _, _, _ => rfl
  | n + 1, x, w, j => by
    have hidx : Fin.castAdd (n + 1) j = (Fin.castAdd n j).castSucc := by
      apply Fin.ext
      rfl
    rw [hidx, fmAppend, Fin.snoc_castSucc]
    exact fmAppend_castAdd x (fun i => w i.castSucc) j

private theorem fmAppend_natAdd {k : ℕ} :
    ∀ {n : ℕ} (x : Fin k → ℚ) (w : Fin n → ℚ) (i : Fin n),
      fmAppend x w (Fin.natAdd k i) = w i
  | 0, _, _, i => i.elim0
  | n + 1, x, w, i => by
    refine Fin.lastCases ?_ ?_ i
    · have hidx : Fin.natAdd k (Fin.last n) = Fin.last (k + n) := by
        apply Fin.ext
        simp
      rw [hidx, fmAppend]
      exact Fin.snoc_last _ _
    · intro i'
      have hidx : Fin.natAdd k i'.castSucc = (Fin.natAdd k i').castSucc := by
        apply Fin.ext
        simp
      rw [hidx, fmAppend, Fin.snoc_castSucc]
      exact fmAppend_natAdd x (fun j => w j.castSucc) i'

private theorem fmSat_elimMany_iff {k : ℕ} :
    ∀ {n : ℕ} (cs : List (FMConstraint (k + n))) (x : Fin k → ℚ),
      (∃ w : Fin n → ℚ, fmSat cs (fmAppend x w)) ↔ fmSat (fmElimMany cs) x
  | 0, cs, x => by
    simp only [fmElimMany, fmAppend]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | n + 1, cs, x => by
    rw [fmElimMany, ← fmSat_elimMany_iff (fmElimLast cs) x]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun i => w i.castSucc, (fmSat_elimLast_iff cs _).mp ⟨w (Fin.last n), hw⟩⟩
    · rintro ⟨w', hw'⟩
      obtain ⟨y, hy⟩ := (fmSat_elimLast_iff cs (fmAppend x w')).mpr hw'
      refine ⟨Fin.snoc w' y, ?_⟩
      have heq : fmAppend x (Fin.snoc w' y) = Fin.snoc (fmAppend x w') y := by
        rw [fmAppend]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rwa [heq]

private def zonotopeFiberConstraints {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ)
    (x' : Fin d' → ℤ) (strict : Bool) : List (FMConstraint (1 + m)) :=
  let loBounds := (List.finRange m).map fun i =>
    ⟨fun k : Fin (1 + m) => if k = Fin.natAdd 1 i then -1 else 0, 0, strict⟩
  let hiBounds := (List.finRange m).map fun i =>
    ⟨fun k : Fin (1 + m) => if k = Fin.natAdd 1 i then 1 else 0, (t : ℚ), strict⟩
  let projPos := (List.finRange d').map fun j =>
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 0 else (V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
      (x' j : ℚ), false⟩
  let projNeg := (List.finRange d').map fun j =>
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 0 else -(V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
      -(x' j : ℚ), false⟩
  let lastPos : FMConstraint (1 + m) :=
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then -1 else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩
  let lastNeg : FMConstraint (1 + m) :=
    ⟨fun k : Fin (1 + m) =>
      if h : k.val = 0 then 1 else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩
  loBounds ++ hiBounds ++ projPos ++ projNeg ++ [lastPos, lastNeg]

private theorem mem_zonotopeFiberConstraints_iff {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ)
    (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool) (c : FMConstraint (1 + m)) :
    c ∈ zonotopeFiberConstraints V' t x' strict ↔
      (∃ i : Fin m, ⟨fun k => if k = Fin.natAdd 1 i then -1 else 0, 0, strict⟩ = c) ∨
      (∃ i : Fin m, ⟨fun k => if k = Fin.natAdd 1 i then 1 else 0, (t : ℚ), strict⟩ = c) ∨
      (∃ j : Fin d', ⟨fun k =>
        if h : k.val = 0 then 0 else (V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
        (x' j : ℚ), false⟩ = c) ∨
      (∃ j : Fin d', ⟨fun k =>
        if h : k.val = 0 then 0 else -(V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ),
        -(x' j : ℚ), false⟩ = c) ∨
      c = ⟨fun k =>
        if h : k.val = 0 then -1 else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩ ∨
      c = ⟨fun k =>
        if h : k.val = 0 then 1 else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ), 0, false⟩ := by
  unfold zonotopeFiberConstraints
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  tauto

private theorem sum_fin_one_add {m : ℕ} (f : Fin (1 + m) → ℚ) :
    ∑ k : Fin (1 + m), f k = f (Fin.castAdd m 0) + ∑ i : Fin m, f (Fin.natAdd 1 i) := by
  let e : Fin (1 + m) ≃ Fin (m + 1) := finCongr (Nat.add_comm 1 m)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Fin.ext
    simp [e, Nat.add_comm]

private theorem sum_fmAppend_split {m : ℕ} (c₀ : ℚ) (f : Fin m → ℚ) (y : ℚ) (lam : Fin m → ℚ) :
    ∑ k : Fin (1 + m),
        (if h : k.val = 0 then c₀ else f ⟨k.val - 1, by omega⟩) *
          fmAppend (fun _ : Fin 1 => y) lam k =
      c₀ * y + ∑ i : Fin m, lam i * f i := by
  rw [sum_fin_one_add, fmAppend_castAdd]
  simp only [Fin.val_castAdd, Fin.val_zero, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : (Fin.natAdd 1 i).val ≠ 0 := by simp
  rw [dite_eq_right hne, fmAppend_natAdd]
  have hidx : (⟨(Fin.natAdd 1 i).val - 1, by simp⟩ : Fin m) = i := Fin.ext (by simp)
  rw [hidx, mul_comm]

private theorem fmSat_zonotopeFiberConstraints {m d' : ℕ} (V' : Fin m → Fin (d' + 1) → ℤ)
    (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool) (y : ℚ) (lam : Fin m → ℚ) :
    fmSat (zonotopeFiberConstraints V' t x' strict) (fmAppend (fun _ : Fin 1 => y) lam) ↔
      (∀ i : Fin m, if strict then 0 < lam i ∧ lam i < (t : ℚ)
        else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
      (∀ j : Fin d', (x' j : ℚ) = ∑ i : Fin m, lam i * (V' i j.castSucc : ℚ)) ∧
      y = ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
  have hsum_proj : ∀ j : Fin d',
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (0 : ℚ) else (V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ)) *
          fmAppend (fun _ : Fin 1 => y) lam k =
      ∑ i : Fin m, lam i * (V' i j.castSucc : ℚ) := fun j => by
    simpa using sum_fmAppend_split 0 (fun i => (V' i j.castSucc : ℚ)) y lam
  have hsum_proj_neg : ∀ j : Fin d',
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (0 : ℚ) else -(V' ⟨k.val - 1, by omega⟩ j.castSucc : ℚ)) *
          fmAppend (fun _ : Fin 1 => y) lam k =
      -(∑ i : Fin m, lam i * (V' i j.castSucc : ℚ)) := fun j => by
    simpa [mul_neg, Finset.sum_neg_distrib] using
      sum_fmAppend_split 0 (fun i => -(V' i j.castSucc : ℚ)) y lam
  have hsum_last :
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (-1 : ℚ) else (V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ)) *
          fmAppend (fun _ : Fin 1 => y) lam k =
      -y + ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
    simpa using sum_fmAppend_split (-1) (fun i => (V' i (Fin.last d') : ℚ)) y lam
  have hsum_last_neg :
      ∑ k : Fin (1 + m),
        (if h : k.val = 0 then (1 : ℚ) else -(V' ⟨k.val - 1, by omega⟩ (Fin.last d') : ℚ)) *
          fmAppend (fun _ : Fin 1 => y) lam k =
      y - ∑ i : Fin m, lam i * (V' i (Fin.last d') : ℚ) := by
    simpa [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using
      sum_fmAppend_split 1 (fun i => -(V' i (Fin.last d') : ℚ)) y lam
  unfold fmSat
  simp_rw [mem_zonotopeFiberConstraints_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, ?_⟩
    · have h1 := (FMConstraint.holds_neg_unit (Fin.natAdd 1 i) strict _).mp
        (h _ (Or.inl ⟨i, rfl⟩))
      have h2 := (FMConstraint.holds_pos_unit (Fin.natAdd 1 i) (t : ℚ) strict _).mp
        (h _ (Or.inr (Or.inl ⟨i, rfl⟩)))
      rw [fmAppend_natAdd] at h1 h2
      cases strict <;> simpa using And.intro h1 h2
    · have hp := (FMConstraint.holds_nonstrict_iff _ _ _).mp
        (h _ (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
      have hn := (FMConstraint.holds_nonstrict_iff _ _ _).mp
        (h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
      rw [hsum_proj j] at hp
      rw [hsum_proj_neg j] at hn
      linarith
    · have hp := (FMConstraint.holds_nonstrict_iff _ _ _).mp
        (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hn := (FMConstraint.holds_nonstrict_iff _ _ _).mp
        (h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      rw [hsum_last] at hp
      rw [hsum_last_neg] at hn
      linarith
  · rintro ⟨hlam, hproj, hlast⟩ c hc
    rcases hc with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
    · rw [FMConstraint.holds_neg_unit, fmAppend_natAdd]
      have hi := hlam i
      cases strict <;> simpa using hi.left
    · rw [FMConstraint.holds_pos_unit, fmAppend_natAdd]
      have hi := hlam i
      cases strict <;> simpa using hi.right
    · rw [FMConstraint.holds_nonstrict_iff, hsum_proj j, ← hproj j]
    · rw [FMConstraint.holds_nonstrict_iff, hsum_proj_neg j, ← hproj j]
    · rw [FMConstraint.holds_nonstrict_iff, hsum_last, hlast]
      linarith
    · rw [FMConstraint.holds_nonstrict_iff, hsum_last_neg, hlast]
      linarith

/-- A feasible bounded 1-variable Fourier–Motzkin constraint list must contain both a negative-
coefficient (lower-bound) and a positive-coefficient (upper-bound) constraint. -/
private theorem fmSat_oneVar_sign_nonempty (cs₁ : List (FMConstraint 1))
    {y₀ B : ℚ} (hy₀ : fmSat cs₁ (fun _ => y₀))
    (hB : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → |y| ≤ B) :
    (∃ c ∈ cs₁, c.coeff 0 < 0) ∧ (∃ c ∈ cs₁, 0 < c.coeff 0) := by
  constructor
  · by_contra hno
    push Not at hno
    let y₁ := min (y₀ - 1) (-B - 1)
    have hy₁ : fmSat cs₁ (fun _ => y₁) := fun c hc => by
      have hc0 := hy₀ c hc
      simp only [FMConstraint.holds, Fin.sum_univ_one] at hc0 ⊢
      have hmul : c.coeff 0 * y₁ ≤ c.coeff 0 * y₀ :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (by linarith)) (hno c hc)
      cases hcs : c.strict <;>
        simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢ <;> linarith
    linarith [min_le_right (y₀ - 1) (-B - 1), (abs_le.mp (hB y₁ hy₁)).left]
  · by_contra hno
    push Not at hno
    let y₁ := max (y₀ + 1) (B + 1)
    have hy₁ : fmSat cs₁ (fun _ => y₁) := fun c hc => by
      have hc0 := hy₀ c hc
      simp only [FMConstraint.holds, Fin.sum_univ_one] at hc0 ⊢
      have hmul : c.coeff 0 * y₁ ≤ c.coeff 0 * y₀ :=
        mul_le_mul_of_nonpos_left (le_trans (by linarith) (le_max_left _ _)) (hno c hc)
      cases hcs : c.strict <;>
        simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢ <;> linarith
    linarith [le_max_right (y₀ + 1) (B + 1), (abs_le.mp (hB y₁ hy₁)).right]

private theorem fmSat_oneVar_bounds (cs₁ : List (FMConstraint 1))
    (hne : ∃ y₀ : ℚ, fmSat cs₁ (fun _ => y₀))
    (hbdd : ∃ B : ℚ, ∀ y : ℚ, fmSat cs₁ (fun _ => y) → |y| ≤ B) :
    ∃ a b : ℚ, a ≤ b ∧
      (∀ y : ℚ, fmSat cs₁ (fun _ => y) → a ≤ y ∧ y ≤ b) ∧
      (∀ y : ℚ, a < y → y < b → fmSat cs₁ (fun _ => y)) ∧
      ((∀ c ∈ cs₁, c.strict = false) → ∀ y : ℚ, a ≤ y → y ≤ b → fmSat cs₁ (fun _ => y)) := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  let _ : DecidableEq (FMConstraint 1) := Classical.decEq _
  let neg := cs₁.filter fun c => decide (c.coeff 0 < 0)
  let pos := cs₁.filter fun c => decide (0 < c.coeff 0)
  let bnd (c : FMConstraint 1) : ℚ := c.rhs / c.coeff 0
  obtain ⟨⟨cn, hcn_mem, hcn_neg⟩, ⟨cp, hcp_mem, hcp_pos⟩⟩ := fmSat_oneVar_sign_nonempty cs₁ hy₀ hB
  have hneg_ne : neg.toFinset.Nonempty :=
    ⟨cn, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcn_mem, decide_eq_true hcn_neg⟩)⟩
  have hpos_ne : pos.toFinset.Nonempty :=
    ⟨cp, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hcp_mem, decide_eq_true hcp_pos⟩)⟩
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := Finset.exists_max_image neg.toFinset bnd hneg_ne
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Finset.exists_min_image pos.toFinset bnd hpos_ne
  -- Every feasible point lies in `[bnd l₀, bnd u₀]`, the tightest lower and upper constraints.
  have hbound : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → bnd l₀ ≤ y ∧ y ≤ bnd u₀ := by
    intro y hy
    have hl' := List.mem_filter.mp (List.mem_toFinset.mp hl₀_mem)
    have hu' := List.mem_filter.mp (List.mem_toFinset.mp hu₀_mem)
    have hl_neg : l₀.coeff 0 < 0 := of_decide_eq_true hl'.right
    have hu_pos : 0 < u₀.coeff 0 := of_decide_eq_true hu'.right
    have hly := hy l₀ hl'.left
    have huy := hy u₀ hu'.left
    simp only [FMConstraint.holds, Fin.sum_univ_one] at hly huy
    have hly_le : l₀.coeff 0 * y ≤ l₀.rhs := by
      cases hl₀s : l₀.strict <;>
        simp only [hl₀s, Bool.false_eq_true, ↓reduceIte] at hly <;> linarith
    have huy_le : u₀.coeff 0 * y ≤ u₀.rhs := by
      cases hu₀s : u₀.strict <;>
        simp only [hu₀s, Bool.false_eq_true, ↓reduceIte] at huy <;> linarith
    refine ⟨?_, ?_⟩
    · dsimp only [bnd]
      rw [div_le_iff_of_neg hl_neg]
      linarith
    · dsimp only [bnd]
      rw [le_div_iff₀ hu_pos]
      linarith
  have hsat_by : ∀ (y : ℚ),
      (∀ c ∈ cs₁, c.coeff 0 < 0 → bnd c ≤ bnd l₀ → c.holds (fun _ => y)) →
      (∀ c ∈ cs₁, 0 < c.coeff 0 → bnd u₀ ≤ bnd c → c.holds (fun _ => y)) →
      fmSat cs₁ (fun _ => y) := fun y hnegF hposF c hc => by
    rcases lt_trichotomy (c.coeff 0) 0 with hneg | hzero | hpos
    · exact hnegF c hc hneg
        (hl₀_max c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩)))
    · have hc0 := hy₀ c hc
      simpa only [FMConstraint.holds, Fin.sum_univ_one, hzero, zero_mul] using hc0
    · exact hposF c hc hpos
        (hu₀_min c (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩)))
  have hy₀_bnd := hbound y₀ hy₀
  refine ⟨bnd l₀, bnd u₀, le_trans hy₀_bnd.left hy₀_bnd.right, hbound, ?_, ?_⟩
  · intro y hlo hhi
    refine hsat_by y (fun c _ hneg hle => ?_) (fun c _ hpos hle => ?_)
    · have h1 := (div_lt_iff_of_neg hneg).mp (lt_of_le_of_lt hle hlo)
      simp only [FMConstraint.holds, Fin.sum_univ_one]
      cases c.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · have h1 := (lt_div_iff₀ hpos).mp (lt_of_lt_of_le hhi hle)
      simp only [FMConstraint.holds, Fin.sum_univ_one]
      cases c.strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · intro hns y hlo hhi
    refine hsat_by y (fun c hc hneg hle => ?_) (fun c hc hpos hle => ?_)
    · have h1 := (div_le_iff_of_neg hneg).mp (le_trans hle hlo)
      simp only [FMConstraint.holds, Fin.sum_univ_one, hns c hc, Bool.false_eq_true, ↓reduceIte]
      linarith
    · have h1 := (le_div_iff₀ hpos).mp (le_trans hhi hle)
      simp only [FMConstraint.holds, Fin.sum_univ_one, hns c hc, Bool.false_eq_true, ↓reduceIte]
      linarith

private theorem zonotope_fiber_fmElim_spec {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ) (strict : Bool)
    (hx' : ∃ lam : Fin m → ℚ,
      (∀ i, if strict then 0 < lam i ∧ lam i < (t : ℚ) else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
      ∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) :
    (∀ y : ℚ, fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y) ↔
      ∃ lam : Fin m → ℚ,
        (∀ i, if strict then 0 < lam i ∧ lam i < (t : ℚ) else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ∧
    (∃ y₀ : ℚ, fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y₀)) ∧
    (∃ B : ℚ, ∀ y : ℚ,
      fmSat (fmElimMany (zonotopeFiberConstraints V' t x' strict)) (fun _ => y) → |y| ≤ B) := by
  let cs := zonotopeFiberConstraints V' t x' strict
  let cs₁ := fmElimMany cs
  have hiff : ∀ y : ℚ, fmSat cs₁ (fun _ => y) ↔
      ∃ lam : Fin m → ℚ,
        (∀ i, if strict then 0 < lam i ∧ lam i < (t : ℚ) else 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ) := by
    intro y
    rw [← fmSat_elimMany_iff cs (fun _ => y)]
    refine exists_congr fun lam => ?_
    simpa using fmSat_zonotopeFiberConstraints V' t x' strict y lam
  refine ⟨hiff, ?_, ?_⟩
  · obtain ⟨lam, hlam, heq⟩ := hx'
    exact ⟨∑ i, lam i * (V' i (Fin.last d') : ℚ), (hiff _).mpr ⟨lam, hlam, heq, rfl⟩⟩
  · refine ⟨(t : ℚ) * ∑ i : Fin m, |(V' i (Fin.last d') : ℚ)|, fun y hy => ?_⟩
    obtain ⟨lam, hlam, _, rfl⟩ := (hiff y).mp hy
    have hlo : ∀ i : Fin m, 0 ≤ lam i := fun i => by
      have hi := hlam i
      cases strict with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hi
        exact hi.left
      | true =>
        simp only [↓reduceIte] at hi
        exact hi.left.le
    have hhi : ∀ i : Fin m, lam i ≤ (t : ℚ) := fun i => by
      have hi := hlam i
      cases strict with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hi
        exact hi.right
      | true =>
        simp only [↓reduceIte] at hi
        exact hi.right.le
    calc |∑ i, lam i * (V' i (Fin.last d') : ℚ)|
        ≤ ∑ i, |lam i * (V' i (Fin.last d') : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, lam i * |(V' i (Fin.last d') : ℚ)| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hlo i)]
      _ ≤ ∑ i, (t : ℚ) * |(V' i (Fin.last d') : ℚ)| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (abs_nonneg _)
      _ = (t : ℚ) * ∑ i, |(V' i (Fin.last d') : ℚ)| := (Finset.mul_sum _ _ _).symm

/-- Every fiber of a closed `t`-dilated zonotope over a projected lattice point `x'` is a closed
rational interval `[a, b]`. -/
theorem exists_zonotope_fiber_closed_bounds {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ)
    (hx' : InZonotope (fun i j => V' i j.castSucc) t x') :
    ∃ a b : ℚ, a ≤ b ∧ ∀ y : ℚ,
      (∃ lam : Fin m → ℚ, (∀ i, 0 ≤ lam i ∧ lam i ≤ (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ↔
      (a ≤ y ∧ y ≤ b) := by
  let cs := zonotopeFiberConstraints V' t x' false
  let cs₁ := fmElimMany cs
  obtain ⟨hiff, hne, hbdd⟩ := zonotope_fiber_fmElim_spec V' t x' false
    (by simpa only [InZonotope, Bool.false_eq_true, ↓reduceIte] using hx')
  have hns : ∀ c ∈ cs₁, c.strict = false := by
    refine fmElimMany_all_nonstrict cs fun c hc => ?_
    rcases (mem_zonotopeFiberConstraints_iff V' t x' false c).mp hc with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl <;> rfl
  obtain ⟨a, b, hab, hfwd, _, hbwd⟩ := fmSat_oneVar_bounds cs₁ hne hbdd
  refine ⟨a, b, hab, fun y => ?_⟩
  have hiff' := hiff y
  simp only [Bool.false_eq_true, ↓reduceIte] at hiff'
  rw [← hiff']
  exact ⟨hfwd y, fun h => hbwd hns y h.left h.right⟩

/-- In the non-coloop case, every fiber of the relative interior `(t · Z(V'))°` over a projected
interior lattice point `x'` is a nonempty open rational interval `(a, b)`. -/
theorem exists_zonotope_fiber_open_bounds_noncoloop {m d' : ℕ}
    (V' : Fin m → Fin (d' + 1) → ℤ) (t : ℕ) (x' : Fin d' → ℤ)
    (hx' : InZonotopeRelInt (fun i j => V' i j.castSucc) t x')
    (hnc : ∃ c : Fin m → ℚ,
      (∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0) ∧
      ∑ i, c i * (V' i (Fin.last d') : ℚ) ≠ 0) :
    ∃ a b : ℚ, a < b ∧ ∀ y : ℚ,
      (∃ lam : Fin m → ℚ, (∀ i, 0 < lam i ∧ lam i < (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ)) ↔
      (a < y ∧ y < b) := by
  -- Normalize the non-coloop direction `c` to shift the last coordinate by `+1` while fixing `x'`.
  obtain ⟨c₀, hc₀_proj, hc₀_last⟩ := hnc
  let s := ∑ i, c₀ i * (V' i (Fin.last d') : ℚ)
  let c : Fin m → ℚ := fun i => c₀ i / s
  have hc_proj : ∀ j : Fin d', ∑ i, c i * (V' i j.castSucc : ℚ) = 0 := by
    intro j
    have h1 : ∑ i, c i * (V' i j.castSucc : ℚ) = (∑ i, c₀ i * (V' i j.castSucc : ℚ)) / s := by
      sum_ring [c]
    rw [h1, hc₀_proj j, zero_div]
  have hc_last : ∑ i, c i * (V' i (Fin.last d') : ℚ) = 1 := by
    have h1 : ∑ i, c i * (V' i (Fin.last d') : ℚ) = s / s := by
      sum_ring [s, c]
    rw [h1, div_self hc₀_last]
  let cs := zonotopeFiberConstraints V' t x' true
  let cs₁ := fmElimMany cs
  obtain ⟨hiff₀, hne, hbdd⟩ := zonotope_fiber_fmElim_spec V' t x' true
    (by simpa only [InZonotopeRelInt, ↓reduceIte] using hx')
  have hiff : ∀ y : ℚ, fmSat cs₁ (fun _ => y) ↔
      ∃ lam : Fin m → ℚ, (∀ i, 0 < lam i ∧ lam i < (t : ℚ)) ∧
        (∀ j : Fin d', (x' j : ℚ) = ∑ i, lam i * (V' i j.castSucc : ℚ)) ∧
        y = ∑ i, lam i * (V' i (Fin.last d') : ℚ) := fun y => by
    simpa using hiff₀ y
  obtain ⟨a, b, _, hfwd, hbwd, _⟩ := fmSat_oneVar_bounds cs₁ hne hbdd
  -- Perturbing `lam` by `±ε • c` shows the feasible fiber set is open in `ℚ`.
  have hopen : ∀ y : ℚ, fmSat cs₁ (fun _ => y) →
      ∃ ε : ℚ, 0 < ε ∧ fmSat cs₁ (fun _ => y - ε) ∧ fmSat cs₁ (fun _ => y + ε) := by
    intro y hy
    obtain ⟨lam, hlam, hproj, rfl⟩ := (hiff y).mp hy
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp at hc_last
    have hne_m : (univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let margin (i : Fin m) : ℚ := min (lam i) ((t : ℚ) - lam i) / (|c i| + 1)
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image univ margin hne_m
    let ε := margin i₀ / 2
    have hε_pos : 0 < ε := by
      have hm0 : 0 < margin i₀ := by
        dsimp only [margin]
        apply div_pos
        · exact lt_min (hlam i₀).left (sub_pos.mpr (hlam i₀).right)
        · linarith [abs_nonneg (c i₀)]
      dsimp only [ε]
      linarith
    have hpert : ∀ δ : ℚ, |δ| ≤ ε →
        fmSat cs₁ (fun _ => (∑ i, lam i * (V' i (Fin.last d') : ℚ)) + δ) := by
      intro δ hδ
      rw [hiff]
      refine ⟨fun i => lam i + δ * c i, fun i => ?_, fun j => ?_, ?_⟩
      · have hmi : margin i₀ ≤ margin i := hi₀_min i (Finset.mem_univ _)
        have hpos_den : 0 < |c i| + 1 := by linarith [abs_nonneg (c i)]
        have hbound_c : |δ * c i| < min (lam i) ((t : ℚ) - lam i) := by
          rw [abs_mul]
          have h1 : |δ| * |c i| ≤ ε * |c i| :=
            mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
          have h2 : ε * |c i| < margin i * (|c i| + 1) := by
            have hlt_ε : ε < margin i := by
              have hε_pos' : 0 < margin i₀ / 2 := hε_pos
              dsimp only [ε]
              linarith [hmi, hε_pos']
            calc ε * |c i| ≤ ε * (|c i| + 1) := by nlinarith [hε_pos]
              _ < margin i * (|c i| + 1) :=
                  mul_lt_mul_of_pos_right hlt_ε hpos_den
          have h3 : margin i * (|c i| + 1) = min (lam i) ((t : ℚ) - lam i) :=
            div_mul_cancel₀ _ hpos_den.ne'
          linarith
        have habs := abs_lt.mp hbound_c
        have hm1 : min (lam i) ((t : ℚ) - lam i) ≤ lam i := min_le_left _ _
        have hm2 : min (lam i) ((t : ℚ) - lam i) ≤ (t : ℚ) - lam i := min_le_right _ _
        exact ⟨by linarith [habs.left, hm1], by linarith [habs.right, hm2]⟩
      · simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hc_proj j, mul_zero, add_zero, hproj j]
      · simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hc_last, mul_one]
    refine ⟨ε, hε_pos, ?_, hpert ε (by rw [abs_of_pos hε_pos])⟩
    simpa [sub_eq_add_neg] using hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hstrict : ∀ y : ℚ, fmSat cs₁ (fun _ => y) → a < y ∧ y < b := by
    intro y hy
    obtain ⟨ε, hε, hlo, hhi⟩ := hopen y hy
    exact ⟨by linarith [(hfwd _ hlo).left], by linarith [(hfwd _ hhi).right]⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_st := hstrict y₀ hy₀
  refine ⟨a, b, lt_trans hy₀_st.left hy₀_st.right, fun y => ?_⟩
  rw [← hiff y]
  exact ⟨hstrict y, fun h => hbwd y h.left h.right⟩

end ZonotopeFiberIntervals

end Cslib.Combinatorics.OrderedFieldConvexity
