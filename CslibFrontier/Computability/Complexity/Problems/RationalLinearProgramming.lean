/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Rational, Real, and Single-Variable Linear-Programming Feasibility

Extends `CslibFrontier.Computability.Complexity.Problems.LinearProgramming` ([Schrijver1986])
with three results:

1. **Ordered-field transfer for unbounded-index solutions
   (`LPFeasibility.mem_iff_exists_forall_sum_range_le`):** derived directly from
   `LPFeasibility.mem_iff_exists_forall_sum_le`, an integer system `C : List LinearInequality`
   lies in `LPFeasibility` iff it admits a solution `x : ℕ → K` over any linearly ordered field
   `K` (in particular `K = ℝ`).
2. **Rational and real systems (`RationalLPFeasibility`, `RealLPFeasibility`):** row-wise
   denominator clearing (`clearRationalSystem`) gives a polynomial-time many-one reduction from
   rational systems under `encRationalSystem` to `LPFeasibility`, showing that real and rational
   feasibility coincide (`realLPFeasibility_eq_rationalLPFeasibility`) and placing both problems in
   `NP ∩ coNP` (`rationalLPFeasibility_mem_NP_inter_coNP`, `realLPFeasibility_mem_NP_inter_coNP`).
3. **Single-variable feasibility in `P` (`singleVarLPFeasibility_mem_P`,
   `singleVarRationalLPFeasibility_mem_P`):** checking zero-coefficient bounds together with
   pairwise Fourier–Motzkin compatibility of lower and upper bounds decides single-variable integer
   and rational systems in deterministic polynomial time.

## Main definitions

* `Cslib.Complexity.RationalLinearInequality`, `Cslib.Complexity.encRationalLinearInequality`,
  `Cslib.Complexity.encRationalSystem`: rational linear inequalities and binary encoding.
* `Cslib.Complexity.RationalLPFeasibility`, `Cslib.Complexity.RealLPFeasibility`: feasibility of
  rational linear inequality systems over `ℚ` and over `ℝ`.
* `Cslib.Complexity.clearRationalSystem`: row-wise denominator clearing to integer
  `LinearInequality` systems.
* `Cslib.Complexity.SingleVarLPFeasibility`,
  `Cslib.Complexity.SingleVarRationalLPFeasibility`: single-variable slices.

## Main results

* `Cslib.Complexity.LPFeasibility.mem_iff_exists_forall_sum_range_le`: integer LP feasibility over
  `ℚ` equals unbounded-index feasibility over any linearly ordered field `K`.
* `Cslib.Complexity.realLPFeasibility_eq_rationalLPFeasibility`:
  `RealLPFeasibility = RationalLPFeasibility`.
* `Cslib.Complexity.computableInPolyTime_clearRationalSystem`,
  `Cslib.Complexity.polyTimeReducible_rationalLP_lpFeasibility`: polynomial-time denominator
  clearing reduction to `LPFeasibility`.
* `Cslib.Complexity.rationalLPFeasibility_mem_NP_inter_coNP`,
  `Cslib.Complexity.realLPFeasibility_mem_NP_inter_coNP`: membership in `NP ∩ coNP`.
* `Cslib.Complexity.singleVarLPFeasibility_mem_P`,
  `Cslib.Complexity.singleVarRationalLPFeasibility_mem_P`: membership in `P`.

## References

* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Ordered-field versus rational feasibility for integer systems -/

/-- **Feasibility over any linearly ordered field (unbounded-index form).** An integer system
`C : List LinearInequality` is feasible over `ℚ` (`C ∈ LPFeasibility`) iff it admits a solution
`x : ℕ → K` over a linearly ordered field `K` (in particular `K = ℝ`; [Schrijver1986]). -/
theorem LPFeasibility.mem_iff_exists_forall_sum_range_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {C : List LinearInequality} :
    C ∈ LPFeasibility ↔
      ∃ x : ℕ → K, ∀ c ∈ C,
        ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : K) * x j ≤ c.bound := by
  let n : ℕ := C.foldr (fun c acc => max c.coeffs.length acc) 0
  have hn : ∀ c ∈ C, c.coeffs.length ≤ n := by
    induction C with
    | nil => simp
    | cons a l ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcl
      · exact Nat.le_max_left _ _
      · exact (ih c hcl).trans (Nat.le_max_right _ _)
  have hsum {c} (hc : c ∈ C) (x : ℕ → K) :
      ∑ j : Fin n, (c.coeffs.getD j 0 : K) * x j =
        ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : K) * x j :=
    Fin.sum_eq_sum_range_of_eq_zero (hn c hc) (fun j => (c.coeffs.getD j 0 : K) * x j)
      fun j hj => by rw [List.getD_eq_default _ _ hj, Int.cast_zero, zero_mul]
  rw [LPFeasibility.mem_iff_exists_forall_sum_le (K := K) hn]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => if h : j < n then x ⟨j, h⟩ else 0, fun c hc => ?_⟩
    rw [← hsum hc]
    simpa only [Fin.is_lt, dite_true, Fin.eta] using hx c hc
  · rintro ⟨x, hx⟩
    exact ⟨fun j => x j, fun c hc => (hsum hc x).trans_le (hx c hc)⟩

/-! ### Rational linear inequalities and row-wise denominator clearing -/

/-- A rational linear inequality `∑ j < coeffs.length, coeffs[j] * x j ≤ bound` for
unbounded-index LP systems, mirroring `LinearInequality` (distinct from
`RationalIntegerProgram.Inequality`, which is scoped to fixed-dimension integer programs). -/
@[ext]
structure RationalLinearInequality where
  /-- Rational coefficients `a[0], …, a[m - 1]`. -/
  coeffs : List ℚ
  /-- Rational right-hand side bound. -/
  bound : ℚ
  deriving DecidableEq, Repr

/-- Binary encoding of `RationalLinearInequality`: a framed list of binary rationals
(`encList encRat`) for `coeffs`, followed by the binary rational `bound` (`encRat`). -/
enc_structure encRationalLinearInequality : RationalLinearInequality where
  coeffs : (encList encRat),
  bound : encRat

/-- Binary encoding of a finite system of rational linear inequalities: a framed list of rows
encoded by `encRationalLinearInequality`. -/
abbrev encRationalSystem : List RationalLinearInequality ↪ List Bool :=
  encList encRationalLinearInequality

/-- Feasibility of rational linear inequality systems over `ℚ`. -/
@[expose] def RationalLPFeasibility : Set (List RationalLinearInequality) :=
  {C | ∃ x : ℕ → ℚ, ∀ c ∈ C,
    ∑ j ∈ range c.coeffs.length, c.coeffs.getD j 0 * x j ≤ c.bound}

/-- Feasibility of rational linear inequality systems over `ℝ`. -/
@[expose] def RealLPFeasibility : Set (List RationalLinearInequality) :=
  {C | ∃ x : ℕ → ℝ, ∀ c ∈ C,
    ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : ℝ) * x j ≤ (c.bound : ℝ)}

private def rowDenominator (c : RationalLinearInequality) : ℕ :=
  c.bound.den * (c.coeffs.map Rat.den).prod

private def clearRatEntry (d : ℕ) (q : ℚ) : ℤ :=
  q.num * ((d / q.den : ℕ) : ℤ)

private def clearRationalRow (c : RationalLinearInequality) : LinearInequality where
  coeffs := c.coeffs.map (clearRatEntry (rowDenominator c))
  bound := clearRatEntry (rowDenominator c) c.bound

/-- Clear denominators row-by-row across a system of rational linear inequalities, multiplying
each row by the positive product of its denominators to obtain an equivalent integer
`LinearInequality` system. -/
def clearRationalSystem (C : List RationalLinearInequality) : List LinearInequality :=
  C.map clearRationalRow

private theorem rowDenominator_pos (c : RationalLinearInequality) : 0 < rowDenominator c :=
  Nat.mul_pos c.bound.pos (List.prod_pos fun _ h => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h; exact q.pos)

private theorem clearRationalRow_entry_cast (c : RationalLinearInequality) (j : ℕ) :
    (((clearRationalRow c).coeffs.getD j 0 : ℤ) : ℚ) =
      (rowDenominator c : ℚ) * c.coeffs.getD j 0 := by
  have hdvd : (c.coeffs.getD j 0).den ∣ rowDenominator c :=
    (List.getD_mem_or c.coeffs j 0).elim
      (fun hj => dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hj)) _)
      fun hj => by rw [hj]; exact one_dvd _
  have hzero : (0 : ℤ) = clearRatEntry (rowDenominator c) 0 := by simp [clearRatEntry]
  rw [clearRationalRow, hzero, List.getD_map]
  exact (Rat.clearDenom_entry hdvd).symm

private theorem clearRationalRow_bound_cast (c : RationalLinearInequality) :
    (((clearRationalRow c).bound : ℤ) : ℚ) = (rowDenominator c : ℚ) * c.bound :=
  (Rat.clearDenom_entry (dvd_mul_right c.bound.den (c.coeffs.map Rat.den).prod)).symm

/-- Over any linearly ordered field `K`, `clearRationalRow c` is equivalent to `c`. -/
private theorem satisfies_clearRationalRow_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c : RationalLinearInequality) (x : ℕ → K) :
    (∑ j ∈ range (clearRationalRow c).coeffs.length,
      ((clearRationalRow c).coeffs.getD j 0 : K) * x j ≤ ((clearRationalRow c).bound : K)) ↔
      ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : K) * x j ≤ (c.bound : K) := by
  have hlen : (clearRationalRow c).coeffs.length = c.coeffs.length := by simp [clearRationalRow]
  have hentry (j : ℕ) : (((clearRationalRow c).coeffs.getD j 0 : ℤ) : K) =
      (rowDenominator c : K) * (c.coeffs.getD j 0 : K) := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
      congrArg (Rat.cast (K := K)) (clearRationalRow_entry_cast c j)
  have hbound : (((clearRationalRow c).bound : ℤ) : K) =
      (rowDenominator c : K) * (c.bound : K) := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
      congrArg (Rat.cast (K := K)) (clearRationalRow_bound_cast c)
  rw [hlen, hbound]
  simp only [hentry, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (rowDenominator_pos c))

/-- Clearing denominators preserves rational feasibility. -/
theorem clearRationalSystem_mem_iff (C : List RationalLinearInequality) :
    clearRationalSystem C ∈ LPFeasibility ↔ C ∈ RationalLPFeasibility := by
  have hq (c : RationalLinearInequality) (x : ℕ → ℚ) :
      (∑ j ∈ range (clearRationalRow c).coeffs.length,
        ((clearRationalRow c).coeffs.getD j 0 : ℚ) * x j ≤ (clearRationalRow c).bound) ↔
        ∑ j ∈ range c.coeffs.length, c.coeffs.getD j 0 * x j ≤ c.bound := by
    simpa only [Rat.cast_id] using satisfies_clearRationalRow_iff (K := ℚ) c x
  simp only [clearRationalSystem, LPFeasibility, RationalLPFeasibility, Set.mem_ofPred_eq,
    List.forall_mem_map, hq]

private theorem clearRationalSystem_mem_iff_real (C : List RationalLinearInequality) :
    clearRationalSystem C ∈ LPFeasibility ↔ C ∈ RealLPFeasibility := by
  rw [LPFeasibility.mem_iff_exists_forall_sum_range_le (K := ℝ)]
  simp only [clearRationalSystem, RealLPFeasibility, Set.mem_ofPred_eq, List.forall_mem_map,
    satisfies_clearRationalRow_iff (K := ℝ)]

/-- Real and rational feasibility coincide on rational linear inequality systems
([Schrijver1986]). -/
theorem realLPFeasibility_eq_rationalLPFeasibility :
    RealLPFeasibility = RationalLPFeasibility := by
  ext C
  rw [← clearRationalSystem_mem_iff_real, clearRationalSystem_mem_iff]

@[local fun_prop]
private theorem computableInPolyTime_rowDenominator :
    ComputableInPolyTime rowDenominator encRationalLinearInequality encNat := by
  fun_prop [rowDenominator]

/-- Clearing denominators across a rational linear inequality system is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_clearRationalSystem :
    ComputableInPolyTime clearRationalSystem encRationalSystem LPFeasibility.encSystem := by
  open scoped LinearInequality in
  fun_prop [clearRationalSystem, clearRationalRow, clearRatEntry]

/-- Polynomial-time many-one reduction from `RationalLPFeasibility` to `LPFeasibility`. -/
theorem polyTimeReducible_rationalLP_lpFeasibility :
    PolyTimeReducible encRationalSystem LPFeasibility.encSystem
      RationalLPFeasibility LPFeasibility :=
  ⟨clearRationalSystem, computableInPolyTime_clearRationalSystem,
    fun C => (clearRationalSystem_mem_iff C).symm⟩

/-- Rational linear-programming feasibility belongs to `NP ∩ coNP` ([Schrijver1986]). -/
theorem rationalLPFeasibility_mem_NP_inter_coNP :
    RationalLPFeasibility ∈ NP encRationalSystem ∩ coNP encRationalSystem :=
  ⟨polyTimeReducible_rationalLP_lpFeasibility.mem_NP LPFeasibility.mem_NP,
    polyTimeReducible_rationalLP_lpFeasibility.mem_coNP LPFeasibility.mem_coNP⟩

/-- Real linear-programming feasibility of rational systems belongs to `NP ∩ coNP`
([Schrijver1986]). -/
theorem realLPFeasibility_mem_NP_inter_coNP :
    RealLPFeasibility ∈ NP encRationalSystem ∩ coNP encRationalSystem :=
  realLPFeasibility_eq_rationalLPFeasibility ▸ rationalLPFeasibility_mem_NP_inter_coNP

/-! ### Single-variable linear-programming feasibility in `P` -/

/-- Single-variable integer linear-programming feasibility. -/
@[expose] def SingleVarLPFeasibility : Set (List LinearInequality) :=
  {C | (∀ c ∈ C, c.coeffs.length ≤ 1) ∧ C ∈ LPFeasibility}

/-- Single-variable rational linear-programming feasibility. -/
@[expose] def SingleVarRationalLPFeasibility : Set (List RationalLinearInequality) :=
  {C | (∀ c ∈ C, c.coeffs.length ≤ 1) ∧ C ∈ RationalLPFeasibility}

private def decideSingleVarLP (C : List LinearInequality) : Bool :=
  (C.all fun c => decide (c.coeffs.length ≤ 1)) &&
  (C.all fun c => !decide (c.coeffs.getD 0 0 = 0) || decide (0 ≤ c.bound)) &&
  (C.all fun c₁ => C.all fun c₂ =>
    !(decide (c₁.coeffs.getD 0 0 < 0) && decide (0 < c₂.coeffs.getD 0 0)) ||
    decide (0 ≤ c₂.coeffs.getD 0 0 * c₁.bound - c₁.coeffs.getD 0 0 * c₂.bound))

private theorem sum_single_var (c : LinearInequality) (hl : c.coeffs.length ≤ 1) (x : ℕ → ℚ) :
    ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j =
      (c.coeffs.getD 0 0 : ℚ) * x 0 := by
  rcases hc : c.coeffs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all

/-- Fourier–Motzkin characterization for single-variable systems ([Schrijver1986]): a system
`a_i x ≤ b_i` is feasible iff every `a_i = 0` row has `0 ≤ b_i` and every lower-bound/upper-bound
pair `(a₁ < 0, a₂ > 0)` satisfies `0 ≤ a₂ b₁ - a₁ b₂`. -/
private theorem decideSingleVarLP_eq_true_iff (C : List LinearInequality) :
    decideSingleVarLP C = true ↔ C ∈ SingleVarLPFeasibility := by
  simp only [decideSingleVarLP, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true,
    SingleVarLPFeasibility, Set.mem_ofPred_eq, LPFeasibility]
  constructor
  · rintro ⟨⟨hlen, hzero⟩, hcross⟩
    refine ⟨hlen, ?_⟩
    let lowers : List ℚ := (C.filter fun c => decide (c.coeffs.getD 0 0 < 0)).map
      fun c => (c.bound : ℚ) / (c.coeffs.getD 0 0 : ℚ)
    let uppers : List ℚ := (C.filter fun c => decide (0 < c.coeffs.getD 0 0)).map
      fun c => (c.bound : ℚ) / (c.coeffs.getD 0 0 : ℚ)
    have hlu : ∀ l ∈ lowers, ∀ u ∈ uppers, l ≤ u := fun l hl u hu => by
      obtain ⟨c₁, hc₁f, rfl⟩ := List.mem_map.mp hl
      obtain ⟨c₂, hc₂f, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hc₁, ha₁⟩ := List.mem_filter.mp hc₁f
      obtain ⟨hc₂, ha₂⟩ := List.mem_filter.mp hc₂f
      have ha₁' : c₁.coeffs.getD 0 0 < 0 := of_decide_eq_true ha₁
      have ha₂' : 0 < c₂.coeffs.getD 0 0 := of_decide_eq_true ha₂
      have hcr : 0 ≤ c₂.coeffs.getD 0 0 * c₁.bound - c₁.coeffs.getD 0 0 * c₂.bound :=
        (hcross c₁ hc₁ c₂ hc₂).resolve_left (by omega)
      rw [div_le_iff_of_neg (Int.cast_lt_zero.mpr ha₁'),
        show (c₂.bound : ℚ) / c₂.coeffs.getD 0 0 * c₁.coeffs.getD 0 0 =
          (c₁.coeffs.getD 0 0 * c₂.bound) / c₂.coeffs.getD 0 0 by ring,
        div_le_iff₀ (Int.cast_pos.mpr ha₂')]
      cast_linarith [hcr]
    obtain ⟨x₀, hxlo, hxhi⟩ : ∃ x₀ : ℚ, (∀ l ∈ lowers, l ≤ x₀) ∧ ∀ u ∈ uppers, x₀ ≤ u := by
      rcases lowers with _ | ⟨l₀, ls⟩
      · rcases uppers with _ | ⟨u₀, us⟩
        · exact ⟨0, by simp, by simp⟩
        · let U := (u₀ :: us).toFinset
          exact ⟨U.min' ⟨u₀, by simp [U]⟩, by simp,
            fun u hu => Finset.min'_le U u (List.mem_toFinset.mpr hu)⟩
      · let S := (l₀ :: ls).toFinset
        have hSne : S.Nonempty := ⟨l₀, by simp [S]⟩
        exact ⟨S.max' hSne, fun l hl => Finset.le_max' S l (List.mem_toFinset.mpr hl),
          fun u hu => hlu _ (List.mem_toFinset.mp (Finset.max'_mem S hSne)) u hu⟩
    refine ⟨fun _ => x₀, fun c hc => ?_⟩
    rw [sum_single_var c (hlen c hc)]
    rcases lt_trichotomy (c.coeffs.getD 0 0) 0 with ha | ha | ha
    · have haQ : (c.coeffs.getD 0 0 : ℚ) < 0 := Int.cast_lt_zero.mpr ha
      have hmul := mul_le_mul_of_nonpos_left
        (hxlo _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true ha⟩))) haQ.le
      rwa [mul_div_cancel₀ _ haQ.ne] at hmul
    · rw [ha, Int.cast_zero, zero_mul]
      exact_mod_cast (hzero c hc).resolve_left (not_not.mpr ha)
    · have haQ : (0 : ℚ) < (c.coeffs.getD 0 0 : ℚ) := Int.cast_pos.mpr ha
      have hmul := mul_le_mul_of_nonneg_left
        (hxhi _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true ha⟩))) haQ.le
      rwa [mul_div_cancel₀ _ haQ.ne'] at hmul
  · rintro ⟨hlen, x, hx⟩
    refine ⟨⟨hlen, fun c hc => ?_⟩, fun c₁ hc₁ c₂ hc₂ => ?_⟩
    · by_cases ha : c.coeffs.getD 0 0 = 0
      · have hrow := hx c hc
        rw [sum_single_var c (hlen c hc), ha, Int.cast_zero, zero_mul] at hrow
        exact Or.inr (by exact_mod_cast hrow)
      · exact Or.inl ha
    · by_cases ha₁ : c₁.coeffs.getD 0 0 < 0
      · by_cases ha₂ : 0 < c₂.coeffs.getD 0 0
        · have h₁ := (sum_single_var c₁ (hlen c₁ hc₁) x) ▸ hx c₁ hc₁
          have h₂ := (sum_single_var c₂ (hlen c₂ hc₂) x) ▸ hx c₂ hc₂
          have hcomb : (0 : ℚ) ≤
              (c₂.coeffs.getD 0 0 : ℚ) * c₁.bound - (c₁.coeffs.getD 0 0 : ℚ) * c₂.bound := by
            cast_nlinarith [ha₁, ha₂, h₁, h₂]
          exact Or.inr (by exact_mod_cast hcomb)
        · exact Or.inl (Or.inr ha₂)
      · exact Or.inl (Or.inl ha₁)

/-- Single-variable integer linear-programming feasibility belongs to `P` ([Schrijver1986]). -/
theorem singleVarLPFeasibility_mem_P :
    SingleVarLPFeasibility ∈ P LPFeasibility.encSystem := by
  rw [mem_P]
  refine ⟨decideSingleVarLP, ?_, fun C => (decideSingleVarLP_eq_true_iff C).symm⟩
  have h : decideSingleVarLP = fun C =>
      (C.all fun c => decide (c.coeffs.length ≤ 1)) &&
      (C.all fun c => !decide (c.coeffs.getD 0 0 = 0) || decide (0 ≤ c.bound)) &&
      (C.all fun c₁ => C.all fun c₂ =>
        !(decide (c₁.coeffs.getD 0 0 < 0) && decide (0 < c₂.coeffs.getD 0 0)) ||
        decide (0 ≤ c₂.coeffs.getD 0 0 * c₁.bound - c₁.coeffs.getD 0 0 * c₂.bound)) :=
    rfl
  rw [h]
  open scoped LinearInequality in
  apply bool_and' (bool_and' ?_ ?_) ?_
  · apply allWithInput id'
    fun_prop
  · apply allWithInput id'
    fun_prop
  · apply allWithInput id'
    apply allWithInput (by fun_prop)
    fun_prop

/-- Single-variable rational linear-programming feasibility belongs to `P`. -/
theorem singleVarRationalLPFeasibility_mem_P :
    SingleVarRationalLPFeasibility ∈ P encRationalSystem := by
  have hred : PolyTimeReducible encRationalSystem LPFeasibility.encSystem
      SingleVarRationalLPFeasibility SingleVarLPFeasibility :=
    ⟨clearRationalSystem, computableInPolyTime_clearRationalSystem, fun C => by
      simp only [SingleVarRationalLPFeasibility, SingleVarLPFeasibility, Set.mem_ofPred_eq,
        clearRationalSystem_mem_iff]
      exact and_congr_left' (by simp [clearRationalSystem, clearRationalRow])⟩
  exact hred.mem_P singleVarLPFeasibility_mem_P

end Cslib.Complexity
