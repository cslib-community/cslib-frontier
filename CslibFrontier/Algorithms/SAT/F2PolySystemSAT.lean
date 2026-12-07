/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.Subexponential
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-`2 ^ n` `GF(2)` Degree-`d` Polynomial-System `SAT` and Fast Möbius Transform Upper Bounds

Self-contained Lean 4 formalization of the Lokshtanov–Paturi–Tamaki–Williams–Yu (`LPTWY`)
sub-`2 ^ n` randomized satisfiability algorithm for degree-`d` polynomial systems over `𝔽₂`
([LokshtanovPaturiTamakiWilliamsYu2017], *SODA* 2017),
together with an `O(k * 2 ^ k)` `𝔽₂` Fast Möbius Transform (`FMT`) on `Cslib.WordRAM`,
Chevalley–Warning low-degree sum-vanishing identities, and mathematical low-degree partial-sum
parity reconstruction and Hamming-ball uniqueness (`m * d < n`):

1. **Exact `𝔽₂` Fast Möbius Transform (reusing `Cslib.Algorithms.Lean.Yates`):** over `ZMod 2`,
   `-1 = 1`, so `subsetMobius` coincides with `subsetZeta` (`subsetMobius_eq_subsetZeta_zmod2`),
   `Yates.mobius` coincides with `Yates.zeta`, and `Yates.zeta` is an exact involution
   (`yates_zeta_zeta_zmod2`) mapping any ANF coefficient table to its complete `2 ^ k`-entry truth
   table (`getElem_yates_zeta_eq_evalANF`) and inversely. For any function of degree at most `K`,
   two FMT passes around Hamming-weight truncation reconstruct the entire `2 ^ k` truth table from
   the `∑_{j ≤ K} C(k, j)` inputs of weight at most `K` (`evalLowDegByFMT_eq_truthTable`).
2. **Low-degree sum-vanishing and Chevalley–Warning over `𝔽₂`:** summing `monomial (ZMod 2) S`
   over `BitString s` yields `1` if `S = univ` and `0` otherwise (`sum_monomial_zmod2`). Thus
   summing any degree-`< s` function over `𝔽₂ ^ s` vanishes identically
   (`sum_cube_eq_zero_of_mem_lowDegree`), partial summation drops degree by `s`
   (`partialSum_mem_lowDegree`), and any system of polynomials whose degrees sum to less than `n`
   has an even number of roots (`chevalley_warning_f2`).
3. **Mathematical low-degree partial-sum parity reconstruction and Hamming-ball uniqueness
   (`m * d < n`):** pure mathematical `Vector` / `Option` combinators (not lowered to
   `Cslib.WordRAM`, with `lowWeightIndices` filtering `List.finRange (2 ^ n)`).
   `detSplitPartialSumTable` expresses all `2 ^ n₁` partial parity sums `x ↦ ∑_y F(x, y)` via the
   2-FMT low-degree engine (`detSplitPartialSumTable_eq`,
   `sum_detSplitPartialSumTable_eq_global_parity`), and `detLowDegSAT` / `detLowDegSystemSAT`
   decide satisfiability and recover an exact witness from the radius-`D` Hamming ball
   (`detLowDegSAT_spec`, `detLowDegSystemSAT_spec`), whose cardinality `∑_{j ≤ D} C(n, j)` is
   strictly below `2 ^ n` whenever `D < n` (`length_lowWeightIndices_lt_two_pow`).
4. **LPTWY probabilistic degree reduction, majority block-isolation, and amplification:** for ANY
   `m` degree-`≤ d` polynomials (`d : ℕ`), the `r`-fold isolating product
   `isolatingProduct sys R x = ∏_{j < r} (1 + ∑_{i < m} R j i * P_i(x))` has perfect completeness
   (`isolatingProduct_eq_one_of_satisfies`) and exact `2 ^ (-r)` soundness
   (`card_isolatingProduct_eq_one_of_not_satisfies`). Combining `t = 2 * n₂ + 1` independent
   random `(R_ℓ, G_ℓ)` trials (`r = n₂ + 3`, `n₂ = lptwyBlock n d ≈ 2 n / (6 d + 5)`) with the
   2-FMT partial-sum evaluator and a capped candidate verifier (`B = 2 ^ (n₁ - n₂)`) yields zero
   false positives (`lptwyFind_sound`, `lptwyPMF_false_of_not_satisfiable`), detection probability
   at least `3 / 8` (`lptwyPMF_true_ge_of_satisfiable`), and `k`-fold amplification to
   `≥ 1 - (5 / 8) ^ k` (`lptwyAmplifiedPMF_true_ge_of_satisfiable`, `≥ 1 - 2 ^ (-k)` for `2 * k`
   trials), with `∑_{j ≤ (n₂ + 3) * d} C(n₁, j) * 2 ^ n₂ ≤ 2 ^ n₁` proved unconditionally for all
   `n` and `d` (`lptwy_binomial_budget`).
5. **Certified width-blind `Cslib.WordRAM` (`Basis.standard`) implementations:**
   - `f2FmtProgram` compiles the reusable in-place XOR butterfly subroutine `f2FmtSub` into a
     deterministic width-blind `Basis.standard` Word-RAM program evaluating `Yates.zeta` on any
     `k`-variable `𝔽₂` table in at most `15 * k * 2 ^ k + 10` instructions
     (`computesListInTime_f2FmtProgram`).
   - `lptwyProgram` compiles the full randomized LPTWY solver (reusing `f2FmtSub` and
     `Cslib.WordRAM.sampleBits`) into a width-blind `Basis.standard` Word-RAM program
     (`not_readsWidth_lptwyProgram`) running in worst-case `lptwyWordRAMTime d reps sys`
     instructions (`O((reps + 1) * (n₂ + 1) * (n₁ + (n₂ + 3) * m + sys.syntaxSize + 1) * 2 ^ n₁)`),
     making at most `lptwyRandCalls d reps` uniform coin flips, with exact acceptance distribution
     `lptwyAmplifiedPMF reps d sys` (`lptwyProgram_spec`), zero false positives
     (`lptwyProgram_reject_of_not_satisfiable`), `≥ 1 - (5 / 8) ^ reps` and `≥ 1 - 2 ^ (-k)`
     detection (`lptwyProgram_accept_ge_of_satisfiable`,
     `lptwyProgram_accept_two_mul_ge_of_satisfiable`), and strictly `< 2 ^ n` worst-case
     instruction count (`lptwyWordRAMTime_lt_two_pow`, `exists_lptwyWordRAMTime_lt_two_pow`).

Scope note: this module targets certified `Cslib.WordRAM` randomized one-sided-error (`RP`-style)
sub-`2 ^ n` `𝔽₂` degree-`d` polynomial-system `SAT` and `O(k * 2 ^ k)` `𝔽₂` FMT evaluation, plus
pure mathematical partial-sum parity reconstruction and Hamming-ball uniqueness (`m * d < n`).
Unlike the `Finset (Finset ι)`
representation (`Cslib.BitString.monomialSum`, `Cslib.BitString.IsCommonZero`) in
`CslibFrontier/Foundations/BooleanAnalysis/SparseEquations.lean`, this file defines syntactic
`List (List (Fin n))` types `F2Poly` and `F2PolySystem` so that `F2PolySystem.syntaxSize` and the
flat Word-RAM list encoding `encodeLptwyInput` are directly computable. Likewise,
`lowWeightIndices` enumerates the `Fin (2 ^ n)` indices of the radius-`D` Hamming ball (cf.
`Cslib.BitString.weight` and `Cslib.BitString.ballSize` in
`CslibFrontier/Foundations/Data/BitString/Weight.lean`).

## Main definitions

* `Cslib.Algorithms.SAT.F2Poly`, `Cslib.Algorithms.SAT.F2PolySystem`: explicit multilinear `𝔽₂`
  polynomials and polynomial systems.
* `Cslib.Algorithms.SAT.truthTable`, `Cslib.Algorithms.SAT.evalANF`,
  `Cslib.Algorithms.SAT.evalLowDegByFMT`: `𝔽₂` truth-table and ANF evaluation and 2-FMT low-degree
  reconstruction.
* `Cslib.Algorithms.SAT.detSplitPartialSumTable`, `Cslib.Algorithms.SAT.lowWeightIndices`,
  `Cslib.Algorithms.SAT.detLowDegSAT`, `Cslib.Algorithms.SAT.detLowDegSystemSAT`: pure
  mathematical split-variable partial-sum parity reconstruction and Hamming-ball witness recovery.
* `Cslib.Algorithms.SAT.lptwyBlock`, `Cslib.Algorithms.SAT.isolatingProduct`,
  `Cslib.Algorithms.SAT.lptwyFind`, `Cslib.Algorithms.SAT.lptwyDecide`,
  `Cslib.Algorithms.SAT.lptwyPMF`, `Cslib.Algorithms.SAT.lptwyAmplifiedPMF`: LPTWY block split,
  isolating product, randomized solver, and amplified distribution.
* `Cslib.Algorithms.SAT.f2FmtSub`, `Cslib.Algorithms.SAT.F2FmtInstance`,
  `Cslib.Algorithms.SAT.f2FmtProgram`: parametric in-place `𝔽₂` FMT Word-RAM subroutine and
  standalone `Basis.standard` program.
* `Cslib.Algorithms.SAT.encodeLptwyInput`, `Cslib.Algorithms.SAT.lptwyWordBound`,
  `Cslib.Algorithms.SAT.lptwyWordRAMTime`, `Cslib.Algorithms.SAT.lptwyRandCalls`,
  `Cslib.Algorithms.SAT.lptwyCode`, `Cslib.Algorithms.SAT.lptwyProgram`: LPTWY Word-RAM input
  encoding, word/time/entropy bounds, and width-blind `Basis.standard` randomized program.

## Main results

* `Cslib.Algorithms.SAT.subsetMobius_eq_subsetZeta_zmod2`,
  `Cslib.Algorithms.SAT.yates_mobius_eq_zeta_zmod2`,
  `Cslib.Algorithms.SAT.yates_zeta_zeta_zmod2`: exact `𝔽₂` FMT involution.
* `Cslib.Algorithms.SAT.getElem_yates_zeta_eq_evalANF`,
  `Cslib.Algorithms.SAT.evalANF_yates_zeta_truthTable`,
  `Cslib.Algorithms.SAT.evalLowDegByFMT_eq_truthTable`: exact ANF-to-truth-table bijection and
  2-FMT low-degree reconstruction.
* `Cslib.Algorithms.SAT.sum_monomial_zmod2`,
  `Cslib.Algorithms.SAT.sum_cube_eq_zero_of_mem_lowDegree`,
  `Cslib.Algorithms.SAT.partialSum_mem_lowDegree`, `Cslib.Algorithms.SAT.chevalley_warning_f2`,
  `Cslib.Algorithms.SAT.chevalley_warning_f2_exists_nonzero`: low-degree sum vanishing and
  Chevalley–Warning over `𝔽₂`.
* `Cslib.Algorithms.SAT.detSplitPartialSumTable_eq`,
  `Cslib.Algorithms.SAT.length_lowWeightIndices_lt_two_pow`,
  `Cslib.Algorithms.SAT.detLowDegSAT_spec`, `Cslib.Algorithms.SAT.detLowDegSystemSAT_spec`: exact
  mathematical partial-sum parity reconstruction, strict Hamming-ball cardinality bound (`D < n`),
  and Hamming-ball witness recovery.
* `Cslib.Algorithms.SAT.lptwy_binomial_budget`, `Cslib.Algorithms.SAT.lptwyBlock_ge_div_six_mul`,
  `Cslib.Algorithms.SAT.lptwyBlock_ge_div_five_mul`: unconditional pure-`ℕ` LPTWY binomial-tail
  budget and block bounds.
* `Cslib.Algorithms.SAT.isolatingProduct_eq_one_of_satisfies`,
  `Cslib.Algorithms.SAT.card_isolatingProduct_eq_one_of_not_satisfies`: completeness and exact
  `2 ^ (-r)` soundness of `F_R`.
* `Cslib.Algorithms.SAT.lptwyFind_sound`,
  `Cslib.Algorithms.SAT.lptwyPMF_false_of_not_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyPMF_true_ge_of_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyAmplifiedPMF_true_ge_of_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyAmplifiedPMF_two_mul_ge_of_satisfiable`: zero false positives,
  `≥ 3 / 8` single-round detection, and exponential amplification.
* `Cslib.Algorithms.SAT.f2FmtSub_spec`, `Cslib.Algorithms.SAT.not_readsWidth_f2FmtProgram`,
  `Cslib.Algorithms.SAT.isRandFree_f2FmtProgram`,
  `Cslib.Algorithms.SAT.computesListInTime_f2FmtProgram`: `O(k * 2 ^ k)` width-blind Word-RAM
  `𝔽₂` Fast Möbius Transform.
* `Cslib.Algorithms.SAT.lptwyWordRAMTime_lt_two_pow`,
  `Cslib.Algorithms.SAT.exists_lptwyWordRAMTime_lt_two_pow`,
  `Cslib.Algorithms.SAT.not_readsWidth_lptwyProgram`, `Cslib.Algorithms.SAT.lptwyCode_law`,
  `Cslib.Algorithms.SAT.lptwyProgram_spec`,
  `Cslib.Algorithms.SAT.lptwyProgram_reject_of_not_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyProgram_accept_ge_of_satisfiable`,
  `Cslib.Algorithms.SAT.lptwyProgram_accept_two_mul_ge_of_satisfiable`: end-to-end sub-`2 ^ n`
  randomized Word-RAM `GF(2)` degree-`d` polynomial-system `SAT` upper bound.

## References

* [D. Lokshtanov, R. Paturi, S. Tamaki, R. R. Williams, H. Yu, *Beating Brute Force for Systems of
  Polynomial Equations over Finite Fields*][LokshtanovPaturiTamakiWilliamsYu2017]
* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Algorithms.SAT

open Cslib Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Private `ZMod 2` and `Finset` helpers -/

private theorem zmod2_one_add_eq_one_sub (a : ZMod 2) : (1 : ZMod 2) + a = 1 - a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmod2_neg_one_pow_zsmul (k : ℕ) (a : ZMod 2) : (-1 : ℤ) ^ k • a = a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl
  · exact smul_zero _
  · rw [zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rw [hneg, one_pow]

private theorem ennreal_div_le_div_of_mul_le {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top b),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hd))
      (Or.inl (ENNReal.natCast_ne_top d))]
  exact_mod_cast h

/-! ### Section 1: Explicit `𝔽₂` Multilinear Polynomials and Systems -/

/-- A multilinear polynomial over `𝔽₂` in `n` variables given as a list of monomials, where each
monomial is a list of variable indices (`Fin n`). Repeated monomials cancel modulo `2`, and
repeated variable indices inside a monomial are idempotent (`xᵢ² = xᵢ`). -/
structure F2Poly (n : ℕ) where
  /-- List of monomials, each a list of variable indices in `Fin n`. -/
  monomials : List (List (Fin n))
  deriving DecidableEq, Inhabited, Repr

namespace F2Poly

/-- Evaluate a single monomial `mono` on `x : BitString n` in `ZMod 2`. -/
@[expose] def evalMono {n : ℕ} (mono : List (Fin n)) (x : BitString n) : ZMod 2 :=
  if mono.all (fun i => x i) then 1 else 0

/-- Evaluate an explicit `𝔽₂` polynomial `p` on `x : BitString n`. -/
@[expose] def eval {n : ℕ} (p : F2Poly n) (x : BitString n) : ZMod 2 :=
  (p.monomials.map fun mono => evalMono mono x).sum

/-- Syntactic degree bound: every monomial of `p` lists at most `d` variables. -/
@[expose] def degreeBound {n : ℕ} (p : F2Poly n) (d : ℕ) : Prop :=
  ∀ mono ∈ p.monomials, mono.length ≤ d

/-- Total number of variable occurrences across all monomials of `p`. -/
@[expose] def totalLiterals {n : ℕ} (p : F2Poly n) : ℕ :=
  (p.monomials.map List.length).sum

/-- `evalMono` agrees with `Cslib.BitString.monomial (ZMod 2)` on the support set of `mono`. -/
theorem evalMono_eq_monomial {n : ℕ} (mono : List (Fin n)) (x : BitString n) :
    evalMono mono x = monomial (ZMod 2) mono.toFinset x := by
  rw [evalMono, monomial_apply]
  congr 1
  simp only [List.all_eq_true, List.mem_toFinset]

/-- An explicit `𝔽₂` polynomial with `p.degreeBound d` defines a function in
`lowDegree (ZMod 2) (Fin n) d`. -/
theorem eval_mem_lowDegree {n d : ℕ} {p : F2Poly n} (hp : p.degreeBound d) :
    p.eval ∈ lowDegree (ZMod 2) (Fin n) d := by
  have heval : p.eval = (p.monomials.map fun mono => monomial (ZMod 2) mono.toFinset).sum := by
    funext x
    have haux : ∀ ms : List (List (Fin n)),
        (ms.map fun mono => evalMono mono x).sum =
          (ms.map fun mono => monomial (ZMod 2) mono.toFinset).sum x := by
      intro ms
      induction ms with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        rw [evalMono_eq_monomial, ih]
    exact haux p.monomials
  rw [heval]
  have hmem : ∀ ms : List (List (Fin n)), (∀ m ∈ ms, m.length ≤ d) →
      (ms.map fun m => monomial (ZMod 2) m.toFinset).sum ∈ lowDegree (ZMod 2) (Fin n) d := by
    intro ms hms
    induction ms with
    | nil => exact Submodule.zero_mem _
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ ?_ (ih fun m' hm' => hms m' (List.mem_cons_of_mem m hm'))
      exact monomial_mem_lowDegree
        ((List.toFinset_card_le m).trans (hms m List.mem_cons_self))
  exact hmem p.monomials hp

end F2Poly

/-- A system of `m` explicit `𝔽₂` polynomials in `n` variables. -/
structure F2PolySystem (n m : ℕ) where
  /-- The `m` polynomial equations `polys i = 0`. -/
  polys : Fin m → F2Poly n

namespace F2PolySystem

/-- `x : BitString n` satisfies `sys` iff every polynomial `sys.polys i` vanishes at `x`. -/
@[expose] def Satisfies {n m : ℕ} (sys : F2PolySystem n m) (x : BitString n) : Prop :=
  ∀ i : Fin m, (sys.polys i).eval x = 0

instance instDecidableSatisfies {n m : ℕ} (sys : F2PolySystem n m) (x : BitString n) :
    Decidable (sys.Satisfies x) :=
  Fintype.decidableForallFintype

/-- `sys` is satisfiable iff there exists a common root `x : BitString n`. -/
@[expose] def IsSatisfiable {n m : ℕ} (sys : F2PolySystem n m) : Prop :=
  ∃ x : BitString n, sys.Satisfies x

instance instDecidableIsSatisfiable {n m : ℕ} (sys : F2PolySystem n m) :
    Decidable sys.IsSatisfiable :=
  Fintype.decidableExistsFintype

/-- Uniform syntactic degree bound `d` across all polynomials in `sys`. -/
@[expose] def degreeBound {n m : ℕ} (sys : F2PolySystem n m) (d : ℕ) : Prop :=
  ∀ i : Fin m, (sys.polys i).degreeBound d

/-- Total number of monomials across all polynomials in `sys`. -/
@[expose] def totalMonomials {n m : ℕ} (sys : F2PolySystem n m) : ℕ :=
  ∑ i : Fin m, (sys.polys i).monomials.length

/-- Total number of variable occurrences across all monomials in `sys`. -/
@[expose] def totalLiterals {n m : ℕ} (sys : F2PolySystem n m) : ℕ :=
  ∑ i : Fin m, (sys.polys i).totalLiterals

/-- Exact solution-indicator polynomial `∏ i, (1 + P_i(x))` over `ZMod 2`. -/
@[expose] def solutionIndicator {n m : ℕ} (sys : F2PolySystem n m) (x : BitString n) : ZMod 2 :=
  ∏ i : Fin m, (1 + (sys.polys i).eval x)

/-- `solutionIndicator sys x` equals `1` if `sys.Satisfies x` and `0` otherwise. -/
theorem solutionIndicator_eq_ite {n m : ℕ} (sys : F2PolySystem n m) (x : BitString n) :
    sys.solutionIndicator x = if sys.Satisfies x then 1 else 0 := by
  split_ifs with hs
  · exact Finset.prod_eq_one fun i _ => by rw [hs i, add_zero]
  · unfold Satisfies at hs
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hi1 : (sys.polys i).eval x = 1 := ZMod.eq_one_of_ne_zero hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi1]; decide)

/-- Helper: a product of functions of individual degrees `d i` has degree at most `∑ i, d i`. -/
private theorem prod_mem_lowDegree_sum {ι α : Type*} (s : Finset α)
    {d : α → ℕ} {f : α → (ι → Bool) → ZMod 2}
    (hf : ∀ i ∈ s, f i ∈ lowDegree (ZMod 2) ι (d i)) :
    ∏ i ∈ s, f i ∈ lowDegree (ZMod 2) ι (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using
      one_mem_lowDegree (R := ZMod 2) (ι := ι) 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_lowDegree (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- If each polynomial `sys.polys i` has degree at most `d i`, then `sys.solutionIndicator` has
degree at most `∑ i, d i`. -/
theorem solutionIndicator_mem_lowDegree_of_degrees {n m : ℕ} {sys : F2PolySystem n m}
    {d : Fin m → ℕ} (hdeg : ∀ i : Fin m, (sys.polys i).degreeBound (d i)) :
    sys.solutionIndicator ∈ lowDegree (ZMod 2) (Fin n) (∑ i : Fin m, d i) := by
  have hfn : sys.solutionIndicator =
      ∏ i : Fin m, (1 - (sys.polys i).eval) := by
    funext x
    simp only [solutionIndicator, Finset.prod_apply, Pi.sub_apply, Pi.one_apply]
    refine Finset.prod_congr rfl fun i _ => zmod2_one_add_eq_one_sub _
  rw [hfn]
  exact prod_mem_lowDegree_sum Finset.univ fun i _ =>
    one_sub_mem_lowDegree ((sys.polys i).eval_mem_lowDegree (hdeg i))

/-- Under a uniform degree bound `d`, `sys.solutionIndicator` has degree at most `m * d`. -/
theorem solutionIndicator_mem_lowDegree {n m d : ℕ} {sys : F2PolySystem n m}
    (hdeg : sys.degreeBound d) :
    sys.solutionIndicator ∈ lowDegree (ZMod 2) (Fin n) (m * d) := by
  have h := solutionIndicator_mem_lowDegree_of_degrees (d := fun _ : Fin m => d) hdeg
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

end F2PolySystem

/-! ### Section 2: Exact `𝔽₂` Fast Möbius Transform and 2-FMT Low-Degree Reconstruction -/

/-- Over `ZMod 2`, the subset Möbius transform coincides with the subset zeta transform. -/
theorem subsetMobius_eq_subsetZeta_zmod2 {ι : Type*} (f : Finset ι → ZMod 2) (S : Finset ι) :
    subsetMobius f S = subsetZeta f S := by
  simp only [subsetMobius, subsetZeta]
  exact Finset.sum_congr rfl fun T _ => zmod2_neg_one_pow_zsmul (#S - #T) (f T)

/-- Over `ZMod 2`, the subset zeta transform is an exact involution. -/
theorem subsetZeta_subsetZeta_zmod2 {ι : Type*} (f : Finset ι → ZMod 2) :
    subsetZeta (subsetZeta f) = f := by
  have h : subsetZeta f = subsetMobius f :=
    funext fun S => (subsetMobius_eq_subsetZeta_zmod2 f S).symm
  rw [h, subsetZeta_subsetMobius]

/-- Over `ZMod 2`, `Yates.mobius` and `Yates.zeta` produce identical tables. -/
theorem yates_mobius_eq_zeta_zmod2 {k : ℕ} (t : Vector (ZMod 2) (2 ^ k)) :
    Yates.mobius t = Yates.zeta t := by
  apply Vector.ext
  intro idx hidx
  rw [getElem_mobius t (fun S => t[(maskIndex S).val]) (getElem_eq_maskIndex_maskSet t) idx hidx,
    getElem_zeta t (fun S => t[(maskIndex S).val]) (getElem_eq_maskIndex_maskSet t) idx hidx]
  exact subsetMobius_eq_subsetZeta_zmod2 _ _

/-- **Exact `𝔽₂` FMT involution:** applying `Yates.zeta` twice on a `Vector (ZMod 2) (2 ^ k)`
recovers the original table. -/
theorem yates_zeta_zeta_zmod2 {k : ℕ} (t : Vector (ZMod 2) (2 ^ k)) :
    Yates.zeta (Yates.zeta t) = t := by
  apply Vector.ext
  intro idx hidx
  have h1 : ∀ (j : ℕ) (hj : j < 2 ^ k),
      (Yates.zeta t)[j] = subsetZeta (fun S => t[(maskIndex S).val]) (maskSet k j) :=
    fun j hj => getElem_zeta t (fun S => t[(maskIndex S).val])
      (getElem_eq_maskIndex_maskSet t) j hj
  rw [getElem_zeta (Yates.zeta t) (subsetZeta fun S => t[(maskIndex S).val]) h1 idx hidx,
    subsetZeta_subsetZeta_zmod2]
  exact (getElem_eq_maskIndex_maskSet t idx hidx).symm

/-- The `2 ^ k`-entry truth table of `f : BitString k → ZMod 2` indexed via `BitString.equivFin`. -/
@[expose] def truthTable {k : ℕ} (f : BitString k → ZMod 2) : Vector (ZMod 2) (2 ^ k) :=
  Vector.ofFn fun idx => f ((BitString.equivFin k).symm idx)

@[simp] theorem getElem_truthTable {k : ℕ} (f : BitString k → ZMod 2) (idx : ℕ)
    (hidx : idx < 2 ^ k) :
    (truthTable f)[idx] = f ((BitString.equivFin k).symm ⟨idx, hidx⟩) := by
  simp only [truthTable, Vector.getElem_ofFn]

/-- Evaluate the multilinear `𝔽₂` polynomial whose ANF coefficient table is `c` at `x`. -/
@[expose] def evalANF {k : ℕ} (c : Vector (ZMod 2) (2 ^ k)) (x : BitString k) : ZMod 2 :=
  ∑ S : Finset (Fin k), c[(maskIndex S).val] * monomial (ZMod 2) S x

/-- **ANF-to-truth-table evaluation via `Yates.zeta`:** for any ANF coefficient table `c`, entry
`equivFin k x` of `Yates.zeta c` equals `evalANF c x`. -/
theorem getElem_yates_zeta_eq_evalANF {k : ℕ} (c : Vector (ZMod 2) (2 ^ k)) (x : BitString k) :
    (Yates.zeta c)[(BitString.equivFin k x).val] = evalANF c x := by
  set Sx := maskSet k (BitString.equivFin k x).val with hSx
  have hSx_mem : ∀ i : Fin k, i ∈ Sx ↔ x i = true := by
    intro i
    simp only [hSx, mem_maskSet, testBit_equivFin]
  rw [getElem_zeta c (fun T => c[(maskIndex T).val]) (getElem_eq_maskIndex_maskSet c)
    (BitString.equivFin k x).val (BitString.equivFin k x).isLt, subsetZeta, evalANF]
  have hsub : ∀ T : Finset (Fin k), (∀ i ∈ T, x i = true) ↔ T ⊆ Sx := by
    intro T
    simp only [Finset.subset_iff, hSx_mem]
  have hsum : (∑ T : Finset (Fin k), c[(maskIndex T).val] * monomial (ZMod 2) T x) =
      ∑ T : Finset (Fin k), if T ⊆ Sx then c[(maskIndex T).val] else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [monomial_apply, mul_ite, mul_one, mul_zero]
    by_cases h1 : ∀ i ∈ T, x i = true
    · rw [ite_eq_left h1, ite_eq_left ((hsub T).mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((hsub T).mpr h2))]
  rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- `Yates.zeta` maps `truthTable f` to the exact subset Möbius / ANF coefficients of `f`. -/
theorem getElem_yates_zeta_truthTable_eq_subsetMobius {k : ℕ} (f : BitString k → ZMod 2)
    (S : Finset (Fin k)) :
    (Yates.zeta (truthTable f))[(maskIndex S).val] =
      subsetMobius (fun T => f fun i => decide (i ∈ T)) S := by
  rw [getElem_zeta_maskIndex, subsetMobius_eq_subsetZeta_zmod2]
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only
  rw [getElem_truthTable]
  exact congrArg f (Equiv.symm_apply_apply (BitString.equivFin k) _)

/-- Evaluating the ANF produced by `Yates.zeta (truthTable f)` recovers `f x` at every input `x`. -/
theorem evalANF_yates_zeta_truthTable {k : ℕ} (f : BitString k → ZMod 2) (x : BitString k) :
    evalANF (Yates.zeta (truthTable f)) x = f x := by
  rw [← getElem_yates_zeta_eq_evalANF, yates_zeta_zeta_zmod2, getElem_truthTable,
    Equiv.symm_apply_apply]

/-- A function on `BitString k` lies in `lowDegree (ZMod 2) (Fin k) D` iff `Yates.zeta` of its
truth table vanishes on every subset of cardinality strictly greater than `D`. -/
theorem mem_lowDegree_iff_yates_zeta_truthTable_eq_zero {k D : ℕ} (f : BitString k → ZMod 2) :
    f ∈ lowDegree (ZMod 2) (Fin k) D ↔
      ∀ idx : Fin (2 ^ k), D < #(maskSet k idx.val) →
        (Yates.zeta (truthTable f))[idx.val] = 0 := by
  rw [mem_lowDegree_iff_subsetMobius_eq_zero]
  constructor
  · intro hf idx hlt
    have heq : (Yates.zeta (truthTable f))[idx.val] =
        (Yates.zeta (truthTable f))[(maskIndex (maskSet k idx.val)).val] := by
      congr 1
      exact (congrArg Fin.val (maskIndex_maskSet idx)).symm
    rw [heq, getElem_yates_zeta_truthTable_eq_subsetMobius]
    exact hf (maskSet k idx.val) hlt
  · intro h S hS
    rw [← getElem_yates_zeta_truthTable_eq_subsetMobius]
    exact h (maskIndex S) (by simpa only [maskSet_maskIndex] using hS)

/-- Truth table of `f` evaluated only on inputs of Hamming weight at most `K` (`0` elsewhere). -/
private def truncTable (k K : ℕ) (f : BitString k → ZMod 2) : Vector (ZMod 2) (2 ^ k) :=
  Vector.ofFn fun idx =>
    if #(maskSet k idx.val) ≤ K then f ((BitString.equivFin k).symm idx) else 0

/-- Zero out all entries of a `2 ^ k` table whose index has Hamming weight strictly above `K`. -/
private def maskLowDeg (k K : ℕ) (t : Vector (ZMod 2) (2 ^ k)) : Vector (ZMod 2) (2 ^ k) :=
  Vector.ofFn fun idx =>
    if #(maskSet k idx.val) ≤ K then t[idx.val] else 0

/-- **2-FMT low-degree batch evaluator:** evaluates `f` only on inputs of Hamming weight `≤ K`,
recovers all ANF coefficients of degree `≤ K` via one FMT, zeroes higher degrees, and applies a
second FMT to produce the entire `2 ^ k`-entry truth table. -/
def evalLowDegByFMT (k K : ℕ) (f : BitString k → ZMod 2) : Vector (ZMod 2) (2 ^ k) :=
  Yates.zeta (maskLowDeg k K (Yates.zeta (truncTable k K f)))

/-- **Exactness of 2-FMT low-degree reconstruction:** for any `f ∈ lowDegree (ZMod 2) (Fin k) K`,
`evalLowDegByFMT k K f` equals the full truth table `truthTable f`. -/
theorem evalLowDegByFMT_eq_truthTable {k K : ℕ} {f : BitString k → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin k) K) :
    evalLowDegByFMT k K f = truthTable f := by
  have hmid : maskLowDeg k K (Yates.zeta (truncTable k K f)) = Yates.zeta (truthTable f) := by
    apply Vector.ext
    intro idx hidx
    simp only [maskLowDeg, Vector.getElem_ofFn]
    split_ifs with hle
    · have hidx_eq := maskIndex_maskSet (⟨idx, hidx⟩ : Fin (2 ^ k))
      set S := maskSet k idx
      have h1 : (Yates.zeta (truncTable k K f))[idx] =
          subsetZeta (fun T => (truncTable k K f)[(maskIndex T).val]) S := by
        simpa only [hidx_eq] using getElem_zeta_maskIndex (truncTable k K f) S
      have h2 : (Yates.zeta (truthTable f))[idx] =
          subsetZeta (fun T => (truthTable f)[(maskIndex T).val]) S := by
        simpa only [hidx_eq] using getElem_zeta_maskIndex (truthTable f) S
      rw [h1, h2]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTle : #T ≤ K := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hle
      simp only [truncTable, truthTable, Vector.getElem_ofFn, maskSet_maskIndex, hTle, ↓reduceIte]
    · have hzero := (mem_lowDegree_iff_yates_zeta_truthTable_eq_zero f).mp hf ⟨idx, hidx⟩
        (Nat.lt_of_not_ge hle)
      exact hzero.symm
  rw [evalLowDegByFMT, hmid, yates_zeta_zeta_zmod2]

/-! ### Section 3: Exact Low-Degree Sum-Vanishing and Chevalley–Warning over `𝔽₂` -/

/-- **Cube-sum of a monomial over `𝔽₂`:** `∑ y, monomial (ZMod 2) S y` equals `1` for the unique
full-degree monomial `S = univ` and `0` for every proper subset `S ≠ univ`. -/
theorem sum_monomial_zmod2 {s : ℕ} (S : Finset (Fin s)) :
    (∑ y : BitString s, monomial (ZMod 2) S y) = if S = Finset.univ then 1 else 0 := by
  have hcard : (∑ y : BitString s, monomial (ZMod 2) S y) =
      (#(Finset.univ.filter fun y : BitString s => ∀ j ∈ S, y j = true) : ZMod 2) := by
    calc (∑ y : BitString s, monomial (ZMod 2) S y)
        = ∑ y : BitString s, if ∀ j ∈ S, y j = true then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [monomial_apply]
          by_cases hy : ∀ j ∈ S, y j = true
          · rw [ite_eq_left hy, ite_eq_left hy]
          · rw [ite_eq_right hy, ite_eq_right hy]
      _ = ∑ _ ∈ Finset.univ.filter (fun y : BitString s => ∀ j ∈ S, y j = true), (1 : ZMod 2) :=
          (Finset.sum_filter _ _).symm
      _ = (#(Finset.univ.filter fun y : BitString s => ∀ j ∈ S, y j = true) : ZMod 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  have hbij : #(Finset.univ.filter fun y : BitString s => ∀ j ∈ S, y j = true) =
      2 ^ (s - #S) := by
    let e : {y : BitString s // ∀ j ∈ S, y j = true} ≃
        ({j : Fin s // j ∉ S} → Bool) :=
      { toFun := fun y j => y.val j.val
        invFun := fun g =>
          ⟨fun j => if hj : j ∈ S then true else g ⟨j, hj⟩,
            fun j hj => by simp only [hj, ↓reduceDIte]⟩
        left_inv := fun y => Subtype.ext <| funext fun j => by
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte, y.property j hj]
          · simp only [hj, ↓reduceDIte]
        right_inv := fun g => funext fun j => by simp only [j.property, ↓reduceDIte] }
    have h1 : #(Finset.univ.filter fun y : BitString s => ∀ j ∈ S, y j = true) =
        Fintype.card {y : BitString s // ∀ j ∈ S, y j = true} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Fintype.card_bool]
    have hcompl : Fintype.card {j : Fin s // j ∉ S} = s - #S := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.card_univ, hcompl]
  rw [hbij]
  split_ifs with hS
  · subst hS
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, Nat.cast_one]
  · have hlt : #S < s := by
      have hle : #S ≤ s := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      have hne : #S ≠ s := fun heq =>
        hS (Finset.eq_univ_of_card S (by simpa only [Fintype.card_fin]))
      omega
    have hsub : s - #S = (s - #S - 1) + 1 := by omega
    rw [hsub, pow_succ, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, mul_zero]

/-- The unique full-degree monomial `∏ j, y_j` sums to `1` over `𝔽₂ ^ s`. -/
theorem sum_monomial_univ_zmod2 (s : ℕ) :
    (∑ y : BitString s, monomial (ZMod 2) (Finset.univ : Finset (Fin s)) y) = 1 := by
  rw [sum_monomial_zmod2, ite_eq_left rfl]

/-- The cube sum `∑ y : BitString s, g y` in `ZMod 2` equals the top ANF coefficient of `g`. -/
theorem sum_cube_eq_subsetMobius_univ {s : ℕ} (g : BitString s → ZMod 2) :
    (∑ y : BitString s, g y) = subsetMobius (fun T => g fun j => decide (j ∈ T)) Finset.univ := by
  simpa only [Finset.compl_univ, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    Finset.filter_true] using (subsetMobius_eq_sum_of_charTwo g Finset.univ).symm

/-- **Exact low-degree sum-vanishing over `𝔽₂ ^ s`:** every function of degree `D < s` sums to `0`
over `BitString s`. -/
theorem sum_cube_eq_zero_of_mem_lowDegree {s D : ℕ} {g : BitString s → ZMod 2}
    (hg : g ∈ lowDegree (ZMod 2) (Fin s) D) (hDs : D < s) :
    (∑ y : BitString s, g y) = 0 := by
  rw [sum_cube_eq_subsetMobius_univ]
  exact subsetMobius_eq_zero_of_mem_lowDegree hg
    (by simpa only [Finset.card_univ, Fintype.card_fin])

/-- Combine an `n₁`-bit prefix `x` and an `n₂`-bit suffix `y` into an `n`-bit string when
`n₁ + n₂ = n`, placing `x` on coordinates `< n₁` and `y` on coordinates `≥ n₁`. -/
private def splitJoin {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (x : BitString n₁) (y : BitString n₂) :
    BitString n :=
  fun i =>
    if hi : i.val < n₁ then x ⟨i.val, hi⟩
    else y ⟨i.val - n₁, by omega⟩

private theorem splitJoin_eq_append {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n)
    (x : BitString n₁) (y : BitString n₂) :
    splitJoin h x y = Fin.append x y ∘ Fin.cast h.symm := by
  subst h
  funext i
  simp only [splitJoin, Function.comp_apply, Fin.cast_refl, id_eq]
  split_ifs with hi
  · exact (Fin.append_left x y ⟨i.val, hi⟩).symm.trans
      (congrArg (Fin.append x y) (Fin.ext rfl))
  · exact (Fin.append_right x y ⟨i.val - n₁, by omega⟩).symm.trans
      (congrArg (Fin.append x y) (Fin.ext (by simp only [Fin.val_natAdd]; omega)))

/-- Equivalence `BitString n₁ × BitString n₂ ≃ BitString n` induced by `splitJoin`. -/
private def splitEquiv {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) :
    BitString n₁ × BitString n₂ ≃ BitString n where
  toFun p := splitJoin h p.fst p.snd
  invFun z := (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨n₁ + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp only [splitJoin, i.isLt, ↓reduceDIte]
    · simp only [splitJoin, show ¬(n₁ + i.val < n₁) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
  right_inv z := by
    funext i
    simp only [splitJoin]
    split_ifs with hi
    · rfl
    · congr 1
      have hi_lt := i.isLt
      exact Fin.ext (by dsimp only; omega)

private def leftPart {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (U : Finset (Fin n)) : Finset (Fin n₁) :=
  Finset.univ.filter fun i => ⟨i.val, by omega⟩ ∈ U

private def rightPart {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (U : Finset (Fin n)) : Finset (Fin n₂) :=
  Finset.univ.filter fun j => ⟨n₁ + j.val, by omega⟩ ∈ U

private theorem card_leftPart_add_rightPart {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n)
    (U : Finset (Fin n)) :
    #(leftPart h U) + #(rightPart h U) = #U := by
  let fL : Fin n₁ ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, fun a b hab => Fin.ext (by
    simpa only [Fin.mk.injEq] using hab)⟩
  let fR : Fin n₂ ↪ Fin n := ⟨fun j => ⟨n₁ + j.val, by omega⟩, fun a b hab => Fin.ext (by
    have hval := congrArg Fin.val hab; dsimp only at hval; omega)⟩
  have hdisj : Disjoint ((leftPart h U).map fL) ((rightPart h U).map fR) := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    simp only [Finset.mem_map, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ,
      true_and, fL, fR] at hzL hzR
    obtain ⟨a, _, rfl⟩ := hzL
    obtain ⟨b, _, hab⟩ := hzR
    have hval := congrArg Fin.val hab
    change n₁ + b.val = a.val at hval
    have ha := a.isLt
    omega
  have hunion : (leftPart h U).map fL ∪ (rightPart h U).map fR = U := by
    ext z
    simp only [Finset.mem_union, Finset.mem_map, leftPart, rightPart, Finset.mem_filter,
      Finset.mem_univ, true_and, fL, fR]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    · intro hz
      have hzlt := z.isLt
      by_cases hlt : z.val < n₁
      · exact Or.inl ⟨⟨z.val, hlt⟩, hz, rfl⟩
      · refine Or.inr ⟨⟨z.val - n₁, by omega⟩, ?_,
          Fin.ext (show n₁ + (z.val - n₁) = z.val by omega)⟩
        have heq : (⟨n₁ + (z.val - n₁), by omega⟩ : Fin n) = z :=
          Fin.ext (show n₁ + (z.val - n₁) = z.val by omega)
        rwa [heq]
  calc #(leftPart h U) + #(rightPart h U)
      = #((leftPart h U).map fL) + #((rightPart h U).map fR) := by
        rw [Finset.card_map, Finset.card_map]
    _ = #((leftPart h U).map fL ∪ (rightPart h U).map fR) :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ = #U := by rw [hunion]

private theorem monomial_splitJoin {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (U : Finset (Fin n))
    (x : BitString n₁) (y : BitString n₂) :
    monomial (ZMod 2) U (splitJoin h x y) =
      monomial (ZMod 2) (leftPart h U) x * monomial (ZMod 2) (rightPart h U) y := by
  simp only [monomial_apply, mul_ite, mul_one, mul_zero]
  by_cases hR : ∀ j ∈ rightPart h U, y j = true
  · rw [ite_eq_left hR]
    by_cases hL : ∀ i ∈ leftPart h U, x i = true
    · rw [ite_eq_left hL, ite_eq_left]
      intro z hz
      have hzlt := z.isLt
      simp only [splitJoin]
      split_ifs with hlt
      · exact hL ⟨z.val, hlt⟩ (by
          simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hz)
      · exact hR ⟨z.val - n₁, by omega⟩ (by
          simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨n₁ + (z.val - n₁), by omega⟩ : Fin n) = z :=
            Fin.ext (by dsimp only; omega)
          rwa [heq])
    · rw [ite_eq_right hL, ite_eq_right]
      intro hall
      apply hL
      intro i hi
      simp only [leftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hz := hall ⟨i.val, by omega⟩ hi
      simpa only [splitJoin, i.isLt, ↓reduceDIte] using hz
  · rw [ite_eq_right hR, ite_eq_right]
    intro hall
    apply hR
    intro j hj
    simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hz := hall ⟨n₁ + j.val, by omega⟩ hj
    simpa only [splitJoin, show ¬(n₁ + j.val < n₁) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left] using hz

/-- **Partial-sum degree drop over `𝔽₂`:** if `Q` has total degree at most `D` on `n = n₁ + n₂`
variables, then `x ↦ ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm)` has degree at most
`D - n₂` (and vanishes identically whenever `D < n₂`). -/
theorem partialSum_mem_lowDegree {n₁ n₂ n D : ℕ} (h : n₁ + n₂ = n)
    {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) D) :
    (fun x : BitString n₁ => ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm)) ∈
      lowDegree (ZMod 2) (Fin n₁) (D - n₂) := by
  have hrew :
      (fun x : BitString n₁ => ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm)) =
      (fun x : BitString n₁ => ∑ y : BitString n₂, Q (splitJoin h x y)) := by
    funext x
    simp only [splitJoin_eq_append]
  rw [hrew]
  clear hrew
  induction hQ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨U, hU, rfl⟩ := hg
    have hU' : #U ≤ D := hU
    have hfn :
        (fun x : BitString n₁ => ∑ y : BitString n₂, monomial (ZMod 2) U (splitJoin h x y)) =
        if rightPart h U = Finset.univ then monomial (ZMod 2) (leftPart h U) else 0 := by
      funext x
      simp only [monomial_splitJoin, ← Finset.mul_sum, sum_monomial_zmod2]
      split_ifs <;> simp
    rw [hfn]
    split_ifs with hR
    · refine monomial_mem_lowDegree ?_
      have hcard := card_leftPart_add_rightPart h U
      rw [hR, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · exact Submodule.zero_mem _
  | zero =>
    have hzero : (fun _ : BitString n₁ => ∑ _ : BitString n₂, (0 : ZMod 2)) = 0 := by
      funext _
      simp only [Finset.sum_const_zero, Pi.zero_apply]
    simpa only [Pi.zero_apply, hzero] using
      (Submodule.zero_mem (lowDegree (ZMod 2) (Fin n₁) (D - n₂)))
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    have hadd : (fun x : BitString n₁ => ∑ y : BitString n₂, (g₁ + g₂) (splitJoin h x y)) =
        (fun x => ∑ y, g₁ (splitJoin h x y)) + (fun x => ∑ y, g₂ (splitJoin h x y)) := by
      funext x
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hadd]
    exact Submodule.add_mem _ hg₁ hg₂
  | smul c g _ hg =>
    have hsmul : (fun x : BitString n₁ => ∑ y : BitString n₂, (c • g) (splitJoin h x y)) =
        c • (fun x => ∑ y, g (splitJoin h x y)) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hsmul]
    exact Submodule.smul_mem _ c hg

private theorem restriction_mem_lowDegree {n k D : ℕ} {Q : BitString n → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) D) (φ : BitString k → BitString n)
    (hmono : ∀ U : Finset (Fin n), #U ≤ D →
      ∃ (c : ZMod 2) (S : Finset (Fin k)), #S ≤ D ∧
        (fun z => monomial (ZMod 2) U (φ z)) = c • monomial (ZMod 2) S) :
    (fun z : BitString k => Q (φ z)) ∈ lowDegree (ZMod 2) (Fin k) D := by
  induction hQ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨U, hU, rfl⟩ := hg
    obtain ⟨c, S, hS, hfn⟩ := hmono U hU
    rw [hfn]
    exact Submodule.smul_mem _ c (monomial_mem_lowDegree hS)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hg₁ hg₂ => exact Submodule.add_mem _ hg₁ hg₂
  | smul c _ _ hg => exact Submodule.smul_mem _ c hg

/-- **Slice-sum vanishing on `n = n₁ + n₂` variables:** if `Q` has total degree `D < n₂`, then
`∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm) = 0` for every `x : BitString n₁`. -/
theorem sum_append_eq_zero_of_mem_lowDegree {n₁ n₂ n D : ℕ} (h : n₁ + n₂ = n)
    {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) D) (hD : D < n₂)
    (x : BitString n₁) :
    (∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm)) = 0 := by
  have hslice : (fun y : BitString n₂ => Q (Fin.append x y ∘ Fin.cast h.symm)) ∈
      lowDegree (ZMod 2) (Fin n₂) D :=
    restriction_mem_lowDegree hQ (fun y => Fin.append x y ∘ Fin.cast h.symm) fun U hU =>
      ⟨monomial (ZMod 2) (leftPart h U) x, rightPart h U,
        by have := card_leftPart_add_rightPart h U; omega,
        funext fun y => by rw [← splitJoin_eq_append h, monomial_splitJoin]; rfl⟩
  exact sum_cube_eq_zero_of_mem_lowDegree hslice hD

/-- **Weighted partial-sum degree bound:** for any `Q` of total degree at most `D` and ANY weight
function `G : BitString n₂ → ZMod 2`,
`x ↦ ∑ y, Q (Fin.append x y ∘ Fin.cast h.symm) * G y` has degree at most `D` in `x`. -/
theorem weightedPartialSum_mem_lowDegree {n₁ n₂ n D : ℕ} (h : n₁ + n₂ = n)
    {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) D)
    (G : BitString n₂ → ZMod 2) :
    (fun x : BitString n₁ => ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm) * G y) ∈
      lowDegree (ZMod 2) (Fin n₁) D := by
  have hslice (y : BitString n₂) :
      (fun x : BitString n₁ => Q (Fin.append x y ∘ Fin.cast h.symm)) ∈
        lowDegree (ZMod 2) (Fin n₁) D :=
    restriction_mem_lowDegree hQ (fun x => Fin.append x y ∘ Fin.cast h.symm) fun U hU =>
      ⟨monomial (ZMod 2) (rightPart h U) y, leftPart h U,
        by have := card_leftPart_add_rightPart h U; omega,
        funext fun x => by rw [← splitJoin_eq_append h, monomial_splitJoin, mul_comm]; rfl⟩
  have hfn :
      (fun x : BitString n₁ => ∑ y : BitString n₂, Q (Fin.append x y ∘ Fin.cast h.symm) * G y) =
      ∑ y : BitString n₂, G y • (fun x : BitString n₁ => Q (Fin.append x y ∘ Fin.cast h.symm)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfn]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ (G y) (hslice y)

/-- **Chevalley–Warning theorem over `𝔽₂`:** if `sys` has `m` polynomials of degrees `d i` with
`∑ i, d i < n`, then the number of common roots in `BitString n` is even. -/
theorem chevalley_warning_f2 {n m : ℕ} {sys : F2PolySystem n m} {d : Fin m → ℕ}
    (hdeg : ∀ i : Fin m, (sys.polys i).degreeBound (d i)) (hlt : ∑ i : Fin m, d i < n) :
    (#(Finset.univ.filter fun x : BitString n => sys.Satisfies x) : ZMod 2) = 0 := by
  have hsum : (∑ x : BitString n, sys.solutionIndicator x) =
      (#(Finset.univ.filter fun x : BitString n => sys.Satisfies x) : ZMod 2) := by
    simp only [F2PolySystem.solutionIndicator_eq_ite]
    rw [Finset.sum_boole]
  rw [← hsum]
  exact sum_cube_eq_zero_of_mem_lowDegree (sys.solutionIndicator_mem_lowDegree_of_degrees hdeg) hlt

/-- **Chevalley–Warning nonzero-root corollary over `𝔽₂`:** if `∑ i, d i < n` and the all-zero
assignment satisfies `sys`, then `sys` has a nonzero satisfying assignment. -/
theorem chevalley_warning_f2_exists_nonzero {n m : ℕ} {sys : F2PolySystem n m} {d : Fin m → ℕ}
    (hdeg : ∀ i : Fin m, (sys.polys i).degreeBound (d i)) (hlt : ∑ i : Fin m, d i < n)
    (hzero : sys.Satisfies (fun _ => false)) :
    ∃ x : BitString n, x ≠ (fun _ => false) ∧ sys.Satisfies x := by
  by_contra hnone
  push Not at hnone
  have hfilt :
      (Finset.univ.filter fun x : BitString n => sys.Satisfies x) = {fun _ => false} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => by_contra fun hne => hnone x hne hx, fun hx => hx ▸ hzero⟩
  have hcw := chevalley_warning_f2 hdeg hlt
  rw [hfilt, Finset.card_singleton, Nat.cast_one] at hcw
  exact one_ne_zero hcw

/-! ### Section 4: Mathematical Partial-Sum Parity Reconstruction and Hamming-Ball Uniqueness -/

/-- **Mathematical split-variable partial-sum parity reconstruction:** pure mathematical `Vector`
combinator (not lowered to `Cslib.WordRAM`). Given `F : BitString n → ZMod 2` of degree at most `D`
and a split `n₁ + n₂ = n`, reconstructs the table `x ↦ ∑ y, F (Fin.append x y ∘ Fin.cast h.symm)`
for all `x ∈ BitString n₁` via the 2-FMT low-degree engine at degree `D - n₂` (returning the
all-zero table immediately when `D < n₂`). -/
def detSplitPartialSumTable {n₁ n₂ n : ℕ} (h : n₁ + n₂ = n) (D : ℕ)
    (F : BitString n → ZMod 2) : Vector (ZMod 2) (2 ^ n₁) :=
  if D < n₂ then Vector.replicate (2 ^ n₁) 0
  else evalLowDegByFMT n₁ (D - n₂)
    (fun x => ∑ y : BitString n₂, F (Fin.append x y ∘ Fin.cast h.symm))

/-- Exactness of `detSplitPartialSumTable`: every entry `equivFin n₁ x` equals the partial parity
sum `∑ y : BitString n₂, F (Fin.append x y ∘ Fin.cast h.symm)`. -/
theorem detSplitPartialSumTable_eq {n₁ n₂ n D : ℕ} (h : n₁ + n₂ = n)
    {F : BitString n → ZMod 2} (hF : F ∈ lowDegree (ZMod 2) (Fin n) D) :
    detSplitPartialSumTable h D F =
      truthTable (fun x : BitString n₁ =>
        ∑ y : BitString n₂, F (Fin.append x y ∘ Fin.cast h.symm)) := by
  unfold detSplitPartialSumTable
  split_ifs with hlt
  · apply Vector.ext
    intro idx hidx
    rw [Vector.getElem_replicate, getElem_truthTable]
    exact (sum_append_eq_zero_of_mem_lowDegree h hF hlt _).symm
  · exact evalLowDegByFMT_eq_truthTable (partialSum_mem_lowDegree h hF)

/-- Summing `detSplitPartialSumTable h D F` over all `2 ^ n₁` entries yields the global parity
`∑ z : BitString n, F z`. -/
theorem sum_detSplitPartialSumTable_eq_global_parity {n₁ n₂ n D : ℕ} (h : n₁ + n₂ = n)
    {F : BitString n → ZMod 2} (hF : F ∈ lowDegree (ZMod 2) (Fin n) D) :
    (∑ idx : Fin (2 ^ n₁), (detSplitPartialSumTable h D F)[idx.val]) =
      ∑ z : BitString n, F z := by
  rw [detSplitPartialSumTable_eq h hF]
  have h1 : (∑ idx : Fin (2 ^ n₁),
      (truthTable fun x : BitString n₁ =>
        ∑ y : BitString n₂, F (Fin.append x y ∘ Fin.cast h.symm))[idx.val]) =
      ∑ x : BitString n₁, ∑ y : BitString n₂, F (splitJoin h x y) := by
    simp only [getElem_truthTable]
    exact Fintype.sum_equiv (BitString.equivFin n₁).symm _ _ fun idx =>
      Finset.sum_congr rfl fun y _ => by rw [splitJoin_eq_append h]
  rw [h1, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (splitEquiv h) _ _ fun _ => rfl

/-- Pure mathematical enumeration of the indices `< 2 ^ n` with Hamming weight at most `D`, obtained
by filtering `List.finRange (2 ^ n)` (not lowered to `Cslib.WordRAM`). -/
def lowWeightIndices (n D : ℕ) : List (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun idx => decide (#(maskSet n idx.val) ≤ D)

/-- Exact count of Hamming-weight-`≤ D` inputs: `(lowWeightIndices n D).length = ∑_{j ≤ D} C(n, j)`
(truncated at `n`). -/
theorem length_lowWeightIndices (n D : ℕ) :
    (lowWeightIndices n D).length = ∑ j ∈ Finset.range (min D n + 1), n.choose j := by
  have h1 : (lowWeightIndices n D).length =
      #(Finset.univ.filter fun idx : Fin (2 ^ n) => #(maskSet n idx.val) ≤ D) := by
    rw [lowWeightIndices, ← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ n)).filter _)]
    congr 1
    ext idx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ]
  rw [h1]
  have hbij : #(Finset.univ.filter fun idx : Fin (2 ^ n) => #(maskSet n idx.val) ≤ D) =
      #(Finset.univ.filter fun S : Finset (Fin n) => #S ≤ D) := by
    refine Finset.card_bij (fun idx _ => maskSet n idx.val) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx
    · intro a _ b _ hab
      have := congrArg maskIndex hab
      simpa only [maskIndex_maskSet] using this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨maskIndex S, ?_, maskSet_maskIndex S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskSet_maskIndex]
      exact hS
  rw [hbij]
  have hpart : (Finset.univ.filter fun S : Finset (Fin n) => #S ≤ D) =
      (Finset.range (min D n + 1)).biUnion fun j =>
        (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      have hcard : #S ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      exact ⟨#S, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.right.symm.trans hj.right)

/-- **Strict Hamming-ball cardinality bound:** whenever `D < n`, the radius-`D` Hamming ball
`lowWeightIndices n D` has strictly fewer than `2 ^ n` elements. -/
theorem length_lowWeightIndices_lt_two_pow {n D : ℕ} (hlt : D < n) :
    (lowWeightIndices n D).length < 2 ^ n := by
  rw [length_lowWeightIndices, Nat.min_eq_left hlt.le]
  have hsum_all : ∑ j ∈ Finset.range (n + 1), n.choose j = 2 ^ n := Nat.sum_range_choose n
  have hsub : Finset.range (D + 1) ⊂ Finset.range (n + 1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.range_mono (by omega), fun heq => ?_⟩
    have hmem : n ∈ Finset.range (D + 1) := heq ▸ Finset.mem_range.mpr (Nat.lt_succ_self n)
    rw [Finset.mem_range] at hmem
    omega
  have hlt_sum : ∑ j ∈ Finset.range (D + 1), n.choose j <
      ∑ j ∈ Finset.range (n + 1), n.choose j := by
    refine Finset.sum_lt_sum_of_subset hsub.subset (i := n)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
      (by rw [Finset.mem_range]; omega) (by rw [Nat.choose_self]; omega)
      (fun _ _ _ => Nat.zero_le _)
  rwa [hsum_all] at hlt_sum

/-- **Mathematical low-degree Hamming-ball witness recovery:** pure mathematical `Option`
combinator (not lowered to `Cslib.WordRAM`, filtering `List.finRange (2 ^ n)` via
`lowWeightIndices n D`) returning the first satisfying assignment of Hamming weight at most `D`, if
any. -/
def detLowDegSAT (n D : ℕ) (F : BitString n → ZMod 2) : Option (BitString n) :=
  ((lowWeightIndices n D).find? fun idx => decide (F ((BitString.equivFin n).symm idx) = 1)).map
    (BitString.equivFin n).symm

/-- **Hamming-ball uniqueness and witness recovery for `detLowDegSAT`:** for any
`F ∈ lowDegree (ZMod 2) (Fin n) D`, `detLowDegSAT n D F` returns a valid satisfying assignment iff
`F` is satisfiable on `BitString n`. -/
theorem detLowDegSAT_spec {n D : ℕ} {F : BitString n → ZMod 2}
    (hF : F ∈ lowDegree (ZMod 2) (Fin n) D) :
    (∀ x, detLowDegSAT n D F = some x → F x = 1) ∧
      ((detLowDegSAT n D F).isSome ↔ ∃ x : BitString n, F x = 1) := by
  have hsound : ∀ x, detLowDegSAT n D F = some x → F x = 1 := by
    intro x hx
    simp only [detLowDegSAT, Option.map_eq_some_iff] at hx
    obtain ⟨idx, hfind, rfl⟩ := hx
    have hp := List.find?_some (p := fun i : Fin (2 ^ n) =>
      decide (F ((BitString.equivFin n).symm i) = 1)) hfind
    exact of_decide_eq_true hp
  refine ⟨hsound, ⟨fun hsome => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨w, hsound w hw⟩
  · by_contra hnone
    have hfindNone :
        ((lowWeightIndices n D).find? fun idx =>
          decide (F ((BitString.equivFin n).symm idx) = 1)) = none := by
      cases hq : (lowWeightIndices n D).find? fun idx =>
          decide (F ((BitString.equivFin n).symm idx) = 1) with
      | none => rfl
      | some idx =>
        exfalso
        apply hnone
        simp only [detLowDegSAT, hq, Option.map_some, Option.isSome_some]
    have hallZero : ∀ idx : Fin (2 ^ n), #(maskSet n idx.val) ≤ D →
        F ((BitString.equivFin n).symm idx) = 0 := by
      intro idx hwt
      have hmem : idx ∈ lowWeightIndices n D := by
        simp only [lowWeightIndices, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact hwt
      have hne := List.find?_eq_none.mp hfindNone idx hmem
      simp only [decide_eq_true_eq] at hne
      exact ZMod.ne_one_iff_eq_zero.mp hne
    have htrunc : truncTable n D F = Vector.replicate (2 ^ n) 0 := by
      apply Vector.ext
      intro idx hidx
      simp only [truncTable, Vector.getElem_ofFn, Vector.getElem_replicate]
      split_ifs with hwt
      · exact hallZero ⟨idx, hidx⟩ hwt
      · rfl
    have hzeta0 : ∀ (t : Vector (ZMod 2) (2 ^ n)),
        t = Vector.replicate (2 ^ n) 0 → Yates.zeta t = Vector.replicate (2 ^ n) 0 := by
      rintro _ rfl
      apply Vector.ext
      intro idx hidx
      rw [getElem_zeta (Vector.replicate (2 ^ n) 0) (fun _ => 0)
        (fun j hj => by simp only [Vector.getElem_replicate]) idx hidx,
        subsetZeta, Finset.sum_const_zero, Vector.getElem_replicate]
    have hmask0 : maskLowDeg n D (Vector.replicate (2 ^ n) 0) = Vector.replicate (2 ^ n) 0 := by
      apply Vector.ext
      intro idx hidx
      simp only [maskLowDeg, Vector.getElem_ofFn, Vector.getElem_replicate, ite_self]
    have heval0 : truthTable F = Vector.replicate (2 ^ n) 0 := by
      rw [← evalLowDegByFMT_eq_truthTable hF, evalLowDegByFMT, htrunc,
        hzeta0 _ rfl, hmask0, hzeta0 _ rfl]
    have hFx : F x = 0 := by
      have hget := congrArg (fun v : Vector (ZMod 2) (2 ^ n) => v[(BitString.equivFin n x).val])
        heval0
      rw [getElem_truthTable, Vector.getElem_replicate] at hget
      simpa only [Fin.eta, Equiv.symm_apply_apply] using hget
    rw [hFx] at hx
    exact zero_ne_one hx

/-- **Mathematical low-degree Hamming-ball witness recovery for polynomial systems:** pure
mathematical `Option` combinator (not lowered to `Cslib.WordRAM`) applying `detLowDegSAT` to
`sys.solutionIndicator` on the radius-`m * d` Hamming ball (strictly proper whenever `m * d < n` by
`length_lowWeightIndices_lt_two_pow`). -/
def detLowDegSystemSAT {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) :
    Option (BitString n) :=
  detLowDegSAT n (m * d) sys.solutionIndicator

/-- **Exactness of `detLowDegSystemSAT`:** for any system `sys` of `m` degree-`≤ d` polynomials,
`detLowDegSystemSAT d sys` returns a valid root inside the radius-`m * d` Hamming ball iff
`sys.IsSatisfiable`. -/
theorem detLowDegSystemSAT_spec {n m d : ℕ} {sys : F2PolySystem n m}
    (hdeg : sys.degreeBound d) :
    (∀ x, detLowDegSystemSAT d sys = some x → sys.Satisfies x) ∧
      ((detLowDegSystemSAT d sys).isSome ↔ sys.IsSatisfiable) := by
  obtain ⟨hsound, hiff⟩ := detLowDegSAT_spec (sys.solutionIndicator_mem_lowDegree hdeg)
  have hsat_iff (x : BitString n) : sys.solutionIndicator x = 1 ↔ sys.Satisfies x := by
    rw [F2PolySystem.solutionIndicator_eq_ite]
    split_ifs with hs
    · exact ⟨fun _ => hs, fun _ => rfl⟩
    · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hs⟩
  refine ⟨fun x hx => (hsat_iff x).mp (hsound x hx), ?_⟩
  exact hiff.trans ⟨fun ⟨x, hx⟩ => ⟨x, (hsat_iff x).mp hx⟩,
    fun ⟨x, hx⟩ => ⟨x, (hsat_iff x).mpr hx⟩⟩

/-! ### Section 5: Pure-`ℕ` Binomial-Tail Bounds and LPTWY Block Parameters -/

/-- Elementary `5 ^ n ≤ 2 ^ ((7 * n + 2) / 3)` bound derived from `5 ^ 3 = 125 < 128 = 2 ^ 7`. -/
private theorem five_pow_le_two_pow (n : ℕ) : 5 ^ n ≤ 2 ^ ((7 * n + 2) / 3) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  set q := n / 3
  set r := n % 3
  have h125 : 5 ^ (3 * q) ≤ 2 ^ (7 * q) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 5 ^ 3 ≤ 2 ^ 7) q
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · have hn : n = 3 * q := by omega
    rw [hn, show (7 * (3 * q) + 2) / 3 = 7 * q by omega]
    exact h125
  · have hn : n = 3 * q + 1 := by omega
    rw [hn, pow_succ, show (7 * (3 * q + 1) + 2) / 3 = 7 * q + 3 by omega, pow_add]
    exact Nat.mul_le_mul h125 (by decide : 5 ≤ 2 ^ 3)
  · have hn : n = 3 * q + 2 := by omega
    rw [hn, pow_add, show (7 * (3 * q + 2) + 2) / 3 = 7 * q + 5 by omega, pow_add]
    exact Nat.mul_le_mul h125 (by decide : 5 ^ 2 ≤ 2 ^ 5)

/-- **Pure-`ℕ` exponential binomial budget:** whenever `6 * K + 3 * n₂ + 2 ≤ 2 * n₁`,
`(∑_{j ≤ K} C(n₁, j)) * 2 ^ n₂ ≤ 2 ^ n₁`. -/
private theorem sum_choose_mul_two_pow_le {n₁ n₂ K : ℕ} (h : 6 * K + 3 * n₂ + 2 ≤ 2 * n₁) :
    (∑ j ∈ Finset.range (K + 1), n₁.choose j) * 2 ^ n₂ ≤ 2 ^ n₁ := by
  have h4pos : 0 < 4 ^ n₁ := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ h4pos
  have h1 : (∑ j ∈ Finset.range (K + 1), n₁.choose j) * 4 ^ n₁ ≤ 4 ^ K * 5 ^ n₁ := by
    simpa only [show 4 + 1 = 5 by decide] using
      Cslib.sum_range_choose_mul_pow_le 4 n₁ K (by decide)
  have h2 := Nat.mul_le_mul_left (4 ^ K) (five_pow_le_two_pow n₁)
  have hexp : 2 * K + (7 * n₁ + 2) / 3 + n₂ ≤ n₁ + 2 * n₁ := by omega
  calc (∑ j ∈ Finset.range (K + 1), n₁.choose j) * 2 ^ n₂ * 4 ^ n₁
      = ((∑ j ∈ Finset.range (K + 1), n₁.choose j) * 4 ^ n₁) * 2 ^ n₂ := by ring
    _ ≤ (4 ^ K * 5 ^ n₁) * 2 ^ n₂ := Nat.mul_le_mul_right _ h1
    _ ≤ (4 ^ K * 2 ^ ((7 * n₁ + 2) / 3)) * 2 ^ n₂ := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (2 * K + (7 * n₁ + 2) / 3 + n₂) := by
        rw [pow_add, pow_add, pow_mul]
        norm_num
    _ ≤ 2 ^ (n₁ + 2 * n₁) := Nat.pow_le_pow_right (by decide) hexp
    _ = 2 ^ n₁ * 4 ^ n₁ := by
        rw [pow_add, pow_mul]
        norm_num

/-- **LPTWY suffix-block size `n₂`:** chosen explicitly so that `K = (n₂ + 3) * d` satisfies
`(∑_{j ≤ K} C(n - n₂, j)) * 2 ^ n₂ ≤ 2 ^ (n - n₂)` unconditionally for all `n` and `d`, while
achieving `n₂ ≥ n / (6 * d)` for all `d ≥ 1` (`n ≥ 108 * d + 12`) and `n₂ ≥ n / (5 * d)` for all
`d ≥ 2` (`n ≥ 65 * d`). -/
@[expose] def lptwyBlock (n d : ℕ) : ℕ :=
  if 18 * d + 2 ≤ 2 * n then (2 * n - (18 * d + 2)) / (6 * d + 5) else 0

/-- `2 * lptwyBlock n d ≤ n` for every `n d : ℕ`, so `n₂ ≤ n₁ = n - n₂`. -/
theorem two_mul_lptwyBlock_le (n d : ℕ) : 2 * lptwyBlock n d ≤ n := by
  unfold lptwyBlock
  split_ifs with h
  · have hmul := Nat.div_mul_le_self (2 * n - (18 * d + 2)) (6 * d + 5)
    have h4 : 4 * ((2 * n - (18 * d + 2)) / (6 * d + 5)) ≤
        ((2 * n - (18 * d + 2)) / (6 * d + 5)) * (6 * d + 5) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · omega

/-- `lptwyBlock n d ≤ n` for every `n d : ℕ`. -/
theorem lptwyBlock_le (n d : ℕ) : lptwyBlock n d ≤ n := by
  have := two_mul_lptwyBlock_le n d
  omega

/-- **Unconditional LPTWY binomial budget:** for EVERY `n d : ℕ`, letting
`n₂ = lptwyBlock n d`, `n₁ = n - n₂`, and `K = (n₂ + 3) * d`, we have
`(∑_{j ≤ min K n₁} C(n₁, j)) * 2 ^ n₂ ≤ 2 ^ n₁`. -/
theorem lptwy_binomial_budget (n d : ℕ) :
    (∑ j ∈ Finset.range (min ((lptwyBlock n d + 3) * d) (n - lptwyBlock n d) + 1),
      (n - lptwyBlock n d).choose j) * 2 ^ lptwyBlock n d ≤ 2 ^ (n - lptwyBlock n d) := by
  set n₂ := lptwyBlock n d with hn₂_def
  set n₁ := n - n₂
  set K := (n₂ + 3) * d
  by_cases hn₂0 : n₂ = 0
  · simp only [hn₂0, pow_zero, mul_one]
    calc ∑ j ∈ Finset.range (min K n₁ + 1), n₁.choose j
        ≤ ∑ j ∈ Finset.range (n₁ + 1), n₁.choose j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = 2 ^ n₁ := Nat.sum_range_choose n₁
  · have hcond : 18 * d + 2 ≤ 2 * n := by
      by_contra hnc
      have : n₂ = 0 := by simp only [hn₂_def, lptwyBlock, hnc, ↓reduceIte]
      exact hn₂0 this
    have hmul : n₂ * (6 * d + 5) ≤ 2 * n - (18 * d + 2) := by
      rw [hn₂_def, lptwyBlock, ite_eq_left hcond]
      exact Nat.div_mul_le_self _ _
    have h6K : 6 * K + 3 * n₂ + 2 ≤ 2 * n₁ := by
      have hle := lptwyBlock_le n d
      have hmul' : 6 * (n₂ * d) + 5 * n₂ ≤ 2 * n - (18 * d + 2) := by linarith
      have hK_eq : 6 * K = 6 * (n₂ * d) + 18 * d := by
        dsimp only [K]; ring
      omega
    have hKn₁ : K ≤ n₁ := by omega
    rw [Nat.min_eq_left hKn₁]
    exact sum_choose_mul_two_pow_le h6K

private theorem le_lptwyBlock_of_mul_le {n d q : ℕ}
    (h : q * (6 * d + 5) + (18 * d + 2) ≤ 2 * n) : q ≤ lptwyBlock n d := by
  have hcond : 18 * d + 2 ≤ 2 * n := by omega
  rw [lptwyBlock, ite_eq_left hcond]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Lower bound `lptwyBlock n d ≥ n / (6 * d)` for all `d ≥ 1` and `n ≥ 108 * d + 12`. -/
theorem lptwyBlock_ge_div_six_mul {n d : ℕ} (hd : 1 ≤ d) (hn : 108 * d + 12 ≤ n) :
    n / (6 * d) ≤ lptwyBlock n d := by
  refine le_lptwyBlock_of_mul_le ?_
  set q := n / (6 * d)
  have h1 : q * (6 * d) ≤ n := Nat.div_mul_le_self n (6 * d)
  have h6q : 6 * q ≤ n := by
    have : q * 6 ≤ q * (6 * d) := Nat.mul_le_mul_left q (by omega)
    linarith
  have h5q : 6 * (q * 5) ≤ 5 * n := by linarith
  have h5q_le : q * 5 + (18 * d + 2) ≤ n := by omega
  have hexp : q * (6 * d + 5) = q * (6 * d) + q * 5 := by ring
  omega

/-- Lower bound `lptwyBlock n d ≥ n / (5 * d)` for all `d ≥ 2` and `n ≥ 65 * d`. -/
theorem lptwyBlock_ge_div_five_mul {n d : ℕ} (hd : 2 ≤ d) (hn : 65 * d ≤ n) :
    n / (5 * d) ≤ lptwyBlock n d := by
  refine le_lptwyBlock_of_mul_le ?_
  set q := n / (5 * d)
  have hq : q * (5 * d) ≤ n := Nat.div_mul_le_self n (5 * d)
  have h10 : 10 * d * q ≤ 2 * n := by linarith
  have hqge : 13 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hmargin : 18 * d + 2 ≤ (4 * d - 5) * q := by
    have h13 : (4 * d - 5) * 13 ≤ (4 * d - 5) * q := Nat.mul_le_mul_left _ hqge
    have hlin : 18 * d + 2 ≤ (4 * d - 5) * 13 := by omega
    exact hlin.trans h13
  have hsum : (6 * d + 5) * q + (4 * d - 5) * q = 10 * d * q := by
    rw [← Nat.add_mul, show 6 * d + 5 + (4 * d - 5) = 10 * d by omega]
  have hcomm : q * (6 * d + 5) = (6 * d + 5) * q := Nat.mul_comm _ _
  omega

/-! ### Section 6: LPTWY Isolating Product, Majority Block-Isolation, and Amplification -/

/-- **LPTWY `r`-fold randomized isolating product:**
`F_R(x) = ∏_{j < r} (1 + ∑_{i < m} R j i * P_i(x))` over `ZMod 2`. -/
@[expose] def isolatingProduct {n m r : ℕ} (sys : F2PolySystem n m)
    (R : Matrix (Fin r) (Fin m) (ZMod 2)) (x : BitString n) : ZMod 2 :=
  ∏ j : Fin r, (1 + ∑ i : Fin m, R j i * (sys.polys i).eval x)

/-- **Perfect completeness of `F_R`:** if `x` satisfies every polynomial in `sys`, then
`isolatingProduct sys R x = 1` for EVERY matrix `R`. -/
theorem isolatingProduct_eq_one_of_satisfies {n m r : ℕ} {sys : F2PolySystem n m}
    {x : BitString n} (hx : sys.Satisfies x) (R : Matrix (Fin r) (Fin m) (ZMod 2)) :
    isolatingProduct sys R x = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  have hsum : (∑ i : Fin m, R j i * (sys.polys i).eval x) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hx i, mul_zero]
  rw [hsum, add_zero]

/-- Degree bound of `F_R`: under `sys.degreeBound d`, `isolatingProduct sys R` has total degree at
most `r * d`. -/
theorem isolatingProduct_mem_lowDegree {n m r d : ℕ} {sys : F2PolySystem n m}
    (hdeg : sys.degreeBound d) (R : Matrix (Fin r) (Fin m) (ZMod 2)) :
    isolatingProduct sys R ∈ lowDegree (ZMod 2) (Fin n) (r * d) := by
  have hfn : isolatingProduct sys R =
      ∏ j : Fin r, (1 - ∑ i : Fin m, R j i • (sys.polys i).eval) := by
    funext x
    simp only [isolatingProduct, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.prod_congr rfl fun j _ => zmod2_one_add_eq_one_sub _
  rw [hfn]
  have hprod := prod_mem_lowDegree (R := ZMod 2) (ι := Fin n) (a := d)
    (Finset.univ : Finset (Fin r))
    (f := fun j => 1 - ∑ i : Fin m, R j i • (sys.polys i).eval) fun j _ =>
      one_sub_mem_lowDegree (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (R j i) ((sys.polys i).eval_mem_lowDegree (hdeg i)))
  simpa only [Finset.card_univ, Fintype.card_fin] using hprod

private theorem card_row_dot_zero {m : ℕ} {v : Fin m → ZMod 2} {i₀ : Fin m} (hi₀ : v i₀ = 1) :
    2 * #(Finset.univ.filter fun row : Fin m → ZMod 2 => (∑ i : Fin m, row i * v i) = 0) =
      Fintype.card (Fin m → ZMod 2) := by
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
    fun row => Function.update row i₀ (row i₀ + 1)
  have hflip_inv (row : Fin m → ZMod 2) : flip (flip row) = row := by
    funext i
    simp only [flip, Function.update_apply]
    split_ifs with h
    · subst h
      exact zmod2_add_one_add_one (row i)
    · rfl
  have hflip_sum (row : Fin m → ZMod 2) :
      (∑ i : Fin m, flip row i * v i) = (∑ i : Fin m, row i * v i) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i => row i * v i) (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, flip row i * v i =
        ∑ i ∈ Finset.univ.erase i₀, row i * v i :=
      Finset.sum_congr rfl fun i hi => by
        simp only [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    simp only [flip, Function.update_self, hi₀, mul_one]
    ring
  have hcard_eq :
      #(Finset.univ.filter fun row : Fin m → ZMod 2 => (∑ i : Fin m, row i * v i) = 0) =
      #(Finset.univ.filter fun row : Fin m → ZMod 2 => ¬((∑ i : Fin m, row i * v i) = 0)) := by
    refine Finset.card_bij (fun row _ => flip row) ?_ ?_ ?_
    · intro row hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrow ⊢
      rw [hflip_sum, hrow, zero_add]
      exact one_ne_zero
    · intro a _ b _ hab
      simpa only [hflip_inv] using congrArg flip hab
    · intro row hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrow
      refine ⟨flip row, ?_, hflip_inv row⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip_sum]
      rw [ZMod.eq_one_of_ne_zero hrow]; decide
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → ZMod 2)))
    (p := fun row : Fin m → ZMod 2 => (∑ i : Fin m, row i * v i) = 0)
  rw [Finset.card_univ] at htot
  omega

/-- **Exact exponential soundness of `F_R`:** if `¬ sys.Satisfies x`, then the exact fraction of
matrices `R : Matrix (Fin r) (Fin m) (ZMod 2)` with `isolatingProduct sys R x = 1` is `2 ^ (-r)`,
expressed as the pure-`ℕ` identity `#good * 2 ^ r = |Matrix (Fin r) (Fin m) (ZMod 2)|`. -/
theorem card_isolatingProduct_eq_one_of_not_satisfies {n m r : ℕ} {sys : F2PolySystem n m}
    {x : BitString n} (hx : ¬ sys.Satisfies x) :
    #(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
        isolatingProduct sys R x = 1) * 2 ^ r =
      Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) := by
  unfold F2PolySystem.Satisfies at hx
  push Not at hx
  obtain ⟨i₀, hi₀⟩ := hx
  have hi₀1 : (sys.polys i₀).eval x = 1 := ZMod.eq_one_of_ne_zero hi₀
  induction r with
  | zero =>
    have h1 : (Finset.univ.filter fun R : Matrix (Fin 0) (Fin m) (ZMod 2) =>
        isolatingProduct sys R x = 1) = Finset.univ := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isolatingProduct,
        Finset.univ_eq_empty, Finset.prod_empty]
    rw [h1, Finset.card_univ, pow_zero, mul_one]
  | succ r ih =>
    let splitMat : Matrix (Fin (r + 1)) (Fin m) (ZMod 2) ≃
        (Fin m → ZMod 2) × Matrix (Fin r) (Fin m) (ZMod 2) :=
      { toFun := fun R => (R 0, fun j => R j.succ)
        invFun := fun p => Matrix.of (Fin.cons p.fst p.snd)
        left_inv := fun R => by
          ext j i
          refine Fin.cases ?_ (fun k => ?_) j <;> rfl
        right_inv := fun p => by
          ext i <;> rfl }
    have hiff (R : Matrix (Fin (r + 1)) (Fin m) (ZMod 2)) :
        isolatingProduct sys R x = 1 ↔
          (∑ i : Fin m, R 0 i * (sys.polys i).eval x) = 0 ∧
            isolatingProduct sys (fun j => R j.succ) x = 1 := by
      simp only [isolatingProduct, Fin.prod_univ_succ]
      rcases ZMod.eq_zero_or_one (∑ i : Fin m, R 0 i * (sys.polys i).eval x) with h | h <;>
        rcases ZMod.eq_zero_or_one
          (∏ j : Fin r, (1 + ∑ i : Fin m, R j.succ i * (sys.polys i).eval x)) with hp | hp <;>
        simp [h, hp]
    have hbij :
        #(Finset.univ.filter fun R : Matrix (Fin (r + 1)) (Fin m) (ZMod 2) =>
            isolatingProduct sys R x = 1) =
        #(Finset.univ.filter fun row : Fin m → ZMod 2 =>
            (∑ i : Fin m, row i * (sys.polys i).eval x) = 0) *
        #(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
            isolatingProduct sys R x = 1) := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun R _ => splitMat R) ?_ ?_ ?_
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hR
        obtain ⟨hR1, hR2⟩ := hR
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR2⟩
      · intro a _ b _ hab
        exact splitMat.injective hab
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨splitMat.symm p, ?_, splitMat.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
        exact hp
    have hrow := card_row_dot_zero (v := fun i => (sys.polys i).eval x) hi₀1
    have hcard_tot : Fintype.card (Matrix (Fin (r + 1)) (Fin m) (ZMod 2)) =
        Fintype.card (Fin m → ZMod 2) * Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) := by
      rw [Fintype.card_congr splitMat, Fintype.card_prod]
    rw [hbij, hcard_tot, pow_succ]
    calc _ = (2 * #(Finset.univ.filter fun row : Fin m → ZMod 2 =>
                (∑ i : Fin m, row i * (sys.polys i).eval x) = 0)) *
              (#(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
                isolatingProduct sys R x = 1) * 2 ^ r) := by ring
      _ = Fintype.card (Fin m → ZMod 2) * Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) := by
        rw [hrow, ih]

/-- Exact `PMF` soundness of `F_R`: under uniform `R`, `isolatingProduct sys R x = 1` with
probability `(2⁻¹ : ℝ≥0∞) ^ r` whenever `¬ sys.Satisfies x`. -/
theorem pmf_isolatingProduct_eq_one_of_not_satisfies {n m r : ℕ} {sys : F2PolySystem n m}
    {x : BitString n} (hx : ¬ sys.Satisfies x) :
    ((PMF.uniformOfFintype (Matrix (Fin r) (Fin m) (ZMod 2))).map
        (fun R => decide (isolatingProduct sys R x = 1))) true = (2⁻¹ : ℝ≥0∞) ^ r := by
  have hcard := card_isolatingProduct_eq_one_of_not_satisfies (r := r) hx
  have hpos : (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_eq,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← div_eq_mul_inv]
  have hcast : (#(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
      isolatingProduct sys R x = 1) : ℝ≥0∞) * ((2 ^ r : ℕ) : ℝ≥0∞) =
      (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hinv : ((2 ^ r : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]
  calc (#(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
          isolatingProduct sys R x = 1) : ℝ≥0∞) /
          (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞)
      = (#(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
          isolatingProduct sys R x = 1) : ℝ≥0∞) * (((2 ^ r : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r) /
          (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) := by rw [hinv, mul_one]
    _ = ((#(Finset.univ.filter fun R : Matrix (Fin r) (Fin m) (ZMod 2) =>
          isolatingProduct sys R x = 1) : ℝ≥0∞) * ((2 ^ r : ℕ) : ℝ≥0∞)) * (2⁻¹ : ℝ≥0∞) ^ r /
          (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) := by rw [mul_assoc]
    _ = (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ r /
          (Fintype.card (Matrix (Fin r) (Fin m) (ZMod 2)) : ℝ≥0∞) := by rw [hcast]
    _ = (2⁻¹ : ℝ≥0∞) ^ r := by
          rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hpos htop, one_mul]

/-- One copy's randomness `(R, G)` for LPTWY block-isolation on block size `n₂` and `m` equations
(`r = n₂ + 3` linear combinations and a uniform mask `G : BitString n₂ → ZMod 2`). -/
abbrev LptwyCopyRand (n₂ m : ℕ) :=
  Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) × (BitString n₂ → ZMod 2)

/-- Full randomness for one LPTWY round (`t = 2 * n₂ + 1` independent copies). -/
abbrev LptwyRoundRand (n₂ m : ℕ) :=
  Fin (2 * n₂ + 1) → LptwyCopyRand n₂ m

/-- Weighted partial-sum function `S_{R, G}(x) = ∑ y, F_R(x, y) * G(y)` for one copy `(R, G)`. -/
private def lptwyCopySum {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n) (sys : F2PolySystem n m)
    (rg : LptwyCopyRand n₂ m) (x : BitString n₁) : ZMod 2 :=
  ∑ y : BitString n₂, isolatingProduct sys rg.fst (splitJoin h x y) * rg.snd y

/-- 2-FMT batch evaluation of `lptwyCopySum` across all `2 ^ n₁` prefix assignments `x`. -/
private def lptwyCopyTable {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n) (d : ℕ) (sys : F2PolySystem n m)
    (rg : LptwyCopyRand n₂ m) : Vector (ZMod 2) (2 ^ n₁) :=
  evalLowDegByFMT n₁ ((n₂ + 3) * d) (lptwyCopySum h sys rg)

/-- Under `sys.degreeBound d`, the 2-FMT table `lptwyCopyTable` equals
`truthTable (lptwyCopySum)`. -/
private theorem lptwyCopyTable_eq_truthTable {n₁ n₂ n m d : ℕ} (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (rg : LptwyCopyRand n₂ m) :
    lptwyCopyTable h d sys rg = truthTable (lptwyCopySum h sys rg) := by
  have hmem : lptwyCopySum h sys rg ∈ lowDegree (ZMod 2) (Fin n₁) ((n₂ + 3) * d) := by
    have hfun : lptwyCopySum h sys rg =
        fun x : BitString n₁ =>
          ∑ y : BitString n₂,
            isolatingProduct sys rg.fst (Fin.append x y ∘ Fin.cast h.symm) * rg.snd y := by
      funext x
      simp only [lptwyCopySum, splitJoin_eq_append]
    rw [hfun]
    exact weightedPartialSum_mem_lowDegree h (isolatingProduct_mem_lowDegree hdeg rg.fst) rg.snd
  exact evalLowDegByFMT_eq_truthTable hmem

/-- Vote count at prefix `x` across the `2 * n₂ + 1` copies computed via `lptwyCopyTable`. -/
private def lptwyVotes {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n) (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand n₂ m) (x : BitString n₁) : ℕ :=
  #(Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) =>
      (lptwyCopyTable h d sys (ω ℓ))[(BitString.equivFin n₁ x).val] = 1)

/-- Exact brute-force scan over the suffix block `BitString n₂` for a single prefix `x`. -/
private def scanSuffixBlock {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n) (sys : F2PolySystem n m)
    (x : BitString n₁) : Option (BitString n) :=
  ((List.finRange (2 ^ n₂)).find? fun yIdx =>
      decide (sys.Satisfies (splitJoin h x ((BitString.equivFin n₂).symm yIdx)))).map
    fun yIdx => splitJoin h x ((BitString.equivFin n₂).symm yIdx)

private theorem scanSuffixBlock_sound {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (x : BitString n₁) {z : BitString n}
    (hz : scanSuffixBlock h sys x = some z) : sys.Satisfies z := by
  simp only [scanSuffixBlock, Option.map_eq_some_iff] at hz
  obtain ⟨yIdx, hfind, rfl⟩ := hz
  have hp := List.find?_some (p := fun i : Fin (2 ^ n₂) =>
    decide (sys.Satisfies (splitJoin h x ((BitString.equivFin n₂).symm i)))) hfind
  exact of_decide_eq_true hp

private theorem scanSuffixBlock_isSome_of_satisfies {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) {x : BitString n₁} {y : BitString n₂}
    (hy : sys.Satisfies (splitJoin h x y)) : (scanSuffixBlock h sys x).isSome = true := by
  by_contra hnone
  cases hq : (List.finRange (2 ^ n₂)).find? fun yIdx =>
      decide (sys.Satisfies (splitJoin h x ((BitString.equivFin n₂).symm yIdx))) with
  | some yIdx =>
    exact hnone (by simp only [scanSuffixBlock, hq, Option.map_some, Option.isSome_some])
  | none =>
    have hfail := List.find?_eq_none.mp hq (BitString.equivFin n₂ y) (List.mem_finRange _)
    simp only [Equiv.symm_apply_apply, decide_eq_true_eq] at hfail
    exact hfail hy

/-- Capped prefix scan: scans `xs` in order, checking up to `budget` candidates passing `pred` via
`scanSuffixBlock`, and returns the first verified solution. -/
private def cappedVerifyScan {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n) (sys : F2PolySystem n m)
    (pred : BitString n₁ → Bool) :
    List (Fin (2 ^ n₁)) → ℕ → Option (BitString n)
  | [], _ => none
  | _, 0 => none
  | xIdx :: rest, budget + 1 =>
    let x := (BitString.equivFin n₁).symm xIdx
    if pred x then
      match scanSuffixBlock h sys x with
      | some z => some z
      | none => cappedVerifyScan h sys pred rest budget
    else
      cappedVerifyScan h sys pred rest (budget + 1)

private theorem cappedVerifyScan_sound {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (pred : BitString n₁ → Bool)
    (xs : List (Fin (2 ^ n₁))) (budget : ℕ) {z : BitString n}
    (hz : cappedVerifyScan h sys pred xs budget = some z) : sys.Satisfies z := by
  induction xs generalizing budget with
  | nil => simp only [cappedVerifyScan, reduceCtorEq] at hz
  | cons xIdx rest ih =>
    cases budget with
    | zero => simp only [cappedVerifyScan, reduceCtorEq] at hz
    | succ b =>
      simp only [cappedVerifyScan] at hz
      split_ifs at hz with hp
      · cases hs : scanSuffixBlock h sys ((BitString.equivFin n₁).symm xIdx) with
        | some w =>
          rw [hs] at hz
          cases hz
          exact scanSuffixBlock_sound h sys _ hs
        | none =>
          rw [hs] at hz
          exact ih b hz
      · exact ih (b + 1) hz

private theorem cappedVerifyScan_isSome_of_mem {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (pred : BitString n₁ → Bool)
    {xStar : BitString n₁} {yStar : BitString n₂}
    (hsol : sys.Satisfies (splitJoin h xStar yStar))
    (hpred : pred xStar = true) :
    ∀ (xs : List (Fin (2 ^ n₁))) (budget : ℕ),
      BitString.equivFin n₁ xStar ∈ xs →
      (xs.filter fun idx =>
        pred ((BitString.equivFin n₁).symm idx) &&
          !decide (∃ y : BitString n₂,
            sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length
        < budget →
      (cappedVerifyScan h sys pred xs budget).isSome = true
  | [], _, hmem, _ => absurd hmem List.not_mem_nil
  | _, 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | xIdx :: rest, b + 1, hmem, hlt => by
    simp only [cappedVerifyScan]
    set x := (BitString.equivFin n₁).symm xIdx
    by_cases hp : pred x = true
    · rw [ite_eq_left hp]
      cases hs : scanSuffixBlock h sys x with
      | some w => rfl
      | none =>
        have hno : ¬∃ y : BitString n₂, sys.Satisfies (splitJoin h x y) := by
          rintro ⟨y, hy⟩
          have hsome := scanSuffixBlock_isSome_of_satisfies h sys hy
          rw [hs] at hsome
          exact Bool.false_ne_true hsome
        have hne : xIdx ≠ BitString.equivFin n₁ xStar := by
          rintro rfl
          have : x = xStar := Equiv.symm_apply_apply _ _
          exact hno ⟨yStar, this ▸ hsol⟩
        have hmem' : BitString.equivFin n₁ xStar ∈ rest :=
          (List.mem_cons.mp hmem).resolve_left hne.symm
        have hfilt_cons :
            ((xIdx :: rest).filter fun idx =>
              pred ((BitString.equivFin n₁).symm idx) &&
                !decide (∃ y : BitString n₂,
                  sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length =
            (rest.filter fun idx =>
              pred ((BitString.equivFin n₁).symm idx) &&
                !decide (∃ y : BitString n₂,
                  sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length + 1
            := by
          simp only [List.filter_cons, x, hp, decide_eq_false hno, Bool.not_false,
            Bool.and_self, ↓reduceIte, List.length_cons]
        exact cappedVerifyScan_isSome_of_mem h sys pred hsol hpred rest b hmem' (by omega)
    · have hpf : pred x = false := Bool.eq_false_iff.mpr hp
      rw [ite_eq_right hp]
      have hne : xIdx ≠ BitString.equivFin n₁ xStar := by
        rintro rfl
        have : x = xStar := Equiv.symm_apply_apply _ _
        rw [this] at hpf
        exact Bool.false_ne_true (hpf.symm.trans hpred)
      have hmem' : BitString.equivFin n₁ xStar ∈ rest :=
        (List.mem_cons.mp hmem).resolve_left hne.symm
      have hfilt_cons :
          ((xIdx :: rest).filter fun idx =>
            pred ((BitString.equivFin n₁).symm idx) &&
              !decide (∃ y : BitString n₂,
                sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length =
          (rest.filter fun idx =>
            pred ((BitString.equivFin n₁).symm idx) &&
              !decide (∃ y : BitString n₂,
                sys.Satisfies (splitJoin h ((BitString.equivFin n₁).symm idx) y))).length := by
        simp only [List.filter_cons, x, hpf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact cappedVerifyScan_isSome_of_mem h sys pred hsol hpred rest (b + 1) hmem' (by omega)

/-- **One round of the LPTWY randomized witness-finding algorithm** for a system of `m` degree-`≤ d`
polynomials in `n` variables, using split `n₂ = lptwyBlock n d`, `n₁ = n - n₂`,
`t = 2 * n₂ + 1` independent copies of `(R_ℓ, G_ℓ)`, 2-FMT batch evaluation, and a capped
candidate verifier of budget `B = 2 ^ (n₁ - n₂)`. -/
def lptwyFind {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand (lptwyBlock n d) m) : Option (BitString n) :=
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  cappedVerifyScan hsplit sys (fun x => decide (n₂ + 1 ≤ lptwyVotes hsplit d sys ω x))
    (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))

/-- Boolean decision output of one LPTWY round (`true` iff a verified solution was found). -/
def lptwyDecide {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m)
    (ω : LptwyRoundRand (lptwyBlock n d) m) : Bool :=
  (lptwyFind d sys ω).isSome

/-- **Zero false positives:** every assignment returned by `lptwyFind` genuinely satisfies `sys`. -/
theorem lptwyFind_sound {n m : ℕ} {d : ℕ} (sys : F2PolySystem n m)
    (ω : LptwyRoundRand (lptwyBlock n d) m) {z : BitString n}
    (hz : lptwyFind d sys ω = some z) : sys.Satisfies z :=
  cappedVerifyScan_sound _ sys _ _ _ hz

/-- Probability distribution of one LPTWY round under uniform randomness. -/
noncomputable def lptwyPMF {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : PMF Bool :=
  (PMF.uniformOfFintype (LptwyRoundRand (lptwyBlock n d) m)).map (lptwyDecide d sys)

/-- **Perfect one-sided soundness (`0` false positives):** if `sys` is unsatisfiable, `lptwyPMF`
returns `false` with probability `1`. -/
theorem lptwyPMF_false_of_not_satisfiable {n m d : ℕ}
    {sys : F2PolySystem n m} (hunsat : ¬ sys.IsSatisfiable) :
    lptwyPMF d sys = PMF.pure false := by
  have hconst : lptwyDecide d sys = Function.const _ false := by
    funext ω
    unfold lptwyDecide
    cases hf : lptwyFind d sys ω with
    | none => rfl
    | some z => exact absurd ⟨z, lptwyFind_sound sys ω hf⟩ hunsat
  rw [lptwyPMF, hconst, PMF.map_const]

/-! #### Pure-`ℕ` counting proof of the `≥ 3 / 8` single-round detection probability -/

private theorem two_mul_choose_two_k_add_one_le (k : ℕ) :
    (2 * k + 1).choose (k + 1) ≤ 4 ^ k := by
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa only [show 2 * k + 1 - k = k + 1 by omega] using h.symm
  have hsum : ∑ j ∈ Finset.range (2 * k + 2), (2 * k + 1).choose j = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hpair : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤ 2 ^ (2 * k + 1) := by
    rw [← hsum]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun j => (2 * k + 1).choose j) hsub
    rwa [Finset.sum_pair (by omega : k ≠ k + 1)] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

private theorem card_votes_true_sol_exact {n₁ n₂ n m d : ℕ} (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d)
    {xStar : BitString n₁} {yStar : BitString n₂}
    (hsol : sys.Satisfies (splitJoin h xStar yStar)) :
    2 * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes h d sys ω xStar) =
      Fintype.card (LptwyRoundRand n₂ m) := by
  let flip : LptwyRoundRand n₂ m → LptwyRoundRand n₂ m :=
    fun ω ℓ => ((ω ℓ).fst, Function.update (ω ℓ).snd yStar ((ω ℓ).snd yStar + 1))
  have hflip_inv (ω : LptwyRoundRand n₂ m) : flip (flip ω) = ω := by
    funext ℓ
    refine Prod.ext rfl (funext fun y => ?_)
    simp only [flip, Function.update_apply]
    split_ifs with hy
    · subst hy
      exact zmod2_add_one_add_one _
    · rfl
  have hflip_sum (ω : LptwyRoundRand n₂ m) (ℓ : Fin (2 * n₂ + 1)) :
      lptwyCopySum h sys (flip ω ℓ) xStar = lptwyCopySum h sys (ω ℓ) xStar + 1 := by
    simp only [lptwyCopySum, flip]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yStar),
      ← Finset.add_sum_erase _ (fun y => isolatingProduct sys (ω ℓ).fst (splitJoin h xStar y) *
        (ω ℓ).snd y) (Finset.mem_univ yStar)]
    have hrest :
        ∑ y ∈ Finset.univ.erase yStar,
          isolatingProduct sys (ω ℓ).fst (splitJoin h xStar y) *
            Function.update (ω ℓ).snd yStar ((ω ℓ).snd yStar + 1) y =
        ∑ y ∈ Finset.univ.erase yStar,
          isolatingProduct sys (ω ℓ).fst (splitJoin h xStar y) * (ω ℓ).snd y :=
      Finset.sum_congr rfl fun y hy => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [hrest, Function.update_self, isolatingProduct_eq_one_of_satisfies hsol (ω ℓ).fst,
      one_mul, one_mul]
    ring
  have hvotes_eq (ω : LptwyRoundRand n₂ m) :
      lptwyVotes h d sys ω xStar =
        #(Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) =>
          lptwyCopySum h sys (ω ℓ) xStar = 1) := by
    unfold lptwyVotes
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lptwyCopyTable_eq_truthTable h hdeg,
      getElem_truthTable, Fin.eta, Equiv.symm_apply_apply]
  have hflip_votes (ω : LptwyRoundRand n₂ m) :
      lptwyVotes h d sys (flip ω) xStar + lptwyVotes h d sys ω xStar = 2 * n₂ + 1 := by
    rw [hvotes_eq, hvotes_eq]
    have hcomp :
        (Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) => lptwyCopySum h sys (flip ω ℓ) xStar = 1) =
        (Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) =>
          ¬(lptwyCopySum h sys (ω ℓ) xStar = 1)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip_sum]
      rcases ZMod.eq_zero_or_one (lptwyCopySum h sys (ω ℓ) xStar) with hval | hval <;>
        simp [hval]
    rw [hcomp, add_comm]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * n₂ + 1))))
        (p := fun ℓ : Fin (2 * n₂ + 1) => lptwyCopySum h sys (ω ℓ) xStar = 1)
  have hbij :
      #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes h d sys ω xStar) =
      #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        ¬(n₂ + 1 ≤ lptwyVotes h d sys ω xStar)) := by
    refine Finset.card_bij (fun ω _ => flip ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have := hflip_votes ω
      omega
    · intro a _ b _ hab
      simpa only [hflip_inv] using congrArg flip hab
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine ⟨flip ω, ?_, hflip_inv ω⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hflip_votes ω
      omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (LptwyRoundRand n₂ m)))
    (p := fun ω => n₂ + 1 ≤ lptwyVotes h d sys ω xStar)
  rw [Finset.card_univ] at htot
  omega

private theorem card_single_copy_false_pos_le {n₁ n₂ n m : ℕ} (h : n₁ + n₂ = n)
    (sys : F2PolySystem n m) {x : BitString n₁}
    (hno : ∀ y : BitString n₂, ¬ sys.Satisfies (splitJoin h x y)) :
    8 * #(Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1) ≤
      Fintype.card (LptwyCopyRand n₂ m) := by
  have hsub :
      (Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1) ⊆
      (Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) ×ˢ
        (Finset.univ : Finset (BitString n₂ → ZMod 2)) := by
    intro rg hrg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrg
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hall
    push Not at hall
    have hzero : lptwyCopySum h sys rg x = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ZMod.ne_one_iff_eq_zero.mp (hall y), zero_mul]
    rw [hzero] at hrg
    exact zero_ne_one hrg
  have hbiu :
      (Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) =
      Finset.univ.biUnion fun y : BitString n₂ =>
        Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
          isolatingProduct sys R (splitJoin h x y) = 1 := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have hR_le :
      #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) * 2 ^ (n₂ + 3) ≤
      2 ^ n₂ * Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := by
    rw [hbiu]
    calc _ ≤ (∑ y : BitString n₂,
              #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
                isolatingProduct sys R (splitJoin h x y) = 1)) * 2 ^ (n₂ + 3) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ y : BitString n₂,
            #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
              isolatingProduct sys R (splitJoin h x y) = 1) * 2 ^ (n₂ + 3) := Finset.sum_mul _ _ _
      _ = ∑ _ : BitString n₂, Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) :=
            Finset.sum_congr rfl fun y _ =>
              card_isolatingProduct_eq_one_of_not_satisfies (hno y)
      _ = 2 ^ n₂ * Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
  have h8R :
      8 * #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
        ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) ≤
      Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ n₂ by positivity)
    calc 2 ^ n₂ * (8 * _)
        = _ * 2 ^ (n₂ + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ n₂ * Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) := hR_le
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ] at hcard_le
  calc 8 * #(Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1)
      ≤ 8 * (#(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
          ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1) *
          Fintype.card (BitString n₂ → ZMod 2)) := Nat.mul_le_mul_left 8 hcard_le
    _ = (8 * #(Finset.univ.filter fun R : Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2) =>
          ∃ y : BitString n₂, isolatingProduct sys R (splitJoin h x y) = 1)) *
          Fintype.card (BitString n₂ → ZMod 2) := by ring
    _ ≤ Fintype.card (Matrix (Fin (n₂ + 3)) (Fin m) (ZMod 2)) *
          Fintype.card (BitString n₂ → ZMod 2) := Nat.mul_le_mul_right _ h8R
    _ = Fintype.card (LptwyCopyRand n₂ m) := (Fintype.card_prod _ _).symm

private theorem card_votes_false_pos_le {n₁ n₂ n m d : ℕ} (h : n₁ + n₂ = n)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) {x : BitString n₁}
    (hno : ∀ y : BitString n₂, ¬ sys.Satisfies (splitJoin h x y)) :
    8 * 2 ^ n₂ * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes h d sys ω x) ≤
      Fintype.card (LptwyRoundRand n₂ m) := by
  set goodSingle := Finset.univ.filter fun rg : LptwyCopyRand n₂ m => lptwyCopySum h sys rg x = 1
  have h8single : 8 * #goodSingle ≤ Fintype.card (LptwyCopyRand n₂ m) :=
    card_single_copy_false_pos_le h sys hno
  have hvotes_eq (ω : LptwyRoundRand n₂ m) :
      lptwyVotes h d sys ω x =
        #(Finset.univ.filter fun ℓ : Fin (2 * n₂ + 1) => ω ℓ ∈ goodSingle) := by
    refine congrArg Finset.card (Finset.ext fun ℓ => ?_)
    simp only [goodSingle, Finset.mem_filter, Finset.mem_univ, true_and,
      lptwyCopyTable_eq_truthTable h hdeg, getElem_truthTable, Fin.eta, Equiv.symm_apply_apply]
  have hsub :
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => n₂ + 1 ≤ lptwyVotes h d sys ω x) ⊆
      ((Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1)).biUnion fun J =>
        Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvotes_eq] at hω
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hω
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨J, hJcard, fun ℓ hℓ => (Finset.mem_filter.mp (hJsub hℓ)).right⟩
  have h8J (J : Finset (Fin (2 * n₂ + 1))) (hJ : #J = n₂ + 1) :
      8 ^ (n₂ + 1) *
        #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle) ≤
        Fintype.card (LptwyRoundRand n₂ m) := by
    have heq :
        (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle) =
        Fintype.piFinset fun ℓ : Fin (2 * n₂ + 1) =>
          if ℓ ∈ J then goodSingle else Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun hℓ ℓ => by split_ifs with hm <;> [exact hℓ ℓ hm; exact Finset.mem_univ _],
        fun hℓ ℓ hm => by simpa only [hm, ↓reduceIte] using hℓ ℓ⟩
    have hcard_c : #(Finset.univ \ J) = n₂ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin,
        hJ]
      omega
    have hprod : #(Fintype.piFinset fun ℓ : Fin (2 * n₂ + 1) =>
          if ℓ ∈ J then goodSingle else Finset.univ) =
        (#goodSingle) ^ (n₂ + 1) * (Fintype.card (LptwyCopyRand n₂ m)) ^ n₂ := by
      rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
      congr 1
      · rw [Finset.prod_congr rfl (g := fun _ => #goodSingle)
            (fun ℓ hℓ => by simp only [hℓ, ↓reduceIte]), Finset.prod_const, hJ]
      · rw [Finset.prod_congr rfl (g := fun _ => Fintype.card (LptwyCopyRand n₂ m))
            (fun ℓ hℓ => by simp only [(Finset.mem_sdiff.mp hℓ).right, ↓reduceIte,
              Finset.card_univ]), Finset.prod_const, hcard_c]
    have htot : Fintype.card (LptwyRoundRand n₂ m) =
        (Fintype.card (LptwyCopyRand n₂ m)) ^ (n₂ + 1) *
          (Fintype.card (LptwyCopyRand n₂ m)) ^ n₂ := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]
      congr 1
      omega
    rw [heq, hprod, htot, ← mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8single _)
  have hunion_le :
      8 ^ (n₂ + 1) *
        #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => n₂ + 1 ≤ lptwyVotes h d sys ω x) ≤
      (2 * n₂ + 1).choose (n₂ + 1) * Fintype.card (LptwyRoundRand n₂ m) :=
    calc 8 ^ (n₂ + 1) * _
        ≤ 8 ^ (n₂ + 1) *
            ∑ J ∈ (Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1),
              #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ J ∈ (Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1),
            8 ^ (n₂ + 1) *
              #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => ∀ ℓ ∈ J, ω ℓ ∈ goodSingle) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (2 * n₂ + 1))).powersetCard (n₂ + 1),
            Fintype.card (LptwyRoundRand n₂ m) :=
          Finset.sum_le_sum fun J hJ => h8J J (Finset.mem_powersetCard.mp hJ).right
      _ = (2 * n₂ + 1).choose (n₂ + 1) * Fintype.card (LptwyRoundRand n₂ m) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 ^ n₂ by positivity)
  have h8 : 4 ^ n₂ * (8 * 2 ^ n₂) = 8 ^ (n₂ + 1) := by
    rw [pow_succ, show (8 : ℕ) ^ n₂ = 4 ^ n₂ * 2 ^ n₂ by rw [← mul_pow]; rfl]
    ring
  rw [← mul_assoc, h8]
  exact hunion_le.trans (Nat.mul_le_mul_right _ (two_mul_choose_two_k_add_one_le n₂))

/-- **Pure-`ℕ` single-round detection count:** when `sys` is satisfiable and has `degreeBound d`,
at least `3 / 8` of all random tapes cause `lptwyDecide` to return `true`. -/
theorem card_lptwyDecide_true_ge_of_satisfiable {n m d : ℕ}
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    3 * Fintype.card (LptwyRoundRand (lptwyBlock n d) m) ≤
      8 * #(Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
        lptwyDecide d sys ω = true) := by
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  have hn₂_le_n₁ : n₂ ≤ n₁ := by have := two_mul_lptwyBlock_le n d; omega
  set B := 2 ^ (n₁ - n₂)
  obtain ⟨zStar, hzStar⟩ := hsat
  set xStar := ((splitEquiv hsplit).symm zStar).fst
  set yStar := ((splitEquiv hsplit).symm zStar).snd
  have hsolStar : sys.Satisfies (splitJoin hsplit xStar yStar) := by
    have hsplit_eq : splitJoin hsplit xStar yStar = zStar :=
      (splitEquiv hsplit).apply_symm_apply zStar
    exact hsplit_eq.symm ▸ hzStar
  let isFalsePos (ω : LptwyRoundRand n₂ m) (x : BitString n₁) : Prop :=
    n₂ + 1 ≤ lptwyVotes hsplit d sys ω x ∧
      ¬∃ y : BitString n₂, sys.Satisfies (splitJoin hsplit x y)
  let nFalse (ω : LptwyRoundRand n₂ m) : ℕ :=
    #(Finset.univ.filter fun x : BitString n₁ => isFalsePos ω x)
  have hsum_false :
      8 * 2 ^ n₂ * (∑ ω : LptwyRoundRand n₂ m, nFalse ω) ≤
        2 ^ n₁ * Fintype.card (LptwyRoundRand n₂ m) := by
    have hswap : (∑ ω : LptwyRoundRand n₂ m, nFalse ω) =
        ∑ x ∈ Finset.univ.filter (fun x : BitString n₁ =>
            ¬∃ y : BitString n₂, sys.Satisfies (splitJoin hsplit x y)),
          #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
            n₂ + 1 ≤ lptwyVotes hsplit d sys ω x) := by
      simp only [nFalse, isFalsePos, Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hno : ∃ y : BitString n₂, sys.Satisfies (splitJoin hsplit x y) <;>
        simp only [hno, not_true_eq_false, not_false_eq_true, and_false, and_true, ↓reduceIte,
          Finset.sum_const_zero]
    rw [hswap, Finset.mul_sum]
    calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun x : BitString n₁ =>
                ¬∃ y : BitString n₂, sys.Satisfies (splitJoin hsplit x y)),
              Fintype.card (LptwyRoundRand n₂ m) :=
            Finset.sum_le_sum fun x hx =>
              card_votes_false_pos_le hsplit hdeg fun y =>
                not_exists.mp (Finset.mem_filter.mp hx).right y
      _ = #(Finset.univ.filter fun x : BitString n₁ =>
              ¬∃ y : BitString n₂, sys.Satisfies (splitJoin hsplit x y)) *
            Fintype.card (LptwyRoundRand n₂ m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ n₁ * Fintype.card (LptwyRoundRand n₂ m) := by
            refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq ?_)
            simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
              Fintype.card_fin]
  have hmarkov :
      8 * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => B ≤ nFalse ω) ≤
        Fintype.card (LptwyRoundRand n₂ m) := by
    have hBsum : B * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => B ≤ nFalse ω) ≤
        ∑ ω : LptwyRoundRand n₂ m, nFalse ω := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).right).trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have h2n₁ : 2 ^ n₁ = B * 2 ^ n₂ := by
      rw [← pow_add, Nat.sub_add_cancel hn₂_le_n₁]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < B * 2 ^ n₂ by positivity)
    calc B * 2 ^ n₂ * (8 * _) = 8 * 2 ^ n₂ * (B * _) := by ring
      _ ≤ 8 * 2 ^ n₂ * (∑ ω : LptwyRoundRand n₂ m, nFalse ω) := Nat.mul_le_mul_left _ hBsum
      _ ≤ B * 2 ^ n₂ * Fintype.card (LptwyRoundRand n₂ m) := h2n₁ ▸ hsum_false
  have hsub :
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m =>
        n₂ + 1 ≤ lptwyVotes hsplit d sys ω xStar) ⊆
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => lptwyDecide d sys ω = true) ∪
      (Finset.univ.filter fun ω : LptwyRoundRand n₂ m => B ≤ nFalse ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    by_cases hB : B ≤ nFalse ω
    · exact Or.inr hB
    · left
      have hlen_eq :
          ((List.finRange (2 ^ n₁)).filter fun idx =>
            decide (n₂ + 1 ≤ lptwyVotes hsplit d sys ω ((BitString.equivFin n₁).symm idx)) &&
              !decide (∃ y : BitString n₂,
                sys.Satisfies (splitJoin hsplit ((BitString.equivFin n₁).symm idx) y))).length =
          nFalse ω := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ n₁)).filter _)]
        refine Finset.card_nbij' (fun idx => (BitString.equivFin n₁).symm idx)
          (fun x => BitString.equivFin n₁ x) (fun idx hidx => ?_) (fun x hx => ?_)
          (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => Equiv.symm_apply_apply _ _)
        · simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange,
            true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not, Finset.mem_filter, Finset.mem_univ, isFalsePos] using hidx
        · simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, isFalsePos,
            List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
            Equiv.symm_apply_apply] using hx
      exact cappedVerifyScan_isSome_of_mem hsplit sys
        (fun x => decide (n₂ + 1 ≤ lptwyVotes hsplit d sys ω x)) hsolStar
        (decide_eq_true hω) (List.finRange (2 ^ n₁)) B (List.mem_finRange _) (by omega)
  have htrue := card_votes_true_sol_exact hsplit hdeg hsolStar
  change 3 * Fintype.card (LptwyRoundRand n₂ m) ≤
    8 * #(Finset.univ.filter fun ω : LptwyRoundRand n₂ m => lptwyDecide d sys ω = true)
  finset_card

/-- **Single-round LPTWY detection probability (`≥ 3 / 8`):** when `sys` is satisfiable and
satisfies `sys.degreeBound d`, `lptwyPMF d sys` accepts with probability at least
`3 / 8` (and in particular at least `1 / 4`). -/
theorem lptwyPMF_true_ge_of_satisfiable {n m d : ℕ}
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    (3 / 8 : ℝ≥0∞) ≤ lptwyPMF d sys true := by
  have hcard := card_lptwyDecide_true_ge_of_satisfiable hdeg hsat
  rw [lptwyPMF, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  have hle := ennreal_div_le_div_of_mul_le (a := 3) (b := 8) (by decide) Fintype.card_ne_zero
    (by rw [mul_comm _ 8]; exact hcard)
  simpa only [Nat.cast_ofNat] using hle

/-- **`k`-fold amplified LPTWY distribution:** runs `k` independent LPTWY rounds and accepts iff
at least one round finds a verified solution. -/
noncomputable def lptwyAmplifiedPMF {n m : ℕ} (k d : ℕ)
    (sys : F2PolySystem n m) : PMF Bool :=
  (PMF.uniformOfFintype (Fin k → LptwyRoundRand (lptwyBlock n d) m)).map
    fun ωs => decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true)

/-- **Zero false positives under `k`-fold amplification:** unsatisfiable systems are rejected with
probability `1`. -/
theorem lptwyAmplifiedPMF_false_of_not_satisfiable {n m d : ℕ} (k : ℕ)
    {sys : F2PolySystem n m} (hunsat : ¬ sys.IsSatisfiable) :
    lptwyAmplifiedPMF k d sys = PMF.pure false := by
  have hconst : (fun ωs : Fin k → LptwyRoundRand (lptwyBlock n d) m =>
      decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true)) = Function.const _ false := by
    funext ωs
    rw [Function.const_apply, decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    unfold lptwyDecide at hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hj
    exact hunsat ⟨z, lptwyFind_sound sys (ωs j) hz⟩
  rw [lptwyAmplifiedPMF, hconst, PMF.map_const]

/-- **Exponential error amplification:** running `k` independent LPTWY rounds on a satisfiable
degree-`≤ d` system fails with probability at most `(5 / 8) ^ k`. -/
theorem lptwyAmplifiedPMF_false_le_of_satisfiable {n m d : ℕ} (k : ℕ)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    lptwyAmplifiedPMF k d sys false ≤ (5 / 8 : ℝ≥0∞) ^ k := by
  have hgood := card_lptwyDecide_true_ge_of_satisfiable hdeg hsat
  set bad := Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
    lptwyDecide d sys ω = false
  have hbad_add :
      #(Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
        lptwyDecide d sys ω = true) + #bad =
      Fintype.card (LptwyRoundRand (lptwyBlock n d) m) := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (LptwyRoundRand (lptwyBlock n d) m)))
      (p := fun ω => lptwyDecide d sys ω = true)
    have hbad_eq : bad = Finset.univ.filter fun ω : LptwyRoundRand (lptwyBlock n d) m =>
        ¬(lptwyDecide d sys ω = true) := by
      ext ω
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    rw [← hbad_eq, Finset.card_univ] at htot
    exact htot
  have h8bad : 8 * #bad ≤ 5 * Fintype.card (LptwyRoundRand (lptwyBlock n d) m) := by omega
  have hpow_bad : (#bad) ^ k * 8 ^ k ≤
      5 ^ k * (Fintype.card (LptwyRoundRand (lptwyBlock n d) m)) ^ k := by
    rw [mul_comm _ (8 ^ k), ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h8bad k
  have hfilt_k :
      #(Finset.univ.filter fun ωs : Fin k → LptwyRoundRand (lptwyBlock n d) m =>
        decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true) = false) = (#bad) ^ k := by
    have heq :
        (Finset.univ.filter fun ωs : Fin k → LptwyRoundRand (lptwyBlock n d) m =>
          decide (∃ j : Fin k, lptwyDecide d sys (ωs j) = true) = false) =
        Fintype.piFinset fun _ : Fin k => bad := by
      ext ωs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, bad,
        decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_k : Fintype.card (Fin k → LptwyRoundRand (lptwyBlock n d) m) =
      (Fintype.card (LptwyRoundRand (lptwyBlock n d) m)) ^ k := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [lptwyAmplifiedPMF, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := false), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    hfilt_k, hcard_k]
  have hdiv58 : ((5 / 8 : ℝ≥0∞) ^ k) = ((5 ^ k : ℕ) : ℝ≥0∞) / ((8 ^ k : ℕ) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hdiv58]
  exact ennreal_div_le_div_of_mul_le (pow_ne_zero k Fintype.card_ne_zero) (by positivity) hpow_bad

/-- Acceptance probability of `k`-fold amplified LPTWY is at least `1 - (5 / 8) ^ k`. -/
theorem lptwyAmplifiedPMF_true_ge_of_satisfiable {n m d : ℕ} (k : ℕ)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    1 - (5 / 8 : ℝ≥0∞) ^ k ≤ lptwyAmplifiedPMF k d sys true := by
  have hsum : lptwyAmplifiedPMF k d sys true + lptwyAmplifiedPMF k d sys false = 1 := by
    have h := (lptwyAmplifiedPMF k d sys).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    exact h
  have hfalse := lptwyAmplifiedPMF_false_le_of_satisfiable k hdeg hsat
  rw [tsub_le_iff_right, ← hsum]
  exact add_le_add le_rfl hfalse

/-- With `2 * k` independent rounds, LPTWY achieves failure probability at most `2 ^ (-k)`
(acceptance probability at least `1 - 2 ^ (-k)`), since `(5 / 8) ^ 2 = 25 / 64 ≤ 1 / 2`. -/
theorem lptwyAmplifiedPMF_two_mul_ge_of_satisfiable {n m d : ℕ} (k : ℕ)
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable) :
    1 - (2⁻¹ : ℝ≥0∞) ^ k ≤ lptwyAmplifiedPMF (2 * k) d sys true := by
  have hsq : ((5 / 8 : ℝ≥0∞) ^ 2) ≤ 2⁻¹ := by
    have hdiv58 : ((5 / 8 : ℝ≥0∞) ^ 2) = ((25 : ℕ) : ℝ≥0∞) / ((64 : ℕ) : ℝ≥0∞) := by
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
      norm_num
    have hhalf : (2⁻¹ : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) := by
      simp only [Nat.cast_one, Nat.cast_ofNat, one_div]
    rw [hdiv58, hhalf]
    exact ennreal_div_le_div_of_mul_le (by decide) (by decide) (by decide)
  have hpow : (5 / 8 : ℝ≥0∞) ^ (2 * k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left' hsq k
  exact (tsub_le_tsub_left hpow 1).trans
    (lptwyAmplifiedPMF_true_ge_of_satisfiable (2 * k) hdeg hsat)

/-! ### Section 7: Certified `Cslib.WordRAM` (`Basis.standard`) `𝔽₂` FMT and LPTWY Programs -/

section WordRAM

open Cslib.WordRAM Cslib.WordRAM.Block

/-! #### 7.1 Bitwise and butterfly helpers -/

private theorem zmod2_val_add_eq_xor (a b : ZMod 2) : (a + b).val = a.val ^^^ b.val := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;> decide

private theorem zmod2_val_mul_eq_and (a b : ZMod 2) : (a * b).val = a.val &&& b.val := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;> decide

private theorem zmod2_val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

private theorem testBit_block_lo {i q j : ℕ} (hj : j < 2 ^ i) :
    (2 ^ i * (2 * q) + j).testBit i = false := by
  rw [Nat.testBit_two_pow_mul_add _ hj]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
  have hmod : (2 * q) % 2 = 0 := by omega
  rw [hmod]
  decide

private theorem testBit_block_hi {i q j : ℕ} (hj : j < 2 ^ i) :
    (2 ^ i * (2 * q + 1) + j).testBit i = true := by
  rw [Nat.testBit_two_pow_mul_add _ hj]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  rw [hmod]
  decide

private theorem block_hi_xor_two_pow {i q j : ℕ} (hj : j < 2 ^ i) :
    (2 ^ i * (2 * q + 1) + j) ^^^ 2 ^ i = 2 ^ i * (2 * q) + j := by
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow,
    Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_two_pow_mul_add _ hj]
  by_cases hlt : r < i
  · have hne : i ≠ r := by omega
    simp only [hlt, ↓reduceIte, decide_eq_false hne, Bool.xor_false]
  · by_cases heq : r = i
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero, decide_true]
      have h1 : (2 * q + 1) % 2 = 1 := by omega
      have h0 : (2 * q) % 2 = 0 := by omega
      rw [h1, h0]
      decide
    · have hne : i ≠ r := by omega
      have hsucc : r - i = (r - i - 1) + 1 := by omega
      simp only [hlt, ↓reduceIte, decide_eq_false hne, Bool.xor_false]
      rw [hsucc, Nat.testBit_succ, Nat.testBit_succ]
      have hd1 : (2 * q + 1) / 2 = q := by omega
      have hd0 : (2 * q) / 2 = q := by omega
      rw [hd1, hd0]

private theorem zmod2_yates_pass_getElem {k : ℕ} (i : Fin k) (t : Vector (ZMod 2) (2 ^ k))
    (idx : ℕ) (hidx : idx < 2 ^ k) :
    (Yates.pass (1 : ℕ) i t)[idx] =
      if idx.testBit i.val then
        t[idx] + t[idx ^^^ 2 ^ i.val]'(Nat.xor_lt_two_pow hidx
          (Nat.pow_lt_pow_right (by decide) i.isLt))
      else t[idx] := by
  simp only [Yates.pass, Vector.getElem_ofFn, one_smul]

private theorem foldl_pass_take_succ {k : ℕ} (t : Vector (ZMod 2) (2 ^ k)) (i : ℕ) (hi : i < k) :
    ((List.finRange k).take (i + 1)).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t =
      Yates.pass (1 : ℕ) ⟨i, hi⟩
        (((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t) := by
  have htake : (List.finRange k).take (i + 1) = (List.finRange k).take i ++ [⟨i, hi⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp only [List.length_finRange]; exact hi)]
    simp only [List.getElem_finRange, Fin.cast_mk]
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! #### 7.2 Reusable parametric in-place `𝔽₂` Fast Möbius Transform subroutine (`f2FmtSub`) -/

/-- Inner butterfly body of `f2FmtSub` (8 instructions per pair). -/
private def f2FmtInnerBody {r : ℕ}
    (one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) : Code .standard r := ram[
  loAddr ← blkReg + jReg;
  loAddr ← baseReg + loAddr;
  hiAddr ← loAddr + stepReg;
  aVal ← *loAddr;
  bVal ← *hiAddr;
  bVal ← bVal ^^^ aVal;
  *hiAddr ← bVal;
  jReg ← jReg + one ]

/-- Middle butterfly loop body of `f2FmtSub` (one `2 * step` aligned block). -/
private def f2FmtMidBody {r : ℕ}
    (zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) :
    Code .standard r := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg stepReg)
    (f2FmtInnerBody one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal)⟫;
  blkReg ← blkReg + stepReg;
  blkReg ← blkReg + stepReg ]

private def f2FmtOuterBody {r : ℕ}
    (zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) :
    Code .standard r := ram[
  blkReg ← zero;
  ⟪.loop (.lt blkReg powNReg)
    (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal)⟫;
  stepReg ← stepReg + stepReg ]

/-- Reusable parametric in-place `𝔽₂` Fast Möbius Transform subroutine on `Code .standard`.
Given `regs zero = 0`, `regs one = 1`, `regs baseReg = base`, `regs powNReg = 2 ^ k`, transforms
the `0/1` table `t` stored at `[base, base + 2 ^ k)` in place to `Yates.zeta t` in at most
`15 * k * 2 ^ k + 3` instructions. -/
def f2FmtSub {r : ℕ}
    (zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r) :
    Code .standard r := ram[
  stepReg ← one;
  ⟪.loop (.lt stepReg powNReg)
    (f2FmtOuterBody zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal)⟫ ]

private theorem nodup_ne_at {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : ℕ} {a b : α} (hi : L[i]? = some a) (hj : L[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  have hget {k : ℕ} {x : α} (hk : L[k]? = some x) : ∃ h : k < L.length, L[k]'h = x := by
    by_cases h : k < L.length
    · rw [List.getElem?_eq_getElem h] at hk
      exact ⟨h, Option.some.inj hk⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hk
      cases hk
  obtain ⟨hi', rfl⟩ := hget hi
  obtain ⟨hj', rfl⟩ := hget hj
  exact fun heq => hij (hnd.getElem_inj_iff.mp heq)

private theorem nodup_notMem_drop {α : Type*} {L : List α} (hnd : L.Nodup)
    {m p : ℕ} {a : α} (hp : p < m) (ha : L[p]? = some a) : a ∉ L.drop m := by
  intro hmem
  obtain ⟨q, hq, hget⟩ := List.getElem_of_mem hmem
  rw [List.getElem_drop] at hget
  have hq' : m + q < L.length := by
    rw [List.length_drop] at hq
    omega
  exact nodup_ne_at hnd ha (by rw [List.getElem?_eq_getElem hq', hget]) (by omega) rfl

private theorem set_regs_of_lt {r : ℕ} {s : Data r} {reg i : Fin r} {v : ℕ}
    (h : i.val < reg.val) : (s.set reg v).regs i = s.regs i :=
  (Data.set_regs s reg v).symm ▸ Function.update_of_ne (fun heq => Nat.lt_irrefl _ (heq ▸ h)) _ _

private theorem f2FmtInnerBody_spec {r w k i base q j : ℕ}
    {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (hq : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k) (hjlt : j < 2 ^ i)
    (t : Vector (ZMod 2) (2 ^ k)) (y : Data r)
    (h1 : y.regs one = 1) (hb : y.regs baseReg = base)
    (hs : y.regs stepReg = 2 ^ i) (hbl : y.regs blkReg = 2 ^ i * (2 * q)) (hj : y.regs jReg = j)
    (hmlo : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
      y.mem (base + idx) = (t[idx]).val)
    (hmhi : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
      y.mem (base + idx) =
        if idx < 2 ^ i * (2 * q + 1) + j then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
        else (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y', ExecWithin w
        (f2FmtInnerBody one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal) y y' 8 ∧
      y'.regs jReg = j + 1 ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
        y'.mem (base + idx) = (t[idx]).val) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
        y'.mem (base + idx) =
          if idx < 2 ^ i * (2 * q + 1) + (j + 1) then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
          else (t[idx]).val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y'.mem a = y.mem a) ∧
      (∀ reg : Fin r, reg ∉ [jReg, loAddr, hiAddr, aVal, bVal] → y'.regs reg = y.regs reg) := by
  have hne := @nodup_ne_at _ _ hnd
  set loIdx := 2 ^ i * (2 * q) + j
  set hiIdx := loIdx + 2 ^ i
  have hhi_eq : hiIdx = 2 ^ i * (2 * q + 1) + j := by
    dsimp only [hiIdx, loIdx]
    ring
  have hmul_comm : 2 * q * 2 ^ i = 2 ^ i * (2 * q) := by ring
  have hlo_lt : loIdx < 2 ^ k := by omega
  have hhi_lt : hiIdx < 2 ^ k := by omega
  have hhi_bit : hiIdx.testBit i = true := hhi_eq ▸ testBit_block_hi hjlt
  have hlo_mem : y.mem (base + loIdx) = (t[loIdx]).val :=
    hmlo loIdx hlo_lt (testBit_block_lo hjlt)
  have hhi_mem : y.mem (base + hiIdx) = (t[hiIdx]).val := by
    rw [hmhi hiIdx hhi_lt hhi_bit, ite_eq_right (by omega)]
  have hxor_val : (t[hiIdx]).val ^^^ (t[loIdx]).val =
      ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[hiIdx]).val := by
    rw [← zmod2_val_add_eq_xor, zmod2_yates_pass_getElem ⟨i, hi⟩ t hiIdx hhi_lt,
      ite_eq_left hhi_bit]
    have hxor_idx : hiIdx ^^^ 2 ^ i = loIdx := hhi_eq ▸ block_hi_xor_two_pow hjlt
    congr 1
    simp only [hxor_idx]
  have hxor_fit : Fits w ((t[hiIdx]).val ^^^ (t[loIdx]).val) :=
    hxor_val ▸ hfit.of_le (by
      have := zmod2_val_le_one ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[hiIdx])
      omega)
  have hlo_fit : Fits w loIdx := hfit.of_le (by omega)
  have hblo_fit : Fits w (base + loIdx) := hfit.of_le (by omega)
  have hbhi_fit : Fits w (base + loIdx + 2 ^ i) := hfit.of_le (by omega)
  have hj1_fit : Fits w (j + 1) := hfit.of_le (by omega)
  have hne_ab : aVal ≠ bVal := hne (i := 9) (j := 10) rfl rfl (by decide)
  have hne_lo_hi : loAddr ≠ hiAddr := hne (i := 7) (j := 8) rfl rfl (by decide)
  have hne_hi_a : hiAddr ≠ aVal := hne (i := 8) (j := 9) rfl rfl (by decide)
  have hne_hi_b : hiAddr ≠ bVal := hne (i := 8) (j := 10) rfl rfl (by decide)
  have hne_j_lo : jReg ≠ loAddr := hne (i := 6) (j := 7) rfl rfl (by decide)
  have hne_j_hi : jReg ≠ hiAddr := hne (i := 6) (j := 8) rfl rfl (by decide)
  have hne_j_a : jReg ≠ aVal := hne (i := 6) (j := 9) rfl rfl (by decide)
  have hne_j_b : jReg ≠ bVal := hne (i := 6) (j := 10) rfl rfl (by decide)
  have hne_1_lo : one ≠ loAddr := hne (i := 1) (j := 7) rfl rfl (by decide)
  have hne_1_hi : one ≠ hiAddr := hne (i := 1) (j := 8) rfl rfl (by decide)
  have hne_1_a : one ≠ aVal := hne (i := 1) (j := 9) rfl rfl (by decide)
  have hne_1_b : one ≠ bVal := hne (i := 1) (j := 10) rfl rfl (by decide)
  have hne_b_lo : baseReg ≠ loAddr := hne (i := 2) (j := 7) rfl rfl (by decide)
  have hne_s_lo : stepReg ≠ loAddr := hne (i := 4) (j := 7) rfl rfl (by decide)
  refine WP.exists_execWithin (w := w) (c := f2FmtInnerBody one baseReg stepReg blkReg jReg
    loAddr hiAddr aVal bVal) ?_
  wram_exec (disch := first | assumption | fits | omega)
    [f2FmtInnerBody, hj, h1, hb, hs, hbl,
      show base + (2 ^ i * (2 * q) + j) = base + loIdx from rfl,
      show base + loIdx + 2 ^ i = base + hiIdx from by dsimp only [hiIdx]; omega,
      hlo_mem, hhi_mem]
  refine ⟨by simp only [Data.set_regs, Data.write_regs, Function.update_self], ?_, ?_, ?_, ?_⟩
  · intro idx hidx hbit
    have hne' : base + idx ≠ base + hiIdx := fun heq => by
      have := Nat.add_left_cancel heq
      rw [this, hhi_bit] at hbit
      exact Bool.false_ne_true hbit.symm
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne']
    exact hmlo idx hidx hbit
  · intro idx hidx hbit
    simp only [Data.set_mem, Data.write_mem]
    by_cases heq : idx = hiIdx
    · subst heq
      rw [Function.update_self, hxor_val, ite_eq_left (by omega)]
    · rw [Function.update_of_ne (fun h => heq (Nat.add_left_cancel h)), hmhi idx hidx hbit]
      simp only [show idx < 2 ^ i * (2 * q + 1) + j ↔ idx < 2 ^ i * (2 * q + 1) + (j + 1) by omega]
  · intro a ha
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne (by omega : a ≠ base + hiIdx)]
  · intro reg hnotmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
    obtain ⟨hnj, hnlo, hnhi, hna, hnb⟩ := hnotmem
    simp only [Data.set_regs, Data.write_regs, Function.update_of_ne hnj,
      Function.update_of_ne hnlo, Function.update_of_ne hnhi, Function.update_of_ne hna,
      Function.update_of_ne hnb]

private theorem f2FmtInner_spec {r w k i base q : ℕ}
    {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (hq : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k)
    (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (ho : x.regs one = 1) (hbase : x.regs baseReg = base)
    (hstep : x.regs stepReg = 2 ^ i) (hblk : x.regs blkReg = 2 ^ i * (2 * q))
    (hj0 : x.regs jReg = 0)
    (hmem_lo : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
      x.mem (base + idx) = (t[idx]).val)
    (hmem_hi : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
      x.mem (base + idx) =
        if idx < 2 ^ i * (2 * q) then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
        else (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y, ExecWithin w
        (.loop (.lt jReg stepReg)
          (f2FmtInnerBody one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
        x y (10 * 2 ^ i + 2) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
        y.mem (base + idx) = (t[idx]).val) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
        y.mem (base + idx) =
          if idx < 2 ^ i * (2 * (q + 1)) then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
          else (t[idx]).val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a) ∧
      (∀ reg : Fin r, reg ∉ [jReg, loAddr, hiAddr, aVal, bVal] → y.regs reg = x.regs reg) := by
  let P (j : ℕ) (y : Data r) : Prop :=
    (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
      y.mem (base + idx) = (t[idx]).val) ∧
    (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
      y.mem (base + idx) =
        if idx < 2 ^ i * (2 * q + 1) + j then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
        else (t[idx]).val) ∧
    (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a) ∧
    (∀ reg : Fin r, reg ∉ [jReg, loAddr, hiAddr, aVal, bVal] → y.regs reg = x.regs reg)
  have hP0 : P (x.regs jReg) x := by
    rw [hj0]
    refine ⟨hmem_lo, fun idx hidx hbit => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [hmem_hi idx hidx hbit]
    have hiff : idx < 2 ^ i * (2 * q) ↔ idx < 2 ^ i * (2 * q + 1) + 0 := by
      have hexp : 2 ^ i * (2 * q + 1) = 2 ^ i * (2 * q) + 2 ^ i := by ring
      refine ⟨fun h => by omega, fun h => by_contra fun hge => ?_⟩
      have hbf := testBit_block_lo (i := i) (q := q) (j := idx - 2 ^ i * (2 * q)) (by omega)
      rw [show 2 ^ i * (2 * q) + (idx - 2 ^ i * (2 * q)) = idx by omega, hbit] at hbf
      exact Bool.false_ne_true hbf.symm
    simp only [hiff]
  obtain ⟨y, hy, ⟨hylo, hyhi, hyout, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := 2 ^ i) (T := 8) P
      (fun y ⟨_, _, _, hr⟩ => (hr stepReg (nodup_notMem_drop hnd (m := 6) (p := 4)
        (by decide) rfl)).trans hstep)
      (fun y ⟨hmlo, hmhi, hmout, hregs⟩ hjlt => by
        obtain ⟨y', hy', hj', hlo', hhi', hout', hregs'⟩ :=
          f2FmtInnerBody_spec hnd hi hq hjlt t y
            ((hregs one (nodup_notMem_drop hnd (m := 6) (p := 1) (by decide) rfl)).trans ho)
            ((hregs baseReg (nodup_notMem_drop hnd (m := 6) (p := 2) (by decide) rfl)).trans hbase)
            ((hregs stepReg (nodup_notMem_drop hnd (m := 6) (p := 4) (by decide) rfl)).trans hstep)
            ((hregs blkReg (nodup_notMem_drop hnd (m := 6) (p := 5) (by decide) rfl)).trans hblk)
            rfl hmlo hmhi hfit
        exact ⟨y', hy', ⟨hlo', hhi', fun a ha => (hout' a ha).trans (hmout a ha),
          fun reg hr => (hregs' reg hr).trans (hregs reg hr)⟩, hj'⟩)
      (by rw [hj0]; exact Nat.zero_le _) hP0
  refine ⟨y, hy.mono (by rw [hj0]; omega), hylo, fun idx hidx hbit => ?_, hyout, hyregs⟩
  rw [hyhi idx hidx hbit, show 2 ^ i * (2 * q + 1) + 2 ^ i = 2 ^ i * (2 * (q + 1)) by ring]

private theorem f2FmtMidBody_spec {r w k i base q : ℕ}
    {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (hq : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k)
    (t : Vector (ZMod 2) (2 ^ k)) (s : Data r)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (hbase : s.regs baseReg = base)
    (hstep : s.regs stepReg = 2 ^ i) (hblk : s.regs blkReg = 2 ^ i * (2 * q))
    (hmlo : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
      s.mem (base + idx) = (t[idx]).val)
    (hmhi : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
      s.mem (base + idx) =
        if idx < 2 ^ i * (2 * q) then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
        else (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ s3, ExecWithin w
        (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal)
        s s3 (10 * 2 ^ i + 5) ∧
      s3.regs blkReg = 2 ^ i * (2 * (q + 1)) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
        s3.mem (base + idx) = (t[idx]).val) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
        s3.mem (base + idx) =
          if idx < 2 ^ i * (2 * (q + 1)) then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
          else (t[idx]).val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → s3.mem a = s.mem a) ∧
      (∀ reg : Fin r, reg ∉ [blkReg, jReg, loAddr, hiAddr, aVal, bVal] →
        s3.regs reg = s.regs reg) := by
  have hne := @nodup_ne_at _ _ hnd
  have hmul_c : 2 * q * 2 ^ i = 2 ^ i * (2 * q) := by ring
  refine WP.exists_execWithin (w := w) ?_
  wram_exec [f2FmtMidBody, hz]
  refine WP.of_spec (f2FmtInner_spec hnd hi hq t _
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 1) (j := 6) rfl rfl (by decide)), ho])
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 2) (j := 6) rfl rfl (by decide)),
          hbase])
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 4) (j := 6) rfl rfl (by decide)),
          hstep])
      (by
        rw [Data.set_regs, Function.update_of_ne (hne (i := 5) (j := 6) rfl rfl (by decide)), hblk])
      (by rw [Data.set_regs, Function.update_self]) hmlo hmhi hfit)
    fun s2 ⟨hs2_lo, hs2_hi, hs2_out, hs2_regs⟩ => ?_
  have hblk_s2 : s2.regs blkReg = 2 ^ i * (2 * q) :=
    (hs2_regs blkReg (nodup_notMem_drop hnd (m := 6) (p := 5) (by decide) rfl)).trans (by
      rw [Data.set_regs, Function.update_of_ne (hne (i := 5) (j := 6) rfl rfl (by decide)), hblk])
  have hstep_s2 : s2.regs stepReg = 2 ^ i :=
    (hs2_regs stepReg (nodup_notMem_drop hnd (m := 6) (p := 4) (by decide) rfl)).trans (by
      rw [Data.set_regs, Function.update_of_ne (hne (i := 4) (j := 6) rfl rfl (by decide)), hstep])
  have hfit1 : Fits w (2 ^ i * (2 * q) + 2 ^ i) := hfit.of_le (by omega)
  have hfit2 : Fits w (2 ^ i * (2 * q) + 2 ^ i + 2 ^ i) := hfit.of_le (by omega)
  have hne_sb : stepReg ≠ blkReg := hne (i := 4) (j := 5) rfl rfl (by decide)
  wram_exec (disch := first | assumption | fits | omega) [hblk_s2, hstep_s2]
  refine ⟨by rw [Data.set_regs, Function.update_self]; ring, hs2_lo, hs2_hi, hs2_out,
    fun reg hnotmem => ?_⟩
  rw [List.mem_cons, not_or] at hnotmem
  obtain ⟨hnblk, hrest⟩ := hnotmem
  simp only [Data.set_regs, Function.update_of_ne hnblk]
  refine (hs2_regs reg hrest).trans ?_
  rw [List.mem_cons, not_or] at hrest
  rw [Data.set_regs, Function.update_of_ne hrest.left]

private theorem f2FmtMid_spec {r w k i base : ℕ}
    {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hi : i < k) (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hbase : x.regs baseReg = base)
    (hpow : x.regs powNReg = 2 ^ k) (hstep : x.regs stepReg = 2 ^ i) (hblk0 : x.regs blkReg = 0)
    (hmem : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), x.mem (base + idx) = (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y, ExecWithin w
        (.loop (.lt blkReg powNReg)
          (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
        x y (12 * 2 ^ k + 2) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k),
        y.mem (base + idx) = ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a) ∧
      (∀ reg : Fin r, reg ∉ [blkReg, jReg, loAddr, hiAddr, aVal, bVal] →
        y.regs reg = x.regs reg) := by
  set Q := 2 ^ (k - 1 - i)
  have hQ_eq : Q * (2 * 2 ^ i) = 2 ^ k := by
    dsimp only [Q]
    rw [mul_comm 2 (2 ^ i), ← mul_assoc, ← pow_add, ← pow_succ]
    congr 1
    omega
  let keep (s : Data r) : Prop :=
    ∀ reg : Fin r, reg ∉ [blkReg, jReg, loAddr, hiAddr, aVal, bVal] → s.regs reg = x.regs reg
  have hiter : ∀ (rem q : ℕ) (s : Data r),
      q + rem = Q → s.regs blkReg = 2 ^ i * (2 * q) →
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
        s.mem (base + idx) = (t[idx]).val) →
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
        s.mem (base + idx) =
          if idx < 2 ^ i * (2 * q) then ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val
          else (t[idx]).val) →
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → s.mem a = x.mem a) → keep s →
      ∃ y, ExecWithin w
          (.loop (.lt blkReg powNReg)
            (f2FmtMidBody zero one baseReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
          s y (rem * (10 * 2 ^ i + 7) + 2) ∧
        (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = false →
          y.mem (base + idx) = (t[idx]).val) ∧
        (∀ (idx : ℕ) (hidx : idx < 2 ^ k), idx.testBit i = true →
          y.mem (base + idx) = ((Yates.pass (1 : ℕ) ⟨i, hi⟩ t)[idx]).val) ∧
        (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a) ∧ keep y := by
    intro rem
    induction rem with
    | zero =>
      intro q s hq hblk hmlo hmhi hmout hregs
      have hqQ : q = Q := by omega
      have hpow_s : s.regs powNReg = 2 ^ k :=
        (hregs powNReg (nodup_notMem_drop hnd (m := 5) (p := 3) (by decide) rfl)).trans hpow
      have hblk_eq : s.regs blkReg = 2 ^ k := by rw [hblk, hqQ]; linarith [hQ_eq]
      have hcond : ¬(Cond.lt blkReg powNReg).Holds s := by
        simp only [Cond.holds_lt, hblk_eq, hpow_s, lt_irrefl, not_false_eq_true]
      refine ⟨s, (ExecWithin.loop_exit hcond).mono (by omega), hmlo, fun idx hidx hbit => ?_,
        hmout, hregs⟩
      rw [hmhi idx hidx hbit, ite_eq_left (by rw [hqQ]; linarith [hQ_eq])]
    | succ rem ih =>
      intro q s hq hblk hmlo hmhi hmout hregs
      have hq_le : 2 * q * 2 ^ i + 2 * 2 ^ i ≤ 2 ^ k := by
        have := Nat.mul_le_mul_right (2 * 2 ^ i) (show q + 1 ≤ Q by omega)
        linarith [hQ_eq]
      have hmul_c : 2 * q * 2 ^ i = 2 ^ i * (2 * q) := by ring
      have hpow_s : s.regs powNReg = 2 ^ k :=
        (hregs powNReg (nodup_notMem_drop hnd (m := 5) (p := 3) (by decide) rfl)).trans hpow
      have hcond : (Cond.lt blkReg powNReg).Holds s := by
        have : 0 < 2 ^ i := by positivity
        simp only [Cond.holds_lt, hblk, hpow_s]
        omega
      obtain ⟨s3, hs3_exec, hs3_blk, hs3_lo, hs3_hi, hs3_out, hs3_regs⟩ :=
        f2FmtMidBody_spec hnd hi hq_le t s
          ((hregs zero (nodup_notMem_drop hnd (m := 5) (p := 0) (by decide) rfl)).trans hz)
          ((hregs one (nodup_notMem_drop hnd (m := 5) (p := 1) (by decide) rfl)).trans ho)
          ((hregs baseReg (nodup_notMem_drop hnd (m := 5) (p := 2) (by decide) rfl)).trans hbase)
          ((hregs stepReg (nodup_notMem_drop hnd (m := 5) (p := 4) (by decide) rfl)).trans hstep)
          hblk hmlo hmhi hfit
      obtain ⟨y, hy_exec, hy_lo, hy_hi, hy_out, hy_regs⟩ :=
        ih (q + 1) s3 (by omega) hs3_blk hs3_lo hs3_hi
          (fun a ha => (hs3_out a ha).trans (hmout a ha))
          (fun reg hr => (hs3_regs reg hr).trans (hregs reg hr))
      exact ⟨y, (ExecWithin.loop_iter hcond hs3_exec hy_exec).mono (by ring_nf; omega),
        hy_lo, hy_hi, hy_out, hy_regs⟩
  obtain ⟨y, hy_exec, hy_lo, hy_hi, hy_out, hy_regs⟩ := hiter Q 0 x (by omega)
    (by simp only [hblk0, mul_zero]) (fun idx hidx _ => hmem idx hidx)
    (fun idx hidx _ => by simp only [mul_zero, Nat.not_lt_zero, ↓reduceIte, hmem idx hidx])
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨y, hy_exec.mono ?_, fun idx hidx => ?_, hy_out, hy_regs⟩
  · have hQ_le : Q ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith [hQ_eq]
  · by_cases hbit : idx.testBit i = true
    · exact hy_hi idx hidx hbit
    · rw [hy_lo idx hidx (Bool.eq_false_iff.mpr hbit), zmod2_yates_pass_getElem ⟨i, hi⟩ t idx hidx,
        ite_eq_right hbit]

private theorem f2FmtOuterBody_spec {r w k i base : ℕ}
    {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (hilt : i < k) (t : Vector (ZMod 2) (2 ^ k)) (s : Data r)
    (hz : s.regs zero = 0) (ho : s.regs one = 1) (hbase : s.regs baseReg = base)
    (hpow : s.regs powNReg = 2 ^ k) (hstep : s.regs stepReg = 2 ^ i)
    (hms : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), s.mem (base + idx) =
      ((((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t)[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ s3, ExecWithin w
        (f2FmtOuterBody zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal)
        s s3 (12 * 2 ^ k + 4) ∧
      s3.regs stepReg = 2 ^ (i + 1) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), s3.mem (base + idx) =
        ((((List.finRange k).take (i + 1)).foldl
          (fun acc c => Yates.pass (1 : ℕ) c acc) t)[idx]).val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → s3.mem a = s.mem a) ∧
      (∀ reg : Fin r, reg ∉ [stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal] →
        s3.regs reg = s.regs reg) := by
  have hne := @nodup_ne_at _ _ hnd
  refine WP.exists_execWithin (w := w) ?_
  wram_exec [f2FmtOuterBody, hz]
  have hupd {reg : Fin r} {p : ℕ} (hp : p < 5) (hr : [zero, one, baseReg, powNReg, stepReg,
      blkReg, jReg, loAddr, hiAddr, aVal, bVal][p]? = some reg) :
      (s.set blkReg 0).regs reg = s.regs reg :=
    (Data.set_regs s blkReg 0).symm ▸
      Function.update_of_ne (hne (j := 5) hr rfl (by omega)) _ _
  refine WP.of_spec (f2FmtMid_spec hnd hilt
      (((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t) _
      ((hupd (p := 0) (by decide) rfl).trans hz)
      ((hupd (p := 1) (by decide) rfl).trans ho)
      ((hupd (p := 2) (by decide) rfl).trans hbase)
      ((hupd (p := 3) (by decide) rfl).trans hpow)
      ((hupd (p := 4) (by decide) rfl).trans hstep)
      (by rw [Data.set_regs, Function.update_self]) hms hfit)
    fun s2 ⟨hs2_mem, hs2_out, hs2_regs⟩ => ?_
  have hstep_s2 : s2.regs stepReg = 2 ^ i :=
    (hs2_regs stepReg (nodup_notMem_drop hnd (m := 5) (p := 4) (by decide) rfl)).trans
      ((hupd (p := 4) (by decide) rfl).trans hstep)
  have hfit2 : Fits w (2 ^ i + 2 ^ i) := hfit.of_le (by
    have hle : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hle
    omega)
  wram_exec (disch := first | assumption | fits | omega) [hstep_s2]
  refine ⟨by rw [Data.set_regs, Function.update_self, pow_succ]; omega,
    fun idx hidx => by rw [foldl_pass_take_succ t i hilt]; exact hs2_mem idx hidx,
    hs2_out, fun reg hnotmem => ?_⟩
  rw [List.mem_cons, not_or] at hnotmem
  obtain ⟨hnstep, hrest⟩ := hnotmem
  rw [Data.set_regs, Function.update_of_ne hnstep]
  refine (hs2_regs reg hrest).trans ?_
  rw [List.mem_cons, not_or] at hrest
  rw [Data.set_regs, Function.update_of_ne hrest.left]

/-- **Exact Word-RAM specification of `f2FmtSub` (`O((k + 1) * 2 ^ k)` instructions):**
transforms `t : Vector (ZMod 2) (2 ^ k)` stored at `[base, base + 2 ^ k)` in place to
`Yates.zeta t` within `15 * k * 2 ^ k + 3` instructions, preserving memory outside
`[base, base + 2 ^ k)` and all registers outside `{stepReg, blkReg, jReg, loAddr, hiAddr, aVal,
bVal}`. -/
theorem f2FmtSub_spec {r w k base : ℕ}
    {zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal : Fin r}
    (hnd : [zero, one, baseReg, powNReg, stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal].Nodup)
    (t : Vector (ZMod 2) (2 ^ k)) (x : Data r)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hbase : x.regs baseReg = base) (hpow : x.regs powNReg = 2 ^ k)
    (hmem : ∀ (idx : ℕ) (hidx : idx < 2 ^ k), x.mem (base + idx) = (t[idx]).val)
    (hfit : Fits w (base + 2 ^ k + 1)) :
    ∃ y, ExecWithin w
        (f2FmtSub zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal)
        x y (15 * k * 2 ^ k + 3) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), y.mem (base + idx) = ((Yates.zeta t)[idx]).val) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a) ∧
      (∀ reg : Fin r, reg ≠ stepReg → reg ≠ blkReg → reg ≠ jReg → reg ≠ loAddr →
        reg ≠ hiAddr → reg ≠ aVal → reg ≠ bVal → y.regs reg = x.regs reg) := by
  let keep (s : Data r) : Prop :=
    ∀ reg : Fin r, reg ∉ [stepReg, blkReg, jReg, loAddr, hiAddr, aVal, bVal] →
      s.regs reg = x.regs reg
  have houter : ∀ (rem i : ℕ) (s : Data r),
      i + rem = k → s.regs stepReg = 2 ^ i →
      (∀ (idx : ℕ) (hidx : idx < 2 ^ k), s.mem (base + idx) =
        ((((List.finRange k).take i).foldl (fun acc c => Yates.pass (1 : ℕ) c acc) t)[idx]).val) →
      (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → s.mem a = x.mem a) → keep s →
      ∃ y, ExecWithin w (.loop (.lt stepReg powNReg)
          (f2FmtOuterBody zero one baseReg powNReg stepReg blkReg jReg loAddr hiAddr aVal bVal))
          s y (rem * (12 * 2 ^ k + 6) + 2) ∧
        (∀ (idx : ℕ) (hidx : idx < 2 ^ k), y.mem (base + idx) = ((Yates.zeta t)[idx]).val) ∧
        (∀ a, ¬(base ≤ a ∧ a < base + 2 ^ k) → y.mem a = x.mem a) ∧ keep y := by
    intro rem
    induction rem with
    | zero =>
      intro i s hi hstep hms hmout hregs
      have hik : i = k := by omega
      have hpow_s : s.regs powNReg = 2 ^ k :=
        (hregs powNReg (nodup_notMem_drop hnd (m := 4) (p := 3) (by decide) rfl)).trans hpow
      have hcond : ¬(Cond.lt stepReg powNReg).Holds s := by
        simp only [Cond.holds_lt, hstep, hik, hpow_s, lt_irrefl, not_false_eq_true]
      refine ⟨s, (ExecWithin.loop_exit hcond).mono (by omega), fun idx hidx => ?_, hmout, hregs⟩
      rw [hms idx hidx, hik,
        List.take_of_length_le (by simp only [List.length_finRange]; exact le_rfl)]
      rfl
    | succ rem ih =>
      intro i s hi hstep hms hmout hregs
      have hilt : i < k := by omega
      have hpow_s : s.regs powNReg = 2 ^ k :=
        (hregs powNReg (nodup_notMem_drop hnd (m := 4) (p := 3) (by decide) rfl)).trans hpow
      have hcond : (Cond.lt stepReg powNReg).Holds s := by
        simp only [Cond.holds_lt, hstep, hpow_s]
        exact Nat.pow_lt_pow_right (by decide) hilt
      obtain ⟨s3, hs3_exec, hs3_step, hs3_mem, hs3_out, hs3_regs⟩ :=
        f2FmtOuterBody_spec hnd hilt t s
          ((hregs zero (nodup_notMem_drop hnd (m := 4) (p := 0) (by decide) rfl)).trans hz)
          ((hregs one (nodup_notMem_drop hnd (m := 4) (p := 1) (by decide) rfl)).trans ho)
          ((hregs baseReg (nodup_notMem_drop hnd (m := 4) (p := 2) (by decide) rfl)).trans hbase)
          hpow_s hstep hms hfit
      obtain ⟨y, hy_exec, hy_mem, hy_out, hy_regs⟩ :=
        ih (i + 1) s3 (by omega) hs3_step hs3_mem
          (fun a ha => (hs3_out a ha).trans (hmout a ha))
          (fun reg hr => (hs3_regs reg hr).trans (hregs reg hr))
      exact ⟨y, (ExecWithin.loop_iter hcond hs3_exec hy_exec).mono (by ring_nf; omega),
        hy_mem, hy_out, hy_regs⟩
  refine WP.exists_execWithin (w := w) ?_
  wram_exec [f2FmtSub, ho]
  refine WP.of_spec (houter k 0 (x.set stepReg 1) (by omega)
      (by rw [Data.set_regs, Function.update_self, pow_zero]) hmem (fun _ _ => rfl)
      (fun reg hnotmem => by
        rw [List.mem_cons, not_or] at hnotmem
        rw [Data.set_regs, Function.update_of_ne hnotmem.left]))
    fun y ⟨hy_mem, hy_out, hy_regs⟩ => ⟨?_, hy_mem, hy_out,
      fun reg h1 h2 h3 h4 h5 h6 h7 => hy_regs reg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)⟩
  cases k with
  | zero => omega
  | succ k' =>
    have := Nat.one_le_two_pow (n := k')
    rw [pow_succ]
    nlinarith

/-! #### 7.3 Standalone deterministic Word-RAM `𝔽₂` Fast Möbius Transform (`f2FmtProgram`) -/

/-- Input instance for the standalone Word-RAM `𝔽₂` Fast Möbius Transform: dimension `k` and a
`2 ^ k`-entry table over `ZMod 2`. -/
structure F2FmtInstance where
  /-- Number of Boolean coordinates `k`. -/
  k : ℕ
  /-- `2 ^ k`-entry table over `ZMod 2`. -/
  entries : Vector (ZMod 2) (2 ^ k)

namespace F2FmtInstance

/-- Flat Word-RAM input `[k] ++ entries.toList.map ZMod.val`. -/
@[expose] def encode (I : F2FmtInstance) : List ℕ :=
  I.k :: I.entries.toList.map ZMod.val

/-- Sufficient word-width envelope for `f2FmtProgram`: `O(k)` word bits suffice. -/
@[expose] def wordBound (I : F2FmtInstance) : ℕ :=
  2 ^ I.k + 16

/-- Width admissibility predicate for `F2FmtInstance`. -/
abbrev FitsWidth (I : F2FmtInstance) (w : ℕ) : Prop :=
  Fits w I.wordBound

@[simp] theorem length_encode (I : F2FmtInstance) : I.encode.length = 2 ^ I.k + 1 := by
  simp only [encode, List.length_cons, List.length_map, Vector.length_toList]

/-- Every width satisfying `I.FitsWidth w` admits `I.encode`. -/
theorem inputFits (I : F2FmtInstance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  have h1 : 1 ≤ 2 ^ I.k := Nat.one_le_two_pow
  refine ⟨hfit.of_le (by rw [length_encode]; unfold wordBound; omega), fun v hv => ?_⟩
  simp only [encode, List.mem_cons, List.mem_map, Vector.mem_toList_iff] at hv
  rcases hv with rfl | ⟨z, _, rfl⟩
  · have hlt : I.k < 2 ^ I.k := Nat.lt_two_pow_self
    exact hfit.of_le (by unfold wordBound; omega)
  · have hz := zmod2_val_le_one z
    exact hfit.of_le (by unfold wordBound; omega)

end F2FmtInstance

namespace FmtReg
private abbrev r0 : Fin 12 := 0
private abbrev r1 : Fin 12 := 1
private abbrev r2 : Fin 12 := 2
private abbrev r3 : Fin 12 := 3
private abbrev r4 : Fin 12 := 4
private abbrev r5 : Fin 12 := 5
private abbrev r6 : Fin 12 := 6
private abbrev r7 : Fin 12 := 7
private abbrev r8 : Fin 12 := 8
private abbrev r9 : Fin 12 := 9
private abbrev r10 : Fin 12 := 10
private abbrev r11 : Fin 12 := 11
end FmtReg

private def f2FmtSetupCode : Code .standard 12 :=
  open FmtReg in ram[
  r0 ← #0;
  r1 ← #1;
  r2 ← #2;
  r11 ← *r1;
  r3 ← r1 <<< r11 ]

private def f2FmtStandaloneCode : Code .standard 12 :=
  open FmtReg in ram[
  ⟪f2FmtSetupCode⟫;
  ⟪f2FmtSub r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10⟫;
  *r1 ← r3 ]

/-- Compiled deterministic width-blind `Basis.standard` Word-RAM program for the `𝔽₂` Fast Möbius
Transform, returning address `1` with length `2 ^ k` followed by `(Yates.zeta I.entries).toList.map
ZMod.val`. -/
def f2FmtProgram : Program .standard 12 :=
  f2FmtStandaloneCode.program (1 : Fin 12)

/-- `f2FmtProgram` does not read the word width (`¬ReadsWidth`). -/
theorem not_readsWidth_f2FmtProgram : ¬f2FmtProgram.ReadsWidth := by
  unfold f2FmtProgram f2FmtStandaloneCode f2FmtSetupCode f2FmtSub f2FmtOuterBody f2FmtMidBody
    f2FmtInnerBody
  decide

/-- `f2FmtProgram` is deterministic (`IsRandFree`). -/
theorem isRandFree_f2FmtProgram : f2FmtProgram.IsRandFree := by
  unfold f2FmtProgram f2FmtStandaloneCode f2FmtSetupCode f2FmtSub f2FmtOuterBody f2FmtMidBody
    f2FmtInnerBody
  decide

/-- **Certified `O((k + 1) * 2 ^ k)` Word-RAM `𝔽₂` Fast Möbius Transform:** `f2FmtProgram` computes
`(Yates.zeta I.entries).toList.map ZMod.val` in at most `15 * I.k * 2 ^ I.k + 10` instructions at
every word width `w` satisfying `I.FitsWidth w`. -/
theorem computesListInTime_f2FmtProgram :
    f2FmtProgram.ComputesListInTime (fun _ I => I.encode)
      (fun I _ => 15 * I.k * 2 ^ I.k + 10) F2FmtInstance.FitsWidth
      (fun I => (Yates.zeta I.entries).toList.map ZMod.val) := by
  intro I w hfit _
  have hfit_le {a : ℕ} (ha : a ≤ 2 ^ I.k + 16) : Fits w a := hfit.of_le ha
  have hmem1 : (Data.init I.encode : Data 12).mem 1 = I.k := rfl
  have hmem_entry (idx : ℕ) (hidx : idx < 2 ^ I.k) :
      (Data.init I.encode : Data 12).mem (2 + idx) = (I.entries[idx]).val := by
    have hget := (Block.holdsList_init (r := 12) I.encode).get (idx + 1)
      (by simp only [F2FmtInstance.length_encode]; omega)
    rw [show 1 + (idx + 1) = 2 + idx by omega] at hget
    simpa only [F2FmtInstance.encode, List.getElem_cons_succ, List.getElem_map,
      Vector.getElem_toList] using hget
  have h1shl : 1 <<< I.k = 2 ^ I.k := by simp only [Nat.shiftLeft_eq, one_mul]
  have h1pow : 1 ≤ 2 ^ I.k := Nat.one_le_two_pow
  have hsetup : ∃ s1, ExecWithin w f2FmtSetupCode (Data.init I.encode) s1 5 ∧
      s1.regs 0 = 0 ∧ s1.regs 1 = 1 ∧ s1.regs 2 = 2 ∧ s1.regs 3 = 2 ^ I.k ∧
      s1.mem = (Data.init I.encode : Data 12).mem := by
    have hfit2 : Fits w 2 := hfit_le (by omega)
    have hfitpow : Fits w (2 ^ I.k) := hfit_le (by omega)
    refine WP.exists_execWithin (w := w) ?_
    wram_exec (disch := first | assumption | fits | omega) [f2FmtSetupCode, hmem1, h1shl]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hs1_exec, hr0, hr1, hr2, hr3, hs1_mem⟩ := hsetup
  obtain ⟨s2, hs2_exec, hs2_mem, _, hs2_regs⟩ := f2FmtSub_spec (w := w) (k := I.k) (base := 2)
    (zero := FmtReg.r0) (one := FmtReg.r1) (baseReg := FmtReg.r2)
    (powNReg := FmtReg.r3) (stepReg := FmtReg.r4) (blkReg := FmtReg.r5)
    (jReg := FmtReg.r6) (loAddr := FmtReg.r7) (hiAddr := FmtReg.r8)
    (aVal := FmtReg.r9) (bVal := FmtReg.r10)
    (by decide) I.entries s1 hr0 hr1 hr2 hr3
    (fun idx hidx => hs1_mem ▸ hmem_entry idx hidx) (hfit_le (by omega))
  have hr1_s2 : s2.regs 1 = 1 :=
    (hs2_regs 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hr1
  have hr3_s2 : s2.regs 3 = 2 ^ I.k :=
    (hs2_regs 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hr3
  let s3 := s2.write 1 (2 ^ I.k)
  have hs3_exec : ExecWithin (B := .standard) w (.op (.store (1 : Fin 12) (3 : Fin 12))) s2 s3 1 :=
    ⟨1, le_rfl, Exec.op (by simp only [Op.eval, hr1_s2, hr3_s2, s3])⟩
  obtain ⟨steps, hsteps_le, hexec⟩ := (hs1_exec.seq (hs2_exec.seq hs3_exec)).mono
    (show 5 + (15 * I.k * 2 ^ I.k + 3 + 1) ≤ 15 * I.k * 2 ^ I.k + 9 by omega)
  have hreg1 : s3.regs 1 = 1 := by simp only [s3, Data.write_regs, hr1_s2]
  have hout : outputList s3.mem (s3.regs 1) = (Yates.zeta I.entries).toList.map ZMod.val := by
    rw [outputList_eq_iff, hreg1]
    refine ⟨by simp only [s3, Data.write_mem, Function.update_self, List.length_map,
      Vector.length_toList], fun idx => ?_⟩
    have hidx_lt : idx.val < 2 ^ I.k := by
      simpa only [List.length_map, Vector.length_toList] using idx.isLt
    simp only [Block.read, s3, Data.write_mem,
      Function.update_of_ne (by omega : 1 + 1 + idx.val ≠ 1),
      show 1 + 1 + idx.val = 2 + idx.val by omega, hs2_mem idx.val hidx_lt,
      Fin.getElem_fin, List.getElem_map, Vector.getElem_toList]
  have hfit_out : Fits w (s3.regs 1 + (outputList s3.mem (s3.regs 1)).length) := by
    rw [hout, hreg1, List.length_map, Vector.length_toList]
    exact hfit_le (by omega)
  refine ⟨steps + 1, ?_, by dsimp only; omega⟩
  dsimp only
  rw [← hout]
  exact hexec.executesList (1 : Fin 12) hfit_out

/-! #### 7.4 Flat Word-RAM encoding and strict sub-`2 ^ n` LPTWY time bound -/

/-- Flat Word-RAM encoding of a single monomial: `[mono.length] ++ mono.map Fin.val`. -/
@[expose] def encodeMono {n : ℕ} (mono : List (Fin n)) : List ℕ :=
  mono.length :: mono.map Fin.val

/-- Flat Word-RAM encoding of a single `F2Poly n`: `[p.monomials.length] ++ flatMap encodeMono`. -/
@[expose] def encodePoly {n : ℕ} (p : F2Poly n) : List ℕ :=
  p.monomials.length :: p.monomials.flatMap encodeMono

/-- Flat Word-RAM encoding of all `m` polynomials in `sys`. -/
@[expose] def encodePolys {n m : ℕ} (sys : F2PolySystem n m) : List ℕ :=
  (List.finRange m).flatMap fun i => encodePoly (sys.polys i)

/-- Complete flat Word-RAM input for `reps`-round LPTWY on `sys` at degree bound `d`:
`[n, d, m, reps] ++ encodePolys sys`. -/
@[expose] def encodeLptwyInput {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) : List ℕ :=
  n :: d :: m :: reps :: encodePolys sys

/-- Combined syntactic size of `sys`: `m + sys.totalMonomials + sys.totalLiterals`. -/
@[expose] def F2PolySystem.syntaxSize {n m : ℕ} (sys : F2PolySystem n m) : ℕ :=
  m + sys.totalMonomials + sys.totalLiterals

theorem length_encodePoly {n : ℕ} (p : F2Poly n) :
    (encodePoly p).length = 1 + p.monomials.length + p.totalLiterals := by
  have hflat : ∀ ms : List (List (Fin n)),
      (ms.flatMap encodeMono).length = ms.length + (ms.map List.length).sum := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.flatMap_cons, List.length_append, encodeMono, List.length_cons,
        List.length_map, List.map_cons, List.sum_cons, ih]
      omega
  simp only [encodePoly, List.length_cons, F2Poly.totalLiterals, hflat]
  omega

theorem length_encodePolys {n m : ℕ} (sys : F2PolySystem n m) :
    (encodePolys sys).length = sys.syntaxSize := by
  unfold encodePolys F2PolySystem.syntaxSize F2PolySystem.totalMonomials F2PolySystem.totalLiterals
  rw [List.length_flatMap]
  have hsum :
      (List.map (fun i : Fin m => (encodePoly (sys.polys i)).length) (List.finRange m)).sum =
      ∑ i : Fin m, (1 + (sys.polys i).monomials.length + (sys.polys i).totalLiterals) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange m)]
    have hto : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
      ext i
      simp only [List.mem_toFinset, List.mem_finRange, Finset.mem_univ]
    rw [hto]
    exact Finset.sum_congr rfl fun i _ => length_encodePoly (sys.polys i)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

@[simp] theorem length_encodeLptwyInput {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) :
    (encodeLptwyInput d reps sys).length = 4 + sys.syntaxSize := by
  simp only [encodeLptwyInput, List.length_cons, length_encodePolys]
  omega

/-- Sufficient word-width envelope for `lptwyProgram` (`O(n₁ + log(sysSize + m + d + reps + 2))`
word bits suffice). -/
@[expose, wram_arith] def lptwyWordBound {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) : ℕ :=
  4 * (sys.syntaxSize + 2 ^ (n - lptwyBlock n d) + (lptwyBlock n d + 3) * m +
    (lptwyBlock n d + 3) * d + 2 * n + 18 * d + reps + 64)

/-- Explicit worst-case Word-RAM instruction bound of `lptwyProgram` (`reps` independent LPTWY
rounds on `sys` at degree bound `d`):
`O((reps + 1) * (n₂ + 1) * (n₁ + (n₂ + 3) * m + sys.syntaxSize + 1) * 2 ^ (n - n₂))`. -/
@[expose] def lptwyWordRAMTime {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) : ℕ :=
  reps * ((2 * lptwyBlock n d + 1) *
    ((50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize + 20 * ((lptwyBlock n d + 3) * m) +
      15 * (lptwyBlock n d + 3) + 120) * 2 ^ (n - lptwyBlock n d)) +
    (20 * sys.syntaxSize + 64) * 2 ^ (n - lptwyBlock n d)) + 64

/-- **Explicit strict sub-`2 ^ n` criterion for `lptwyWordRAMTime`:** whenever the polynomial
overhead factor is strictly smaller than `2 ^ (lptwyBlock n d)`, `lptwyWordRAMTime` is strictly
less than `2 ^ n`. -/
theorem lptwyWordRAMTime_lt_two_pow {n m d reps : ℕ} (sys : F2PolySystem n m)
    (hdom : reps * ((2 * lptwyBlock n d + 1) *
        (50 * (n - lptwyBlock n d) + 20 * sys.syntaxSize +
          20 * (lptwyBlock n d + 3) * m + 15 * (lptwyBlock n d + 3) + 120) +
        (20 * sys.syntaxSize + 64)) + 64 < 2 ^ lptwyBlock n d) :
    lptwyWordRAMTime d reps sys < 2 ^ n := by
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  have h1 : 1 ≤ 2 ^ n₁ := Nat.one_le_two_pow
  calc lptwyWordRAMTime d reps sys
      = (reps * ((2 * n₂ + 1) * (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m +
          15 * (n₂ + 3) + 120) + (20 * sys.syntaxSize + 64))) * 2 ^ n₁ + 64 := by
        unfold lptwyWordRAMTime
        ring
    _ ≤ (reps * ((2 * n₂ + 1) * (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m +
          15 * (n₂ + 3) + 120) + (20 * sys.syntaxSize + 64)) + 64) * 2 ^ n₁ := by
        nlinarith
    _ < 2 ^ n₂ * 2 ^ n₁ := Nat.mul_lt_mul_of_pos_right hdom (by positivity)
    _ = 2 ^ n := by rw [← pow_add, Nat.add_comm, hsplit]

/-- **Asymptotic strict sub-`2 ^ n` theorem for ALL `d : ℕ`:** for every degree bound `d`,
every polynomial size exponent `c` and constant `A`, and every repetition count `reps`, there
exists a threshold `N₀` such that for ALL `n ≥ N₀` and ALL polynomial systems
`sys : F2PolySystem n m` with `m + sys.syntaxSize ≤ A * (n + 1) ^ c`, the actual Word-RAM running
time `lptwyWordRAMTime d reps sys` is strictly less than `2 ^ n`. -/
theorem exists_lptwyWordRAMTime_lt_two_pow (d c A reps : ℕ) :
    ∃ N₀ : ℕ, ∀ (n m : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → m + sys.syntaxSize ≤ A * (n + 1) ^ c →
      lptwyWordRAMTime d reps sys < 2 ^ n := by
  let C := 250 * (reps + 1) * (A + 1)
  let e := c + 3
  let d' := max d 1
  have hsubexp : SubexponentiallyBounded (fun n => C * (n + 1) ^ e + 1) :=
    ((SubexponentiallyBounded.const C).mul
      ((SubexponentiallyBounded.id.add (SubexponentiallyBounded.const 1)).pow e)).add
      (SubexponentiallyBounded.const 1)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hsubexp.eventually_le_two_pow_div (6 * d') (by dsimp only [d']; omega))
  refine ⟨max (108 * d' + 12) N₁, fun n m sys hn hsz => ?_⟩
  have hn1 : 108 * d' + 12 ≤ n := (le_max_left _ _).trans hn
  have hpow_le : C * (n + 1) ^ e + 1 ≤ 2 ^ (n / (6 * d')) := hN₁ n ((le_max_right _ _).trans hn)
  have hblock : n / (6 * d') ≤ lptwyBlock n d := by
    have h1 := lptwyBlock_ge_div_six_mul (n := n) (d := d') (le_max_right d 1) hn1
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have hd1 : d' = 1 := rfl
      refine h1.trans ?_
      rw [hd1]
      have hc0 : 18 * 0 + 2 ≤ 2 * n := by omega
      have hc1 : 18 * 1 + 2 ≤ 2 * n := by omega
      unfold lptwyBlock
      rw [ite_eq_left hc0, ite_eq_left hc1]
      exact (Nat.div_le_div_right (by omega : 2 * n - (18 * 1 + 2) ≤ 2 * n - (18 * 0 + 2))).trans
        (Nat.div_le_div_left (by omega : 6 * 0 + 5 ≤ 6 * 1 + 5) (by decide))
    · have hdeq : d' = d := max_eq_left hdpos
      rw [hdeq] at h1 ⊢
      exact h1
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hn₂_le : n₂ ≤ n := lptwyBlock_le n d
  have hpow1 : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (by omega)
  have hpow2 : (n + 1) ^ c ≤ (n + 1) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow3 : 1 ≤ (n + 1) ^ (c + 2) := Nat.one_le_pow _ _ (by omega)
  have hinner :
      50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120 ≤
        (100 * A + 220) * (n + 1) ^ (c + 1) := by
    have hmul : (n₂ + 3) * m ≤ 4 * (n + 1) * (A * (n + 1) ^ c) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsys_le : sys.syntaxSize ≤ A * (n + 1) ^ c * (n + 1) :=
      (by omega : sys.syntaxSize ≤ A * (n + 1) ^ c).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hlin : 50 * n₁ + 15 * (n₂ + 3) + 120 ≤ 220 * (n + 1) := by omega
    have h1c : n + 1 ≤ (n + 1) ^ c * (n + 1) := Nat.le_mul_of_pos_left _ hpow1
    rw [pow_succ]
    nlinarith
  have hterm1 : (2 * n₂ + 1) *
      (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) ≤
      3 * (100 * A + 220) * (n + 1) ^ (c + 2) := by
    have hmul := Nat.mul_le_mul (show 2 * n₂ + 1 ≤ 3 * (n + 1) by omega) hinner
    calc _ ≤ 3 * (n + 1) * ((100 * A + 220) * (n + 1) ^ (c + 1)) := hmul
      _ = 3 * (100 * A + 220) * (n + 1) ^ (c + 2) := by rw [pow_succ (n + 1) (c + 1)]; ring
  have hreps : reps * ((2 * n₂ + 1) *
      (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) +
      (20 * sys.syntaxSize + 64)) + 64 ≤
      (reps + 1) * (320 * A + 788) * (n + 1) ^ (c + 2) := by
    have hsys2 : sys.syntaxSize ≤ A * (n + 1) ^ (c + 2) :=
      (by omega : sys.syntaxSize ≤ A * (n + 1) ^ c).trans (Nat.mul_le_mul_left A hpow2)
    have hsum_le :
        (2 * n₂ + 1) * (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) +
          (20 * sys.syntaxSize + 64) ≤ (320 * A + 724) * (n + 1) ^ (c + 2) := by nlinarith
    have hmul_reps := Nat.mul_le_mul_left reps hsum_le
    nlinarith
  have hcoeff : (reps + 1) * (320 * A + 788) ≤ C * (n + 1) := by
    have hn4 : 4 ≤ n + 1 := by dsimp only [d'] at hn1; omega
    have hbase : 320 * A + 788 ≤ 250 * (A + 1) * (n + 1) := by nlinarith
    exact (Nat.mul_le_mul_left (reps + 1) hbase).trans_eq (by dsimp only [C]; ring)
  have hmul_bound :
      reps * ((2 * n₂ + 1) *
          (50 * n₁ + 20 * sys.syntaxSize + 20 * (n₂ + 3) * m + 15 * (n₂ + 3) + 120) +
          (20 * sys.syntaxSize + 64)) + 64 ≤ C * (n + 1) ^ e :=
    hreps.trans ((Nat.mul_le_mul_right _ hcoeff).trans_eq (by
      dsimp only [e]; rw [pow_succ (n + 1) (c + 2)]; ring))
  exact lptwyWordRAMTime_lt_two_pow sys
    (lt_of_le_of_lt hmul_bound (lt_of_lt_of_le (by omega : C * (n + 1) ^ e < 2 ^ (n / (6 * d')))
      (Nat.pow_le_pow_right (by decide) hblock)))

/-! #### 7.5 LPTWY Word-RAM register file, frame invariant, and deterministic subroutines -/

namespace LptwyReg
private abbrev zero : Fin 38 := 0
private abbrev one : Fin 38 := 1
private abbrev nReg : Fin 38 := 2
private abbrev dReg : Fin 38 := 3
private abbrev mReg : Fin 38 := 4
private abbrev repsReg : Fin 38 := 5
private abbrev n1Reg : Fin 38 := 6
private abbrev n2Reg : Fin 38 := 7
private abbrev powN1 : Fin 38 := 8
private abbrev powN2 : Fin 38 := 9
private abbrev rReg : Fin 38 := 10
private abbrev rmReg : Fin 38 := 11
private abbrev tReg : Fin 38 := 12
private abbrev kReg : Fin 38 := 13
private abbrev bReg : Fin 38 := 14
private abbrev sysBase : Fin 38 := 15
private abbrev valsBase : Fin 38 := 16
private abbrev rBase : Fin 38 := 17
private abbrev gBase : Fin 38 := 18
private abbrev tblBase : Fin 38 := 19
private abbrev votesBase : Fin 38 := 20
private abbrev repIdx : Fin 38 := 21
/-- Final decision output register (`1` iff a verified solution was found). -/
abbrev foundReg : Fin 38 := 22
private abbrev copyIdx : Fin 38 := 23
private abbrev xReg : Fin 38 := 24
private abbrev yReg : Fin 38 := 25
private abbrev sAcc : Fin 38 := 26
private abbrev fAcc : Fin 38 := 27
private abbrev ptr : Fin 38 := 28
private abbrev iReg : Fin 38 := 29
private abbrev mLim : Fin 38 := 30
private abbrev mCnt : Fin 38 := 31
private abbrev polyVal : Fin 38 := 32
private abbrev lLim : Fin 38 := 33
private abbrev lCnt : Fin 38 := 34
private abbrev monoVal : Fin 38 := 35
private abbrev vVal : Fin 38 := 36
private abbrev addr : Fin 38 := 37
end LptwyReg

/-- Scratch-memory base addresses for `lptwyProgram` laid out contiguously after the input. -/
private abbrev lptwyValsBase {n m : ℕ} (sys : F2PolySystem n m) : ℕ := 5 + sys.syntaxSize
private abbrev lptwyRBase {n m : ℕ} (sys : F2PolySystem n m) : ℕ := lptwyValsBase sys + m
private abbrev lptwyGBase {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  lptwyRBase sys + (lptwyBlock n d + 3) * m
private abbrev lptwyTblBase {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  lptwyGBase d sys + 2 ^ lptwyBlock n d
private abbrev lptwyVotesBase {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)

/-- Immutable register and input-memory frame preserved throughout `lptwyCode`. -/
private structure LptwyFrame {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) (x : Data 38) :
    Prop where
  zero_eq : x.regs LptwyReg.zero = 0
  one_eq : x.regs LptwyReg.one = 1
  n_eq : x.regs LptwyReg.nReg = n
  d_eq : x.regs LptwyReg.dReg = d
  m_eq : x.regs LptwyReg.mReg = m
  reps_eq : x.regs LptwyReg.repsReg = reps
  n1_eq : x.regs LptwyReg.n1Reg = n - lptwyBlock n d
  n2_eq : x.regs LptwyReg.n2Reg = lptwyBlock n d
  powN1_eq : x.regs LptwyReg.powN1 = 2 ^ (n - lptwyBlock n d)
  powN2_eq : x.regs LptwyReg.powN2 = 2 ^ lptwyBlock n d
  r_eq : x.regs LptwyReg.rReg = lptwyBlock n d + 3
  rm_eq : x.regs LptwyReg.rmReg = (lptwyBlock n d + 3) * m
  t_eq : x.regs LptwyReg.tReg = 2 * lptwyBlock n d + 1
  k_eq : x.regs LptwyReg.kReg = (lptwyBlock n d + 3) * d
  b_eq : x.regs LptwyReg.bReg = 2 ^ (n - lptwyBlock n d - lptwyBlock n d)
  sysBase_eq : x.regs LptwyReg.sysBase = 5
  valsBase_eq : x.regs LptwyReg.valsBase = lptwyValsBase sys
  rBase_eq : x.regs LptwyReg.rBase = lptwyRBase sys
  gBase_eq : x.regs LptwyReg.gBase = lptwyGBase d sys
  tblBase_eq : x.regs LptwyReg.tblBase = lptwyTblBase d sys
  votesBase_eq : x.regs LptwyReg.votesBase = lptwyVotesBase d sys
  sys_mem : HoldsList 5 (encodePolys sys) x.mem

private theorem LptwyFrame.of_delimit {n m d reps : ℕ} {sys : F2PolySystem n m} {x y : Data 38}
    (hx : LptwyFrame d reps sys x)
    (hregs : ∀ i : Fin 38, i.val < 21 → y.regs i = x.regs i)
    (hmem : ∀ a, a < lptwyValsBase sys → y.mem a = x.mem a) :
    LptwyFrame d reps sys y where
  zero_eq := (hregs LptwyReg.zero (by decide)).trans hx.zero_eq
  one_eq := (hregs LptwyReg.one (by decide)).trans hx.one_eq
  n_eq := (hregs LptwyReg.nReg (by decide)).trans hx.n_eq
  d_eq := (hregs LptwyReg.dReg (by decide)).trans hx.d_eq
  m_eq := (hregs LptwyReg.mReg (by decide)).trans hx.m_eq
  reps_eq := (hregs LptwyReg.repsReg (by decide)).trans hx.reps_eq
  n1_eq := (hregs LptwyReg.n1Reg (by decide)).trans hx.n1_eq
  n2_eq := (hregs LptwyReg.n2Reg (by decide)).trans hx.n2_eq
  powN1_eq := (hregs LptwyReg.powN1 (by decide)).trans hx.powN1_eq
  powN2_eq := (hregs LptwyReg.powN2 (by decide)).trans hx.powN2_eq
  r_eq := (hregs LptwyReg.rReg (by decide)).trans hx.r_eq
  rm_eq := (hregs LptwyReg.rmReg (by decide)).trans hx.rm_eq
  t_eq := (hregs LptwyReg.tReg (by decide)).trans hx.t_eq
  k_eq := (hregs LptwyReg.kReg (by decide)).trans hx.k_eq
  b_eq := (hregs LptwyReg.bReg (by decide)).trans hx.b_eq
  sysBase_eq := (hregs LptwyReg.sysBase (by decide)).trans hx.sysBase_eq
  valsBase_eq := (hregs LptwyReg.valsBase (by decide)).trans hx.valsBase_eq
  rBase_eq := (hregs LptwyReg.rBase (by decide)).trans hx.rBase_eq
  gBase_eq := (hregs LptwyReg.gBase (by decide)).trans hx.gBase_eq
  tblBase_eq := (hregs LptwyReg.tblBase (by decide)).trans hx.tblBase_eq
  votesBase_eq := (hregs LptwyReg.votesBase (by decide)).trans hx.votesBase_eq
  sys_mem := fun idx => by
    have hlt : 5 + idx.val < lptwyValsBase sys := by
      have hidx := idx.isLt
      simp only [length_encodePolys] at hidx
      unfold lptwyValsBase
      omega
    exact (hmem (5 + idx.val) hlt).trans (hx.sys_mem idx)

private theorem m_le_syntaxSize {n m : ℕ} (sys : F2PolySystem n m) : m ≤ sys.syntaxSize := by
  unfold F2PolySystem.syntaxSize
  omega

private theorem two_pow_n2_le_two_pow_n1 (n d : ℕ) :
    2 ^ lptwyBlock n d ≤ 2 ^ (n - lptwyBlock n d) := by
  have h2 := two_mul_lptwyBlock_le n d
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem votes_end_le_wordBound {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) :
    lptwyVotesBase d sys + 2 ^ (n - lptwyBlock n d) + 1 ≤ lptwyWordBound d reps sys := by
  have hm := m_le_syntaxSize sys
  have hpow := two_pow_n2_le_two_pow_n1 n d
  unfold lptwyVotesBase lptwyTblBase lptwyGBase lptwyRBase lptwyValsBase lptwyWordBound
  omega

/-- Every width fitting `lptwyWordBound d reps sys` admits `encodeLptwyInput d reps sys`. -/
theorem inputFits_encodeLptwyInput {n m d reps w : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    InputFits w (encodeLptwyInput d reps sys) := by
  have : 1 ≤ 2 ^ (n - lptwyBlock n d) := Nat.one_le_two_pow
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + 2 ^ (n - lptwyBlock n d) + (lptwyBlock n d + 3) * m +
        (lptwyBlock n d + 3) * d + 2 * n + 18 * d + reps + 64) := rfl
  have hsz : sys.syntaxSize = m + sys.totalMonomials + sys.totalLiterals := rfl
  refine ⟨hw.of_le (by simp only [length_encodeLptwyInput]; omega), fun v hv => ?_⟩
  simp only [encodeLptwyInput, List.mem_cons] at hv
  rcases hv with rfl | rfl | rfl | rfl | hmem
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · simp only [encodePolys, List.mem_flatMap, List.mem_finRange, true_and] at hmem
    obtain ⟨i, hi⟩ := hmem
    simp only [encodePoly, List.mem_cons, List.mem_flatMap] at hi
    rcases hi with rfl | ⟨mono, hmono, hv'⟩
    · have hle : (sys.polys i).monomials.length ≤ sys.totalMonomials :=
        Finset.single_le_sum (f := fun j : Fin m => (sys.polys j).monomials.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact hw.of_le (by omega)
    · simp only [encodeMono, List.mem_cons, List.mem_map] at hv'
      rcases hv' with rfl | ⟨idx, _, rfl⟩
      · have hle1 : mono.length ≤ (sys.polys i).totalLiterals :=
          List.le_sum_of_mem (List.mem_map_of_mem hmono)
        have hle2 : (sys.polys i).totalLiterals ≤ sys.totalLiterals :=
          Finset.single_le_sum (f := fun j : Fin m => (sys.polys j).totalLiterals)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact hw.of_le (by omega)
      · have hlt := idx.isLt
        exact hw.of_le (by omega)

/-! ##### Subroutine 1: `popcountCode` (Hamming weight `#(maskSet n₁ xMask)` into `lCnt`) -/

private def popcountBody : Code .standard 38 :=
  open LptwyReg in ram[
  vVal ← lLim &&& one;
  lCnt ← lCnt + vVal;
  lLim ← lLim >>> one;
  iReg ← iReg + one ]

private def popcountCode : Code .standard 38 :=
  open LptwyReg in ram[
  lCnt ← zero;
  lLim ← xReg;
  iReg ← zero;
  ⟪.loop (.lt iReg n1Reg) popcountBody⟫ ]

private theorem card_maskSet_succ (x j : ℕ) :
    #(Finset.univ.filter fun i : Fin (j + 1) => x.testBit i.val = true) =
      #(Finset.univ.filter fun i : Fin j => x.testBit i.val = true) + ((x >>> j) &&& 1) := by
  have hsplit :
      #(Finset.univ.filter fun i : Fin (j + 1) => x.testBit i.val = true) =
      ∑ i : Fin (j + 1), if x.testBit i.val = true then 1 else 0 := by
    rw [Finset.card_filter]
  have hsplit' :
      #(Finset.univ.filter fun i : Fin j => x.testBit i.val = true) =
      ∑ i : Fin j, if x.testBit i.val = true then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsplit, hsplit', Fin.sum_univ_castSucc]
  congr 1
  simp only [Fin.val_last, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  have hmod : x / 2 ^ j % 2 = 0 ∨ x / 2 ^ j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with h0 | h1
  · simp only [h0, show (0 : ℕ) ≠ 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, decide_true, ↓reduceIte]

private theorem popcountLoop_spec {w n₁ xMask : ℕ} (s0 : Data 38)
    (ho : s0.regs LptwyReg.one = 1) (hn1 : s0.regs LptwyReg.n1Reg = n₁)
    (hi0 : s0.regs LptwyReg.iReg = 0) (hc0 : s0.regs LptwyReg.lCnt = 0)
    (hl0 : s0.regs LptwyReg.lLim = xMask)
    (hfit_n1 : Fits w n₁) (hfit_x : Fits w xMask) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.iReg LptwyReg.n1Reg) popcountBody) s0 y (6 * n₁ + 2) ∧
      y.mem = s0.mem ∧
      y.regs LptwyReg.lCnt = #(maskSet n₁ xMask) ∧
      ∀ i : Fin 38, i.val < 29 → y.regs i = s0.regs i := by
  let P (j : ℕ) (s : Data 38) : Prop :=
    s.mem = s0.mem ∧
    s.regs LptwyReg.lCnt = #(Finset.univ.filter fun i : Fin j => xMask.testBit i.val = true) ∧
    s.regs LptwyReg.lLim = xMask >>> j ∧
    ∀ i : Fin 38, i.val < 29 → s.regs i = s0.regs i
  have hP0 : P (s0.regs LptwyReg.iReg) s0 := by
    rw [hi0]
    refine ⟨rfl, by rw [hc0]; simp only [Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty], by rw [hl0, Nat.shiftRight_zero], fun _ _ => rfl⟩
  obtain ⟨y, hy, ⟨hym, hyc, _, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := n₁) (T := 4) P
      (fun s ⟨_, _, _, hsregs⟩ => (hsregs LptwyReg.n1Reg (by decide)).trans hn1)
      (fun s ⟨hsm, hsc, hsl, hsregs⟩ hjlt => by
        set j := s.regs LptwyReg.iReg with hj_eq
        symm at hj_eq
        have h1 : s.regs LptwyReg.one = 1 := (hsregs LptwyReg.one (by decide)).trans ho
        have hbit_le : (xMask >>> j) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
        have hcnt_le : #(Finset.univ.filter fun i : Fin j => xMask.testBit i.val = true) ≤ j := by
          calc _ ≤ #(Finset.univ : Finset (Fin j)) := Finset.card_filter_le _ _
            _ = j := by rw [Finset.card_univ, Fintype.card_fin]
        have hfit1 : Fits w ((xMask >>> j) &&& 1) := hfit_n1.of_le (by omega)
        have hfit2 : Fits w
            (#(Finset.univ.filter fun i : Fin j => xMask.testBit i.val = true) +
              ((xMask >>> j) &&& 1)) := hfit_n1.of_le (by omega)
        have hfit3 : Fits w ((xMask >>> j) >>> 1) := by
          have hle : (xMask >>> j) >>> 1 ≤ xMask := by
            simp only [Nat.shiftRight_eq_div_pow]
            exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
          exact hfit_x.of_le hle
        have hfit4 : Fits w (j + 1) := hfit_n1.of_le (by omega)
        refine WP.exists_execWithin (w := w) (c := popcountBody) ?_
        wram_exec (disch := first | assumption | fits | omega) [popcountBody, hj_eq, h1, hsc, hsl]
        refine ⟨⟨hsm, ?_, ?_, ?_⟩, ?_⟩
        · simp only [Data.set_regs,
            Function.update_of_ne (by decide : LptwyReg.lCnt ≠ LptwyReg.iReg),
            Function.update_of_ne (by decide : LptwyReg.lCnt ≠ LptwyReg.lLim),
            Function.update_self]
          exact (card_maskSet_succ xMask j).symm
        · simp only [Data.set_regs,
            Function.update_of_ne (by decide : LptwyReg.lLim ≠ LptwyReg.iReg),
            Function.update_self, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ]
        · intro i hi
          simp only [Data.set_regs, Function.update_apply]
          split_ifs <;> first | (subst_vars; exact absurd hi (by decide)) | exact hsregs i hi
        · simp only [Data.set_regs, Function.update_self])
      (by rw [hi0]; exact Nat.zero_le _) hP0
  refine ⟨y, hy.mono (by rw [hi0]; omega), hym, ?_, hyregs⟩
  rw [hyc]
  rfl

private theorem popcountCode_spec {w n₁ xMask : ℕ} (x : Data 38)
    (hz : x.regs LptwyReg.zero = 0) (ho : x.regs LptwyReg.one = 1)
    (hn1 : x.regs LptwyReg.n1Reg = n₁) (hx : x.regs LptwyReg.xReg = xMask)
    (hfit_n1 : Fits w n₁) (hfit_x : Fits w xMask) :
    ∃ y, ExecWithin w popcountCode x y (6 * n₁ + 5) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.lCnt = #(maskSet n₁ xMask) ∧
      ∀ i : Fin 38, i.val < 29 → y.regs i = x.regs i := by
  refine WP.exists_execWithin (w := w) (c := popcountCode) ?_
  wram_exec (disch := first | assumption | fits | omega) [popcountCode, hz, hx]
  refine WP.of_spec (popcountLoop_spec _ (by simp only [Data.set_regs,
      Function.update_of_ne (by decide : LptwyReg.one ≠ LptwyReg.iReg),
      Function.update_of_ne (by decide : LptwyReg.one ≠ LptwyReg.lLim),
      Function.update_of_ne (by decide : LptwyReg.one ≠ LptwyReg.lCnt), ho])
    (by simp only [Data.set_regs,
      Function.update_of_ne (by decide : LptwyReg.n1Reg ≠ LptwyReg.iReg),
      Function.update_of_ne (by decide : LptwyReg.n1Reg ≠ LptwyReg.lLim),
      Function.update_of_ne (by decide : LptwyReg.n1Reg ≠ LptwyReg.lCnt), hn1])
    (by simp only [Data.set_regs, Function.update_self])
    (by simp only [Data.set_regs,
      Function.update_of_ne (by decide : LptwyReg.lCnt ≠ LptwyReg.iReg),
      Function.update_of_ne (by decide : LptwyReg.lCnt ≠ LptwyReg.lLim),
      Function.update_self])
    (by simp only [Data.set_regs,
      Function.update_of_ne (by decide : LptwyReg.lLim ≠ LptwyReg.iReg),
      Function.update_self])
    hfit_n1 hfit_x) ?_
  intro y ⟨hym, hyc, hyregs⟩
  refine ⟨by omega, hym, hyc, fun i hi => (hyregs i hi).trans ?_⟩
  simp only [Data.set_regs, Function.update_apply]
  split_ifs <;> first | (subst_vars; exact absurd hi (by decide)) | rfl

/-! ##### Subroutine 2: `evalSysCode` (evaluates all `m` polynomials at `(xReg, yReg)`) -/

private def evalLitBody : Code .standard 38 :=
  open LptwyReg in ram[
  vVal ← *ptr;
  ptr ← ptr + one;
  if vVal < n1Reg then [
    vVal ← xReg >>> vVal
  ] else [
    addr ← vVal - n1Reg;
    vVal ← yReg >>> addr
  ];
  vVal ← vVal &&& one;
  monoVal ← monoVal &&& vVal;
  lCnt ← lCnt + one ]

private def evalMonoBody : Code .standard 38 :=
  open LptwyReg in ram[
  lLim ← *ptr;
  ptr ← ptr + one;
  monoVal ← one;
  lCnt ← zero;
  ⟪.loop (.lt lCnt lLim) evalLitBody⟫;
  polyVal ← polyVal ^^^ monoVal;
  mCnt ← mCnt + one ]

private def evalPolyBody : Code .standard 38 :=
  open LptwyReg in ram[
  mLim ← *ptr;
  ptr ← ptr + one;
  polyVal ← zero;
  mCnt ← zero;
  ⟪.loop (.lt mCnt mLim) evalMonoBody⟫;
  addr ← valsBase + iReg;
  *addr ← polyVal;
  vVal ← polyVal ^^^ one;
  fAcc ← fAcc &&& vVal;
  iReg ← iReg + one ]

private def evalSysCode : Code .standard 38 :=
  open LptwyReg in ram[
  ptr ← sysBase;
  iReg ← zero;
  fAcc ← one;
  ⟪.loop (.lt iReg mReg) evalPolyBody⟫ ]

private theorem bit_of_splitJoin {n₁ n₂ n xMask yMask : ℕ} (hsplit : n₁ + n₂ = n)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂) (v : Fin n) :
    ((if v.val < n₁ then xMask >>> v.val else yMask >>> (v.val - n₁)) &&& 1) =
      (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
        ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩) v).toNat := by
  simp only [splitJoin]
  by_cases hlt : v.val < n₁
  · rw [ite_eq_left hlt, dite_eq_left hlt, equivFin_symm_apply, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    have hmod := Nat.mod_two_eq_zero_or_one (xMask / 2 ^ v.val)
    rcases hmod with hm | hm <;> simp [hm]
  · rw [ite_eq_right hlt, dite_eq_right hlt, equivFin_symm_apply, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    have hmod := Nat.mod_two_eq_zero_or_one (yMask / 2 ^ (v.val - n₁))
    rcases hmod with hm | hm <;> simp [hm]

private theorem fin_filter_lt_succ {m k : ℕ} (hk : k < m) :
    (Finset.univ.filter fun i : Fin m => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin m => i.val < k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem notMem_fin_filter_lt {m k : ℕ} (hk : k < m) :
    (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter fun i : Fin m => i.val < k := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem fin_filter_lt_full (m : ℕ) :
    (Finset.univ.filter fun i : Fin m => i.val < m) = Finset.univ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]

private theorem lptwy_bases_le {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) :
    lptwyValsBase sys + m ≤ lptwyRBase sys ∧
      lptwyRBase sys + (lptwyBlock n d + 3) * m ≤ lptwyGBase d sys ∧
      lptwyGBase d sys + 2 ^ lptwyBlock n d ≤ lptwyTblBase d sys ∧
      lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d) ≤ lptwyVotesBase d sys ∧
      1 ≤ 2 ^ lptwyBlock n d ∧ 1 ≤ 2 ^ (n - lptwyBlock n d) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.one_le_two_pow, Nat.one_le_two_pow⟩

private theorem lptwy_xLoop_spec {w n m d reps T : ℕ} (sys : F2PolySystem n m)
    (body : Code .standard 38) (P : ℕ → Data 38 → Prop) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hP0 : P 0 (x.set LptwyReg.xReg 0))
    (hlim : ∀ s k, P k s → s.regs LptwyReg.powN1 = 2 ^ (n - lptwyBlock n d))
    (hstep : ∀ s, P (s.regs LptwyReg.xReg) s → s.regs LptwyReg.xReg < 2 ^ (n - lptwyBlock n d) →
      ∃ y, ExecWithin w body s y T ∧ P (s.regs LptwyReg.xReg + 1) y ∧
        y.regs LptwyReg.xReg = s.regs LptwyReg.xReg + 1) :
    ∃ y, ExecWithin w
        (open LptwyReg in ram[xReg ← zero; ⟪.loop (.lt xReg powN1) body⟫]) x y
        ((T + 2) * 2 ^ (n - lptwyBlock n d) + 3) ∧ P (2 ^ (n - lptwyBlock n d)) y := by
  refine WP.exists_execWithin (w := w) ?_
  wram_exec [hframe.zero_eq]
  obtain ⟨y, hy, hPN, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (N := 2 ^ (n - lptwyBlock n d)) (T := T)
    (index := LptwyReg.xReg) (limit := LptwyReg.powN1) (body := body)
    (x := x.set LptwyReg.xReg 0) P (fun s hs => hlim s _ hs) hstep (Nat.zero_le _) hP0
  have hy' : ExecWithin w (.loop (.lt LptwyReg.xReg LptwyReg.powN1) body)
      (x.set LptwyReg.xReg 0) y ((T + 2) * 2 ^ (n - lptwyBlock n d) + 2) :=
    hy.mono (by
      simp only [Data.set_regs, Function.update_self, Nat.sub_zero]
      ring_nf
      omega)
  exact WP.of_spec ⟨y, hy', hPN⟩ fun y hPy => ⟨by omega, hPy⟩

private theorem flatToMat_idx_lt {r m : ℕ} (j : Fin r) (i : Fin m) :
    j.val * m + i.val < r * m := by
  have hj := j.isLt
  have hi := i.isLt
  calc j.val * m + i.val < j.val * m + m := by omega
    _ = (j.val + 1) * m := by ring
    _ ≤ r * m := Nat.mul_le_mul_right m hj

private theorem evalLitLoop_spec {w n₁ n₂ n xMask yMask p₀ : ℕ} (hsplit : n₁ + n₂ = n)
    (mono : List (Fin n)) (suffix : List ℕ) (x : Data 38)
    (ho : x.regs LptwyReg.one = 1) (hn1 : x.regs LptwyReg.n1Reg = n₁)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hptr : x.regs LptwyReg.ptr = p₀) (hlCnt : x.regs LptwyReg.lCnt = 0)
    (hlLim : x.regs LptwyReg.lLim = mono.length) (hmono : x.regs LptwyReg.monoVal = 1)
    (hmem : HoldsList p₀ (mono.map Fin.val ++ suffix) x.mem)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂)
    (hfit_ptr : Fits w (p₀ + mono.length)) (hfit_n : Fits w (n + 1))
    (hfit_xy : Fits w (max xMask yMask + 1)) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.lCnt LptwyReg.lLim) evalLitBody) x y
        (11 * mono.length + 2) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.ptr = p₀ + mono.length ∧
      y.regs LptwyReg.monoVal =
        (F2Poly.evalMono mono (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
          ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩))).val ∧
      ∀ i : Fin 38, i.val < 34 → i ≠ LptwyReg.ptr → y.regs i = x.regs i := by
  let zBit := splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
    ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩)
  let P (j : ℕ) (s : Data 38) : Prop :=
    s.mem = x.mem ∧ s.regs LptwyReg.ptr = p₀ + j ∧
    s.regs LptwyReg.monoVal = (if (mono.take j).all (fun v => zBit v) then 1 else 0) ∧
    ∀ i : Fin 38, i.val < 34 → i ≠ LptwyReg.ptr → s.regs i = x.regs i
  have hP0 : P (x.regs LptwyReg.lCnt) x := by
    rw [hlCnt]
    refine ⟨rfl, by rw [hptr, Nat.add_zero],
      by simp only [List.take_zero, List.all_nil, ↓reduceIte, hmono], fun _ _ _ => rfl⟩
  obtain ⟨y, hy_exec, ⟨hym, hyptr, hymono, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := mono.length) (T := 9) P
      (fun s ⟨_, _, _, hsregs⟩ => (hsregs LptwyReg.lLim (by decide) (by decide)).trans hlLim)
      (fun s ⟨hsm, hsptr, hsmono, hsregs⟩ hjlt => by
        set j := s.regs LptwyReg.lCnt with hj_eq
        symm at hj_eq
        have h1 := (hsregs LptwyReg.one (by decide) (by decide)).trans ho
        have hn1s := (hsregs LptwyReg.n1Reg (by decide) (by decide)).trans hn1
        have hxs := (hsregs LptwyReg.xReg (by decide) (by decide)).trans hx
        have hys := (hsregs LptwyReg.yReg (by decide) (by decide)).trans hy
        set v : Fin n := mono[j]
        have hv_mem : s.mem (p₀ + j) = v.val := by
          rw [hsm]
          have hget := hmem.get j (by
            simp only [List.length_append, List.length_map]
            omega)
          rwa [List.getElem_append_left (by simp only [List.length_map]; exact hjlt),
            List.getElem_map] at hget
        have hbit_eq := bit_of_splitJoin hsplit hxlt hylt v
        have hfit_p1 : Fits w (p₀ + j + 1) := hfit_ptr.of_le (by omega)
        have hfit_j1 : Fits w (j + 1) := hfit_ptr.of_le (by omega)
        have hfit_sub : Fits w (v.val - n₁) := hfit_n.of_le (by
          have := v.isLt
          omega)
        have hfit_xs : Fits w (xMask >>> v.val) := hfit_xy.of_le (by
          rw [Nat.shiftRight_eq_div_pow]
          exact (Nat.div_le_self _ _).trans ((le_max_left _ _).trans (Nat.le_succ _)))
        have hfit_ys : Fits w (yMask >>> (v.val - n₁)) := hfit_xy.of_le (by
          rw [Nat.shiftRight_eq_div_pow]
          exact (Nat.div_le_self _ _).trans ((le_max_right _ _).trans (Nat.le_succ _)))
        have hfit_bit : Fits w ((zBit v).toNat) := hfit_n.of_le (by
          cases zBit v <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
        have htake_succ : (mono.take (j + 1)).all (fun u => zBit u) =
            ((mono.take j).all (fun u => zBit u) && zBit v) := by
          rw [List.take_succ_eq_append_getElem hjlt, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true]
        have hand_eq (b1 b2 : Bool) :
            ((if b1 = true then 1 else 0) &&& b2.toNat) =
              if (b1 && b2) = true then 1 else 0 := by cases b1 <;> cases b2 <;> decide
        have hfit_and : Fits w
            ((if (mono.take j).all (fun u => zBit u) = true then 1 else 0) &&& (zBit v).toNat) :=
          hand_eq _ _ ▸ hfit_n.of_le (by split_ifs <;> omega)
        refine WP.exists_execWithin (w := w) (c := evalLitBody) ?_
        by_cases hvn : v.val < n₁
        · have hxb : (xMask >>> v.val) &&& 1 = (zBit v).toNat := by
            simpa only [hvn, ↓reduceIte] using hbit_eq
          wram_exec (disch := first | assumption | fits | omega)
            [evalLitBody, hj_eq, h1, hn1s, hxs, hys, hsptr, hsmono, hv_mem, hvn, hxb]
          refine ⟨⟨hsm, ?_, by wram_simp [htake_succ, hand_eq], fun i hi hnp => ?_⟩, by wram_simp⟩
          · wram_simp
            omega
          · simp (discharger := first | exact Nat.lt_of_lt_of_le hi <| by decide | exact hnp) only
              [set_regs_of_lt, Data.set_regs_of_ne]
            exact hsregs i hi hnp
        · have hyb : (yMask >>> (v.val - n₁)) &&& 1 = (zBit v).toNat := by
            simpa only [hvn, ↓reduceIte] using hbit_eq
          wram_exec (disch := first | assumption | fits | omega)
            [evalLitBody, hj_eq, h1, hn1s, hxs, hys, hsptr, hsmono, hv_mem, hvn, hyb]
          refine ⟨⟨hsm, ?_, by wram_simp [htake_succ, hand_eq], fun i hi hnp => ?_⟩, by wram_simp⟩
          · wram_simp
            omega
          · simp (discharger := first | exact Nat.lt_of_lt_of_le hi <| by decide | exact hnp) only
              [set_regs_of_lt, Data.set_regs_of_ne]
            exact hsregs i hi hnp)
      (by rw [hlCnt]; exact Nat.zero_le _) hP0
  refine ⟨y, hy_exec.mono (by rw [hlCnt]; omega), hym, hyptr, ?_, hyregs⟩
  rw [hymono, List.take_length]
  unfold F2Poly.evalMono
  split_ifs <;> decide

private theorem evalMonoLoop_spec {w n₁ n₂ n xMask yMask : ℕ} (hsplit : n₁ + n₂ = n)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂) (hfit_n : Fits w (n + 1))
    (hfit_xy : Fits w (max xMask yMask + 1)) :
    ∀ (ms : List (List (Fin n))) (suffix : List ℕ) (p₀ : ℕ) (acc0 : ZMod 2) (x : Data 38),
      x.regs LptwyReg.zero = 0 → x.regs LptwyReg.one = 1 → x.regs LptwyReg.n1Reg = n₁ →
      x.regs LptwyReg.xReg = xMask → x.regs LptwyReg.yReg = yMask →
      x.regs LptwyReg.ptr = p₀ → x.regs LptwyReg.polyVal = acc0.val →
      x.regs LptwyReg.mCnt + ms.length = x.regs LptwyReg.mLim →
      HoldsList p₀ (ms.flatMap encodeMono ++ suffix) x.mem →
      Fits w (p₀ + (ms.flatMap encodeMono).length) →
      Fits w (x.regs LptwyReg.mLim) →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.mCnt LptwyReg.mLim) evalMonoBody) x y
          (10 * ms.length + 11 * (ms.map List.length).sum + 2) ∧
        y.mem = x.mem ∧
        y.regs LptwyReg.ptr = p₀ + (ms.flatMap encodeMono).length ∧
        y.regs LptwyReg.polyVal =
          (acc0 + (ms.map fun m => F2Poly.evalMono m
            (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
              ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩))).sum).val ∧
        ∀ i : Fin 38, i.val < 31 → i ≠ LptwyReg.ptr → y.regs i = x.regs i
  | [], _, p₀, acc0, x, _, _, _, _, _, hptr, hacc, hm, _, _, _ => by
    have heq : x.regs LptwyReg.mCnt = x.regs LptwyReg.mLim := by
      simp only [List.length_nil, Nat.add_zero] at hm
      exact hm
    have hcond : ¬(Cond.lt LptwyReg.mCnt LptwyReg.mLim).Holds x := by
      simp only [Cond.holds_lt, heq, lt_irrefl, not_false_eq_true]
    exact ⟨x, (ExecWithin.loop_exit hcond).mono (by simp), rfl, by simpa using hptr,
      by simp only [List.map_nil, List.sum_nil, add_zero, hacc], fun _ _ _ => rfl⟩
  | mono :: rest, suffix, p₀, acc0, x, hz, ho, hn1, hx, hy, hptr, hacc, hm, hmem, hfit_p,
      hfit_lim => by
    set zBit := splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
      ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩)
    have hmlt : x.regs LptwyReg.mCnt < x.regs LptwyReg.mLim := by
      simp only [List.length_cons] at hm
      omega
    have hcond : (Cond.lt LptwyReg.mCnt LptwyReg.mLim).Holds x := hmlt
    have hmem_cons := holdsList_cons_iff.mp (by
      simpa only [List.flatMap_cons, encodeMono, List.cons_append] using hmem)
    have hmem_head : x.mem p₀ = mono.length := hmem_cons.left
    have hmem_tail : HoldsList (p₀ + 1) (mono.map Fin.val ++ (rest.flatMap encodeMono ++ suffix))
        x.mem := by simpa only [List.append_assoc] using hmem_cons.right
    have hlen_split : ((mono :: rest).flatMap encodeMono).length =
        1 + mono.length + (rest.flatMap encodeMono).length := by
      simp only [List.flatMap_cons, List.length_append, encodeMono, List.length_cons,
        List.length_map]
      omega
    have hfit_p1 : Fits w (p₀ + 1) := hfit_p.of_le (by omega)
    have hfit_pl : Fits w (p₀ + 1 + mono.length) := hfit_p.of_le (by omega)
    have hfit_m1 : Fits w (x.regs LptwyReg.mCnt + 1) := hfit_lim.of_le (by omega)
    have hfit_xor : Fits w (acc0.val ^^^ (F2Poly.evalMono mono zBit).val) :=
      zmod2_val_add_eq_xor acc0 _ ▸ hfit_n.of_le (by
        have := zmod2_val_le_one (acc0 + F2Poly.evalMono mono zBit)
        omega)
    have hbody_ex : ∃ s2, ExecWithin w evalMonoBody x s2 (11 * mono.length + 8) ∧
        s2.mem = x.mem ∧ s2.regs LptwyReg.ptr = p₀ + 1 + mono.length ∧
        s2.regs LptwyReg.polyVal = (acc0 + F2Poly.evalMono mono zBit).val ∧
        s2.regs LptwyReg.mCnt = x.regs LptwyReg.mCnt + 1 ∧
        ∀ i : Fin 38, i.val < 31 → i ≠ LptwyReg.ptr → s2.regs i = x.regs i := by
      refine WP.exists_execWithin (w := w) (c := evalMonoBody) ?_
      wram_exec (disch := first | assumption | fits | omega) [evalMonoBody, hz, ho, hptr, hmem_head]
      refine WP.of_spec (evalLitLoop_spec hsplit mono (rest.flatMap encodeMono ++ suffix) _
          (by wram_simp [ho]) (by wram_simp [hn1]) (by wram_simp [hx]) (by wram_simp [hy])
          (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
          (by simpa only [Data.set_mem] using hmem_tail) hxlt hylt hfit_pl hfit_n hfit_xy)
        fun s1 ⟨hs1m, hs1ptr, hs1mono, hs1regs⟩ => ?_
      have hs1_poly : s1.regs LptwyReg.polyVal = acc0.val :=
        (hs1regs LptwyReg.polyVal (by decide) (by decide)).trans (by wram_simp [hacc])
      have hs1_mcnt : s1.regs LptwyReg.mCnt = x.regs LptwyReg.mCnt :=
        (hs1regs LptwyReg.mCnt (by decide) (by decide)).trans (by wram_simp)
      have hs1_one : s1.regs LptwyReg.one = 1 :=
        (hs1regs LptwyReg.one (by decide) (by decide)).trans (by wram_simp [ho])
      wram_exec (disch := first | assumption | fits | omega) [hs1_poly, hs1mono, hs1_mcnt, hs1_one]
      refine ⟨hs1m, by wram_simp [hs1ptr], by wram_simp [← zmod2_val_add_eq_xor]; rfl,
        by wram_simp, fun i hi hnp => ?_⟩
      simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
      refine (hs1regs i (by omega) hnp).trans ?_
      simp (discharger := first | exact Nat.lt_of_lt_of_le hi <| by decide | exact hnp) only
        [set_regs_of_lt, Data.set_regs_of_ne]
    obtain ⟨s2, hs2_exec, hs2m, hs2ptr, hs2poly, hs2mcnt, hs2regs⟩ := hbody_ex
    have hrest_mem :
        HoldsList (p₀ + 1 + mono.length) (rest.flatMap encodeMono ++ suffix) s2.mem := by
      rw [hs2m]
      simpa only [List.length_map, Nat.add_assoc] using (holdsList_append_iff.mp hmem_tail).right
    have hm' : s2.regs LptwyReg.mCnt + rest.length = s2.regs LptwyReg.mLim := by
      rw [hs2mcnt, hs2regs LptwyReg.mLim (by decide) (by decide)]
      simp only [List.length_cons] at hm
      omega
    obtain ⟨y, hy_exec, hym, hyptr, hypoly, hyregs⟩ := evalMonoLoop_spec hsplit hxlt hylt hfit_n
      hfit_xy rest suffix (p₀ + 1 + mono.length) (acc0 + F2Poly.evalMono mono zBit) s2
      ((hs2regs LptwyReg.zero (by decide) (by decide)).trans hz)
      ((hs2regs LptwyReg.one (by decide) (by decide)).trans ho)
      ((hs2regs LptwyReg.n1Reg (by decide) (by decide)).trans hn1)
      ((hs2regs LptwyReg.xReg (by decide) (by decide)).trans hx)
      ((hs2regs LptwyReg.yReg (by decide) (by decide)).trans hy)
      hs2ptr hs2poly hm' hrest_mem (hfit_p.of_le (by omega))
      ((hs2regs LptwyReg.mLim (by decide) (by decide)).symm ▸ hfit_lim)
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, hym.trans hs2m,
      by omega, by rw [hypoly, List.map_cons, List.sum_cons, add_assoc],
      fun i hi hnp => (hyregs i hi hnp).trans (hs2regs i hi hnp)⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem evalPolyBody_spec {w n m d reps xMask yMask idx p₀ : ℕ}
    (sys : F2PolySystem n m) (curPoly : F2Poly n) (restWords : List ℕ) (allZ : ZMod 2)
    (s : Data 38)
    (hs_z : s.regs LptwyReg.zero = 0) (hs_o : s.regs LptwyReg.one = 1)
    (hs_n1 : s.regs LptwyReg.n1Reg = n - lptwyBlock n d)
    (hs_x : s.regs LptwyReg.xReg = xMask) (hs_y : s.regs LptwyReg.yReg = yMask)
    (hs_vb : s.regs LptwyReg.valsBase = lptwyValsBase sys)
    (hptr : s.regs LptwyReg.ptr = p₀) (hiReg : s.regs LptwyReg.iReg = idx)
    (hfAcc : s.regs LptwyReg.fAcc = allZ.val) (hidx_lt : idx < m)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d)
    (hmem : HoldsList p₀ (encodePoly curPoly ++ restWords) s.mem)
    (hpend : p₀ + (encodePoly curPoly).length + restWords.length = lptwyValsBase sys)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let hsplit : n - lptwyBlock n d + lptwyBlock n d = n :=
      Nat.sub_add_cancel (lptwyBlock_le n d)
    let zBit := splitJoin hsplit ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)
      ((BitString.equivFin (lptwyBlock n d)).symm ⟨yMask, hylt⟩)
    ∃ s2, ExecWithin w evalPolyBody s s2 (15 * (encodePoly curPoly).length - 2) ∧
      s2.mem = Function.update s.mem (lptwyValsBase sys + idx) (curPoly.eval zBit).val ∧
      s2.regs LptwyReg.ptr = p₀ + (encodePoly curPoly).length ∧
      s2.regs LptwyReg.iReg = idx + 1 ∧
      s2.regs LptwyReg.fAcc = (allZ * (1 + curPoly.eval zBit)).val ∧
      ∀ i : Fin 38, i.val < 27 → s2.regs i = s.regs i := by
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  set zBit := splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
    ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩)
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + 2 ^ n₁ + (n₂ + 3) * m + (n₂ + 3) * d + 2 * n + 18 * d + reps + 64) :=
    rfl
  have hm_le := m_le_syntaxSize sys
  have hpow := two_pow_n2_le_two_pow_n1 n d
  have hfit_n : Fits w (n + 1) := hw.of_le (by omega)
  have hfit_xy : Fits w (max xMask yMask + 1) := hw.of_le (by
    dsimp only [n₁, n₂] at hwb hpow
    omega)
  have hfit_wb : Fits w (lptwyValsBase sys + m) := hw.of_le (by dsimp only [lptwyValsBase]; omega)
  have hcons := holdsList_cons_iff.mp (by simpa only [encodePoly, List.cons_append] using hmem)
  have hmem_head : s.mem p₀ = curPoly.monomials.length := hcons.left
  have hlen_p :
      (encodePoly curPoly).length = 1 + (curPoly.monomials.flatMap encodeMono).length := by
    simp only [encodePoly, List.length_cons]
    omega
  have hlen_p2 := length_encodePoly curPoly
  have hfit_p1 : Fits w (p₀ + 1) := hfit_wb.of_le (by omega)
  have hfit_pm : Fits w (p₀ + 1 + (curPoly.monomials.flatMap encodeMono).length) :=
    hfit_wb.of_le (by omega)
  have hfit_mlim : Fits w curPoly.monomials.length := hfit_wb.of_le (by omega)
  have hfit_addr : Fits w (lptwyValsBase sys + idx) := hfit_wb.of_le (by omega)
  have hfit_i1 : Fits w (idx + 1) := hfit_wb.of_le (by omega)
  have hfit_flip : Fits w ((curPoly.eval zBit).val ^^^ 1) := by
    rw [← show (1 : ZMod 2).val = 1 from rfl, ← zmod2_val_add_eq_xor]
    exact hfit_n.of_le (by have := zmod2_val_le_one (curPoly.eval zBit + 1); omega)
  have hfit_and : Fits w (allZ.val &&& ((curPoly.eval zBit).val ^^^ 1)) := by
    rw [← show (1 : ZMod 2).val = 1 from rfl, ← zmod2_val_add_eq_xor, ← zmod2_val_mul_eq_and]
    exact hfit_n.of_le (by have := zmod2_val_le_one (allZ * (curPoly.eval zBit + 1)); omega)
  refine WP.exists_execWithin (w := w) (c := evalPolyBody) ?_
  wram_exec (disch := first | assumption | fits | omega)
    [evalPolyBody, hs_z, hs_o, hptr, hmem_head]
  refine WP.of_spec (evalMonoLoop_spec hsplit hxlt hylt hfit_n hfit_xy curPoly.monomials
      restWords (p₀ + 1) 0 _ (by wram_simp [hs_z]) (by wram_simp [hs_o]) (by wram_simp [hs_n1])
      (by wram_simp [hs_x]) (by wram_simp [hs_y]) (by wram_simp) (by wram_simp; rfl) (by wram_simp)
      (by simpa only [Data.set_mem] using hcons.right) hfit_pm (by wram_simp [hfit_mlim]))
    fun s1 ⟨hs1m, hs1ptr, hs1poly, hs1regs⟩ => ?_
  have hs1_vb : s1.regs LptwyReg.valsBase = lptwyValsBase sys :=
    (hs1regs LptwyReg.valsBase (by decide) (by decide)).trans (by wram_simp [hs_vb])
  have hs1_i : s1.regs LptwyReg.iReg = idx :=
    (hs1regs LptwyReg.iReg (by decide) (by decide)).trans (by wram_simp [hiReg])
  have hs1_one : s1.regs LptwyReg.one = 1 :=
    (hs1regs LptwyReg.one (by decide) (by decide)).trans (by wram_simp [hs_o])
  have hs1_f : s1.regs LptwyReg.fAcc = allZ.val :=
    (hs1regs LptwyReg.fAcc (by decide) (by decide)).trans (by wram_simp [hfAcc])
  have hs1_poly' : s1.regs LptwyReg.polyVal = (curPoly.eval zBit).val := by
    simpa only [zero_add, F2Poly.eval] using hs1poly
  wram_exec (disch := first | assumption | fits | omega) [hs1_vb, hs1_i, hs1_one, hs1_f, hs1_poly']
  refine ⟨by dsimp only [F2Poly.totalLiterals] at hlen_p2; omega,
    by
      simp only [Data.set_mem, Data.write_mem, hs1m]
      rfl,
    by
      wram_simp [hs1ptr]
      omega,
    by wram_simp, ?_, fun i hi => ?_⟩
  · wram_simp
    rw [← show (1 : ZMod 2).val = 1 from rfl, ← zmod2_val_add_eq_xor, ← zmod2_val_mul_eq_and,
      add_comm (curPoly.eval zBit) 1]
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
      [Data.write_regs, set_regs_of_lt]
    refine (hs1regs i (by omega) (fun heq => absurd (heq ▸ hi) (by decide))).trans ?_
    simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]

private theorem evalSysLoop_spec {w n m d reps xMask yMask : ℕ}
    (sys : F2PolySystem n m) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let hsplit : n - lptwyBlock n d + lptwyBlock n d = n :=
      Nat.sub_add_cancel (lptwyBlock_le n d)
    let zBit := splitJoin hsplit ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)
      ((BitString.equivFin (lptwyBlock n d)).symm ⟨yMask, hylt⟩)
    let suf (idx : ℕ) := ((List.finRange m).drop idx).flatMap fun j => encodePoly (sys.polys j)
    ∀ (rem idx p₀ : ℕ) (allZ : ZMod 2) (s : Data 38),
      idx + rem = m → s.regs LptwyReg.ptr = p₀ → s.regs LptwyReg.iReg = idx →
      s.regs LptwyReg.fAcc = allZ.val →
      (∀ i : Fin 38, i.val < 27 → s.regs i = x.regs i) →
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a) →
      (∀ j : Fin m, j.val < idx →
        s.mem (lptwyValsBase sys + j.val) = ((sys.polys j).eval zBit).val) →
      HoldsList p₀ (suf idx) s.mem → p₀ + (suf idx).length = lptwyValsBase sys →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.iReg LptwyReg.mReg) evalPolyBody) s y
          (15 * (suf idx).length + 2) ∧
        (∀ j : Fin m, y.mem (lptwyValsBase sys + j.val) = ((sys.polys j).eval zBit).val) ∧
        y.regs LptwyReg.fAcc =
          (allZ * ∏ j ∈ Finset.univ.filter (fun j : Fin m => idx ≤ j.val),
            (1 + (sys.polys j).eval zBit)).val ∧
        (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
        ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i := by
  intro hsplit zBit suf rem
  induction rem with
  | zero =>
    intro idx p₀ allZ s hidx _ hiReg hfAcc hsregs hsmout hsmvals _ _
    have him : idx = m := by omega
    have hcond : ¬(Cond.lt LptwyReg.iReg LptwyReg.mReg).Holds s := by
      simp only [Cond.holds_lt, hiReg, him, (hsregs LptwyReg.mReg (by decide)).trans hframe.m_eq,
        lt_irrefl, not_false_eq_true]
    have hempty : (Finset.univ.filter fun j : Fin m => idx ≤ j.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ => by
        have := j.isLt
        omega
    exact ⟨s, (ExecWithin.loop_exit hcond).mono (by omega),
      fun j => hsmvals j (by
        have := j.isLt
        omega),
      by rw [hempty, Finset.prod_empty, mul_one, hfAcc], hsmout, hsregs⟩
  | succ rem ih =>
    intro idx p₀ allZ s hidx hptr hiReg hfAcc hsregs hsmout hsmvals hmem_drop hpend
    have hidx_lt : idx < m := by omega
    have hcond : (Cond.lt LptwyReg.iReg LptwyReg.mReg).Holds s := by
      simp only [Cond.holds_lt, hiReg, (hsregs LptwyReg.mReg (by decide)).trans hframe.m_eq]
      exact hidx_lt
    have hsuf : suf idx = encodePoly (sys.polys ⟨idx, hidx_lt⟩) ++ suf (idx + 1) := by
      dsimp only [suf]
      rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hidx_lt),
        List.flatMap_cons]
      simp only [List.getElem_finRange, Fin.cast_mk]
    have hlen_split : (suf idx).length =
        (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length + (suf (idx + 1)).length := by
      rw [hsuf, List.length_append]
    obtain ⟨s2, hs2_exec, hs2m, hs2ptr, hs2i, hs2f, hs2regs⟩ :=
      evalPolyBody_spec (d := d) (reps := reps) sys (sys.polys ⟨idx, hidx_lt⟩) (suf (idx + 1))
        allZ s ((hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq)
        ((hsregs LptwyReg.one (by decide)).trans hframe.one_eq)
        ((hsregs LptwyReg.n1Reg (by decide)).trans hframe.n1_eq)
        ((hsregs LptwyReg.xReg (by decide)).trans hx)
        ((hsregs LptwyReg.yReg (by decide)).trans hy)
        ((hsregs LptwyReg.valsBase (by decide)).trans hframe.valsBase_eq)
        hptr hiReg hfAcc hidx_lt hxlt hylt (hsuf ▸ hmem_drop) (by omega) hw
    obtain ⟨y, hy_exec, hyvals, hyf, hyout, hyregs⟩ := ih (idx + 1)
      (p₀ + (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length)
      (allZ * (1 + (sys.polys ⟨idx, hidx_lt⟩).eval zBit)) s2 (by omega) hs2ptr hs2i hs2f
      (fun i hi => (hs2regs i hi).trans (hsregs i hi))
      (fun a ha => by
        rw [hs2m, Function.update_of_ne (by omega)]
        exact hsmout a ha)
      (fun j hj => by
        rw [hs2m]
        by_cases hji : j.val = idx
        · have hjeq : j = ⟨idx, hidx_lt⟩ := Fin.ext hji
          subst hjeq
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne (by omega) _ _).trans (hsmvals j (by omega)))
      (fun j => by
        rw [hlen_split] at hpend
        have hjlt : j.val < (suf (idx + 1)).length := j.isLt
        change s2.mem (p₀ + (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length + j.val) = _
        rw [hs2m, Function.update_of_ne (by omega)]
        exact (holdsList_append_iff.mp (hsuf ▸ hmem_drop)).right j)
      (by omega)
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, hyvals, ?_, hyout, hyregs⟩
    · have hpos : 1 ≤ (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length := by
        simp only [encodePoly, List.length_cons]
        omega
      omega
    · rw [hyf, mul_assoc]
      congr 2
      have hnotmem : (⟨idx, hidx_lt⟩ : Fin m) ∉
          Finset.univ.filter fun j : Fin m => idx + 1 ≤ j.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [show (Finset.univ.filter fun j : Fin m => idx ≤ j.val) =
            insert ⟨idx, hidx_lt⟩ (Finset.univ.filter fun j : Fin m => idx + 1 ≤ j.val) by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega,
        Finset.prod_insert hnotmem]

private theorem evalSysCode_spec {w n m d reps xMask yMask : ℕ}
    (sys : F2PolySystem n m) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let hsplit : n - lptwyBlock n d + lptwyBlock n d = n :=
      Nat.sub_add_cancel (lptwyBlock_le n d)
    let zBit := splitJoin hsplit ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)
      ((BitString.equivFin (lptwyBlock n d)).symm ⟨yMask, hylt⟩)
    ∃ y, ExecWithin w evalSysCode x y (15 * sys.syntaxSize + 5) ∧
      (∀ i : Fin m, y.mem (lptwyValsBase sys + i.val) = ((sys.polys i).eval zBit).val) ∧
      y.regs LptwyReg.fAcc = (sys.solutionIndicator zBit).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i := by
  refine WP.exists_execWithin (w := w) (c := evalSysCode) ?_
  wram_exec (disch := first | assumption | fits | omega)
    [evalSysCode, hframe.sysBase_eq, hframe.zero_eq, hframe.one_eq]
  refine WP.of_spec (evalSysLoop_spec sys x hframe hx hy hxlt hylt hw m 0 5 1 _ (by omega)
      (by wram_simp) (by wram_simp) (by wram_simp; rfl)
      (fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt])
      (fun _ _ => rfl) (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (by
        dsimp only
        rw [List.drop_zero]
        exact hframe.sys_mem)
      (by
        dsimp only
        rw [List.drop_zero]
        exact congrArg (5 + ·) (length_encodePolys sys)))
    fun y ⟨hyvals, hyf, hyout, hyregs⟩ =>
      ⟨by
        dsimp only
        rw [List.drop_zero,
          show ((List.finRange m).flatMap fun j => encodePoly (sys.polys j)).length =
            sys.syntaxSize from length_encodePolys sys],
        hyvals, ?_, hyout, hyregs⟩
  rw [hyf, Finset.filter_eq_self.mpr fun j _ => Nat.zero_le j.val, one_mul]
  rfl

/-! ##### Subroutine 3: `evalFRCode` (evaluates `F_R` from `rBase` and `valsBase` into `fAcc`) -/

private def evalFRColBody : Code .standard 38 :=
  open LptwyReg in ram[
  addr ← ptr + lCnt;
  vVal ← *addr;
  addr ← valsBase + lCnt;
  lLim ← *addr;
  vVal ← vVal &&& lLim;
  polyVal ← polyVal ^^^ vVal;
  lCnt ← lCnt + one ]

private def evalFRRowBody : Code .standard 38 :=
  open LptwyReg in ram[
  polyVal ← zero;
  lCnt ← zero;
  ⟪.loop (.lt lCnt mReg) evalFRColBody⟫;
  polyVal ← polyVal ^^^ one;
  fAcc ← fAcc &&& polyVal;
  ptr ← ptr + mReg;
  iReg ← iReg + one ]

private def evalFRCode : Code .standard 38 :=
  open LptwyReg in ram[
  fAcc ← one;
  ptr ← rBase;
  iReg ← zero;
  ⟪.loop (.lt iReg rReg) evalFRRowBody⟫ ]

private theorem evalFRColLoop_spec {w m p₀ vBase : ℕ}
    (row : Fin m → ZMod 2) (vals : Fin m → ZMod 2) (x : Data 38)
    (ho : x.regs LptwyReg.one = 1) (hm : x.regs LptwyReg.mReg = m)
    (hvb : x.regs LptwyReg.valsBase = vBase) (hptr : x.regs LptwyReg.ptr = p₀)
    (hpoly : x.regs LptwyReg.polyVal = 0) (hlCnt : x.regs LptwyReg.lCnt = 0)
    (hrow : ∀ i : Fin m, x.mem (p₀ + i.val) = (row i).val)
    (hvals : ∀ i : Fin m, x.mem (vBase + i.val) = (vals i).val)
    (hfit_p : Fits w (p₀ + m)) (hfit_v : Fits w (vBase + m)) (hfit_2 : Fits w 2) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.lCnt LptwyReg.mReg) evalFRColBody) x y (9 * m + 2) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.polyVal = (∑ i : Fin m, row i * vals i).val ∧
      ∀ i : Fin 38, i.val < 32 → y.regs i = x.regs i := by
  let partDot (k : ℕ) : ZMod 2 :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), row i * vals i
  let P (k : ℕ) (s : Data 38) : Prop :=
    s.mem = x.mem ∧ s.regs LptwyReg.polyVal = (partDot k).val ∧
    ∀ i : Fin 38, i.val < 32 → s.regs i = x.regs i
  have hP0 : P (x.regs LptwyReg.lCnt) x := by
    rw [hlCnt]
    refine ⟨rfl, by rw [hpoly]; simp only [partDot, Nat.not_lt_zero, Finset.filter_false,
      Finset.sum_empty, ZMod.val_zero], fun _ _ => rfl⟩
  obtain ⟨y, hy_exec, ⟨hym, hypoly, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := m) (T := 7) P
      (fun s ⟨_, _, hsregs⟩ => (hsregs LptwyReg.mReg (by decide)).trans hm)
      (fun s ⟨hsm, hspoly, hsregs⟩ hklt => by
        set k := s.regs LptwyReg.lCnt with hk_eq
        symm at hk_eq
        have h1 := (hsregs LptwyReg.one (by decide)).trans ho
        have hvb' := (hsregs LptwyReg.valsBase (by decide)).trans hvb
        have hptr' := (hsregs LptwyReg.ptr (by decide)).trans hptr
        have hrk : s.mem (p₀ + k) = (row ⟨k, hklt⟩).val := hsm ▸ hrow ⟨k, hklt⟩
        have hvk : s.mem (vBase + k) = (vals ⟨k, hklt⟩).val := hsm ▸ hvals ⟨k, hklt⟩
        have hfit_pk : Fits w (p₀ + k) := hfit_p.of_le (by omega)
        have hfit_vk : Fits w (vBase + k) := hfit_v.of_le (by omega)
        have hfit_k1 : Fits w (k + 1) := hfit_p.of_le (by omega)
        have hfit_and : Fits w ((row ⟨k, hklt⟩).val &&& (vals ⟨k, hklt⟩).val) :=
          zmod2_val_mul_eq_and _ _ ▸ hfit_2.of_le (by
            have := zmod2_val_le_one (row ⟨k, hklt⟩ * vals ⟨k, hklt⟩)
            omega)
        have hfit_xor : Fits w
            ((partDot k).val ^^^ ((row ⟨k, hklt⟩).val &&& (vals ⟨k, hklt⟩).val)) := by
          rw [← zmod2_val_mul_eq_and, ← zmod2_val_add_eq_xor]
          exact hfit_2.of_le (by
            have := zmod2_val_le_one (partDot k + row ⟨k, hklt⟩ * vals ⟨k, hklt⟩)
            omega)
        refine WP.exists_execWithin (w := w) (c := evalFRColBody) ?_
        wram_exec (disch := first | assumption | fits | omega)
          [evalFRColBody, hk_eq, h1, hvb', hptr', hspoly, hrk, hvk]
        refine ⟨⟨hsm, ?_, fun i hi => ?_⟩, by wram_simp⟩
        · wram_simp
          rw [← zmod2_val_mul_eq_and, ← zmod2_val_add_eq_xor]
          dsimp only [partDot]
          rw [fin_filter_lt_succ hklt, Finset.sum_insert (notMem_fin_filter_lt hklt), add_comm]
        · simp only [Data.set_regs, Function.update_apply]
          split_ifs <;> first | (subst_vars; exact absurd hi (by decide)) | exact hsregs i hi)
      (by rw [hlCnt]; exact Nat.zero_le _) hP0
  refine ⟨y, hy_exec.mono (by rw [hlCnt]; omega), hym, ?_, hyregs⟩
  simpa only [partDot, fin_filter_lt_full] using hypoly

private theorem evalFRRowBody_spec {w m p₀ vBase k : ℕ}
    (row : Fin m → ZMod 2) (vals : Fin m → ZMod 2) (acc : ZMod 2) (s : Data 38)
    (hsz : s.regs LptwyReg.zero = 0) (hso : s.regs LptwyReg.one = 1)
    (hsmr : s.regs LptwyReg.mReg = m) (hsvb : s.regs LptwyReg.valsBase = vBase)
    (hsptr : s.regs LptwyReg.ptr = p₀) (hsf : s.regs LptwyReg.fAcc = acc.val)
    (hsi : s.regs LptwyReg.iReg = k)
    (hrow : ∀ i : Fin m, s.mem (p₀ + i.val) = (row i).val)
    (hvals : ∀ i : Fin m, s.mem (vBase + i.val) = (vals i).val)
    (hfit_p : Fits w (p₀ + m)) (hfit_v : Fits w (vBase + m))
    (hfit_2 : Fits w 2) (hfit_k1 : Fits w (k + 1)) :
    ∃ s2, ExecWithin w evalFRRowBody s s2 (9 * m + 8) ∧
      s2.mem = s.mem ∧
      s2.regs LptwyReg.ptr = p₀ + m ∧
      s2.regs LptwyReg.iReg = k + 1 ∧
      s2.regs LptwyReg.fAcc = (acc * (1 + ∑ i : Fin m, row i * vals i)).val ∧
      ∀ i : Fin 38, i.val < 27 → s2.regs i = s.regs i := by
  have hfit_flip : Fits w ((∑ i : Fin m, row i * vals i).val ^^^ 1) := by
    rw [← show (1 : ZMod 2).val = 1 from rfl, ← zmod2_val_add_eq_xor]
    exact hfit_2.of_le (by
      have := zmod2_val_le_one ((∑ i : Fin m, row i * vals i) + 1)
      omega)
  have hfit_and : Fits w (acc.val &&& ((∑ i : Fin m, row i * vals i).val ^^^ 1)) := by
    rw [← show (1 : ZMod 2).val = 1 from rfl, ← zmod2_val_add_eq_xor, ← zmod2_val_mul_eq_and]
    exact hfit_2.of_le (by
      have := zmod2_val_le_one (acc * ((∑ i : Fin m, row i * vals i) + 1))
      omega)
  refine WP.exists_execWithin (w := w) (c := evalFRRowBody) ?_
  wram_exec (disch := first | assumption | fits | omega) [evalFRRowBody, hsz]
  refine WP.of_spec (evalFRColLoop_spec row vals _ (by wram_simp [hso]) (by wram_simp [hsmr])
      (by wram_simp [hsvb]) (by wram_simp [hsptr]) (by wram_simp) (by wram_simp)
      (fun i => hrow i) (fun i => hvals i) hfit_p hfit_v hfit_2)
    fun s1 ⟨hs1m, hs1poly, hs1regs⟩ => ?_
  have hs1_o : s1.regs LptwyReg.one = 1 :=
    (hs1regs LptwyReg.one (by decide)).trans (by wram_simp [hso])
  have hs1_f : s1.regs LptwyReg.fAcc = acc.val :=
    (hs1regs LptwyReg.fAcc (by decide)).trans (by wram_simp [hsf])
  have hs1_ptr : s1.regs LptwyReg.ptr = p₀ :=
    (hs1regs LptwyReg.ptr (by decide)).trans (by wram_simp [hsptr])
  have hs1_m : s1.regs LptwyReg.mReg = m :=
    (hs1regs LptwyReg.mReg (by decide)).trans (by wram_simp [hsmr])
  have hs1_i : s1.regs LptwyReg.iReg = k :=
    (hs1regs LptwyReg.iReg (by decide)).trans (by wram_simp [hsi])
  wram_exec (disch := first | assumption | fits | omega)
    [hs1poly, hs1_o, hs1_f, hs1_ptr, hs1_m, hs1_i]
  refine ⟨hs1m, by wram_simp, by wram_simp, ?_, fun i hi => ?_⟩
  · wram_simp
    rw [← show (1 : ZMod 2).val = 1 from rfl, ← zmod2_val_add_eq_xor, ← zmod2_val_mul_eq_and,
      add_comm _ (1 : ZMod 2)]
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
    refine (hs1regs i (by omega)).trans ?_
    simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]

private theorem evalFRCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (R : Matrix (Fin (lptwyBlock n d + 3)) (Fin m) (ZMod 2)) (vals : Fin m → ZMod 2)
    (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      x.mem (lptwyRBase sys + j.val * m + i.val) = (R j i).val)
    (hvals : ∀ i : Fin m, x.mem (lptwyValsBase sys + i.val) = (vals i).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w evalFRCode x y
        (9 * ((lptwyBlock n d + 3) * m) + 10 * (lptwyBlock n d + 3) + 5) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.fAcc =
        (∏ j : Fin (lptwyBlock n d + 3), (1 + ∑ i : Fin m, R j i * vals i)).val ∧
      ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i := by
  let r := lptwyBlock n d + 3
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have hfit_end : Fits w (lptwyRBase sys + r * m) := hw.of_le (by dsimp only [r]; omega)
  have hfit_v : Fits w (lptwyValsBase sys + m) := hw.of_le (by omega)
  have hfit_2 : Fits w 2 := hw.of_le (by unfold lptwyWordBound; omega)
  have hfit_r : Fits w r := hw.of_le (by
    have := lptwyBlock_le n d
    dsimp only [r]
    unfold lptwyWordBound
    omega)
  let partProd (k : ℕ) : ZMod 2 :=
    ∏ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), (1 + ∑ i : Fin m, R j i * vals i)
  let P (k : ℕ) (s : Data 38) : Prop :=
    s.mem = x.mem ∧ s.regs LptwyReg.ptr = lptwyRBase sys + k * m ∧
    s.regs LptwyReg.fAcc = (partProd k).val ∧
    ∀ i : Fin 38, i.val < 27 → s.regs i = x.regs i
  refine WP.exists_execWithin (w := w) (c := evalFRCode) ?_
  wram_exec (disch := first | assumption | fits | omega)
    [evalFRCode, hframe.one_eq, hframe.rBase_eq, hframe.zero_eq]
  obtain ⟨y, hy, ⟨hym, _, hyf, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := r) (T := 9 * m + 8)
      (index := LptwyReg.iReg) (limit := LptwyReg.rReg) (body := evalFRRowBody)
      (x := ((x.set LptwyReg.fAcc 1).set LptwyReg.ptr (lptwyRBase sys)).set LptwyReg.iReg 0) P
      (fun s ⟨_, _, _, hsregs⟩ => (hsregs LptwyReg.rReg (by decide)).trans hframe.r_eq)
      (fun s ⟨hsm, hsptr, hsf, hsregs⟩ hklt => by
        set k := s.regs LptwyReg.iReg with hk_eq
        symm at hk_eq
        have hfit_pk : Fits w (lptwyRBase sys + k * m + m) := hfit_end.of_le (by
          have := Nat.mul_le_mul_right m (show k + 1 ≤ r by omega)
          linarith)
        obtain ⟨s2, hs2_exec, hs2m, hs2ptr, hs2i, hs2f, hs2regs⟩ :=
          evalFRRowBody_spec (R ⟨k, hklt⟩) vals (partProd k) s
            ((hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq)
            ((hsregs LptwyReg.one (by decide)).trans hframe.one_eq)
            ((hsregs LptwyReg.mReg (by decide)).trans hframe.m_eq)
            ((hsregs LptwyReg.valsBase (by decide)).trans hframe.valsBase_eq)
            hsptr hsf hk_eq
            (fun i => by
              rw [hsm]
              simpa only [Nat.add_assoc] using hR ⟨k, hklt⟩ i)
            (fun i => hsm ▸ hvals i) hfit_pk hfit_v hfit_2 (hfit_r.of_le (by omega))
        refine ⟨s2, hs2_exec,
          ⟨hs2m.trans hsm, ?_, ?_, fun i hi => (hs2regs i hi).trans (hsregs i hi)⟩, hs2i⟩
        · rw [hs2ptr]
          ring
        · rw [hs2f]
          dsimp only [partProd]
          rw [fin_filter_lt_succ hklt, Finset.prod_insert (notMem_fin_filter_lt hklt), mul_comm])
      (Nat.zero_le _)
      ⟨rfl, by
        wram_simp
        omega, by
        wram_simp
        simp only [partProd, Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty]
        rfl, fun i hi => by
          simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩
  have hy' : ExecWithin w (.loop (.lt LptwyReg.iReg LptwyReg.rReg) evalFRRowBody)
      (((x.set LptwyReg.fAcc 1).set LptwyReg.ptr (lptwyRBase sys)).set LptwyReg.iReg 0) y
      (r * (9 * m + 8 + 2) + 2) :=
    hy.mono (by simp only [Data.set_regs, Function.update_self, Nat.sub_zero]; exact le_rfl)
  refine WP.of_spec (P := fun y => y.mem = x.mem ∧ y.regs LptwyReg.fAcc = (partProd r).val ∧
      ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i)
    ⟨y, hy', hym, hyf, hyregs⟩ fun y ⟨hym, hyf, hyregs⟩ =>
    ⟨by dsimp only [r]; linarith, hym, by simpa only [partProd, fin_filter_lt_full] using hyf,
      hyregs⟩

/-! ##### Subroutines 4–8: `zeroVotesCode`, `maskLowDegCode`, `accVotesCode`, `fillTblCode`,
`verifyScanCode` -/

private def zeroVotesCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) ram[
    addr ← votesBase + xReg;
    *addr ← zero;
    xReg ← xReg + one ]⟫ ]

private def maskLowDegCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) ram[
    ⟪popcountCode⟫;
    if kReg < lCnt then [
      addr ← tblBase + xReg;
      *addr ← zero
    ] else [
      addr ← addr
    ];
    xReg ← xReg + one ]⟫ ]

private def accVotesCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) ram[
    addr ← tblBase + xReg;
    vVal ← *addr;
    addr ← votesBase + xReg;
    lLim ← *addr;
    lLim ← lLim + vVal;
    *addr ← lLim;
    xReg ← xReg + one ]⟫ ]

private def fillTblYBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪evalSysCode⟫;
  ⟪evalFRCode⟫;
  addr ← gBase + yReg;
  vVal ← *addr;
  fAcc ← fAcc &&& vVal;
  sAcc ← sAcc ^^^ fAcc;
  yReg ← yReg + one ]

private def fillTblXBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪popcountCode⟫;
  if kReg < lCnt then [
    addr ← tblBase + xReg;
    *addr ← zero
  ] else [
    sAcc ← zero;
    yReg ← zero;
    ⟪.loop (.lt yReg powN2) fillTblYBody⟫;
    addr ← tblBase + xReg;
    *addr ← sAcc
  ];
  xReg ← xReg + one ]

private def fillTblCode : Code .standard 38 :=
  open LptwyReg in ram[
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) fillTblXBody⟫ ]

private def verifyYBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪evalSysCode⟫;
  sAcc ← sAcc ||| fAcc;
  yReg ← yReg + one ]

private def verifyXBody : Code .standard 38 :=
  open LptwyReg in ram[
  if sAcc = zero then [
    addr ← votesBase + xReg;
    vVal ← *addr;
    if n2Reg < vVal then [
      if copyIdx < bReg then [
        copyIdx ← copyIdx + one;
        yReg ← zero;
        ⟪.loop (.lt yReg powN2) verifyYBody⟫
      ] else [
        addr ← addr
      ]
    ] else [
      addr ← addr
    ]
  ] else [
    addr ← addr
  ];
  xReg ← xReg + one ]

private def verifyScanCode : Code .standard 38 :=
  open LptwyReg in ram[
  sAcc ← zero;
  copyIdx ← zero;
  xReg ← zero;
  ⟪.loop (.lt xReg powN1) verifyXBody⟫ ]

private theorem zeroVotesCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w zeroVotesCode x y (5 * 2 ^ (n - lptwyBlock n d) + 3) ∧
      (∀ idx < 2 ^ (n - lptwyBlock n d), y.mem (lptwyVotesBase d sys + idx) = 0) ∧
      (∀ a, ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + 2 ^ (n - lptwyBlock n d)) →
        y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i := by
  have hwend := votes_end_le_wordBound d reps sys
  let N := 2 ^ (n - lptwyBlock n d)
  let P (k : ℕ) (s : Data 38) : Prop :=
    (∀ idx < k, s.mem (lptwyVotesBase d sys + idx) = 0) ∧
    (∀ a, ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + k) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i
  exact lptwy_xLoop_spec (T := 3) sys _ P x hframe
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]⟩
    (fun s _ ⟨_, _, hr⟩ => (hr LptwyReg.powN1 (by decide)).trans hframe.powN1_eq)
    (fun s ⟨hzero, hout, hsregs⟩ hklt => by
      set k := s.regs LptwyReg.xReg with hk_eq
      symm at hk_eq
      have hsz := (hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq
      have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
      have hsv := (hsregs LptwyReg.votesBase (by decide)).trans hframe.votesBase_eq
      have hfit_a : Fits w (lptwyVotesBase d sys + k) := hw.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hw.of_le (by omega)
      refine WP.exists_execWithin (w := w) ?_
      wram_exec (disch := first | assumption | fits | omega) [hk_eq, hsz, hso, hsv]
      refine ⟨⟨fun idx hidx => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
      · simp only [Data.set_mem, Data.write_mem]
        by_cases heq : idx = k
        · subst heq
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]
          exact hzero idx (by omega)
      · simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (by omega : a ≠ lptwyVotesBase d sys + k)]
        exact hout a (by omega)
      · simp only [Data.set_regs, Data.write_regs, Function.update_apply]
        split_ifs <;> first | (subst_vars; exact absurd hi (by decide)) | exact hsregs i hi)

private theorem maskLowDegCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d))) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (htbl : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyTblBase d sys + idx) = (t[idx]).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w maskLowDegCode x y
        ((6 * (n - lptwyBlock n d) + 14) * 2 ^ (n - lptwyBlock n d) + 3) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
        y.mem (lptwyTblBase d sys + idx) =
          ((maskLowDeg (n - lptwyBlock n d) ((lptwyBlock n d + 3) * d) t)[idx]).val) ∧
      (∀ a, ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)) →
        y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i := by
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let n₁ := n - lptwyBlock n d
  let K := (lptwyBlock n d + 3) * d
  let N := 2 ^ n₁
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + N + (lptwyBlock n d + 3) * m + K + 2 * n + 18 * d + reps + 64) := rfl
  have hfit_n1 : Fits w n₁ := hw.of_le (by dsimp only [n₁, N] at hwb ⊢; rw [hwb]; omega)
  let P (k : ℕ) (s : Data 38) : Prop :=
    (∀ (idx : ℕ) (hidx : idx < N),
      s.mem (lptwyTblBase d sys + idx) =
        if idx < k then ((maskLowDeg n₁ K t)[idx]).val else (t[idx]).val) ∧
    (∀ a, ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + N) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i
  obtain ⟨y, hy, hym, hyout, hyregs⟩ := lptwy_xLoop_spec (T := 6 * n₁ + 12) sys
    (open LptwyReg in ram[
      ⟪popcountCode⟫;
      if kReg < lCnt then [
        addr ← tblBase + xReg;
        *addr ← zero
      ] else [
        addr ← addr
      ];
      xReg ← xReg + one ])
    P x hframe
    ⟨fun idx hidx => by simp only [Data.set_mem, Nat.not_lt_zero, ↓reduceIte, htbl idx hidx],
      fun _ _ => rfl, fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]⟩
    (fun s _ ⟨_, _, hr⟩ => (hr LptwyReg.powN1 (by decide)).trans hframe.powN1_eq)
    (fun s ⟨hsm, hsout, hsregs⟩ hklt => by
      set k := s.regs LptwyReg.xReg with hk_eq
      symm at hk_eq
      have hsz := (hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq
      have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
      have hsn1 := (hsregs LptwyReg.n1Reg (by decide)).trans hframe.n1_eq
      have hsk := (hsregs LptwyReg.kReg (by decide)).trans hframe.k_eq
      have hst := (hsregs LptwyReg.tblBase (by decide)).trans hframe.tblBase_eq
      have hfit_k : Fits w k := hw.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hw.of_le (by omega)
      have hfit_a : Fits w (lptwyTblBase d sys + k) := hw.of_le (by omega)
      refine WP.exists_execWithin (w := w) ?_
      apply WP.seq
      refine WP.of_spec (popcountCode_spec s hsz hso hsn1 hk_eq hfit_n1 hfit_k)
        fun s1 ⟨hs1m, hs1c, hs1regs⟩ => ?_
      have hs1_z := (hs1regs LptwyReg.zero (by decide)).trans hsz
      have hs1_o := (hs1regs LptwyReg.one (by decide)).trans hso
      have hs1_k := (hs1regs LptwyReg.kReg (by decide)).trans hsk
      have hs1_t := (hs1regs LptwyReg.tblBase (by decide)).trans hst
      have hs1_x := (hs1regs LptwyReg.xReg (by decide)).trans hk_eq
      by_cases hgt : K < #(maskSet n₁ k)
      · wram_exec (disch := first | assumption | fits | omega)
          [hs1c, hs1_k, hs1_t, hs1_x, hs1_z, hs1_o, hgt]
        refine ⟨⟨fun idx hidx => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
        · simp only [Data.set_mem, Data.write_mem, hs1m]
          by_cases heq : idx = k
          · subst heq
            simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte, maskLowDeg,
              Vector.getElem_ofFn, show ¬(#(maskSet n₁ k) ≤ K) by omega, ZMod.val_zero]
          · rw [Function.update_of_ne (by omega), hsm idx hidx]
            simp only [show idx < k ↔ idx < k + 1 by omega]
        · simp only [Data.set_mem, Data.write_mem,
            Function.update_of_ne (by dsimp only [N, n₁] at ha; omega : a ≠ lptwyTblBase d sys + k),
            hs1m]
          exact hsout a ha
        · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
            [Data.write_regs, set_regs_of_lt]
          exact (hs1regs i (by omega)).trans (hsregs i hi)
      · wram_exec (disch := first | assumption | fits | omega) [hs1c, hs1_k, hs1_x, hs1_o, hgt]
        refine ⟨⟨fun idx hidx => ?_, fun a ha => hs1m ▸ hsout a ha, fun i hi => ?_⟩,
          by wram_simp⟩
        · simp only [Data.set_mem, hs1m, hsm idx hidx]
          by_cases heq : idx = k
          · subst heq
            simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, maskLowDeg, Vector.getElem_ofFn,
              show #(maskSet n₁ k) ≤ K by omega]
          · simp only [show idx < k ↔ idx < k + 1 by omega]
        · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
          exact (hs1regs i (by omega)).trans (hsregs i hi))
  exact ⟨y, hy.mono (by dsimp only [n₁]; ring_nf; omega),
    fun idx hidx => by simpa only [hidx, ↓reduceIte] using hym idx hidx,
    hyout, hyregs⟩

private theorem accVotesCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d)))
    (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (htbl : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyTblBase d sys + idx) = (t[idx]).val)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ 2 * lptwyBlock n d + 1)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w accVotesCode x y (9 * 2 ^ (n - lptwyBlock n d) + 3) ∧
      (∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
        y.mem (lptwyVotesBase d sys + idx.val) = votes0 idx + (t[idx.val]).val) ∧
      (∀ a, ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + 2 ^ (n - lptwyBlock n d)) →
        y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i := by
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let N := 2 ^ (n - lptwyBlock n d)
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + N + (lptwyBlock n d + 3) * m + (lptwyBlock n d + 3) * d +
        2 * n + 18 * d + reps + 64) := rfl
  let P (k : ℕ) (s : Data 38) : Prop :=
    (∀ idx : Fin N, s.mem (lptwyVotesBase d sys + idx.val) =
      if idx.val < k then votes0 idx + (t[idx.val]).val else votes0 idx) ∧
    (∀ a, ¬(lptwyVotesBase d sys ≤ a ∧ a < lptwyVotesBase d sys + N) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i
  obtain ⟨y, hy, hyv, hyout, hyregs⟩ := lptwy_xLoop_spec (T := 7) sys
    (open LptwyReg in ram[
      addr ← tblBase + xReg;
      vVal ← *addr;
      addr ← votesBase + xReg;
      lLim ← *addr;
      lLim ← lLim + vVal;
      *addr ← lLim;
      xReg ← xReg + one ])
    P x hframe
    ⟨fun idx => by simp only [Data.set_mem, Nat.not_lt_zero, ↓reduceIte, hvotes idx],
      fun _ _ => rfl, fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]⟩
    (fun s _ ⟨_, _, hr⟩ => (hr LptwyReg.powN1 (by decide)).trans hframe.powN1_eq)
    (fun s ⟨hsv, hsout, hsregs⟩ hklt => by
      set k := s.regs LptwyReg.xReg with hk_eq
      symm at hk_eq
      have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
      have hst := (hsregs LptwyReg.tblBase (by decide)).trans hframe.tblBase_eq
      have hsvb := (hsregs LptwyReg.votesBase (by decide)).trans hframe.votesBase_eq
      have htk : s.mem (lptwyTblBase d sys + k) = (t[k]).val :=
        (hsout _ (by omega)).trans (htbl k hklt)
      have hvk : s.mem (lptwyVotesBase d sys + k) = votes0 ⟨k, hklt⟩ := by
        simpa only [lt_irrefl, ↓reduceIte] using hsv ⟨k, hklt⟩
      have hfit_tk : Fits w (lptwyTblBase d sys + k) := hw.of_le (by omega)
      have hfit_vk : Fits w (lptwyVotesBase d sys + k) := hw.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hw.of_le (by omega)
      have hfit_sum : Fits w (votes0 ⟨k, hklt⟩ + (t[k]).val) := hw.of_le (by
        have h1 := hvbound ⟨k, hklt⟩
        have h2 := zmod2_val_le_one t[k]
        have h3 := lptwyBlock_le n d
        dsimp only [N] at hwb
        rw [hwb]
        omega)
      refine WP.exists_execWithin (w := w) ?_
      wram_exec (disch := first | assumption | fits | omega) [hk_eq, hso, hst, hsvb, htk, hvk]
      refine ⟨⟨fun idx => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
      · simp only [Data.set_mem, Data.write_mem]
        by_cases heq : idx.val = k
        · have hjeq : idx = ⟨k, hklt⟩ := Fin.ext heq
          subst hjeq
          simp only [Function.update_self, Nat.lt_succ_self, ↓reduceIte]
        · rw [Function.update_of_ne (by omega), hsv idx]
          simp only [show idx.val < k ↔ idx.val < k + 1 by omega]
      · simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (by omega : a ≠ lptwyVotesBase d sys + k)]
        exact hsout a ha
      · simp only [Data.set_regs, Data.write_regs, Function.update_apply]
        split_ifs <;> first | (subst_vars; exact absurd hi (by decide)) | exact hsregs i hi)
  exact ⟨y, hy, fun idx => by simpa only [idx.isLt, ↓reduceIte] using hyv idx,
    hyout, hyregs⟩

private theorem fillTblYBody_spec {w n m d reps xMask k : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (acc : ZMod 2) (s : Data 38)
    (hsframe : LptwyFrame d reps sys s)
    (hsx : s.regs LptwyReg.xReg = xMask) (hsy : s.regs LptwyReg.yReg = k)
    (hss : s.regs LptwyReg.sAcc = acc.val)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hklt : k < 2 ^ lptwyBlock n d)
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      s.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val)
    (hG : s.mem (lptwyGBase d sys + k) =
      (rg.snd ((BitString.equivFin (lptwyBlock n d)).symm ⟨k, hklt⟩)).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    let xBit := (BitString.equivFin n₁).symm ⟨xMask, hxlt⟩
    let yBit := (BitString.equivFin n₂).symm ⟨k, hklt⟩
    ∃ s', ExecWithin w fillTblYBody s s'
        (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 16) ∧
      s'.regs LptwyReg.yReg = k + 1 ∧
      s'.regs LptwyReg.sAcc =
        (acc + isolatingProduct sys rg.fst (splitJoin hsplit xBit yBit) * rg.snd yBit).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s'.mem a = s.mem a) ∧
      ∀ i : Fin 38, i.val < 25 → s'.regs i = s.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  let xBit := (BitString.equivFin n₁).symm ⟨xMask, hxlt⟩
  let yBit := (BitString.equivFin n₂).symm ⟨k, hklt⟩
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hfit_2 : Fits w 2 := hw.of_le (by unfold lptwyWordBound; omega)
  have hfit_gk : Fits w (lptwyGBase d sys + k) := hw.of_le (by omega)
  have hfit_k1 : Fits w (k + 1) := hw.of_le (by omega)
  have hfit_and : Fits w
      ((isolatingProduct sys rg.fst (splitJoin hsplit xBit yBit)).val &&& (rg.snd yBit).val) :=
    zmod2_val_mul_eq_and _ _ ▸ hfit_2.of_le (by
      have := zmod2_val_le_one
        (isolatingProduct sys rg.fst (splitJoin hsplit xBit yBit) * rg.snd yBit)
      omega)
  have hfit_xor : Fits w
      (acc.val ^^^ ((isolatingProduct sys rg.fst (splitJoin hsplit xBit yBit)).val &&&
        (rg.snd yBit).val)) := by
    rw [← zmod2_val_mul_eq_and, ← zmod2_val_add_eq_xor]
    exact hfit_2.of_le (by
      have := zmod2_val_le_one
        (acc + isolatingProduct sys rg.fst (splitJoin hsplit xBit yBit) * rg.snd yBit)
      omega)
  refine WP.exists_execWithin (w := w) (c := fillTblYBody) ?_
  unfold fillTblYBody
  apply WP.seq
  refine WP.of_spec (evalSysCode_spec sys s hsframe hsx hsy hxlt hklt hw)
    fun s1 ⟨hs1vals, _, hs1out, hs1regs⟩ => ?_
  have hs1frame := hsframe.of_delimit (fun i hi => hs1regs i (by omega))
    (fun a ha => hs1out a (by omega))
  have hs1R (j : Fin (n₂ + 3)) (i : Fin m) :
      s1.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val :=
    (hs1out _ (by omega)).trans (hR j i)
  apply WP.seq
  refine WP.of_spec (evalFRCode_spec sys rg.fst
      (fun i => (sys.polys i).eval (splitJoin hsplit xBit yBit)) s1 hs1frame hs1R hs1vals hw)
    fun s2 ⟨hs2m, hs2f, hs2regs⟩ => ?_
  have hs2_g := (hs2regs LptwyReg.gBase (by decide)).trans
    ((hs1regs LptwyReg.gBase (by decide)).trans hsframe.gBase_eq)
  have hs2_y := (hs2regs LptwyReg.yReg (by decide)).trans
    ((hs1regs LptwyReg.yReg (by decide)).trans hsy)
  have hs2_s := (hs2regs LptwyReg.sAcc (by decide)).trans
    ((hs1regs LptwyReg.sAcc (by decide)).trans hss)
  have hs2_o := (hs2regs LptwyReg.one (by decide)).trans
    ((hs1regs LptwyReg.one (by decide)).trans hsframe.one_eq)
  have hs2_gmem : s2.mem (lptwyGBase d sys + k) = (rg.snd yBit).val :=
    hs2m ▸ (hs1out _ (by omega)).trans hG
  have hs2_f' : s2.regs LptwyReg.fAcc =
      (isolatingProduct sys rg.fst (splitJoin hsplit xBit yBit)).val := hs2f
  wram_exec (disch := first | assumption | fits | omega)
    [hs2_g, hs2_y, hs2_s, hs2_o, hs2_gmem, hs2_f']
  refine ⟨by wram_simp, ?_, fun a ha => hs2m ▸ hs1out a ha, fun i hi => ?_⟩
  · wram_simp
    rw [← zmod2_val_mul_eq_and, ← zmod2_val_add_eq_xor]
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
    exact (hs2regs i (by omega)).trans (hs1regs i (by omega))

private theorem fillTblYLoop_spec {w n m d reps xMask : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hxlt : xMask < 2 ^ (n - lptwyBlock n d))
    (hy0 : x.regs LptwyReg.yReg = 0) (hs0 : x.regs LptwyReg.sAcc = 0)
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      x.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val)
    (hG : ∀ yIdx : Fin (2 ^ lptwyBlock n d),
      x.mem (lptwyGBase d sys + yIdx.val) =
        (rg.snd ((BitString.equivFin (lptwyBlock n d)).symm yIdx)).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let hsplit : n - lptwyBlock n d + lptwyBlock n d = n :=
      Nat.sub_add_cancel (lptwyBlock_le n d)
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.yReg LptwyReg.powN2) fillTblYBody) x y
        (2 ^ lptwyBlock n d *
          (15 * sys.syntaxSize + 9 * ((lptwyBlock n d + 3) * m) +
            10 * (lptwyBlock n d + 3) + 18) + 2) ∧
      y.regs LptwyReg.sAcc =
        (lptwyCopySum hsplit sys rg
          ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 25 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  let xBit := (BitString.equivFin n₁).symm ⟨xMask, hxlt⟩
  let partSum (k : ℕ) : ZMod 2 :=
    ∑ yIdx ∈ Finset.univ.filter (fun yIdx : Fin (2 ^ n₂) => yIdx.val < k),
      isolatingProduct sys rg.fst (splitJoin hsplit xBit ((BitString.equivFin n₂).symm yIdx)) *
        rg.snd ((BitString.equivFin n₂).symm yIdx)
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let P (k : ℕ) (s : Data 38) : Prop :=
    s.regs LptwyReg.sAcc = (partSum k).val ∧
    (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 25 → s.regs i = x.regs i
  obtain ⟨y, hy_exec, ⟨hys, hyout, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := 2 ^ n₂)
      (T := 15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 16)
      (index := LptwyReg.yReg) (limit := LptwyReg.powN2) (body := fillTblYBody) (x := x) P
      (fun s ⟨_, _, hsregs⟩ => (hsregs LptwyReg.powN2 (by decide)).trans hframe.powN2_eq)
      (fun s ⟨hss, hsout, hsregs⟩ hklt => by
        set k := s.regs LptwyReg.yReg with hk_eq
        symm at hk_eq
        obtain ⟨s', hs'_exec, hs'_y, hs'_s, hs'_out, hs'_regs⟩ :=
          fillTblYBody_spec sys rg (partSum k) s
            (hframe.of_delimit (fun i hi => hsregs i (by omega)) (fun a ha => hsout a (by omega)))
            ((hsregs LptwyReg.xReg (by decide)).trans hx) hk_eq hss hxlt hklt
            (fun j i => (hsout _ (by omega)).trans (hR j i))
            ((hsout _ (by omega)).trans (hG ⟨k, hklt⟩)) hw
        refine ⟨s', hs'_exec, ⟨?_, fun a ha => (hs'_out a ha).trans (hsout a ha),
          fun i hi => (hs'_regs i hi).trans (hsregs i hi)⟩, hs'_y⟩
        rw [hs'_s]
        dsimp only [partSum]
        rw [fin_filter_lt_succ hklt, Finset.sum_insert (notMem_fin_filter_lt hklt), add_comm])
      (by rw [hy0]; exact Nat.zero_le _)
      (by
        rw [hy0]
        exact ⟨by
          rw [hs0]
          simp only [partSum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
            ZMod.val_zero],
          fun _ _ => rfl, fun _ _ => rfl⟩)
  refine ⟨y, hy_exec.mono (by rw [hy0, Nat.sub_zero]), ?_, hyout, hyregs⟩
  rw [hys]
  congr 1
  simp only [partSum, fin_filter_lt_full, lptwyCopySum]
  exact Fintype.sum_equiv (BitString.equivFin n₂).symm _ _ fun _ => rfl

private theorem fillTblXBody_spec {w n m d reps k : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (s : Data 38)
    (hsframe : LptwyFrame d reps sys s) (hxreg : s.regs LptwyReg.xReg = k)
    (hklt : k < 2 ^ (n - lptwyBlock n d))
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      s.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val)
    (hG : ∀ yIdx : Fin (2 ^ lptwyBlock n d),
      s.mem (lptwyGBase d sys + yIdx.val) =
        (rg.snd ((BitString.equivFin (lptwyBlock n d)).symm yIdx)).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let K := (n₂ + 3) * d
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    let yCost := 2 ^ n₂ * (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 18) + 2
    ∃ s2, ExecWithin w fillTblXBody s s2
        (6 * n₁ + 16 + if #(maskSet n₁ k) ≤ K then yCost + 5 else 0) ∧
      s2.regs LptwyReg.xReg = k + 1 ∧
      s2.mem (lptwyTblBase d sys + k) =
        ((truncTable n₁ K (lptwyCopySum hsplit sys rg))[k]).val ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
        a ≠ lptwyTblBase d sys + k → s2.mem a = s.mem a) ∧
      ∀ i : Fin 38, i.val < 24 → s2.regs i = s.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let K := (n₂ + 3) * d
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + 2 ^ n₁ + (n₂ + 3) * m + K + 2 * n + 18 * d + reps + 64) := rfl
  have hfit_n1 : Fits w n₁ := hw.of_le (by
    dsimp only [n₁, n₂] at hwb ⊢
    rw [hwb]
    omega)
  have hfit_k : Fits w k := hw.of_le (by omega)
  have hfit_k1 : Fits w (k + 1) := hw.of_le (by omega)
  have hfit_a : Fits w (lptwyTblBase d sys + k) := hw.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := fillTblXBody) ?_
  unfold fillTblXBody
  apply WP.seq
  refine WP.of_spec (popcountCode_spec s hsframe.zero_eq hsframe.one_eq hsframe.n1_eq hxreg
      hfit_n1 hfit_k) fun s1 ⟨hs1m, hs1c, hs1regs⟩ => ?_
  have hs1_z := (hs1regs LptwyReg.zero (by decide)).trans hsframe.zero_eq
  have hs1_o := (hs1regs LptwyReg.one (by decide)).trans hsframe.one_eq
  have hs1_k := (hs1regs LptwyReg.kReg (by decide)).trans hsframe.k_eq
  have hs1_t := (hs1regs LptwyReg.tblBase (by decide)).trans hsframe.tblBase_eq
  have hs1_x := (hs1regs LptwyReg.xReg (by decide)).trans hxreg
  by_cases hgt : K < #(maskSet n₁ k)
  · wram_exec (disch := first | assumption | fits | omega)
      [hs1c, hs1_k, hs1_t, hs1_x, hs1_z, hs1_o, hgt]
    refine ⟨by wram_simp, ?_,
      fun a _ hne => by simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne, hs1m],
      fun i hi => ?_⟩
    · have hnotle : ¬(#(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d) := by
        dsimp only [n₁, n₂, K] at hgt
        omega
      simp only [Data.set_mem, Data.write_mem, Function.update_self, truncTable,
        Vector.getElem_ofFn, hnotle, ↓reduceIte, ZMod.val_zero]
    · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
        [Data.write_regs, set_regs_of_lt]
      exact hs1regs i (by omega)
  · have hle : #(maskSet (n - lptwyBlock n d) k) ≤ (lptwyBlock n d + 3) * d := Nat.le_of_not_lt hgt
    wram_exec (disch := first | assumption | fits | omega) [hs1c, hs1_k, hs1_z, hgt]
    refine WP.of_spec (fillTblYLoop_spec sys rg _
        (hsframe.of_delimit (fun i hi => by
          simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
          exact hs1regs i (by omega))
          (fun _ _ => by simp only [Data.set_mem, hs1m]))
        (by wram_simp [hs1_x]) hklt (by wram_simp) (by wram_simp)
        (fun j i => hs1m ▸ hR j i) (fun yIdx => hs1m ▸ hG yIdx) hw)
      fun s2 ⟨hs2s, hs2out, hs2regs⟩ => ?_
    have hs2_t : s2.regs LptwyReg.tblBase = lptwyTblBase d sys :=
      (hs2regs LptwyReg.tblBase (by decide)).trans (by wram_simp [hs1_t])
    have hs2_x : s2.regs LptwyReg.xReg = k :=
      (hs2regs LptwyReg.xReg (by decide)).trans (by wram_simp [hs1_x])
    have hs2_o : s2.regs LptwyReg.one = 1 :=
      (hs2regs LptwyReg.one (by decide)).trans (by wram_simp [hs1_o])
    wram_exec (disch := first | assumption | fits | omega) [hs2_t, hs2_x, hs2_o, hs2s, hle]
    refine ⟨by wram_simp, ?_,
      fun a ha1 hne => by
        simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne]
        rw [hs2out a ha1]
        exact hs1m ▸ rfl,
      fun i hi => ?_⟩
    · simp only [Data.set_mem, Data.write_mem, Function.update_self, truncTable,
        Vector.getElem_ofFn, hle, ↓reduceIte]
    · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
        [Data.write_regs, set_regs_of_lt]
      refine (hs2regs i (by omega)).trans ?_
      simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
      exact hs1regs i (by omega)

private theorem fillTblCode_spec {w n m d reps : ℕ}
    (sys : F2PolySystem n m) (rg : LptwyCopyRand (lptwyBlock n d) m) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      x.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val)
    (hG : ∀ yIdx : Fin (2 ^ lptwyBlock n d),
      x.mem (lptwyGBase d sys + yIdx.val) =
        (rg.snd ((BitString.equivFin (lptwyBlock n d)).symm yIdx)).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    ∃ y, ExecWithin w fillTblCode x y
        ((6 * n₁ + 15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 45) * 2 ^ n₁ + 3) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ n₁),
        y.mem (lptwyTblBase d sys + idx) =
          ((truncTable n₁ ((n₂ + 3) * d) (lptwyCopySum hsplit sys rg))[idx]).val) ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
        ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ n₁) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let K := (n₂ + 3) * d
  let N := 2 ^ n₁
  let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  let yCost := 2 ^ n₂ * (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 18) + 2
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let heavyCount (k : ℕ) : ℕ :=
    #(Finset.univ.filter fun idx : Fin N => k ≤ idx.val ∧ #(maskSet n₁ idx.val) ≤ K)
  have hiter : ∀ (rem k : ℕ) (s : Data 38) (_ : k + rem = N),
      s.regs LptwyReg.xReg = k →
      (∀ (idx : ℕ) (hidx : idx < k), s.mem (lptwyTblBase d sys + idx) =
        ((truncTable n₁ K (lptwyCopySum hsplit sys rg))[idx]'(by dsimp only [N] at *; omega)).val) →
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
        ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + N) → s.mem a = x.mem a) →
      (∀ i : Fin 38, i.val < 24 → s.regs i = x.regs i) →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.xReg LptwyReg.powN1) fillTblXBody) s y
          (rem * (6 * n₁ + 18) + heavyCount k * (yCost + 5) + 2) ∧
        (∀ (idx : ℕ) (hidx : idx < N), y.mem (lptwyTblBase d sys + idx) =
          ((truncTable n₁ K (lptwyCopySum hsplit sys rg))[idx]).val) ∧
        (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) →
          ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + N) → y.mem a = x.mem a) ∧
        ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i := by
    intro rem
    induction rem with
    | zero =>
      intro k s hk hxreg htbl hsout hsregs
      have hcond : ¬(Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
        have hkN : k = 2 ^ (n - lptwyBlock n d) := by dsimp only [N] at hk; omega
        simp only [Cond.holds_lt, hxreg, hkN,
          (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq, lt_irrefl, not_false_eq_true]
      exact ⟨s, (ExecWithin.loop_exit hcond).mono (by omega),
        fun idx hidx => htbl idx (by omega), hsout, hsregs⟩
    | succ rem ih =>
      intro k s hk hxreg htbl hsout hsregs
      have hklt : k < N := by omega
      have hcond : (Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
        simp only [Cond.holds_lt, hxreg, (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq]
        exact hklt
      have hsframe := hframe.of_delimit (fun i hi => hsregs i (by omega))
        (fun a ha => hsout a (by omega) (by omega))
      have hsR (j : Fin (n₂ + 3)) (i : Fin m) :
          s.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val :=
        (hsout _ (by omega) (by have := flatToMat_idx_lt j i; dsimp only [n₂] at this; omega)).trans
          (hR j i)
      have hsG (yIdx : Fin (2 ^ n₂)) :
          s.mem (lptwyGBase d sys + yIdx.val) =
            (rg.snd ((BitString.equivFin n₂).symm yIdx)).val :=
        (hsout _ (by omega) (by have := yIdx.isLt; dsimp only [n₂] at this; omega)).trans (hG yIdx)
      obtain ⟨s2, hs2_exec, hs2x, hs2k, hs2out, hs2regs⟩ :=
        fillTblXBody_spec sys rg s hsframe hxreg hklt hsR hsG hw
      have hhc : heavyCount k = heavyCount (k + 1) + if #(maskSet n₁ k) ≤ K then 1 else 0 := by
        simp only [heavyCount, Finset.card_filter]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hklt⟩ : Fin N)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hklt⟩ : Fin N)),
          ite_eq_right (by omega : ¬(k + 1 ≤ k ∧ #(maskSet n₁ k) ≤ K)), zero_add, add_comm]
        simp only [le_refl, true_and]
        congr 1
        refine Finset.sum_congr rfl fun idx hidx => ?_
        have hne : idx.val ≠ k := fun h => (Finset.mem_erase.mp hidx).left (Fin.ext h)
        simp only [show k ≤ idx.val ↔ k + 1 ≤ idx.val by omega]
      obtain ⟨y, hy_exec, hytbl, hyout, hyregs⟩ := ih (k + 1) s2 (by omega) hs2x
        (fun idx hidx => by
          by_cases heq : idx = k
          · exact heq ▸ hs2k
          · exact (hs2out _ (by omega) (by omega)).trans (htbl idx (by omega)))
        (fun a ha1 ha2 => (hs2out a ha1 (by omega)).trans (hsout a ha1 ha2))
        (fun i hi => (hs2regs i hi).trans (hsregs i hi))
      refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, hytbl, hyout, hyregs⟩
      rw [hhc]
      split_ifs <;> (dsimp only [yCost, n₁, n₂]; ring_nf; omega)
  refine WP.exists_execWithin (w := w) (c := fillTblCode) ?_
  wram_exec (disch := first | assumption | fits | omega) [fillTblCode, hframe.zero_eq]
  refine WP.of_spec (hiter N 0 (x.set LptwyReg.xReg 0) (by omega) rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
    (fun i hi => by
      simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]))
    fun y ⟨hytbl, hyout, hyregs⟩ => ⟨?_, hytbl, hyout, hyregs⟩
  have hhc0 : heavyCount 0 = ∑ j ∈ Finset.range (min K n₁ + 1), n₁.choose j := by
    rw [← length_lowWeightIndices n₁ K, lowWeightIndices,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ n₁)).filter _)]
    refine congrArg Finset.card (Finset.ext fun idx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, Nat.zero_le, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq]
  have hbudg : heavyCount 0 * 2 ^ n₂ ≤ N := hhc0 ▸ lptwy_binomial_budget n d
  have hyc : yCost + 5 ≤ 2 ^ n₂ * (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) +
      10 * (n₂ + 3) + 25) := by dsimp only [yCost]; nlinarith [h2n2]
  have hmul_budg : heavyCount 0 * (yCost + 5) ≤
      N * (15 * sys.syntaxSize + 9 * ((n₂ + 3) * m) + 10 * (n₂ + 3) + 25) :=
    (Nat.mul_le_mul_left _ hyc).trans
      ((by ring : heavyCount 0 * (2 ^ n₂ * _) = (heavyCount 0 * 2 ^ n₂) * _).le.trans
        (Nat.mul_le_mul_right _ hbudg))
  dsimp only [N] at hmul_budg ⊢
  nlinarith [h2n1]

private theorem verifyYLoop_spec {w n m d reps xMask : ℕ}
    (sys : F2PolySystem n m) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hxlt : xMask < 2 ^ (n - lptwyBlock n d))
    (hy0 : x.regs LptwyReg.yReg = 0) (hs0 : x.regs LptwyReg.sAcc = 0)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let hsplit : n - lptwyBlock n d + lptwyBlock n d = n :=
      Nat.sub_add_cancel (lptwyBlock_le n d)
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.yReg LptwyReg.powN2) verifyYBody) x y
        (2 ^ lptwyBlock n d * (15 * sys.syntaxSize + 10) + 2) ∧
      y.regs LptwyReg.sAcc =
        (scanSuffixBlock hsplit sys
          ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨xMask, hxlt⟩)).isSome.toNat ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 25 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  let xBit := (BitString.equivFin n₁).symm ⟨xMask, hxlt⟩
  have hpow := two_pow_n2_le_two_pow_n1 n d
  have h1pow : 1 ≤ 2 ^ (n - lptwyBlock n d) := Nat.one_le_two_pow
  have hfit_2 : Fits w 2 := hw.of_le (by unfold lptwyWordBound; omega)
  let hasSol (k : ℕ) : Bool :=
    decide (∃ yIdx : Fin (2 ^ n₂), yIdx.val < k ∧
      sys.Satisfies (splitJoin hsplit xBit ((BitString.equivFin n₂).symm yIdx)))
  let P (k : ℕ) (s : Data 38) : Prop :=
    s.regs LptwyReg.sAcc = (hasSol k).toNat ∧
    (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a) ∧
    ∀ i : Fin 38, i.val < 25 → s.regs i = x.regs i
  obtain ⟨y, hy_exec, ⟨hys, hyout, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (B := .standard) (w := w) (N := 2 ^ n₂) (T := 15 * sys.syntaxSize + 8)
      (index := LptwyReg.yReg) (limit := LptwyReg.powN2) (body := verifyYBody) (x := x) P
      (fun s ⟨_, _, hsregs⟩ => (hsregs LptwyReg.powN2 (by decide)).trans hframe.powN2_eq)
      (fun s ⟨hss, hsout, hsregs⟩ hklt => by
        set k := s.regs LptwyReg.yReg with hk_eq
        symm at hk_eq
        have hsframe := hframe.of_delimit (fun i hi => hsregs i (by omega))
          (fun a ha => hsout a (by omega))
        have hsx := (hsregs LptwyReg.xReg (by decide)).trans hx
        have hso := (hsregs LptwyReg.one (by decide)).trans hframe.one_eq
        let yBit := (BitString.equivFin n₂).symm ⟨k, hklt⟩
        have hfit_k1 : Fits w (k + 1) := hw.of_le (by
          dsimp only [n₂] at hklt
          unfold lptwyWordBound
          omega)
        have hind_eq : (sys.solutionIndicator (splitJoin hsplit xBit yBit)).val =
            (decide (sys.Satisfies (splitJoin hsplit xBit yBit))).toNat := by
          rw [F2PolySystem.solutionIndicator_eq_ite]
          split_ifs with hsat <;> simp only [decide_eq_true, decide_eq_false, hsat,
            not_false_eq_true, Bool.toNat_true, Bool.toNat_false, ZMod.val_zero, ZMod.val_one]
        have hor_eq (b1 b2 : Bool) : (b1.toNat ||| b2.toNat) = (b1 || b2).toNat := by
          cases b1 <;> cases b2 <;> decide
        have hfit_or : Fits w ((hasSol k).toNat |||
            (sys.solutionIndicator (splitJoin hsplit xBit yBit)).val) :=
          hind_eq ▸ hor_eq _ _ ▸ hfit_2.of_le (by
            cases (hasSol k || decide (sys.Satisfies (splitJoin hsplit xBit yBit))) <;> decide)
        refine WP.exists_execWithin (w := w) (c := verifyYBody) ?_
        unfold verifyYBody
        apply WP.seq
        refine WP.of_spec (evalSysCode_spec sys s hsframe hsx hk_eq hxlt hklt hw)
          fun s1 ⟨_, hs1f, hs1out, hs1regs⟩ => ?_
        have hs1_s := (hs1regs LptwyReg.sAcc (by decide)).trans hss
        have hs1_y := (hs1regs LptwyReg.yReg (by decide)).trans hk_eq
        have hs1_o := (hs1regs LptwyReg.one (by decide)).trans hso
        have hs1f' : s1.regs LptwyReg.fAcc =
            (sys.solutionIndicator (splitJoin hsplit xBit yBit)).val := hs1f
        wram_exec (disch := first | assumption | fits | omega) [hs1_s, hs1f', hs1_y, hs1_o]
        refine ⟨⟨?_, fun a ha => (hs1out a ha).trans (hsout a ha), fun i hi => ?_⟩, by wram_simp⟩
        · wram_simp [hind_eq, hor_eq]
          congr 1
          dsimp only [hasSol]
          rw [← Bool.decide_or]
          refine decide_eq_decide.mpr ⟨?_, ?_⟩
          · rintro (⟨yIdx, hylt', hsat⟩ | hsat)
            · exact ⟨yIdx, by omega, hsat⟩
            · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self k, hsat⟩
          · rintro ⟨yIdx, hylt', hsat⟩
            by_cases heq : yIdx.val = k
            · have hyeq : yIdx = ⟨k, hklt⟩ := Fin.ext heq
              exact Or.inr (by dsimp only [yBit]; rwa [← hyeq])
            · exact Or.inl ⟨yIdx, by omega, hsat⟩
        · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
          exact (hs1regs i (by omega)).trans (hsregs i hi))
      (by rw [hy0]; exact Nat.zero_le _)
      (by
        rw [hy0]
        exact ⟨by
          rw [hs0]
          simp only [hasSol, Nat.not_lt_zero, false_and, exists_false, decide_false,
            Bool.toNat_false], fun _ _ => rfl, fun _ _ => rfl⟩)
  refine ⟨y, hy_exec.mono (by rw [hy0, Nat.sub_zero]), ?_, hyout, hyregs⟩
  rw [hys]
  congr 1
  dsimp only [hasSol]
  by_cases hex : ∃ yIdx : Fin (2 ^ n₂), yIdx.val < 2 ^ n₂ ∧
      sys.Satisfies (splitJoin hsplit xBit ((BitString.equivFin n₂).symm yIdx))
  · obtain ⟨yIdx, _, hsat⟩ := hex
    rw [decide_eq_true ⟨yIdx, yIdx.isLt, hsat⟩, scanSuffixBlock_isSome_of_satisfies hsplit sys hsat]
  · rw [decide_eq_false hex]
    cases hs : scanSuffixBlock hsplit sys xBit with
    | none => rfl
    | some z =>
      simp only [scanSuffixBlock, Option.map_eq_some_iff] at hs
      obtain ⟨yIdx, hfind, rfl⟩ := hs
      exact absurd ⟨yIdx, yIdx.isLt, of_decide_eq_true (List.find?_some
        (p := fun i : Fin (2 ^ n₂) =>
          decide (sys.Satisfies (splitJoin hsplit xBit ((BitString.equivFin n₂).symm i)))) hfind)⟩
        hex

private theorem verifyXBody_spec {w n m d reps k checked : ℕ} (found : Bool)
    (sys : F2PolySystem n m) (votes : BitString (n - lptwyBlock n d) → ℕ) (s : Data 38)
    (hsframe : LptwyFrame d reps sys s)
    (hxreg : s.regs LptwyReg.xReg = k) (hcopy : s.regs LptwyReg.copyIdx = checked)
    (hsacc : s.regs LptwyReg.sAcc = found.toNat) (hklt : k < 2 ^ (n - lptwyBlock n d))
    (hvk : s.mem (lptwyVotesBase d sys + k) =
      votes ((BitString.equivFin (n - lptwyBlock n d)).symm ⟨k, hklt⟩))
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let B := 2 ^ (n₁ - n₂)
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    let xBit := (BitString.equivFin n₁).symm ⟨k, hklt⟩
    let doScan : Bool := (!found) && decide (n₂ < votes xBit) && decide (checked < B)
    let yCost := 2 ^ n₂ * (15 * sys.syntaxSize + 10) + 2
    ∃ s2, ExecWithin w verifyXBody s s2 (14 + if doScan then yCost + 6 else 0) ∧
      s2.regs LptwyReg.xReg = k + 1 ∧
      s2.regs LptwyReg.copyIdx = checked + (if doScan then 1 else 0) ∧
      s2.regs LptwyReg.sAcc =
        (if doScan then (scanSuffixBlock hsplit sys xBit).isSome else found).toNat ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s2.mem a = s.mem a) ∧
      ∀ i : Fin 38, i.val < 23 → s2.regs i = s.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let B := 2 ^ (n₁ - n₂)
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  have hwend := votes_end_le_wordBound d reps sys
  have hfit_k1 : Fits w (k + 1) := hw.of_le (by omega)
  have hfit_va : Fits w (lptwyVotesBase d sys + k) := hw.of_le (by omega)
  cases found with
  | true =>
    simp only [Bool.toNat_true] at hsacc
    have hres : ∃ s2, ExecWithin w verifyXBody s s2 14 ∧ s2.regs LptwyReg.xReg = k + 1 ∧
        s2.regs LptwyReg.copyIdx = checked ∧ s2.regs LptwyReg.sAcc = 1 ∧
        (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s2.mem a = s.mem a) ∧
        ∀ i : Fin 38, i.val < 23 → s2.regs i = s.regs i := by
      refine WP.exists_execWithin (w := w) (c := verifyXBody) ?_
      wram_exec (disch := first | assumption | fits | omega)
        [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hxreg]
      refine ⟨by wram_simp, by wram_simp [hcopy], by wram_simp [hsacc], fun _ _ => rfl,
        fun i hi => by
          simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩
    simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      Bool.toNat_true] using hres
  | false =>
    simp only [Bool.toNat_false] at hsacc
    by_cases hv : n₂ < votes ((BitString.equivFin n₁).symm ⟨k, hklt⟩)
    · by_cases hcb : checked < B
      · have hfit_c1 : Fits w (checked + 1) := hw.of_le (by
          have hB_le : B ≤ 2 ^ (n - lptwyBlock n d) :=
            Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
          omega)
        have hdo : ((!false) && decide (n₂ < votes ((BitString.equivFin n₁).symm ⟨k, hklt⟩)) &&
            decide (checked < B)) = true := by
          simp only [Bool.not_false, decide_eq_true hv, decide_eq_true hcb, Bool.and_self]
        dsimp only
        rw [hdo]
        simp only [↓reduceIte]
        refine WP.exists_execWithin (w := w) (c := verifyXBody) ?_
        wram_exec (disch := first | assumption | fits | omega)
          [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hsframe.votesBase_eq,
            hsframe.n2_eq, hsframe.b_eq, hxreg, hcopy, hvk, hv, hcb]
        refine WP.of_spec (verifyYLoop_spec sys _
            (hsframe.of_delimit
              (fun i hi => by
                simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt])
              (fun _ _ => by simp only [Data.set_mem]))
            (by wram_simp [hxreg]) hklt (by wram_simp) (by wram_simp [hsacc]) hw)
          fun s1 ⟨hs1s, hs1out, hs1regs⟩ => ?_
        have hs1_x : s1.regs LptwyReg.xReg = k :=
          (hs1regs LptwyReg.xReg (by decide)).trans (by wram_simp [hxreg])
        have hs1_o : s1.regs LptwyReg.one = 1 :=
          (hs1regs LptwyReg.one (by decide)).trans (by wram_simp [hsframe.one_eq])
        have hs1_c : s1.regs LptwyReg.copyIdx = checked + 1 :=
          (hs1regs LptwyReg.copyIdx (by decide)).trans (by wram_simp)
        wram_exec (disch := first | assumption | fits | omega) [hs1_x, hs1_o]
        refine ⟨by wram_simp, by wram_simp [hs1_c], by wram_simp [hs1s],
          fun a ha => hs1out a ha, fun i hi => ?_⟩
        simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
        refine (hs1regs i (by omega)).trans ?_
        simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
      · have hdo : ((!false) && decide (n₂ < votes ((BitString.equivFin n₁).symm ⟨k, hklt⟩)) &&
            decide (checked < B)) = false := by
          simp only [decide_eq_false hcb, Bool.and_false]
        dsimp only
        rw [hdo]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine WP.exists_execWithin (w := w) (c := verifyXBody) ?_
        wram_exec (disch := first | assumption | fits | omega)
          [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hsframe.votesBase_eq,
            hsframe.n2_eq, hsframe.b_eq, hxreg, hcopy, hvk, hv, hcb]
        refine ⟨by wram_simp, by wram_simp [hcopy], by wram_simp [hsacc, Bool.toNat_false],
          fun _ _ => rfl, fun i hi => by
            simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩
    · have hdo : ((!false) && decide (n₂ < votes ((BitString.equivFin n₁).symm ⟨k, hklt⟩)) &&
          decide (checked < B)) = false := by
        simp only [decide_eq_false hv, Bool.and_false, Bool.false_and]
      dsimp only
      rw [hdo]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine WP.exists_execWithin (w := w) (c := verifyXBody) ?_
      wram_exec (disch := first | assumption | fits | omega)
        [verifyXBody, hsacc, hsframe.zero_eq, hsframe.one_eq, hsframe.votesBase_eq,
          hsframe.n2_eq, hxreg, hvk, hv]
      refine ⟨by wram_simp, by wram_simp [hcopy], by wram_simp [hsacc, Bool.toNat_false],
        fun _ _ => rfl, fun i hi => by
          simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt]⟩

private theorem cappedVerifyScan_cons_or {n₁ n₂ n m : ℕ} (hsplit : n₁ + n₂ = n)
    (sys : F2PolySystem n m) (pred : BitString n₁ → Bool) (found : Bool)
    (idx : Fin (2 ^ n₁)) (rest : List (Fin (2 ^ n₁))) (remCap : ℕ) :
    let xBit := (BitString.equivFin n₁).symm idx
    let doScan := (!found) && pred xBit && decide (0 < remCap)
    let nextFound := if doScan then (scanSuffixBlock hsplit sys xBit).isSome else found
    (nextFound ||
        (cappedVerifyScan hsplit sys pred rest (remCap - if doScan then 1 else 0)).isSome) =
      (found || (cappedVerifyScan hsplit sys pred (idx :: rest) remCap).isSome) := by
  dsimp only
  cases found with
  | true => simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
  | false =>
    cases remCap with
    | zero =>
      simp only [lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        cappedVerifyScan, Option.isSome_none, Bool.false_or]
      cases rest <;> rfl
    | succ b =>
      cases hp : pred ((BitString.equivFin n₁).symm idx) with
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Nat.sub_zero, Bool.false_or, cappedVerifyScan, hp]
      | true =>
        simp only [Bool.not_false, Bool.true_and, Nat.zero_lt_succ, decide_true, ↓reduceIte,
          Nat.add_sub_cancel, Bool.false_or, cappedVerifyScan, hp]
        cases scanSuffixBlock hsplit sys ((BitString.equivFin n₁).symm idx) <;>
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_or, Bool.true_or]

private theorem verifyScanLoop_spec {w n m d reps : ℕ}
    (sys : F2PolySystem n m) (votes : BitString (n - lptwyBlock n d) → ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hvotes : ∀ xIdx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + xIdx.val) =
        votes ((BitString.equivFin (n - lptwyBlock n d)).symm xIdx))
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let N := 2 ^ n₁
    let B := 2 ^ (n₁ - n₂)
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    let pred : BitString n₁ → Bool := fun b => decide (n₂ + 1 ≤ votes b)
    let yCost := 2 ^ n₂ * (15 * sys.syntaxSize + 10) + 2
    ∀ (rem k checked : ℕ) (found : Bool) (s : Data 38),
      k + rem = N → checked ≤ B →
      s.regs LptwyReg.xReg = k → s.regs LptwyReg.copyIdx = checked →
      s.regs LptwyReg.sAcc = found.toNat →
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a) →
      (∀ i : Fin 38, i.val < 23 → s.regs i = x.regs i) →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.xReg LptwyReg.powN1) verifyXBody) s y
          (rem * 16 + (B - checked) * (yCost + 6) + 2) ∧
        y.regs LptwyReg.sAcc =
          (found || (cappedVerifyScan hsplit sys pred ((List.finRange N).drop k)
            (B - checked)).isSome).toNat ∧
        (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
        ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i := by
  intro n₂ n₁ N B hsplit pred yCost rem
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  induction rem with
  | zero =>
    intro k checked found s hk _ hxreg _ hsacc hsout hsregs
    have hcond : ¬(Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
      have hkN : k = 2 ^ (n - lptwyBlock n d) := by dsimp only [N] at hk; omega
      simp only [Cond.holds_lt, hxreg, hkN,
        (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq, lt_irrefl, not_false_eq_true]
    have hdrop : (List.finRange N).drop k = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_finRange]; omega)
    refine ⟨s, (ExecWithin.loop_exit hcond).mono (by omega), ?_, hsout, hsregs⟩
    rw [hdrop, hsacc]
    cases (B - checked) <;> simp only [cappedVerifyScan, Option.isSome_none, Bool.or_false]
  | succ rem ih =>
    intro k checked found s hk hchk hxreg hcopy hsacc hsout hsregs
    have hklt : k < N := by omega
    have hcond : (Cond.lt LptwyReg.xReg LptwyReg.powN1).Holds s := by
      simp only [Cond.holds_lt, hxreg, (hsregs LptwyReg.powN1 (by decide)).trans hframe.powN1_eq]
      exact hklt
    have hsframe := hframe.of_delimit (fun i hi => hsregs i (by omega))
      (fun a ha => hsout a (by omega))
    have hdrop : (List.finRange N).drop k = ⟨k, hklt⟩ :: (List.finRange N).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact hklt)]
      simp only [List.getElem_finRange, Fin.cast_mk]
    have hvk : s.mem (lptwyVotesBase d sys + k) = votes ((BitString.equivFin n₁).symm ⟨k, hklt⟩) :=
      (hsout _ (by omega)).trans (hvotes ⟨k, hklt⟩)
    obtain ⟨s2, hs2_exec, hs2x, hs2c, hs2s, hs2out, hs2regs⟩ :=
      verifyXBody_spec found sys votes s hsframe hxreg hcopy hsacc hklt hvk hw
    set xBit := (BitString.equivFin n₁).symm ⟨k, hklt⟩
    set doScan : Bool := (!found) && decide (n₂ < votes xBit) && decide (checked < B)
    set nextFound : Bool := if doScan then (scanSuffixBlock hsplit sys xBit).isSome else found
    have hchk' : checked + (if doScan then 1 else 0) ≤ B := by
      cases hds : doScan
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [doScan, Bool.and_eq_true, decide_eq_true_eq] at hds
        simp only [↓reduceIte]
        omega
    obtain ⟨y, hy_exec, hys, hyout, hyregs⟩ := ih (k + 1) (checked + if doScan then 1 else 0)
      nextFound s2 (by omega) hchk' hs2x hs2c hs2s
      (fun a ha => (hs2out a ha).trans (hsout a ha))
      (fun i hi => (hs2regs i hi).trans (hsregs i hi))
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, ?_, hyout, hyregs⟩
    · change 14 + (if doScan = true then yCost + 6 else 0) + _ + 2 ≤ _
      cases hds : doScan
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [doScan, Bool.and_eq_true, decide_eq_true_eq] at hds
        have hsub : B - checked = (B - (checked + 1)) + 1 := by omega
        simp only [↓reduceIte]
        rw [hsub]
        dsimp only [yCost, n₂]
        ring_nf
        omega
    · rw [hys, hdrop]
      have hstep := cappedVerifyScan_cons_or hsplit sys pred found ⟨k, hklt⟩
        ((List.finRange N).drop (k + 1)) (B - checked)
      have hds_eq : ((!found) && pred xBit && decide (0 < B - checked)) = doScan := by
        simp only [doScan, pred, show (n₂ + 1 ≤ votes xBit) ↔ (n₂ < votes xBit) by omega,
          show (0 < B - checked) ↔ (checked < B) by omega]
      have hsub_eq : B - (checked + if doScan then 1 else 0) =
          (B - checked) - if doScan then 1 else 0 := by omega
      dsimp only at hstep
      rw [hds_eq] at hstep
      rw [hsub_eq]
      exact congrArg Bool.toNat hstep

private theorem verifyScanCode_spec {w n m d reps : ℕ}
    (sys : F2PolySystem n m) (votes : BitString (n - lptwyBlock n d) → ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hvotes : ∀ xIdx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + xIdx.val) =
        votes ((BitString.equivFin (n - lptwyBlock n d)).symm xIdx))
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    ∃ y, ExecWithin w verifyScanCode x y ((15 * sys.syntaxSize + 35) * 2 ^ n₁ + 6) ∧
      y.regs LptwyReg.sAcc =
        (cappedVerifyScan hsplit sys (fun b => decide (n₂ + 1 ≤ votes b))
          (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))).isSome.toNat ∧
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
      ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let N := 2 ^ n₁
  let B := 2 ^ (n₁ - n₂)
  have hn₂_le_n₁ : n₂ ≤ n₁ := by have := two_mul_lptwyBlock_le n d; omega
  have hBN : B * 2 ^ n₂ = N := by
    dsimp only [B, N]
    rw [← pow_add, Nat.sub_add_cancel hn₂_le_n₁]
  obtain ⟨_, _, _, _, h2n2, _⟩ := lptwy_bases_le d sys
  refine WP.exists_execWithin (w := w) (c := verifyScanCode) ?_
  wram_exec (disch := first | assumption | fits | omega) [verifyScanCode, hframe.zero_eq]
  refine WP.of_spec (verifyScanLoop_spec sys votes x hframe hvotes hw N 0 0 false _ (Nat.zero_add N)
      (Nat.zero_le _) (by wram_simp) (by wram_simp) (by wram_simp; rfl) (fun _ _ => rfl)
      fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt])
    fun y ⟨hys, hyout, hyregs⟩ => ⟨?_, by simpa only [Nat.sub_zero, List.drop_zero,
      Bool.false_or] using hys, hyout, hyregs⟩
  have hB_le : B ≤ N := by nlinarith [hBN, h2n2]
  have hBy : B * (2 ^ n₂ * (15 * sys.syntaxSize + 10) + 2 + 6) ≤
      (15 * sys.syntaxSize + 18) * N := by
    have h1 : B * (2 ^ n₂ * (15 * sys.syntaxSize + 10) + 2 + 6) =
        (B * 2 ^ n₂) * (15 * sys.syntaxSize + 10) + 8 * B := by ring
    rw [h1, hBN]
    nlinarith
  rw [Nat.sub_zero]
  dsimp only [N, B, n₁, n₂] at hBy hB_le ⊢
  nlinarith

/-! #### 7.6 Randomized LPTWY Word-RAM Program (`lptwyCode`, `lptwyProgram`) and Exact Law -/

private def sampleRCode : Code .standard 38 :=
  open LptwyReg in sampleBits zero one rBase rmReg iReg vVal addr

private def sampleGCode : Code .standard 38 :=
  open LptwyReg in sampleBits zero one gBase powN2 iReg vVal addr

private def copyDetCode : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪fillTblCode⟫;
  ⟪f2FmtSub zero one tblBase powN1 sAcc fAcc ptr iReg mLim mCnt polyVal⟫;
  ⟪maskLowDegCode⟫;
  ⟪f2FmtSub zero one tblBase powN1 sAcc fAcc ptr iReg mLim mCnt polyVal⟫;
  ⟪accVotesCode⟫;
  copyIdx ← copyIdx + one ]

private def copyBody : Code .standard 38 := ram[
  ⟪sampleRCode⟫;
  ⟪sampleGCode⟫;
  ⟪copyDetCode⟫ ]

private def copyLoop : Code .standard 38 :=
  .loop (.lt LptwyReg.copyIdx LptwyReg.tReg) copyBody

private def roundVerifyCode : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪verifyScanCode⟫;
  foundReg ← foundReg ||| sAcc;
  repIdx ← repIdx + one ]

private def roundBody : Code .standard 38 :=
  open LptwyReg in ram[
  ⟪zeroVotesCode⟫;
  copyIdx ← zero;
  ⟪copyLoop⟫;
  ⟪roundVerifyCode⟫ ]

private def roundsLoop : Code .standard 38 :=
  .loop (.lt LptwyReg.repIdx LptwyReg.repsReg) roundBody

private def lptwySetupBlockCode : Code .standard 38 :=
  open LptwyReg in ram[
  zero ← #0;
  one ← #1;
  addr ← #1;
  nReg ← *addr;
  addr ← #2;
  dReg ← *addr;
  addr ← #3;
  mReg ← *addr;
  addr ← #4;
  repsReg ← *addr;
  vVal ← nReg + nReg;
  addr ← #18;
  polyVal ← addr * dReg;
  addr ← #2;
  polyVal ← polyVal + addr;
  if vVal < polyVal then [
    n2Reg ← zero
  ] else [
    vVal ← vVal - polyVal;
    addr ← #6;
    polyVal ← addr * dReg;
    addr ← #5;
    polyVal ← polyVal + addr;
    n2Reg ← vVal / polyVal
  ] ]

private def lptwySetupTailCode : Code .standard 38 :=
  open LptwyReg in ram[
  n1Reg ← nReg - n2Reg;
  powN1 ← one <<< n1Reg;
  powN2 ← one <<< n2Reg;
  addr ← #3;
  rReg ← n2Reg + addr;
  rmReg ← rReg * mReg;
  tReg ← n2Reg + n2Reg;
  tReg ← tReg + one;
  kReg ← rReg * dReg;
  addr ← n1Reg - n2Reg;
  bReg ← one <<< addr;
  sysBase ← #5;
  valsBase ← *zero;
  valsBase ← valsBase + one;
  rBase ← valsBase + mReg;
  gBase ← rBase + rmReg;
  tblBase ← gBase + powN2;
  votesBase ← tblBase + powN1;
  repIdx ← zero;
  foundReg ← zero ]

private def lptwySetupCode : Code .standard 38 := ram[
  ⟪lptwySetupBlockCode⟫;
  ⟪lptwySetupTailCode⟫ ]

/-- Complete structured randomized LPTWY `reps`-round `GF(2)` degree-`d` polynomial-system `SAT`
decider on `Code .standard 38`. -/
def lptwyCode : Code .standard 38 := ram[
  ⟪lptwySetupCode⟫;
  ⟪roundsLoop⟫ ]

/-- Compiled width-blind randomized standard-basis Word-RAM program returning `foundReg` (`1` iff a
verified common root was found). -/
def lptwyProgram : Program .standard 38 :=
  lptwyCode.program LptwyReg.foundReg

/-- Worst-case `rand`-call and entropy-bit budget of `lptwyProgram`. -/
@[expose] def lptwyRandCalls {n m : ℕ} (d reps : ℕ) : ℕ :=
  reps * (2 * lptwyBlock n d + 1) * ((lptwyBlock n d + 3) * m + 2 ^ lptwyBlock n d)

/-- `lptwyProgram` does not read the word width (`¬ReadsWidth`). -/
theorem not_readsWidth_lptwyProgram : ¬lptwyProgram.ReadsWidth := by
  refine Code.not_readsWidth_program ?_ LptwyReg.foundReg
  unfold lptwyCode lptwySetupCode lptwySetupBlockCode lptwySetupTailCode roundsLoop roundBody
    roundVerifyCode zeroVotesCode copyLoop copyBody sampleRCode sampleGCode sampleBits copyDetCode
    fillTblCode fillTblXBody fillTblYBody popcountCode popcountBody evalSysCode evalPolyBody
    evalMonoBody evalLitBody evalFRCode evalFRRowBody evalFRColBody f2FmtSub f2FmtOuterBody
    f2FmtMidBody f2FmtInnerBody maskLowDegCode accVotesCode verifyScanCode verifyXBody verifyYBody
  decide

private def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> decide
  right_inv a := by rcases ZMod.eq_zero_or_one a with rfl | rfl <;> decide

private def flatToMat (r m : ℕ) :
    (Fin (r * m) → Bool) ≃ Matrix (Fin r) (Fin m) (ZMod 2) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := r) (n := m)).symm boolToZMod2Equiv).trans
    (Equiv.curry (Fin r) (Fin m) (ZMod 2))

private theorem flatToMat_apply {r m : ℕ} (f : Fin (r * m) → Bool) (j : Fin r) (i : Fin m) :
    flatToMat r m f j i = if f ⟨j.val * m + i.val, flatToMat_idx_lt j i⟩ then 1 else 0 := by
  have heq : finProdFinEquiv (j, i) = ⟨j.val * m + i.val, flatToMat_idx_lt j i⟩ :=
    Fin.ext (by change i.val + m * j.val = j.val * m + i.val; ring)
  change (if f (finProdFinEquiv (j, i)) then (1 : ZMod 2) else 0) = _
  rw [heq]

private def flatToMask (n₂ : ℕ) : (Fin (2 ^ n₂) → Bool) ≃ (BitString n₂ → ZMod 2) where
  toFun f y := if f (BitString.equivFin n₂ y) then 1 else 0
  invFun g idx := decide (g ((BitString.equivFin n₂).symm idx) = 1)
  left_inv f := by
    funext idx
    simp only [Equiv.apply_symm_apply]
    cases f idx <;> decide
  right_inv g := by
    funext y
    simp only [Equiv.symm_apply_apply]
    rcases ZMod.eq_zero_or_one (g y) with h | h <;> rw [h] <;> decide

private theorem bit_mem_eq_val {mem : ℕ → ℕ} {base len : ℕ} (hbits : ∀ k < len, mem (base + k) ≤ 1)
    (k : Fin len) :
    mem (base + k.val) = ((if bitsAt mem base len k then (1 : ZMod 2) else 0)).val := by
  have hk := hbits k.val k.isLt
  by_cases h1 : mem (base + k.val) = 1
  · simp only [bitsAt, h1, decide_true, ↓reduceIte]
    rfl
  · have h0 : mem (base + k.val) = 0 := by omega
    simp only [bitsAt, h0, show (0 : ℕ) ≠ 1 by decide, decide_false, Bool.false_eq_true,
      ↓reduceIte, ZMod.val_zero]

private theorem lptwyFmtStep_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (t : Vector (ZMod 2) (2 ^ (n - lptwyBlock n d))) (s : Data 38)
    (hs_frame : LptwyFrame d reps sys s)
    (hs_tbl : ∀ (idx : ℕ) (hidx : idx < 2 ^ (n - lptwyBlock n d)),
      s.mem (lptwyTblBase d sys + idx) = (t[idx]).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₁ := n - lptwyBlock n d
    ∃ s', ExecWithin w
        (f2FmtSub LptwyReg.zero LptwyReg.one LptwyReg.tblBase LptwyReg.powN1
          LptwyReg.sAcc LptwyReg.fAcc LptwyReg.ptr LptwyReg.iReg LptwyReg.mLim
          LptwyReg.mCnt LptwyReg.polyVal) s s' (15 * n₁ * 2 ^ n₁ + 3) ∧
      (∀ (idx : ℕ) (hidx : idx < 2 ^ n₁),
        s'.mem (lptwyTblBase d sys + idx) = ((Yates.zeta t)[idx]).val) ∧
      (∀ a, ¬(lptwyTblBase d sys ≤ a ∧ a < lptwyTblBase d sys + 2 ^ n₁) → s'.mem a = s.mem a) ∧
      (∀ i : Fin 38, i.val < 24 → s'.regs i = s.regs i) ∧
      LptwyFrame d reps sys s' := by
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  obtain ⟨s', hs'_exec, hs'_tbl, hs'_out, hs'_regs⟩ :=
    f2FmtSub_spec (w := w) (k := n - lptwyBlock n d) (base := lptwyTblBase d sys)
      (zero := LptwyReg.zero) (one := LptwyReg.one) (baseReg := LptwyReg.tblBase)
      (powNReg := LptwyReg.powN1) (stepReg := LptwyReg.sAcc) (blkReg := LptwyReg.fAcc)
      (jReg := LptwyReg.ptr) (loAddr := LptwyReg.iReg) (hiAddr := LptwyReg.mLim)
      (aVal := LptwyReg.mCnt) (bVal := LptwyReg.polyVal)
      (by decide) t s hs_frame.zero_eq hs_frame.one_eq hs_frame.tblBase_eq
      hs_frame.powN1_eq hs_tbl (hw.of_le (by omega))
  have hs'_lt24 : ∀ i : Fin 38, i.val < 24 → s'.regs i = s.regs i := fun i hi =>
    hs'_regs i (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      (fun h => absurd (h ▸ hi) (by decide))
  exact ⟨s', hs'_exec, hs'_tbl, hs'_out, hs'_lt24,
    hs_frame.of_delimit (fun i hi => hs'_lt24 i (by omega)) (fun a ha => hs'_out a (by omega))⟩

private theorem copyDetCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (rg : LptwyCopyRand (lptwyBlock n d) m) (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ)
    (curCopy : ℕ) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hcopy : x.regs LptwyReg.copyIdx = curCopy) (hcopy_lt : curCopy < 2 * lptwyBlock n d + 1)
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      x.mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val)
    (hG : ∀ yIdx : Fin (2 ^ lptwyBlock n d),
      x.mem (lptwyGBase d sys + yIdx.val) =
        (rg.snd ((BitString.equivFin (lptwyBlock n d)).symm yIdx)).val)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ curCopy)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let r := n₂ + 3
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    ∃ y, ExecWithin w copyDetCode x y
        ((42 * n₁ + 15 * sys.syntaxSize + 9 * (r * m) + 10 * r + 70) * 2 ^ n₁ + 18) ∧
      LptwyFrame d reps sys y ∧
      y.regs LptwyReg.copyIdx = curCopy + 1 ∧
      (∀ idx : Fin (2 ^ n₁),
        y.mem (lptwyVotesBase d sys + idx.val) =
          votes0 idx + ((lptwyCopyTable hsplit d sys rg)[idx.val]).val) ∧
      ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let K := r * d
  let N := 2 ^ n₁
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  obtain ⟨s1, hs1_exec, hs1_tbl, hs1_out, hs1_regs⟩ :=
    fillTblCode_spec sys rg x hframe hR hG hw
  have hs1_frame := hframe.of_delimit (fun i hi => hs1_regs i (by omega))
    (fun a ha => hs1_out a (by omega) (by omega))
  set t1 := truncTable n₁ K (lptwyCopySum hsplit sys rg)
  obtain ⟨s2, hs2_exec, hs2_tbl, hs2_out, hs2_lt24, hs2_frame⟩ :=
    lptwyFmtStep_spec sys t1 s1 hs1_frame hs1_tbl hw
  obtain ⟨s3, hs3_exec, hs3_tbl, hs3_out, hs3_regs⟩ :=
    maskLowDegCode_spec sys (Yates.zeta t1) s2 hs2_frame hs2_tbl hw
  have hs3_frame := hs2_frame.of_delimit (fun i hi => hs3_regs i (by omega))
    (fun a ha => hs3_out a (by omega))
  set t3 := maskLowDeg n₁ K (Yates.zeta t1)
  obtain ⟨s4, hs4_exec, hs4_tbl, hs4_out, hs4_lt24, hs4_frame⟩ :=
    lptwyFmtStep_spec sys t3 s3 hs3_frame hs3_tbl hw
  have hs4_votes : ∀ idx : Fin N, s4.mem (lptwyVotesBase d sys + idx.val) = votes0 idx :=
    fun idx => by
      rw [hs4_out _ (by omega), hs3_out _ (by omega), hs2_out _ (by omega),
        hs1_out _ (by omega) (by omega)]
      exact hvotes idx
  obtain ⟨s5, hs5_exec, hs5_votes, hs5_out, hs5_regs⟩ :=
    accVotesCode_spec sys (Yates.zeta t3) votes0 s4 hs4_frame hs4_tbl hs4_votes
      (fun idx => (hvbound idx).trans hcopy_lt.le) hw
  have hs5_frame := hs4_frame.of_delimit (fun i hi => hs5_regs i (by omega))
    (fun a ha => hs5_out a (by omega))
  have hs5_lt24 : ∀ i : Fin 38, i.val < 24 → s5.regs i = x.regs i := fun i hi =>
    (hs5_regs i hi).trans ((hs4_lt24 i hi).trans
      ((hs3_regs i hi).trans ((hs2_lt24 i hi).trans (hs1_regs i hi))))
  have hfit_c1 : Fits w (curCopy + 1) := hw.of_le (by
    have := two_mul_lptwyBlock_le n d
    unfold lptwyWordBound
    omega)
  let s6 := s5.set LptwyReg.copyIdx (curCopy + 1)
  have hs6_exec : ExecWithin w
      (.op (.bin .add LptwyReg.copyIdx LptwyReg.copyIdx LptwyReg.one)) s5 s6 1 :=
    ⟨1, le_rfl, Exec.op (by
      simp only [Op.eval_bin, BinOp.eval, (hs5_lt24 LptwyReg.copyIdx (by decide)).trans hcopy,
        hs5_frame.one_eq, Data.put, hfit_c1, ↓reduceIte, s6])⟩
  refine ⟨s6,
    (hs1_exec.seq (hs2_exec.seq (hs3_exec.seq (hs4_exec.seq (hs5_exec.seq hs6_exec))))).mono ?_,
    hs5_frame.of_delimit (fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))])
      (fun _ _ => rfl),
    rfl, hs5_votes, fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (fun h => absurd (h ▸ hi) (by decide))]
      exact hs5_lt24 i (by omega)⟩
  nlinarith [h2n1]

private def votesAt {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) (mem : ℕ → ℕ) :
    Fin (2 ^ (n - lptwyBlock n d)) → ℕ :=
  fun idx => mem (lptwyVotesBase d sys + idx.val)

private theorem sampleBits_lptwy_law {w base len : ℕ} {α : Type} [Fintype α] [Nonempty α]
    {baseReg nReg : Fin 38}
    (hnd : [LptwyReg.one, baseReg, nReg, LptwyReg.iReg, LptwyReg.vVal, LptwyReg.addr].Nodup)
    (e : (Fin len → Bool) ≃ α) (x : Data 38)
    (hfit1 : Fits w 1) (hfitEnd : Fits w (base + len))
    (hzero : x.regs LptwyReg.zero = 0) (hone : x.regs LptwyReg.one = 1)
    (hbase : x.regs baseReg = base) (hlen : x.regs nReg = len) :
    ExecRandLaw w
      (sampleBits LptwyReg.zero LptwyReg.one baseReg nReg LptwyReg.iReg LptwyReg.vVal LptwyReg.addr)
      x
      (fun y => (∀ k < len, y.mem (base + k) ≤ 1) ∧
        (∀ a, ¬(base ≤ a ∧ a < base + len) → y.mem a = x.mem a) ∧
        ∀ i : Fin 38, i.val < 24 → y.regs i = x.regs i)
      (6 * len + 3) len
      (fun y => e (bitsAt y.mem base len))
      (PMF.uniformOfFintype α) := by
  have hraw := sampleBits_law (w := w) (base := base) (n := len)
    (zero := LptwyReg.zero) (one := LptwyReg.one) (baseReg := baseReg) (nReg := nReg)
    (cnt := LptwyReg.iReg) (val := LptwyReg.vVal) (addr := LptwyReg.addr)
    hnd hfit1 hfitEnd hzero hone hbase hlen
  refine ((hraw.map e).congr_law (PMF.uniformOfFintype_map_equiv e)).mono ?_ le_rfl le_rfl
  rintro y ⟨hbits, hout, hregs⟩
  exact ⟨hbits, hout, fun i hi =>
    hregs i (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      (fun h => absurd (h ▸ hi) (by decide))⟩

private theorem copyBody_law {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (votes0 : Fin (2 ^ (n - lptwyBlock n d)) → ℕ) (curCopy : ℕ) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hcopy : x.regs LptwyReg.copyIdx = curCopy) (hcopy_lt : curCopy < 2 * lptwyBlock n d + 1)
    (hvotes : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)),
      x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx)
    (hvbound : ∀ idx : Fin (2 ^ (n - lptwyBlock n d)), votes0 idx ≤ curCopy)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let r := n₂ + 3
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    ExecRandLaw w copyBody x
      (fun y => LptwyFrame d reps sys y ∧ y.regs LptwyReg.copyIdx = curCopy + 1 ∧
        (∀ idx : Fin (2 ^ n₁), votesAt d sys y.mem idx ≤ curCopy + 1) ∧
        ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i)
      ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁ - 2)
      (r * m + 2 ^ n₂)
      (fun y => votesAt d sys y.mem)
      ((PMF.uniformOfFintype (LptwyCopyRand n₂ m)).map fun rg idx =>
        votes0 idx + ((lptwyCopyTable hsplit d sys rg)[idx.val]).val) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let N := 2 ^ n₁
  have hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have hfit1 : Fits w 1 := hw.of_le (by omega)
  have h1 := sampleBits_lptwy_law (w := w) (base := lptwyRBase sys) (len := r * m)
    (baseReg := LptwyReg.rBase) (nReg := LptwyReg.rmReg) (by decide) (flatToMat r m) x
    hfit1 (hw.of_le (by dsimp only [r, n₂]; omega)) hframe.zero_eq hframe.one_eq hframe.rBase_eq
    hframe.rm_eq
  have h2 : ∀ s1,
      ((∀ k < r * m, s1.mem (lptwyRBase sys + k) ≤ 1) ∧
        (∀ a, ¬(lptwyRBase sys ≤ a ∧ a < lptwyRBase sys + r * m) → s1.mem a = x.mem a) ∧
        ∀ i : Fin 38, i.val < 24 → s1.regs i = x.regs i) →
      ExecRandLaw w (ram[⟪sampleGCode⟫; ⟪copyDetCode⟫]) s1
        (fun y => LptwyFrame d reps sys y ∧ y.regs LptwyReg.copyIdx = curCopy + 1 ∧
          (∀ idx : Fin N, votesAt d sys y.mem idx ≤ curCopy + 1) ∧
          ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i)
        ((6 * 2 ^ n₂ + 3) +
          ((42 * n₁ + 15 * sys.syntaxSize + 9 * (r * m) + 10 * r + 70) * N + 18))
        (2 ^ n₂)
        (fun y => votesAt d sys y.mem)
        ((PMF.uniformOfFintype (BitString n₂ → ZMod 2)).map fun G idx =>
          votes0 idx + ((lptwyCopyTable hsplit d sys
            (flatToMat r m (bitsAt s1.mem (lptwyRBase sys) (r * m)), G))[idx.val]).val) := by
    intro s1 ⟨hs1R, hs1out, hs1_lt24⟩
    have hs1_frame := hframe.of_delimit (fun i hi => hs1_lt24 i (by omega))
      (fun a ha => hs1out a (by omega))
    have hG_law := sampleBits_lptwy_law (w := w) (base := lptwyGBase d sys) (len := 2 ^ n₂)
      (baseReg := LptwyReg.gBase) (nReg := LptwyReg.powN2) (by decide) (flatToMask n₂) s1
      hfit1 (hw.of_le (by dsimp only [n₂]; omega)) hs1_frame.zero_eq hs1_frame.one_eq
      hs1_frame.gBase_eq hs1_frame.powN2_eq
    let Rmat := flatToMat r m (bitsAt s1.mem (lptwyRBase sys) (r * m))
    have hseq := ExecRandLaw.seq
      (Q := fun y => LptwyFrame d reps sys y ∧ y.regs LptwyReg.copyIdx = curCopy + 1 ∧
        (∀ idx : Fin N, votesAt d sys y.mem idx ≤ curCopy + 1) ∧
        ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i)
      (κ := fun G => PMF.pure fun idx =>
        votes0 idx + ((lptwyCopyTable hsplit d sys (Rmat, G))[idx.val]).val) hG_law
      fun s2 ⟨hs2G, hs2out, hs2_lt24⟩ => by
        have hs2_x : ∀ i : Fin 38, i.val < 24 → s2.regs i = x.regs i :=
          fun i hi => (hs2_lt24 i hi).trans (hs1_lt24 i hi)
        have hs2_frame := hs1_frame.of_delimit (fun i hi => hs2_lt24 i (by omega))
          (fun a ha => hs2out a (by omega))
        let Gfn := flatToMask n₂ (bitsAt s2.mem (lptwyGBase d sys) (2 ^ n₂))
        have hs2_R (j : Fin r) (i : Fin m) :
            s2.mem (lptwyRBase sys + j.val * m + i.val) = (Rmat j i).val := by
          have hlt := flatToMat_idx_lt j i
          rw [hs2out _ (by dsimp only [r, n₂] at hlt ⊢; omega), Nat.add_assoc]
          dsimp only [Rmat]
          rw [flatToMat_apply]
          exact bit_mem_eq_val hs1R ⟨j.val * m + i.val, hlt⟩
        have hs2_G (yIdx : Fin (2 ^ n₂)) :
            s2.mem (lptwyGBase d sys + yIdx.val) =
              (Gfn ((BitString.equivFin n₂).symm yIdx)).val := by
          simpa only [Gfn, flatToMask, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using
            bit_mem_eq_val hs2G yIdx
        have hs2_votes (idx : Fin N) : s2.mem (lptwyVotesBase d sys + idx.val) = votes0 idx := by
          rw [hs2out _ (by dsimp only [n₂]; omega), hs1out _ (by dsimp only [r, n₂]; omega)]
          exact hvotes idx
        obtain ⟨y, hy_exec, hy_frame, hy_copy, hy_votes, hy_regs⟩ :=
          copyDetCode_spec sys (Rmat, Gfn) votes0 curCopy s2 hs2_frame
            ((hs2_x LptwyReg.copyIdx (by decide)).trans hcopy) hcopy_lt hs2_R hs2_G hs2_votes
            hvbound hw
        rw [show (fun idx =>
              votes0 idx + ((lptwyCopyTable hsplit d sys (Rmat, Gfn))[idx.val]).val) =
            votesAt d sys y.mem from (funext hy_votes).symm]
        exact ExecRandLaw.of_execWithin hy_exec
          ⟨hy_frame, hy_copy, fun idx => by
            dsimp only [votesAt]
            rw [hy_votes idx]
            have := hvbound idx
            have := zmod2_val_le_one ((lptwyCopyTable hsplit d sys (Rmat, Gfn))[idx.val])
            omega,
            fun i hi => (hy_regs i hi).trans (hs2_x i (by omega))⟩
    exact (hseq.congr_law (by rw [← PMF.bind_pure_comp]; rfl)).mono (fun _ h => h) le_rfl (by omega)
  have hcomp := ExecRandLaw.seq
    (κ := fun R => (PMF.uniformOfFintype (BitString n₂ → ZMod 2)).map fun G idx =>
      votes0 idx + ((lptwyCopyTable hsplit d sys (R, G))[idx.val]).val) h1 h2
  refine (hcomp.congr_law ?_).mono (fun _ h => h) ?_ le_rfl
  · rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    congr 1 with R : 1
    rw [PMF.map_comp]
    rfl
  · have h2N : 2 ^ n₂ ≤ N := two_pow_n2_le_two_pow_n1 n d
    have hrmN : r * m ≤ (r * m) * N := Nat.le_mul_of_pos_right _ (by positivity)
    apply Nat.le_sub_of_add_le
    dsimp only [N, n₁, n₂, r] at h2N hrmN ⊢
    nlinarith [h2n1]

private theorem pmf_bind_map_update {α γ : Type*} {n : ℕ} [Fintype α] [Nonempty α]
    (i : Fin n) (F : (Fin n → α) → γ) (g : α → (Fin n → α) → γ)
    (hg : ∀ a ω, g a ω = F (Function.update ω i a)) :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype (Fin n → α)).map (g a)) =
      (PMF.uniformOfFintype (Fin n → α)).map F := by
  calc _ = (PMF.uniformOfFintype α).bind (fun a =>
          ((PMF.uniformOfFintype (Fin n → α)).map fun ω => Function.update ω i a).map F) := by
        congr 1 with a : 1
        rw [PMF.map_comp]
        exact congrArg (PMF.map · _) (funext (hg a))
    _ = ((PMF.uniformOfFintype α).bind fun a =>
          (PMF.uniformOfFintype (Fin n → α)).map fun ω => Function.update ω i a).map F := by
        rw [PMF.map_bind]
    _ = _ := by rw [PMF.uniformOfFintype_update]

private theorem copyLoop_law {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let r := n₂ + 3
    let t := 2 * n₂ + 1
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    ∀ (rem curCopy : ℕ) (votes0 : Fin (2 ^ n₁) → ℕ) (x : Data 38),
      curCopy + rem = t →
      LptwyFrame d reps sys x →
      x.regs LptwyReg.copyIdx = curCopy →
      (∀ idx : Fin (2 ^ n₁), x.mem (lptwyVotesBase d sys + idx.val) = votes0 idx) →
      (∀ idx : Fin (2 ^ n₁), votes0 idx ≤ curCopy) →
      ExecRandLaw w copyLoop x
        (fun y => LptwyFrame d reps sys y ∧
          ∀ i : Fin 38, i.val < 23 → y.regs i = x.regs i)
        (rem * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) + 2)
        (rem * (r * m + 2 ^ n₂))
        (fun y => votesAt d sys y.mem)
        ((PMF.uniformOfFintype (LptwyRoundRand n₂ m)).map fun ω idx =>
          votes0 idx + #(Finset.univ.filter fun ℓ : Fin t =>
            curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1)) := by
  intro n₂ n₁ r t hsplit rem
  induction rem with
  | zero =>
    intro curCopy votes0 x hcur hframe hcopy hvotes _
    have hcond : ¬(Cond.lt LptwyReg.copyIdx LptwyReg.tReg).Holds x := by
      have hct : curCopy = 2 * lptwyBlock n d + 1 := by dsimp only [t] at hcur; omega
      simp only [Cond.holds_lt, hcopy, hct, hframe.t_eq, lt_irrefl, not_false_eq_true]
    have hconst : (fun ω : LptwyRoundRand n₂ m => fun idx : Fin (2 ^ n₁) =>
        votes0 idx + #(Finset.univ.filter fun ℓ : Fin t =>
          curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1)) =
        Function.const _ (votesAt d sys x.mem) := by
      funext ω idx
      have hempty : (Finset.univ.filter fun ℓ : Fin t =>
          curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1) = ∅ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := ℓ.isLt
        omega
      simp only [Function.const_apply, hempty, Finset.card_empty, Nat.add_zero, votesAt, hvotes idx]
    rw [hconst, PMF.map_const]
    exact (ExecRandLaw.loop_exit hcond ⟨hframe, fun _ _ => rfl⟩).mono (fun _ h => h) (by omega)
      (by omega)
  | succ rem ih =>
    intro curCopy votes0 x hcur hframe hcopy hvotes hvbound
    have hclt : curCopy < t := by omega
    have hcond : (Cond.lt LptwyReg.copyIdx LptwyReg.tReg).Holds x := by
      simp only [Cond.holds_lt, hcopy, hframe.t_eq]
      exact hclt
    have hb := copyBody_law sys votes0 curCopy x hframe hcopy hclt hvotes hvbound hw
    have hiter := ExecRandLaw.loop_iter
      (Q := fun z => LptwyFrame d reps sys z ∧ ∀ i : Fin 38, i.val < 23 → z.regs i = x.regs i)
      (κ := fun (v : Fin (2 ^ n₁) → ℕ) =>
        (PMF.uniformOfFintype (LptwyRoundRand n₂ m)).map fun ω idx =>
          v idx + #(Finset.univ.filter fun ℓ : Fin t =>
            curCopy + 1 ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1))
      hcond hb fun y ⟨hyf, hyc, hyb, hyregs⟩ =>
      (ih (curCopy + 1) (votesAt d sys y.mem) y (by omega) hyf hyc (fun _ => rfl) hyb).mono
        (fun z ⟨hzf, hzregs⟩ => ⟨hzf, fun i hi => (hzregs i hi).trans (hyregs i hi)⟩)
        le_rfl le_rfl
    have hstep_time :
        ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁ - 2) +
          (rem * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) + 2) +
          2 ≤
        (rem + 1) *
          ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) + 2 := by
      set B_copy := (50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁
      have h2 : 2 ≤ B_copy :=
        (show 2 ≤ 120 * 1 by decide).trans (Nat.mul_le_mul (by omega) Nat.one_le_two_pow)
      have hmul : (rem + 1) * B_copy = B_copy + rem * B_copy := by ring
      omega
    refine (hiter.congr_law ?_).mono (fun _ h => h) hstep_time
      (by dsimp only [r, n₂]; ring_nf; omega)
    rw [PMF.bind_map]
    refine pmf_bind_map_update ⟨curCopy, hclt⟩
      (fun ω idx => votes0 idx + #(Finset.univ.filter fun ℓ : Fin t =>
        curCopy ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1))
      (fun rg ω idx => (votes0 idx + ((lptwyCopyTable hsplit d sys rg)[idx.val]).val) +
        #(Finset.univ.filter fun ℓ : Fin t =>
          curCopy + 1 ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1))
      fun rg ω => funext fun idx => ?_
    simp only [Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨curCopy, hclt⟩ : Fin t)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨curCopy, hclt⟩ : Fin t))]
    have hcur_lhs : (if curCopy + 1 ≤ curCopy ∧
        (lptwyCopyTable hsplit d sys (ω ⟨curCopy, hclt⟩))[idx.val] = 1
        then 1 else 0) = 0 := ite_eq_right (by omega)
    have hcur_rhs : (if curCopy ≤ curCopy ∧
        (lptwyCopyTable hsplit d sys
          (Function.update ω ⟨curCopy, hclt⟩ rg ⟨curCopy, hclt⟩))[idx.val] = 1
        then 1 else 0) = ((lptwyCopyTable hsplit d sys rg)[idx.val]).val := by
      simp only [Function.update_self, le_refl, true_and]
      rcases ZMod.eq_zero_or_one ((lptwyCopyTable hsplit d sys rg)[idx.val]) with h | h <;>
        rw [h] <;> decide
    have herase :
        (∑ ℓ ∈ Finset.univ.erase (⟨curCopy, hclt⟩ : Fin t),
          if curCopy + 1 ≤ ℓ.val ∧ (lptwyCopyTable hsplit d sys (ω ℓ))[idx.val] = 1 then 1 else 0) =
        ∑ ℓ ∈ Finset.univ.erase (⟨curCopy, hclt⟩ : Fin t),
          if curCopy ≤ ℓ.val ∧
            (lptwyCopyTable hsplit d sys (Function.update ω ⟨curCopy, hclt⟩ rg ℓ))[idx.val] = 1
          then 1 else 0 := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hne : ℓ ≠ ⟨curCopy, hclt⟩ := (Finset.mem_erase.mp hℓ).left
      have hval_ne : ℓ.val ≠ curCopy := fun h => hne (Fin.ext h)
      simp only [Function.update_of_ne hne, show (curCopy + 1 ≤ ℓ.val) ↔ (curCopy ≤ ℓ.val) by omega]
    rw [hcur_lhs, hcur_rhs, herase]
    omega

private theorem roundVerifyCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (curRep : ℕ) (curFound : Bool) (s : Data 38) (hframe : LptwyFrame d reps sys s)
    (hrep : s.regs LptwyReg.repIdx = curRep) (hrep_lt : curRep < reps)
    (hfound : s.regs LptwyReg.foundReg = curFound.toNat)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
    ExecRandLaw w roundVerifyCode s
      (fun y => LptwyFrame d reps sys y ∧ y.regs LptwyReg.repIdx = curRep + 1 ∧
        y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat)
      ((15 * sys.syntaxSize + 35) * 2 ^ n₁ + 8) 0
      (fun y => decide (y.regs LptwyReg.foundReg = 1))
      (PMF.pure (curFound ||
        (cappedVerifyScan hsplit sys
          (fun b => decide (n₂ + 1 ≤ votesAt d sys s.mem (BitString.equivFin n₁ b)))
          (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))).isSome)) := by
  intro n₂ n₁ hsplit
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  let vfn : BitString n₁ → ℕ := fun b => votesAt d sys s.mem (BitString.equivFin n₁ b)
  set resB := (cappedVerifyScan hsplit sys (fun b => decide (n₂ + 1 ≤ vfn b))
    (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))).isSome
  have hfit_2 : Fits w 2 := hw.of_le (by
    unfold lptwyWordBound
    omega)
  have hfit_r1 : Fits w (curRep + 1) := hw.of_le (by
    unfold lptwyWordBound
    omega)
  have hor_eq : (curFound.toNat ||| resB.toNat) = (curFound || resB).toNat := by
    cases curFound <;> cases resB <;> decide
  have hfit_or : Fits w (curFound || resB).toNat :=
    hfit_2.of_le (by cases (curFound || resB) <;> decide)
  obtain ⟨s4, hs4_exec, hs4_sacc, hs4_out, hs4_regs⟩ :=
    verifyScanCode_spec sys vfn s hframe
      (fun xIdx => congrArg (votesAt d sys s.mem)
        (Equiv.apply_symm_apply (BitString.equivFin n₁) xIdx).symm) hw
  have hs4_sacc' : s4.regs LptwyReg.sAcc = resB.toNat := hs4_sacc
  have hs4_frame := hframe.of_delimit (fun i hi => hs4_regs i (by omega))
    (fun a ha => hs4_out a (by omega))
  have hs4_found := (hs4_regs LptwyReg.foundReg (by decide)).trans hfound
  have hs4_rep := (hs4_regs LptwyReg.repIdx (by decide)).trans hrep
  let s5 := s4.set LptwyReg.foundReg (curFound || resB).toNat
  let s6 := s5.set LptwyReg.repIdx (curRep + 1)
  have hs5_exec : ExecWithin (B := .standard) w
      (.op (.bin .or LptwyReg.foundReg LptwyReg.foundReg LptwyReg.sAcc)) s4 s5 1 :=
    ⟨1, le_rfl, Exec.op (by
      simp only [Op.eval_bin, BinOp.eval, hs4_found, hs4_sacc', Data.put, hor_eq, hfit_or,
        ↓reduceIte, s5])⟩
  have hs6_exec : ExecWithin (B := .standard) w
      (.op (.bin .add LptwyReg.repIdx LptwyReg.repIdx LptwyReg.one)) s5 s6 1 :=
    ⟨1, le_rfl, Exec.op (by
      simp only [Op.eval_bin, BinOp.eval, s5,
        Data.set_regs_of_ne (by decide : LptwyReg.repIdx ≠ LptwyReg.foundReg) _,
        Data.set_regs_of_ne (by decide : LptwyReg.one ≠ LptwyReg.foundReg) _,
        hs4_rep, hs4_frame.one_eq, Data.put, hfit_r1, ↓reduceIte, s6])⟩
  have hs6_found : s6.regs LptwyReg.foundReg = (curFound || resB).toNat := by
    rw [Data.set_regs_of_ne (by decide) _, Data.set_regs, Function.update_self]
  have hs6_obs : decide (s6.regs LptwyReg.foundReg = 1) = (curFound || resB) := by
    rw [hs6_found]
    cases (curFound || resB) <;> decide
  change ExecRandLaw w roundVerifyCode s _ _ _ _ (PMF.pure (curFound || resB))
  rw [← hs6_obs]
  refine ExecRandLaw.of_execWithin
    ((hs4_exec.seq (hs5_exec.seq hs6_exec)).mono (by
      dsimp only [n₁, n₂]
      omega))
    ⟨hs4_frame.of_delimit (fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only
          [s6, s5, set_regs_of_lt])
      (fun _ _ => rfl), rfl, by rw [hs6_obs, hs6_found]⟩

private theorem roundBody_law {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (curRep : ℕ) (curFound : Bool) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hrep : x.regs LptwyReg.repIdx = curRep) (hrep_lt : curRep < reps)
    (hfound : x.regs LptwyReg.foundReg = curFound.toNat)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let r := n₂ + 3
    let t := 2 * n₂ + 1
    ExecRandLaw w roundBody x
      (fun y => LptwyFrame d reps sys y ∧ y.regs LptwyReg.repIdx = curRep + 1 ∧
        y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat)
      (t * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) +
        (20 * sys.syntaxSize + 64) * 2 ^ n₁ - 2)
      (t * (r * m + 2 ^ n₂))
      (fun y => decide (y.regs LptwyReg.foundReg = 1))
      ((PMF.uniformOfFintype (LptwyRoundRand n₂ m)).map fun ω =>
        curFound || lptwyDecide d sys ω) := by
  let n₂ := lptwyBlock n d
  let n₁ := n - n₂
  let r := n₂ + 3
  let t := 2 * n₂ + 1
  let hsplit : n₁ + n₂ = n := Nat.sub_add_cancel (lptwyBlock_le n d)
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  obtain ⟨s1, hs1_exec, hs1_zv, hs1_out, hs1_regs⟩ := zeroVotesCode_spec sys x hframe hw
  have hs1_frame := hframe.of_delimit (fun i hi => hs1_regs i (by omega))
    (fun a ha => hs1_out a (by omega))
  let s2 := s1.set LptwyReg.copyIdx 0
  have hs2_exec :
      ExecWithin (B := .standard) w (.op (.copy LptwyReg.copyIdx LptwyReg.zero)) s1 s2 1 :=
    ⟨1, le_rfl, Exec.op (by simp only [Op.eval, hs1_frame.zero_eq, s2])⟩
  have hs2_frame := hs1_frame.of_delimit (y := s2)
    (fun i hi => by
      simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [s2, set_regs_of_lt])
    (fun _ _ => rfl)
  have hcopy := copyLoop_law sys hw t 0 (fun _ => 0) s2 (by omega) hs2_frame rfl
    (fun idx => hs1_zv idx.val idx.isLt) (fun _ => le_rfl)
  have hs2_rep : s2.regs LptwyReg.repIdx = curRep :=
    (set_regs_of_lt (by decide)).trans ((hs1_regs LptwyReg.repIdx (by decide)).trans hrep)
  have hs2_found : s2.regs LptwyReg.foundReg = curFound.toNat :=
    (set_regs_of_lt (by decide)).trans ((hs1_regs LptwyReg.foundReg (by decide)).trans hfound)
  have hfull := ExecRandLaw.seq_det hs1_exec (ExecRandLaw.seq_det hs2_exec
    (ExecRandLaw.seq (κ := fun (v : Fin (2 ^ n₁) → ℕ) => PMF.pure (curFound ||
      (cappedVerifyScan hsplit sys (fun b => decide (n₂ + 1 ≤ v (BitString.equivFin n₁ b)))
        (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))).isSome)) hcopy
      fun s3 ⟨hs3_frame, hs3_regs⟩ =>
        roundVerifyCode_spec sys curRep curFound s3 hs3_frame
          ((hs3_regs LptwyReg.repIdx (by decide)).trans hs2_rep) hrep_lt
          ((hs3_regs LptwyReg.foundReg (by decide)).trans hs2_found) hw))
  refine (hfull.congr_law ?_).mono (fun _ h => h) ?_ ?_
  · rw [PMF.bind_map, ← PMF.bind_pure_comp]
    congr 1 with ω : 1
    simp only [Function.comp_apply]
    congr 1
    unfold lptwyDecide lptwyFind lptwyVotes
    dsimp only
    congr 2
    refine congrArg (fun p => cappedVerifyScan hsplit sys p
      (List.finRange (2 ^ n₁)) (2 ^ (n₁ - n₂))) (funext fun b => ?_)
    simp only [Nat.zero_add, Nat.zero_le, true_and]
    rfl
  · apply Nat.le_sub_of_add_le
    dsimp only [n₁, n₂, r, t]
    nlinarith [h2n1]
  · dsimp only [t, r, n₂]
    omega

private theorem roundsLoop_law {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    let n₂ := lptwyBlock n d
    let n₁ := n - n₂
    let r := n₂ + 3
    let t := 2 * n₂ + 1
    ∀ (rem curRep : ℕ) (curFound : Bool) (x : Data 38),
      curRep + rem = reps →
      LptwyFrame d reps sys x →
      x.regs LptwyReg.repIdx = curRep →
      x.regs LptwyReg.foundReg = curFound.toNat →
      ExecRandLaw w roundsLoop x
        (fun y => LptwyFrame d reps sys y ∧
          y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat)
        (rem * (t * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) +
          (20 * sys.syntaxSize + 64) * 2 ^ n₁) + 2)
        (rem * (t * (r * m + 2 ^ n₂)))
        (fun y => decide (y.regs LptwyReg.foundReg = 1))
        ((PMF.uniformOfFintype (Fin reps → LptwyRoundRand n₂ m)).map fun ωs =>
          curFound || decide (∃ j : Fin reps,
            curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true)) := by
  intro n₂ n₁ r t rem
  induction rem with
  | zero =>
    intro curRep curFound x hcur hframe hrep hfound
    have hcond : ¬(Cond.lt LptwyReg.repIdx LptwyReg.repsReg).Holds x := by
      simp only [Cond.holds_lt, hrep, show curRep = reps by omega, hframe.reps_eq, lt_irrefl,
        not_false_eq_true]
    have hconst : (fun ωs : Fin reps → LptwyRoundRand n₂ m =>
        curFound || decide (∃ j : Fin reps, curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true)) =
        Function.const _ curFound := by
      funext ωs
      have hno : ¬∃ j : Fin reps, curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true := by
        rintro ⟨j, hj, _⟩
        have := j.isLt
        omega
      simp only [Function.const_apply, decide_eq_false hno, Bool.or_false]
    have hobs : decide (x.regs LptwyReg.foundReg = 1) = curFound := by
      rw [hfound]
      cases curFound <;> decide
    rw [hconst, PMF.map_const, ← hobs]
    exact (ExecRandLaw.loop_exit hcond ⟨hframe, by rw [hobs, hfound]⟩).mono
      (fun _ h => h) (by omega) (by omega)
  | succ rem ih =>
    intro curRep curFound x hcur hframe hrep hfound
    have hclt : curRep < reps := by omega
    have hcond : (Cond.lt LptwyReg.repIdx LptwyReg.repsReg).Holds x := by
      simp only [Cond.holds_lt, hrep, hframe.reps_eq]
      exact hclt
    have hb := roundBody_law sys curRep curFound x hframe hrep hclt hfound hw
    have hiter := ExecRandLaw.loop_iter
      (κ := fun b' => (PMF.uniformOfFintype (Fin reps → LptwyRoundRand n₂ m)).map fun ωs =>
        b' || decide (∃ j : Fin reps, curRep + 1 ≤ j.val ∧ lptwyDecide d sys (ωs j) = true))
      hcond hb fun y ⟨hyf, hyr, hyfound⟩ =>
      ih (curRep + 1) (decide (y.regs LptwyReg.foundReg = 1)) y (by omega) hyf hyr hyfound
    have htime :
        (t * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) +
          (20 * sys.syntaxSize + 64) * 2 ^ n₁ - 2) +
        (rem * (t * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) +
          (20 * sys.syntaxSize + 64) * 2 ^ n₁) + 2) + 2 ≤
        (rem + 1) * (t * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) +
          (20 * sys.syntaxSize + 64) * 2 ^ n₁) + 2 := by
      set B_round := t * ((50 * n₁ + 20 * sys.syntaxSize + 20 * (r * m) + 15 * r + 120) * 2 ^ n₁) +
        (20 * sys.syntaxSize + 64) * 2 ^ n₁
      have h2 : 2 ≤ B_round := by
        have h64 : 2 ≤ (20 * sys.syntaxSize + 64) * 2 ^ n₁ :=
          (show 2 ≤ 64 * 1 by decide).trans (Nat.mul_le_mul (by omega) Nat.one_le_two_pow)
        dsimp only [B_round]
        omega
      have hmul : (rem + 1) * B_round = B_round + rem * B_round := by ring
      omega
    refine (hiter.congr_law ?_).mono (fun _ h => h) htime
      (by dsimp only [t, r, n₂]; ring_nf; omega)
    rw [PMF.bind_map]
    refine pmf_bind_map_update ⟨curRep, hclt⟩
      (fun ωs => curFound ||
        decide (∃ j : Fin reps, curRep ≤ j.val ∧ lptwyDecide d sys (ωs j) = true))
      (fun ω ωs => (curFound || lptwyDecide d sys ω) ||
        decide (∃ j : Fin reps, curRep + 1 ≤ j.val ∧ lptwyDecide d sys (ωs j) = true))
      fun ω ωs => ?_
    simp only [Bool.or_assoc]
    congr 1
    rw [show lptwyDecide d sys ω = decide (lptwyDecide d sys ω = true) by
      cases lptwyDecide d sys ω <;> rfl, ← Bool.decide_or]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro (h0 | ⟨j, hj, hdec⟩)
      · exact ⟨⟨curRep, hclt⟩, le_rfl, by simpa only [Function.update_self] using h0⟩
      · have hne : j ≠ ⟨curRep, hclt⟩ := fun h => by
          have := congrArg Fin.val h
          dsimp only at this
          omega
        exact ⟨j, by omega, by simpa only [Function.update_of_ne hne] using hdec⟩
    · rintro ⟨j, hj, hdec⟩
      by_cases hjeq : j.val = curRep
      · have hj' : j = ⟨curRep, hclt⟩ := Fin.ext hjeq
        exact Or.inl (by simpa only [hj', Function.update_self] using hdec)
      · have hne : j ≠ ⟨curRep, hclt⟩ := fun h => hjeq (congrArg Fin.val h)
        exact Or.inr ⟨j, by omega, by simpa only [Function.update_of_ne hne] using hdec⟩

private theorem lptwySetupBlockCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w lptwySetupBlockCode (Data.init (encodeLptwyInput d reps sys)) y 30 ∧
      y.regs LptwyReg.zero = 0 ∧ y.regs LptwyReg.one = 1 ∧
      y.regs LptwyReg.nReg = n ∧ y.regs LptwyReg.dReg = d ∧
      y.regs LptwyReg.mReg = m ∧ y.regs LptwyReg.repsReg = reps ∧
      y.regs LptwyReg.n2Reg = lptwyBlock n d ∧
      y.mem = (Data.init (encodeLptwyInput d reps sys) : Data 38).mem := by
  have hm1 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 1 = n := rfl
  have hm2 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 2 = d := rfl
  have hm3 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 3 = m := rfl
  have hm4 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 4 = reps := rfl
  have hw_fits : ∀ v, v ≤ lptwyWordBound d reps sys → Fits w v := fun _ hv => hw.of_le hv
  have h1pow : 1 ≤ 2 ^ (n - lptwyBlock n d) := Nat.one_le_two_pow
  have hblk_le := lptwyBlock_le n d
  by_cases hlt : n + n < 18 * d + 2
  · have hblk0 : lptwyBlock n d = 0 := by rw [lptwyBlock, ite_eq_right (by omega)]
    refine WP.exists_execWithin (w := w) (c := lptwySetupBlockCode) ?_
    wram_exec (disch := first | assumption | fits | omega |
        (apply hw_fits; unfold lptwyWordBound; omega))
      [lptwySetupBlockCode, hm1, hm2, hm3, hm4, hlt]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hblk0], rfl⟩
  · have hblk_eq : (n + n - (18 * d + 2)) / (6 * d + 5) = lptwyBlock n d := by
      rw [lptwyBlock, ite_eq_left (by omega), two_mul]
    refine WP.exists_execWithin (w := w) (c := lptwySetupBlockCode) ?_
    wram_exec (disch := first | assumption | fits | omega |
        (apply hw_fits; unfold lptwyWordBound; omega))
      [lptwySetupBlockCode, hm1, hm2, hm3, hm4, hlt, hblk_eq]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩

private theorem lptwySetupCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w lptwySetupCode (Data.init (encodeLptwyInput d reps sys)) y 60 ∧
      LptwyFrame d reps sys y ∧ y.regs LptwyReg.repIdx = 0 ∧ y.regs LptwyReg.foundReg = 0 := by
  have hm0 : (Data.init (encodeLptwyInput d reps sys) : Data 38).mem 0 = 4 + sys.syntaxSize :=
    length_encodeLptwyInput d reps sys
  have hsys_mem : HoldsList 5 (encodePolys sys)
      (Data.init (encodeLptwyInput d reps sys) : Data 38).mem := by
    have hin := Block.holdsList_init (r := 38) (encodeLptwyInput d reps sys)
    simp only [encodeLptwyInput, holdsList_cons_iff] at hin
    exact hin.right.right.right.right
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have h2pow := two_pow_n2_le_two_pow_n1 n d
  have h2mul := two_mul_lptwyBlock_le n d
  have hB_le : 2 ^ (n - lptwyBlock n d - lptwyBlock n d) ≤ 2 ^ (n - lptwyBlock n d) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hshl1 : 1 <<< (n - lptwyBlock n d) = 2 ^ (n - lptwyBlock n d) := by
    simp only [Nat.shiftLeft_eq, one_mul]
  have hshl2 : 1 <<< lptwyBlock n d = 2 ^ lptwyBlock n d := by
    simp only [Nat.shiftLeft_eq, one_mul]
  have hshlb : 1 <<< (n - lptwyBlock n d - lptwyBlock n d) =
      2 ^ (n - lptwyBlock n d - lptwyBlock n d) := by
    simp only [Nat.shiftLeft_eq, one_mul]
  have hw_fits : ∀ v, v ≤ lptwyWordBound d reps sys → Fits w v := fun _ hv => hw.of_le hv
  have hvals : 4 + sys.syntaxSize + 1 = lptwyValsBase sys := by
    unfold lptwyValsBase
    omega
  have hrbase : lptwyValsBase sys + m = lptwyRBase sys := rfl
  have hgbase : lptwyRBase sys + (lptwyBlock n d + 3) * m = lptwyGBase d sys := rfl
  have htblbase : lptwyGBase d sys + 2 ^ lptwyBlock n d = lptwyTblBase d sys := rfl
  have hvotesbase : lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d) = lptwyVotesBase d sys := rfl
  have ht_eq : lptwyBlock n d + lptwyBlock n d + 1 = 2 * lptwyBlock n d + 1 := by omega
  refine WP.exists_execWithin (w := w) (c := lptwySetupCode) ?_
  dsimp only [lptwySetupCode]
  apply WP.seq
  refine WP.of_spec (lptwySetupBlockCode_spec sys hw)
    fun s ⟨hs0, hs1, hsn, hsd, hsm, hsreps, hsn2, hsmem⟩ => ?_
  have hsm0 : s.mem 0 = 4 + sys.syntaxSize := hsmem ▸ hm0
  wram_exec (disch := first | assumption | fits | omega |
      (apply hw_fits; unfold lptwyWordBound; omega))
    [lptwySetupTailCode, hs0, hs1, hsn, hsd, hsm, hsreps, hsn2, hsm0, hshl1, hshl2, hshlb,
      hvals, hrbase, hgbase, htblbase, hvotesbase, ht_eq]
  refine ⟨⟨by wram_simp [hs0], by wram_simp [hs1], by wram_simp [hsn], by wram_simp [hsd],
     by wram_simp [hsm], by wram_simp [hsreps], by wram_simp, by wram_simp [hsn2],
     by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
     by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
     by wram_simp, by wram_simp, by wram_simp, fun j => by
       simpa only [Block.read, Data.set_mem, hsmem] using hsys_mem j⟩,
    by wram_simp, by wram_simp⟩

/-- Structured randomized execution law of `lptwyCode` from
`Data.init (encodeLptwyInput d reps sys)`. -/
theorem lptwyCode_law {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ExecRandLaw w lptwyCode (Data.init (encodeLptwyInput d reps sys))
      (fun y => y.regs LptwyReg.foundReg = (decide (y.regs LptwyReg.foundReg = 1)).toNat)
      (lptwyWordRAMTime d reps sys - 1) (lptwyRandCalls (n := n) (m := m) d reps)
      (fun y => decide (y.regs LptwyReg.foundReg = 1))
      (lptwyAmplifiedPMF reps d sys) := by
  obtain ⟨y0, hy0, hframe0, hrep0, hfound0⟩ := lptwySetupCode_spec sys hw
  have hloop := roundsLoop_law sys hw reps 0 false y0 (by omega) hframe0 hrep0 hfound0
  have hseq := ExecRandLaw.seq_det hy0 hloop
  refine (hseq.congr_law ?_).mono (fun _ h => h.right) ?_ (by unfold lptwyRandCalls; ring_nf; omega)
  · unfold lptwyAmplifiedPMF
    congr 1 with ωs : 1
    simp only [Bool.false_or, Nat.zero_le, true_and]
  · unfold lptwyWordRAMTime
    omega

private theorem randBitsBounded_lptwyProgram {w n m d reps T : ℕ}
    (sys : F2PolySystem n m) (hw : Fits w (lptwyWordBound d reps sys))
    (hT : lptwyWordRAMTime d reps sys ≤ T) :
    RandBitsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
      (lptwyRandCalls (n := n) (m := m) d reps) := by
  obtain ⟨y0, ⟨t0, ht0, he0⟩, hframe0, hrep0, hfound0⟩ := lptwySetupCode_spec sys hw
  obtain ⟨ml, hml, hql, hsupl, -⟩ :=
    roundsLoop_law sys hw reps 0 false y0 (by omega) hframe0 hrep0 hfound0
  have hseq : ExecRand w lptwyCode (Data.init (encodeLptwyInput d reps sys))
      ((fun z => (z.fst, t0 + z.snd)) <$> ml) := he0.seqRand hml
  have hrun := hseq.runRand_program LptwyReg.foundReg (T := T) fun z hz => by
    obtain ⟨z0, hz0, rfl⟩ := Cslib.OracleComp.mem_supportWith_map_iff.mp hz
    have hbound := (hsupl z0 hz0).right
    unfold lptwyWordRAMTime at hT
    omega
  have ⟨hpres, huses⟩ : roundsLoop.Preserves LptwyReg.one ∧
      roundsLoop.usesRandSrc LptwyReg.one = true := by
    unfold roundsLoop roundBody roundVerifyCode zeroVotesCode copyLoop copyBody sampleRCode
      sampleGCode sampleBits copyDetCode fillTblCode fillTblXBody fillTblYBody popcountCode
      popcountBody evalSysCode evalPolyBody evalMonoBody evalLitBody evalFRCode evalFRRowBody
      evalFRColBody f2FmtSub f2FmtOuterBody f2FmtMidBody f2FmtInnerBody maskLowDegCode accVotesCode
      verifyScanCode verifyXBody verifyYBody
    decide
  have hsat_ml : Cslib.OracleComp.QueriesSatisfy (· = 1) ml :=
    hml.queriesSatisfy_eq_of_usesRandSrc hframe0.one_eq hpres huses
  have hql' : ml.IsQueryBounded (lptwyRandCalls (n := n) (m := m) d reps) :=
    hql.mono (by unfold lptwyRandCalls; ring_nf; omega)
  have hcost_ml : Cslib.OracleComp.IsCostBounded unifBitCost ml
      (lptwyRandCalls (n := n) (m := m) d reps) := by
    have hmul := Cslib.OracleComp.IsQueryBounded.isCostBounded_mul
      (cost := unifBitCost) (c := 1) (p := (· = 1)) hql' hsat_ml
      fun u hu => by subst hu; decide
    simpa only [Nat.mul_one] using hmul
  simpa only [RandBitsBounded, lptwyProgram, State.init, hrun, Functor.map_map,
    Cslib.OracleComp.isCostBounded_map_iff] using hcost_ml

/-- **End-to-end randomized Word-RAM specification of the LPTWY `GF(2)` degree-`d` polynomial-system
`SAT` algorithm:** at any word width `w` satisfying `Fits w (lptwyWordBound d reps sys)` and fuel
`T ≥ lptwyWordRAMTime d reps sys`:

1. every execution path halts cleanly within `T` instructions (`RandHaltsWithin`);
2. every path makes at most `lptwyRandCalls d reps` `rand` calls (`RandCallsBounded`) and consumes
   at most `lptwyRandCalls d reps` entropy bits (`RandBitsBounded`);
3. the acceptance observation `RandCfg.accepts` has exact distribution
   `lptwyAmplifiedPMF reps d sys`. -/
theorem lptwyProgram_spec {w n m d reps T : ℕ} (sys : F2PolySystem n m)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    RandHaltsWithin w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T ∧
      RandCallsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
        (lptwyRandCalls (n := n) (m := m) d reps) ∧
      RandBitsBounded w lptwyProgram (State.init (encodeLptwyInput d reps sys)) T
        (lptwyRandCalls (n := n) (m := m) d reps) ∧
      (evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts =
        lptwyAmplifiedPMF reps d sys := by
  have hTpos : 1 ≤ lptwyWordRAMTime d reps sys := by
    unfold lptwyWordRAMTime
    omega
  obtain ⟨hhalt, hcalls, -, hlaw⟩ :=
    (lptwyCode_law sys hw).program LptwyReg.foundReg (T' := T) (by omega)
      RandCfg.accepts (fun _ _ => rfl)
  exact ⟨hhalt, hcalls, randBitsBounded_lptwyProgram sys hw hT, hlaw⟩

/-- **Zero false positives on the randomized Word RAM:** when `sys` is unsatisfiable, `lptwyProgram`
rejects with probability `1`. -/
theorem lptwyProgram_reject_of_not_satisfiable {w n m d reps T : ℕ}
    {sys : F2PolySystem n m} (hunsat : ¬ sys.IsSatisfiable)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    (evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts =
      PMF.pure false := by
  rw [(lptwyProgram_spec sys hw hT).right.right.right,
    lptwyAmplifiedPMF_false_of_not_satisfiable reps hunsat]

/-- **Certified detection probability (`≥ 1 - (5 / 8) ^ reps`, in particular `≥ 3 / 8` for
`reps = 1`) on the randomized Word RAM:** when `sys` is satisfiable and satisfies
`sys.degreeBound d`, `lptwyProgram` accepts with probability at least `1 - (5 / 8) ^ reps`. -/
theorem lptwyProgram_accept_ge_of_satisfiable {w n m d reps T : ℕ}
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable)
    (hw : Fits w (lptwyWordBound d reps sys)) (hT : lptwyWordRAMTime d reps sys ≤ T) :
    1 - (5 / 8 : ℝ≥0∞) ^ reps ≤
      ((evalRand w lptwyProgram T (State.init (encodeLptwyInput d reps sys))).map RandCfg.accepts)
        true := by
  rw [(lptwyProgram_spec sys hw hT).right.right.right]
  exact lptwyAmplifiedPMF_true_ge_of_satisfiable reps hdeg hsat

/-- **Amplified detection probability (`≥ 1 - 2 ^ (-k)`) on the randomized Word RAM:** running
`2 * k` rounds of `lptwyProgram` on a satisfiable degree-`≤ d` system accepts with probability at
least `1 - 2 ^ (-k)`. -/
theorem lptwyProgram_accept_two_mul_ge_of_satisfiable {w n m d k T : ℕ}
    {sys : F2PolySystem n m} (hdeg : sys.degreeBound d) (hsat : sys.IsSatisfiable)
    (hw : Fits w (lptwyWordBound d (2 * k) sys)) (hT : lptwyWordRAMTime d (2 * k) sys ≤ T) :
    1 - (2⁻¹ : ℝ≥0∞) ^ k ≤
      ((evalRand w lptwyProgram T (State.init (encodeLptwyInput d (2 * k) sys))).map
        RandCfg.accepts) true := by
  rw [(lptwyProgram_spec sys hw hT).right.right.right]
  exact lptwyAmplifiedPMF_two_mul_ge_of_satisfiable k hdeg hsat

end WordRAM

end Cslib.Algorithms.SAT
