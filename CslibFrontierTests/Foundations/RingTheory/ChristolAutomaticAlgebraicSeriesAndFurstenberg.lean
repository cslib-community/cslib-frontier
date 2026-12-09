/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.RingTheory.ChristolAutomaticAlgebraicSeriesAndFurstenberg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Checked Witnesses and Axiom Guards for `ChristolAutomaticAlgebraicSeriesAndFurstenberg`

Exercises every public definition and theorem in `Cslib.RingTheory.ChristolAutomaticSeries` on
concrete prime-field, non-prime finite-field (`GaloisField 2 2`), and rational (`ℚ`) witnesses
(zero, polynomial, geometric, Thue–Morse, Rudin–Shapiro, cubic Baum–Sweet, Hadamard products,
unary Cartier closure, and the Fredholm characteristic chasm over `ZMod 2` versus `ZMod 3` and
`ℚ`, plus doubly-exponential and squares transcendence), with direct `rfl`/`decide` evaluation of
all exposed computable functions, top-level `assert_not_exists Real` / `assert_not_exists Complex`,
and `#guard_msgs` axiom checks on every public theorem.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.RingTheory.ChristolAutomaticAlgebraicSeriesAndFurstenberg

open Cslib.RingTheory.ChristolAutomaticSeries

/-! ### 1. Formal series ring, `@[simp]` coefficient laws, Frobenius dilation, and Cartier -/

example :
    (0 : FormalSeries (ZMod 2)).coeff 3 = 0 ∧
    (1 : FormalSeries (ZMod 2)).coeff 0 = 1 ∧
    (seriesX (R := ZMod 2) + seriesX).coeff 1 = 0 ∧
    (-seriesX (R := ZMod 2)).coeff 1 = 1 ∧
    (seriesX (R := ℚ) - 1).coeff 0 = -1 ∧
    (seriesX (R := ZMod 2) * seriesX).coeff 2 = 1 := by
  refine ⟨by simp only [formalSeries_coeff_zero],
    by simp only [formalSeries_coeff_one, ↓reduceIte],
    ?_, ?_, ?_, ?_⟩
  · simp only [formalSeries_coeff_add, seriesX, ↓reduceIte]; decide
  · simp only [formalSeries_coeff_neg, seriesX, ↓reduceIte]; decide
  · simp only [formalSeries_coeff_sub, formalSeries_coeff_one, seriesX,
      Nat.zero_ne_one, ↓reduceIte, zero_sub]
  · simp only [formalSeries_coeff_mul, seriesX]; decide

example :
    (polyToSeries (Polynomial.X : Polynomial ℚ)).coeff 1 = 1 ∧
    polyToSeries (Polynomial.X : Polynomial ℚ) = seriesX ∧
    Function.Injective (polyToSeries (R := ℚ)) := by
  obtain ⟨hcoeff, hX, hinj⟩ := polyToSeries_spec (R := ℚ)
  refine ⟨?_, hX, hinj⟩
  rw [hcoeff]
  exact Polynomial.coeff_X_one

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    tmSeries ^ (Fintype.card (ZMod 2) ^ 1) = seriesDilate (Fintype.card (ZMod 2) ^ 1) tmSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact formalSeries_pow_card_pow_eq_dilate tmSeries 1

example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (fredholmSeries (ZMod 3)) ^ (Fintype.card (ZMod 3) ^ 2) =
      seriesDilate (Fintype.card (ZMod 3) ^ 2) (fredholmSeries (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact formalSeries_pow_card_pow_eq_dilate (fredholmSeries (ZMod 3)) 2

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let q := Fintype.card (ZMod 2)
    tmSeries = ∑ r ∈ Finset.range q, seriesX ^ r * cartierOp q r tmSeries ^ q ∧
    cartierOp q 1 (tmSeries ^ q * baumSweetSeries) = tmSeries * cartierOp q 1 baumSweetSeries ∧
    cartierOp q 1 (cartierIter q 2 3 baumSweetSeries) =
      cartierIter q 3 (q ^ 2 * 1 + 3) baumSweetSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hsec, -, hsemi, hiter⟩ := cartierOp_section_semilinear_and_iter (F := ZMod 2)
  have h1lt : 1 < Fintype.card (ZMod 2) := by rw [ZMod.card]; omega
  exact ⟨hsec tmSeries, hsemi 1 h1lt tmSeries baumSweetSeries,
    hiter 2 3 1 baumSweetSeries⟩

/-! ### 2. Base-`q` LSD digits, automata, Ore normalization, Christol 4-way, and `𝔽_4` -/

example :
    natDigitsLSD 2 (le_refl 2) 0 = [] ∧
    natDigitsLSD 2 (le_refl 2) 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩] ∧
    (let ds := natDigitsLSD 3 (by omega) 14
      ∑ i : Fin ds.length, (ds[i.val]).val * 3 ^ i.val = 14) := by
  have h3 := natDigitsLSD_spec 3 (by omega)
  exact ⟨rfl, by decide, h3.right.right 14⟩

example :
    let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 3) :=
      { start := 0
        step := fun s d =>
          if s.val = 0 then if d.val = 0 then 1 else 0
          else if s.val = 1 then if d.val = 0 then 0 else 2
          else 2
        out := fun s => if s.val = 2 then 0 else 1
        zero_out := fun ⟨s, hs⟩ => by
          interval_cases s <;> rfl }
    A.step 0 ⟨0, by omega⟩ ≠ 0 ∧
    A.evalDigits [⟨1, by omega⟩] = 1 ∧
    A.evalDigits [⟨0, by omega⟩, ⟨1, by omega⟩] = 0 ∧
    A.evalDigits ([⟨1, by omega⟩] ++ List.replicate 3 ⟨0, by omega⟩) =
      A.evalDigits [⟨1, by omega⟩] ∧
    A.evalDigits ([⟨0, by omega⟩, ⟨1, by omega⟩] ++ List.replicate 4 ⟨0, by omega⟩) =
      A.evalDigits [⟨0, by omega⟩, ⟨1, by omega⟩] := by
  intro A
  exact ⟨by decide, rfl, rfl,
    A.evalDigits_append_zeros [⟨1, by omega⟩] 3,
    A.evalDigits_append_zeros [⟨0, by omega⟩, ⟨1, by omega⟩] 4⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    baumSweetSeries ≠ 0 ∧
    ∃ (m : ℕ) (c : Fin (m + 1) → Polynomial (ZMod 2)),
      c 0 ≠ 0 ∧
      ∑ i : Fin (m + 1),
        polyToSeries (c i) * baumSweetSeries ^ (Fintype.card (ZMod 2) ^ i.val) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hbs0, -, -, hB, -, -, -, -⟩ := baumSweetSeries_cubic_algebraic_and_not_quadratic
  have hne : baumSweetSeries ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : FormalSeries (ZMod 2) => f.coeff 0) h0
    simp only [baumSweetSeries, formalSeries_coeff_zero, hbs0] at hc
    exact one_ne_zero hc
  have htwo : (2 : FormalSeries (ZMod 2)) = 0 := by
    ext n
    rw [show (2 : FormalSeries (ZMod 2)) = 1 + 1 from one_add_one_eq_two.symm]
    simp only [formalSeries_coeff_add, formalSeries_coeff_one, formalSeries_coeff_zero]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; decide
    · simp only [hn, ↓reduceIte, add_zero]
  have hsq : ∀ a b : FormalSeries (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := add_sq a b
      _ = a ^ 2 + 0 * a * b + b ^ 2 := by rw [htwo]
      _ = a ^ 2 + b ^ 2 := by rw [zero_mul, zero_mul, add_zero]
  have hB2 :
      baumSweetSeries ^ 8 + seriesX ^ 2 * baumSweetSeries ^ 4 + baumSweetSeries ^ 2 = 0 := by
    have h0 := congrArg (fun s : FormalSeries (ZMod 2) => s ^ 2) hB
    rw [zero_pow (by norm_num : 2 ≠ 0), hsq, hsq, mul_pow, ← pow_mul, ← pow_mul] at h0
    exact h0
  have hX : polyToSeries (Polynomial.X : Polynomial (ZMod 2)) = seriesX :=
    (polyToSeries_spec (R := ZMod 2)).right.left
  have hore : IsOreAlgebraicSeries baumSweetSeries := by
    refine ⟨3, fun i =>
      if i.val = 0 then 0 else if i.val = 1 then 1
      else if i.val = 2 then Polynomial.X ^ 2 else 1, ⟨3, ?_⟩, ?_⟩
    · intro h0
      exact one_ne_zero h0
    · rw [Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, Nat.one_ne_zero, ↓reduceIte, map_zero, zero_mul,
        zero_add, map_one, one_mul, map_pow, hX, ZMod.card]
      norm_num
      rw [add_comm _ (baumSweetSeries ^ 8), add_comm (baumSweetSeries ^ 2), ← add_assoc]
      exact hB2
  exact ⟨hne, isOreAlgebraicSeries_exists_coeff_zero_ne_zero hore⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let q := Fintype.card (ZMod 2)
    let hq : 2 ≤ q := Fintype.one_lt_card
    IsOreAlgebraicSeries tmSeries ∧
    (seriesQKernel q tmSeries).Finite ∧
    IsQAutomatic q hq tmSeries.coeff := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 := christol_four_way_algebraic_iff tmSeries
  obtain ⟨-, -, -, halg, -, -⟩ := tmSeries_algebraic_and_not_rational
  have hore := h4.left.mp halg
  have hfin := h4.right.left.mp hore
  have hauto := h4.right.right.right.mp halg
  exact ⟨hore, hfin, hauto⟩

/-- Non-prime finite-field witness over `𝔽_4 = GaloisField 2 2` (`q = 2^2 = 4`) exercising
Frobenius dilation, Cartier section/semi-linearity at `r = 3`, unary Cartier closure, Christol
four-way equivalence, and Furstenberg Hadamard closure. -/
example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let q := Fintype.card (GaloisField 2 2)
    let hq : 2 ≤ q := Fintype.one_lt_card
    let geom4 : FormalSeries (GaloisField 2 2) := ⟨fun _ => 1⟩
    q = 4 ∧
    geom4 ^ q = seriesDilate q geom4 ∧
    cartierOp q 3 (geom4 ^ q * geom4) = geom4 * cartierOp q 3 geom4 ∧
    IsAlgebraicSeries (cartierOp q 3 geom4) ∧
    IsOreAlgebraicSeries geom4 ∧
    (seriesQKernel q geom4).Finite ∧
    IsQAutomatic q hq geom4.coeff ∧
    IsAlgebraicSeries (hadamardMul geom4 geom4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  set q := Fintype.card (GaloisField 2 2)
  have hcard : q = 4 := by
    have hnat : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by omega)
    rw [Nat.card_eq_fintype_card] at hnat
    simpa only [q] using hnat.trans (by norm_num)
  have h3lt : 3 < q := by omega
  let geom4 : FormalSeries (GaloisField 2 2) := ⟨fun _ => 1⟩
  have hper : IsEventuallyPeriodicSeq geom4.coeff := ⟨0, 1, le_refl 1, fun _ _ => rfl⟩
  have hiff := isRationalSeries_iff_eventuallyPeriodic geom4
  have halg : IsAlgebraicSeries geom4 := hiff.right (hiff.left.mpr hper)
  have hdil : geom4 ^ q = seriesDilate q geom4 := by
    simpa only [pow_one] using formalSeries_pow_card_pow_eq_dilate geom4 1
  have hsemi :=
    (cartierOp_section_semilinear_and_iter (F := GaloisField 2 2)).right.right.left 3 h3lt
      geom4 geom4
  have hcart : IsAlgebraicSeries (cartierOp q 3 geom4) :=
    isAlgebraicSeries_cartierOp halg 3 h3lt
  have h4 := christol_four_way_algebraic_iff geom4
  have hore := h4.left.mp halg
  have hfin := h4.right.left.mp hore
  have hauto := h4.right.right.right.mp halg
  have hhad := (furstenberg_hadamard_and_pointwise_algebraic halg halg).left
  exact ⟨hcard, hdil, hsemi, hcart, hore, hfin, hauto, hhad⟩

/-! ### 3. Furstenberg closure, arbitrary-field ring closure, rationality, and gallery -/

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries (hadamardMul tmSeries baumSweetSeries) ∧
    IsAlgebraicSeries ⟨fun n => tmSeries.coeff n + rudinShapiroSeries.coeff n⟩ ∧
    IsAlgebraicSeries (cartierOp (Fintype.card (ZMod 2)) 1 baumSweetSeries) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, htm, -, -⟩ := tmSeries_algebraic_and_not_rational
  obtain ⟨-, -, -, -, hbs, -, -, -⟩ := baumSweetSeries_cubic_algebraic_and_not_quadratic
  obtain ⟨-, -, -, hrs, -, -⟩ := rudinShapiroSeries_algebraic_and_not_rational
  have hf1 := furstenberg_hadamard_and_pointwise_algebraic htm hbs
  have hf2 := furstenberg_hadamard_and_pointwise_algebraic htm hrs
  have h1lt : 1 < Fintype.card (ZMod 2) := by rw [ZMod.card]; omega
  exact ⟨hf1.left, hf2.right (· + ·), isAlgebraicSeries_cartierOp hbs 1 h1lt⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries (polyToSeries (Polynomial.X : Polynomial (ZMod 2))) ∧
    IsAlgebraicSeries (tmSeries + baumSweetSeries) ∧
    IsAlgebraicSeries (-tmSeries) ∧
    IsAlgebraicSeries (tmSeries * baumSweetSeries) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hring := isAlgebraicSeries_ring_closure (F := ZMod 2)
  obtain ⟨-, -, -, htm, -, -⟩ := tmSeries_algebraic_and_not_rational
  obtain ⟨-, -, -, -, hbs, -, -, -⟩ := baumSweetSeries_cubic_algebraic_and_not_quadratic
  have hcl := hring.right tmSeries baumSweetSeries htm hbs
  exact ⟨hring.left Polynomial.X, hcl.left, hcl.right.left, hcl.right.right⟩

/-- Characteristic-zero (`ℚ`) witness for arbitrary-field ring closure on the non-polynomial
geometric series `∑ X^n` and `polyToSeries X`. -/
example :
    let geomQ : FormalSeries ℚ := ⟨fun _ => 1⟩
    IsAlgebraicSeries (polyToSeries (Polynomial.X : Polynomial ℚ)) ∧
    IsAlgebraicSeries (geomQ + polyToSeries Polynomial.X) ∧
    IsAlgebraicSeries (-geomQ) ∧
    IsAlgebraicSeries (geomQ * polyToSeries Polynomial.X) := by
  let geomQ : FormalSeries ℚ := ⟨fun _ => 1⟩
  have hring := isAlgebraicSeries_ring_closure (F := ℚ)
  have hX_alg : IsAlgebraicSeries (polyToSeries (Polynomial.X : Polynomial ℚ)) :=
    hring.left Polynomial.X
  have hgeom_eq : (1 - seriesX (R := ℚ)) * geomQ = 1 := by
    ext n
    rw [sub_mul, one_mul, formalSeries_coeff_sub, formalSeries_coeff_mul, formalSeries_coeff_one]
    cases n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, seriesX, Nat.zero_ne_one,
        ↓reduceIte, zero_mul, sub_zero, geomQ]
    | succ m =>
      have hsum : ∑ i ∈ Finset.range (m + 2),
          (seriesX (R := ℚ)).coeff i * geomQ.coeff (m + 1 - i) = 1 := by
        rw [Finset.sum_eq_single 1]
        · simp only [seriesX, ↓reduceIte, one_mul, geomQ]
        · intro i _ hi
          simp only [seriesX, hi, ↓reduceIte, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      simp only [hsum, Nat.succ_ne_zero, ↓reduceIte, geomQ, sub_self]
  have hgeom_alg : IsAlgebraicSeries geomQ := by
    let P : Polynomial (Polynomial ℚ) :=
      Polynomial.C (1 - Polynomial.X) * Polynomial.X - Polynomial.C 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
        ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
      have h0c := congrArg (fun p => p.coeff 0) h1
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_zero,
        ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h0c
      exact one_ne_zero h0c
    refine ⟨P, hP_ne, ?_⟩
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_C, map_sub, map_one, (polyToSeries_spec (R := ℚ)).right.left, hgeom_eq,
      sub_self]
  have hcl := hring.right geomQ (polyToSeries Polynomial.X) hgeom_alg hX_alg
  exact ⟨hX_alg, hcl.left, hcl.right.left, hcl.right.right⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let geom : FormalSeries (ZMod 2) := ⟨fun _ => 1⟩
    IsRationalSeries geom ∧ IsAlgebraicSeries geom := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let geom : FormalSeries (ZMod 2) := ⟨fun _ => 1⟩
  have hper : IsEventuallyPeriodicSeq geom.coeff := ⟨0, 1, le_refl 1, fun _ _ => rfl⟩
  have hiff := isRationalSeries_iff_eventuallyPeriodic geom
  have hrat := hiff.left.mpr hper
  exact ⟨hrat, hiff.right hrat⟩

example :
    tmBit 0 = 0 ∧ tmBit 1 = 1 ∧ tmBit 2 = 1 ∧ tmBit 3 = 0 ∧ tmSeries.coeff 6 = 0 ∧
    (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX = 0 ∧
    ¬ IsRationalSeries tmSeries := by
  obtain ⟨-, -, hquad, -, -, hnot_rat⟩ := tmSeries_algebraic_and_not_rational
  exact ⟨by decide, by decide, by decide, by decide, by decide, hquad, hnot_rat⟩

example :
    rudinShapiroBit 0 = 0 ∧ rudinShapiroBit 3 = 1 ∧ rudinShapiroBit 6 = 1 ∧
    rudinShapiroBit 7 = 0 ∧ rudinShapiroSeries.coeff 3 = 1 ∧
    (1 + seriesX) ^ 5 * rudinShapiroSeries ^ 2 + (1 + seriesX) ^ 4 * rudinShapiroSeries +
      seriesX ^ 3 = 0 ∧
    ¬ IsRationalSeries rudinShapiroSeries := by
  obtain ⟨-, -, hquad, -, -, hnot_rat⟩ := rudinShapiroSeries_algebraic_and_not_rational
  exact ⟨by decide, by decide, by decide, by decide, by decide, hquad, hnot_rat⟩

example :
    baumSweetBit 0 = 1 ∧ baumSweetBit 1 = 1 ∧ baumSweetBit 2 = 0 ∧ baumSweetBit 3 = 1 ∧
    baumSweetBit 4 = 1 ∧ baumSweetSeries.coeff 5 = 0 ∧
    baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1 = 0 ∧
    evalSeriesPoly (Polynomial.X ^ 2 + 1) baumSweetSeries ≠ 0 := by
  obtain ⟨-, -, hcubic, -, -, -, -, hnot_deg2⟩ := baumSweetSeries_cubic_algebraic_and_not_quadratic
  have hP_ne : (Polynomial.X ^ 2 + 1 : Polynomial (Polynomial (ZMod 2))) ≠ 0 := by
    intro hzero
    have h2c := congrArg (fun q => q.coeff 2) hzero
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, add_zero] at h2c
    exact one_ne_zero h2c
  have hP_deg : (Polynomial.X ^ 2 + 1 : Polynomial (Polynomial (ZMod 2))).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_one]; omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcubic, hnot_deg2 _ hP_ne hP_deg⟩

example :
    isPowTwo 8 = true ∧ isPowTwo 6 = false ∧
    isDoubleExpTwo 16 = true ∧ isDoubleExpTwo 8 = false ∧
    isNatSquare 9 = true ∧ isNatSquare 10 = false ∧
    (fredholmSeries (ZMod 2)).coeff 8 = 1 ∧
    doubleExpSeries.coeff 16 = 1 ∧
    squaresSeries.coeff 9 = 1 ∧
    IsAlgebraicSeries (fredholmSeries (ZMod 2)) ∧
    ¬ IsAlgebraicSeries (fredholmSeries (ZMod 3)) ∧
    ¬ IsAlgebraicSeries (fredholmSeries ℚ) ∧
    ¬ IsAlgebraicSeries doubleExpSeries ∧
    ¬ IsAlgebraicSeries squaresSeries := by
  obtain ⟨-, -, -, -, hfred2_alg, -, hfred3_tr, hfredQ_tr, hdexp_tr, hsq_tr⟩ :=
    fredholm_chasm_and_transcendental_gallery
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfred2_alg, hfred3_tr, hfredQ_tr, hdexp_tr, hsq_tr⟩

/-! ### 4. Standard-axiom verification on every public theorem -/

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_coeff_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_coeff_zero

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_coeff_one'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_coeff_one

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_coeff_add'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_coeff_add

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_coeff_neg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_coeff_neg

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_coeff_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_coeff_sub

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_coeff_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_coeff_mul

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.polyToSeries_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polyToSeries_spec

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_pow_card_pow_eq_dilate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalSeries_pow_card_pow_eq_dilate

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.cartierOp_section_semilinear_and_iter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cartierOp_section_semilinear_and_iter

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.natDigitsLSD_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms natDigitsLSD_spec

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalDigits_append_zeros'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteLSDAutomaton.evalDigits_append_zeros

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.isOreAlgebraicSeries_exists_coeff_zero_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOreAlgebraicSeries_exists_coeff_zero_ne_zero

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.christol_four_way_algebraic_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms christol_four_way_algebraic_iff

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.furstenberg_hadamard_and_pointwise_algebraic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms furstenberg_hadamard_and_pointwise_algebraic

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_cartierOp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isAlgebraicSeries_cartierOp

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_ring_closure'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isAlgebraicSeries_ring_closure

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.isRationalSeries_iff_eventuallyPeriodic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isRationalSeries_iff_eventuallyPeriodic

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.tmSeries_algebraic_and_not_rational'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tmSeries_algebraic_and_not_rational

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroSeries_algebraic_and_not_rational'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rudinShapiroSeries_algebraic_and_not_rational

/-- info:
  'Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries_cubic_algebraic_and_not_quadratic'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baumSweetSeries_cubic_algebraic_and_not_quadratic

/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.fredholm_chasm_and_transcendental_gallery'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fredholm_chasm_and_transcendental_gallery

end CslibFrontierTests.Foundations.RingTheory.ChristolAutomaticAlgebraicSeriesAndFurstenberg
