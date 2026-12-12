/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.RingTheory.ChristolAutomaticAlgebraicSeriesAndFurstenberg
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
and a choice-free `#print axioms` guard on `FiniteLSDAutomaton.evalDigits_append_zeros`.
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
  · simp only [formalSeries_coeff_add, seriesX, ↓reduceIte]
    decide
  · simp only [formalSeries_coeff_neg, seriesX, ↓reduceIte]
    decide
  · simp only [formalSeries_coeff_sub, formalSeries_coeff_one, seriesX,
      Nat.zero_ne_one, ↓reduceIte, zero_sub]
  · simp only [formalSeries_coeff_mul, seriesX]
    decide

example :
    (polyToSeries (Polynomial.X : Polynomial ℚ)).coeff 1 = 1 ∧
    polyToSeries (Polynomial.X : Polynomial ℚ) = seriesX ∧
    Function.Injective (polyToSeries (R := ℚ)) := by
  have hspec := polyToSeries_spec (R := ℚ)
  refine ⟨?_, hspec.map_X, hspec.injective⟩
  rw [hspec.coeff]
  exact Polynomial.coeff_X_one

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    tmSeries ^ (Fintype.card (ZMod 2) ^ 1) =
      seriesDilate (Fintype.card (ZMod 2) ^ 1) (Nat.one_le_pow 1 _ Fintype.card_pos) tmSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact formalSeries_pow_card_pow_eq_dilate tmSeries 1

example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (fredholmSeries (ZMod 3)) ^ (Fintype.card (ZMod 3) ^ 2) =
      seriesDilate (Fintype.card (ZMod 3) ^ 2) (Nat.one_le_pow 2 _ Fintype.card_pos)
        (fredholmSeries (ZMod 3)) := by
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
  have hcart := cartierOp_section_semilinear_and_iter (F := ZMod 2)
  have h1lt : 1 < Fintype.card (ZMod 2) := by
    rw [ZMod.card]
    omega
  exact ⟨hcart.section_sum tmSeries, hcart.semilinear 1 h1lt tmSeries baumSweetSeries,
    hcart.comp_iter 2 3 1 baumSweetSeries⟩

/-! ### 2. Base-`q` LSD digits, automata, Ore normalization, Christol 4-way, and `𝔽_4` -/

example :
    natDigitsLSD 2 (le_refl 2) 0 = [] ∧
    natDigitsLSD 2 (le_refl 2) 6 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩] ∧
    (let ds := natDigitsLSD 3 (by omega) 14
      ∑ i : Fin ds.length, (ds[i.val]).val * 3 ^ i.val = 14) := by
  have h3 := natDigitsLSD_spec 3 (by omega)
  exact ⟨rfl, by decide, h3.eval_eq 14⟩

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
  have hbs := baumSweetSeries_cubic_and_automatic
  have hne : baumSweetSeries ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : FormalSeries (ZMod 2) => f.coeff 0) h0
    simp only [baumSweetSeries, formalSeries_coeff_zero, hbs.bit_zero] at hc
    exact one_ne_zero hc
  have htwo : (2 : FormalSeries (ZMod 2)) = 0 := by
    ext n
    rw [show (2 : FormalSeries (ZMod 2)) = 1 + 1 from one_add_one_eq_two.symm]
    simp only [formalSeries_coeff_add, formalSeries_coeff_one, formalSeries_coeff_zero]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      decide
    · simp only [hn, ↓reduceIte, add_zero]
  have hsq : ∀ a b : FormalSeries (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := add_sq a b
      _ = a ^ 2 + 0 * a * b + b ^ 2 := by rw [htwo]
      _ = a ^ 2 + b ^ 2 := by rw [zero_mul, zero_mul, add_zero]
  have hB2 :
      baumSweetSeries ^ 8 + seriesX ^ 2 * baumSweetSeries ^ 4 + baumSweetSeries ^ 2 = 0 := by
    have h0 := congrArg (fun s : FormalSeries (ZMod 2) => s ^ 2) hbs.ore_eq
    rw [zero_pow (by norm_num : 2 ≠ 0), hsq, hsq, mul_pow, ← pow_mul, ← pow_mul] at h0
    exact h0
  have hX : polyToSeries (Polynomial.X : Polynomial (ZMod 2)) = seriesX :=
    (polyToSeries_spec (R := ZMod 2)).map_X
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
  have halg := tmSeries_algebraic_and_not_rational.isAlgebraic
  have hore := h4.algebraic_iff_ore.mp halg
  have hfin := h4.ore_iff_finite_qKernel.mp hore
  have hauto := h4.algebraic_iff_automatic.mp halg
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
    geom4 ^ q = seriesDilate q (by omega) geom4 ∧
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
  have hrat : IsRationalSeries geom4 := (isRationalSeries_iff_eventuallyPeriodic geom4).mpr hper
  have halg : IsAlgebraicSeries geom4 := isAlgebraicSeries_of_isRationalSeries hrat
  have hdil : geom4 ^ q = seriesDilate q (by omega) geom4 := by
    simpa only [pow_one] using formalSeries_pow_card_pow_eq_dilate geom4 1
  have hsemi :=
    (cartierOp_section_semilinear_and_iter (F := GaloisField 2 2)).semilinear 3 h3lt geom4 geom4
  have hcart : IsAlgebraicSeries (cartierOp q 3 geom4) :=
    isAlgebraicSeries_cartierOp halg 3 h3lt
  have h4 := christol_four_way_algebraic_iff geom4
  have hore := h4.algebraic_iff_ore.mp halg
  have hfin := h4.ore_iff_finite_qKernel.mp hore
  have hauto := h4.algebraic_iff_automatic.mp halg
  have hhad := (furstenberg_hadamard_and_pointwise_algebraic halg halg).left
  exact ⟨hcard, hdil, hsemi, hcart, hore, hfin, hauto, hhad⟩

/-! ### 3. Furstenberg closure, arbitrary-field ring closure, rationality, and gallery -/

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries (hadamardMul tmSeries baumSweetSeries) ∧
    IsAlgebraicSeries ⟨fun n => tmSeries.coeff n + rudinShapiroSeries.coeff n⟩ ∧
    IsAlgebraicSeries (cartierOp (Fintype.card (ZMod 2)) 1 baumSweetSeries) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htm := tmSeries_algebraic_and_not_rational.isAlgebraic
  have hbs := baumSweetSeries_cubic_and_automatic.isAlgebraic
  have hrs := rudinShapiroSeries_algebraic_and_not_rational.isAlgebraic
  have hf1 := furstenberg_hadamard_and_pointwise_algebraic htm hbs
  have hf2 := furstenberg_hadamard_and_pointwise_algebraic htm hrs
  have h1lt : 1 < Fintype.card (ZMod 2) := by
    rw [ZMod.card]
    omega
  exact ⟨hf1.left, hf2.right (· + ·), isAlgebraicSeries_cartierOp hbs 1 h1lt⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries (polyToSeries (Polynomial.X : Polynomial (ZMod 2))) ∧
    IsAlgebraicSeries (tmSeries + baumSweetSeries) ∧
    IsAlgebraicSeries (-tmSeries) ∧
    IsAlgebraicSeries (tmSeries * baumSweetSeries) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hring := isAlgebraicSeries_ring_closure (F := ZMod 2)
  have htm := tmSeries_algebraic_and_not_rational.isAlgebraic
  have hbs := baumSweetSeries_cubic_and_automatic.isAlgebraic
  exact ⟨hring.poly Polynomial.X, hring.add htm hbs, hring.neg htm, hring.mul htm hbs⟩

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
    hring.poly Polynomial.X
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
  have hgeom_rat : IsRationalSeries geomQ := by
    refine ⟨1, 1 - Polynomial.X, ?_, ?_⟩
    · intro h0
      have h0c := congrArg (fun p => p.coeff 0) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_zero,
        ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h0c
      exact one_ne_zero h0c
    · rw [map_sub, map_one, (polyToSeries_spec (R := ℚ)).map_X, hgeom_eq]
  have hgeom_alg : IsAlgebraicSeries geomQ := isAlgebraicSeries_of_isRationalSeries hgeom_rat
  exact ⟨hX_alg, hring.add hgeom_alg hX_alg, hring.neg hgeom_alg, hring.mul hgeom_alg hX_alg⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let geom : FormalSeries (ZMod 2) := ⟨fun _ => 1⟩
    IsRationalSeries geom ∧ IsAlgebraicSeries geom := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let geom : FormalSeries (ZMod 2) := ⟨fun _ => 1⟩
  have hper : IsEventuallyPeriodicSeq geom.coeff := ⟨0, 1, le_refl 1, fun _ _ => rfl⟩
  have hrat := (isRationalSeries_iff_eventuallyPeriodic geom).mpr hper
  exact ⟨hrat, isAlgebraicSeries_of_isRationalSeries hrat⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    tmBit 0 = 0 ∧ tmBit 1 = 1 ∧ tmBit 2 = 1 ∧ tmBit 3 = 0 ∧ tmSeries.coeff 6 = 0 ∧
    (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX = 0 ∧
    ¬ IsRationalSeries tmSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htm := tmSeries_algebraic_and_not_rational
  exact ⟨by decide, by decide, by decide, by decide, by decide, htm.quad_eq, htm.not_isRational⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rudinShapiroBit 0 = 0 ∧ rudinShapiroBit 3 = 1 ∧ rudinShapiroBit 6 = 1 ∧
    rudinShapiroBit 7 = 0 ∧ rudinShapiroSeries.coeff 3 = 1 ∧
    (1 + seriesX) ^ 5 * rudinShapiroSeries ^ 2 + (1 + seriesX) ^ 4 * rudinShapiroSeries +
      seriesX ^ 3 = 0 ∧
    ¬ IsRationalSeries rudinShapiroSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrs := rudinShapiroSeries_algebraic_and_not_rational
  exact ⟨by decide, by decide, by decide, by decide, by decide, hrs.quad_eq, hrs.not_isRational⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    baumSweetBit 0 = 1 ∧ baumSweetBit 1 = 1 ∧ baumSweetBit 2 = 0 ∧ baumSweetBit 3 = 1 ∧
    baumSweetBit 4 = 1 ∧ baumSweetSeries.coeff 5 = 0 ∧
    baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1 = 0 ∧
    ¬ IsRationalSeries baumSweetSeries ∧
    evalSeriesPoly (Polynomial.X ^ 2 + 1) baumSweetSeries ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbs := baumSweetSeries_cubic_and_automatic
  have hP_ne : (Polynomial.X ^ 2 + 1 : Polynomial (Polynomial (ZMod 2))) ≠ 0 := by
    intro hzero
    have h2c := congrArg (fun q => q.coeff 2) hzero
    have h20 : (2 : ℕ) ≠ 0 := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_zero] at h2c
    simp only [h20, ↓reduceIte, add_zero] at h2c
    exact one_ne_zero h2c
  have hP_deg : (Polynomial.X ^ 2 + 1 : Polynomial (Polynomial (ZMod 2))).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_one]
      omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hbs.cubic_eq, not_isRationalSeries_baumSweetSeries,
    baumSweetSeries_not_quadratic _ hP_ne hP_deg⟩

example :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    isPowTwo 8 = true ∧ isPowTwo 6 = false ∧
    isDoubleExpTwo 16 = true ∧ isDoubleExpTwo 8 = false ∧
    isNatSquare 9 = true ∧ isNatSquare 10 = false ∧
    (fredholmSeries (ZMod 2)).coeff 8 = 1 ∧
    doubleExpSeries.coeff 16 = 1 ∧
    squaresSeries.coeff 9 = 1 ∧
    (fredholmSeries (ZMod 2)) ^ 2 + fredholmSeries (ZMod 2) + seriesX = 0 ∧
    IsAlgebraicSeries (fredholmSeries (ZMod 2)) ∧
    ¬ IsRationalSeries (fredholmSeries (ZMod 2)) ∧
    ¬ IsAlgebraicSeries (fredholmSeries (ZMod 3)) ∧
    ¬ IsAlgebraicSeries (fredholmSeries ℚ) ∧
    ¬ IsAlgebraicSeries doubleExpSeries ∧
    ¬ IsAlgebraicSeries squaresSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fredholmSeries_zmod2_eq,
    isAlgebraicSeries_fredholmSeries_zmod2,
    not_isRationalSeries_fredholmSeries_zmod2,
    not_isAlgebraicSeries_fredholmSeries_zmod3,
    not_isAlgebraicSeries_fredholmSeries_rat,
    not_isAlgebraicSeries_doubleExpSeries,
    not_isAlgebraicSeries_squaresSeries⟩

/-! ### Constructive (choice-free) `#print axioms` guards -/

set_option linter.hashCommand false in
/-- info: 'Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalDigits_append_zeros'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteLSDAutomaton.evalDigits_append_zeros

/-- Positive non-field integral-domain witness (`ℤ`) for `IsRationalSeries` / `IsAlgebraicSeries`
and zero-divisor obstruction witness for `ZMod 4` (which lacks `[IsDomain (ZMod 4)]`). -/
example :
    let geomZ : FormalSeries ℤ := ⟨fun _ => 1⟩
    IsRationalSeries geomZ ∧ IsAlgebraicSeries geomZ ∧
    ((Polynomial.C (2 : ZMod 4) : Polynomial (ZMod 4)) ≠ 0 ∧
      polyToSeries (Polynomial.C (2 : ZMod 4)) * (⟨fun _ => (2 : ZMod 4)⟩ : FormalSeries (ZMod 4)) =
        0) ∧
    (seriesDilate 1 (by decide) (1 + seriesX : FormalSeries ℤ)).coeff 1 = 1 := by
  let geomZ : FormalSeries ℤ := ⟨fun _ => 1⟩
  have hgeom_eq : (1 - seriesX (R := ℤ)) * geomZ = 1 := by
    ext n
    rw [sub_mul, one_mul, formalSeries_coeff_sub, formalSeries_coeff_mul, formalSeries_coeff_one]
    cases n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, seriesX, Nat.zero_ne_one,
        ↓reduceIte, zero_mul, sub_zero, geomZ]
    | succ m =>
      have hsum : ∑ i ∈ Finset.range (m + 2),
          (seriesX (R := ℤ)).coeff i * geomZ.coeff (m + 1 - i) = 1 := by
        rw [Finset.sum_eq_single 1]
        · simp only [seriesX, ↓reduceIte, one_mul, geomZ]
        · intro i _ hi
          simp only [seriesX, hi, ↓reduceIte, zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      simp only [hsum, Nat.succ_ne_zero, ↓reduceIte, geomZ, sub_self]
  have hratZ : IsRationalSeries geomZ := by
    refine ⟨1, 1 - Polynomial.X, ?_, ?_⟩
    · intro h0
      have h0c := congrArg (fun p => p.coeff 0) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_zero,
        ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h0c
      exact one_ne_zero h0c
    · rw [map_sub, map_one, (polyToSeries_spec (R := ℤ)).map_X, hgeom_eq]
  have hzd : (Polynomial.C (2 : ZMod 4) : Polynomial (ZMod 4)) ≠ 0 ∧
      polyToSeries (Polynomial.C (2 : ZMod 4)) * (⟨fun _ => (2 : ZMod 4)⟩ : FormalSeries (ZMod 4)) =
        0 := by
    refine ⟨fun h => by
      have hc := congrArg (fun p => p.coeff 0) h
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
      exact absurd hc (by decide), ?_⟩
    ext n
    rw [formalSeries_coeff_mul, formalSeries_coeff_zero, Finset.sum_eq_zero]
    intro i _
    rw [(polyToSeries_spec (R := ZMod 4)).coeff, Polynomial.coeff_C]
    dsimp only
    split_ifs
    · decide
    · ring
  refine ⟨hratZ, isAlgebraicSeries_of_isRationalSeries hratZ, hzd, ?_⟩
  simp [seriesDilate, seriesX]

end CslibFrontierTests.Foundations.RingTheory.ChristolAutomaticAlgebraicSeriesAndFurstenberg
