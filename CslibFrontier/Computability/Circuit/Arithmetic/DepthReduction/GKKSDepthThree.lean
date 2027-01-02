/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.DepthFivePowering
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.FieldDescent
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.SaxenaDuality
import CslibFrontier.Foundations.Combinatorics.PartitionCount.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Catalecticant
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic-zero depth-three chasm, determinant upper bound, and `ΣΠΣ` converse

Assembles the Track A headline depth-three chasm theorems over every `[Field K] [CharZero K]`
(including `ℚ`, with no algebraic-closure requirement), combining `TavenasDepthFour.lean`,
`DepthFivePowering.lean`, `SaxenaDuality.lean`, and `FieldDescent.lean`:

1. **Base-field compilation**: `exists_depthThreeCircuit_of_depthFive_base` (GKKS Lemmas 4.8-4.9).
2. **Tavenas Cor. 1 / sharpened GKKS Thm. 1.1 (circuit part)**:
   `exists_depthThreeCircuit_of_circuit` and `exists_depthThreeCircuit_of_mem_VP`
   (`2 ^ (O(√(d * log₂((d + 2) * (s + 2)) * log₂(n + 2))))`; [Tavenas2015, §3 Cor. 1, p. 6;
   Abstract p. 1; Thm. 1 p. 5]; [GuptaKamathKayalSaptharishi2013, §1 Thm. 1.1 p. 4, §4.3.1]).
3. **Homogeneous-ABP step of GKKS Thm. 1.1 (ABP part) & determinant headline**:
   `exists_depthThreeCircuit_of_homogMatrixABP` (`2 ^ (O(√(d * log₂(m + 2) * log₂(n + 2))))`, a
   homogeneous-linear ABP step leaving non-homogeneous ABP homogenization open) and
   `exists_depthThreeCircuit_det` (`2 ^ (O(√d * log₂(d + 2)))` non-homogeneous depth-3 upper bound
   for `detFamily K`).
4. **Contrapositive circuit-lower-bound transfer**: `circuit_size_gt_of_depthThree_lower_bound` and
   `not_mem_VP_of_depthThree_lower_bound` (machine-uniformity PIT lifting, GKKS Thm. 5.3, is out of
   scope of this non-uniform formalization).
5. **GKKS §5.2 converse (`ΣΠΣ → Σ-^-Σ-^-Σ`) & powering variant**: `span_linearForm_pow_eq_top`,
   `exists_ellison_powering` (universal `(d + 1) ^ m` variant of GKKS Lemma 5.7 p. 15, leaving the
   tighter `(d + 1) ^ (m - 1)` exponent for `m ≥ 1` open; historical credit [Ellison1969]),
   `homogeneousComponent_shift_depthThreeTerm` (GKKS §5.2 Eq. (3) shifted-term partition expansion,
   p. 15, via Newton's identities rather than the Lemma 5.5 determinant),
   `exists_depthFivePoweringCircuit_of_depthThree`, and
   `exists_depthFivePoweringCircuit_of_depthThree_rpow`
   ([GuptaKamathKayalSaptharishi2013, §5.2 Lemma 5.6, pp. 14-16]).

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_depthFive_base`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_circuit`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_mem_VP`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_homogMatrixABP`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_det`,
  `Cslib.Circuits.Arithmetic.DepthReduction.circuit_size_gt_of_depthThree_lower_bound`,
  `Cslib.Circuits.Arithmetic.DepthReduction.not_mem_VP_of_depthThree_lower_bound`,
  `Cslib.Circuits.Arithmetic.DepthReduction.span_linearForm_pow_eq_top`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_ellison_powering`,
  `Cslib.Circuits.Arithmetic.DepthReduction.homogeneousComponent_shift_depthThreeTerm`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_depthThree`,
  `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthFivePoweringCircuit_of_depthThree_rpow`.

## References

* [A. Gupta, P. Kamath, N. Kayal, R. Saptharishi, *Arithmetic Circuits: A Chasm at Depth
  Three*][GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §1 Thm. 1.1 (p. 4; §3 p. 7),
  §4.3.1 Lemmas 4.8-4.9 (pp. 11-12), and §5.2 Lemmas 5.5-5.7 (pp. 14-16).
* [S. Tavenas, *Improved bounds for reduction to depth 4 and depth 3*][Tavenas2015],
  arXiv:1304.5777v2, §3 Thm. 1 (p. 5) and Cor. 1 (p. 6).
* [W. J. Ellison, *A 'Waring's problem' for homogeneous forms*][Ellison1969].
* Reuses `SPCircuit` (`CslibFrontier/Computability/Circuit/Arithmetic/SPCircuit.lean`, author:
  Karn Seth), `DepthThreeTerm`, `DepthThreeCircuit`, `DepthThreeCircuit.rename`, and
  `DepthThreeCircuit.toSPCircuit`
  (`CslibFrontier/Computability/Circuit/Arithmetic/DepthThreeFiniteField/RankSplitting.lean`,
  authors: Karn Seth, Sam Schlesinger), `Cslib.Circuits.DepthThree.Term`
  (`CslibFrontier/Computability/Circuit/Arithmetic/DepthThree.lean`, author: Aviv Bar Natan),
  `detFamily` and `detFamily_mem_VP`
  (`CslibFrontier/Computability/Circuit/Arithmetic/Determinant.lean`, authors: Paul Cadman, Samuel
  Schlesinger, Aviv Bar Natan), `MvPolynomial.shift`
  (`CslibFrontier/Foundations/Data/MvPolynomial/Shift.lean`, author: Aviv Bar Natan),
  `MvPolynomial.totalDegree_shift_le`
  (`CslibFrontier/Foundations/Data/MvPolynomial/ShiftDerivatives.lean`, authors: lean-canny
  contributors, Erik Demaine), `exists_eval_ne_zero`
  (`CslibFrontier/Foundations/Data/MvPolynomial/SchwartzZippel.lean`, authors: Samuel Schlesinger,
  lean-canny contributors, Erik Demaine), `homogeneousComponent_prod_one_add`
  (`CslibFrontier/Foundations/Data/MvPolynomial/LowestComponent.lean`, authors: Aviv Bar Natan,
  Vincent Liew, Edward Lockhart, Karn Seth, Samuel Schlesinger), `strictUpper_pow_eq_zero`
  (`CslibFrontier/Foundations/LinearAlgebra/Matrix/StrictUpperTriangular.lean`, author: Christian
  Reitwiessner), `Hierarchy.AffineLabel`
  (`CslibFrontier/Computability/Circuit/Arithmetic/Hierarchy/Classes.lean`, authors: OpenAI,
  Samuel Schlesinger), and `multiset_esymm_eq_sum_partition`, `Cslib.card_distinctParts_le_sqrt`,
  `Cslib.card_partition_le_pow_sqrt`, `cast_multinomial_ne_zero`, `TavenasDepthFour`,
  `DepthFivePowering`, `SaxenaDuality`, and `FieldDescent` (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.ABP
open scoped BigOperators

universe u

/-! ### 1. Base-field depth-five to depth-three compilation -/

section Bridges

variable {K : Type u}

/-- **Base-field depth-five to depth-three compilation** (GKKS Lemmas 4.8-4.9): over every
`[Field K] [CharZero K]`, any uniform unit-sign `DepthFivePoweringCircuit K n` of degrees `(a, b)`
compiles directly into a `DepthThreeCircuit K (Fin n)` over `K`. -/
theorem exists_depthThreeCircuit_of_depthFive_base [Field K] [CharZero K] {n a b : ℕ}
    (C : DepthFivePoweringCircuit K n) (hunit : C.HasUnitSignWeights)
    (hunif : C.HasUniformDeg a b) :
    let sL := C.outerFanIn * (C.innerFanIn * a + 1)
    let D := max 1 (C.innerFanIn * a * b)
    let M := (a * b) ^ a * b
    ∃ C3 : DepthThreeCircuit K (Fin n),
      C3.polynomial = C.polynomial ∧
      C3.topFanIn ≤ sL * (M * D + 1) ∧
      (∀ T ∈ C3.terms, T.fanIn ≤ D) ∧
      C3.totalSize ≤ sL * (M * D + 1) * (D + 1) := by
  intro sL D M
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos C.outerFanIn with hof | hof
    · refine ⟨⟨[]⟩, ?_, by simp [DepthThreeCircuit.topFanIn], by simp,
        by simp [DepthThreeCircuit.totalSize]⟩
      simp [DepthThreeCircuit.polynomial, DepthFivePoweringCircuit.polynomial, hof]
    · let c : K := ∑ i : Fin C.outerFanIn,
        C.outerCoeff i * ((C.middleTerms i).map Prod.fst).sum ^ a
      have hpoly : C.polynomial = MvPolynomial.C c := by
        simp only [DepthFivePoweringCircuit.polynomial, c, map_sum, map_mul, map_pow,
          DepthFivePoweringCircuit.outerPowPoly, DepthFivePoweringCircuit.middlePoly,
          DepthFivePoweringCircuit.innerPowPoly, hunif.1, hunif.2, pow_zero, mul_one,
          map_list_sum, List.map_map, Function.comp_def]
      have hsL1 : 1 ≤ sL := Nat.mul_pos hof (Nat.succ_pos _)
      refine ⟨⟨[⟨1, ⟨fun _ _ => 0, fun _ => c⟩⟩]⟩, by simp [hpoly, DepthThreeCircuit.polynomial,
        DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial],
        by simpa [DepthThreeCircuit.topFanIn, M] using hsL1, by simp [D], ?_⟩
      simp only [DepthThreeCircuit.totalSize, D, M, List.length_singleton, List.map_singleton,
        List.sum_singleton, mul_zero, max_eq_left (Nat.zero_le 1), zero_add, mul_one]
      omega
  · obtain ⟨L, _, hrank, D3L, hpolyL, htopL, hfanL⟩ :=
      exists_finite_extension_depthThreeCircuit_of_depthFive C hb hunit hunif
    obtain ⟨C3, hpolyK, htopK, hfanK, htotK⟩ :=
      exists_depthThreeCircuit_descent D3L C.polynomial hpolyL.symm hfanL
    have hM : (Module.finrank K L - 1) * D + 1 ≤ M * D + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right D ((Nat.sub_le _ 1).trans hrank)) 1
    exact ⟨C3, hpolyK, htopK.le.trans (Nat.mul_le_mul htopL hM), hfanK,
      htotK.trans (Nat.mul_le_mul_right (D + 1) (Nat.mul_le_mul htopL hM))⟩

end Bridges

/-! ### 2. Quantitative chasm bridge and Tavenas Cor. 1 / GKKS Thm. 1.1 over any char-0 field -/

section DepthThreeChasm

variable {K : Type u}

private theorem two_rpow_le {u v : ℝ} (h : u ≤ v) : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ v :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem two_rpow_mul {x y u v : ℝ} (hx : x ≤ (2 : ℝ) ^ u) (hy : y ≤ (2 : ℝ) ^ v)
    (hy0 : 0 ≤ y) : x * y ≤ (2 : ℝ) ^ (u + v) :=
  (mul_le_mul hx hy hy0 (by positivity)).trans_eq (Real.rpow_add two_pos u v).symm

private theorem real_le_two_rpow_two_mul {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ (2 * x) := by
  have hlog : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp := Real.add_one_le_exp (2 * x * Real.log 2)
  rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
  nlinarith

private theorem nat_le_two_rpow {k : ℕ} {e : ℝ} (h : 2 * (k : ℝ) ≤ e) : (k : ℝ) ≤ (2 : ℝ) ^ e :=
  (real_le_two_rpow_two_mul (Nat.cast_nonneg k)).trans (two_rpow_le h)

private theorem nat_add_one_le_two_rpow_logb (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 ((m : ℝ) + 2) := by
  rw [Real.rpow_logb two_pos one_lt_two.ne' (by positivity), Nat.cast_add, Nat.cast_one]
  linarith

private theorem nat_pow_rpow_le {base exp : ℕ} {u v : ℝ} (hb : (base : ℝ) ≤ (2 : ℝ) ^ u)
    (he : (exp : ℝ) * u ≤ v) : ((base ^ exp : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg base) hb (Nat.cast_nonneg exp)).trans ?_
  rw [← Real.rpow_mul two_pos.le, mul_comm u]
  exact two_rpow_le he

/-- Shared quantitative compiler from `HomogDepthFourCircuit` with exponential bounds in `R ≥ 1`
into `DepthThreeCircuit` over `[Field K] [CharZero K]` via Lemmas 4.4, 4.8, and 4.9. -/
private theorem exists_depthThreeCircuit_of_homogDepthFour_rpow [Field K] [CharZero K]
    {m a b : ℕ} (D4 : HomogDepthFourCircuit K m)
    (hDa : D4.topProdFanIn ≤ a) (hDb : D4.bottomDeg ≤ b)
    {R : ℝ} (c₁ c₂ c₃ cM : ℝ) (hR : 1 ≤ R) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hcM : 0 ≤ cM) (hsz : (D4.size : ℝ) ≤ (2 : ℝ) ^ (c₁ * R))
    (ha : (a : ℝ) ≤ c₂ * R) (hbR : (b : ℝ) ≤ c₃ * R)
    (hM : (((a * b) ^ a * b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (cM * R)) :
    ∃ D3 : DepthThreeCircuit K (Fin m),
      D3.polynomial = D4.polynomial ∧
      (D3.totalSize : ℝ) ≤ (2 : ℝ) ^ ((4 * c₁ + 13 * c₂ + 7 * c₃ + cM + 3) * R) := by
  obtain ⟨C5, hC5p, hunit, hunif, hof, _, hif, _⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D4 hDa hDb
  obtain ⟨D3, hD3p, _, _, htot⟩ := exists_depthThreeCircuit_of_depthFive_base C5 hunit hunif
  refine ⟨D3, hD3p.trans hC5p, ?_⟩
  have radd {x e : ℝ} (he : 0 ≤ e) (hx : x ≤ (2 : ℝ) ^ (e * R)) :
      x + 1 ≤ (2 : ℝ) ^ ((e + 1) * R) :=
    (show x + 1 ≤ 2 * (2 : ℝ) ^ (e * R) by
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ e * R)]).trans <|
      (two_rpow_mul (u := 1) (by norm_num) le_rfl (by positivity)).trans (two_rpow_le (by linarith))
  have lin_pow {k : ℕ} {c : ℝ} (hk : (k : ℝ) ≤ c * R) : (k : ℝ) ≤ (2 : ℝ) ^ (2 * c * R) :=
    nat_le_two_rpow (by linarith)
  have ha_p := lin_pow ha
  have hofR : (C5.outerFanIn : ℝ) ≤ (2 : ℝ) ^ ((c₁ + c₂) * R) :=
    (show (C5.outerFanIn : ℝ) ≤ (D4.size : ℝ) * ((2 ^ a : ℕ) : ℝ) by exact_mod_cast hof).trans <|
      (two_rpow_mul hsz (nat_pow_rpow_le (base := 2) (u := 1) (v := c₂ * R) (by norm_num)
        (by linarith)) (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
  have hifR : (C5.innerFanIn : ℝ) ≤ (2 : ℝ) ^ ((c₁ + 2 * c₂ + c₃) * R) :=
    (show (C5.innerFanIn : ℝ) ≤ (a : ℝ) * (D4.size : ℝ) * ((2 ^ b : ℕ) : ℝ) by
      exact_mod_cast hif).trans <|
      (two_rpow_mul (two_rpow_mul ha_p hsz (by positivity))
        (nat_pow_rpow_le (base := 2) (u := 1) (v := c₃ * R) (by norm_num) (by linarith))
        (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
  have hDR : ((max 1 (C5.innerFanIn * a * b) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((c₁ + 4 * c₂ + 3 * c₃) * R) := by
    rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    refine ⟨Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul]
    exact (two_rpow_mul (two_rpow_mul hifR ha_p (by positivity)) (lin_pow hbR)
      (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
  have hsLR : ((C5.outerFanIn * (C5.innerFanIn * a + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((2 * c₁ + 5 * c₂ + c₃ + 1) * R) := by
    push_cast
    exact (two_rpow_mul hofR (radd (by positivity : 0 ≤ c₁ + 4 * c₂ + c₃)
      ((two_rpow_mul hifR ha_p (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))))
      (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
  have hMDR : ((((a * b) ^ a * b * max 1 (C5.innerFanIn * a * b) + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((cM + c₁ + 4 * c₂ + 3 * c₃ + 1) * R) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact radd (by positivity : 0 ≤ cM + c₁ + 4 * c₂ + 3 * c₃)
      ((two_rpow_mul hM hDR (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring)))
  exact ((show (D3.totalSize : ℝ) ≤ ((C5.outerFanIn * (C5.innerFanIn * a + 1) : ℕ) : ℝ) *
      ((((a * b) ^ a * b * max 1 (C5.innerFanIn * a * b) + 1 : ℕ) : ℝ)) *
      (((max 1 (C5.innerFanIn * a * b) + 1 : ℕ) : ℝ)) by exact_mod_cast htot).trans
      (two_rpow_mul (two_rpow_mul hsLR hMDR (by positivity))
        (by simpa [Nat.cast_add, Nat.cast_one] using radd (by positivity) hDR)
        (by positivity))).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))

/-- Splitting-extension degree bound `(a * b) ^ a * b ≤ 2 ^ (140 * R)` under Tavenas parameters
when `m ≤ s + 1`. -/
private theorem splitting_finrank_bound_tavenas {m s d a b : ℕ} (hd1 : 1 ≤ d) (hm : m ≤ s + 1)
    (ha : (a : ℝ) ≤ 8 * √((d : ℝ) * Real.logb 2 ((m : ℝ) + 2) /
      Real.logb 2 (((d + 2) * (s + 2) : ℕ) : ℝ)) + 1)
    (hb : (b : ℝ) ≤ 2 * √((d : ℝ) * Real.logb 2 (((d + 2) * (s + 2) : ℕ) : ℝ) /
      Real.logb 2 ((m : ℝ) + 2)) + 1) :
    (((a * b) ^ a * b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (140 * √((d : ℝ) *
      Real.logb 2 (((d + 2) * (s + 2) : ℕ) : ℝ) * Real.logb 2 ((m : ℝ) + 2))) := by
  set L_s := Real.logb 2 (((d + 2) * (s + 2) : ℕ) : ℝ)
  set L_m := Real.logb 2 ((m : ℝ) + 2)
  set R := √((d : ℝ) * L_s * L_m)
  have hlog2 : ∀ {x : ℝ}, 1 ≤ x → Real.logb 2 x ≤ 2 * x := fun {x} hx =>
    (Real.logb_le_logb_of_le one_lt_two (by linarith)
      (real_le_two_rpow_two_mul (by linarith))).trans_eq (Real.logb_rpow two_pos one_lt_two.ne')
  have hLm1 := logb_add_two_ge_one m
  have hLm_le : L_m ≤ L_s := Real.logb_le_logb_of_le one_lt_two (by positivity)
    (by exact_mod_cast (by nlinarith : m + 2 ≤ (d + 2) * (s + 2)))
  have hLs1 : 1 ≤ L_s := hLm1.trans hLm_le
  obtain ⟨hR1, hαL, _, hαβ, hαR, hβR⟩ := rpow_sqrt_params hd1 hLs1 hLm1
  have hab_le : ((a * b : ℕ) : ℝ) ≤ 27 * R ^ 2 := by
    have hdR2 : (d : ℝ) ≤ R ^ 2 := (le_mul_of_one_le_right (Nat.cast_nonneg d)
      (one_le_mul_of_one_le_of_one_le hLs1 hLm1)).trans_eq
      (by rw [Real.sq_sqrt (by positivity), mul_assoc])
    have := mul_le_mul ha hb (Nat.cast_nonneg b) (by positivity)
    cast_nlinarith [Real.sqrt_nonneg ((d : ℝ) * L_m / L_s), Real.sqrt_nonneg ((d : ℝ) * L_s / L_m)]
  have h27 : Real.logb 2 27 ≤ 5 := by
    simpa [Real.logb_pow, Real.logb_self_eq_one one_lt_two] using
      Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num : (27 : ℝ) ≤ 2 ^ (5 : ℕ))
  have hlog_R : Real.logb 2 (27 * R ^ 2) ≤ 9 * R := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Nat.cast_ofNat]
    linarith [hlog2 hR1]
  have hlog_Ls : Real.logb 2 (27 * R ^ 2) ≤ 14 * L_s := by
    have hd_Ls : Real.logb 2 (d : ℝ) ≤ L_s := Real.logb_le_logb_of_le one_lt_two
      (by exact_mod_cast hd1) (by exact_mod_cast (by nlinarith : d ≤ (d + 2) * (s + 2)))
    rw [Real.sq_sqrt (by positivity), Real.logb_mul (by norm_num) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
    linarith [hlog2 hLs1, hlog2 hLm1]
  rw [Nat.cast_mul]
  exact (two_rpow_mul (nat_pow_rpow_le (u := Real.logb 2 (27 * R ^ 2)) (v := 121 * R)
      (hab_le.trans_eq (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm) (by
        have h1 := mul_le_mul_of_nonneg_right ha
          (Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ 27 * R ^ 2 by nlinarith))
        have h2 := mul_le_mul_of_nonneg_left hlog_Ls
          (show 0 ≤ 8 * √((d : ℝ) * L_m / L_s) by positivity)
        nlinarith))
    (nat_le_two_rpow (e := 6 * R) (by linarith)) (by positivity)).trans (two_rpow_le (by linarith))

/-- **Tavenas Corollary 1 / sharpened GKKS Theorem 1.1 (arithmetic-circuit part)**
([Tavenas2015, §3 Cor. 1, p. 6; Abstract p. 1; Thm. 1 p. 5];
[GuptaKamathKayalSaptharishi2013, §1 Thm. 1.1 p. 4, §4.3.1 pp. 11-12]):
over every characteristic-zero field `[Field K] [CharZero K]` (generalizing `ℚ`), every fan-in-two
arithmetic circuit `c` of size `s` computing a degree-`≤ d` (`1 ≤ d`, no `d = n^{O(1)}` guard)
polynomial in `n` variables compiles into an equivalent `DepthThreeCircuit K (Fin n)` of
`totalSize ≤ 2 ^ (1450 * R)` (and an `SPCircuit K n` of `productDepth ≤ 1` and
`size ≤ 2 ^ (1452 * R)`), where `R = √(d * log₂((d + 2) * (s + 2)) * log₂(n + 2))` (unconditionally
sharpening GKKS's `√(d * log n * log s * log d)` and matching Tavenas's `log(ds)` factor; recovers
Tavenas Cor. 1's `log s` whenever `d ≤ poly(s)`). -/
theorem exists_depthThreeCircuit_of_circuit [Field K] [CharZero K] {n d : ℕ}
    (c : Circuit (arithSignature K) n 1) (hd1 : 1 ≤ d) (hdeg : (c.polynomial 0).totalDegree ≤ d) :
    let R := √((d : ℝ) * Real.logb 2 (((d + 2) * (c.size + 2) : ℕ) : ℝ) *
      Real.logb 2 ((n : ℝ) + 2))
    ∃ D : DepthThreeCircuit K (Fin n),
      D.polynomial = c.polynomial 0 ∧ (D.totalSize : ℝ) ≤ (2 : ℝ) ^ (1450 * R) ∧
      D.toSPCircuit.productDepth ≤ 1 ∧
      (D.toSPCircuit.size : ℝ) ≤ (2 : ℝ) ^ (1452 * R) := by
  intro R
  obtain ⟨m, ι, c', hm_le, hι_inj, hsz_eq, hren⟩ := exists_restricted_arithCircuit c
  have hc'_deg : (c'.polynomial 0).totalDegree ≤ d :=
    (Finset.sup_le fun e he => (Finsupp.sum_mapDomain_index (f := ι) (h := fun _ (k : ℕ) => k)
      (fun _ => rfl) (fun _ _ _ => rfl)) ▸ MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr <| by
        rw [MvPolynomial.coeff_rename_mapDomain _ hι_inj]
        exact MvPolynomial.mem_support_iff.mp he)).trans (hren ▸ hdeg)
  obtain ⟨D4, hD4p, _, hD4top, hD4bot, hD4sz⟩ :=
    exists_homogDepthFourCircuit_of_circuit c' hd1 hc'_deg
  set L_s := Real.logb 2 (((d + 2) * (c.size + 2) : ℕ) : ℝ)
  set L_m := Real.logb 2 ((m : ℝ) + 2)
  set R' := √((d : ℝ) * L_s * L_m)
  have hLs1 : 1 ≤ L_s := (logb_add_two_ge_one m).trans <| Real.logb_le_logb_of_le one_lt_two
    (by positivity) (by exact_mod_cast (by nlinarith [hm_le.trans (min_le_right _ _)] :
      m + 2 ≤ (d + 2) * (c.size + 2)))
  obtain ⟨hR'1, _, _, _, hαR', hβR'⟩ := rpow_sqrt_params hd1 hLs1 (logb_add_two_ge_one m)
  have hR'_le_R : R' ≤ R := Real.sqrt_le_sqrt <| mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hm_le.trans (min_le_left _ _)) 2)) (by positivity)
  rw [hsz_eq] at hD4top hD4bot hD4sz
  obtain ⟨D3', hD3'p, hD3'sz⟩ := exists_depthThreeCircuit_of_homogDepthFour_rpow D4
    le_rfl le_rfl 292 9 3 140 hR'1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hD4sz (by linarith) (by linarith)
    (splitting_finrank_bound_tavenas (m := m) (s := c.size) hd1 (hm_le.trans (min_le_right _ _))
      hD4top hD4bot)
  have htot : ((D3'.rename ι).totalSize : ℝ) ≤ (2 : ℝ) ^ (1450 * R) :=
    (DepthThreeCircuit.totalSize_rename ι D3').symm ▸ hD3'sz.trans (two_rpow_le (by linarith))
  refine ⟨D3'.rename ι, by rw [DepthThreeCircuit.polynomial_rename, hD3'p, hD4p, hren],
    htot, DepthThreeCircuit.productDepth_toSPCircuit_le _, ?_⟩
  rw [DepthThreeCircuit.size_toSPCircuit, Nat.cast_add, Nat.cast_ofNat]
  exact (show ((D3'.rename ι).totalSize : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ (1450 * R) by
    linarith [(Real.rpow_one 2).symm.trans_le (two_rpow_le (by linarith) :
      (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (1450 * R))]).trans <|
    (two_rpow_mul (u := 1) (by norm_num) le_rfl (by positivity)).trans (two_rpow_le (by linarith))

end DepthThreeChasm

/-! ### 3. Homogeneous ABP depth-three chasm, `detFamily` headline, and contrapositive transfer -/

section ABPAndLowerBoundTransfer

variable {K : Type u}

/-- Direct `DepthThreeCircuit` compilation of a degree-`d` (`1 ≤ d`) homogeneous `MatrixABP` by
summing over all `(m + 1) ^ (d - 1)` length-`d` paths of linear edge labels. -/
private theorem exists_depthThreeCircuit_of_homogMatrixABP_paths [CommRing K] {n m d : ℕ}
    (P : MatrixABP K n m) (hlin : IsHomogLinearABP P) (hdeg : P.poly.IsHomogeneous d)
    (hd1 : 1 ≤ d) :
    ∃ D : DepthThreeCircuit K (Fin n),
      D.polynomial = P.poly ∧
      D.topFanIn = (m + 1) ^ (d - 1) ∧
      D.totalSize ≤ (m + 1) ^ (d - 1) * (d + 1) := by
  classical
  have hpoly : P.poly = (P.adjPolyMatrix ^ d) 0 (Fin.last m) := by
    rw [← homogeneousComponent_matrixABP_poly hlin d,
      MvPolynomial.homogeneousComponent_eq_self hdeg]
  let e : Fin ((m + 1) ^ (d - 1)) ≃ (Fin (d - 1) → Fin (m + 1)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let edgeCoeff (u v : Fin (m + 1)) (r : Fin n) : K :=
    if hlt : u < v then (P.edge ⟨u, v, hlt⟩).coeff r else 0
  let mkTerm (i : Fin ((m + 1) ^ (d - 1))) : DepthThreeTerm K (Fin n) :=
    let w := e i
    ⟨d, ⟨fun k => edgeCoeff (if hk0 : k.val = 0 then 0 else w ⟨k.val - 1, by omega⟩)
      (if hkd : k.val < d - 1 then w ⟨k.val, hkd⟩ else Fin.last m), fun _ => 0⟩⟩
  let D : DepthThreeCircuit K (Fin n) := ⟨List.ofFn mkTerm⟩
  have hfan : ∀ T ∈ D.terms, T.fanIn ≤ d := fun _ hT =>
    let ⟨_, hi⟩ := List.mem_ofFn.mp hT
    hi ▸ le_rfl
  refine ⟨D, ?_, by simp [D, DepthThreeCircuit.topFanIn],
    (DepthThreeCircuit.totalSize_le_of_fanIn_le hfan).trans_eq
      (by simp [D, DepthThreeCircuit.topFanIn])⟩
  have hstep (u v : Fin (m + 1)) :
      (∑ r : Fin n, edgeCoeff u v r • X r) + MvPolynomial.C (0 : K) = P.adjPolyMatrix u v := by
    simp only [edgeCoeff, MatrixABP.adjPolyMatrix, map_zero, add_zero]
    split_ifs with hlt
    · simp [Hierarchy.AffineLabel.polynomial, hlin ⟨u, v, hlt⟩, smul_eq_C_mul]
    · simp
  have hd_eq : d - 1 + 1 = d := by omega
  have hsum_ones : (∑ _ : Fin (d - 1 + 1), (1 : ℕ)) = d := by simp [hd_eq]
  rw [hpoly, ← hsum_ones,
    matrix_pow_sum_eq_sum_paths P.adjPolyMatrix (d - 1) (fun _ => 1) 0 (Fin.last m)]
  simp only [D, DepthThreeCircuit.polynomial, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    pow_one]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [mkTerm, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  exact Fintype.prod_equiv (finCongr hd_eq.symm) _ _ fun k => by
    simpa [finCongr_apply, Fin.val_cast] using hstep _ _

/-- Middle-regime ABP reduction (`1 < β < d`, `d ≤ m`) into `DepthThreeCircuit` of size
`≤ 2 ^ (85 * R)`. -/
private theorem exists_depthThreeCircuit_of_homogMatrixABP_mid [Field K] [CharZero K]
    {n m d : ℕ} (P : MatrixABP K n m) (hlin : IsHomogLinearABP P) (hdeg : P.poly.IsHomogeneous d)
    (hd1 : 1 ≤ d) (hdm : d ≤ m)
    (h1 : Real.logb 2 ((n : ℝ) + 2) < (d : ℝ) * Real.logb 2 ((m : ℝ) + 2))
    (h2 : Real.logb 2 ((m : ℝ) + 2) < (d : ℝ) * Real.logb 2 ((n : ℝ) + 2)) :
    ∃ D : DepthThreeCircuit K (Fin n), D.polynomial = P.poly ∧ (D.totalSize : ℝ) ≤
      (2 : ℝ) ^ (85 * √((d : ℝ) * Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2))) := by
  set L_s := Real.logb 2 ((m : ℝ) + 2)
  set L_n := Real.logb 2 ((n : ℝ) + 2)
  set R := √((d : ℝ) * L_s * L_n)
  set α := √((d : ℝ) * L_n / L_s)
  set β := √((d : ℝ) * L_s / L_n)
  have hLs1 : 1 ≤ L_s := logb_add_two_ge_one m
  have hLn1 : 1 ≤ L_n := logb_add_two_ge_one n
  obtain ⟨hR1, hαL, hβL, hαβ, hαR, hβR⟩ := rpow_sqrt_params hd1 hLs1 hLn1
  let t := Nat.floor β
  have ht1 : 1 ≤ t := Nat.floor_pos.mpr (Real.sqrt_one ▸
    Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div (by linarith)).mpr h1)).le
  have htβ : (t : ℝ) ≤ β := Nat.floor_le (by positivity)
  have hα1 : 1 < α :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div (by linarith)).mpr h2)
  let a := (d + t - 1) / t
  have hmul : (a : ℝ) * t ≤ (d : ℝ) + t := by
    exact_mod_cast (Nat.div_mul_le_self (d + t - 1) t).trans (Nat.sub_le _ 1)
  have ha_le : (a : ℝ) ≤ 3 * α := by cast_nlinarith [Nat.lt_floor_add_one β]
  have hm2 : (((m + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * L_s) :=
    nat_pow_rpow_le (nat_add_one_le_two_rpow_logb m) (by rw [Nat.cast_ofNat])
  obtain ⟨D4, hD4p, _, hD4top, hD4bot, hD4tf, hD4bs, hD4bp⟩ :=
    exists_homogDepthFourCircuit_of_homogMatrixABP P hlin hdeg ht1
  have hsz4 : (D4.size : ℝ) ≤ (2 : ℝ) ^ (6 * R) := by
    have htf : (D4.topFanIn : ℝ) ≤ (2 : ℝ) ^ (4 * R) := (Nat.cast_le.mpr hD4tf).trans <|
      nat_pow_rpow_le (nat_add_one_le_two_rpow_logb m) (by cast_nlinarith [Nat.sub_le a 1])
    have hbs : (D4.numBottomSum : ℝ) ≤ (2 : ℝ) ^ (4 * R) := (Nat.cast_le.mpr hD4bs).trans <|
      (Nat.cast_mul (α := ℝ) 2 _).symm ▸ (two_rpow_mul (u := 1) (by norm_num) hm2
        (by positivity)).trans (two_rpow_le (by nlinarith))
    exact (show (D4.size : ℝ) ≤ 4 * (2 : ℝ) ^ (4 * R) by
      simp only [HomogDepthFourCircuit.size, Nat.cast_add, Nat.cast_one]
      linarith [hD4bp ▸ (choose_add_le_two_rpow_universal n t).trans
          (two_rpow_le (v := 4 * R) (by nlinarith)),
        Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ 4 * R)]).trans <|
      (two_rpow_mul (u := 2) (by norm_num) le_rfl (by positivity)).trans (two_rpow_le (by linarith))
  have hM : (((a * t) ^ a * t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (8 * R) := by
    have htd : (t : ℝ) ≤ d := htβ.trans <|
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d, (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩
    exact (Nat.cast_mul (α := ℝ) _ t).symm ▸ (two_rpow_mul (nat_pow_rpow_le
      ((show ((a * t : ℕ) : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) by cast_nlinarith).trans hm2)
      (v := 6 * R) (by nlinarith)) (nat_le_two_rpow (e := 2 * R) (by nlinarith))
      (by positivity)).trans_eq (congrArg ((2 : ℝ) ^ ·) (by ring))
  obtain ⟨D3, hD3p, hD3sz⟩ := exists_depthThreeCircuit_of_homogDepthFour_rpow D4 hD4top hD4bot
    6 3 1 8 hR1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsz4
    (by nlinarith) (by nlinarith) hM
  exact ⟨D3, hD3p.trans hD4p, hD3sz.trans (two_rpow_le (by linarith))⟩

/-- A homogeneous-ABP step of GKKS Theorem 1.1 (ABP part), falling short of the full
non-homogeneous ABP clause
([GuptaKamathKayalSaptharishi2013, §1 Thm. 1.1 p. 4, §4 restated Thm. 1.1 & §§4.1-4.3.1 pp. 7-12]):
restricting input to a homogeneous-linear `MatrixABP K n m` (`IsHomogLinearABP P`, vertex count
`m + 1`) computing a homogeneous degree-`d` polynomial over any `[Field K] [CharZero K]`
(generalizing `ℚ`), compiles `P` into an equivalent `DepthThreeCircuit K (Fin n)` of
`totalSize ≤ 2 ^ (85 * √(d * log₂(m + 2) * log₂(n + 2)))`. Homogenization of arbitrary
non-homogeneous affine-labeled ABPs (and thus the full ABP clause of GKKS Thm. 1.1) remains open. -/
theorem exists_depthThreeCircuit_of_homogMatrixABP [Field K] [CharZero K] {n m d : ℕ}
    (P : MatrixABP K n m) (hlin : IsHomogLinearABP P) (hdeg : P.poly.IsHomogeneous d) :
    let R := √((d : ℝ) * Real.logb 2 ((m : ℝ) + 2) * Real.logb 2 ((n : ℝ) + 2))
    ∃ D : DepthThreeCircuit K (Fin n),
      D.polynomial = P.poly ∧ (D.totalSize : ℝ) ≤ (2 : ℝ) ^ (85 * R) := by
  intro R
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have h0 := homogeneousComponent_matrixABP_poly hlin 0
    rw [MvPolynomial.homogeneousComponent_eq_self hdeg, pow_zero] at h0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨⟨[⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩]⟩, by simp [h0, Matrix.one_apply,
        DepthThreeCircuit.polynomial, DepthThreeTerm.polynomial,
        Cslib.Circuits.DepthThree.Term.polynomial], by simp [R, DepthThreeCircuit.totalSize]⟩
    · exact ⟨⟨[]⟩, by simp [h0, Fin.ext_iff, hm.ne, DepthThreeCircuit.polynomial],
        by simp [R, DepthThreeCircuit.totalSize]⟩
  set L_s := Real.logb 2 ((m : ℝ) + 2)
  set L_n := Real.logb 2 ((n : ℝ) + 2)
  have hLs1 := logb_add_two_ge_one m
  have hLn1 := logb_add_two_ge_one n
  have hd_mul_le {a : ℕ} (ha : (a : ℝ) ≤ (2 : ℝ) ^ (4 * R)) (hdR : (d : ℝ) ≤ R) :
      ((a * (d + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (85 * R) :=
    (Nat.cast_mul (α := ℝ) a (d + 1)).symm ▸ (two_rpow_mul ha (nat_le_two_rpow (e := 4 * R)
      (by cast_linarith)) (by positivity)).trans (two_rpow_le (by cast_linarith))
  have hsqrt_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (heq : x * y = (d : ℝ) * L_s * L_n) :
      x ≤ R := (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  by_cases hdm : d ≤ m
  · by_cases h1 : (d : ℝ) * L_s ≤ L_n
    · obtain ⟨D, hDp, _, hDsz⟩ := exists_depthThreeCircuit_of_homogMatrixABP_paths P hlin hdeg hd1
      have hdLsR : (d : ℝ) * L_s ≤ R := hsqrt_le (by positivity) h1 (by ring)
      exact ⟨D, hDp, (Nat.cast_le.mpr hDsz).trans <| hd_mul_le (nat_pow_rpow_le
        (nat_add_one_le_two_rpow_logb m) (by cast_nlinarith [Nat.sub_le d 1])) (by nlinarith)⟩
    · by_cases h2 : (d : ℝ) * L_n ≤ L_s
      · obtain ⟨D, hDp, _, hDsz⟩ := exists_depthThreeCircuit_of_monomials P.poly hdeg.totalDegree_le
        have hdLnR : (d : ℝ) * L_n ≤ R := hsqrt_le (by positivity) h2 (by ring)
        exact ⟨D, hDp, (Nat.cast_le.mpr (by simpa [max_eq_right (Nat.succ_le_of_lt hd1)] using
          hDsz)).trans (hd_mul_le ((choose_add_le_two_rpow_universal n d).trans
            (two_rpow_le (by linarith))) (by nlinarith))⟩
      · exact exists_depthThreeCircuit_of_homogMatrixABP_mid P hlin hdeg hd1 hdm (by linarith)
          (by linarith)
  · refine ⟨⟨[]⟩, ?_, by simpa [DepthThreeCircuit.totalSize] using (by positivity : (0 : ℝ) ≤ _)⟩
    rw [DepthThreeCircuit.polynomial, List.map_nil, List.sum_nil,
      ← MvPolynomial.homogeneousComponent_eq_self hdeg, homogeneousComponent_matrixABP_poly hlin d,
      ← Nat.add_sub_cancel' (show m + 1 ≤ d by omega), pow_add,
      Cslib.ForMathlib.Matrix.strictUpper_pow_eq_zero (isStrictUpperTriangular_adjPolyMatrix P),
      zero_mul, Matrix.zero_apply]

/-- **Asymptotic `VP` depth-three chasm** ([Tavenas2015, §3 Cor. 1, p. 6];
[GuptaKamathKayalSaptharishi2013, §1 Thm. 1.1 p. 4 & §4.3.1 pp. 11-12]): over every
`[Field K] [CharZero K]`, every `f ∈ VP K` has non-homogeneous `DepthThreeCircuit`s (and
product-depth-`≤ 1` `SPCircuit`s) of size
`2 ^ (O(√(max 1 (f.poly n).totalDegree) * log₂(n + 2)))`. -/
theorem exists_depthThreeCircuit_of_mem_VP [Field K] [CharZero K] {f : PolynomialFamily K}
    (hf : f ∈ VP K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∃ D : DepthThreeCircuit K (Fin (f.vars n)),
        D.polynomial = f.poly n ∧
        (D.totalSize : ℝ) ≤
          (2 : ℝ) ^ (C * √((max 1 (f.poly n).totalDegree : ℕ) : ℝ) *
            Real.logb 2 ((n : ℝ) + 2)) ∧
        D.toSPCircuit.productDepth ≤ 1 ∧
        (D.toSPCircuit.size : ℝ) ≤
          (2 : ℝ) ^ (C * √((max 1 (f.poly n).totalDegree : ℕ) : ℝ) *
            Real.logb 2 ((n : ℝ) + 2)) := by
  obtain ⟨⟨hvars, hdeg⟩, c, hc_size, hc_poly⟩ := hf
  obtain ⟨Mv, _, hMv_le⟩ := exists_pow_bound_of_polynomiallyBounded hvars
  obtain ⟨Md, hMd1, hMd_le⟩ := exists_pow_bound_of_polynomiallyBounded hdeg
  obtain ⟨Ms, _, hMs_le⟩ := exists_pow_bound_of_polynomiallyBounded hc_size
  let C : ℝ := 1452 * √(((Md + Ms + 1) * Mv : ℕ) : ℝ) + 4
  refine ⟨C, by positivity, fun n => ?_⟩
  let d := max 1 (f.poly n).totalDegree
  have hd1 : 1 ≤ d := le_max_left 1 _
  obtain ⟨D, hDp, hDsz, hSPpd, hSPsz⟩ :=
    exists_depthThreeCircuit_of_circuit (c n) hd1 (hc_poly n ▸ le_max_right 1 _)
  set L := Real.logb 2 ((n : ℝ) + 2)
  set R := √((d : ℝ) * Real.logb 2 (((d + 2) * ((c n).size + 2) : ℕ) : ℝ) *
    Real.logb 2 ((f.vars n : ℝ) + 2))
  have hL1 := logb_add_two_ge_one n
  have hLv : Real.logb 2 ((f.vars n : ℝ) + 2) ≤ (Mv : ℝ) * L :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by exact_mod_cast hMv_le n : ((f.vars n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ Mv)).trans
      (by rw [Real.logb_pow])
  have hLs : Real.logb 2 (((d + 2) * ((c n).size + 2) : ℕ) : ℝ) ≤
      ((Md + Ms + 1 : ℕ) : ℝ) * L := by
    have hd_le : d + 2 ≤ (n + 2) ^ (Md + 1) := by
      have := hMd_le n
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : Md ≤ Md + 1)
      have h3 : 3 ≤ (n + 2) ^ (Md + 1) := (by decide : 3 ≤ 2 ^ 2).trans <|
        (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2).trans
          (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : 2 ≤ Md + 1))
      simp only [d, max_def]
      split_ifs <;> omega
    exact (Real.logb_le_logb_of_le one_lt_two (by positivity) (by
      exact_mod_cast (Nat.mul_le_mul hd_le (hMs_le n)).trans_eq (by
        rw [← pow_add, Nat.add_right_comm]) : (((d + 2) * ((c n).size + 2) : ℕ) : ℝ) ≤
        ((n : ℝ) + 2) ^ (Md + Ms + 1))).trans (by rw [Real.logb_pow])
  have hR_le : R ≤ √(((Md + Ms + 1) * Mv : ℕ) : ℝ) * √(d : ℝ) * L := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by linarith : 0 ≤ L),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul hLs hLv
      (by linarith [logb_add_two_ge_one (f.vars n)]) (by positivity)) (Nat.cast_nonneg d)
    have hcast : (((Md + Ms + 1) * Mv : ℕ) : ℝ) * (d : ℝ) * L ^ 2 =
        (d : ℝ) * ((((Md + Ms + 1 : ℕ) : ℝ) * L) * ((Mv : ℝ) * L)) := by
      push_cast
      ring
    linarith
  have hexp : 1452 * R ≤ C * √(d : ℝ) * L := by
    have : 1 ≤ √(d : ℝ) := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ d by exact_mod_cast hd1)
    nlinarith [Real.sqrt_nonneg (((Md + Ms + 1) * Mv : ℕ) : ℝ)]
  exact ⟨D, hDp.trans (hc_poly n),
    hDsz.trans (two_rpow_le (by linarith [show 0 ≤ R from Real.sqrt_nonneg _])),
    hSPpd, hSPsz.trans (two_rpow_le hexp)⟩

/-- **Headline determinant depth-three upper bound** ([GuptaKamathKayalSaptharishi2013, §1 Thm. 1.1
p. 4 & §4.3.1 pp. 11-12]): over every characteristic-zero field `[Field K] [CharZero K]` (including
`ℚ`), the `d × d` generic determinant has non-homogeneous `DepthThreeCircuit`s (and product-depth-
`≤ 1` `SPCircuit`s) of size `2 ^ (O(√d * log₂(d + 2)))` (contrasting with the exponential
homogeneous depth-three lower bound `DepthThree.four_pow_lt_mul_cost_det`). -/
theorem exists_depthThreeCircuit_det (K : Type u) [Field K] [CharZero K] :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ D : DepthThreeCircuit K (Fin (d * d)),
        D.polynomial = (detFamily K).poly d ∧
        (D.totalSize : ℝ) ≤ (2 : ℝ) ^ (C * √(d : ℝ) * Real.logb 2 ((d : ℝ) + 2)) ∧
        D.toSPCircuit.productDepth ≤ 1 ∧
        (D.toSPCircuit.size : ℝ) ≤
          (2 : ℝ) ^ (C * √(d : ℝ) * Real.logb 2 ((d : ℝ) + 2)) := by
  obtain ⟨C, hC, hdet⟩ := exists_depthThreeCircuit_of_mem_VP (detFamily_mem_VP (K := K))
  refine ⟨C, hC, fun d hd => ?_⟩
  obtain ⟨D, hDp, hDsz, hpd, hSPsz⟩ := hdet d
  have hexp : C * √((max 1 ((detFamily K).poly d).totalDegree : ℕ) : ℝ) *
        Real.logb 2 ((d : ℝ) + 2) ≤ C * √(d : ℝ) * Real.logb 2 ((d : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast max_le hd (totalDegree_det_genericMatrix_le d))) hC.le)
      (by linarith [logb_add_two_ge_one d])
  exact ⟨D, hDp, hDsz.trans (two_rpow_le hexp), hpd, hSPsz.trans (two_rpow_le hexp)⟩

/-- **Finite contrapositive circuit-lower-bound transfer** ([GuptaKamathKayalSaptharishi2013,
§1 Thm. 1.1]): a depth-three lower bound exceeding `2 ^ (1450 * R(n, d, s))` for a degree-`≤ d`
(`1 ≤ d`) polynomial `f` forces every fan-in-two arithmetic circuit computing `f` to have size
strictly greater than `s`. -/
theorem circuit_size_gt_of_depthThree_lower_bound [Field K] [CharZero K] {n d s : ℕ}
    {f : MvPolynomial (Fin n) K} (hd1 : 1 ≤ d) (hdeg : f.totalDegree ≤ d)
    (hlb : ∀ D : DepthThreeCircuit K (Fin n), D.polynomial = f →
      (2 : ℝ) ^ (1450 * √((d : ℝ) * Real.logb 2 (((d + 2) * (s + 2) : ℕ) : ℝ) *
        Real.logb 2 ((n : ℝ) + 2))) < (D.totalSize : ℝ))
    (c : Circuit (arithSignature K) n 1) (hc : c.polynomial 0 = f) :
    s < c.size := by
  by_contra hle
  push Not at hle
  obtain ⟨D, hDp, hDsz, _, _⟩ := exists_depthThreeCircuit_of_circuit c hd1 (hc ▸ hdeg)
  have hmono : √((d : ℝ) * Real.logb 2 (((d + 2) * (c.size + 2) : ℕ) : ℝ) *
        Real.logb 2 ((n : ℝ) + 2)) ≤
      √((d : ℝ) * Real.logb 2 (((d + 2) * (s + 2) : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left (d + 2) (Nat.add_le_add_right hle 2)))
        (Nat.cast_nonneg d)) (by linarith [logb_add_two_ge_one n]))
  exact (hlb D (hDp.trans hc)).not_ge (hDsz.trans (two_rpow_le (by linarith)))

/-- **Asymptotic `VP` contrapositive circuit-lower-bound transfer**
([GuptaKamathKayalSaptharishi2013, §1 Thm. 1.1]): any polynomial family `f` whose members require
depth-three circuits of size super-chasm `2 ^ (ω(√(max 1 deg(f_n)) * log n))` lies outside `VP K`.
(Machine-uniformity PIT lifting, GKKS Theorem 5.3, is out of scope of this non-uniform model.) -/
theorem not_mem_VP_of_depthThree_lower_bound [Field K] [CharZero K] (f : PolynomialFamily K)
    (hlb : ∀ C : ℝ, 0 < C → ∃ n : ℕ,
      ∀ D : DepthThreeCircuit K (Fin (f.vars n)), D.polynomial = f.poly n →
        (2 : ℝ) ^ (C * √((max 1 (f.poly n).totalDegree : ℕ) : ℝ) * Real.logb 2 ((n : ℝ) + 2)) <
          (D.totalSize : ℝ)) :
    f ∉ VP K := by
  intro hf
  obtain ⟨C, hC, hub⟩ := exists_depthThreeCircuit_of_mem_VP hf
  obtain ⟨n, hn_lb⟩ := hlb C hC
  obtain ⟨D, hDp, hDsz, _, _⟩ := hub n
  exact (hn_lb D hDp).not_ge hDsz

end ABPAndLowerBoundTransfer

/-! ### 4. Ellison's powering lemma, partition bound, and GKKS Section 5.2 converse -/

section Section52Converse

variable {K : Type u}

private theorem eq_sum_monomial_homogExponents [Field K] {m d : ℕ}
    (p : MvPolynomial.homogeneousSubmodule (Fin m) K d) :
    p = ∑ e : (Finset.univ : Finset (Fin m)).finsuppAntidiag d, p.val.coeff e.val •
      (⟨MvPolynomial.monomial e.val 1,
        MvPolynomial.isHomogeneous_monomial (1 : K)
          ((Finsupp.degree_eq_sum e.val).trans (Finset.mem_finsuppAntidiag.mp e.property).1)⟩ :
          MvPolynomial.homogeneousSubmodule (Fin m) K d) := by
  classical
  apply Subtype.ext
  ext b
  simp only [Submodule.coe_sum, SetLike.val_smul, smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hb : b ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag d
  · rw [Finset.sum_eq_single ⟨b, hb⟩
      (fun _ _ hne => ite_eq_right fun h => hne (Subtype.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun e _ => ite_eq_right fun (h : b = e.val) => hb (h.symm ▸ e.property)]
    by_contra hne
    exact hb (Finset.mem_finsuppAntidiag.mpr ⟨by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact p.property hne, Finset.subset_univ _⟩)

/-- The `d`-th power of a linear form is homogeneous of degree `d`. -/
private theorem isHomogeneous_linearForm_pow [CommSemiring K] {m : ℕ} (c : Fin m → K) (d : ℕ) :
    ((∑ j : Fin m, c j • (X j : MvPolynomial (Fin m) K)) ^ d).IsHomogeneous d := by
  have h1 : (∑ j : Fin m, c j • (X j : MvPolynomial (Fin m) K)).IsHomogeneous 1 :=
    IsHomogeneous.sum (Finset.univ : Finset (Fin m)) (fun j => c j • X j) 1
      fun j _ => by simpa [smul_eq_C_mul] using isHomogeneous_C_mul_X (c j) j
  simpa only [one_mul] using h1.pow d

/-- Over every characteristic-zero field, the `d`-th powers of `m`-variate linear forms span the
entire degree-`d` homogeneous submodule ([Ellison1969];
[GuptaKamathKayalSaptharishi2013, §5.2 Lemma 5.7, p. 15]). -/
theorem span_linearForm_pow_eq_top [Field K] [CharZero K] (m d : ℕ) :
    Submodule.span K (Set.range fun c : Fin m → K =>
      (⟨(∑ j : Fin m, c j • X j) ^ d, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          simpa only [one_mul] using (IsHomogeneous.sum (Finset.univ : Finset (Fin m))
            (fun j => c j • X j) 1 fun j _ =>
              by simpa [smul_eq_C_mul] using isHomogeneous_C_mul_X (c j) j).pow d⟩ :
        MvPolynomial.homogeneousSubmodule (Fin m) K d)) = ⊤ := by
  classical
  let V := MvPolynomial.homogeneousSubmodule (Fin m) K d
  let monV (e : (Finset.univ : Finset (Fin m)).finsuppAntidiag d) : V :=
    ⟨MvPolynomial.monomial e.val 1,
      MvPolynomial.isHomogeneous_monomial (1 : K)
        ((Finsupp.degree_eq_sum e.val).trans (Finset.mem_finsuppAntidiag.mp e.property).1)⟩
  let powV (c : Fin m → K) : V := ⟨(∑ j : Fin m, c j • X j) ^ d, isHomogeneous_linearForm_pow c d⟩
  set S : Submodule K V := Submodule.span K (Set.range powV)
  change S = ⊤
  by_contra hne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun h =>
    hne (by simpa [h] using hW.sup_eq_top)
  let bW := Module.Basis.ofVectorSpace K W
  obtain ⟨i0, hi0⟩ := Finsupp.ne_iff.mp (show bW.repr ⟨w, hwW⟩ ≠ 0 from fun h0 =>
    hw0 (congrArg Subtype.val ((map_eq_zero_iff bW.repr bW.repr.injective).mp h0)))
  let φ : V →ₗ[K] K := ((bW.repr ⟨w, hwW⟩ i0)⁻¹ • bW.coord i0).comp (W.projectionOnto S hW.symm)
  let Q : MvPolynomial (Fin m) K := ∑ e : (Finset.univ : Finset (Fin m)).finsuppAntidiag d,
    MvPolynomial.C ((e.val.multinomial : K) * φ (monV e)) * MvPolynomial.monomial e.val 1
  have hQ0 : Q = 0 := by
    by_contra hQne
    obtain ⟨c, hc⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero hQne
    apply hc
    have hdecomp : powV c = ∑ e : (Finset.univ : Finset (Fin m)).finsuppAntidiag d,
        ((e.val.multinomial : K) * e.val.prod fun v k => c v ^ k) • monV e := by
      rw [eq_sum_monomial_homogExponents (powV c)]
      refine Finset.sum_congr rfl fun e _ => congrArg (· • monV e) ?_
      simp [powV, MvPolynomial.coeff_linearCombination_X_pow_of_fintype,
        show (e.val.sum fun _ k => k) = d from (Finsupp.sum_fintype _ _ (fun _ => rfl)).trans
          (Finset.mem_finsuppAntidiag.mp e.property).1]
    have h0 : φ (powV c) = 0 := by
      simp [φ, Submodule.projectionOnto_apply_right hW.symm
        ⟨powV c, Submodule.subset_span ⟨c, rfl⟩⟩]
    rw [hdecomp, map_sum] at h0
    rw [← h0]
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
      map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hφ_mon (e : (Finset.univ : Finset (Fin m)).finsuppAntidiag d) : φ (monV e) = 0 := by
    have hc0 := congrArg (fun p : MvPolynomial (Fin m) K => p.coeff e.val) hQ0
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      mul_ite, mul_one, mul_zero, AddMonoidAlgebra.coeff_zero] at hc0
    rw [Finset.sum_eq_single e (fun e' _ hne => ite_eq_right fun (h : e.val = e'.val) =>
      hne (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (e.val.cast_multinomial_ne_zero (K := K))
  have hφ_zero : φ w = 0 := by
    rw [eq_sum_monomial_homogExponents w, map_sum]
    exact Finset.sum_eq_zero fun e _ => by rw [map_smul, hφ_mon, smul_zero]
  have hφ_one : φ w = 1 := by
    simp only [φ, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hW.symm ⟨w, hwW⟩,
      LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi0
  exact one_ne_zero (hφ_one.symm.trans hφ_zero)

/-- Universal-basis `(d + 1) ^ m` variant of GKKS §5.2 Lemma 5.7 (Ellison's low-support powering
lemma, [GuptaKamathKayalSaptharishi2013, §5.2 Lemma 5.7, p. 15]; historical credit [Ellison1969]):
over every `[Field K] [CharZero K]`, there exist `r ≤ (d + 1) ^ m` universal `m`-variate linear
forms whose `d`-th powers span all degree-`d` homogeneous `m`-variate polynomials over `K`. Falls
short of GKKS Lemma 5.7's tightened `(d + 1) ^ (m - 1)` exponent for `m ≥ 1`, which remains open
(while holding uniformly at `m = 0` and preserving the `2 ^ O(m * log d)` bound). -/
theorem exists_ellison_powering [Field K] [CharZero K] (m d : ℕ) :
    ∃ (r : ℕ) (coeff : Fin r → Fin m → K),
      r ≤ (d + 1) ^ m ∧
      ∀ P : MvPolynomial (Fin m) K, P.IsHomogeneous d →
        ∃ scale : Fin r → K,
          ∑ ℓ : Fin r, MvPolynomial.C (scale ℓ) *
            (∑ j : Fin m, MvPolynomial.C (coeff ℓ j) * X j) ^ d = P := by
  classical
  let V := MvPolynomial.homogeneousSubmodule (Fin m) K d
  let E := (Finset.univ : Finset (Fin m)).finsuppAntidiag d
  let monV (e : E) : V :=
    ⟨MvPolynomial.monomial e.val 1,
      MvPolynomial.isHomogeneous_monomial (1 : K)
        ((Finsupp.degree_eq_sum e.val).trans (Finset.mem_finsuppAntidiag.mp e.property).1)⟩
  let fMon : (E → K) →ₗ[K] V := Fintype.linearCombination K monV
  have hfSurj : Function.Surjective fMon := fun p =>
    ⟨fun e => p.val.coeff e.val, (eq_sum_monomial_homogExponents p).symm⟩
  have hfinV : Module.Finite K V := Module.Finite.of_surjective fMon hfSurj
  have hrankV : Module.finrank K V ≤ (d + 1) ^ m := by
    have h1 := LinearMap.finrank_le_finrank_of_surjective hfSurj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    let toBox (e : E) : Fin m → Fin (d + 1) := fun j =>
      ⟨e.val j, Nat.lt_succ_of_le <|
        (Finset.single_le_sum (f := fun i => e.val i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans_eq (Finset.mem_finsuppAntidiag.mp e.property).1⟩
    have hinj : Function.Injective toBox := fun e₁ e₂ h =>
      Subtype.ext (Finsupp.ext fun j => congrArg Fin.val (congrFun h j))
    exact h1.trans ((Fintype.card_le_of_injective toBox hinj).trans (by simp))
  let powV (c : Fin m → K) : V := ⟨(∑ j : Fin m, c j • X j) ^ d, isHomogeneous_linearForm_pow c d⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range powV)
  let b : Module.Basis s K V := Module.Basis.mk hs_li <| by
    simpa [Subtype.range_coe] using (hs_span.trans (span_linearForm_pow_eq_top m d)).ge
  have : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  let e : s ≃ Fin (Module.finrank K V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let bFin : Module.Basis (Fin (Module.finrank K V)) K V := b.reindex e
  choose coeff hcoeff using fun ℓ : Fin (Module.finrank K V) => hs_sub (e.symm ℓ).property
  refine ⟨Module.finrank K V, coeff, hrankV, fun P hP => ⟨fun ℓ => bFin.repr ⟨P, hP⟩ ℓ, ?_⟩⟩
  simpa only [Submodule.coe_sum, SetLike.val_smul, bFin, Module.Basis.reindex_apply, b,
    Module.Basis.mk_apply, ← hcoeff, powV, smul_eq_C_mul] using
    congrArg Subtype.val (bFin.sum_repr ⟨P, hP⟩)

/-- Monomial algebra specialization of `exists_ellison_powering`. -/
private theorem exists_ellison_powering_monomial [Field K] [CharZero K] {m : ℕ} (a : Fin m → ℕ) :
    let d := ∑ j : Fin m, a j
    ∃ (r : ℕ) (scale : Fin r → K) (coeff : Fin r → Fin m → K),
      r ≤ (d + 1) ^ m ∧
      ∀ {A : Type*} [CommRing A] [Algebra K A] (z : Fin m → A),
        ∑ ℓ : Fin r, scale ℓ • (∑ j : Fin m, coeff ℓ j • z j) ^ d = ∏ j : Fin m, z j ^ a j := by
  intro d
  obtain ⟨r, coeff, hr, hspan⟩ := exists_ellison_powering (K := K) m d
  have hhom : (∏ j : Fin m, (X j : MvPolynomial (Fin m) K) ^ a j).IsHomogeneous d := by
    simpa [d] using IsHomogeneous.prod (Finset.univ : Finset (Fin m))
      (fun j => (X j : MvPolynomial (Fin m) K) ^ a j) a
      fun j _ => by simpa using (isHomogeneous_X K j).pow (a j)
  obtain ⟨scale, hscale⟩ := hspan _ hhom
  refine ⟨r, scale, coeff, hr, fun z => ?_⟩
  simpa only [map_sum, map_mul, map_pow, map_prod, aeval_C, aeval_X, Algebra.smul_def] using
    congrArg (MvPolynomial.aeval z) hscale

private theorem shift_C_eq [CommRing K] {n : ℕ} (a : Fin n → K) (c : K) :
    MvPolynomial.shift a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [MvPolynomial.algebraMap_eq]

/-- **GKKS Section 5.2 shifted-term Newton-Girard expansion** (a step of Lemma 5.6 using
[GuptaKamathKayalSaptharishi2013, §5.2 Eq. (3), p. 15], via Newton's identities rather than the
Toeplitz determinant identity of Lemma 5.5, p. 14): expands the degree-`k` homogeneous
component of `MvPolynomial.shift a T.polynomial` as a partition sum over power-sum products of the
shifted linear factors whenever every factor is nonzero at `a`. -/
theorem homogeneousComponent_shift_depthThreeTerm [Field K] [CharZero K] {n k : ℕ}
    (T : DepthThreeTerm K (Fin n)) (a : Fin n → K)
    (hval : ∀ j : Fin T.fanIn,
      (∑ v : Fin n, T.term.coefficients j v * a v) + T.term.constants j ≠ 0) :
    let u (j : Fin T.fanIn) : K := (∑ v : Fin n, T.term.coefficients j v * a v) + T.term.constants j
    let g (j : Fin T.fanIn) : MvPolynomial (Fin n) K :=
      MvPolynomial.C (u j)⁻¹ * ∑ v : Fin n, MvPolynomial.C (T.term.coefficients j v) * X v
    MvPolynomial.homogeneousComponent k (MvPolynomial.shift a T.polynomial) =
      ∑ μ : Nat.Partition k,
        MvPolynomial.C ((∏ j : Fin T.fanIn, u j) * Cslib.Circuits.DepthThree.newtonCoeff K μ) *
          (μ.parts.map fun q => ∑ j : Fin T.fanIn, g j ^ q).prod := by
  intro u g
  have hshiftT : MvPolynomial.shift a T.polynomial =
      MvPolynomial.C (∏ j : Fin T.fanIn, u j) * ∏ j : Fin T.fanIn, (1 + g j) := by
    rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial, map_prod,
      map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp_rw [smul_eq_C_mul]
    simp only [map_add, map_sum, g, u]
    simp_rw [map_mul, shift_C_eq, MvPolynomial.shift_X, mul_add, Finset.sum_add_distrib, ← map_mul,
      ← map_sum]
    rw [add_assoc, ← map_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hval j), map_one,
      one_mul, add_comm]
  have hg_hom (j : Fin T.fanIn) : (g j).IsHomogeneous 1 :=
    (IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_C_mul_X _ v).C_mul _
  rw [hshiftT, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul,
    MvPolynomial.homogeneousComponent_prod_one_add hg_hom k,
    Cslib.Circuits.DepthThree.multiset_esymm_eq_sum_partition (K := K) g k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]

/-- Sorted-distinct-parts identities for a partition `μ : Nat.Partition k`. -/
private theorem partition_sort_identities {k : ℕ} (μ : Nat.Partition k) {R : Type*} [CommMonoid R]
    (f : ℕ → R) :
    let L := μ.parts.toFinset.sort (· ≤ ·)
    (∑ t : Fin L.length, μ.parts.count L[t.val] ≤ k) ∧
    (μ.parts.map f).prod = ∏ t : Fin L.length, f L[t.val] ^ μ.parts.count L[t.val] := by
  intro L
  have hLsort : (L : Multiset ℕ) = μ.parts.toFinset.val :=
    Multiset.sort_eq μ.parts.toFinset.val (· ≤ ·)
  refine ⟨(Finset.sum_le_sum fun t _ => Nat.le_mul_of_pos_right _ (μ.parts_pos
      (Multiset.mem_toFinset.mp ((Finset.mem_sort _).mp (List.getElem_mem t.isLt))))).trans_eq ?_,
    ?_⟩
  · rw [← List.sum_ofFn,
      show (List.ofFn fun t : Fin L.length => μ.parts.count L[t.val] * L[t.val]) =
        L.map fun q => μ.parts.count q * q from List.ext_getElem (by simp) fun _ _ _ => by simp,
      ← Multiset.sum_coe, ← Multiset.map_coe, hLsort, ← Finset.sum_eq_multiset_sum]
    simpa [smul_eq_mul] using
      (Finset.sum_multiset_count_of_subset μ.parts μ.parts.toFinset Subset.rfl).symm.trans
        μ.parts_sum
  · rw [← List.prod_ofFn,
      show (List.ofFn fun t : Fin L.length => f L[t.val] ^ μ.parts.count L[t.val]) =
        L.map fun q => f q ^ μ.parts.count q from List.ext_getElem (by simp) fun _ _ _ => by simp,
      ← Multiset.prod_coe, ← Multiset.map_coe, hLsort, ← Finset.prod_eq_multiset_prod,
      Finset.prod_multiset_map_count]

/-- Single-partition powering compilation via Ellison's powering lemma. -/
private theorem exists_depthFivePoweringCircuit_of_partition_term [Field K] [CharZero K] {n k : ℕ}
    (T : DepthThreeTerm K (Fin n)) (a : Fin n → K) (c : K) (μ : Nat.Partition k) :
    let u (j : Fin T.fanIn) : K := (∑ v : Fin n, T.term.coefficients j v * a v) + T.term.constants j
    let gS (j : Fin T.fanIn) : MvPolynomial (Fin n) K :=
      MvPolynomial.shift (fun v => -a v)
        (MvPolynomial.C (u j)⁻¹ * ∑ v : Fin n, MvPolynomial.C (T.term.coefficients j v) * X v)
    ∃ C : DepthFivePoweringCircuit K n,
      C.polynomial =
        MvPolynomial.C c * (μ.parts.map fun q => ∑ j : Fin T.fanIn, gS j ^ q).prod ∧
      C.outerDeg ≤ k ∧ C.innerDeg ≤ k ∧
      C.numInner ≤ T.fanIn * k ∧
      C.outerFanIn ≤ (k + 1) ^ Nat.sqrt (2 * k) := by
  classical
  intro u gS
  let L : List ℕ := μ.parts.toFinset.sort (· ≤ ·)
  let eOf (t : Fin L.length) : ℕ := μ.parts.count L[t.val]
  have hmem (t : Fin L.length) : L[t.val] ∈ μ.parts :=
    Multiset.mem_toFinset.mp ((Finset.mem_sort _).mp (List.getElem_mem t.isLt))
  have hE_le : ∑ t : Fin L.length, eOf t ≤ k := (partition_sort_identities μ (fun _ => (1 : ℕ))).1
  have hL_le_k : L.length ≤ k := by
    have h1 : ∑ t : Fin L.length, 1 ≤ ∑ t : Fin L.length, eOf t :=
      Finset.sum_le_sum fun t _ => Multiset.count_pos.mpr (hmem t)
    simpa using h1.trans hE_le
  obtain ⟨r, scale, coeff, hr, hell⟩ := exists_ellison_powering_monomial (K := K) eOf
  let eIn : Fin (T.fanIn * L.length) ≃ Fin T.fanIn × Fin L.length :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let C : DepthFivePoweringCircuit K n :=
    { numInner := T.fanIn * L.length
      linearConst := fun p =>
        -((u (eIn p).1)⁻¹ * ∑ v : Fin n, T.term.coefficients (eIn p).1 v * a v)
      linearCoeff := fun p v => (u (eIn p).1)⁻¹ * T.term.coefficients (eIn p).1 v
      innerExp := fun p => L[(eIn p).2.val]
      outerFanIn := r
      middleTerms := fun ℓ => (List.ofFn fun t : Fin L.length => List.ofFn fun j : Fin T.fanIn =>
        (coeff ℓ t, eIn.symm (j, t))).flatten
      outerExp := fun _ => ∑ t : Fin L.length, eOf t
      outerCoeff := fun ℓ => c * scale ℓ }
  have hlin (p : Fin (T.fanIn * L.length)) : C.linearPoly p = gS (eIn p).1 := by
    simp only [C, DepthFivePoweringCircuit.linearPoly, gS, map_mul, shift_C_eq, map_sum,
      MvPolynomial.shift_X, mul_add, Finset.sum_add_distrib, map_neg, Finset.mul_sum,
      Finset.sum_neg_distrib, mul_neg, ← mul_assoc]
    ring
  have hmid (ℓ : Fin r) : C.middlePoly ℓ =
      ∑ t : Fin L.length, coeff ℓ t • ∑ j : Fin T.fanIn, gS j ^ L[t.val] := by
    simp only [C, DepthFivePoweringCircuit.middlePoly, List.map_flatten, List.sum_flatten,
      Function.comp_def, List.map_ofFn, List.sum_ofFn, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    rw [DepthFivePoweringCircuit.innerPowPoly, hlin]
    simp
  refine ⟨C, ?_, C.outerDeg_le_iff.mpr fun _ => hE_le,
    C.innerDeg_le_iff.mpr fun p => μ.le_of_mem_parts (hmem (eIn p).2),
    Nat.mul_le_mul_left T.fanIn hL_le_k,
    hr.trans <| (Nat.pow_le_pow_left (Nat.add_le_add_right hE_le 1) _).trans <|
      Nat.pow_le_pow_right (Nat.succ_pos k) ((Finset.length_sort _).trans_le
        (Cslib.card_distinctParts_le_sqrt μ))⟩
  rw [(partition_sort_identities μ fun q => ∑ j : Fin T.fanIn, gS j ^ q).2,
    ← hell (fun t => ∑ j : Fin T.fanIn, gS j ^ L[t.val]), Finset.mul_sum,
    DepthFivePoweringCircuit.polynomial]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [DepthFivePoweringCircuit.outerPowPoly, hmid]
  dsimp only [C]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, mul_assoc]

/-- Term-component compilation via Newton-Girard and `DepthFivePoweringCircuit.sumFin`. -/
private theorem exists_depthFivePoweringCircuit_of_term_component [Field K] [CharZero K] {n k : ℕ}
    (T : DepthThreeTerm K (Fin n)) (a : Fin n → K)
    (hval : ∀ j : Fin T.fanIn,
      (∑ v : Fin n, T.term.coefficients j v * a v) + T.term.constants j ≠ 0) :
    ∃ C : DepthFivePoweringCircuit K n,
      C.polynomial =
        MvPolynomial.shift (fun v => -a v)
          (MvPolynomial.homogeneousComponent k (MvPolynomial.shift a T.polynomial)) ∧
      C.outerDeg ≤ k ∧ C.innerDeg ≤ k ∧
      C.numInner ≤ T.fanIn * (k + 1) * (k + 1) ^ (3 * Nat.sqrt (2 * k)) ∧
      C.outerFanIn ≤ (k + 1) ^ (3 * Nat.sqrt (2 * k)) := by
  classical
  let u (j : Fin T.fanIn) : K := (∑ v : Fin n, T.term.coefficients j v * a v) + T.term.constants j
  let ePart : Fin (Fintype.card (Nat.Partition k)) ≃ Nat.Partition k := (Fintype.equivFin _).symm
  choose Cs hCp hCo hCi hCn hCf using fun idx : Fin (Fintype.card (Nat.Partition k)) =>
    exists_depthFivePoweringCircuit_of_partition_term T a
      ((∏ j : Fin T.fanIn, u j) * Cslib.Circuits.DepthThree.newtonCoeff K (ePart idx)) (ePart idx)
  have hP := Cslib.card_partition_le_pow_sqrt k
  have hpow3 : (k + 1) ^ (2 * Nat.sqrt (2 * k)) * (k + 1) ^ Nat.sqrt (2 * k) =
      (k + 1) ^ (3 * Nat.sqrt (2 * k)) := by
    rw [← pow_add]
    congr 1
    omega
  refine ⟨DepthFivePoweringCircuit.sumFin Cs, ?_,
    DepthFivePoweringCircuit.outerDeg_sumFin_le Cs hCo,
    DepthFivePoweringCircuit.innerDeg_sumFin_le Cs hCi, ?_, ?_⟩
  · rw [DepthFivePoweringCircuit.polynomial_sumFin,
      homogeneousComponent_shift_depthThreeTerm T a hval, map_sum,
      Fintype.sum_equiv ePart _ _ fun idx => ?_]
    rw [hCp idx, map_mul (MvPolynomial.shift _), shift_C_eq, map_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun _ _ => by simp [map_sum, map_pow]
  · rw [DepthFivePoweringCircuit.numInner_sumFin]
    refine (Finset.sum_le_sum fun idx _ => hCn idx).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul (hP.trans (Nat.pow_le_pow_right (by omega : 0 < k + 1)
        (show 2 * Nat.sqrt (2 * k) ≤ 3 * Nat.sqrt (2 * k) by omega)))
      (Nat.mul_le_mul_left T.fanIn (show k ≤ k + 1 by omega))).trans_eq (by ring)
  · rw [DepthFivePoweringCircuit.outerFanIn_sumFin]
    refine (Finset.sum_le_sum fun idx _ => hCf idx).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hP).trans_eq hpow3

/-- Filtering out zero-factor terms and choosing an affine shift point `a` where every surviving
linear factor is nonzero ([GuptaKamathKayalSaptharishi2013, §5.2, p. 14]). -/
private theorem exists_nonvanishing_shift_depthThreeCircuit [Field K] [Infinite K] {n : ℕ}
    (D : DepthThreeCircuit K (Fin n)) :
    ∃ (surv : List (DepthThreeTerm K (Fin n))) (a : Fin n → K),
      (surv.map DepthThreeTerm.polynomial).sum = D.polynomial ∧
      surv.length ≤ D.topFanIn ∧
      (surv.map DepthThreeTerm.fanIn).sum ≤ (D.terms.map DepthThreeTerm.fanIn).sum ∧
      ∀ (i : Fin surv.length) (j : Fin surv[i].fanIn),
        (∑ v : Fin n, surv[i].term.coefficients j v * a v) + surv[i].term.constants j ≠ 0 := by
  classical
  let linFac (T : DepthThreeTerm K (Fin n)) (j : Fin T.fanIn) : MvPolynomial (Fin n) K :=
    (∑ v : Fin n, T.term.coefficients j v • X v) + MvPolynomial.C (T.term.constants j)
  let p (T : DepthThreeTerm K (Fin n)) : Bool := decide (∀ j : Fin T.fanIn, linFac T j ≠ 0)
  let surv := D.terms.filter p
  have hfilt : ∀ L : List (DepthThreeTerm K (Fin n)),
      ((L.filter p).map DepthThreeTerm.polynomial).sum = (L.map DepthThreeTerm.polynomial).sum ∧
      ((L.filter p).map DepthThreeTerm.fanIn).sum ≤ (L.map DepthThreeTerm.fanIn).sum := by
    intro L
    induction L with
    | nil => simp
    | cons T ts ih =>
      by_cases hT : ∀ j : Fin T.fanIn, linFac T j ≠ 0
      · simp [p, hT, ih.1, ih.2]
      · obtain ⟨j0, hj0⟩ := not_forall.mp hT
        have hT0 : T.polynomial = 0 := Finset.prod_eq_zero (Finset.mem_univ j0) (not_not.mp hj0)
        refine ⟨by simp [p, hT, hT0, ih.1], ?_⟩
        simp only [List.filter_cons, p, decide_eq_true_eq, hT, ↓reduceIte, List.map_cons,
          List.sum_cons]
        exact ih.2.trans (Nat.le_add_left _ _)
  let allFacs := surv.flatMap fun T => List.ofFn (linFac T)
  have hPne : allFacs.prod ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨T, hT, hfac⟩ := List.mem_flatMap.mp h0
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hfac
    exact (of_decide_eq_true (List.mem_filter.mp hT).2 j) hj
  obtain ⟨a, ha⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero hPne
  refine ⟨surv, a, (hfilt D.terms).1, List.length_filter_le _ _, (hfilt D.terms).2,
    fun i j h0 => ha <| by
      rw [map_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨linFac surv[i] j,
        List.mem_flatMap.mpr ⟨surv[i], List.getElem_mem i.isLt, List.mem_ofFn.mpr ⟨j, rfl⟩⟩, by
        simpa [linFac, map_add, map_sum, smul_eq_C_mul, map_mul, eval_C, eval_X] using h0⟩)⟩

/-- **GKKS Section 5.2 converse (`ΣΠΣ → Σ-^-Σ-^-Σ`, exact `ℕ` gate-count bound)**
([GuptaKamathKayalSaptharishi2013, §5.2 Lemma 5.6, pp. 14-16]): over every
`[Field K] [CharZero K]`, any `DepthThreeCircuit K (Fin n)` computing a degree-`≤ d` polynomial
compiles into an equivalent `DepthFivePoweringCircuit K n` of inner and outer degree `≤ d` and
internal gate count `C.size ≤ 2 * (D.totalSize + 1) * (d + 1) ^ (3 * Nat.sqrt (2 * d) + 2)` (note
`C.size` counts internal gates matching `toPoweringCircuit.internalGateCount`, not wires). -/
theorem exists_depthFivePoweringCircuit_of_depthThree [Field K] [CharZero K] {n d : ℕ}
    (D : DepthThreeCircuit K (Fin n)) (hdeg : D.polynomial.totalDegree ≤ d) :
    ∃ C : DepthFivePoweringCircuit K n,
      C.polynomial = D.polynomial ∧
      C.outerDeg ≤ d ∧ C.innerDeg ≤ d ∧
      C.size ≤ 2 * (D.totalSize + 1) * (d + 1) ^ (3 * Nat.sqrt (2 * d) + 2) := by
  classical
  obtain ⟨surv, a, hsurv_poly, hsurv_le, hsurv_fan, hval⟩ :=
    exists_nonvanishing_shift_depthThreeCircuit D
  let eIdx : Fin (surv.length * (d + 1)) ≃ Fin surv.length × Fin (d + 1) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  choose Cs hCp hCo hCi hCn hCf using fun q : Fin surv.length × Fin (d + 1) =>
    exists_depthFivePoweringCircuit_of_term_component (k := q.2.val) surv[q.1] a (hval q.1)
  let C := DepthFivePoweringCircuit.sumFin (fun p => Cs (eIdx p))
  refine ⟨C, ?_,
    DepthFivePoweringCircuit.outerDeg_sumFin_le _ fun p =>
      (hCo _).trans (Nat.lt_succ_iff.mp (eIdx p).2.isLt),
    DepthFivePoweringCircuit.innerDeg_sumFin_le _ fun p =>
      (hCi _).trans (Nat.lt_succ_iff.mp (eIdx p).2.isLt), ?_⟩
  · rw [DepthFivePoweringCircuit.polynomial_sumFin, eIdx.sum_comp (fun q => (Cs q).polynomial),
      Finset.sum_congr rfl fun q _ => hCp q, Fintype.sum_prod_type_right]
    simp_rw [← map_sum,
      show ∑ i : Fin surv.length, surv[i].polynomial = D.polynomial from
        (List.sum_ofFn ..).symm.trans <|
          (congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp)).trans hsurv_poly]
    conv_rhs => rw [← MvPolynomial.shift_neg_shift a D.polynomial]
    refine congrArg (MvPolynomial.shift (fun v => -a v)) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      MvPolynomial.homogeneousComponent k (MvPolynomial.shift a D.polynomial))]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (MvPolynomial.shift a D.polynomial)]
    exact (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right
      ((MvPolynomial.totalDegree_shift_le a D.polynomial).trans hdeg) 1)) fun k _ hnot =>
      MvPolynomial.homogeneousComponent_eq_zero k _
        (Nat.lt_of_succ_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hnot)))).symm
  · set P := (d + 1) ^ (3 * Nat.sqrt (2 * d))
    have hPk (k : ℕ) (hk : k ≤ d) : (k + 1) ^ (3 * Nat.sqrt (2 * k)) ≤ P :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos d)
        (Nat.mul_le_mul_left 3 (Nat.sqrt_le_sqrt (by omega))))
    have h2 : C.outerFanIn ≤ D.topFanIn * ((d + 1) * (d + 1) * P) := by
      rw [DepthFivePoweringCircuit.outerFanIn_sumFin]
      refine (Finset.sum_le_sum fun p _ => (hCf _).trans
        (hPk _ (Nat.lt_succ_iff.mp (eIdx p).2.isLt))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
      exact Nat.mul_le_mul hsurv_le (Nat.mul_le_mul_right P (by nlinarith))
    have h3 : C.numInner ≤ (D.terms.map DepthThreeTerm.fanIn).sum * ((d + 1) * (d + 1) * P) := by
      rw [DepthFivePoweringCircuit.numInner_sumFin, eIdx.sum_comp (fun q => (Cs q).numInner),
        Fintype.sum_prod_type]
      refine (Finset.sum_le_sum (g := fun i : Fin surv.length =>
          surv[i].fanIn * ((d + 1) * (d + 1) * P)) fun i _ =>
        (Finset.sum_le_sum (g := fun _ => surv[i].fanIn * (d + 1) * P) fun k _ =>
          (hCn (i, k)).trans (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (show k.val + 1 ≤ d + 1 by omega))
            (hPk _ (Nat.lt_succ_iff.mp k.isLt)))).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring)).trans ?_
      rw [← Finset.sum_mul, show ∑ i : Fin surv.length, surv[i].fanIn =
          (surv.map DepthThreeTerm.fanIn).sum from (List.sum_ofFn ..).symm.trans
            (congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp))]
      exact Nat.mul_le_mul_right _ hsurv_fan
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos d)
    rw [DepthFivePoweringCircuit.size, pow_add, sq,
      show (d + 1) ^ (3 * Nat.sqrt (2 * d)) = P from rfl]
    simp only [DepthThreeCircuit.totalSize, DepthThreeCircuit.topFanIn] at h2 ⊢
    nlinarith [show 1 ≤ (d + 1) * (d + 1) * P by nlinarith]

/-- **GKKS Section 5.2 converse (`ΣΠΣ → Σ-^-Σ-^-Σ`, `2 ^ (O(√d * log d))` gate-count bound)**
([GuptaKamathKayalSaptharishi2013, §5.2 Lemma 5.6, pp. 14-16]): real-exponential form of
`exists_depthFivePoweringCircuit_of_depthThree`. -/
theorem exists_depthFivePoweringCircuit_of_depthThree_rpow [Field K] [CharZero K] {n d : ℕ}
    (D : DepthThreeCircuit K (Fin n)) (hdeg : D.polynomial.totalDegree ≤ d) :
    ∃ C : DepthFivePoweringCircuit K n,
      C.polynomial = D.polynomial ∧
      C.outerDeg ≤ d ∧ C.innerDeg ≤ d ∧
      (C.size : ℝ) ≤
        ((D.totalSize + 1) : ℝ) *
          (2 : ℝ) ^ (9 * √((max 1 d : ℕ) : ℝ) * Real.logb 2 ((d : ℝ) + 2)) := by
  obtain ⟨C, hCp, hCo, hCi, hCsz⟩ := exists_depthFivePoweringCircuit_of_depthThree D hdeg
  refine ⟨C, hCp, hCo, hCi, (Nat.cast_le.mpr hCsz).trans ?_⟩
  have h1sq : (1 : ℝ) ≤ √(max (1 : ℝ) d) := by simp
  have hsq : (Nat.sqrt (2 * d) : ℝ) ≤ 2 * √(max (1 : ℝ) d) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ max (1 : ℝ) d),
      show ((Nat.sqrt (2 * d) : ℝ)) ^ 2 ≤ 4 * max (1 : ℝ) d by
        cast_nlinarith [Nat.sqrt_le (2 * d), le_max_right (1 : ℝ) d],
      Nat.cast_nonneg (α := ℝ) (Nat.sqrt (2 * d))]
  have hpow : (2 : ℝ) * (((d + 1) ^ (3 * Nat.sqrt (2 * d) + 2) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (9 * √(max (1 : ℝ) d) * Real.logb 2 ((d : ℝ) + 2)) :=
    (two_rpow_mul (u := 1) (by norm_num) (nat_pow_rpow_le (nat_add_one_le_two_rpow_logb d) le_rfl)
      (by positivity)).trans (two_rpow_le (by cast_nlinarith [logb_add_two_ge_one d]))
  rw [show ((2 * (D.totalSize + 1) * (d + 1) ^ (3 * Nat.sqrt (2 * d) + 2) : ℕ) : ℝ) =
      ((D.totalSize + 1) : ℝ) * (2 * (((d + 1) ^ (3 * Nat.sqrt (2 * d) + 2) : ℕ) : ℝ)) by
    push_cast
    ring]
  simpa [Nat.cast_max, Nat.cast_one] using mul_le_mul_of_nonneg_left hpow (by positivity)

end Section52Converse

/-! ### 5. Concrete boundary and non-vacuity witnesses -/

section Witnesses

/-- Boundary (`d = 0, n = 0`), Ellison `(2, 2)`, `ℚ` `X 0 * X 1` roundtrip, and `detFamily ℚ`
at `d = 2` non-vacuity witnesses. -/
private example :
    (∃ C : DepthFivePoweringCircuit ℚ 0,
      C.polynomial = (0 : MvPolynomial (Fin 0) ℚ) ∧ C.outerDeg = 0 ∧ C.innerDeg = 0 ∧
      C.size ≤ 2) ∧
    (∃ (r : ℕ) (coeff : Fin r → Fin 2 → ℚ),
      r ≤ 9 ∧ ∃ scale : Fin r → ℚ,
        ∑ ℓ : Fin r, MvPolynomial.C (scale ℓ) *
          (∑ j : Fin 2, MvPolynomial.C (coeff ℓ j) * X j) ^ 2 =
        (X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) ∧
    (∃ (D : DepthThreeCircuit ℚ (Fin 2)) (C5 : DepthFivePoweringCircuit ℚ 2),
      D.polynomial = X 0 * X 1 ∧ D.toSPCircuit.polynomial = X 0 * X 1 ∧
      D.toSPCircuit.productDepth ≤ 1 ∧
      C5.polynomial = X 0 * X 1 ∧ C5.outerDeg ≤ 2 ∧ C5.innerDeg ≤ 2) ∧
    (∃ D : DepthThreeCircuit ℚ (Fin 4),
      D.polynomial = (detFamily ℚ).poly 2 ∧ D.toSPCircuit.productDepth ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let D0 : DepthThreeCircuit ℚ (Fin 0) := ⟨[]⟩
    obtain ⟨C, hCp, hCo, hCi, hCsz⟩ := exists_depthFivePoweringCircuit_of_depthThree
      (d := 0) D0 (by simp [D0, DepthThreeCircuit.polynomial])
    exact ⟨C, by simpa [D0, DepthThreeCircuit.polynomial] using hCp,
      Nat.eq_zero_of_le_zero hCo, Nat.eq_zero_of_le_zero hCi,
      by simpa [D0, DepthThreeCircuit.totalSize] using hCsz⟩
  · obtain ⟨r, coeff, hr, hspan⟩ := exists_ellison_powering (K := ℚ) 2 2
    obtain ⟨scale, hscale⟩ := hspan _ ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))
    exact ⟨r, coeff, by simpa using hr, scale, hscale⟩
  · let c : Circuit (arithSignature ℚ) 2 1 := Circuit.oneGate ArithOp.mul fun i : Fin 2 => i
    have hc : c.polynomial 0 = (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
      simp [c, Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith]
    have hdeg : (c.polynomial 0).totalDegree ≤ 2 :=
      hc ▸ (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    obtain ⟨D, hDp, _, hpd, _⟩ := exists_depthThreeCircuit_of_circuit c (by omega) hdeg
    obtain ⟨C5, hC5p, hC5o, hC5i, _⟩ := exists_depthFivePoweringCircuit_of_depthThree_rpow (d := 2)
      D (hDp ▸ hdeg)
    exact ⟨D, C5, hDp.trans hc, by rw [DepthThreeCircuit.polynomial_toSPCircuit, hDp, hc], hpd,
      hC5p.trans (hDp.trans hc), hC5o, hC5i⟩
  · obtain ⟨_, _, hdet⟩ := exists_depthThreeCircuit_det ℚ
    obtain ⟨D, hDp, _, hpd, _⟩ := hdet 2 (by omega)
    exact ⟨D, hDp, hpd⟩

/-- Degenerate `b = 0` (`exists_depthThreeCircuit_of_depthFive_base`) and `d = 0`
(`exists_depthThreeCircuit_of_homogMatrixABP`) boundary witnesses. -/
private example :
    (∃ C3 : DepthThreeCircuit ℚ (Fin 1),
      C3.polynomial = MvPolynomial.C 5 ∧ C3.topFanIn ≤ 1 ∧ C3.totalSize ≤ 2) ∧
    (∃ D : DepthThreeCircuit ℚ (Fin 1),
      D.polynomial = (1 : MvPolynomial (Fin 1) ℚ) ∧ (D.totalSize : ℝ) ≤ 1) := by
  refine ⟨?_, ?_⟩
  · let C5 : DepthFivePoweringCircuit ℚ 1 :=
      ⟨1, fun _ => 0, fun _ _ => 1, fun _ => 0, 1, fun _ => [(1, 0)], fun _ => 0, fun _ => 5⟩
    obtain ⟨C3, hpoly, htop, _, htot⟩ := exists_depthThreeCircuit_of_depthFive_base (a := 0)
      (b := 0) C5 (fun _ _ h => Or.inl
        (by simpa [C5] using congrArg Prod.fst (by simpa [C5] using h)))
      ⟨fun _ => rfl, fun _ => rfl⟩
    exact ⟨C3, by simpa [C5, DepthFivePoweringCircuit.polynomial,
        DepthFivePoweringCircuit.outerPowPoly] using hpoly,
      by simpa [C5, DepthFivePoweringCircuit.innerFanIn] using htop,
      by simpa [C5, DepthFivePoweringCircuit.innerFanIn] using htot⟩
  · let P : MatrixABP ℚ 1 0 := ⟨fun e => absurd (Fin.eq_zero e.col ▸ e.lt) (Fin.not_lt_zero _)⟩
    have hPpoly : P.poly = 1 := by simp [MatrixABP.poly]
    obtain ⟨D, hDp, hDsz⟩ := exists_depthThreeCircuit_of_homogMatrixABP (d := 0) P
      (fun e => absurd (Fin.eq_zero e.col ▸ e.lt) (Fin.not_lt_zero _))
      (by simpa [hPpoly] using MvPolynomial.isHomogeneous_one (Fin 1) ℚ)
    exact ⟨D, hDp.trans hPpoly, by simpa using hDsz⟩

end Witnesses

end Cslib.Circuits.Arithmetic.DepthReduction
