/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Weil Kloosterman bounds, Salié sums, diagonal hypersurfaces, and Carlitz–Uchiyama laws

Client-test module for `CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama`
exercising concrete finite-field instantiations (including characteristic `2` and nontrivial
square-root regimes).
-/

section KloostermanSalieAndCarlitzUchiyamaChecks

open Cslib.NumberTheory Finset Polynomial

-- Concrete Gauss sum norm on ZMod 5 (trivial and quadratic characters)
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    gaussSum (1 : MulChar (ZMod 5) ℂ) ZMod.stdAddChar = -1 ∧
      ‖gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ))
          ZMod.stdAddChar‖ = Real.sqrt 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  refine ⟨(gaussSum_norm_sq hψ 1).left rfl, ?_⟩
  have hχ : (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    intro h1
    have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    have hsq := gaussSum_quadraticChar_sq (ZMod 5) hchar hψ
    have hg1 : gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ))
        ZMod.stdAddChar = -1 := by
      rw [h1]
      exact (gaussSum_norm_sq hψ 1).left rfl
    rw [hg1, ZMod.card] at hsq
    have hnorm := congrArg norm hsq
    have hq_norm : ‖(quadraticChar (ZMod 5) (-1) : ℂ)‖ = 1 := by
      have hsq1 : (quadraticChar (ZMod 5) (-1)) ^ 2 = 1 := by
        rw [← map_pow, neg_one_sq, map_one]
      have hsqC : (quadraticChar (ZMod 5) (-1) : ℂ) ^ 2 = 1 := by exact_mod_cast hsq1
      have hn : ‖(quadraticChar (ZMod 5) (-1) : ℂ)‖ ^ 2 = 1 := by
        rw [← norm_pow, hsqC, norm_one]
      nlinarith [norm_nonneg (quadraticChar (ZMod 5) (-1) : ℂ)]
    rw [norm_mul, hq_norm] at hnorm
    norm_num at hnorm
  have hnorm := ((gaussSum_norm_sq hψ _).right hχ).right
  simpa only [ZMod.card, Nat.cast_ofNat] using hnorm

-- Concrete quadratic Gauss sum square on ZMod 5
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar ^ 2 =
      (quadraticChar (ZMod 5) (-1) : ℂ) * 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h := gaussSum_quadraticChar_sq (ZMod 5) hchar hψ
  simpa only [ZMod.card, Nat.cast_ofNat] using h

-- Concrete Jacobi sum norm on ZMod 5 using a quartic character
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let χ : MulChar (ZMod 5) ℂ :=
      { toFun := fun x =>
          match x with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => Complex.I
          | ⟨3, _⟩ => -Complex.I
          | ⟨4, _⟩ => -1
        map_one' := rfl
        map_mul' := fun a b => by
          fin_cases a <;> fin_cases b <;>
            simp [Complex.I_mul_I] <;> rfl
        map_nonunit' := fun a ha => by
          have h0 : a = 0 := by_contra fun h => ha (isUnit_iff_ne_zero.mpr h)
          subst h0
          rfl }
    jacobiSum χ χ * gaussSum (χ * χ) ZMod.stdAddChar =
        gaussSum χ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar ∧
      ‖jacobiSum χ χ‖ = Real.sqrt 5 := by
  intro _ χ
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have h2ne : (2 : ZMod 5) ≠ 0 := by
    intro h0
    have hv : (2 : ZMod 5).val = (0 : ZMod 5).val := congrArg ZMod.val h0
    exact absurd hv (by decide)
  have hχ : χ ≠ 1 := by
    intro h1
    have h2 := DFunLike.congr_fun h1 (2 : ZMod 5)
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h2ne)] at h2
    have hI : Complex.I = 1 := h2
    have him := congrArg Complex.im hI
    norm_num at him
  have hχ2 : χ * χ ≠ 1 := by
    intro h1
    have h2 := DFunLike.congr_fun h1 (2 : ZMod 5)
    rw [MulChar.mul_apply, MulChar.one_apply (isUnit_iff_ne_zero.mpr h2ne)] at h2
    have hneg : Complex.I * Complex.I = 1 := h2
    rw [Complex.I_mul_I] at hneg
    norm_num at hneg
  have h := jacobiSum_mul_gaussSum_and_norm hχ hχ hχ2 hψ
  simpa only [ZMod.card, Nat.cast_ofNat] using h

-- Concrete Weil diagonal hypersurface point-count bound on ZMod 5
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    |(#{x : Fin 2 → ZMod 5 | ∑ i : Fin 2, (1 : ZMod 5) * x i ^ 2 = 1} : ℝ) - 5| ≤
        Real.sqrt 5 ∧
      |(#{x : Fin 2 → ZMod 5 | ∑ i : Fin 2, (1 : ZMod 5) * x i ^ 2 = 0} : ℝ) - 5| ≤ 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ha : ∀ i : Fin 2, (1 : ZMod 5) ≠ 0 := fun _ => one_ne_zero
  have hd : ∀ i : Fin 2, 1 ≤ (2 : ℕ) := fun _ => by decide
  have h1 := (abs_card_diagonal_hypersurface_sub_le (ZMod 5) (n := 2) (by decide)
    (fun _ => 1) ha (fun _ => 2) hd 1).left one_ne_zero
  have h0 := (abs_card_diagonal_hypersurface_sub_le (ZMod 5) (n := 2) (by decide)
    (fun _ => 1) ha (fun _ => 2) hd 0).right rfl 0
  refine ⟨?_, ?_⟩
  · have hgcd : Nat.gcd 2 (Fintype.card (ZMod 5) - 1) = 2 := by rw [ZMod.card]; decide
    rw [ZMod.card] at h1
    have hpow : (5 : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt 5 := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    simpa [hgcd, hpow] using h1
  · have hgcd : Nat.gcd 2 (Fintype.card (ZMod 5) - 1) = 2 := by rw [ZMod.card]; decide
    rw [ZMod.card] at h0
    simpa [hgcd] using h0

-- Concrete Kloosterman moments in characteristic 2 (ZMod 2)
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    kloostermanSum ZMod.stdAddChar (0 : ZMod 2) 1 = -1 ∧
      (∑ a : ZMod 2, ‖kloostermanSum ZMod.stdAddChar a 1‖ ^ 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 2) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  obtain ⟨_, h0, _, h2, _⟩ :=
    kloostermanSum_moments (ZMod 2) hψ (one_ne_zero : (1 : ZMod 2) ≠ 0)
  rw [ZMod.card] at h2
  refine ⟨h0, ?_⟩
  norm_num at h2
  exact h2

-- Concrete Salié bound on ZMod 5
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ‖salieSum ZMod.stdAddChar (1 : ZMod 5) 1‖ ≤ 2 * Real.sqrt 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h := (salieSum_eq_and_norm_le (ZMod 5) hchar hψ
    (one_ne_zero : (1 : ZMod 5) ≠ 0) (one_ne_zero : (1 : ZMod 5) ≠ 0)).right
  simpa only [ZMod.card, Nat.cast_ofNat] using h

-- Concrete Kloosterman Frobenius roots in characteristic 2 (ZMod 2)
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ α β : ℂ, α + β = -kloostermanSum (traceAddChar 2 (ZMod 2)) 1 1 ∧
      α * β = 2 ∧ ‖α‖ = Real.sqrt 2 ∧ ‖β‖ = Real.sqrt 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := exists_kloosterman_frobenius_roots (ZMod 2) (p := 2) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  simpa only [ZMod.card, Nat.cast_ofNat] using h

-- Nontrivial-regime Weil Kloosterman bound on ZMod 1009 (2 * √1009 < 1009)
example :
    have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    ‖kloostermanSum ZMod.stdAddChar (1 : ZMod 1009) 1‖ ≤ 2 * Real.sqrt 1009 ∧
      2 * Real.sqrt 1009 < 1009 := by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 1009) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have h := (norm_kloostermanSum_le_two_mul_sqrt (ZMod 1009) hψ (a := 1) (b := 1)
    (Or.inl (one_ne_zero : (1 : ZMod 1009) ≠ 0))).left
  rw [ZMod.card] at h
  refine ⟨by simpa only [Nat.cast_ofNat] using h, ?_⟩
  have hsq : Real.sqrt (1009 : ℝ) < 500 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

-- Concrete Carlitz-Uchiyama bound on ZMod 7 and in characteristic 2 (ZMod 2)
example :
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    ‖∑ x : ZMod 7, ZMod.stdAddChar ((X ^ 3 + X : (ZMod 7)[X]).eval x)‖ ≤ 2 * Real.sqrt 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 7) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have hdeg : (X ^ 3 + X : (ZMod 7)[X]).natDegree = 3 := by
    have hlt : (X : (ZMod 7)[X]).natDegree < (X ^ 3 : (ZMod 7)[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hd : ¬ ringChar (ZMod 7) ∣ (X ^ 3 + X : (ZMod 7)[X]).natDegree := by
    rw [ZMod.ringChar_zmod_n, hdeg]
    decide
  have h := norm_sum_addChar_eval_le (ZMod 7) hψ (X ^ 3 + X) hd
  rw [ZMod.card, hdeg] at h
  simpa only [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat] using h

example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ‖∑ x : ZMod 2, ZMod.stdAddChar ((X ^ 3 + X : (ZMod 2)[X]).eval x)‖ ≤ 2 * Real.sqrt 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 2) ℂ) ≠ 1 := fun h1 =>
    one_ne_zero (ZMod.injective_stdAddChar
      ((DFunLike.congr_fun h1 1).trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have hdeg : (X ^ 3 + X : (ZMod 2)[X]).natDegree = 3 := by
    have hlt : (X : (ZMod 2)[X]).natDegree < (X ^ 3 : (ZMod 2)[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hd : ¬ ringChar (ZMod 2) ∣ (X ^ 3 + X : (ZMod 2)[X]).natDegree := by
    rw [ZMod.ringChar_zmod_n, hdeg]
    decide
  have h := norm_sum_addChar_eval_le (ZMod 2) hψ (X ^ 3 + X) hd
  rw [ZMod.card, hdeg] at h
  simpa only [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat] using h

-- Concrete Artin-Schreier dichotomy witness on ZMod 5
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ‖∑ x : ZMod 5, traceAddChar 5 (ZMod 5) ((X ^ 5 - X + C 1 : (ZMod 5)[X]).eval x)‖ = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := (norm_sum_traceAddChar_eval_dichotomy (ZMod 5) (p := 5)
    (X ^ 5 - X + C 1)).right ⟨X, 1, rfl⟩
  simpa only [ZMod.card, Nat.cast_ofNat] using h

-- Concrete non-canonical character counterexample over F_4
example :
    ∃ (F : Type) (hF : Field F) (hfin : Fintype F),
      letI := hF; letI := hfin;
      Fintype.card F = 4 ∧
      ∃ (ψ : AddChar F ℂ) (f : F[X]),
        ψ ≠ 1 ∧ f.natDegree = 2 ∧
        (∀ (h : F[X]) (c : F), f ≠ h ^ 2 - h + C c) ∧
        ‖∑ x : F, ψ (f.eval x)‖ = 4 := by
  obtain ⟨F, hF, hfin, hcard, ψ, f, hψ, hdeg, hnot, hnorm⟩ :=
    exists_noncanonical_addChar_artinSchreier_counterexample
  exact ⟨F, hF, hfin, hcard, ψ, f, hψ, hdeg, hnot, hnorm⟩

-- Concrete dual binary BCH weight sandwich over ZMod 2 (r = 1, t = 1)
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := ∑ j : Fin 1, C (1 : ZMod 2) * X ^ (2 * j.val + 1)
    ((#{x : ZMod 2 | x ≠ 0 ∧ Algebra.trace (ZMod 2) (ZMod 2) (f.eval x) ≠ 0} : ℤ) - 1) ^ 2 ≤ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := carlitz_uchiyama_dual_bch_weight_sq_le (ZMod 2) (r := 1) (t := 1) le_rfl
    (by rw [ZMod.card]; rfl) le_rfl (fun _ => 1) ⟨0, one_ne_zero⟩
  simpa using h

-- Concrete modular-inverse short-interval discrepancy on ZMod 7
example :
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    let I : Finset (ZMod 7) := (range 3).image fun k : ℕ => (0 : ZMod 7) + (k : ZMod 7)
    |(#{x ∈ I | x ≠ 0 ∧ (1 : ZMod 7) * x⁻¹ ∈ I} : ℝ) - (3 * 3 : ℝ) / 7| ≤
      2 * Real.sqrt 7 * (1 + Real.log 7) ^ 2 + 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact abs_card_inv_mem_interval_sub_le (p := 7) (one_ne_zero : (1 : ZMod 7) ≠ 0) 0 0
    (by decide : 3 ≤ 7) (by decide : 3 ≤ 7)

end KloostermanSalieAndCarlitzUchiyamaChecks
