/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Foundations.Data.Code.AdditiveFoldedReedSolomon
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for `AdditiveFoldedReedSolomon`

Strict `module` regression tests with strictly zero `Real`/`Complex` imports (`assert_not_exists`),
binder-free non-vacuous concrete witnesses covering finite-code list-decodability, Singleton-exact
additive folded Reed–Solomon codes, corrupted-word interpolation and affine subspace pinning,
nontrivial (`L < |C|`) prime-field capacity list decoding past unique decoding and beating both
rate and distance Johnson bounds, forward-difference Casorati Wronskians, and Artin–Schreier
`k = p + 1` sharpness.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Data.Code.AdditiveFoldedReedSolomon

open Cslib.Code.AlgebraicList Finset Polynomial

/-! ### 1. Finite-Code List-Decodability Witness -/

example :
    let C : Finset (Fin 3 → ZMod 2) := {0, fun _ => 1}
    IsListDecodableNat (C : Set (Fin 3 → ZMod 2)) 1 1 := by
  intro C
  rw [isListDecodableNat_coe_iff]
  decide

/-! ### 2. Exact `finrank` and Singleton-Optimal Minimum Distance Witnesses (`𝔽₇`) -/

example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let α : Fin 2 → ZMod 7 := fun i => ((3 * i.val : ℕ) : ZMod 7)
    Module.finrank (ZMod 7) (additiveFoldedRS α (1 : ZMod 7) 3 4) = 4 ∧
    (∀ c₁ ∈ additiveFoldedRS α (1 : ZMod 7) 3 4, ∀ c₂ ∈ additiveFoldedRS α (1 : ZMod 7) 3 4,
      c₁ ≠ c₂ → 1 ≤ blockDist c₁ c₂) ∧
    ∃ c ∈ additiveFoldedRS α (1 : ZMod 7) 3 4, c ≠ 0 ∧ blockDist c 0 = 1 := by
  have hwin : Function.Injective fun p : Fin 2 × Fin 3 =>
      ((3 * p.1.val : ℕ) : ZMod 7) + (p.2.val : ZMod 7) * (1 : ZMod 7) := by
    decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨finrank_additiveFoldedRS (by decide) hwin, fun c₁ hc₁ c₂ hc₂ hne => ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      le_blockDist_of_mem_additiveFoldedRS (by decide) (by decide) hwin hc₁ hc₂ hne
  · exact exists_mem_additiveFoldedRS_blockDist_eq (by decide) (by decide) hwin

example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let α : Fin 3 → ZMod 7 := fun i => ((2 * i.val : ℕ) : ZMod 7)
    Module.finrank (ZMod 7) (additiveFoldedRS α (1 : ZMod 7) 2 3) = 3 ∧
    (∀ c₁ ∈ additiveFoldedRS α (1 : ZMod 7) 2 3, ∀ c₂ ∈ additiveFoldedRS α (1 : ZMod 7) 2 3,
      c₁ ≠ c₂ → 2 ≤ blockDist c₁ c₂) ∧
    ∃ c ∈ additiveFoldedRS α (1 : ZMod 7) 2 3, c ≠ 0 ∧ blockDist c 0 = 2 := by
  have hwin : Function.Injective fun p : Fin 3 × Fin 2 =>
      ((2 * p.1.val : ℕ) : ZMod 7) + (p.2.val : ZMod 7) * (1 : ZMod 7) := by
    decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨finrank_additiveFoldedRS (by decide) hwin, fun c₁ hc₁ c₂ hc₂ hne => ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      le_blockDist_of_mem_additiveFoldedRS (by decide) (by decide) hwin hc₁ hc₂ hne
  · exact exists_mem_additiveFoldedRS_blockDist_eq (by decide) (by decide) hwin

/-! ### 3. Corrupted-Word Interpolation, Shift Equation, and Subspace Pinning (`𝔽₁₇`) -/

example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let α : Fin 2 → ZMod 17 := fun i => ((7 * i.val : ℕ) : ZMod 17)
    let p : (ZMod 17)[X] := X ^ 3 + 1
    let y : Fin 2 → Fin 7 → ZMod 17 := fun i j =>
      if i.val = 0 then p.eval (α i + (j.val : ZMod 17) * 1)
      else p.eval (α i + (j.val : ZMod 17) * 1) + 1
    ∃ (A₀ : (ZMod 17)[X]) (A : Fin 3 → (ZMod 17)[X]),
      AdditiveLinearInterpolant α (1 : ZMod 17) y 3 4 2 A₀ A ∧
      A₀ + ∑ j : Fin 3, A j * p.comp (X + C ((j.val : ZMod 17) * 1)) = 0 ∧
      ∃ (p₀ : Polynomial.degreeLT (ZMod 17) 4)
        (U : Submodule (ZMod 17) (Polynomial.degreeLT (ZMod 17) 4)),
        Module.finrank (ZMod 17) U ≤ 2 ∧
        (∀ q : Polynomial.degreeLT (ZMod 17) 4, q - p₀ ∈ U ↔
          A₀ + ∑ j : Fin 3, A j * q.val.comp (X + C ((j.val : ZMod 17) * 1)) = 0) := by
  have hchar : ∀ r : ℕ, 1 ≤ r → r < 4 → (r : ZMod 17) ≠ 0 := by
    intro r hr1 hr4
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;> decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let α : Fin 2 → ZMod 17 := fun i => ((7 * i.val : ℕ) : ZMod 17)
  let p : (ZMod 17)[X] := X ^ 3 + 1
  let y : Fin 2 → Fin 7 → ZMod 17 := fun i j =>
    if i.val = 0 then p.eval (α i + (j.val : ZMod 17) * 1)
    else p.eval (α i + (j.val : ZMod 17) * 1) + 1
  obtain ⟨A₀, A, hQ⟩ := exists_additiveLinearInterpolant (F := ZMod 17) (ι := Fin 2)
    α (1 : ZMod 17) y (s := 3) (k := 4) (D := 2) (by decide) (by decide) (by decide)
  have hp_deg : p.degree < (4 : WithBot ℕ) := by
    dsimp only [p]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_X_pow_le 3) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
  have hwin : Function.Injective fun q : Fin 2 × Fin 7 =>
      α q.1 + (q.2.val : ZMod 17) * (1 : ZMod 17) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    dsimp only [α] at h
    simp only [mul_one, ← Nat.cast_add] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hi : i₁.val = i₂.val := by omega
    have hj : j₁.val = j₂.val := by omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  have hagree : 1 ≤ #((Finset.univ : Finset (Fin 2)).filter fun i =>
      ∀ j : Fin 7, p.eval (α i + (j.val : ZMod 17) * 1) = y i j) := by
    have h0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)).filter (fun i =>
        ∀ j : Fin 7, p.eval (α i + (j.val : ZMod 17) * 1) = y i j) := by
      rw [mem_filter]
      refine ⟨mem_univ _, fun j => ?_⟩
      dsimp only [y]
      simp only [Fin.val_zero, ↓reduceIte]
    exact Finset.card_pos.mpr ⟨0, h0⟩
  have hshift := hQ.shift_eq_zero (hs1 := by decide) (hsm := by decide)
    hwin hp_deg (t := 1) (by
      refine hagree.trans_eq ?_
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]) (by decide)
  rcases additiveShift_solutions_subspace_le (F := ZMod 17) (β := 1) (s := 3) (k := 4)
      (by decide) one_ne_zero hchar A₀ hshift.2 with hnone | ⟨p₀, U, hUdim, hU⟩
  · exfalso
    exact hnone ⟨p, Polynomial.mem_degreeLT.mpr hp_deg⟩ hshift.1
  · exact ⟨A₀, A, hQ, hshift.1, p₀, U, hUdim, hU⟩

/-! ### 4. Nontrivial (`L < |C|`) Capacity & Rate/Distance Johnson-Beating Witnesses -/

example :
    have : Fact (Nat.Prime 79) := ⟨by decide⟩
    15 * (5 - 2) ^ 2 < 31 * 5 ∧
    (5 - 2) ^ 2 < 5 * (5 - (5 - (31 - 1) / 15)) ∧
    79 ^ 2 < 79 ^ 31 ∧
    IsListDecodableNat
      (additiveFoldedRS (fun i : Fin 5 => ((15 * i.val : ℕ) : ZMod 79)) (1 : ZMod 79) 15 31 :
        Set (Fin 5 → Fin 15 → ZMod 79))
      2 (79 ^ 2) :=
  additiveFoldedRS_f79_strictly_beats_johnson

example :
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    37 ^ 2 < 37 ^ 6 ∧
    4 - (6 - 1) / 3 ^ 2 ≤ 2 * 2 ∧
    IsListDecodableNat
      (additiveFoldedRS (fun i : Fin 4 => ((3 ^ 2 * i.val : ℕ) : ZMod 37)) (1 : ZMod 37)
        (3 ^ 2) 6 : Set (Fin 4 → Fin (3 ^ 2) → ZMod 37))
      2 (37 ^ 2) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact ⟨by decide, by decide, isListDecodableNat_additiveFoldedRS_zmod_capacity
    (p := 37) (n := 4) (a := 3) (k := 6) (e := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

example :
    have : Fact (Nat.Prime 181) := ⟨by norm_num⟩
    181 ^ 5 < 181 ^ 73 ∧
    (5 - 2) ^ 2 < 5 * (5 - (5 - (73 - 1) / 6 ^ 2)) ∧
    IsListDecodableNat
      (additiveFoldedRS (fun i : Fin 5 => ((6 ^ 2 * i.val : ℕ) : ZMod 181)) (1 : ZMod 181)
        (6 ^ 2) 73 : Set (Fin 5 → Fin (6 ^ 2) → ZMod 181))
      2 (181 ^ 5) := by
  have : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  exact ⟨Nat.pow_lt_pow_right (by decide) (by decide), by decide,
    isListDecodableNat_additiveFoldedRS_zmod_capacity
      (p := 181) (n := 5) (a := 6) (k := 73) (e := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 5. Forward-Difference Casorati Wronskian and Artin–Schreier Sharpness Witnesses -/

example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g : Fin 3 → (ZMod 5)[X] := fun b => X ^ b.val
    (diffWronskian (1 : ZMod 5) g).natDegree ≤ 3 ∧ diffWronskian (1 : ZMod 5) g ≠ 0 := by
  have hchar : ∀ r : ℕ, 1 ≤ r → r < 3 → (r : ZMod 5) ≠ 0 := by
    intro r hr1 hr3
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;> decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g : Fin 3 → (ZMod 5)[X] := fun b => X ^ b.val
  have hg : ∀ b : Fin 3, (g b).degree < (3 : WithBot ℕ) := fun b =>
    lt_of_le_of_lt (Polynomial.degree_X_pow_le b.val) (by exact_mod_cast b.isLt)
  have hlin : LinearIndependent (ZMod 5) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hcoeff := congrArg (fun f : (ZMod 5)[X] => f.coeff b.val) hc
    rw [Polynomial.coeff_zero] at hcoeff
    have hsum : (∑ i : Fin 3, c i • g i).coeff b.val = c b := by
      rw [Fin.sum_univ_three]
      dsimp only [g]
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      fin_cases b <;>
        simp only [↓reduceIte, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
          add_zero, zero_add] <;> rfl
    exact hsum.symm.trans hcoeff
  exact ⟨diffWronskian_natDegree_le (1 : ZMod 5) (by decide) hg,
    diffWronskian_ne_zero one_ne_zero hchar hg hlin⟩

example :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (LinearIndependent (ZMod 2) (fun b : Fin 2 =>
        if b.val = 0 then (1 : (ZMod 2)[X]) else Polynomial.X ^ 2 - Polynomial.X) ∧
      diffWronskian (1 : ZMod 2) (fun b : Fin 2 =>
        if b.val = 0 then (1 : (ZMod 2)[X]) else Polynomial.X ^ 2 - Polynomial.X) = 0) ∧
    (LinearIndependent (ZMod 3) (fun b : Fin 2 =>
        if b.val = 0 then (1 : (ZMod 3)[X]) else Polynomial.X ^ 3 - Polynomial.X) ∧
      diffWronskian (1 : ZMod 3) (fun b : Fin 2 =>
        if b.val = 0 then (1 : (ZMod 3)[X]) else Polynomial.X ^ 3 - Polynomial.X) = 0) ∧
    (LinearIndependent (ZMod 5) (fun b : Fin 2 =>
        if b.val = 0 then (1 : (ZMod 5)[X]) else Polynomial.X ^ 5 - Polynomial.X) ∧
      diffWronskian (1 : ZMod 5) (fun b : Fin 2 =>
        if b.val = 0 then (1 : (ZMod 5)[X]) else Polynomial.X ^ 5 - Polynomial.X) = 0) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨diffWronskian_artinSchreier_eq_zero 2,
    diffWronskian_artinSchreier_eq_zero 3,
    diffWronskian_artinSchreier_eq_zero 5⟩

end CslibFrontierTests.Foundations.Data.Code.AdditiveFoldedReedSolomon
