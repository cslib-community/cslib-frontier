/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MatrixMortality.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Three `2 × 2` matrices for the Collatz iteration

An invertible `2 × 2` matrix with rows `(a, b)` and `(c, d)` acts on the projective line by
`x ↦ (a x + b) / (c x + d)`, as it sends the line through `(x, 1)` to the line through `(x', 1)`.
By the rank-one conversion (`isMortal_append_map_vecMulVec_iff`), a list of invertible matrices
together with one matrix `R` of rank one is mortal exactly when some product of the invertible
matrices takes the image of `R` to its kernel. Mortality becomes reachability on the line.

Section 2.1 of [AnthropicCryptoNotes2026MatrixMortality] illustrates this with the maps
`x ↦ x / 2` and `x ↦ (3 x + 1) / 2`. The shortcut Collatz map `collatz` uses the first on even
and the second on odd numbers. A product of the two matrices need not follow this rule, but the
wrong map puts a `2` into the denominator of the point, and no later map removes it: an odd
numerator over an even denominator stays so. So the matrices of the two maps and the
matrix of rank one with image `n` and kernel `1` are mortal exactly when the Collatz iteration takes
`n` to `1`.

In the same way, both proofs that mortality of `2 × 2` integer matrices is undecidable
[AnthropicCryptoNotes2026MatrixMortality, QuartzShevchenkoDeSterckLiu2026] let the matrices guess
a computation and make every wrong guess leave a permanent trace. Their constructions are much
larger and are not formalized here.

## Main definitions

* `Cslib.MatrixMortality.collatz`: the shortcut Collatz map.
* `Cslib.MatrixMortality.collatzMatrices`: the three matrices for the input `n`.

## Main results

* `Cslib.MatrixMortality.isMortal_collatzMatrices_iff`: the three matrices are mortal exactly when
  some iterate of `collatz` takes `n` to `1`.

## References

* [Anthropic, *Mortality of 2 × 2 integer matrices is undecidable*, crypto-notes note 000191,
  Section 2.1][AnthropicCryptoNotes2026MatrixMortality]
-/

public section

namespace Cslib.MatrixMortality

open Matrix

/-- The shortcut Collatz map: `n / 2` for even `n` and `(3 n + 1) / 2` for odd `n`. -/
@[expose] def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The matrices of `x ↦ x / 2` and `x ↦ (3 x + 1) / 2` and the matrix of rank one with image the
line through `(n, 1)` and kernel the line through `(1, 1)`. -/
@[expose] def collatzMatrices (n : ℕ) : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [!![1, 0; 0, 2], !![3, 1; 0, 2], !![(n : ℤ), -n; 1, -1]]

namespace Collatz

/-- The two invertible matrices of `collatzMatrices`. -/
private abbrev buttons : List (Matrix (Fin 2) (Fin 2) ℤ) := [!![1, 0; 0, 2], !![3, 1; 0, 2]]

/-- The trace of a wrong button: an odd numerator over an even denominator. -/
private def Spoiled (w : Fin 2 → ℤ) : Prop := w 0 % 2 = 1 ∧ w 1 % 2 = 0

variable {A : Matrix (Fin 2) (Fin 2) ℤ}

/-- A button applied to an integer point gives the next Collatz point or a spoiled vector. -/
private theorem right_or_spoiled (hA : A ∈ buttons) (m : ℕ) :
    A *ᵥ ![(m : ℤ), 1] = (2 : ℤ) • ![(collatz m : ℤ), 1] ∨ Spoiled (A *ᵥ ![(m : ℤ), 1]) := by
  rcases List.mem_pair.mp hA with rfl | rfl <;> by_cases hm : m % 2 = 0 <;>
    simp [Spoiled, collatz, hm, -mulVec_cons, funext_iff, Fin.forall_fin_two] <;> omega

/-- The right button for `m`. -/
private theorem exists_button (m : ℕ) :
    ∃ A ∈ buttons, A *ᵥ ![(m : ℤ), 1] = (2 : ℤ) • ![(collatz m : ℤ), 1] := by
  by_cases hm : m % 2 = 0
  · refine ⟨!![1, 0; 0, 2], by simp, ?_⟩
    simp [collatz, hm, -mulVec_cons, funext_iff, Fin.forall_fin_two]
    omega
  · refine ⟨!![3, 1; 0, 2], by simp, ?_⟩
    simp [collatz, hm, -mulVec_cons, funext_iff, Fin.forall_fin_two]
    omega

/-- No button removes the trace of a wrong button. -/
private theorem Spoiled.mulVec {w : Fin 2 → ℤ} (hw : Spoiled w) (hA : A ∈ buttons) :
    Spoiled (A *ᵥ w) := by
  obtain ⟨hodd, heven⟩ := hw
  rcases List.mem_pair.mp hA with rfl | rfl <;> simp [Spoiled, vecHead, vecTail] <;> omega

/-- After any product of buttons, the point is a Collatz iterate of `n` or spoiled. -/
private theorem iterate_or_spoiled (n : ℕ) :
    ∀ {ms : List (Matrix (Fin 2) (Fin 2) ℤ)}, (∀ M ∈ ms, M ∈ buttons) →
      ∃ c : ℤ, c ≠ 0 ∧ ∃ w : Fin 2 → ℤ, ms.prod *ᵥ ![(n : ℤ), 1] = c • w ∧
        ((∃ t, w = ![(collatz^[t] n : ℤ), 1]) ∨ Spoiled w)
  | [], _ => ⟨1, one_ne_zero, _, by rw [List.prod_nil, one_mulVec, one_smul]; rfl, .inl ⟨0, rfl⟩⟩
  | A :: ms, hmem => by
    obtain ⟨hA, hms⟩ := List.forall_mem_cons.mp hmem
    obtain ⟨c, hc, w, eq, h⟩ := iterate_or_spoiled n hms
    rw [List.prod_cons, ← mulVec_mulVec, eq, mulVec_smul]
    rcases h with ⟨t, rfl⟩ | hw
    · rcases right_or_spoiled hA (collatz^[t] n) with right | hw
      · exact ⟨c * 2, mul_ne_zero hc two_ne_zero, _, by rw [right, mul_smul],
          .inl ⟨t + 1, by rw [Function.iterate_succ_apply']⟩⟩
      · exact ⟨c, hc, _, rfl, .inr hw⟩
    · exact ⟨c, hc, _, rfl, .inr (hw.mulVec hA)⟩

/-- Some product of buttons takes `n` to each of its Collatz iterates. -/
private theorem exists_prod_mulVec (n t : ℕ) :
    ∃ ms : List (Matrix (Fin 2) (Fin 2) ℤ), (∀ M ∈ ms, M ∈ buttons) ∧
      ∃ c : ℤ, ms.prod *ᵥ ![(n : ℤ), 1] = c • ![(collatz^[t] n : ℤ), 1] := by
  induction t with
  | zero => exact ⟨[], by simp, 1, by rw [List.prod_nil, one_mulVec, one_smul]; rfl⟩
  | succ t ih =>
    obtain ⟨ms, hms, c, eq⟩ := ih
    obtain ⟨A, hA, right⟩ := exists_button (collatz^[t] n)
    refine ⟨A :: ms, List.forall_mem_cons.mpr ⟨hA, hms⟩, c * 2, ?_⟩
    rw [List.prod_cons, ← mulVec_mulVec, eq, mulVec_smul, right, mul_smul,
      Function.iterate_succ_apply']

end Collatz

open Collatz in
/-- **Three matrices for the Collatz iteration** ([AnthropicCryptoNotes2026MatrixMortality],
Section 2.1, `collatzMortality` in its Lean). The matrices of `x ↦ x / 2` and `x ↦ (3 x + 1) / 2`
together with the matrix of rank one with rows `(n, -n)` and `(1, -1)` are mortal exactly when the
Collatz iteration takes `n` to `1`. The source states this for positive `n`; for `n = 0` both sides
are false. -/
theorem isMortal_collatzMatrices_iff (n : ℕ) :
    IsMortal (collatzMatrices n) ↔ ∃ t, collatz^[t] n = 1 := by
  have hmats : collatzMatrices n = buttons ++ [![(1 : ℤ), -1]].map (vecMulVec ![(n : ℤ), 1]) := by
    simp only [collatzMatrices, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.cons.injEq, true_and, and_true]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  rw [hmats, isMortal_append_map_vecMulVec_iff (List.cons_ne_nil _ _)]
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨ms, hms, zero⟩
    obtain ⟨c, hc, w, eq, h⟩ := iterate_or_spoiled n hms
    rw [eq, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc] at zero
    have one : w 0 = w 1 := by simpa [dotProduct, Fin.sum_univ_two, add_neg_eq_zero] using zero
    rcases h with ⟨t, rfl⟩ | ⟨hodd, heven⟩
    · exact ⟨t, by simpa using one⟩
    · omega
  · rintro ⟨t, one⟩
    obtain ⟨ms, hms, c, eq⟩ := exists_prod_mulVec n t
    exact ⟨ms, hms, by rw [eq, one]; simp [dotProduct, Fin.sum_univ_two]⟩

/-- The input `3` reaches `1` through `5, 8, 4, 2`, so its matrices are mortal. -/
private example : IsMortal (collatzMatrices 3) :=
  (isMortal_collatzMatrices_iff 3).mpr ⟨5, by decide⟩

/-- The input `0` is a fixed point of `collatz`, so its matrices are not mortal, although the
matrix of rank one is not zero. -/
private example : ¬IsMortal (collatzMatrices 0) := by
  rw [isMortal_collatzMatrices_iff]
  rintro ⟨t, ht⟩
  have : collatz^[t] 0 = 0 := Function.iterate_fixed (by decide) t
  omega

end Cslib.MatrixMortality
