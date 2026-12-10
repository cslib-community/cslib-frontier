/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for `CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno`

Strict `module` client checks (ordinary `import`, zero `Real` dependency) covering:
1. `@[expose]` definitional reduction checks on `frobeniusPWeight` and `kasamiLinPetersonWeight`
   across prime and extension finite-field cardinalities (`q = 2, 3, 4, 5, 9`), including the
   `d ≥ q` Reed–Muller regime.
2. Concrete non-vacuous instantiations over `ZMod 2`, `ZMod 3`, `ZMod 5`, `GaloisField 2 2`
   (`𝔽_4`), and `GaloisField 3 2` (`𝔽_9`) of Katz's theorem, Ax's theorem, Moreno–Moreno's
   `p`-weight theorem, their Hamming-weight and unified `max` corollaries, and both unit-exact
   norm-sum extremal families.
3. Concrete bidirectional strict separations (`exists_frobenius_morenoMoreno_beats_katz` over `𝔽_9`
   and `exists_norm_katz_beats_morenoMoreno` over `𝔽_4`).
4. Kasami–Lin–Peterson exact `q`-ary Reed–Muller minimum weight at `d ≥ q` (`q = 4, n = 3, d = 5`,
   exact minimum weight `8`) and Warning's second theorem (`q = 9, n = 5, ∑ dᵢ = 3`, `#Z ≥ 81`).
-/

assert_not_exists Real

namespace CslibFrontierTests.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno

open Finset MvPolynomial Cslib.FieldTheory.Finite

/-! ### 1. `@[expose]` Definitional Reduction & Frobenius `p`-Weight Properties -/

example :
    frobeniusPWeight 2 (Finsupp.single (0 : Fin 3) 8) = 1 ∧
    frobeniusPWeight 2 (Finsupp.single (0 : Fin 3) 7) = 3 ∧
    kasamiLinPetersonWeight 4 3 5 = 8 ∧
    kasamiLinPetersonWeight 3 4 5 = 6 ∧
    kasamiLinPetersonWeight 4 2 6 = 1 := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · simp [frobeniusPWeight]
  · simp [frobeniusPWeight]

example :
    let P : MvPolynomial (Fin 2) (ZMod 3) := (X 0) ^ 9 + (X 1) ^ 3
    pWeightDegree 3 P ≤ 1 ∧ pWeightDegree 3 (P * (X 0) ^ 3) ≤ 2 ∧
      pWeightDegree 3 P ≤ P.totalDegree := by
  intro P
  have h0 : pWeightDegree 3 ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ (3 ^ 2)) = 1 :=
    pWeightDegree_X_pow_prime_pow (by decide) 0 2
  have h1 : pWeightDegree 3 ((X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ (3 ^ 1)) = 1 :=
    pWeightDegree_X_pow_prime_pow (by decide) 1 1
  have hP : pWeightDegree 3 P ≤ 1 := by
    have hadd := pWeightDegree_add_le 3
      ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 9)
      ((X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3)
    change pWeightDegree 3 P ≤ _ at hadd
    change pWeightDegree 3 ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 9) = 1 at h0
    change pWeightDegree 3 ((X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3) = 1 at h1
    omega
  refine ⟨hP, ?_, pWeightDegree_le_totalDegree (by decide) P⟩
  have hmul := pWeightDegree_mul_le (p := 3) (by decide) P
    ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3)
  have hx0 : pWeightDegree 3 ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ (3 ^ 1)) = 1 :=
    pWeightDegree_X_pow_prime_pow (by decide) 0 1
  change pWeightDegree 3 ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3) = 1 at hx0
  omega

/-! ### 2. Katz, Ax, Moreno–Moreno & Unit-Exact Extremals Over `𝔽_4`, `𝔽_9`, and `ZMod 5` -/

/-- Over `𝔽_4`, a quadratic equation in `5` variables has zero count divisible by `4 ^ 2 = 16`, and
there exists an explicit norm-sum equation whose zero count is divisible by `16` and NOT by `64`. -/
example :
    ∃ P : MvPolynomial (Fin 5) (GaloisField 2 2),
      P.totalDegree ≤ 2 ∧
      16 ∣ Set.ncard {x : Fin 5 → GaloisField 2 2 | eval x P = 0} ∧
      16 ∣ Set.ncard {x : Fin 5 → GaloisField 2 2 | eval x P ≠ 0} ∧
      ¬ 64 ∣ Set.ncard {x : Fin 5 → GaloisField 2 2 | eval x P = 0} := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard22 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  obtain ⟨Sys, hdeg, _, hdvd, hndvd⟩ :=
    exists_common_zeros_exact_katz_valuation (GaloisField 2 2) 5 1 le_rfl (fun _ => 2)
      (fun _ => by decide)
  let P := Sys 0
  have hP_deg : P.totalDegree ≤ 2 := hdeg 0
  have hset : {x : Fin 5 → GaloisField 2 2 | ∀ i : Fin 1, eval x (Sys i) = 0} =
      {x : Fin 5 → GaloisField 2 2 | eval x P = 0} := by
    ext x
    simp [P]
  rw [hset, hcard22] at hdvd hndvd
  have hsup : (univ : Finset (Fin 1)).sup (fun _ => 2) = 2 := by decide
  have hsum : (∑ _i : Fin 1, 2) = 2 := by decide
  rw [hsup, hsum] at hdvd hndvd
  have hax_nz := card_pow_dvd_ncard_eval_ne_zero (GaloisField 2 2) (n := 5) (d := 2) (by decide) P
    hP_deg
  rw [hcard22] at hax_nz
  exact ⟨P, hP_deg, by simpa using hdvd, by simpa using hax_nz, by simpa using hndvd⟩

/-- Over `𝔽_4` (`p = 2, f = 2`), a single `2`-weight-`≤ 3` equation in `4` variables has zero count
divisible by `2 ^ 1 = 2`, and `exists_common_zeros_exact_morenoMoreno_valuation` produces one whose
zero count is NOT divisible by `4 = q ^ 1` (certifying that `p ^ μ` cannot be upgraded to `q`). -/
example :
    ∃ P : Fin 1 → MvPolynomial (Fin 4) (GaloisField 2 2),
      (∀ i, pWeightDegree 2 (P i) ≤ 3) ∧
      2 ∣ Set.ncard {x : Fin 4 → GaloisField 2 2 | ∀ i, eval x (P i) = 0} ∧
      ¬ 4 ∣ Set.ncard {x : Fin 4 → GaloisField 2 2 | ∀ i, eval x (P i) = 0} := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard22 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  obtain ⟨P, hw, _, hdvd, hndvd⟩ :=
    exists_common_zeros_exact_morenoMoreno_valuation (GaloisField 2 2) hcard22 4 1 le_rfl
      (fun _ => 3) (fun _ => by decide)
  have hsup : (univ : Finset (Fin 1)).sup (fun _ => 3) = 3 := by decide
  have hsum : (∑ _i : Fin 1, 3) = 3 := by decide
  rw [hsup, hsum] at hdvd hndvd
  exact ⟨P, hw, by simpa using hdvd, by simpa using hndvd⟩

/-- Concrete binder-free witnesses for Katz (`card_pow_dvd_ncard_common_zeros`), Ax
(`card_pow_dvd_ncard_eval_eq_zero`), and Moreno–Moreno over `𝔽_4`
(`prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`). -/
example :
    let Sys : Fin 2 → MvPolynomial (Fin 5) (GaloisField 2 2) := ![(X 0) ^ 2 + X 1, X 2 + X 3]
    let Q : MvPolynomial (Fin 5) (GaloisField 2 2) := (X 0) ^ 2 + X 1
    let Frob : Fin 1 → MvPolynomial (Fin 4) (GaloisField 2 2) := fun _ => (X 0) ^ 4 + (X 1) ^ 2
    4 ∣ Set.ncard {x : Fin 5 → GaloisField 2 2 | ∀ i : Fin 2, eval x (Sys i) = 0} ∧
    16 ∣ Set.ncard {x : Fin 5 → GaloisField 2 2 | eval x Q = 0} ∧
    2 ^ 6 ∣ Set.ncard {x : Fin 4 → GaloisField 2 2 | ∀ i : Fin 1, eval x (Frob i) = 0} := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard22 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  intro Sys Q Frob
  have hQ_deg : Q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_X (1 : Fin 5)).le.trans (by decide)
  have hL_deg :
      (X (2 : Fin 5) + X (3 : Fin 5) : MvPolynomial (Fin 5) (GaloisField 2 2)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (2 : Fin 5)).le
    · exact (MvPolynomial.totalDegree_X (3 : Fin 5)).le
  have hkatz := card_pow_dvd_ncard_common_zeros (GaloisField 2 2) (n := 5) (r := 2) (D := 2)
    (by decide) Sys ![2, 1]
    (fun i => by fin_cases i <;> [exact hQ_deg; exact hL_deg])
    (fun i => by fin_cases i <;> decide)
  have hsum21 : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i) = 3 := by decide
  rw [hcard22, hsum21] at hkatz
  have hax := card_pow_dvd_ncard_eval_eq_zero (GaloisField 2 2) (n := 5) (d := 2) (by decide) Q
    hQ_deg
  rw [hcard22] at hax
  have hFrob_w : ∀ i : Fin 1, pWeightDegree 2 (Frob i) ≤ 1 := fun i => by
    have h0 : pWeightDegree 2 ((X 0 : MvPolynomial (Fin 4) (GaloisField 2 2)) ^ (2 ^ 2)) = 1 :=
      pWeightDegree_X_pow_prime_pow (by decide) 0 2
    have h1 : pWeightDegree 2 ((X 1 : MvPolynomial (Fin 4) (GaloisField 2 2)) ^ (2 ^ 1)) = 1 :=
      pWeightDegree_X_pow_prime_pow (by decide) 1 1
    have hadd := pWeightDegree_add_le 2
      ((X 0 : MvPolynomial (Fin 4) (GaloisField 2 2)) ^ 4)
      ((X 1 : MvPolynomial (Fin 4) (GaloisField 2 2)) ^ 2)
    change pWeightDegree 2 (Frob i) ≤ _ at hadd
    change pWeightDegree 2 ((X 0 : MvPolynomial (Fin 4) (GaloisField 2 2)) ^ 4) = 1 at h0
    change pWeightDegree 2 ((X 1 : MvPolynomial (Fin 4) (GaloisField 2 2)) ^ 2) = 1 at h1
    omega
  have hmm := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (GaloisField 2 2) hcard22
    (W := 1) le_rfl Frob (fun _ => 1) hFrob_w (fun _ => le_rfl)
  exact ⟨by simpa using hkatz, by simpa using hax, by simpa using hmm⟩

/-- Concrete binder-free witnesses over `ZMod 5` for `zmod_prime_pow_dvd`,
`prime_pow_max_dvd_ncard_common_zeros`, and `prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`.
-/
example :
    let P₁ : Fin 1 → MvPolynomial (Fin 4) (ZMod 5) := fun _ => (X 0) ^ 5 + X 1
    let P₂ : Fin 1 → MvPolynomial (Fin 4) (ZMod 5) := fun _ => (X 0) ^ 5 + (X 1) ^ 5
    5 ^ 3 ∣ Set.ncard {x : Fin 4 → ZMod 5 | ∀ i, eval x (P₁ i) = 0} ∧
    5 ^ 3 ∣ Set.ncard {x : Fin 4 → ZMod 5 | ∀ i, eval x (P₂ i) = 0} ∧
    5 ^ 3 ∣ Set.ncard {x : Fin 4 → ZMod 5 | eval x (P₁ 0) ≠ 0} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro P₁ P₂
  have hx5 : ∀ v : Fin 4, pWeightDegree 5 ((X v : MvPolynomial (Fin 4) (ZMod 5)) ^ 5) = 1 :=
    fun v => by simpa using pWeightDegree_X_pow_prime_pow (R := ZMod 5) (by decide) v 1
  have hx1 : ∀ v : Fin 4, pWeightDegree 5 ((X v : MvPolynomial (Fin 4) (ZMod 5))) = 1 :=
    fun v => by simpa using pWeightDegree_X_pow_prime_pow (R := ZMod 5) (by decide) v 0
  have hw₁ : ∀ i : Fin 1, pWeightDegree 5 (P₁ i) ≤ 1 := fun _ => by
    have hadd := pWeightDegree_add_le 5
      ((X 0 : MvPolynomial (Fin 4) (ZMod 5)) ^ 5) (X 1 : MvPolynomial (Fin 4) (ZMod 5))
    rw [hx5 0, hx1 1] at hadd
    simpa [P₁] using hadd
  have hw₂ : ∀ i : Fin 1, pWeightDegree 5 (P₂ i) ≤ 1 := fun _ => by
    have hadd := pWeightDegree_add_le 5
      ((X 0 : MvPolynomial (Fin 4) (ZMod 5)) ^ 5) ((X 1 : MvPolynomial (Fin 4) (ZMod 5)) ^ 5)
    rw [hx5 0, hx5 1] at hadd
    simpa [P₂] using hadd
  have hdeg₂ : ∀ i : Fin 1, (P₂ i).totalDegree ≤ 5 := fun _ => by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hz := zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (p := 5) (n := 4) (r := 1)
    (W := 1) le_rfl P₁ (fun _ => 1) hw₁ (fun _ => le_rfl)
  have hmax := prime_pow_max_dvd_ncard_common_zeros (ZMod 5) (p := 5) (f := 1)
    (by simp [ZMod.card]) (D := 5) (W := 1) (by decide) le_rfl P₂ (fun _ => 5) (fun _ => 1)
    hdeg₂ (fun _ => le_rfl) hw₂ (fun _ => le_rfl)
  have hnz := prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le (ZMod 5) (p := 5) (f := 1)
    (n := 4) (w := 1) (by simp [ZMod.card]) le_rfl (P₁ 0) (hw₁ 0)
  exact ⟨by simpa using hz, by simpa using hmax, by simpa using hnz⟩

/-! ### 3. Bidirectional Separations, Kasami–Lin–Peterson (`d ≥ q`), & Warning II -/

/-- Bidirectional strict separations over `𝔽_9` and `𝔽_4`, plus an `f = 2` instantiation of
`prime_pow_max_dvd_ncard_common_zeros` on the `𝔽_4` norm witness `Q` where Katz (`2 ^ 2`) strictly
beats Moreno–Moreno (`2 ^ 1`). -/
example :
    (∃ P : MvPolynomial (Fin 3) (GaloisField 3 2),
      P.totalDegree = 3 ∧ pWeightDegree 3 P = 1 ∧
      Set.ncard {x : Fin 3 → GaloisField 3 2 | eval x P = 0} = 81) ∧
    (∃ Q : MvPolynomial (Fin 3) (GaloisField 2 2),
      Q.totalDegree = 2 ∧ pWeightDegree 2 Q = 2 ∧
      Set.ncard {x : Fin 3 → GaloisField 2 2 | eval x Q = 0} = 4 ∧
      2 ^ 2 ∣ Set.ncard {x : Fin 3 → GaloisField 2 2 | ∀ _ : Fin 1, eval x Q = 0}) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard22 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  have hcard32 : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 2 (by decide)
  obtain ⟨P, hdP, hwP, _, hzP⟩ :=
    exists_frobenius_morenoMoreno_beats_katz (GaloisField 3 2) hcard32
      (n := 3) (a := 1) (by decide) (by decide)
  rw [hcard32] at hzP
  obtain ⟨Q, hdQ, hwQ, _, hzQ⟩ :=
    exists_norm_katz_beats_morenoMoreno (GaloisField 2 2) hcard22 (by decide)
  have hmaxQ := prime_pow_max_dvd_ncard_common_zeros (GaloisField 2 2) (p := 2) (f := 2)
    hcard22 (D := 2) (W := 2) (by decide) (by decide) (fun _ : Fin 1 => Q) (fun _ => 2)
    (fun _ => 2) (fun _ => hdQ.le) (fun _ => le_rfl) (fun _ => hwQ.le) (fun _ => le_rfl)
  exact ⟨⟨P, hdP, hwP, by simpa using hzP⟩, ⟨Q, hdQ, hwQ, hzQ, by simpa using hmaxQ⟩⟩

/-- Exact Kasami–Lin–Peterson minimum weight `8` over `𝔽_4` at `n = 3, d = 5 ≥ q = 4`, and
concrete binder-free Warning's second theorem `81 ≤ #Z` on `![X 0 ^ 2 + X 1, X 2 + X 3]` over
`𝔽_9` (`n = 5, d = ![2, 1]`, common zero `0`). -/
example :
    (∃ P : MvPolynomial (Fin 3) (GaloisField 2 2),
      P.totalDegree ≤ 5 ∧
      Set.ncard {x : Fin 3 → GaloisField 2 2 | eval x P ≠ 0} = 8 ∧
      ∀ R : MvPolynomial (Fin 3) (GaloisField 2 2),
        R.totalDegree ≤ 5 → (∃ x, eval x R ≠ 0) →
          8 ≤ Set.ncard {x : Fin 3 → GaloisField 2 2 | eval x R ≠ 0}) ∧
    (81 ≤ Set.ncard {x : Fin 5 → GaloisField 3 2 |
      ∀ i : Fin 2, eval x
        ((![X 0 ^ 2 + X 1, X 2 + X 3] : Fin 2 → MvPolynomial (Fin 5) (GaloisField 3 2)) i) =
          0}) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard22 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  have hcard32 : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 2 (by decide)
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hdeg, heq⟩ :=
      exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight (GaloisField 2 2) 3 5
    rw [hcard22] at heq
    refine ⟨P, hdeg, by simpa [kasamiLinPetersonWeight] using heq, fun R hR hne => ?_⟩
    have hle := kasamiLinPetersonWeight_le_ncard_eval_ne_zero (GaloisField 2 2) R hR hne
    rw [hcard22] at hle
    simpa [kasamiLinPetersonWeight] using hle
  · let Sys : Fin 2 → MvPolynomial (Fin 5) (GaloisField 3 2) := ![X 0 ^ 2 + X 1, X 2 + X 3]
    have hdeg : ∀ i : Fin 2, (Sys i).totalDegree ≤ (![2, 1] : Fin 2 → ℕ) i := by
      intro i; fin_cases i
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
        · exact (MvPolynomial.totalDegree_X _).le.trans (by decide)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_X _).le
        · exact (MvPolynomial.totalDegree_X _).le
    have hne : ∃ x : Fin 5 → GaloisField 3 2, ∀ i : Fin 2, eval x (Sys i) = 0 :=
      ⟨0, fun i => by fin_cases i <;> simp [Sys]⟩
    have hw := card_pow_le_ncard_common_zeros (GaloisField 3 2) Sys ![2, 1] hdeg hne
    have hsum : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i) = 3 := by decide
    rw [hcard32, hsum] at hw
    simpa [Sys] using hw

end CslibFrontierTests.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno
