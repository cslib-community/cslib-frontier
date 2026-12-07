/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.Specializations
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galois unitarity and Clifford+T amplitude coefficient bounds

This module formalizes the Galois unitarity argument on the Clifford+T cyclotomic ring
`ℛ₈ = ℤ[1/2, ζ₈] ⊆ ℂ`:

1. **Galois automorphisms `galoisAut r hr` (`r ∈ {1, 3, 5, 7}`, or any odd `r`):**
   Constructed via `cliffordRingLift` sending `1/2 ↦ 1/2` and `ζ₈ ↦ ζ₈^r`, each `σ_r` is an
   involutive ring automorphism of `cliffordRing` that commutes with complex conjugation
   (`galoisAut_star : σ_r (star z) = star (σ_r z)`).
2. **Unitarity preservation:**
   Because `σ_r` commutes with `star`, applying `σ_r` entrywise to any unitary matrix over
   `cliffordRing` produces a unitary matrix (`galoisMapMatrix_mem_unitaryGroup`), forcing
   `‖σ_r (U y x)‖ ≤ 1` for every entry `U y x` (in particular every amplitude `⟨y| Q |x⟩` of a
   Clifford+T circuit `Q`).
3. **Character orthogonality and the `|a_c| ≤ 2^K` bound:**
   For any amplitude `U y x` of a unitary matrix over `cliffordRing` satisfying
   `2^K * U y x = ∑ c : Fin 4, a c * ζ₈^c` with `a : Fin 4 → ℤ`, character orthogonality recovers
   `4 * a c = ∑ k : Fin 4, 2^K * σ_{2k+1}(U y x) * (star ζ₈)^((2k+1) * c)`, giving
   `|a c| ≤ 2^K` (`abs_coeff_le_two_pow_of_unitary`). For any Clifford+T circuit with `nH`
   Hadamard gates and `K = (nH + 1) / 2`, `2^K * ⟨y| Q |x⟩ ∈ ℤ[ζ₈]` and all four integer
   coefficients satisfy `|a c| ≤ 2^K` (`cliffordT_amplitude_coeff_bound`).

## Main definitions

* `Cslib.Quantum.FiniteField.galoisAut`: the involutive Galois automorphism
  `σ_r : cliffordRing ≃+* cliffordRing` sending `ζ₈ ↦ ζ₈^r` for odd `r`.
* `Cslib.Quantum.FiniteField.galoisMapMatrix`: entrywise Galois action on matrices
  with entries in `cliffordRing`.
* `Cslib.Quantum.FiniteField.oddRep`: the four odd Galois exponents `1, 3, 5, 7`.
* `Cslib.Quantum.FiniteField.HasSqrtTwoScaledEntriesIn`: predicate for gates (such as
  Hadamard) whose `√2`-scaled entries lie in `cyclotomic8Ring`.
* `Cslib.Quantum.FiniteField.cliffordTGateSet`: the standard Clifford+T gate set
  `{H, S, T, T†, NOT, Z, CNOT, CZ, SWAP, Toffoli, CCZ}`.

## Main results

* `Cslib.Quantum.FiniteField.galoisAut_star`,
  `Cslib.Quantum.FiniteField.galoisAut_three_sqrtTwo`: every `σ_r` commutes with `star`, and `σ₃`
  negates `√2`.
* `Cslib.Quantum.FiniteField.galoisMapMatrix_conjTranspose`,
  `Cslib.Quantum.FiniteField.galoisMapMatrix_mem_unitaryGroup`: entrywise `σ_r` commutes with
  conjugate transpose and preserves unitarity.
* `Cslib.Quantum.FiniteField.sum_norm_sq_le_one_of_unitary`: `∑ y ∈ S, ‖V y x‖ ^ 2 ≤ 1` for any
  unitary matrix `V`, column `x`, and `S : Finset ι`.
* `Cslib.Quantum.FiniteField.norm_galoisAut_entry_le_one`: `‖σ_r(U y x)‖ ≤ 1`.
* `Cslib.Quantum.FiniteField.zeta8_character_orthogonality`,
  `Cslib.Quantum.FiniteField.galois_character_recovery`: character orthogonality and
  exact coefficient recovery formula.
* `Cslib.Quantum.FiniteField.hasEntriesIn_cliffordRing_of_scaled`: every gate of a circuit with
  unscaled or `√2`-scaled `cyclotomic8Ring` entries has entries in `cliffordRing`.
* `Cslib.Quantum.FiniteField.cliffordT_scaled_entries`: every gate of a circuit over
  `cliffordTGateSet` either is `Gate.hadamard` (`√2`-scaled entries in `cyclotomic8Ring`) or has
  entries in `cyclotomic8Ring`.
* `Cslib.Quantum.FiniteField.abs_coeff_le_two_pow_of_unitary`,
  `Cslib.Quantum.FiniteField.circuit_amplitude_coeff_bound`,
  `Cslib.Quantum.FiniteField.cliffordT_amplitude_coeff_bound`: `|a c| ≤ 2 ^ K`.
-/

public section

namespace Cslib.Quantum.FiniteField

open Matrix Cslib.Quantum
open scoped Finset

/-! ### Galois automorphisms of `cliffordRing = ℤ[1/2, ζ₈]` -/

private lemma half_mul_two_cliffordRing :
    (2 : cliffordRing) * ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩ = 1 := by
  apply Subtype.ext
  change (2 : ℂ) * (2 : ℂ)⁻¹ = 1
  norm_num

private lemma zeta8_pow_odd_four_add_one (r : ℕ) (hr : Odd r) :
    ((⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) ^ r) ^ 4 + 1 = 0 := by
  apply Subtype.ext
  change (zeta8 ^ r) ^ 4 + 1 = 0
  rw [← pow_mul, mul_comm, pow_mul, zeta8_pow_four, hr.neg_one_pow]
  norm_num

private noncomputable def galoisHom (r : ℕ) (hr : Odd r) : cliffordRing →+* cliffordRing :=
  cliffordRingLift ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩
    ((⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) ^ r)
    half_mul_two_cliffordRing (zeta8_pow_odd_four_add_one r hr)

private lemma galoisHom_comp_self (r : ℕ) (hr : Odd r) :
    (galoisHom r hr).comp (galoisHom r hr) = RingHom.id cliffordRing := by
  apply cliffordRing_hom_ext
  · simp [galoisHom]
  · simp only [RingHom.comp_apply, RingHom.id_apply, galoisHom, cliffordRingLift_zeta8, map_pow]
    apply Subtype.ext
    change (zeta8 ^ r) ^ r = zeta8
    rw [← pow_mul]
    obtain ⟨m, rfl⟩ := hr
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    have hsq : (2 * m + 1) * (2 * m + 1) = 8 * t + 1 := by nlinarith
    rw [hsq, pow_add, pow_mul, zeta8_pow_eight, one_pow, one_mul, pow_one]

/-- The involutive Galois automorphism `σ_r : ℤ[1/2, ζ₈] ≃+* ℤ[1/2, ζ₈]` sending `1/2 ↦ 1/2`
and `ζ₈ ↦ ζ₈^r` for any odd natural number `r`. -/
noncomputable def galoisAut (r : ℕ) (hr : Odd r) : cliffordRing ≃+* cliffordRing where
  toFun := galoisHom r hr
  invFun := galoisHom r hr
  left_inv z := congrArg (fun f : cliffordRing →+* cliffordRing => f z) (galoisHom_comp_self r hr)
  right_inv z := congrArg (fun f : cliffordRing →+* cliffordRing => f z) (galoisHom_comp_self r hr)
  map_mul' := (galoisHom r hr).map_mul
  map_add' := (galoisHom r hr).map_add

@[simp] theorem galoisAut_half (r : ℕ) (hr : Odd r) :
    galoisAut r hr ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩ =
      ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩ :=
  cliffordRingLift_half _ _ _ _

@[simp] theorem galoisAut_zeta8 (r : ℕ) (hr : Odd r) :
    galoisAut r hr ⟨zeta8, zeta8_mem_cliffordRing⟩ =
      (⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) ^ r :=
  cliffordRingLift_zeta8 _ _ _ _

@[simp] theorem galoisAut_symm (r : ℕ) (hr : Odd r) :
    (galoisAut r hr).symm = galoisAut r hr := by rfl

@[simp] theorem galoisAut_apply_apply (r : ℕ) (hr : Odd r) (z : cliffordRing) :
    galoisAut r hr (galoisAut r hr z) = z :=
  (galoisAut r hr).left_inv z

/-- Every Galois automorphism `σ_r` (`r` odd) of `ℤ[1/2, ζ₈]` commutes with complex conjugation. -/
theorem galoisAut_star (r : ℕ) (hr : Odd r) (z : cliffordRing) :
    galoisAut r hr (star z) = star (galoisAut r hr z) := by
  have hcomp :
      (galoisAut r hr).toRingHom.comp (starRingEnd cliffordRing) =
        (starRingEnd cliffordRing).comp (galoisAut r hr).toRingHom := by
    apply cliffordRing_hom_ext
    · have hhalf : star (⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩ : cliffordRing) =
          ⟨(2 : ℂ)⁻¹, half_mem_cliffordRing⟩ := Subtype.ext (by simp)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        starRingEnd_apply, hhalf, galoisAut_half]
    · have hstarz : star (⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) =
          -(⟨zeta8, zeta8_mem_cliffordRing⟩ ^ 3) := Subtype.ext star_zeta8
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        starRingEnd_apply, galoisAut_zeta8, map_pow, hstarz, map_neg]
      rw [neg_pow, hr.neg_one_pow, neg_one_mul, ← pow_mul, ← pow_mul, mul_comm]
  exact congrArg (fun f : cliffordRing →+* cliffordRing => f z) hcomp

/-- Every Galois automorphism `σ_r` maps `ℤ[ζ₈]` into `ℤ[ζ₈]`. -/
theorem galoisAut_mem_cyclotomic8Ring (r : ℕ) (hr : Odd r) {z : cliffordRing}
    (hz : (z : ℂ) ∈ cyclotomic8Ring) :
    ((galoisAut r hr z : cliffordRing) : ℂ) ∈ cyclotomic8Ring := by
  obtain ⟨a, ha, _⟩ := existsUnique_coords_cyclotomic8Ring ⟨(z : ℂ), hz⟩
  have hz_eq : z = ∑ c : Fin 4, (a c : cliffordRing) *
      (⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) ^ (c : ℕ) := by
    apply Subtype.ext
    rw [← Subring.coe_subtype cliffordRing, map_sum]
    simpa only [map_mul, map_pow, map_intCast, Subring.coe_subtype] using ha
  rw [hz_eq, map_sum, ← Subring.coe_subtype cliffordRing, map_sum]
  refine sum_mem fun c _ => ?_
  simp only [map_mul, map_pow, map_intCast, galoisAut_zeta8, Subring.coe_subtype]
  exact mul_mem (intCast_mem cyclotomic8Ring (a c))
    (pow_mem (pow_mem zeta8_mem_cyclotomic8Ring r) (c : ℕ))

/-- The Galois automorphism `σ₃` (`ζ₈ ↦ ζ₈³`) negates `√2 = ζ₈ - ζ₈³`. -/
theorem galoisAut_three_sqrtTwo :
    galoisAut 3 (by decide) ⟨(Real.sqrt 2 : ℂ), sqrtTwo_mem_cliffordRing⟩ =
      -⟨(Real.sqrt 2 : ℂ), sqrtTwo_mem_cliffordRing⟩ := by
  have hsub : (⟨(Real.sqrt 2 : ℂ), sqrtTwo_mem_cliffordRing⟩ : cliffordRing) =
      ⟨zeta8, zeta8_mem_cliffordRing⟩ - ⟨zeta8, zeta8_mem_cliffordRing⟩ ^ 3 := by
    apply Subtype.ext
    change (Real.sqrt 2 : ℂ) = zeta8 - zeta8 ^ 3
    rw [← zeta8_add_inv, zeta8_inv, star_zeta8]
    ring
  rw [hsub, map_sub, map_pow, galoisAut_zeta8]
  apply Subtype.ext
  change zeta8 ^ 3 - (zeta8 ^ 3) ^ 3 = -(zeta8 - zeta8 ^ 3)
  have h9 : (zeta8 ^ 3) ^ 3 = zeta8 := by
    calc
      (zeta8 ^ 3) ^ 3 = zeta8 ^ 8 * zeta8 := by ring
      _ = zeta8 := by rw [zeta8_pow_eight, one_mul]
  rw [h9]
  ring

/-! ### Entrywise Galois action preserves unitarity -/

/-- Entrywise application of the Galois automorphism `σ_r` to a matrix over `cliffordRing`. -/
noncomputable def galoisMapMatrix {ι : Type*} (r : ℕ) (hr : Odd r) (U : Matrix ι ι ℂ)
    (hU : HasEntriesIn cliffordRing U) : Matrix ι ι ℂ :=
  fun i j => ((galoisAut r hr ⟨U i j, hU i j⟩ : cliffordRing) : ℂ)

@[simp] theorem galoisMapMatrix_apply {ι : Type*} (r : ℕ) (hr : Odd r) (U : Matrix ι ι ℂ)
    (hU : HasEntriesIn cliffordRing U) (i j : ι) :
    galoisMapMatrix r hr U hU i j = ((galoisAut r hr ⟨U i j, hU i j⟩ : cliffordRing) : ℂ) := by
  rfl

/-- Applying `σ_r` entrywise commutes with conjugate transpose. -/
theorem galoisMapMatrix_conjTranspose {ι : Type*} (r : ℕ) (hr : Odd r) (U : Matrix ι ι ℂ)
    (hU : HasEntriesIn cliffordRing U) :
    (galoisMapMatrix r hr U hU)ᴴ =
      galoisMapMatrix r hr Uᴴ (hU.conjTranspose star_mem_cliffordRing) := by
  ext i j
  simp only [conjTranspose_apply, galoisMapMatrix_apply]
  have h := congrArg (Subtype.val : cliffordRing → ℂ) (galoisAut_star r hr ⟨U j i, hU j i⟩)
  exact h.symm

/-- **Galois unitarity preservation:** applying any Galois automorphism `σ_r` (`r` odd) entrywise
to a unitary matrix with entries in `ℤ[1/2, ζ₈]` yields a unitary matrix. -/
theorem galoisMapMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (hr : Odd r) (U : unitaryGroup ι ℂ)
    (hU : HasEntriesIn cliffordRing (U : Matrix ι ι ℂ)) :
    galoisMapMatrix r hr (U : Matrix ι ι ℂ) hU ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  let π : cliffordRing →+* ℂ := cliffordRing.subtype.comp (galoisAut r hr).toRingHom
  have hket : galoisMapMatrix r hr (U : Matrix ι ι ℂ) hU =
      mapUnitaryKet π (U : Matrix ι ι ℂ) hU := by
    ext i j
    rw [galoisMapMatrix_apply, mapUnitaryKet_apply]
    rfl
  have hbra : star (galoisMapMatrix r hr (U : Matrix ι ι ℂ) hU) =
      mapUnitaryBra π star_mem_cliffordRing (U : Matrix ι ι ℂ) hU := by
    rw [Matrix.star_eq_conjTranspose, galoisMapMatrix_conjTranspose]
    ext i j
    rw [galoisMapMatrix_apply, mapUnitaryBra_apply]
    rfl
  rw [hbra, hket]
  exact mapUnitaryKet_mul_mapUnitaryBra π star_mem_cliffordRing U hU

/-- The sum of squared norms over any subset of a column of a unitary matrix is at most `1`. -/
theorem sum_norm_sq_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : unitaryGroup ι ℂ) (x : ι) (S : Finset ι) :
    ∑ y ∈ S, ‖(V : Matrix ι ι ℂ) y x‖ ^ 2 ≤ 1 := by
  have hunit : (star (V : Matrix ι ι ℂ)) * (V : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  have hxx := congrFun (congrFun hunit x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hxx
  have hre := congrArg Complex.re hxx
  simp only [Complex.re_sum, Matrix.star_apply, Complex.one_re] at hre
  have hterm : ∀ z : ι,
      (star ((V : Matrix ι ι ℂ) z x) * (V : Matrix ι ι ℂ) z x).re =
        ‖(V : Matrix ι ι ℂ) z x‖ ^ 2 := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp_rw [hterm] at hre
  rw [← hre]
  exact Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _

private lemma norm_entry_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : unitaryGroup ι ℂ) (y x : ι) :
    ‖(V : Matrix ι ι ℂ) y x‖ ≤ 1 := by
  have hle : ‖(V : Matrix ι ι ℂ) y x‖ ^ 2 ≤ 1 := by
    simpa only [Finset.sum_singleton] using sum_norm_sq_le_one_of_unitary V x {y}
  nlinarith [norm_nonneg ((V : Matrix ι ι ℂ) y x)]

/-- For any unitary matrix `U` over `ℤ[1/2, ζ₈]` and any odd `r`, every Galois conjugate
`σ_r(U y x)` has norm at most `1`. -/
theorem norm_galoisAut_entry_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (hr : Odd r) (U : unitaryGroup ι ℂ)
    (hU : HasEntriesIn cliffordRing (U : Matrix ι ι ℂ)) (y x : ι) :
    ‖((galoisAut r hr ⟨(U : Matrix ι ι ℂ) y x, hU y x⟩ : cliffordRing) : ℂ)‖ ≤ 1 :=
  norm_entry_le_one_of_unitary
    ⟨galoisMapMatrix r hr (U : Matrix ι ι ℂ) hU, galoisMapMatrix_mem_unitaryGroup r hr U hU⟩ y x

/-! ### Character orthogonality and the `|a_c| ≤ 2^K` coefficient bound -/

/-- The four odd Galois exponents `1, 3, 5, 7` of `Gal(ℚ(ζ₈)/ℚ)`. -/
def oddRep (k : Fin 4) : ℕ :=
  2 * (k : ℕ) + 1

@[simp] theorem oddRep_apply (k : Fin 4) : oddRep k = 2 * (k : ℕ) + 1 := by rfl

theorem odd_oddRep (k : Fin 4) : Odd (oddRep k) :=
  ⟨(k : ℕ), rfl⟩

/-- **Character orthogonality for `Gal(ℚ(ζ₈)/ℚ)`:**
`∑_{r ∈ {1, 3, 5, 7}} ζ₈^{r d} (star ζ₈)^{r c} = 4` if `d = c` and `0` otherwise. -/
theorem zeta8_character_orthogonality (d c : Fin 4) :
    (∑ k : Fin 4, zeta8 ^ (oddRep k * (d : ℕ)) * (star zeta8) ^ (oddRep k * (c : ℕ))) =
      if d = c then (4 : ℂ) else 0 := by
  have hmul : ∀ m : ℕ, zeta8 ^ m * (star zeta8) ^ m = 1 := fun m => by
    rw [← mul_pow, star_zeta8]
    have h1 : zeta8 * -zeta8 ^ 3 = 1 := by
      calc
        zeta8 * -zeta8 ^ 3 = -(zeta8 ^ 4) := by ring
        _ = 1 := by rw [zeta8_pow_four]; norm_num
    rw [h1, one_pow]
  rw [Fin.sum_univ_four]
  have hodd : ∀ k : Fin 4,
      zeta8 ^ (oddRep k * (d : ℕ)) * (star zeta8) ^ (oddRep k * (c : ℕ)) =
        (zeta8 ^ (d : ℕ) * (star zeta8) ^ (c : ℕ)) ^ oddRep k := fun k => by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d : ℕ), mul_comm (c : ℕ)]
  rw [hodd 0, hodd 1, hodd 2, hodd 3]
  set w : ℂ := zeta8 ^ (d : ℕ) * (star zeta8) ^ (c : ℕ)
  change w ^ 1 + w ^ 3 + w ^ 5 + w ^ 7 = _
  by_cases hdc : d = c
  · subst hdc
    have hw : w = 1 := hmul (d : ℕ)
    rw [hw]
    simp only [↓reduceIte]
    norm_num
  · simp only [hdc, ↓reduceIte]
    have hw4 : w ^ 8 = 1 := by
      dsimp only [w]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d : ℕ), mul_comm (c : ℕ), pow_mul, pow_mul,
        zeta8_pow_eight, one_pow, one_mul, ← star_pow, zeta8_pow_eight, star_one, one_pow]
    have hfac : (w ^ 2 - 1) * (w ^ 1 + w ^ 3 + w ^ 5 + w ^ 7) = 0 := by
      linear_combination w * hw4
    have hw2_ne : w ^ 2 - 1 ≠ 0 := by
      intro h0
      have hw2 : w ^ 2 = 1 := sub_eq_zero.mp h0
      have hsq : zeta8 ^ (2 * (d : ℕ)) = zeta8 ^ (2 * (c : ℕ)) := by
        have h1 : w ^ 2 * zeta8 ^ (2 * (c : ℕ)) = zeta8 ^ (2 * (d : ℕ)) := by
          dsimp only [w]
          calc
            (zeta8 ^ (d : ℕ) * (star zeta8) ^ (c : ℕ)) ^ 2 * zeta8 ^ (2 * (c : ℕ))
                = zeta8 ^ (2 * (d : ℕ)) *
                    (zeta8 ^ (2 * (c : ℕ)) * (star zeta8) ^ (2 * (c : ℕ))) := by
                    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d : ℕ), mul_comm (c : ℕ)]; ring
            _ = zeta8 ^ (2 * (d : ℕ)) := by rw [hmul, mul_one]
        rw [hw2, one_mul] at h1
        exact h1.symm
      rw [pow_mul, pow_mul, zeta8_sq] at hsq
      fin_cases d <;> fin_cases c
      all_goals first
        | exact hdc rfl
        | (have hre := congrArg Complex.re hsq
           have him := congrArg Complex.im hsq
           simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.I_re,
             Complex.I_im, Complex.one_re, Complex.one_im] at hre him
           linarith)
    exact (mul_eq_zero.mp hfac).resolve_left hw2_ne

/-- **Galois character recovery formula:** if `2^K * z = ∑ d, a d * ζ₈^d` for `z : cliffordRing`
and `a : Fin 4 → ℤ`, then
`4 * a c = ∑_{r ∈ {1, 3, 5, 7}} 2^K * σ_r(z) * (star ζ₈)^{r c}`. -/
theorem galois_character_recovery {K : ℕ} {z : cliffordRing} {a : Fin 4 → ℤ}
    (hz : (2 : ℂ) ^ K * (z : ℂ) = ∑ d : Fin 4, (a d : ℂ) * zeta8 ^ (d : ℕ)) (c : Fin 4) :
    (4 : ℂ) * (a c : ℂ) =
      ∑ k : Fin 4,
        (2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) *
          (star zeta8) ^ (oddRep k * (c : ℕ)) := by
  have hsub : (2 : cliffordRing) ^ K * z =
      ∑ d : Fin 4, (a d : cliffordRing) *
        (⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) ^ (d : ℕ) := by
    apply Subtype.ext
    rw [← Subring.coe_subtype cliffordRing, map_mul, map_pow, map_ofNat, map_sum]
    simpa only [map_mul, map_pow, map_intCast, Subring.coe_subtype] using hz
  have hsigma : ∀ k : Fin 4,
      (2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) =
        ∑ d : Fin 4, (a d : ℂ) * zeta8 ^ (oddRep k * (d : ℕ)) := fun k => by
    have hk := congrArg (fun u : cliffordRing =>
      ((galoisAut (oddRep k) (odd_oddRep k) u : cliffordRing) : ℂ)) hsub
    simp only [map_mul, map_pow, map_ofNat, map_sum, map_intCast, galoisAut_zeta8] at hk
    have hL : (((2 : cliffordRing) ^ K * galoisAut (oddRep k) (odd_oddRep k) z :
        cliffordRing) : ℂ) =
        (2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) := by
      push_cast; rfl
    have hR : ((∑ d : Fin 4, (a d : cliffordRing) *
        ((⟨zeta8, zeta8_mem_cliffordRing⟩ : cliffordRing) ^ oddRep k) ^ (d : ℕ) :
        cliffordRing) : ℂ) =
        ∑ d : Fin 4, (a d : ℂ) * zeta8 ^ (oddRep k * (d : ℕ)) := by
      rw [← Subring.coe_subtype cliffordRing, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [map_mul, map_pow, map_intCast, Subring.coe_subtype, ← pow_mul]
    rw [← hL, hk, hR]
  symm
  calc
    (∑ k : Fin 4,
        (2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) *
          (star zeta8) ^ (oddRep k * (c : ℕ)))
        = ∑ k : Fin 4, ∑ d : Fin 4,
            (a d : ℂ) * (zeta8 ^ (oddRep k * (d : ℕ)) * (star zeta8) ^ (oddRep k * (c : ℕ))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsigma k, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ d : Fin 4, (a d : ℂ) *
          (∑ k : Fin 4, zeta8 ^ (oddRep k * (d : ℕ)) * (star zeta8) ^ (oddRep k * (c : ℕ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    _ = (4 : ℂ) * (a c : ℂ) := by
            simp_rw [zeta8_character_orthogonality]
            simp [mul_comm]

/-- **Galois unitarity coefficient bound:** for any unitary matrix `U` over `ℤ[1/2, ζ₈]`, any
entry `U y x`, any `K : ℕ`, and any integer coordinates `a : Fin 4 → ℤ` with
`2^K * U y x = ∑ c : Fin 4, a c * ζ₈^c`, every integer coefficient satisfies `|a c| ≤ 2^K`. -/
theorem abs_coeff_le_two_pow_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (hU : HasEntriesIn cliffordRing (U : Matrix ι ι ℂ))
    (y x : ι) {K : ℕ} {a : Fin 4 → ℤ}
    (ha : (2 : ℂ) ^ K * (U : Matrix ι ι ℂ) y x = ∑ c : Fin 4, (a c : ℂ) * zeta8 ^ (c : ℕ))
    (c : Fin 4) :
    |a c| ≤ (2 : ℤ) ^ K := by
  set z : cliffordRing := ⟨(U : Matrix ι ι ℂ) y x, hU y x⟩
  have hrec := galois_character_recovery (z := z) ha c
  have hnorm_lhs : ‖(4 : ℂ) * (a c : ℂ)‖ = 4 * |(a c : ℝ)| := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
  have hnorm_rhs :
      ‖∑ k : Fin 4,
          (2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) *
            (star zeta8) ^ (oddRep k * (c : ℕ))‖ ≤ 4 * (2 : ℝ) ^ K := by
    calc
      ‖∑ k : Fin 4,
          (2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) *
            (star zeta8) ^ (oddRep k * (c : ℕ))‖
          ≤ ∑ k : Fin 4,
              ‖(2 : ℂ) ^ K * ((galoisAut (oddRep k) (odd_oddRep k) z : cliffordRing) : ℂ) *
                (star zeta8) ^ (oddRep k * (c : ℕ))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 4, (2 : ℝ) ^ K := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_pow, norm_star, norm_zeta8,
              one_pow, mul_one]
            have hle := norm_galoisAut_entry_le_one (oddRep k) (odd_oddRep k) U hU y x
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
            exact mul_le_of_le_one_right hpos hle
      _ = 4 * (2 : ℝ) ^ K := by simp
  have hreal : |(a c : ℝ)| ≤ (2 : ℝ) ^ K := by
    rw [hrec] at hnorm_lhs
    linarith
  exact_mod_cast hreal

/-! ### Clifford+T denominator clearing and circuit amplitude bound -/

/-- A complex matrix whose entries become elements of `R` after multiplying by `√2` (for instance,
the Hadamard gate over `cyclotomic8Ring`). -/
@[expose] def HasSqrtTwoScaledEntriesIn {ι : Type*} (R : Subring ℂ) (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, (Real.sqrt 2 : ℂ) * U i j ∈ R

theorem hasSqrtTwoScaledEntriesIn_cyclotomic8Ring_hadamard :
    HasSqrtTwoScaledEntriesIn cyclotomic8Ring
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  intro y x
  rw [Gate.hadamard_apply]
  have hmul : (Real.sqrt 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
      Complex.ofReal_one]
  split_ifs
  · have h : (Real.sqrt 2 : ℂ) * (-1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = -1 := by
      linear_combination -hmul
    rw [h]
    exact neg_mem (one_mem _)
  · have h : (Real.sqrt 2 : ℂ) * (1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 := by
      linear_combination hmul
    rw [h]
    exact one_mem _

theorem hasEntriesIn_cliffordRing_of_sqrtTwoScaled {ι : Type*} {U : Matrix ι ι ℂ}
    (hU : HasSqrtTwoScaledEntriesIn cyclotomic8Ring U) :
    HasEntriesIn cliffordRing U := fun i j => by
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * U i j) = U i j := by
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
        Complex.ofReal_one]
    rw [← mul_assoc, h1, one_mul]
  rw [← hinv]
  exact mul_mem invSqrtTwo_mem_cliffordRing (cyclotomic8Ring_le_cliffordRing (hU i j))

/-- For any circuit `Q` whose gates are partitioned by `isScaled : PlacedGate n → Bool` into
`cyclotomic8Ring`-entry gates (`false`) and `√2`-scaled `cyclotomic8Ring`-entry gates (`true`),
multiplying `Q.matrix` by `(√2)^(Q.countP isScaled)` lands in `cyclotomic8Ring`. -/
theorem sqrtTwo_pow_mul_circuitMatrix_mem_cyclotomic8Ring {n : ℕ}
    (isScaled : PlacedGate n → Bool) (Q : Circuit n)
    (hQ : ∀ g ∈ Q,
      (isScaled g = false →
        HasEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) ∧
      (isScaled g = true →
        HasSqrtTwoScaledEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)))
    (y x : Fin n → Bool) :
    (Real.sqrt 2 : ℂ) ^ (Q.countP isScaled) *
      (Q.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x ∈ cyclotomic8Ring := by
  induction Q generalizing y x with
  | nil =>
    simp only [List.countP_nil, pow_zero, one_mul, Circuit.matrix_nil, OneMemClass.coe_one]
    exact HasEntriesIn.one cyclotomic8Ring y x
  | cons g C ih =>
    have hC : ∀ g' ∈ C, _ := fun g' hg' => hQ g' (List.mem_cons_of_mem _ hg')
    have hg := hQ g (List.mem_cons_self ..)
    rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply, Finset.mul_sum]
    cases hs : isScaled g
    · rw [List.countP_cons_of_neg (by simp [hs])]
      refine sum_mem fun z _ => ?_
      rw [← mul_assoc]
      exact mul_mem (ih hC y z)
        (HasEntriesIn.place g.wires g.gate (hg.1 hs) z x)
    · rw [List.countP_cons_of_pos hs, pow_succ]
      refine sum_mem fun z _ => ?_
      have hreassoc :
          (Real.sqrt 2 : ℂ) ^ C.countP isScaled * (Real.sqrt 2 : ℂ) *
            ((Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
              (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) =
          ((Real.sqrt 2 : ℂ) ^ C.countP isScaled *
            (Circuit.matrix C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z) *
          ((Real.sqrt 2 : ℂ) * (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) := by
        ring
      rw [hreassoc]
      refine mul_mem (ih hC y z) ?_
      rw [PlacedGate.matrix_apply]
      split_ifs
      · exact hg.2 hs _ _
      · rw [mul_zero]; exact zero_mem _

private lemma two_pow_ceil_half_mul_mem_cyclotomic8Ring {nH : ℕ} {z : ℂ}
    (hz : (Real.sqrt 2 : ℂ) ^ nH * z ∈ cyclotomic8Ring) :
    (2 : ℂ) ^ ((nH + 1) / 2) * z ∈ cyclotomic8Ring := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases Nat.even_or_odd nH with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : (k + k + 1) / 2 = k := by omega
    rw [hk]
    have hpow : (2 : ℂ) ^ k = (Real.sqrt 2 : ℂ) ^ (k + k) := by
      rw [← two_mul, pow_mul, hsq]
    rwa [hpow]
  · have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hk]
    have hpow : (2 : ℂ) ^ (k + 1) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) ^ (2 * k + 1) := by
      rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, hsq]
    rw [hpow, mul_assoc]
    exact mul_mem sqrtTwo_mem_cyclotomic8Ring hz

/-- Any circuit whose gates have entries in `ℤ[ζ₈]` or `√2`-scaled entries in `ℤ[ζ₈]` has all
gate entries in `cliffordRing = ℤ[1/2, ζ₈]`. -/
theorem hasEntriesIn_cliffordRing_of_scaled {n : ℕ} (isScaled : PlacedGate n → Bool)
    (Q : Circuit n)
    (hQ : ∀ g ∈ Q,
      (isScaled g = false →
        HasEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) ∧
      (isScaled g = true →
        HasSqrtTwoScaledEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ))) :
    ∀ g ∈ Q,
      HasEntriesIn cliffordRing (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ) := by
  intro g hg
  cases hs : isScaled g
  · exact ((hQ g hg).1 hs).mono cyclotomic8Ring_le_cliffordRing
  · exact hasEntriesIn_cliffordRing_of_sqrtTwoScaled ((hQ g hg).2 hs)

/-- **Galois unitarity coefficient bound for circuits with `√2`-scaled gates:**
for any circuit `Q` whose gates have entries in `ℤ[ζ₈]` or `√2`-scaled entries in `ℤ[ζ₈]`
(marked by `isScaled`), putting `K = (Q.countP isScaled + 1) / 2`, every amplitude `⟨y| Q |x⟩`
satisfies `2^K * ⟨y| Q |x⟩ = ∑ c : Fin 4, a c * ζ₈^c` for a unique `a : Fin 4 → ℤ`, and every
integer coefficient satisfies `|a c| ≤ 2^K`. -/
theorem circuit_amplitude_coeff_bound {n : ℕ} (isScaled : PlacedGate n → Bool) (Q : Circuit n)
    (hQ : ∀ g ∈ Q,
      (isScaled g = false →
        HasEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) ∧
      (isScaled g = true →
        HasSqrtTwoScaledEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)))
    (y x : Fin n → Bool) :
    let K := (Q.countP isScaled + 1) / 2
    ∃! a : Fin 4 → ℤ,
      (2 : ℂ) ^ K * (Q.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        ∑ c : Fin 4, (a c : ℂ) * zeta8 ^ (c : ℕ) ∧
      ∀ c : Fin 4, |a c| ≤ (2 : ℤ) ^ K := by
  intro K
  have hQ_cliff := hasEntriesIn_cliffordRing_of_scaled isScaled Q hQ
  have hmem : (2 : ℂ) ^ K * (Q.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x ∈
      cyclotomic8Ring :=
    two_pow_ceil_half_mul_mem_cyclotomic8Ring
      (sqrtTwo_pow_mul_circuitMatrix_mem_cyclotomic8Ring isScaled Q hQ y x)
  obtain ⟨a, ha, huniq⟩ := existsUnique_coords_cyclotomic8Ring ⟨_, hmem⟩
  refine ⟨a, ⟨ha, fun c =>
    abs_coeff_le_two_pow_of_unitary Q.matrix (HasEntriesIn.circuitMatrix hQ_cliff) y x ha c⟩,
    fun b hb => huniq b hb.1⟩

/-- The standard Clifford+T gate set `{H, S, T, T†, NOT, Z, CNOT, CZ, SWAP, Toffoli, CCZ}`. -/
@[expose] noncomputable def cliffordTGateSet : Set (Σ k, Gate k) :=
  { ⟨1, Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨1, Gate.phaseT⟩, ⟨1, star Gate.phaseT⟩,
    ⟨1, Gate.not⟩, ⟨1, Gate.pauliZ⟩, ⟨2, Gate.cnot⟩, ⟨2, gateCZ⟩,
    ⟨2, gateSWAP⟩, ⟨3, Gate.toffoli⟩, ⟨3, gateCCZ⟩ }

/-- Every gate of a circuit over `cliffordTGateSet` either is a Hadamard gate (with `√2`-scaled
entries in `ℤ[ζ₈]`) or has entries directly in `ℤ[ζ₈]`. -/
theorem cliffordT_scaled_entries {n : ℕ} {Q : Circuit n} (hQ : Q.IsOver cliffordTGateSet) :
    open Classical in
    ∀ g ∈ Q,
      (decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩) = false →
        HasEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) ∧
      (decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩) = true →
        HasSqrtTwoScaledEntriesIn cyclotomic8Ring
          (g.gate : Matrix (Fin g.arity → Bool) (Fin g.arity → Bool) ℂ)) := by
  classical
  intro g hg
  have hmem := hQ g hg
  constructor
  · intro hfalse
    have hne : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ≠ ⟨1, Gate.hadamard⟩ := by
      simpa using hfalse
    simp only [cliffordTGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases g with ⟨arity, gate, wires⟩
    simp only at hmem hne ⊢
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h hne
    · cases h; exact hasEntriesIn_cyclotomic8Ring_phaseS
    · cases h; exact hasEntriesIn_cyclotomic8Ring_phaseT
    · cases h
      exact hasEntriesIn_cyclotomic8Ring_phaseT.conjTranspose star_mem_cyclotomic8Ring
    · cases h; exact hasEntriesIn_ofPerm cyclotomic8Ring _
    · cases h; exact hasEntriesIn_pauliZ cyclotomic8Ring
    · cases h; exact hasEntriesIn_ofPerm cyclotomic8Ring _
    · cases h; exact hasEntriesIn_gateCZ cyclotomic8Ring
    · cases h; exact hasEntriesIn_gateSWAP cyclotomic8Ring
    · cases h; exact hasEntriesIn_ofPerm cyclotomic8Ring _
    · cases h; exact hasEntriesIn_gateCCZ cyclotomic8Ring
  · intro htrue
    have heq : (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩ := by
      simpa using htrue
    rcases g with ⟨arity, gate, wires⟩
    simp only at heq ⊢
    cases heq
    exact hasSqrtTwoScaledEntriesIn_cyclotomic8Ring_hadamard

/-- **Clifford+T Galois unitarity coefficient bound:** for any circuit `Q` over `cliffordTGateSet`
with `nH` Hadamard gates and `K = (nH + 1) / 2`, every amplitude `⟨y| Q |x⟩` (in particular
`⟨0| Q |0⟩`) satisfies `2^K * ⟨y| Q |x⟩ = ∑ c : Fin 4, a c * ζ₈^c` for a unique `a : Fin 4 → ℤ`
with `|a c| ≤ 2^K` for all `c : Fin 4`. -/
theorem cliffordT_amplitude_coeff_bound {n : ℕ} (Q : Circuit n)
    (hQ : Q.IsOver cliffordTGateSet) (y x : Fin n → Bool) :
    open Classical in
    let nH := Q.countP (fun g => decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩))
    let K := (nH + 1) / 2
    ∃! a : Fin 4 → ℤ,
      (2 : ℂ) ^ K * (Q.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        ∑ c : Fin 4, (a c : ℂ) * zeta8 ^ (c : ℕ) ∧
      ∀ c : Fin 4, |a c| ≤ (2 : ℤ) ^ K := by
  classical
  exact circuit_amplitude_coeff_bound _ Q (cliffordT_scaled_entries hQ) y x

end Cslib.Quantum.FiniteField
