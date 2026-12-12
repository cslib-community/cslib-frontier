/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Chebotarev's prime-DFT minor theorem

Purely algebraic formalization (without `Real` or `Complex`) of Chebotarev's theorem on the
nonsingularity of all minors of prime-order discrete Fourier transform matrices over fields of
characteristic zero, together with the composite singularity obstruction and characteristic-zero
total-regularity dichotomy.

## Main definitions

* `Matrix.rootDFTMatrix`: the `n × n` discrete Fourier transform matrix
  `(i, j) ↦ ζ ^ (i.val * j.val)`.
* `Matrix.shiftedDFTDetPoly`: the shifted-Taylor determinant polynomial
  `det ((1 + X) ^ (u a * v b))` in `ℤ[X]`.
* `Matrix.primeCyclotomicRat`: the `p`-th cyclotomic polynomial `∑ s < p, X ^ s` in `ℚ[X]`.

## Main results

* `Matrix.ringChar_ne_of_isPrimitiveRoot_prime`: a field with a primitive `p`-th root of unity for
  prime `p` has characteristic distinct from `p`.
* `Matrix.chebotarev_shifted_det_valuation`: shifted-Taylor generalized Vandermonde valuation of
  `det ((1 + X) ^ (u a * v b))` in `ℤ[X]`.
* `Matrix.irreducible_primeCyclotomicRat`: Eisenstein irreducibility of `primeCyclotomicRat p`
  over `ℚ` for every prime `p`.
* `Matrix.isTotallyRegular_rootDFTMatrix_of_prime`: Chebotarev's theorem over characteristic zero.
* `Matrix.not_isTotallyRegular_rootDFTMatrix_of_mul`: explicit singular `2 × 2` minor for every
  composite order `a * b` (`2 ≤ a, b`).
* `Matrix.isTotallyRegular_rootDFTMatrix_iff`: characteristic-zero total-regularity dichotomy
  (`n = 1 ∨ n.Prime`).

## Implementation notes

* The proof of `Matrix.isTotallyRegular_rootDFTMatrix_of_prime` follows Frenkel's shifted-Taylor
  method in `ℤ[X]`: expanding `det ((1 + X) ^ (u a * v b))` via falling-factorial polynomials
  shows vanishing below degree `k.choose 2` and identifies the leading coefficient (up to
  `∏ t < k, t!`) with the product of the `u`- and `v`-Vandermonde determinants. Evaluating at
  `τ = ζ - 1` and dividing by the Eisenstein-irreducible shifted cyclotomic polynomial forces `p`
  to divide that Vandermonde product, contradicting injectivity of `f` and `g` modulo `p`.
* Shared root-of-unity, orthogonality, and cyclotomic irreducibility lemmas used by sibling modules
  in `ChebotarevDFT/` are exposed here to avoid duplication across modules.

## References

* N. G. Chebotarev, 1926 (exact locator not verified offline).
* P. E. Frenkel, *Simple proof of Chebotarev's theorem on roots of unity*, Proc. Amer. Math. Soc.
  132(1):33–35, 2004 (exact locator not verified offline).
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121–127, 2005 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

section Basic

variable {R : Type*} [CommRing R]

/-- The `n × n` discrete Fourier transform matrix `(i, j) ↦ ζ ^ (i.val * j.val)` over `R`. -/
@[expose] def rootDFTMatrix (R : Type*) [CommRing R] (n : ℕ) (ζ : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ζ ^ (i.val * j.val)

/-- Entry of `rootDFTMatrix` at `(i, j)`. -/
@[simp] theorem rootDFTMatrix_apply (n : ℕ) (ζ : R) (i j : Fin n) :
    rootDFTMatrix R n ζ i j = ζ ^ (i.val * j.val) := rfl

/-- The canonical equivalence `Fin n ≃ ZMod n` for `NeZero n`. -/
@[expose] def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun := fun i => (i.val : ZMod n)
  invFun := fun x => ⟨x.val, x.val_lt⟩
  left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv := fun x => ZMod.natCast_zmod_val x

/-- Two elements of `Fin p` whose values are congruent modulo `p` are equal. -/
theorem fin_eq_of_dvd_sub {p : ℕ} {a b : Fin p}
    (h : (p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) : a = b := by
  obtain ⟨q, hq⟩ := h
  have ha : (a.val : ℤ) < p := Int.ofNat_lt.mpr a.isLt
  have hb : (b.val : ℤ) < p := Int.ofNat_lt.mpr b.isLt
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  refine Fin.ext ?_
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · have hmul : (p : ℤ) * q ≤ (p : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hp0
    omega
  · omega
  · have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * q := mul_le_mul_of_nonneg_left (by omega) hp0
    omega

/-- A monic polynomial of positive degree over an integral domain is irreducible if it admits no
factorization into two positive-degree polynomials. -/
theorem irreducible_of_monic_no_nontrivial_factor [IsDomain R]
    {P : Polynomial R} (hmon : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hfac : ∀ A B : Polynomial R, P = A * B →
      A.leadingCoeff * B.leadingCoeff = 1 →
      1 ≤ A.natDegree → 1 ≤ B.natDegree → A.natDegree + B.natDegree = P.natDegree → False) :
    Irreducible P := by
  refine Irreducible.mk ?_ fun A B hAB => ?_
  · intro hu
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hAu, hBu⟩
    have hA0 : A ≠ 0 := by
      intro h
      rw [h, zero_mul] at hAB
      exact hmon.ne_zero hAB
    have hB0 : B ≠ 0 := by
      intro h
      rw [h, mul_zero] at hAB
      exact hmon.ne_zero hAB
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      have h1 : (A * B).leadingCoeff = 1 := hAB ▸ hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff_mul] at h1
    -- Any non-unit factor with unit leading coefficient must have degree at least 1.
    have hdeg_ge : ∀ X Y : Polynomial R, ¬ IsUnit X → X.leadingCoeff * Y.leadingCoeff = 1 →
        1 ≤ X.natDegree := by
      intro X Y hXu hXY
      by_contra h0
      have hd : X.natDegree = 0 := by omega
      have hXC : X = Polynomial.C (X.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hlX : X.leadingCoeff = X.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
      refine hXu (isUnit_iff_exists_inv.mpr ⟨Polynomial.C Y.leadingCoeff, ?_⟩)
      rw [hXC, ← Polynomial.C.map_mul, ← hlX, hXY, Polynomial.C.map_one]
    have hsum_deg : A.natDegree + B.natDegree = P.natDegree := by
      have hd := congrArg Polynomial.natDegree hAB
      rw [Polynomial.natDegree_mul hA0 hB0] at hd
      exact hd.symm
    exact hfac A B hAB hlc (hdeg_ge A B hAu hlc)
      (hdeg_ge B A hBu (mul_comm A.leadingCoeff B.leadingCoeff ▸ hlc)) hsum_deg

/-- The `1 × 1` DFT matrix is totally regular over every nontrivial commutative ring. -/
theorem isTotallyRegular_rootDFTMatrix_one [Nontrivial R] (ζ : R) :
    (rootDFTMatrix R 1 ζ).IsTotallyRegular := by
  intro k f g hf _
  have hk : k ≤ 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp
  · rw [Matrix.det_unique]
    simp [Fin.eq_zero (f 0), Fin.eq_zero (g 0)]

private theorem injective_fin_two {α : Type*} {x y : α} (h : x ≠ y) :
    Function.Injective ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

/-- Over any commutative ring, `rootDFTMatrix R (a * b) ζ` (`2 ≤ a, b`, `ζ ^ (a * b) = 1`) has an
explicit singular `2 × 2` minor on rows `{0, a}` and columns `{0, b}`. -/
theorem not_isTotallyRegular_rootDFTMatrix_of_mul
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {ζ : R} (hζ : ζ ^ (a * b) = 1) :
    ¬ (rootDFTMatrix R (a * b) ζ).IsTotallyRegular := by
  intro hreg
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have ha_lt : a < a * b := by nlinarith only [ha, hb]
  have hb_lt : b < a * b := by nlinarith only [ha, hb]
  let f : Fin 2 → Fin (a * b) := ![⟨0, hab_pos⟩, ⟨a, ha_lt⟩]
  let g : Fin 2 → Fin (a * b) := ![⟨0, hab_pos⟩, ⟨b, hb_lt⟩]
  have hf : Function.Injective f := injective_fin_two fun h => by
    have hv : 0 = a := congrArg Fin.val h
    omega
  have hg : Function.Injective g := injective_fin_two fun h => by
    have hv : 0 = b := congrArg Fin.val h
    omega
  refine hreg 2 f g hf hg ?_
  rw [Matrix.det_fin_two]
  simp [f, g, hζ]

end Basic

section FieldRoots

variable {K : Type*} [Field K]

/-- Any field containing a primitive `p`-th root of unity for prime `p` has characteristic
different from `p`. -/
theorem ringChar_ne_of_isPrimitiveRoot_prime {p : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ringChar K ≠ p := by
  intro hc
  have hp0 : (p : K) = 0 := by
    have hchar : CharP K (ringChar K) := ringChar.charP K
    rw [hc] at hchar
    exact @CharP.cast_eq_zero K _ p hchar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  -- Expand `ζ ^ (m + 1) = ((ζ - 1) + 1) ^ (m + 1)` in characteristic `p = m + 1`.
  have hexp : ζ ^ (m + 1) = (ζ - 1) ^ (m + 1) + 1 := by
    have h1 : (ζ - 1) + 1 = ζ := sub_add_cancel ζ 1
    rw [← h1, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m,
        (ζ - 1) ^ (k + 1) * (1 : K) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : K) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
      obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hklt
      rw [hq, Nat.cast_mul, hp0, zero_mul, mul_zero]
    rw [hmid, zero_add, Nat.sub_self, Nat.sub_zero, Nat.choose_self, Nat.choose_zero_right]
    ring
  rw [hζ.pow_eq_one] at hexp
  have hsub0 : (ζ - 1) ^ (m + 1) = 0 := by linear_combination -hexp
  exact hζ.sub_one_ne_zero hp.one_lt (eq_zero_of_pow_eq_zero hsub0)

/-- If `(p : K) = 0` for a prime `p` in a field `K`, then `ringChar K = p`. -/
theorem ringChar_eq_of_natCast_eq_zero_prime {p : ℕ} (hp : p.Prime)
    (h0 : (p : K) = 0) : ringChar K = p :=
  (Nat.dvd_prime hp).mp (ringChar.dvd h0) |>.resolve_left fun h1 =>
    one_ne_zero (α := K) (by
      have hc1 := ringChar.Nat.cast_ringChar (R := K)
      rwa [h1, Nat.cast_one] at hc1)

/-- Geometric sum of a nontrivial `N`-th root of unity vanishes. -/
theorem geom_sum_eq_zero_of_pow_eq_one {N : ℕ} {ω : K}
    (h1 : ω ^ N = 1) (hne : ω ≠ 1) : ∑ m ∈ Finset.range N, ω ^ m = 0 := by
  have hmul0 : (ω - 1) * ∑ s ∈ Finset.range N, ω ^ s = 0 := by
    rw [mul_geom_sum, h1, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

/-- Character orthogonality for powers of a primitive `m`-th root of unity `ω`. -/
theorem sum_pow_inv_mul_pow_eq {m : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω m) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ j : Fin m, (ω⁻¹) ^ (a * j.val) * ω ^ (b * j.val) = if a = b then (m : K) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  by_cases hab : a = b
  · subst hab
    simp [hω0]
  · simp only [hab, ↓reduceIte]
    let η : K := (ω⁻¹) ^ a * ω ^ b
    have hrewrite : ∀ j : Fin m, (ω⁻¹) ^ (a * j.val) * ω ^ (b * j.val) = η ^ j.val := fun j => by
      dsimp only [η]
      rw [mul_pow, ← pow_mul, ← pow_mul]
    simp_rw [hrewrite]
    have hηm : η ^ m = 1 := by
      dsimp only [η]
      rw [mul_pow, ← pow_mul, mul_comm a m, pow_mul, inv_pow, hω.pow_eq_one, inv_one,
        one_pow, one_mul, ← pow_mul, mul_comm b m, pow_mul, hω.pow_eq_one, one_pow]
    have hη_ne1 : η ≠ 1 := by
      intro h1
      have heq : ω ^ b = ω ^ a := by
        calc ω ^ b = ω ^ a * η := by
              dsimp only [η]
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, one_mul]
          _ = ω ^ a := by rw [h1, mul_one]
      exact hab (hω.pow_inj hb ha heq).symm
    rw [Fin.sum_univ_eq_sum_range (fun s => η ^ s) m]
    exact geom_sum_eq_zero_of_pow_eq_one hηm hη_ne1

end FieldRoots

section ShiftedValuation

private theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_one_add_X_pow (N r : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ N).coeff r = (N.choose r : ℤ) := by
  rw [add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow, poly_sum_coeff]
  have hterm : ∀ b : ℕ, (Polynomial.X ^ b * (1 : Polynomial ℤ) ^ (N - b) *
      (N.choose b : Polynomial ℤ)).coeff r =
      (N.choose b : ℤ) * (if r = b then 1 else 0) := fun b => by
    rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
  simp_rw [hterm]
  by_cases hr : r ≤ N
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      simp [hbr.symm]
    · intro hr'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hr'
  · push Not at hr
    rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by
      have hbn : b < N + 1 := Finset.mem_range.mp hb
      omega
    simp [hbr]

private theorem coeff_prod_fin {k : ℕ} (g : Fin k → Polynomial ℤ) (m : ℕ) :
    (∏ a : Fin k, g a).coeff m =
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
        (fun r => ∑ a : Fin k, r a = m), ∏ a : Fin k, (g a).coeff (r a) := by
  induction k generalizing m with
  | zero =>
    by_cases hm : m = 0
    · subst hm
      have huniq : ((Fintype.piFinset fun _ : Fin 0 => Finset.range 1).filter
          (fun r : Fin 0 → ℕ => ∑ a : Fin 0, r a = 0)) = {Fin.elim0} := by
        ext r
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton]
        exact ⟨fun _ => funext fun a => Fin.elim0 a,
          fun _ => ⟨fun a => Fin.elim0 a, by simp⟩⟩
      rw [Nat.zero_add, huniq, Finset.sum_singleton]
      simp
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one, hm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hsum : ∑ a : Fin 0, r a = m := (Finset.mem_filter.mp hr).right
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact absurd hsum.symm hm
  | succ k ih =>
    -- Peel off the 0-th coordinate and fiber the multi-index sum by `r 0`.
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
    simp_rw [ih (fun i => g i.succ), Finset.mul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine (Finset.sum_fiberwise_of_maps_to (g := fun r => r 0)
      (t := Finset.range (m + 1)) (fun r hr => (Fintype.mem_piFinset.mp
        (Finset.mem_filter.mp hr).left) 0) _).symm.trans ?_
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    dsimp only
    have hr0_le : r0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    refine Finset.sum_bij
      (fun r _ => fun i => r i.succ)
      (fun r hr => ?_)
      (fun r₁ hr₁ r₂ hr₂ h => ?_)
      (fun t ht => ?_)
      (fun r hr => by rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hr).right])
    · rcases Finset.mem_filter.mp hr with ⟨hr_in, hr_eq⟩
      rcases Finset.mem_filter.mp hr_in with ⟨_, hr_sum⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · rw [Fin.sum_univ_succ, hr_eq] at hr_sum
        exact Finset.mem_range.mpr (by
          have hle : r i.succ ≤ ∑ j : Fin k, r j.succ :=
            Finset.single_le_sum (f := fun j : Fin k => r j.succ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega)
      · rw [Fin.sum_univ_succ, hr_eq] at hr_sum
        dsimp only
        omega
    · rcases Finset.mem_filter.mp hr₁ with ⟨_, hr1_0⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨_, hr2_0⟩
      ext a
      exact Fin.cases (hr1_0.trans hr2_0.symm) (fun i => congrFun h i) a
    · rcases Finset.mem_filter.mp ht with ⟨ht_pi, ht_sum⟩
      refine ⟨Fin.cons r0 t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩,
        funext fun _ => rfl⟩
      · refine Fintype.mem_piFinset.mpr fun a => Fin.cases hr0 (fun i => ?_) a
        have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp ht_pi i)
        simp only [Fin.cons_succ]
        exact Finset.mem_range.mpr (by omega)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega

private noncomputable def descPoly (d : ℕ) : Polynomial ℤ :=
  ∏ t ∈ Finset.range d, (Polynomial.X - Polynomial.C (t : ℤ))

private theorem descPoly_monic (d : ℕ) : (descPoly d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (t : ℤ)

private theorem descPoly_natDegree (d : ℕ) : (descPoly d).natDegree = d := by
  induction d with
  | zero => simp [descPoly]
  | succ d ih =>
    rw [descPoly, Finset.prod_range_succ, ← descPoly,
      (descPoly_monic d).natDegree_mul (Polynomial.monic_X_sub_C (d : ℤ)),
      ih, Polynomial.natDegree_X_sub_C]

private theorem descPoly_eval_nat (d N : ℕ) :
    (descPoly d).eval (N : ℤ) = (d.factorial : ℤ) * (N.choose d : ℤ) := by
  induction d with
  | zero => simp [descPoly]
  | succ d ih =>
    rw [descPoly, Finset.prod_range_succ, Polynomial.eval_mul, ← descPoly, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hN : d ≤ N
    · have hdesc1 := Nat.descFactorial_eq_factorial_mul_choose N d
      have hdesc2 := Nat.descFactorial_eq_factorial_mul_choose N (d + 1)
      have hsucc := Nat.descFactorial_succ N d
      have hcast : (N : ℤ) - (d : ℤ) = ((N - d : ℕ) : ℤ) := (Int.ofNat_sub hN).symm
      rw [hcast]
      have hnat : (d + 1).factorial * N.choose (d + 1) = (N - d) * (d.factorial * N.choose d) := by
        rw [← hdesc2, ← hdesc1, hsucc]
      have hcomm : d.factorial * N.choose d * (N - d) = (d + 1).factorial * N.choose (d + 1) := by
        rw [hnat]
        ring
      exact_mod_cast hcomm
    · push Not at hN
      have hc1 : N.choose d = 0 := Nat.choose_eq_zero_of_lt hN
      have hc2 : N.choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]

private theorem prod_fin_sum {k : ℕ} (t : Fin k → Finset ℕ) (c : Fin k → ℕ → ℤ) :
    (∏ b : Fin k, ∑ s ∈ t b, c b s) =
      ∑ s ∈ Fintype.piFinset t, ∏ a : Fin k, c a (s a) := by
  induction k with
  | zero =>
    have huniq : Fintype.piFinset t = {Fin.elim0} := by
      ext r
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩
    rw [huniq, Finset.sum_singleton]
    simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih (fun i => t i.succ) (fun i => c i.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    refine (Finset.sum_fiberwise_of_maps_to (g := fun s => s 0) (t := t 0)
      (fun s hs => Fintype.mem_piFinset.mp hs 0) _).symm.trans ?_
    refine Finset.sum_congr rfl fun s0 hs0 => ?_
    refine Finset.sum_bij
      (fun s _ => fun i => s i.succ)
      (fun s hs => Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs).left i.succ)
      (fun s₁ hs₁ s₂ hs₂ h => ?_)
      (fun r hr => ⟨Fin.cons s0 r, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
        Fin.cases hs0 (fun i => Fintype.mem_piFinset.mp hr i) a, rfl⟩, funext fun _ => rfl⟩)
      (fun s hs => by rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hs).right])
    rcases Finset.mem_filter.mp hs₁ with ⟨_, hs1_0⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨_, hs2_0⟩
    ext a
    exact Fin.cases (hs1_0.trans hs2_0.symm) (fun i => congrFun h i) a

private theorem det_sum_rows {k : ℕ} (t : Fin k → Finset ℕ) (c : Fin k → ℕ → Fin k → ℤ) :
    (Matrix.of fun a b : Fin k => ∑ s ∈ t a, c a s b).det =
      ∑ s ∈ Fintype.piFinset t, (Matrix.of fun a b : Fin k => c a (s a) b).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hrow : ∀ σ : Equiv.Perm (Fin k),
      (∏ b : Fin k, (Matrix.of fun a b' : Fin k => ∑ s ∈ t a, c a s b')ᵀ (σ b) b) =
        ∑ s ∈ Fintype.piFinset t, ∏ a : Fin k, c a (s a) (σ a) := fun σ => by
    simpa only [Matrix.transpose_apply, Matrix.of_apply] using
      prod_fin_sum t (fun b s => c b s (σ b))
  simp_rw [hrow, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k => c a (s a) b), Matrix.det_apply]
  rfl

private theorem sum_fin_val (k : ℕ) : ∑ t : Fin k, t.val = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      change (k + 1).choose (1 + 1) = k + k.choose (1 + 1)
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    omega

private theorem strictMono_fin_le {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    ∀ t : Fin k, t.val ≤ f t := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hprev : n ≤ f ⟨n, Nat.lt_of_succ_lt hn⟩ := ih (Nat.lt_of_succ_lt hn)
    have hlt : f ⟨n, Nat.lt_of_succ_lt hn⟩ < f ⟨n + 1, hn⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)

private theorem choose_two_le_sum_of_injective {k : ℕ} {s : Fin k → ℕ}
    (hs : Function.Injective s) :
    k.choose 2 ≤ ∑ a : Fin k, s a ∧
      (∑ a : Fin k, s a = k.choose 2 →
        ∃ π : Equiv.Perm (Fin k), ∀ a : Fin k, s a = (π a).val) := by
  let τ : Equiv.Perm (Fin k) := Tuple.sort s
  have hmono : Monotone (s ∘ τ) := Tuple.monotone_sort s
  have hinj : Function.Injective (s ∘ τ) := hs.comp τ.injective
  have hstrict : StrictMono (s ∘ τ) := hmono.strictMono_of_injective hinj
  have hpt : ∀ t : Fin k, t.val ≤ s (τ t) := strictMono_fin_le hstrict
  have hsum_eq : ∑ t : Fin k, s (τ t) = ∑ a : Fin k, s a := Equiv.sum_comp τ s
  have hle : k.choose 2 ≤ ∑ a : Fin k, s a := by
    rw [← sum_fin_val k, ← hsum_eq]
    exact Finset.sum_le_sum fun t _ => hpt t
  refine ⟨hle, fun heq => ⟨τ.symm, fun a => ?_⟩⟩
  have hall : ∀ t ∈ (Finset.univ : Finset (Fin k)), t.val = s (τ t) :=
    (Finset.sum_eq_sum_iff_of_le fun t _ => hpt t).mp
      ((sum_fin_val k).trans (heq.symm.trans hsum_eq.symm))
  have hτ : (τ.symm a).val = s (τ (τ.symm a)) := hall (τ.symm a) (Finset.mem_univ _)
  rw [Equiv.apply_symm_apply] at hτ
  exact hτ.symm

private theorem factorial_mul_det_choose_eq {k : ℕ} (u v r : Fin k → ℕ) :
    (∏ a : Fin k, ((r a).factorial : ℤ)) *
        (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det =
      ∑ s ∈ Fintype.piFinset (fun a : Fin k => Finset.range (r a + 1)),
        (∏ a : Fin k, (descPoly (r a)).coeff (s a) * (u a : ℤ) ^ (s a)) *
          (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a)).det := by
  have hcol := Matrix.det_mul_column (fun a : Fin k => ((r a).factorial : ℤ))
    (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ))
  rw [← hcol]
  have hentry : (Matrix.of fun a b : Fin k =>
      ((r a).factorial : ℤ) * (Matrix.of fun a' b' : Fin k =>
        (((u a' * v b').choose (r a') : ℕ) : ℤ)) a b) =
      Matrix.of fun a b : Fin k => ∑ s ∈ Finset.range (r a + 1),
        ((descPoly (r a)).coeff s * (u a : ℤ) ^ s) * (v b : ℤ) ^ s := by
    ext a b
    simp only [Matrix.of_apply, ← descPoly_eval_nat (r a) (u a * v b)]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (descPoly_natDegree (r a)).le)]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  rw [hentry, det_sum_rows]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Matrix.det_mul_column
    (fun a : Fin k => (descPoly (r a)).coeff (s a) * (u a : ℤ) ^ (s a))
    (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a))

private theorem det_pow_eq_zero_of_le_choose_two {k : ℕ} (v : Fin k → ℕ) {r s : Fin k → ℕ}
    (hs : s ∈ Fintype.piFinset fun a : Fin k => Finset.range (r a + 1))
    (hr : ∑ a : Fin k, r a ≤ k.choose 2)
    (hne : ¬ (s = r ∧ ∃ π : Equiv.Perm (Fin k), r = fun a => (π a).val)) :
    (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a)).det = 0 := by
  by_cases hinj : Function.Injective s
  · exfalso
    have hs_pt : ∀ a ∈ (Finset.univ : Finset (Fin k)), s a ≤ r a := fun a _ =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hs a))
    obtain ⟨hch, hperm⟩ := choose_two_le_sum_of_injective hinj
    have hs_le : ∑ a : Fin k, s a ≤ ∑ a : Fin k, r a := Finset.sum_le_sum hs_pt
    have hs_sum : ∑ a : Fin k, s a = k.choose 2 := le_antisymm (hs_le.trans hr) hch
    have hsr : ∀ a ∈ (Finset.univ : Finset (Fin k)), s a = r a :=
      (Finset.sum_eq_sum_iff_of_le hs_pt).mp (hs_sum.trans (le_antisymm hr (hch.trans hs_le)).symm)
    obtain ⟨π, hπ⟩ := hperm hs_sum
    exact hne ⟨funext fun a => hsr a (Finset.mem_univ a),
      π, funext fun a => (hsr a (Finset.mem_univ a)).symm.trans (hπ a)⟩
  · obtain ⟨a₁, a₂, heq, hne_a⟩ : ∃ a₁ a₂ : Fin k, s a₁ = s a₂ ∧ a₁ ≠ a₂ := by
      by_contra hall
      exact hinj fun a₁ a₂ h => by_contra fun hne' => hall ⟨a₁, a₂, h, hne'⟩
    exact Matrix.det_zero_of_row_eq hne_a (funext fun b => by simp [heq])

private theorem det_choose_eq_zero_of_not_perm {k : ℕ} (u v r : Fin k → ℕ)
    (hr : ∑ a : Fin k, r a ≤ k.choose 2)
    (hnot : ¬ ∃ π : Equiv.Perm (Fin k), r = fun a => (π a).val) :
    (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det = 0 := by
  have hfac_ne : (∏ a : Fin k, ((r a).factorial : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ =>
      Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero (r a))
  have hmul0 : (∏ a : Fin k, ((r a).factorial : ℤ)) *
      (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det = 0 := by
    rw [factorial_mul_det_choose_eq]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [det_pow_eq_zero_of_le_choose_two v hs hr (fun h => hnot h.right), mul_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne

/-- The shifted-Taylor generalized Vandermonde determinant polynomial
`det ((1 + X) ^ (u a * v b))` in `ℤ[X]`. -/
noncomputable abbrev shiftedDFTDetPoly {k : ℕ} (u v : Fin k → ℕ) : Polynomial ℤ :=
  (Matrix.of fun a b : Fin k => (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b)).det

/-- Shifted-Taylor generalized Vandermonde valuation of `det ((1 + X) ^ (u a * v b))` in `ℤ[X]`
(after Frenkel, 2004; exact locator not verified offline). -/
theorem chebotarev_shifted_det_valuation {k : ℕ} (u v : Fin k → ℕ) :
    (∀ m < k.choose 2, (shiftedDFTDetPoly u v).coeff m = 0) ∧
      (∏ t : Fin k, (t.val.factorial : ℤ)) * (shiftedDFTDetPoly u v).coeff (k.choose 2) =
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((u b : ℤ) - (u a : ℤ))) *
          (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((v b : ℤ) - (v a : ℤ))) := by
  -- Express each coefficient of `shiftedDFTDetPoly u v` as a sum of binomial-entry determinants.
  have hF_coeff : ∀ m : ℕ, (shiftedDFTDetPoly u v).coeff m =
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
        (fun r => ∑ a : Fin k, r a = m),
        (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det := by
    intro m
    have hFt : shiftedDFTDetPoly u v = (Matrix.of fun a b : Fin k =>
        (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b))ᵀ.det := (Matrix.det_transpose _).symm
    rw [hFt, Matrix.det_apply, poly_sum_coeff]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ • ∏ b : Fin k,
          (Matrix.of fun a b' : Fin k =>
            (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b'))ᵀ (σ b) b).coeff m =
          ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
            (fun r => ∑ a : Fin k, r a = m),
            Equiv.Perm.sign σ • ∏ a : Fin k, (((u a * v (σ a)).choose (r a) : ℕ) : ℤ) := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
        coeff_prod_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [coeff_one_add_X_pow]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k =>
      (((u a * v b).choose (r a) : ℕ) : ℤ)), Matrix.det_apply]
    rfl
  refine ⟨fun m hm => ?_, ?_⟩
  · -- Below degree `k.choose 2`, no multi-index can be a permutation of `0, ..., k - 1`.
    rw [hF_coeff m]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr_sum : ∑ a : Fin k, r a = m := (Finset.mem_filter.mp hr).right
    exact det_choose_eq_zero_of_not_perm u v r (hr_sum ▸ hm.le) fun ⟨π, hπ⟩ => by
      have hsum_eq : ∑ a : Fin k, r a = k.choose 2 := by
        rw [hπ]
        exact (Equiv.sum_comp π Fin.val).trans (sum_fin_val k)
      omega
  · -- At degree `k.choose 2`, only permutations survive, yielding the Vandermonde product.
    rw [hF_coeff (k.choose 2), Finset.mul_sum]
    let R := ((Fintype.piFinset fun _ : Fin k => Finset.range (k.choose 2 + 1)).filter
      fun r => ∑ a : Fin k, r a = k.choose 2)
    have hval_lt : ∀ t : Fin k, t.val < k.choose 2 + 1 := by
      intro ⟨t, ht⟩
      rcases k with _ | _ | k'
      · exact Fin.elim0 ⟨t, ht⟩
      · dsimp only
        omega
      · dsimp only
        have hc2 : (k' + 1 + 1).choose 2 = (k' + 1) + (k' + 1).choose 2 := by
          change (k' + 1 + 1).choose (1 + 1) = (k' + 1) + (k' + 1).choose (1 + 1)
          rw [Nat.choose_succ_succ (k' + 1) 1, Nat.choose_one_right]
        omega
    let emb : Equiv.Perm (Fin k) → Fin k → ℕ := fun π a => (π a).val
    have hemb_inj : Function.Injective emb := fun π₁ π₂ h =>
      Equiv.ext fun a => Fin.ext (congrFun h a)
    have hemb_mem : ∀ π : Equiv.Perm (Fin k), emb π ∈ R := fun π =>
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
        Finset.mem_range.mpr (hval_lt (π a)),
        (Equiv.sum_comp π Fin.val).trans (sum_fin_val k)⟩
    have hsum_img : ∑ r ∈ R, (∏ t : Fin k, (t.val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det =
        ∑ π : Equiv.Perm (Fin k), (∏ a : Fin k, ((π a).val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (π a).val : ℕ) : ℤ)).det := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb)
        (fun r hr => by
          obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hr
          exact hemb_mem π)
        (fun r hr hnot => by
          rw [det_choose_eq_zero_of_not_perm u v r (Finset.mem_filter.mp hr).right.le
            (fun ⟨π, hπ⟩ => hnot (Finset.mem_image.mpr
              ⟨π, Finset.mem_univ π, hπ.symm⟩)), mul_zero]),
        Finset.sum_image fun π₁ _ π₂ _ h => hemb_inj h]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Equiv.prod_comp π fun t : Fin k => (t.val.factorial : ℤ)]
    rw [hsum_img]
    -- Evaluate each permutation summand by collapsing the falling-factorial expansion to `s = π`.
    have hπ_term : ∀ π : Equiv.Perm (Fin k),
        (∏ a : Fin k, ((π a).val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (π a).val : ℕ) : ℤ)).det =
        (Equiv.Perm.sign π • ∏ a : Fin k, (u a : ℤ) ^ (π a).val) *
          (Matrix.vandermonde fun b : Fin k => (v b : ℤ)).det := by
      intro π
      rw [factorial_mul_det_choose_eq u v (emb π), Finset.sum_eq_single (emb π)]
      · have hmon : ∀ a : Fin k, (descPoly (π a).val).coeff (π a).val = 1 := fun a => by
          have hd := descPoly_natDegree (π a).val
          have hm : (descPoly (π a).val).leadingCoeff = 1 := descPoly_monic (π a).val
          rwa [Polynomial.leadingCoeff, hd] at hm
        have hmat : (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (π a).val) =
            ((Matrix.vandermonde fun b : Fin k => (v b : ℤ))ᵀ).submatrix π id := by
          ext a b
          rfl
        rw [hmat, Matrix.det_permute, Matrix.det_transpose]
        simp only [emb, hmon, one_mul, Units.smul_def, zsmul_eq_mul]
        ring
      · intro s hs hs_ne
        have hπ_sum : ∑ a : Fin k, emb π a = k.choose 2 :=
          (Equiv.sum_comp π Fin.val).trans (sum_fin_val k)
        rw [det_pow_eq_zero_of_le_choose_two v hs hπ_sum.le (fun h => hs_ne h.left), mul_zero]
      · intro hnot
        exact absurd (Fintype.mem_piFinset.mpr fun a =>
          Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    simp_rw [hπ_term, ← Finset.sum_mul]
    rw [← Matrix.det_vandermonde (fun a : Fin k => (u a : ℤ)),
      ← Matrix.det_vandermonde (fun b : Fin k => (v b : ℤ))]
    congr 1
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.vandermonde_apply]
    congr 1
    have hpcomp := Equiv.prod_comp σ.symm (fun t : Fin k => (u (σ t) : ℤ) ^ t.val)
    exact (Finset.prod_congr rfl fun a _ => by
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]).trans hpcomp

end ShiftedValuation

section CyclotomicIrreducibility

private noncomputable def shiftedCyclotomicInt (p : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range p, Polynomial.C ((p.choose (s + 1) : ℕ) : ℤ) * Polynomial.X ^ s

private theorem X_mul_shiftedCyclotomicInt (p : ℕ) :
    Polynomial.X * shiftedCyclotomicInt p = (1 + Polynomial.X : Polynomial ℤ) ^ p - 1 := by
  rw [add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow, Finset.sum_range_succ']
  sum_ring [one_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
    shiftedCyclotomicInt, Polynomial.C_eq_natCast, pow_succ']

private theorem shiftedCyclotomicInt_coeff {p : ℕ} (s : ℕ) :
    (shiftedCyclotomicInt p).coeff s = if s < p then ((p.choose (s + 1) : ℕ) : ℤ) else 0 := by
  rw [shiftedCyclotomicInt, poly_sum_coeff]
  have hterm : ∀ b : ℕ,
      (Polynomial.C ((p.choose (b + 1) : ℕ) : ℤ) * Polynomial.X ^ b).coeff s =
        if s = b then ((p.choose (b + 1) : ℕ) : ℤ) else 0 := fun b => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hs : s < p
  · rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro b _ hbs
      simp [hbs.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hs) hnot
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbs : s ≠ b := by
      have hbp : b < p := Finset.mem_range.mp hb
      omega
    simp [hbs]

private theorem shiftedCyclotomicInt_monic_and_deg {p : ℕ} (hp : 2 ≤ p) :
    (shiftedCyclotomicInt p).Monic ∧ (shiftedCyclotomicInt p).natDegree = p - 1 := by
  have hdeg_le : (shiftedCyclotomicInt p).natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rw [shiftedCyclotomicInt_coeff]
    have hNp : ¬ N < p := by omega
    simp [hNp]
  have htop : (shiftedCyclotomicInt p).coeff (p - 1) = 1 := by
    rw [shiftedCyclotomicInt_coeff]
    have hlt : p - 1 < p := by omega
    have h1 : p - 1 + 1 = p := by omega
    simp [hlt, h1]
  have hdeg : (shiftedCyclotomicInt p).natDegree = p - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [htop]
      exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private theorem coeff_zero_eq_zero_of_mul_eq_X_pow {R : Type*} [CommRing R] [IsDomain R]
    {P Q : Polynomial R} {n : ℕ} (hPQ : P * Q = Polynomial.X ^ n) (hQpos : 1 ≤ Q.natDegree)
    (hQlt : Q.natDegree < n) : P.coeff 0 = 0 := by
  classical
  by_contra hP0_ne
  have hQ_ex : ∃ t ≤ Q.natDegree, Q.coeff t ≠ 0 :=
    ⟨Q.natDegree, le_rfl, fun h => by
      have hq0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp h
      rw [hq0, Polynomial.natDegree_zero] at hQpos
      omega⟩
  let t := Nat.find hQ_ex
  have ht_spec := Nat.find_spec hQ_ex
  have ht_min : ∀ j < t, Q.coeff j = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min hQ_ex hj ⟨hj.le.trans ht_spec.left, hne⟩
  have hcoeff_t : (P * Q).coeff t = P.coeff 0 * Q.coeff t := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      have hlt : t - i < t := by
        have hle : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ht_min (t - i) hlt, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ t)) h0
  have hne_t : (P * Q).coeff t ≠ 0 := by
    rw [hcoeff_t]
    exact mul_ne_zero hP0_ne ht_spec.right
  rw [hPQ, Polynomial.coeff_X_pow] at hne_t
  have htn : t = n := by
    by_contra hne
    simp [hne] at hne_t
  omega

private theorem irreducible_shiftedCyclotomicRat {p : ℕ} (hp : p.Prime) :
    Irreducible ((shiftedCyclotomicInt p).map (Int.castRingHom ℚ)) := by
  have hp2_nat : 2 ≤ p := hp.two_le
  obtain ⟨hmon, hdeg⟩ := shiftedCyclotomicInt_monic_and_deg hp2_nat
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  refine irreducible_of_monic_no_nontrivial_factor hmon (by omega)
    fun A B hAB hlc hAdeg hBdeg hsum_deg => ?_
  rw [hdeg] at hsum_deg
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  -- Reduce `shiftedCyclotomicInt p` modulo `p` to `X ^ (p - 1)` (Eisenstein criterion at `p`).
  have hEp_mod : (shiftedCyclotomicInt p).map φ = Polynomial.X ^ (p - 1) := by
    ext s
    rw [Polynomial.coeff_map, shiftedCyclotomicInt_coeff, Polynomial.coeff_X_pow]
    by_cases hs : s = p - 1
    · subst hs
      have hlt : p - 1 < p := by omega
      have h1 : p - 1 + 1 = p := by omega
      simp [hlt, h1]
    · by_cases hslt : s < p
      · have hslt' : s + 1 < p := by omega
        obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero s) hslt'
        simp [φ, hslt, hs, hq]
      · simp [hslt, hs]
  let Abar : Polynomial (ZMod p) := A.map φ
  let Bbar : Polynomial (ZMod p) := B.map φ
  have hprod_bar : Abar * Bbar = Polynomial.X ^ (p - 1) := by
    dsimp only [Abar, Bbar]
    rw [← Polynomial.map_mul, ← hAB, hEp_mod]
  have hlc_mod : φ A.leadingCoeff * φ B.leadingCoeff = 1 := by
    rw [← map_mul, hlc, map_one]
  have hAbar_deg : Abar.natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ (left_ne_zero_of_mul_eq_one hlc_mod)
  have hBbar_deg : Bbar.natDegree = B.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ (right_ne_zero_of_mul_eq_one hlc_mod)
  -- Both factors must have constant term divisible by `p`, contradicting `coeff 0 = p`.
  have hAbar0 : Abar.coeff 0 = 0 :=
    coeff_zero_eq_zero_of_mul_eq_X_pow hprod_bar (hBbar_deg ▸ hBdeg) (by omega)
  have hBbar0 : Bbar.coeff 0 = 0 :=
    coeff_zero_eq_zero_of_mul_eq_X_pow (mul_comm Abar Bbar ▸ hprod_bar) (hAbar_deg ▸ hAdeg)
      (by omega)
  have hpA : (p : ℤ) ∣ A.coeff 0 := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom] at hAbar0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff 0) p).mp hAbar0
  have hpB : (p : ℤ) ∣ B.coeff 0 := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom] at hBbar0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B.coeff 0) p).mp hBbar0
  obtain ⟨cA, hcA⟩ := hpA
  obtain ⟨cB, hcB⟩ := hpB
  have hE0 : (shiftedCyclotomicInt p).coeff 0 = (p : ℤ) := by
    rw [shiftedCyclotomicInt_coeff]
    simp [hp.pos]
  have hprod0 : (shiftedCyclotomicInt p).coeff 0 = A.coeff 0 * B.coeff 0 := by
    rw [hAB, Polynomial.mul_coeff_zero]
  rw [hE0, hcA, hcB] at hprod0
  have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp2_nat
  have h1 : (p : ℤ) * (1 - (p : ℤ) * (cA * cB)) = 0 := by linear_combination hprod0
  have h2 : (p : ℤ) * (cA * cB) = 1 := by
    have hsub0 : 1 - (p : ℤ) * (cA * cB) = 0 := (mul_eq_zero.mp h1).resolve_left (by omega)
    omega
  rcases lt_trichotomy (cA * cB) 0 with hneg | hzero | hpos
  · nlinarith only [hp2, h2, hneg]
  · rw [hzero, mul_zero] at h2
    exact zero_ne_one h2
  · nlinarith only [hp2, h2, hpos]

/-- The `p`-th cyclotomic polynomial `∑ s < p, X ^ s` over `ℚ`. -/
@[expose] noncomputable def primeCyclotomicRat (p : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range p, Polynomial.X ^ s

private theorem mul_sub_one_primeCyclotomicRat (p : ℕ) :
    (Polynomial.X - 1) * primeCyclotomicRat p = Polynomial.X ^ p - 1 :=
  mul_geom_sum Polynomial.X p

private theorem primeCyclotomicRat_comp_one_add_X (p : ℕ) :
    (primeCyclotomicRat p).comp (1 + Polynomial.X) =
      (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) := by
  have hmul1 : Polynomial.X * (primeCyclotomicRat p).comp (1 + Polynomial.X) =
      (1 + Polynomial.X : Polynomial ℚ) ^ p - 1 := by
    have h := congrArg (fun P : Polynomial ℚ => P.comp (1 + Polynomial.X))
      (mul_sub_one_primeCyclotomicRat p)
    simpa only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.pow_comp, add_sub_cancel_left] using h
  have hmul2 : Polynomial.X * (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) =
      (1 + Polynomial.X : Polynomial ℚ) ^ p - 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (X_mul_shiftedCyclotomicInt p)
    simpa only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one] using h
  exact mul_left_cancel₀ Polynomial.X_ne_zero (hmul1.trans hmul2.symm)

/-- Irreducibility of `primeCyclotomicRat p = ∑ s < p, X ^ s` over `ℚ` for every prime `p`. -/
theorem irreducible_primeCyclotomicRat {p : ℕ} (hp : p.Prime) :
    Irreducible (primeCyclotomicRat p) := by
  have hirr_shift := irreducible_shiftedCyclotomicRat hp
  rw [← primeCyclotomicRat_comp_one_add_X p] at hirr_shift
  have hinv_comp : ∀ P : Polynomial ℚ, (P.comp (1 + Polynomial.X)).comp (Polynomial.X - 1) = P :=
    fun P => by
      rw [Polynomial.comp_assoc]
      have hid : (1 + Polynomial.X : Polynomial ℚ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
        ring
      rw [hid, Polynomial.comp_X]
  have hunit_of_comp : ∀ P : Polynomial ℚ, IsUnit (P.comp (1 + Polynomial.X)) → IsUnit P := by
    intro P hu
    have hdeg0 : (P.comp (1 + Polynomial.X)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    let c := (P.comp (1 + Polynomial.X)).coeff 0
    have hC : P.comp (1 + Polynomial.X) = Polynomial.C c :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : c ≠ 0 := by
      intro h0
      have h0p : P.comp (1 + Polynomial.X) = 0 := by rw [hC, h0, map_zero]
      exact not_isUnit_zero (h0p ▸ hu)
    have hPC : P = Polynomial.C c := by rw [← hinv_comp P, hC, Polynomial.C_comp]
    refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹, ?_⟩
    rw [hPC, ← Polynomial.C.map_mul, mul_inv_cancel₀ hc0, Polynomial.C.map_one]
  refine Irreducible.mk (fun hu => hirr_shift.not_isUnit ?_) fun A B hAB => ?_
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    let c := (primeCyclotomicRat p).coeff 0
    have hC : primeCyclotomicRat p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : c ≠ 0 := by
      intro h0
      have h0p : primeCyclotomicRat p = 0 := by rw [hC, h0, map_zero]
      exact not_isUnit_zero (h0p ▸ hu)
    rw [hC, Polynomial.C_comp]
    refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹, ?_⟩
    rw [← Polynomial.C.map_mul, mul_inv_cancel₀ hc0, Polynomial.C.map_one]
  · have hcomp_AB : (primeCyclotomicRat p).comp (1 + Polynomial.X) =
        A.comp (1 + Polynomial.X) * B.comp (1 + Polynomial.X) := by
      rw [hAB, Polynomial.mul_comp]
    rcases hirr_shift.isUnit_or_isUnit hcomp_AB with hAu | hBu
    · exact Or.inl (hunit_of_comp A hAu)
    · exact Or.inr (hunit_of_comp B hBu)

end CyclotomicIrreducibility

section CharZero

variable {K : Type*} [Field K] [CharZero K]

private theorem intCast_vandermonde_ne_zero_zmod {p k : ℕ} [Fact p.Prime]
    {f : Fin k → Fin p} (hf : Function.Injective f) :
    (Int.castRingHom (ZMod p))
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (((f b).val : ℤ) - ((f a).val : ℤ))) ≠ 0 := by
  intro h0
  rw [map_prod] at h0
  obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [map_prod] at ha
  obtain ⟨b, hb, hab⟩ := Finset.prod_eq_zero_iff.mp ha
  have hdvd : (p : ℤ) ∣ (((f b).val : ℤ) - ((f a).val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hab
  exact (Finset.mem_Ioi.mp hb).ne' (hf (fin_eq_of_dvd_sub hdvd))

/-- **Chebotarev's theorem** (Chebotarev, 1926; Frenkel, 2004; Tao, 2005; exact locators not
verified offline): over every characteristic-zero field `K`, `rootDFTMatrix K p ζ` is totally
regular for every prime `p` and primitive `p`-th root of unity `ζ`. -/
theorem isTotallyRegular_rootDFTMatrix_of_prime
    {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (rootDFTMatrix K p ζ).IsTotallyRegular := by
  intro k f g hf hg hdet
  let u : Fin k → ℕ := fun a => (f a).val
  let v : Fin k → ℕ := fun b => (g b).val
  let Mpoly : Matrix (Fin k) (Fin k) (Polynomial ℤ) :=
    Matrix.of fun a b : Fin k => (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b)
  -- Factor `X ^ (k.choose 2)` out of the shifted determinant polynomial `Mpoly.det`.
  obtain ⟨hvan, hlead⟩ := chebotarev_shifted_det_valuation u v
  obtain ⟨Q, hFQ⟩ := Polynomial.X_pow_dvd_iff.mpr hvan
  have hQ0 : Q.coeff 0 = Mpoly.det.coeff (k.choose 2) := by
    have hc := Polynomial.coeff_X_pow_mul Q (k.choose 2) 0
    rw [zero_add, ← hFQ] at hc
    exact hc.symm
  -- Evaluate at `τ = ζ - 1 ≠ 0` to show `τ` is a common root of `Q` and `shiftedCyclotomicInt p`.
  let τ : K := ζ - 1
  have hτ0 : τ ≠ 0 := hζ.sub_one_ne_zero hp.one_lt
  let evZ : Polynomial ℤ →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) τ
  have hevF : evZ Mpoly.det = ((rootDFTMatrix K p ζ).submatrix f g).det := by
    rw [evZ.map_det]
    congr 1
    ext a b
    simp [Mpoly, evZ, τ, u, v, Polynomial.eval₂_pow]
  have hQτ : evZ Q = 0 := by
    rw [hdet] at hevF
    change evZ (shiftedDFTDetPoly u v) = 0 at hevF
    rw [hFQ, map_mul, map_pow] at hevF
    have hX : evZ Polynomial.X = τ := Polynomial.eval₂_X (Int.castRingHom K) τ
    rw [hX] at hevF
    exact (mul_eq_zero.mp hevF).resolve_left (pow_ne_zero _ hτ0)
  have hEτ : evZ (shiftedCyclotomicInt p) = 0 := by
    have hmul := congrArg evZ (X_mul_shiftedCyclotomicInt p)
    rw [map_mul, map_sub, map_pow, map_add, map_one] at hmul
    have hX : evZ Polynomial.X = τ := Polynomial.eval₂_X (Int.castRingHom K) τ
    rw [hX] at hmul
    have h1τ : (1 : K) + τ = ζ := add_sub_cancel 1 ζ
    rw [h1τ, hζ.pow_eq_one, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hτ0
  -- By irreducibility of `shiftedCyclotomicInt p` over `ℚ` and monicity, it divides `Q` in `ℤ[X]`.
  let EQ : Polynomial ℚ := (shiftedCyclotomicInt p).map (Int.castRingHom ℚ)
  let QQ : Polynomial ℚ := Q.map (Int.castRingHom ℚ)
  have hirr : Irreducible EQ := irreducible_shiftedCyclotomicRat hp
  have hdvdQ : EQ ∣ QQ := by
    by_contra hndvd
    obtain ⟨S, T, hST⟩ := hirr.coprime_iff_not_dvd.mpr hndvd
    let evQ : Polynomial ℚ →+* K := Polynomial.eval₂RingHom (Rat.castHom K) τ
    have hcomp : evQ.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) = evZ := by
      apply Polynomial.ringHom_ext'
      · ext n
        simp [evQ, evZ]
      · simp [evQ, evZ]
    have hevEQ : evQ EQ = 0 := by
      have hc := RingHom.congr_fun hcomp (shiftedCyclotomicInt p)
      simpa only [RingHom.comp_apply, Polynomial.coe_mapRingHom, EQ, hEτ] using hc
    have hevQQ : evQ QQ = 0 := by
      have hc := RingHom.congr_fun hcomp Q
      simpa only [RingHom.comp_apply, Polynomial.coe_mapRingHom, QQ, hQτ] using hc
    have h1 := congrArg evQ hST
    rw [map_add, map_mul, map_mul, map_one, hevEQ, hevQQ, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  obtain ⟨hmon, _⟩ := shiftedCyclotomicInt_monic_and_deg hp.two_le
  have hmodQ : (Q %ₘ shiftedCyclotomicInt p).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic _ hmon]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map (Int.castRingHom ℚ))).mpr hdvdQ
  have hmodZ : Q %ₘ shiftedCyclotomicInt p = 0 := by
    ext s
    have hs := congrArg (fun P => P.coeff s) hmodQ
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hs
    exact Int.cast_injective hs
  obtain ⟨R, hQR⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hmodZ
  -- Thus `p` divides `Q.coeff 0`, contradicting non-vanishing of the Vandermonde products mod `p`.
  have hp_dvd : (p : ℤ) ∣ Mpoly.det.coeff (k.choose 2) := by
    rw [← hQ0, hQR, Polynomial.mul_coeff_zero, shiftedCyclotomicInt_coeff]
    simp only [hp.pos, ↓reduceIte, Nat.zero_add, Nat.choose_one_right]
    exact dvd_mul_right (p : ℤ) (R.coeff 0)
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hzero_mod : φ ((∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((u b : ℤ) - (u a : ℤ))) *
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((v b : ℤ) - (v a : ℤ)))) = 0 := by
    rw [← hlead, map_mul]
    obtain ⟨c, hc⟩ := hp_dvd
    have hc_mod : φ (Mpoly.det.coeff (k.choose 2)) = 0 := by
      rw [hc, map_mul]
      simp [φ]
    change _ * φ (Mpoly.det.coeff (k.choose 2)) = 0
    rw [hc_mod, mul_zero]
  rw [map_mul] at hzero_mod
  exact mul_ne_zero (intCast_vandermonde_ne_zero_zmod hf)
    (intCast_vandermonde_ne_zero_zmod hg) hzero_mod

/-- **Characteristic-zero total-regularity dichotomy for `rootDFTMatrix`:** for `1 ≤ n` and
`IsPrimitiveRoot ζ n` in `[Field K] [CharZero K]`, `rootDFTMatrix K n ζ` is totally regular if and
only if `n = 1 ∨ n.Prime`. -/
theorem isTotallyRegular_rootDFTMatrix_iff
    {n : ℕ} (hn : 1 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).IsTotallyRegular ↔ n = 1 ∨ n.Prime := by
  refine ⟨fun hreg => ?_, fun h => ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne1, hnprime⟩
    have hn2 : 2 ≤ n := by omega
    let a := n.minFac
    have ha_prime : a.Prime := Nat.minFac_prime hne1
    have ha_dvd : a ∣ n := Nat.minFac_dvd n
    let b := n / a
    have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
    have ha2 : 2 ≤ a := ha_prime.two_le
    have hb2 : 2 ≤ b := by
      rcases b with _ | _ | b'
      · omega
      · have han : a = n := by omega
        exact absurd (han ▸ ha_prime) hnprime
      · omega
    exact not_isTotallyRegular_rootDFTMatrix_of_mul ha2 hb2 (hab.symm ▸ hζ.pow_eq_one)
      (hab.symm ▸ hreg)
  · rcases h with rfl | hp
    · exact isTotallyRegular_rootDFTMatrix_one ζ
    · exact isTotallyRegular_rootDFTMatrix_of_prime hp hζ

end CharZero

end Matrix
