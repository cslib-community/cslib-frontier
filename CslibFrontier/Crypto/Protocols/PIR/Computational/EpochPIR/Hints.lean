/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Algebra.Negacyclic.Monomial
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EpochPIR Hints: Rotated Secrets and Bivariate Negacyclic Hint Products

Formalizes the key-rotation algebra and bivariate negacyclic hint-product layer of EpochPIR over
`Negacyclic (ZMod q) d` and `Negacyclic (ZMod Q) d'` using `RLWE.BFV.Basic`,
`RLWE.InspiRING.Pack`, and `Foundations.Algebra.Negacyclic.Monomial`:

1. **Rotated secrets & hint-product transpose** (`epochSecret`, `epochSecret_eq_rotMatrix_col`,
   `abs_epochSecret_le`, `epochSecret_mapPoly`, `sum_abs_epochSecret_eq`,
   `mul_rotMatrix_row_eq_negacyclicRev`, `mulVec_epochSecret_eq_negacyclicRev`):
   defines the `k`-th rotated epoch secret `X^k * s mod (X^d + 1)` and proves that
   `(A * rotMatrix s.coeffs) r k = (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`,
   reducing `d` rotated SimplePIR secrets to one rank-`1` Module-LWE instance.
2. **Bivariate negacyclic hint products & windowing** (`hintProduct`, `hintBivariatePoly`,
   `hintProduct_eq_bivariateNegacyclicMul`, `hintWindowProduct`,
   `sum_hintWindowProduct_eq_hintProduct`, `hintProductNoiseBound`,
   `hintProduct_phase_and_noise_le`):
   expresses all `d` hint products simultaneously as a single bivariate negacyclic product in
   `Negacyclic (Negacyclic (ZMod Q) d') d`, proves exact width-`w` windowed slicing (`w ∣ d`),
   and bounds BFV hint-product noise by `(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`.

## Scope and modeling boundaries

* **Deterministic key-rotation & hint-product algebra**: This module proves exact algebraic
  identities and worst-case `ℓ_∞` BFV phase/noise bounds for rotated secrets and bivariate hint
  products. Hint rounding, column selection, row selection, adaptive privacy, and end-to-end
  composition are outside this module's scope.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.epochSecret`: `k`-th rotated epoch secret
  `X^k * s mod (X^d + 1)`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintProduct`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintBivariatePoly`: bivariate negacyclic hint product.
* `Cslib.Crypto.Protocols.PIR.Computational.hintWindowProduct`: width-`w` windowed hint product.
* `Cslib.Crypto.Protocols.PIR.Computational.hintProductNoiseBound`: closed-form `ℓ_∞` BFV
  hint-product noise bound.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.mul_rotMatrix_row_eq_negacyclicRev`,
  `Cslib.Crypto.Protocols.PIR.Computational.mulVec_epochSecret_eq_negacyclicRev`: rotated-secret
  transpose identities linking `A * rotMatrix s.coeffs` and `A *ᵥ epochSecret s k` to
  `negacyclicRev s.coeffs`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintProduct_eq_bivariateNegacyclicMul`,
  `Cslib.Crypto.Protocols.PIR.Computational.sum_hintWindowProduct_eq_hintProduct`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintProduct_phase_and_noise_le`: bivariate hint
  product equivalence, windowed sum recovery, and BFV phase/noise bound.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], IEEE S&P 2018.
-/

public section

open scoped BigOperators Matrix

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING

/-! ## Section 1: Rotated Secrets and Hint-Product Transpose Identity -/

/-- The `k`-th rotated epoch secret `X^k * s mod (X^d + 1)` as a coefficient vector `Fin d → R`.
This is column `k` of `rotMatrix s.coeffs`. -/
@[expose] def epochSecret {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (k : Fin d) : Fin d → R :=
  (negacyclicMonomial k.val * s).coeffs

/-- Entry `i` of `epochSecret s k` equals `rotMatrix s.coeffs i k`. -/
theorem epochSecret_eq_rotMatrix_col {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (i k : Fin d) :
    epochSecret s k i = rotMatrix s.coeffs i k := by
  rw [epochSecret, mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · simp [coeffs_negacyclicMonomial, Nat.mod_eq_of_lt k.isLt, Nat.div_eq_of_lt k.isLt]
  · intro j _ hjk
    have hne : k.val % d ≠ j.val := by
      rw [Nat.mod_eq_of_lt k.isLt]
      exact fun h => hjk (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · exact fun hk => absurd (Finset.mem_univ k) hk

/-- Entrywise absolute value of `epochSecret s k` over `ℤ` is bounded by `‖s‖_∞`. -/
theorem abs_epochSecret_le {d B_s : ℕ} {s : Negacyclic ℤ d}
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s) (k i : Fin d) :
    |epochSecret s k i| ≤ B_s := by
  rw [epochSecret_eq_rotMatrix_col]
  exact abs_rotMatrix_le hs i k

/-- Reducing `epochSecret` along a ring homomorphism commutes with `mapPoly`. -/
theorem epochSecret_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (s : Negacyclic R d) (k i : Fin d) :
    f (epochSecret s k i) = epochSecret (mapPoly f s) k i := by
  simp only [epochSecret, ← mapPoly_negacyclicMonomial f k.val, ← map_mul, coeffs_mapPoly]

/-- Every column `k` of `rotMatrix s.coeffs` over `ℤ` is a signed permutation of `s.coeffs`,
so its `ℓ₁` norm equals `‖s‖₁ = ∑ i, |s.coeffs i|`. -/
theorem sum_abs_epochSecret_eq {d : ℕ} (s : Negacyclic ℤ d) (k : Fin d) :
    ∑ i : Fin d, |epochSecret s k i| = ∑ i : Fin d, |s.coeffs i| := by
  have hrow : ∑ i : Fin d, |epochSecret s k i| =
      ∑ i : Fin d, |rotMatrix (negacyclicRev s.coeffs).coeffs k i| :=
    Finset.sum_congr rfl fun i _ => by
      rw [epochSecret_eq_rotMatrix_col, rotMatrix_negacyclicRev_eq_transpose,
        Matrix.transpose_apply]
  rw [hrow, sum_abs_rotMatrix_apply, ← (negacyclicRevFinEquiv d).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffs_negacyclicRev_revFin]
  split_ifs <;> simp

/-- For any matrix `A : Matrix (Fin m) (Fin d) R`, row `r : Fin m`, and query column `k : Fin d`,
`(A * rotMatrix s.coeffs) r k = (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`. -/
theorem mul_rotMatrix_row_eq_negacyclicRev {R : Type*} [CommRing R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (s : Negacyclic R d) (r : Fin m) (k : Fin d) :
    (A * rotMatrix s.coeffs) r k =
      (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k := by
  rw [mul_comm (Negacyclic.ofCoeffs (A r)) (negacyclicRev s.coeffs), Negacyclic.coeffs_mul,
    negacyclicMul, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_negacyclicRev_eq_transpose, Matrix.transpose_apply, Negacyclic.coeffs_ofCoeffs,
    mul_comm]

/-- Matrix-vector product `A *ᵥ epochSecret s k` at row `r` equals `(A * rotMatrix s.coeffs) r k`
and hence `(Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`. -/
theorem mulVec_epochSecret_eq_negacyclicRev {R : Type*} [CommRing R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (s : Negacyclic R d) (r : Fin m) (k : Fin d) :
    (A *ᵥ epochSecret s k) r =
      (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k := by
  rw [← mul_rotMatrix_row_eq_negacyclicRev A s r k, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [epochSecret_eq_rotMatrix_col]

/-! ## Section 2: Bivariate Negacyclic Hint Products and Windowed Slicing -/

private def hintKernel {B d' d q_hint : ℕ} (hd : 0 < d)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) : Negacyclic ℤ d' :=
  (-1 : ℤ) ^ (t / d) •
    Negacyclic.ofCoeffs fun i : Fin d' => (H b i ⟨t % d, Nat.mod_lt t hd⟩).valMinAbs

private theorem coeffs_hintKernel {B d' d q_hint : ℕ} (hd : 0 < d)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    (hintKernel hd H b t).coeffs i =
      (-1 : ℤ) ^ (t / d) * (H b i ⟨t % d, Nat.mod_lt t hd⟩).valMinAbs := rfl

private theorem hintKernel_add_d {B d' d q_hint : ℕ} (hd : 0 < d)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) :
    hintKernel hd H b (t + d) = -hintKernel hd H b t := by
  ext i
  simp only [coeffs_hintKernel, Negacyclic.coeffs_neg, Pi.neg_apply,
    Nat.add_div_right t hd, Nat.add_mod_right, pow_succ]
  ring

private theorem abs_hintKernel_le {B d' d q_hint : ℕ} [NeZero q_hint] (hd : 0 < d)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    |(hintKernel hd H b t).coeffs i| ≤ (q_hint / 2 : ℕ) := by
  rw [coeffs_hintKernel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

/-- Bivariate-ready hint product `W_{b, k} := ∑ j : Fin d, hintKernel H b (j + k) * K j` over
`Ciphertext d' Q`. -/
def hintProduct {B d' d q_hint Q : ℕ} (K : Fin d → Ciphertext d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ j : Fin d, castPoly (hintKernel k.pos H b (j.val + k.val)) * (K j).mask
  body := ∑ j : Fin d, castPoly (hintKernel k.pos H b (j.val + k.val)) * (K j).body

/-- Packed hint polynomial `H_b ∈ Negacyclic (Negacyclic (ZMod Q) d') d` whose `t`-th outer
coefficient is `castPoly (Negacyclic.ofCoeffs fun i => (H b i t).valMinAbs)`. -/
def hintBivariatePoly {B d' d q_hint Q : ℕ}
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) :
    Negacyclic (Negacyclic (ZMod Q) d') d :=
  Negacyclic.ofCoeffs fun t : Fin d =>
    castPoly (Negacyclic.ofCoeffs fun i : Fin d' => (H b i t).valMinAbs)

private theorem hintKernel_of_lt {B d' d q_hint : ℕ} (hd : 0 < d)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : Fin d) :
    hintKernel hd H b t.val = Negacyclic.ofCoeffs fun i : Fin d' => (H b i t).valMinAbs := by
  ext i
  simp [coeffs_hintKernel, Nat.div_eq_of_lt t.isLt, Nat.mod_eq_of_lt t.isLt]

private theorem sum_negacyclicRev_mul_eq_hintKernel {B d' d q_hint Q : ℕ}
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (f : Fin d → Negacyclic (ZMod Q) d')
    (k : Fin d) :
    (hintBivariatePoly (Q := Q) H b * negacyclicRev f).coeffs k =
      ∑ j : Fin d, castPoly (q := Q) (hintKernel k.pos H b (j.val + k.val)) * f j := by
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct,
    ← (negacyclicRevFinEquiv d).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt := j.isLt
  have hk_lt := k.isLt
  simp only [hintBivariatePoly, rotMatrix, Matrix.of_apply, Negacyclic.coeffs_ofCoeffs,
    coeffs_negacyclicRev_revFin]
  by_cases hj0 : j.val = 0
  · have hle : (negacyclicRevFinEquiv d j).val ≤ k.val := by
      rw [negacyclicRevFinEquiv_val_zero hj0]
      omega
    rw [dite_eq_left hle, ← hintKernel_of_lt k.pos H b, ite_eq_left hj0]
    simp only [negacyclicRevFinEquiv_val_zero hj0, hj0, Nat.sub_zero, zero_add, mul_comm]
  · have hrv : (negacyclicRevFinEquiv d j).val = d - j.val :=
      negacyclicRevFinEquiv_val_ne_zero hj0
    rw [ite_eq_right hj0]
    by_cases hle : (negacyclicRevFinEquiv d j).val ≤ k.val
    · have hadd : j.val + k.val = (j.val + k.val - d) + d := by omega
      have hsub : k.val - (negacyclicRevFinEquiv d j).val = j.val + k.val - d := by omega
      rw [dite_eq_left hle, ← hintKernel_of_lt k.pos H b, hadd, hintKernel_add_d k.pos H b]
      simp only [hsub, map_neg, neg_mul, mul_neg, mul_comm]
    · have hsum : d + k.val - (negacyclicRevFinEquiv d j).val = j.val + k.val := by omega
      rw [dite_eq_right hle, ← hintKernel_of_lt k.pos H b]
      simp only [hsum, neg_mul, mul_neg, neg_neg, mul_comm]

/-- Bivariate negacyclic hint-product identity: for both RLWE ciphertext components,
`hintProduct K H b k` is the `k`-th coefficient of the single bivariate negacyclic product
`hintBivariatePoly H b * negacyclicRev (fun j => (K j).{mask, body})` in
`Negacyclic (Negacyclic (ZMod Q) d') d`. -/
theorem hintProduct_eq_bivariateNegacyclicMul {B d' d q_hint Q : ℕ}
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (k : Fin d) :
    (hintBivariatePoly (Q := Q) H b * negacyclicRev fun j => (K j).mask).coeffs k =
        (hintProduct K H b k).mask ∧
      (hintBivariatePoly (Q := Q) H b * negacyclicRev fun j => (K j).body).coeffs k =
        (hintProduct K H b k).body :=
  ⟨sum_negacyclicRev_mul_eq_hintKernel H b (fun j => (K j).mask) k,
    sum_negacyclicRev_mul_eq_hintKernel H b (fun j => (K j).body) k⟩

/-- Windowed hint-product sum over window `u : Fin (d / w)` of width `w`. -/
def hintWindowProduct {B d' d q_hint Q : ℕ} (w : ℕ)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ j : Fin d, if j.val / w = u.val then
    castPoly (hintKernel k.pos H b (j.val + k.val)) * (K j).mask else 0
  body := ∑ j : Fin d, if j.val / w = u.val then
    castPoly (hintKernel k.pos H b (j.val + k.val)) * (K j).body else 0

/-- Summing all `d / w` windowed slices recovers the full `hintProduct` componentwise when
`w ∣ d`. -/
theorem sum_hintWindowProduct_eq_hintProduct {B d' d q_hint Q : ℕ} {w : ℕ}
    (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    (∑ u : Fin (d / w), (hintWindowProduct w K H b u k).mask) = (hintProduct K H b k).mask ∧
      (∑ u : Fin (d / w), (hintWindowProduct w K H b u k).body) =
        (hintProduct K H b k).body := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero k.pos.ne' hdvd)
  have hsum : ∀ g : Fin d → Negacyclic (ZMod Q) d',
      (∑ u : Fin (d / w), ∑ j : Fin d, if j.val / w = u.val then g j else 0) =
        ∑ j : Fin d, g j := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.val / w < d / w :=
      (Nat.div_lt_iff_lt_mul hwpos).mpr (lt_of_lt_of_eq j.isLt (Nat.div_mul_cancel hdvd).symm)
    rw [Finset.sum_eq_single ⟨j.val / w, hj_lt⟩]
    · simp
    · intro u _ hu
      simp [show j.val / w ≠ u.val from fun h => hu (Fin.ext h.symm)]
    · exact fun hu => absurd (Finset.mem_univ _) hu
  exact ⟨hsum _, hsum _⟩

/-- Closed-form `ℓ_∞` noise bound for `hintProduct`:
`(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
@[expose] def hintProductNoiseBound (d d' q_hint Q B_s B_ϵ : ℕ) : ℕ :=
  (Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ

private theorem sum_hintKernel_mul_eq_dot_epochSecret {B d' d q_hint : ℕ}
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (s_int : Negacyclic ℤ d)
    (k : Fin d) (i : Fin d') :
    (∑ j : Fin d, (hintKernel k.pos H b (j.val + k.val)).coeffs i * s_int.coeffs j) =
      ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t := by
  let : NeZero d := ⟨k.pos.ne'⟩
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have hk := k.isLt
  change (hintKernel k.pos H b (j.val + k.val)).coeffs i * s_int.coeffs j =
    (H b i (j + k)).valMinAbs * epochSecret s_int k (j + k)
  have hjk : (⟨(j.val + k.val) % d, Nat.mod_lt _ k.pos⟩ : Fin d) = j + k :=
    Fin.ext (Fin.val_add j k).symm
  simp only [coeffs_hintKernel, hjk, epochSecret_eq_rotMatrix_col, rotMatrix, Matrix.of_apply,
    Fin.val_add]
  by_cases hlt : j.val + k.val < d
  · have hmod : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
    have hs_idx : (⟨(j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j := Fin.ext (by
      dsimp
      omega)
    rw [Nat.div_eq_of_lt hlt, pow_zero, one_mul, dite_eq_left (by omega), hs_idx, mul_comm]
  · have hsub_lt : j.val + k.val - d < d := by omega
    have hdiv : (j.val + k.val) / d = 1 := by
      have hdecomp : j.val + k.val = d * 1 + (j.val + k.val - d) := by omega
      rw [hdecomp, Nat.mul_add_div k.pos, Nat.div_eq_of_lt hsub_lt, add_zero]
    have hmod : (j.val + k.val) % d = j.val + k.val - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
    have hs_idx : (⟨d + (j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j := Fin.ext (by
      dsimp
      omega)
    rw [hdiv, pow_one, dite_eq_right (by omega), neg_one_mul, neg_mul, mul_neg, hs_idx, mul_comm]

private theorem hintProduct_wrapQuot_bound {B d' d q_hint B_s : ℕ} [NeZero q_hint]
    (s_int : Negacyclic ℤ d) (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) (i : Fin d') :
    let msg_i : ZMod q_hint := H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
    let M_int : ℤ := ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
    (q_hint : ℤ) ∣ M_int - (msg_i.val : ℤ) ∧
      |(M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)| ≤ (d * B_s : ℕ) := by
  dsimp only
  set msg_i : ZMod q_hint := H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
  set M_int : ℤ := ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
  have hM_dvd : (q_hint : ℤ) ∣ M_int - (msg_i.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      sub_eq_zero]
    simp only [M_int, msg_i, dotProduct, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
    exact Finset.sum_congr rfl fun t _ =>
      congrArg (H b i t * ·) (epochSecret_mapPoly (Int.castRingHom (ZMod q_hint)) s_int k t)
  refine ⟨hM_dvd, ?_⟩
  have hM_bd : |M_int| ≤ ((d * B_s : ℕ) : ℤ) * (q_hint : ℤ) := by
    have hsum : |M_int| ≤ (d * (q_hint / 2) * B_s : ℕ) :=
      calc |M_int|
          ≤ ∑ t : Fin d, |(H b i t).valMinAbs * epochSecret s_int k t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin d, ((q_hint / 2 : ℕ) : ℤ) * (B_s : ℤ) :=
            Finset.sum_le_sum fun t _ => by
              rw [abs_mul, ← Int.natCast_natAbs]
              exact mul_le_mul (Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _))
                (abs_epochSecret_le hs k t) (abs_nonneg _) (by positivity)
        _ = (d * (q_hint / 2) * B_s : ℕ) := by
            simp [Finset.sum_const]
            ring
    exact hsum.trans (Int.ofNat_le.mpr (by
      calc d * (q_hint / 2) * B_s ≤ d * q_hint * B_s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
        _ = d * B_s * q_hint := by ring))
  have hqK : (q_hint : ℤ) * |(M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)| =
      |M_int - (msg_i.val : ℤ)| := by
    conv_rhs => rw [← Int.mul_ediv_cancel' hM_dvd]
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr (NeZero.pos q_hint))]
  have hlt_nat : q_hint * ((M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)).natAbs <
      q_hint * (d * B_s + 1) := Int.ofNat_lt.mp (by
    have htri := abs_sub M_int (msg_i.val : ℤ)
    rw [abs_of_nonneg (Int.natCast_nonneg _)] at htri
    have hq_lt : (msg_i.val : ℤ) < q_hint := Int.ofNat_lt.mpr (ZMod.val_lt _)
    rw [Nat.cast_mul, Int.natCast_natAbs, hqK]
    push_cast at hM_bd ⊢
    linarith)
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt_nat))

/-- Hint-product correctness and `ℓ_∞` noise bound: evaluating `hintProduct K H b k` on expanded
BFV key ciphertexts `K` encrypting `s_int` (with `‖s_int‖_∞ ≤ B_s` and `‖ϵ_j‖_∞ ≤ B_ϵ`) produces a
BFV ciphertext encrypting `i ↦ (H b i) ⬝ᵥ epochSecret (castPoly s_int) k` with noise bounded in
`ℓ_∞` by `(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
theorem hintProduct_phase_and_noise_le {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint]
    (z : Negacyclic (ZMod Q) d') (s_int : Negacyclic ℤ d)
    (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (K : Fin d → Ciphertext d' Q) (ϵ : Fin d → Negacyclic ℤ d')
    (hK : ∀ j : Fin d,
      (K j).phase z =
        (BFV.delta Q q_hint : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
          castPoly (ϵ j))
    (hϵ : ∀ (j : Fin d) (i : Fin d'), |(ϵ j).coeffs i| ≤ B_ϵ)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    let s_mod : Negacyclic (ZMod q_hint) d := castPoly (q := q_hint) s_int
    let msg : Negacyclic (ZMod q_hint) d' :=
      Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret s_mod k
    ∃ ϵ_W : Negacyclic ℤ d',
      (hintProduct K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) • castPoly (q := Q) (BFV.plainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ hintProductNoiseBound d d' q_hint Q B_s B_ϵ := by
  dsimp only
  let msg : Negacyclic (ZMod q_hint) d' :=
    Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
  let M_int : Fin d' → ℤ := fun i => ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
  let K_wrap : Fin d' → ℤ := fun i => (M_int i - ((msg.coeffs i).val : ℤ)) / (q_hint : ℤ)
  let e_wrap : Negacyclic ℤ d' := Negacyclic.ofCoeffs fun i => -((Q % q_hint : ℕ) : ℤ) * K_wrap i
  let e_noise : Negacyclic ℤ d' := ∑ j : Fin d, hintKernel k.pos H b (j.val + k.val) * ϵ j
  refine ⟨e_wrap + e_noise, ?_, fun i => ?_⟩
  · have hphase : (hintProduct K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) •
          (∑ j : Fin d, (s_int.coeffs j : ZMod Q) •
            castPoly (q := Q) (hintKernel k.pos H b (j.val + k.val))) +
          castPoly (q := Q) e_noise := by
      have hterm : (hintProduct K H b k).phase z = ∑ j : Fin d,
          castPoly (q := Q) (hintKernel k.pos H b (j.val + k.val)) * (K j).phase z := by
        simp only [hintProduct, Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hterm]
      simp only [hK, mul_add, Finset.sum_add_distrib, e_noise, map_sum, map_mul,
        Finset.smul_sum, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rw [hphase, map_add, ← add_assoc]
    congr 1
    ext i
    have hM_eq : M_int i = ((msg.coeffs i).val : ℤ) + (q_hint : ℤ) * K_wrap i := by
      have h := Int.mul_ediv_cancel' (hintProduct_wrapQuot_bound s_int hs H b k i).1
      dsimp only [K_wrap, M_int, msg] at h ⊢
      linarith
    have hsum_cast : (∑ j : Fin d, (s_int.coeffs j : ZMod Q) *
        ((hintKernel k.pos H b (j.val + k.val)).coeffs i : ZMod Q)) = (M_int i : ZMod Q) := by
      dsimp only [M_int]
      rw [← sum_hintKernel_mul_eq_dot_epochSecret H b s_int k i, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Int.cast_mul, mul_comm]
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      Negacyclic.coeffs_sum, Finset.sum_apply, coeffs_mapPoly, Int.coe_castRingHom, smul_eq_mul,
      e_wrap]
    rw [hsum_cast, hM_eq]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_add, ← mul_assoc,
      BFV.delta_mul_mod_eq_neg_rem Q q_hint, BFV.coeffs_plainLift]
    ring
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hw_bd : |e_wrap.coeffs i| ≤ ((Q % q_hint) * d * B_s : ℕ) := by
      simp only [e_wrap, neg_mul, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa only [Nat.cast_mul, mul_assoc] using mul_le_mul_of_nonneg_left
        (hintProduct_wrapQuot_bound s_int hs H b k i).2 (Int.natCast_nonneg (Q % q_hint))
    have hn_bd : |e_noise.coeffs i| ≤ (d * d' * (q_hint / 2) * B_ϵ : ℕ) :=
      calc |e_noise.coeffs i|
          ≤ ∑ j : Fin d, |(hintKernel k.pos H b (j.val + k.val) * ϵ j).coeffs i| := by
            simp only [e_noise, Negacyclic.coeffs_sum, Finset.sum_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, ((d' * (q_hint / 2) * B_ϵ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun j _ => by
              rw [Negacyclic.coeffs_mul]
              exact abs_negacyclicMul_le (abs_hintKernel_le k.pos H b (j.val + k.val)) (hϵ j) i
        _ = (d * d' * (q_hint / 2) * B_ϵ : ℕ) := by simp [Finset.sum_const, mul_assoc]
    simpa only [hintProductNoiseBound, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add hw_bd hn_bd)

/-- Concrete non-vacuity witness (`d = 2, d' = 2, q_hint = 16, Q = 257`) exercising
`hintProduct_phase_and_noise_le` with a signed negacyclic-wraparound secret `s_int = 1 - X`,
nonzero RLWE secret `z = 1 + 2X`, and nonzero masks. -/
private example :
    let s_int : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let z : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![1, 2]
    let mask : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![3, 5], Negacyclic.ofCoeffs ![7, 11]]
    let H : Fin 1 → Fin 2 → Fin 2 → ZMod 16 :=
      fun _ i j => ((3 * i.val + 5 * j.val + 1 : ℕ) : ZMod 16)
    let K : Fin 2 → Ciphertext 2 257 := fun j =>
      ⟨mask j, mask j * z + (BFV.delta 257 16 : ZMod 257) •
        algebraMap (ZMod 257) (Negacyclic (ZMod 257) 2) (s_int.coeffs j : ZMod 257) +
        castPoly (Negacyclic.ofCoeffs ![1, -1])⟩
    ∃ ϵ_W : Negacyclic ℤ 2,
      (hintProduct K H 0 1).phase z =
        (BFV.delta 257 16 : ZMod 257) • castPoly (q := 257) (BFV.plainLift (Negacyclic.ofCoeffs
          fun i : Fin 2 => H 0 i ⬝ᵥ epochSecret (castPoly (q := 16) s_int) 1)) +
          castPoly ϵ_W ∧
      ∀ i : Fin 2, |ϵ_W.coeffs i| ≤ hintProductNoiseBound 2 2 16 257 1 1 :=
  hintProduct_phase_and_noise_le (B_s := 1) (B_ϵ := 1)
    (Negacyclic.ofCoeffs ![1, 2]) (Negacyclic.ofCoeffs ![1, -1])
    (fun j => by fin_cases j <;> decide) _ (fun _ => Negacyclic.ofCoeffs ![1, -1])
    (fun j => by
      simp only [Ciphertext.phase]
      ring)
    (fun _ i => by fin_cases i <;> decide) _ 0 1

end Cslib.Crypto.Protocols.PIR.Computational
