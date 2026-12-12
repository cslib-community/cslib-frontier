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
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EpochPIR Hints: Rotated Secrets and Bivariate Negacyclic Hint Products

Formalizes the key-rotation algebra and bivariate negacyclic hint-product layer of EpochPIR over
`Negacyclic (ZMod q) d` and `Negacyclic (ZMod Q) d'` using `RLWE.BFV.Basic` and
`RLWE.InspiRING.Pack`:

1. **Rotated secrets & hint-product transpose** (`epochSecret`, `epochSecret_eq_rotMatrix_col`,
   `abs_epochSecret_le`, `epochSecret_mapPoly`, `rotMatrix_negacyclicRev_eq_transpose`,
   `sum_abs_epochSecret_eq`, `mul_rotMatrix_row_eq_negacyclicRev`,
   `mulVec_epochSecret_eq_negacyclicRev`):
   defines the `k`-th rotated epoch secret `X^k * s mod (X^d + 1)` and proves that
   `(A * rotMatrix s.coeffs) r k = (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`,
   reducing `d` rotated SimplePIR secrets to one rank-`1` Module-LWE instance.
2. **Bivariate negacyclic hint products & windowing** (`hintKernel`, `hintProduct`,
   `hintBivariatePoly`, `hintProduct_eq_bivariateNegacyclicMul`, `hintWindowSlice`,
   `hintWindowProduct`, `hintWindowSliceSum`, `hintWindowProduct_eq_sliceSum`,
   `hintWindowProduct_eq_bivariate_slice`, `sum_hintWindowProduct_eq_hintProduct`,
   `hintProduct_phase_and_noise_le`, `hintProduct_phase_and_noise_le_of_mod_one`):
   expresses all `d` hint products simultaneously as a single bivariate negacyclic product in
   `Negacyclic (Negacyclic (ZMod Q) d') d`, proves exact width-`w` windowed slicing (`w ∣ d`),
   and bounds BFV hint-product noise by `(Q % q') * d * B_s + d * d' * (q' / 2) * B_ϵ`.

## Scope and modeling boundaries

* **Deterministic key-rotation & hint-product algebra**: This module proves exact algebraic
  identities and worst-case `ℓ_∞` BFV phase/noise bounds for rotated secrets and bivariate hint
  products; hint rounding, column selection `Col`, `RowSelector`/`cmuxRowSelector`, adaptive
  privacy, and 3-hybrid composition are formalized in `EpochPIR.Core` and `EpochPIR.Security`.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.negacyclicRevFinEquiv`: canonical involution
  `i ↦ (if i = 0 then 0 else d - i)` on `Fin d`.
* `Cslib.Crypto.Protocols.PIR.Computational.epochSecret`: `k`-th rotated epoch secret
  `X^k * s mod (X^d + 1)`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintKernel`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintProduct`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintBivariatePoly`: bivariate negacyclic hint product.
* `Cslib.Crypto.Protocols.PIR.Computational.hintWindowSlice`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintWindowProduct`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintWindowSliceSum`: width-`w` windowed slicing.
* `Cslib.Crypto.Protocols.PIR.Computational.hintProductNoiseBound`: closed-form `ℓ_∞` BFV
  hint-product noise bound.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.mul_rotMatrix_row_eq_negacyclicRev`: rotated-secret
  transpose identity linking `A * rotMatrix s.coeffs` to `negacyclicRev s.coeffs`.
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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING

/-! ### Shared Negacyclic Reversal & BFV Scaling Helpers -/

/-- Canonical index involution `i ↦ (if i = 0 then 0 else d - i)` on `Fin d` (`d ≠ 0`). -/
@[expose] def negacyclicRevFinEquiv (d : ℕ) (hd : d ≠ 0) : Fin d ≃ Fin d where
  toFun i :=
    if h : i.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  invFun i :=
    if h : i.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  left_inv i := by
    ext
    dsimp only
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : d - i.val ≠ 0 := by omega
      simp [h0, h1]
      omega
  right_inv i := by
    ext
    dsimp only
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : d - i.val ≠ 0 := by omega
      simp [h0, h1]
      omega

/-- At index `0`, `negacyclicRevFinEquiv` fixes `0`. -/
@[simp] theorem negacyclicRevFinEquiv_val_zero (d : ℕ) (hd : d ≠ 0) {i : Fin d}
    (h0 : i.val = 0) : negacyclicRevFinEquiv d hd i = i := by
  ext
  simp [negacyclicRevFinEquiv, h0]

/-- At nonzero index `i`, `(negacyclicRevFinEquiv d hd i).val = d - i.val`. -/
theorem negacyclicRevFinEquiv_val_ne_zero (d : ℕ) (hd : d ≠ 0) {i : Fin d} (h0 : i.val ≠ 0) :
    (negacyclicRevFinEquiv d hd i).val = d - i.val := by
  simp [negacyclicRevFinEquiv, h0]

/-- Reversal of `negacyclicRevFinEquiv d hd i` in `coeffs_negacyclicRev`. -/
theorem coeffs_negacyclicRev_revFin {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0) (a : Fin d → R)
    (i : Fin d) :
    (negacyclicRev a).coeffs (negacyclicRevFinEquiv d hd i) =
      if i.val = 0 then a i else -a i := by
  by_cases h0 : i.val = 0
  · rw [negacyclicRevFinEquiv_val_zero d hd h0, coeffs_negacyclicRev, dite_eq_left h0,
      ite_eq_left h0]
  · have hne : (negacyclicRevFinEquiv d hd i).val ≠ 0 := by
      rw [negacyclicRevFinEquiv_val_ne_zero d hd h0]
      omega
    have hidx : (⟨d - (negacyclicRevFinEquiv d hd i).val, by omega⟩ : Fin d) = i := by
      ext
      simp only [negacyclicRevFinEquiv_val_ne_zero d hd h0]
      omega
    rw [coeffs_negacyclicRev, dite_eq_right hne, hidx, ite_eq_right h0]

/-- Modulo `Q`, `BFV.delta Q q * q = -(Q % q)`. -/
theorem delta_mul_mod_eq_neg_rem (Q q : ℕ) :
    (BFV.delta Q q : ZMod Q) * (q : ZMod Q) = -((Q % q : ℕ) : ZMod Q) := by
  have hQ0 : ((q * BFV.delta Q q + Q % q : ℕ) : ZMod Q) = 0 := by
    rw [BFV.delta, Nat.div_add_mod Q q, ZMod.natCast_self]
  push_cast at hQ0
  exact eq_neg_of_add_eq_zero_left (by linear_combination hQ0)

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

/-- `rotMatrix (negacyclicRev a).coeffs` is the matrix transpose `(rotMatrix a)ᵀ` for any
coefficient ring `R`. -/
theorem rotMatrix_negacyclicRev_eq_transpose {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    rotMatrix (negacyclicRev a).coeffs = (rotMatrix a)ᵀ := by
  ext k j
  simp only [Matrix.transpose_apply, rotMatrix, Matrix.of_apply, coeffs_negacyclicRev]
  by_cases hjk : j.val ≤ k.val
  · rw [dite_eq_left hjk]
    by_cases hkj : k.val ≤ j.val
    · have hjk_eq : j.val = k.val := le_antisymm hjk hkj
      have h0 : k.val - j.val = 0 := by omega
      rw [dite_eq_left h0, dite_eq_left hkj]
      refine congrArg a (Fin.ext ?_)
      dsimp
      omega
    · have hne0 : k.val - j.val ≠ 0 := by omega
      rw [dite_eq_right hne0, dite_eq_right hkj]
      refine congrArg (fun x => -a x) (Fin.ext ?_)
      dsimp
      omega
  · have hkj : k.val ≤ j.val := by omega
    have hne0 : d + k.val - j.val ≠ 0 := by omega
    rw [dite_eq_right hjk, dite_eq_right hne0, dite_eq_left hkj, neg_neg]
    refine congrArg a (Fin.ext ?_)
    dsimp
    omega

/-- Every column `k` of `rotMatrix s.coeffs` over `ℤ` is a signed permutation of `s.coeffs`,
so its `ℓ₁` norm equals `‖s‖₁ = ∑ i, |s.coeffs i|`. -/
theorem sum_abs_epochSecret_eq {d : ℕ} (s : Negacyclic ℤ d) (k : Fin d) :
    ∑ i : Fin d, |epochSecret s k i| = ∑ i : Fin d, |s.coeffs i| := by
  have hd : d ≠ 0 := k.pos.ne'
  have hrow : ∑ i : Fin d, |epochSecret s k i| =
      ∑ i : Fin d, |rotMatrix (negacyclicRev s.coeffs).coeffs k i| :=
    Finset.sum_congr rfl fun i _ => by
      rw [epochSecret_eq_rotMatrix_col, rotMatrix_negacyclicRev_eq_transpose,
        Matrix.transpose_apply]
  rw [hrow, sum_abs_rotMatrix_apply, ← (negacyclicRevFinEquiv d hd).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffs_negacyclicRev_revFin hd]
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

/-- Extended negacyclic hint kernel `hintKernel hd H b t : Negacyclic ℤ d'` for block `b : Fin B`:
takes centered lifts `(H b i (t % d)).valMinAbs` negated by `(-1) ^ (t / d)`. -/
@[expose] def hintKernel {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) : Negacyclic ℤ d' :=
  (-1 : ℤ) ^ (t / d) •
    Negacyclic.ofCoeffs fun i : Fin d' =>
      (H b i ⟨t % d, Nat.mod_lt t (Nat.pos_of_ne_zero hd)⟩).valMinAbs

@[simp] theorem coeffs_hintKernel {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    (hintKernel hd H b t).coeffs i =
      (-1 : ℤ) ^ (t / d) * (H b i ⟨t % d, Nat.mod_lt t (Nat.pos_of_ne_zero hd)⟩).valMinAbs := rfl

/-- Shifting `t` by `d` negates `hintKernel hd H b t`:
`hintKernel hd H b (t + d) = -hintKernel hd H b t`. -/
theorem hintKernel_add_d {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) :
    hintKernel hd H b (t + d) = -hintKernel hd H b t := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  ext i
  simp only [coeffs_hintKernel, Negacyclic.coeffs_neg, Pi.neg_apply,
    Nat.add_div_right t hd_pos, Nat.add_mod_right, pow_succ]
  ring

/-- Every coefficient of `hintKernel hd H b t` has absolute value at most `q_hint / 2`. -/
theorem abs_hintKernel_le {B d' d q_hint : ℕ} [NeZero q_hint] (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    |(hintKernel hd H b t).coeffs i| ≤ (q_hint / 2 : ℕ) := by
  rw [coeffs_hintKernel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

/-- Bivariate-ready hint product `W_{b, k} := ∑ j : Fin d, hintKernel H b (j + k) * K j` over
`Ciphertext d' Q`. -/
@[expose] def hintProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (K : Fin d → Ciphertext d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ j : Fin d, castPoly (hintKernel hd H b (j.val + k.val)) * (K j).mask
  body := ∑ j : Fin d, castPoly (hintKernel hd H b (j.val + k.val)) * (K j).body

/-- Packed hint polynomial `H_b ∈ Negacyclic (Negacyclic (ZMod Q) d') d` whose `t`-th outer
coefficient is `castPoly (hintKernel hd H b t.val)`. -/
@[expose] def hintBivariatePoly {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) :
    Negacyclic (Negacyclic (ZMod Q) d') d :=
  Negacyclic.ofCoeffs fun t : Fin d => castPoly (hintKernel hd H b t.val)

private theorem sum_negacyclicRev_mul_eq_hintKernel {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (f : Fin d → Negacyclic (ZMod Q) d')
    (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b * negacyclicRev f).coeffs k =
      ∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * f j := by
  let revIdx := negacyclicRevFinEquiv d hd
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, ← revIdx.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt := j.isLt
  have hk_lt := k.isLt
  have hrev_c := coeffs_negacyclicRev_revFin hd f j
  simp only [hintBivariatePoly, rotMatrix, Matrix.of_apply, Negacyclic.coeffs_ofCoeffs]
  rw [hrev_c]
  by_cases hj0 : j.val = 0
  · have hle : (revIdx j).val ≤ k.val := by
      change (negacyclicRevFinEquiv d hd j).val ≤ k.val
      rw [negacyclicRevFinEquiv_val_zero d hd hj0]
      omega
    change (if h : (negacyclicRevFinEquiv d hd j).val ≤ k.val then _ else _) * _ = _
    rw [dite_eq_left hle, negacyclicRevFinEquiv_val_zero d hd hj0, ite_eq_left hj0]
    simp only [hj0, Nat.sub_zero, zero_add, mul_comm]
  · have hrv : (negacyclicRevFinEquiv d hd j).val = d - j.val :=
      negacyclicRevFinEquiv_val_ne_zero d hd hj0
    rw [ite_eq_right hj0]
    change (if h : (negacyclicRevFinEquiv d hd j).val ≤ k.val then _ else _) * _ = _
    by_cases hle : (negacyclicRevFinEquiv d hd j).val ≤ k.val
    · have hadd_eq : j.val + k.val = (j.val + k.val - d) + d := by omega
      have hsub_eq : k.val - (negacyclicRevFinEquiv d hd j).val = j.val + k.val - d := by omega
      rw [dite_eq_left hle, hadd_eq, hintKernel_add_d hd H b, hsub_eq, map_neg, neg_mul, mul_neg,
        mul_comm]
    · have hsum_eq : d + k.val - (negacyclicRevFinEquiv d hd j).val = j.val + k.val := by omega
      rw [dite_eq_right hle, hsum_eq, neg_mul, mul_neg, neg_neg, mul_comm]

/-- Bivariate negacyclic hint-product identity: for both RLWE ciphertext components,
`hintProduct hd K H b k` is the `k`-th coefficient of the single bivariate negacyclic product
`hintBivariatePoly hd H b * negacyclicRev (fun j => (K j).{mask, body})` in
`Negacyclic (Negacyclic (ZMod Q) d') d`. -/
theorem hintProduct_eq_bivariateNegacyclicMul {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b * negacyclicRev fun j => (K j).mask).coeffs k =
        (hintProduct hd K H b k).mask ∧
      (hintBivariatePoly (Q := Q) hd H b * negacyclicRev fun j => (K j).body).coeffs k =
        (hintProduct hd K H b k).body :=
  ⟨sum_negacyclicRev_mul_eq_hintKernel hd H b (fun j => (K j).mask) k,
    sum_negacyclicRev_mul_eq_hintKernel hd H b (fun j => (K j).body) k⟩

/-- Windowed slice of a `d`-tuple `x : Fin d → α` restricted to window `u : Fin (d / w)` of
width `w` (`w ∣ d`). -/
@[expose] def hintWindowSlice {α : Type*} [Zero α] {d : ℕ} (w : ℕ)
    (x : Fin d → α) (u : Fin (d / w)) : Fin d → α :=
  fun j => if j.val / w = u.val then x j else 0

/-- Windowed hint-product sum over window `u : Fin (d / w)` of width `w`. -/
@[expose] def hintWindowProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (w : ℕ)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ j : Fin d, if j.val / w = u.val then
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).mask else 0
  body := ∑ j : Fin d, if j.val / w = u.val then
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).body else 0

/-- Direct `w`-term slice formula for `hintWindowProduct` when `w ∣ d`. -/
@[expose] def hintWindowSliceSum {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ}
    (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ l : Fin w,
    let j : Fin d := ⟨u.val * w + l.val, by
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      have hl := l.isLt
      omega⟩
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).mask
  body := ∑ l : Fin w,
    let j : Fin d := ⟨u.val * w + l.val, by
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      have hl := l.isLt
      omega⟩
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).body

private theorem sum_filter_eq_slice {R : Type*} [AddCommMonoid R] {d w : ℕ} (hw : 0 < w)
    (hdvd : w ∣ d) (u : Fin (d / w)) (g : Fin d → R) :
    (∑ j : Fin d, if j.val / w = u.val then g j else 0) =
      ∑ l : Fin w, g ⟨u.val * w + l.val, by
        have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
        rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
        have hl := l.isLt
        omega⟩ := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun l _ => ⟨u.val * w + l.val, by
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      have hl := l.isLt
      omega⟩) ?_ ?_ ?_ ?_).symm
  · intro l _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm u.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt l.isLt, add_zero]
  · intro l₁ _ l₂ _ h
    ext
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val % w, Nat.mod_lt _ hw⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [← hj, Nat.div_add_mod']
  · exact fun _ _ => rfl

/-- `hintWindowProduct` agrees with the `w`-term sum `hintWindowSliceSum` whenever `w ∣ d`. -/
theorem hintWindowProduct_eq_sliceSum {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ} (hw : w ≠ 0)
    (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) :
    hintWindowProduct hd w K H b u k = hintWindowSliceSum hd hdvd K H b u k := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  rw [hintWindowProduct, hintWindowSliceSum]
  exact Ciphertext.ext (sum_filter_eq_slice hwpos hdvd u _)
    (sum_filter_eq_slice hwpos hdvd u _)

/-- Each `w`-window product matches the bivariate negacyclic product with
`hintWindowSlice w K u`. -/
theorem hintWindowProduct_eq_bivariate_slice {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (w : ℕ)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b *
        negacyclicRev (hintWindowSlice w (fun j => (K j).mask) u)).coeffs k =
        (hintWindowProduct hd w K H b u k).mask ∧
      (hintBivariatePoly (Q := Q) hd H b *
        negacyclicRev (hintWindowSlice w (fun j => (K j).body) u)).coeffs k =
        (hintWindowProduct hd w K H b u k).body := by
  rw [sum_negacyclicRev_mul_eq_hintKernel hd H b (hintWindowSlice w (fun j => (K j).mask) u) k,
    sum_negacyclicRev_mul_eq_hintKernel hd H b (hintWindowSlice w (fun j => (K j).body) u) k]
  constructor <;>
  · simp only [hintWindowProduct, hintWindowSlice]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- Summing all `d / w` windowed slices recovers the full `hintProduct` componentwise. -/
theorem sum_hintWindowProduct_eq_hintProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ}
    (hw : w ≠ 0) (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    (∑ u : Fin (d / w), (hintWindowProduct hd w K H b u k).mask) = (hintProduct hd K H b k).mask ∧
      (∑ u : Fin (d / w), (hintWindowProduct hd w K H b u k).body) =
        (hintProduct hd K H b k).body := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  have hsum : ∀ g : Fin d → Negacyclic (ZMod Q) d',
      (∑ u : Fin (d / w), ∑ j : Fin d, if j.val / w = u.val then g j else 0) =
        ∑ j : Fin d, g j := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.val / w < d / w := by
      rw [Nat.div_lt_iff_lt_mul hwpos]
      exact lt_of_lt_of_eq j.isLt (Nat.div_mul_cancel hdvd).symm
    rw [Finset.sum_eq_single ⟨j.val / w, hj_lt⟩]
    · simp
    · intro u _ hu
      simp [show j.val / w ≠ u.val from fun h => hu (Fin.ext h.symm)]
    · exact fun hu => absurd (Finset.mem_univ _) hu
  have hlt : (∑ u : Fin (d / w), (hintWindowProduct hd w K H b u k).mask) =
      (hintProduct hd K H b k).mask := hsum _
  exact ⟨hlt, hsum _⟩

/-- Closed-form `ℓ_∞` noise bound for `hintProduct`:
`(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
@[expose] def hintProductNoiseBound (d d' q_hint Q B_s B_ϵ : ℕ) : ℕ :=
  (Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ

/-- Index bijection shifting `j : Fin d` to `(j + k) % d`, used to relate `hintKernel` sums to
`epochSecret` dot products. -/
@[expose] def shiftFinEquiv {d : ℕ} (k : Fin d) : Fin d ≃ Fin d where
  toFun j := ⟨(j.val + k.val) % d, Nat.mod_lt _ k.pos⟩
  invFun t :=
    if h : k.val ≤ t.val then ⟨t.val - k.val, by omega⟩
    else ⟨d + t.val - k.val, by
      have ht := t.isLt
      omega⟩
  left_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    have hk := k.isLt
    by_cases hlt : j.val + k.val < d
    · have hm : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
      rw [dite_eq_left (by omega)]
      dsimp
      omega
    · have hm : (j.val + k.val) % d = j.val + k.val - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by omega)]
      dsimp
      omega
  right_inv t := by
    ext
    dsimp only
    have ht := t.isLt
    split_ifs with hle
    · dsimp
      rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt ht]
    · dsimp
      have hsum : d + t.val - k.val + k.val = d + t.val := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- Re-indexes the integer inner product of `hintKernel hd H b (j + k)` with `s_int` into the
rotated-secret inner product against `(H b i t).valMinAbs`. -/
theorem sum_hintKernel_mul_eq_dot_epochSecret {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (s_int : Negacyclic ℤ d)
    (k : Fin d) (i : Fin d') :
    (∑ j : Fin d, (hintKernel hd H b (j.val + k.val)).coeffs i * s_int.coeffs j) =
      ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  conv_rhs => rw [← (shiftFinEquiv k).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have hk := k.isLt
  simp only [shiftFinEquiv, Equiv.coe_fn_mk, coeffs_hintKernel, epochSecret_eq_rotMatrix_col,
    rotMatrix, Matrix.of_apply]
  by_cases hlt : j.val + k.val < d
  · have hdiv : (j.val + k.val) / d = 0 := Nat.div_eq_of_lt hlt
    have hmod : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
    have hle : k.val ≤ (j.val + k.val) % d := by
      rw [hmod]
      omega
    have hs_idx : (⟨(j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j := by
      ext
      dsimp
      rw [hmod]
      omega
    rw [hdiv, pow_zero, one_mul, dite_eq_left hle, hs_idx, mul_comm]
  · have hsub_lt : j.val + k.val - d < d := by omega
    have hdiv : (j.val + k.val) / d = 1 := by
      have hdecomp : j.val + k.val = d * 1 + (j.val + k.val - d) := by omega
      rw [hdecomp, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hsub_lt, add_zero]
    have hmod : (j.val + k.val) % d = j.val + k.val - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
    have hnot : ¬ k.val ≤ (j.val + k.val) % d := by
      rw [hmod]
      omega
    have hs_idx : (⟨d + (j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j := by
      ext
      dsimp
      rw [hmod]
      omega
    rw [hdiv, pow_one, dite_eq_right hnot, neg_one_mul, neg_mul, mul_neg, hs_idx, mul_comm]

/-- Magnitude and mod-`q_hint` quotient bound for the centered hint-secret inner product
`M_int = ∑ t, (H b i t).valMinAbs * epochSecret s_int k t`. -/
theorem hintProduct_wrapQuot_bound {B d' d q_hint B_s : ℕ} [NeZero q_hint]
    (s_int : Negacyclic ℤ d) (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) (i : Fin d') :
    let msg_i : ZMod q_hint := H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
    let M_int : ℤ := ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
    (q_hint : ℤ) ∣ M_int - (msg_i.val : ℤ) ∧
      |(M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)| ≤ (d * B_s : ℕ) := by
  dsimp only
  have hq_pos : 0 < q_hint := NeZero.pos q_hint
  set msg_i : ZMod q_hint := H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
  set M_int : ℤ := ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
  have hM_mod : (M_int : ZMod q_hint) = msg_i := by
    simp only [M_int, msg_i, dotProduct, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact congrArg (H b i t * ·) (epochSecret_mapPoly (Int.castRingHom (ZMod q_hint)) s_int k t)
  have hM_dvd : (q_hint : ℤ) ∣ M_int - (msg_i.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hM_mod, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  refine ⟨hM_dvd, ?_⟩
  have hM_bd : |M_int| ≤ (d * (q_hint / 2) * B_s : ℕ) :=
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
  by_cases hB0 : B_s = 0
  · have hM0 : M_int = 0 := abs_nonpos_iff.mp (by simpa [hB0] using hM_bd)
    have hm0 : msg_i = 0 := by simpa [hM0] using hM_mod.symm
    simp [hM0, hm0, hB0]
  · have hqK : (q_hint : ℤ) * |(M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)| =
        |M_int - (msg_i.val : ℤ)| := by
      conv_rhs => rw [← Int.mul_ediv_cancel' hM_dvd]
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hq_pos)]
    have hM2 : |M_int| ≤ ((d * B_s : ℕ) : ℤ) * (q_hint : ℤ) :=
      hM_bd.trans (Int.ofNat_le.mpr (by
        calc d * (q_hint / 2) * B_s ≤ d * q_hint * B_s :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
          _ = d * B_s * q_hint := by ring))
    have hbound : |M_int - (msg_i.val : ℤ)| < ((d * B_s + 1 : ℕ) : ℤ) * q_hint := by
      have htri := abs_sub M_int (msg_i.val : ℤ)
      rw [abs_of_nonneg (Int.natCast_nonneg _)] at htri
      have hq_lt : (msg_i.val : ℤ) < (q_hint : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt _)
      push_cast at hM2 ⊢
      linarith
    have hlt_nat : q_hint * ((M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)).natAbs <
        q_hint * (d * B_s + 1) := Int.ofNat_lt.mp (by
      rw [Nat.cast_mul, Int.natCast_natAbs, hqK]
      exact hbound.trans_eq (by
        push_cast
        ring))
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt_nat))

/-- Hint-product correctness and `ℓ_∞` noise bound: evaluating `hintProduct hd K H b k` on
expanded BFV key ciphertexts `K` encrypting `s_int` (with `‖s_int‖_∞ ≤ B_s` and `‖ϵ_j‖_∞ ≤ B_ϵ`)
produces a BFV ciphertext encrypting `i ↦ (H b i) ⬝ᵥ epochSecret (castPoly s_int) k` with noise
bounded in `ℓ_∞` by `(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
theorem hintProduct_phase_and_noise_le {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint] (hd : d ≠ 0)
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
      (hintProduct hd K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) • castPoly (q := Q) (BFV.plainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ hintProductNoiseBound d d' q_hint Q B_s B_ϵ := by
  dsimp only
  let msg : Negacyclic (ZMod q_hint) d' :=
    Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
  let M_int : Fin d' → ℤ := fun i => ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
  let K_wrap : Fin d' → ℤ := fun i => (M_int i - ((msg.coeffs i).val : ℤ)) / (q_hint : ℤ)
  let e_wrap : Negacyclic ℤ d' := Negacyclic.ofCoeffs fun i => -((Q % q_hint : ℕ) : ℤ) * K_wrap i
  let e_noise : Negacyclic ℤ d' := ∑ j : Fin d, hintKernel hd H b (j.val + k.val) * ϵ j
  refine ⟨e_wrap + e_noise, ?_, fun i => ?_⟩
  · have hphase : (hintProduct hd K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) •
          (∑ j : Fin d, (s_int.coeffs j : ZMod Q) •
            castPoly (q := Q) (hintKernel hd H b (j.val + k.val))) +
          castPoly (q := Q) e_noise := by
      have hterm : (hintProduct hd K H b k).phase z = ∑ j : Fin d,
          castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * (K j).phase z := by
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
        ((hintKernel hd H b (j.val + k.val)).coeffs i : ZMod Q)) = (M_int i : ZMod Q) := by
      dsimp only [M_int]
      rw [← sum_hintKernel_mul_eq_dot_epochSecret hd H b s_int k i, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Int.cast_mul, mul_comm]
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      Negacyclic.coeffs_sum, Finset.sum_apply, coeffs_mapPoly, Int.coe_castRingHom, smul_eq_mul,
      e_wrap]
    rw [hsum_cast, hM_eq]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_add, ← mul_assoc,
      delta_mul_mod_eq_neg_rem Q q_hint, BFV.coeffs_plainLift]
    ring
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hw_bd : |e_wrap.coeffs i| ≤ ((Q % q_hint) * d * B_s : ℕ) := by
      simp only [e_wrap, neg_mul, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa only [Nat.cast_mul, mul_assoc] using mul_le_mul_of_nonneg_left
        (hintProduct_wrapQuot_bound s_int hs H b k i).2 (Int.natCast_nonneg (Q % q_hint))
    have hn_bd : |e_noise.coeffs i| ≤ (d * d' * (q_hint / 2) * B_ϵ : ℕ) :=
      calc |e_noise.coeffs i|
          ≤ ∑ j : Fin d, |(hintKernel hd H b (j.val + k.val) * ϵ j).coeffs i| := by
            simp only [e_noise, Negacyclic.coeffs_sum, Finset.sum_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, ((d' * (q_hint / 2) * B_ϵ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun j _ => by
              rw [Negacyclic.coeffs_mul]
              exact abs_negacyclicMul_le (abs_hintKernel_le hd H b (j.val + k.val)) (hϵ j) i
        _ = (d * d' * (q_hint / 2) * B_ϵ : ℕ) := by simp [Finset.sum_const, mul_assoc]
    simpa only [hintProductNoiseBound, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add hw_bd hn_bd)

/-- Corollary of `hintProduct_phase_and_noise_le` when `Q ≡ 1 [MOD q_hint]` (`1 < q_hint`):
the wraparound noise term simplifies to `d * B_s`. -/
theorem hintProduct_phase_and_noise_le_of_mod_one {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint] (hd : d ≠ 0) (hq1 : 1 < q_hint) (hQmod : Q ≡ 1 [MOD q_hint])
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
      (hintProduct hd K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) • castPoly (q := Q) (BFV.plainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ d * B_s + d * d' * (q_hint / 2) * B_ϵ := by
  obtain ⟨ϵ_W, hph, hbd⟩ := hintProduct_phase_and_noise_le hd z s_int hs K ϵ hK hϵ H b k
  have hmod : Q % q_hint = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq1] using hQmod
  refine ⟨ϵ_W, hph, fun i => ?_⟩
  simpa [hintProductNoiseBound, hmod] using hbd i

/-- Concrete non-vacuity witness (`d = 2, d' = 2, q_hint = 16, Q = 257`) exercising rotated
secrets, bivariate negacyclic hint product, `w = 1` windowed slicing, and `hintProduct` BFV
phase/noise bound. -/
private example :
    let A : Matrix (Fin 1) (Fin 2) (ZMod 16) := ![![3, 5]]
    let s_int : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let H : Fin 1 → Fin 2 → Fin 2 → ZMod 16 :=
      fun _ i j => ((3 * i.val + 5 * j.val + 1 : ℕ) : ZMod 16)
    let K : Fin 2 → Ciphertext 2 257 := fun j =>
      ⟨0, (BFV.delta 257 16 : ZMod 257) •
        algebraMap (ZMod 257) (Negacyclic (ZMod 257) 2) (s_int.coeffs j : ZMod 257) +
        castPoly (Negacyclic.ofCoeffs ![1, 0])⟩
    (∀ k : Fin 2,
      (A * rotMatrix (castPoly (q := 16) s_int).coeffs) 0 k =
        (Negacyclic.ofCoeffs (A 0) * negacyclicRev (castPoly (q := 16) s_int).coeffs).coeffs k) ∧
    (∀ k : Fin 2,
      (hintBivariatePoly (Q := 257) (by decide) H 0 *
          negacyclicRev fun j => (K j).body).coeffs k =
        (hintProduct (by decide) K H 0 k).body) ∧
    (∀ k : Fin 2,
      (∑ u : Fin (2 / 1), (hintWindowProduct (by decide) 1 K H 0 u k).body) =
        (hintProduct (by decide) K H 0 k).body) ∧
    (∃ ϵ_W : Negacyclic ℤ 2,
      (hintProduct (by decide) K H 0 1).phase 0 =
        (BFV.delta 257 16 : ZMod 257) • castPoly (q := 257) (BFV.plainLift (Negacyclic.ofCoeffs
          fun i : Fin 2 => H 0 i ⬝ᵥ epochSecret (castPoly (q := 16) s_int) 1)) +
          castPoly ϵ_W ∧
      ∀ i : Fin 2, |ϵ_W.coeffs i| ≤ 2 * 1 + 2 * 2 * (16 / 2) * 1) := by
  refine ⟨fun k => mul_rotMatrix_row_eq_negacyclicRev _ _ 0 k,
    fun k => (hintProduct_eq_bivariateNegacyclicMul (by decide) _ _ 0 k).2,
    fun k => (sum_hintWindowProduct_eq_hintProduct (by decide) (by decide) (by decide) _ _ 0 k).2,
    ?_⟩
  exact hintProduct_phase_and_noise_le_of_mod_one (by decide) (by decide) (by decide)
    (0 : Negacyclic (ZMod 257) 2) (Negacyclic.ofCoeffs ![1, 0])
    (fun j => by fin_cases j <;> decide) _ (fun _ => Negacyclic.ofCoeffs ![1, 0])
    (fun j => by simp [Ciphertext.phase]) (fun _ i => by fin_cases i <;> decide) _ 0 1

end Cslib.Crypto.Protocols.PIR.Computational
