/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Kate–Zaverucha–Goldberg (KZG) Polynomial Commitments

Algebraic formalization of the Kate–Zaverucha–Goldberg (KZG) pairing-based polynomial commitment
scheme [KateZaveruchaGoldberg2010] over `Cslib.Crypto.PairingGroupFamily`, integrating directly
with `Cslib.Crypto.Protocols.PolyCommitScheme`:

1. **Structured reference string & commitments (`KZGSRS`, `KZGSRS.setup`, `kzgCommit`,
   `kzgCommitG1`):** powers `[τ ^ i]₀` (`i ≤ d`) and `[τ]₁` (plus `[τ ^ i]₁` for batch verification)
   over a `PairingGroupFamily` `P` at group parameters `desc : P.G₀.Desc`, with `F := ZMod q`
   (`q = P.G₀.order desc`). Proves `Add`/`SMul` homomorphism and exact evaluation in the exponent
   `kzgCommit (KZGSRS.setup P desc d τ) f = f.eval τ • P.G₀.generator desc` whenever
   `f.natDegree ≤ d`.
2. **Single-point opening & completeness (`kzgQuotient`, `kzgOpenSingle`, `kzgVerifySingle`,
   `kzgScheme`):** computes the Euclidean quotient `(f - C (f.eval z)) / (X - C z)`, commits to it,
   and checks `e(C - y • g₀, g₁) = e(π, [τ]₁ - z • g₁)`. Proves `kzgVerifySingle_openSingle`,
   opening homomorphism (`kzgOpenSingle_add_proof`, `kzgOpenSingle_smul_proof`), and
   `kzgScheme.EvalComplete` / `kzgScheme.OpenValueCorrect`.
3. **Algebraic evaluation-binding extraction (`kzgExtractTrapdoor`,
   `extractTrapdoor_of_equivocation`, `kzgScheme_evaluationBindingExtract`):** given commitment
   `C`, point `z`, and two accepting openings `(y₁, π₁)`, `(y₂, π₂)` with `y₁ ≠ y₂` under
   `KZGSRS.setup P desc d τ`, bilinear non-degeneracy forces `τ ≠ z` and explicitly extracts
   `(y₂ - y₁)⁻¹ • (π₁ - π₂) = (τ - z)⁻¹ • g₀` (a `1`-SDH / shifted inverse trapdoor witness).
4. **Batch / multi-point opening (`kzgZeroPoly`, `kzgInterpPoly`, `kzgMultiQuotient`,
   `kzgOpenMulti`, `kzgVerifyMulti`):** uses the vanishing polynomial `Z_S = ∏_{z ∈ S} (X - C z)`
   and Lagrange interpolant `I_S` (`Lagrange.interpolate`), proving exact batch completeness
   (`kzgVerifyMulti_openMulti`), singleton equivalence (`kzgVerifyMulti_singleton`), and algebraic
   divisor trapdoor extraction (`extractDivisorTrapdoor_of_multiEquivocation`).

## Scope

This module formalizes the exact algebraic KZG commitment, single- and multi-point verification,
homomorphism, and deterministic algebraic trapdoor extraction from equivocation (connecting to
`PolyCommitScheme.EvaluationBindingExtract`). Computational `t`-SDH / `t`-polyDH hardness
assumptions, strict PPT efficiency of the prover/verifier on bit-string encodings, and
zero-knowledge / hiding against PPT adversaries ([KateZaveruchaGoldberg2010], Section 3.2) are
outside this module's scope.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.Protocols.KZG

open Polynomial
open scoped BigOperators

section Core

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Structured reference string for degree-`d` KZG commitments over `P` at group parameters `desc`,
storing `[τ ^ i]₀` (`i ≤ d`), `[τ]₁`, and `[τ ^ i]₁` (`i ≤ d`). -/
structure KZGSRS (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) where
  /-- Powers of `τ` in the first source group `G₀`: `(τ ^ i) • g₀` for `i ≤ d`. -/
  g0Pow : Fin (d + 1) → P.G₀.Carrier desc
  /-- Secret trapdoor point `[τ]₁` in the second source group `G₁`. -/
  g1Tau : P.G₁.Carrier desc
  /-- Powers of `τ` in the second source group `G₁`: `(τ ^ i) • g₁` for `i ≤ d`. -/
  g1Pow : Fin (d + 1) → P.G₁.Carrier desc

/-- Honest trusted-setup SRS generated from trapdoor `τ : ZMod (P.G₀.order desc)`. -/
@[expose] def KZGSRS.setup (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (τ : ZMod (P.G₀.order desc)) : KZGSRS P desc d where
  g0Pow i := (τ ^ i.val) • P.G₀.generator desc
  g1Tau := τ • P.G₁.generator desc
  g1Pow i := (τ ^ i.val) • P.G₁.generator desc

/-- KZG commitment to polynomial `f` in `G₀` under `srs`: `∑ i ≤ d, f.coeff i • g0Pow i`. -/
@[expose] def kzgCommit (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) : P.G₀.Carrier desc :=
  ∑ i : Fin (d + 1), f.coeff i.val • srs.g0Pow i

/-- Auxiliary commitment to polynomial `f` in `G₁` under `srs`: `∑ i ≤ d, f.coeff i • g1Pow i`,
used by batch multi-point verification for the vanishing polynomial `Z_S`. -/
@[expose] def kzgCommitG1 (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) : P.G₁.Carrier desc :=
  ∑ i : Fin (d + 1), f.coeff i.val • srs.g1Pow i

theorem kzgCommit_zero (srs : KZGSRS P desc d) : kzgCommit srs 0 = 0 := by
  simp [kzgCommit]

theorem kzgCommit_add (srs : KZGSRS P desc d)
    (f g : Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (f + g) = kzgCommit srs f + kzgCommit srs g := by
  simp only [kzgCommit, coeff_add, add_smul, Finset.sum_add_distrib]

theorem kzgCommit_sub (srs : KZGSRS P desc d)
    (f g : Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (f - g) = kzgCommit srs f - kzgCommit srs g := by
  simp only [kzgCommit, coeff_sub, sub_smul, Finset.sum_sub_distrib]

theorem kzgCommit_smul (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc))
    (f : Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (c • f) = c • kzgCommit srs f := by
  simp only [kzgCommit, smul_eq_C_mul, coeff_C_mul, ← smul_smul, Finset.smul_sum]

theorem kzgCommit_C (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc)) :
    kzgCommit srs (C c) = c • srs.g0Pow 0 := by
  simp only [kzgCommit]
  rw [Finset.sum_eq_single_of_mem (0 : Fin (d + 1)) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    have hival : i.val ≠ 0 := Fin.val_ne_of_ne hi
    simp [coeff_C, hival]

theorem kzgCommitG1_C (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc)) :
    kzgCommitG1 srs (C c) = c • srs.g1Pow 0 := by
  simp only [kzgCommitG1]
  rw [Finset.sum_eq_single_of_mem (0 : Fin (d + 1)) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    have hival : i.val ≠ 0 := Fin.val_ne_of_ne hi
    simp [coeff_C, hival]

private theorem sum_coeff_smul_eq_eval {M : Type*} [AddCommGroup M]
    {q : ℕ} [Module (ZMod q) M] (g : M) (f : Polynomial (ZMod q)) {d : ℕ}
    (hf : f.natDegree ≤ d) (τ : ZMod q) :
    (∑ i : Fin (d + 1), f.coeff i.val • (τ ^ i.val) • g) = f.eval τ • g := by
  have hlt : f.natDegree < d + 1 := Nat.lt_succ_of_le hf
  have hsum :
      (∑ i : Fin (d + 1), f.coeff i.val • (τ ^ i.val) • g) =
        (∑ i : Fin (d + 1), f.coeff i.val * τ ^ i.val) • g := by
    simp only [smul_smul, ← Finset.sum_smul]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i => f.coeff i * τ ^ i),
    ← Polynomial.eval_eq_sum_range' hlt]

theorem kzgCommit_setup {τ : ZMod (P.G₀.order desc)}
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d) :
    kzgCommit (KZGSRS.setup P desc d τ) f = f.eval τ • P.G₀.generator desc :=
  sum_coeff_smul_eq_eval (P.G₀.generator desc) f hf τ

theorem kzgCommitG1_setup {τ : ZMod (P.G₀.order desc)}
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d) :
    kzgCommitG1 (KZGSRS.setup P desc d τ) f = f.eval τ • P.G₁.generator desc :=
  sum_coeff_smul_eq_eval (P.G₁.generator desc) f hf τ

private theorem pair_smul_generator_one {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (α : ZMod (P.G₀.order desc)) :
    P.pair desc (α • P.G₀.generator desc) (P.G₁.generator desc) = α • P.GT.generator desc := by
  conv_lhs => rhs; rw [← one_smul (ZMod (P.G₀.order desc)) (P.G₁.generator desc)]
  rw [P.pair_smul_generator_smul_generator, mul_one]

private theorem pairing_extract_inverse_eq {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (comm : P.G₀.Carrier desc) (v₁ v₂ t : ZMod (P.G₀.order desc))
    (π₁ π₂ : P.G₀.Carrier desc) (hne : v₁ ≠ v₂)
    (hv₁ : P.pair desc (comm - v₁ • P.G₀.generator desc) (P.G₁.generator desc) =
      P.pair desc π₁ (t • P.G₁.generator desc))
    (hv₂ : P.pair desc (comm - v₂ • P.G₀.generator desc) (P.G₁.generator desc) =
      P.pair desc π₂ (t • P.G₁.generator desc)) :
    t ≠ 0 ∧ (v₂ - v₁)⁻¹ • (π₁ - π₂) = t⁻¹ • P.G₀.generator desc ∧
      P.pair desc ((v₂ - v₁)⁻¹ • (π₁ - π₂)) (t • P.G₁.generator desc) = P.GT.generator desc := by
  obtain ⟨α, hα⟩ := P.G₀.smul_generator_surjective desc (π₁ - π₂)
  have hL :
      P.pair desc (comm - v₁ • P.G₀.generator desc) (P.G₁.generator desc) -
        P.pair desc (comm - v₂ • P.G₀.generator desc) (P.G₁.generator desc) =
        (v₂ - v₁) • P.GT.generator desc := by
    have hflip := ((P.pair desc).flip (P.G₁.generator desc)).map_sub
      (comm - v₁ • P.G₀.generator desc) (comm - v₂ • P.G₀.generator desc)
    simp only [LinearMap.flip_apply] at hflip
    have hel : (comm - v₁ • P.G₀.generator desc) - (comm - v₂ • P.G₀.generator desc) =
        (v₂ - v₁) • P.G₀.generator desc := by
      rw [sub_smul]
      abel
    rw [← hflip, hel, pair_smul_generator_one]
  have hR :
      P.pair desc π₁ (t • P.G₁.generator desc) - P.pair desc π₂ (t • P.G₁.generator desc) =
        (α * t) • P.GT.generator desc := by
    have hflip := ((P.pair desc).flip (t • P.G₁.generator desc)).map_sub π₁ π₂
    simp only [LinearMap.flip_apply] at hflip
    rw [← hflip, ← hα, P.pair_smul_generator_smul_generator]
  have heq : v₂ - v₁ = α * t := by
    apply P.GT.toFamily.smul_generator_injective desc
    calc (v₂ - v₁) • P.GT.generator desc
        = P.pair desc (comm - v₁ • P.G₀.generator desc) (P.G₁.generator desc) -
            P.pair desc (comm - v₂ • P.G₀.generator desc) (P.G₁.generator desc) := hL.symm
      _ = P.pair desc π₁ (t • P.G₁.generator desc) -
            P.pair desc π₂ (t • P.G₁.generator desc) := by rw [hv₁, hv₂]
      _ = (α * t) • P.GT.generator desc := hR
  have hdv : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have ht : t ≠ 0 := fun h0 => hdv (by rw [heq, h0, mul_zero])
  have hcoeff : (v₂ - v₁)⁻¹ * α = t⁻¹ := by
    calc (v₂ - v₁)⁻¹ * α
        = (v₂ - v₁)⁻¹ * (α * (t * t⁻¹)) := by rw [mul_inv_cancel₀ ht, mul_one]
      _ = ((v₂ - v₁)⁻¹ * (α * t)) * t⁻¹ := by ring
      _ = ((v₂ - v₁)⁻¹ * (v₂ - v₁)) * t⁻¹ := by rw [← heq]
      _ = t⁻¹ := by rw [inv_mul_cancel₀ hdv, one_mul]
  have hw : (v₂ - v₁)⁻¹ • (π₁ - π₂) = t⁻¹ • P.G₀.generator desc := by
    rw [← hα, smul_smul, hcoeff]
  have hpair :
      P.pair desc ((v₂ - v₁)⁻¹ • (π₁ - π₂)) (t • P.G₁.generator desc) = P.GT.generator desc := by
    rw [hw, P.pair_smul_generator_smul_generator, inv_mul_cancel₀ ht, one_smul]
  exact ⟨ht, hw, hpair⟩

end Core

section SinglePoint

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Witness quotient polynomial `(f - C (f.eval z)) / (X - C z)` for KZG opening at `z`. -/
@[expose] noncomputable def kzgQuotient {F : Type*} [Field F]
    (f : Polynomial F) (z : F) : Polynomial F :=
  (f - C (f.eval z)) / (X - C z)

theorem X_sub_C_dvd_sub_C_eval {F : Type*} [Field F] (f : Polynomial F) (z : F) :
    X - C z ∣ f - C (f.eval z) := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_C, sub_self]

theorem kzgQuotient_mul_X_sub_C {F : Type*} [Field F] (f : Polynomial F) (z : F) :
    kzgQuotient f z * (X - C z) = f - C (f.eval z) := by
  have hdvd := X_sub_C_dvd_sub_C_eval f z
  rw [kzgQuotient, mul_comm]
  exact EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero z) hdvd

theorem kzgQuotient_natDegree_le {F : Type*} [Field F]
    {f : Polynomial F} {z : F} {d : ℕ} (hf : f.natDegree ≤ d) :
    (kzgQuotient f z).natDegree ≤ d := by
  by_cases hq : kzgQuotient f z = 0
  · simp [hq]
  · have hmul : (kzgQuotient f z * (X - C z)).natDegree =
        (kzgQuotient f z).natDegree + (X - C z).natDegree :=
      natDegree_mul hq (Polynomial.X_sub_C_ne_zero z)
    rw [kzgQuotient_mul_X_sub_C, natDegree_X_sub_C] at hmul
    have hsub : (f - C (f.eval z)).natDegree ≤ d :=
      (natDegree_sub_le f (C (f.eval z))).trans (by simp [hf])
    omega

theorem kzgQuotient_add {F : Type*} [Field F] (f g : Polynomial F) (z : F) :
    kzgQuotient (f + g) z = kzgQuotient f z + kzgQuotient g z := by
  have hne : X - C z ≠ 0 := Polynomial.X_sub_C_ne_zero z
  apply mul_right_cancel₀ hne
  calc kzgQuotient (f + g) z * (X - C z)
      = (f + g) - C ((f + g).eval z) := kzgQuotient_mul_X_sub_C (f + g) z
    _ = (f - C (f.eval z)) + (g - C (g.eval z)) := by
        simp only [eval_add, map_add]
        ring
    _ = kzgQuotient f z * (X - C z) + kzgQuotient g z * (X - C z) := by
        rw [kzgQuotient_mul_X_sub_C, kzgQuotient_mul_X_sub_C]
    _ = (kzgQuotient f z + kzgQuotient g z) * (X - C z) := by ring

theorem kzgQuotient_smul {F : Type*} [Field F] (c : F) (f : Polynomial F) (z : F) :
    kzgQuotient (c • f) z = c • kzgQuotient f z := by
  have hne : X - C z ≠ 0 := Polynomial.X_sub_C_ne_zero z
  apply mul_right_cancel₀ hne
  calc kzgQuotient (c • f) z * (X - C z)
      = c • f - C ((c • f).eval z) := kzgQuotient_mul_X_sub_C (c • f) z
    _ = C c * (f - C (f.eval z)) := by
        simp only [smul_eq_C_mul, eval_mul, eval_C, map_mul, mul_sub]
    _ = C c * (kzgQuotient f z * (X - C z)) := by rw [kzgQuotient_mul_X_sub_C]
    _ = (c • kzgQuotient f z) * (X - C z) := by
        simp only [smul_eq_C_mul]
        ring

/-- Open `f` at point `z` under `srs`, returning `f.eval z` and
`kzgCommit srs (kzgQuotient f z)`. -/
@[expose] noncomputable def kzgOpenSingle (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) (z : ZMod (P.G₀.order desc)) :
    PolyCommitScheme.Opening (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) where
  value := f.eval z
  proof := kzgCommit srs (kzgQuotient f z)

theorem kzgOpenSingle_add_proof (srs : KZGSRS P desc d)
    (f g : Polynomial (ZMod (P.G₀.order desc))) (z : ZMod (P.G₀.order desc)) :
    (kzgOpenSingle srs (f + g) z).proof =
      (kzgOpenSingle srs f z).proof + (kzgOpenSingle srs g z).proof := by
  simp only [kzgOpenSingle, kzgQuotient_add, kzgCommit_add]

theorem kzgOpenSingle_smul_proof (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc))
    (f : Polynomial (ZMod (P.G₀.order desc))) (z : ZMod (P.G₀.order desc)) :
    (kzgOpenSingle srs (c • f) z).proof = c • (kzgOpenSingle srs f z).proof := by
  simp only [kzgOpenSingle, kzgQuotient_smul, kzgCommit_smul]

/-- Single-point KZG pairing verification:
`e(C - y • g₀, g₁) = e(π, [τ]₁ - z • g₁)`. -/
@[expose] def kzgVerifySingle (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (z y : ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) : Bool :=
  decide (P.pair desc (comm - y • P.G₀.generator desc) (P.G₁.generator desc) =
    P.pair desc π (srs.g1Tau - z • P.G₁.generator desc))

theorem kzgVerifySingle_eq_true_iff (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (z y : ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    kzgVerifySingle srs comm z y π = true ↔
      P.pair desc (comm - y • P.G₀.generator desc) (P.G₁.generator desc) =
        P.pair desc π (srs.g1Tau - z • P.G₁.generator desc) := by
  simp [kzgVerifySingle]

/-- Exact completeness for single-point KZG openings (`f.natDegree ≤ d`) under `KZGSRS.setup`. -/
theorem kzgVerifySingle_openSingle (τ : ZMod (P.G₀.order desc))
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d)
    (z : ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc d τ
    kzgVerifySingle srs (kzgCommit srs f) z (f.eval z)
      (kzgOpenSingle srs f z).proof = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [kzgOpenSingle]
  rw [kzgCommit_setup hf, kzgCommit_setup (kzgQuotient_natDegree_le hf)]
  have hg0 : (f.eval τ • P.G₀.generator desc) - f.eval z • P.G₀.generator desc =
      (f.eval τ - f.eval z) • P.G₀.generator desc := (sub_smul _ _ _).symm
  have hg1 : (KZGSRS.setup P desc d τ).g1Tau - z • P.G₁.generator desc =
      (τ - z) • P.G₁.generator desc := by
    simp only [KZGSRS.setup, ← sub_smul]
  rw [hg0, hg1, pair_smul_generator_one, P.pair_smul_generator_smul_generator]
  have heval : (kzgQuotient f z).eval τ * (τ - z) = f.eval τ - f.eval z := by
    have hmul := congrArg (fun p => Polynomial.eval τ p) (kzgQuotient_mul_X_sub_C f z)
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using hmul
  rw [heval]

/-- Extract `(y₂ - y₁)⁻¹ • (π₁ - π₂)` from two equivocating single-point openings `(y₁, π₁)` and
`(y₂, π₂)` of the same commitment `comm` at point `z`. -/
@[expose] def kzgExtractTrapdoor {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (y₁ : ZMod (P.G₀.order desc)) (π₁ : P.G₀.Carrier desc)
    (y₂ : ZMod (P.G₀.order desc)) (π₂ : P.G₀.Carrier desc) : P.G₀.Carrier desc :=
  (y₂ - y₁)⁻¹ • (π₁ - π₂)

/-- Algebraic evaluation-binding extraction (`1`-SDH / shifted trapdoor witness): if two distinct
claimed values `y₁ ≠ y₂` verify for the same commitment `comm` at the same point `z` under
`KZGSRS.setup P desc d τ`, then bilinear non-degeneracy forces `τ ≠ z` and
`kzgExtractTrapdoor y₁ π₁ y₂ π₂ = (τ - z)⁻¹ • P.G₀.generator desc`, satisfying
`P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc`. -/
theorem extractTrapdoor_of_equivocation (τ : ZMod (P.G₀.order desc))
    (comm : P.G₀.Carrier desc) (z y₁ : ZMod (P.G₀.order desc)) (π₁ : P.G₀.Carrier desc)
    (y₂ : ZMod (P.G₀.order desc)) (π₂ : P.G₀.Carrier desc)
    (hne : y₁ ≠ y₂)
    (hv₁ : kzgVerifySingle (KZGSRS.setup P desc d τ) comm z y₁ π₁ = true)
    (hv₂ : kzgVerifySingle (KZGSRS.setup P desc d τ) comm z y₂ π₂ = true) :
    let srs := KZGSRS.setup P desc d τ
    let w := kzgExtractTrapdoor y₁ π₁ y₂ π₂
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
      P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc := by
  rw [kzgVerifySingle_eq_true_iff] at hv₁ hv₂
  have h1 : (KZGSRS.setup P desc d τ).g1Tau - z • P.G₁.generator desc =
      (τ - z) • P.G₁.generator desc := by
    simp only [KZGSRS.setup, ← sub_smul]
  rw [h1] at hv₁ hv₂
  obtain ⟨ht, hw, hpair⟩ := pairing_extract_inverse_eq comm y₁ y₂ (τ - z) π₁ π₂ hne hv₁ hv₂
  exact ⟨sub_ne_zero.mp ht, hw, by simpa only [kzgExtractTrapdoor, h1] using hpair⟩

/-- KZG as a `Cslib.Crypto.Protocols.PolyCommitScheme` over degree-`≤ d` polynomials. -/
@[expose] noncomputable def kzgScheme (srs : KZGSRS P desc d) :
    PolyCommitScheme (Polynomial (ZMod (P.G₀.order desc))) Unit
      (ZMod (P.G₀.order desc)) (ZMod (P.G₀.order desc))
      (P.G₀.Carrier desc) (P.G₀.Carrier desc) where
  eval f z := f.eval z
  ValidPoly f := f.natDegree ≤ d
  commit f _ := kzgCommit srs f
  openEval f _ z := kzgOpenSingle srs f z
  verifyEval comm z y π := kzgVerifySingle srs comm z y π

theorem kzgScheme_evalComplete (τ : ZMod (P.G₀.order desc)) :
    (kzgScheme (KZGSRS.setup P desc d τ) :
      PolyCommitScheme _ _ _ _ _ _).EvalComplete := by
  intro f _ z hf
  exact kzgVerifySingle_openSingle τ hf z

theorem kzgScheme_openValueCorrect (srs : KZGSRS P desc d) :
    (kzgScheme srs).OpenValueCorrect := by
  intro _ _ _ _
  rfl

theorem kzgScheme_evaluationBindingExtract (τ : ZMod (P.G₀.order desc)) :
    (kzgScheme (KZGSRS.setup P desc d τ) :
      PolyCommitScheme _ _ _ _ _ _).EvaluationBindingExtract
      (fun (w : ZMod (P.G₀.order desc) × P.G₀.Carrier desc) =>
        τ ≠ w.fst ∧ w.snd = (τ - w.fst)⁻¹ • P.G₀.generator desc)
      (fun _ z y₁ π₁ y₂ π₂ => (z, kzgExtractTrapdoor y₁ π₁ y₂ π₂)) := by
  intro comm z y₁ π₁ y₂ π₂ hne hv₁ hv₂
  obtain ⟨hτ, hw, _⟩ := extractTrapdoor_of_equivocation τ comm z y₁ π₁ y₂ π₂ hne hv₁ hv₂
  exact ⟨hτ, hw⟩

end SinglePoint

section MultiPoint

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Vanishing polynomial `Z_S = ∏ z ∈ S, (X - C z)` for evaluation subset `S`. -/
@[expose] noncomputable def kzgZeroPoly {F : Type*} [CommRing F] (S : Finset F) : Polynomial F :=
  ∏ z ∈ S, (X - C z)

/-- Lagrange interpolant `I_S` matching `y` on all points `z ∈ S`. -/
@[expose] noncomputable def kzgInterpPoly {F : Type*} [Field F]
    (S : Finset F) (y : F → F) : Polynomial F :=
  open scoped Classical in
  _root_.Lagrange.interpolate S id y

/-- Batch quotient polynomial `(f - I_S) / Z_S` for multi-point opening of `f` on `S`. -/
@[expose] noncomputable def kzgMultiQuotient {F : Type*} [Field F]
    (f : Polynomial F) (S : Finset F) : Polynomial F :=
  (f - kzgInterpPoly S (fun z => f.eval z)) / kzgZeroPoly S

theorem kzgZeroPoly_monic {F : Type*} [CommRing F] (S : Finset F) :
    (kzgZeroPoly S).Monic :=
  monic_prod_of_monic _ _ (fun z _ => monic_X_sub_C z)

theorem kzgZeroPoly_ne_zero {F : Type*} [Field F] (S : Finset F) :
    kzgZeroPoly S ≠ 0 :=
  (kzgZeroPoly_monic S).ne_zero

theorem kzgZeroPoly_natDegree {F : Type*} [Field F] (S : Finset F) :
    (kzgZeroPoly S).natDegree = S.card := by
  rw [kzgZeroPoly, Polynomial.natDegree_prod _ _ (fun z _ => Polynomial.X_sub_C_ne_zero z)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem kzgZeroPoly_dvd_iff {F : Type*} [Field F] (S : Finset F) (g : Polynomial F) :
    kzgZeroPoly S ∣ g ↔ ∀ z ∈ S, g.eval z = 0 := by
  classical
  constructor
  · rintro ⟨q, rfl⟩ z hz
    have hZ : (kzgZeroPoly S).eval z = 0 := by
      rw [kzgZeroPoly, eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    simp [hZ]
  · induction S using Finset.induction_on generalizing g with
    | empty =>
      intro _
      simp [kzgZeroPoly]
    | insert a s ha ih =>
      intro hroots
      have hSub : kzgZeroPoly s ∣ g := ih g fun z hz => hroots z (Finset.mem_insert_of_mem hz)
      rcases hSub with ⟨q, rfl⟩
      have haRoot : (kzgZeroPoly s * q).eval a = 0 := hroots a (Finset.mem_insert_self a s)
      have hZa : (kzgZeroPoly s).eval a ≠ 0 := by
        rw [kzgZeroPoly, eval_prod, Finset.prod_ne_zero_iff]
        intro z hz
        have hne : a ≠ z := fun h => ha (h ▸ hz)
        simp [hne, sub_ne_zero]
      have hqRoot : q.eval a = 0 := by
        rw [eval_mul] at haRoot
        exact (mul_eq_zero.mp haRoot).resolve_left hZa
      have hdvdq : X - C a ∣ q := Polynomial.dvd_iff_isRoot.mpr hqRoot
      rcases hdvdq with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      dsimp only [kzgZeroPoly]
      rw [Finset.prod_insert ha]
      ring

theorem kzgInterpPoly_eval {F : Type*} [Field F] (S : Finset F) (y : F → F)
    {z : F} (hz : z ∈ S) :
    (kzgInterpPoly S y).eval z = y z := by
  classical
  simpa only [kzgInterpPoly, id_eq] using
    _root_.Lagrange.eval_interpolate_at_node (s := S) (v := id) (r := y)
      (Function.injective_id.injOn) hz

theorem kzgInterpPoly_natDegree_le {F : Type*} [Field F] (S : Finset F) (y : F → F)
    {d : ℕ} (hS : S.card ≤ d) :
    (kzgInterpPoly S y).natDegree ≤ d := by
  classical
  by_cases h0 : kzgInterpPoly S y = 0
  · simp [h0]
  · have hdeg : (kzgInterpPoly S y).degree < S.card := by
      simpa only [kzgInterpPoly] using
        _root_.Lagrange.degree_interpolate_lt (s := S) (v := id) (r := y)
          (Function.injective_id.injOn)
    rw [Polynomial.degree_eq_natDegree h0] at hdeg
    have hlt : (kzgInterpPoly S y).natDegree < S.card := WithBot.coe_lt_coe.mp hdeg
    exact Nat.le_trans (Nat.le_of_lt hlt) hS

theorem kzgZeroPoly_dvd_sub_interp {F : Type*} [Field F] (f : Polynomial F) (S : Finset F) :
    kzgZeroPoly S ∣ f - kzgInterpPoly S (fun z => f.eval z) := by
  rw [kzgZeroPoly_dvd_iff]
  intro z hz
  rw [eval_sub, kzgInterpPoly_eval S _ hz, sub_self]

theorem kzgMultiQuotient_mul_zeroPoly {F : Type*} [Field F] (f : Polynomial F) (S : Finset F) :
    kzgMultiQuotient f S * kzgZeroPoly S = f - kzgInterpPoly S (fun z => f.eval z) := by
  rw [kzgMultiQuotient, mul_comm]
  exact EuclideanDomain.mul_div_cancel' (kzgZeroPoly_ne_zero S) (kzgZeroPoly_dvd_sub_interp f S)

theorem kzgMultiQuotient_natDegree_le {F : Type*} [Field F]
    {f : Polynomial F} {S : Finset F} {d : ℕ} (hf : f.natDegree ≤ d) (hS : S.card ≤ d) :
    (kzgMultiQuotient f S).natDegree ≤ d := by
  by_cases hq : kzgMultiQuotient f S = 0
  · simp [hq]
  · have hmul : (kzgMultiQuotient f S * kzgZeroPoly S).natDegree =
        (kzgMultiQuotient f S).natDegree + (kzgZeroPoly S).natDegree :=
      natDegree_mul hq (kzgZeroPoly_ne_zero S)
    rw [kzgMultiQuotient_mul_zeroPoly] at hmul
    have hsub : (f - kzgInterpPoly S (fun z => f.eval z)).natDegree ≤ d :=
      (natDegree_sub_le f _).trans (max_le hf (kzgInterpPoly_natDegree_le S _ hS))
    omega

/-- Batch multi-point KZG opening proof `kzgCommit srs (kzgMultiQuotient f S)` for subset `S`. -/
@[expose] noncomputable def kzgOpenMulti (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) (S : Finset (ZMod (P.G₀.order desc))) :
    P.G₀.Carrier desc :=
  kzgCommit srs (kzgMultiQuotient f S)

/-- Batch multi-point KZG pairing verification:
`e(C - commit(I_S), g₁) = e(π, commitG1(Z_S))`. -/
@[expose] noncomputable def kzgVerifyMulti (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (S : Finset (ZMod (P.G₀.order desc)))
    (y : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) : Bool :=
  open scoped Classical in
  decide (P.pair desc (comm - kzgCommit srs (kzgInterpPoly S y)) (P.G₁.generator desc) =
    P.pair desc π (kzgCommitG1 srs (kzgZeroPoly S)))

theorem kzgVerifyMulti_eq_true_iff (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (S : Finset (ZMod (P.G₀.order desc)))
    (y : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    kzgVerifyMulti srs comm S y π = true ↔
      P.pair desc (comm - kzgCommit srs (kzgInterpPoly S y)) (P.G₁.generator desc) =
        P.pair desc π (kzgCommitG1 srs (kzgZeroPoly S)) := by
  simp [kzgVerifyMulti]

/-- Exact completeness for batch multi-point KZG openings (`f.natDegree ≤ d`, `S.card ≤ d`) under
`KZGSRS.setup`. -/
theorem kzgVerifyMulti_openMulti (τ : ZMod (P.G₀.order desc))
    {f : Polynomial (ZMod (P.G₀.order desc))} {S : Finset (ZMod (P.G₀.order desc))}
    (hf : f.natDegree ≤ d) (hS : S.card ≤ d) :
    let srs := KZGSRS.setup P desc d τ
    kzgVerifyMulti srs (kzgCommit srs f) S (fun z => f.eval z) (kzgOpenMulti srs f S) = true := by
  rw [kzgVerifyMulti_eq_true_iff]
  simp only [kzgOpenMulti]
  have hIdeg : (kzgInterpPoly S (fun z => f.eval z)).natDegree ≤ d :=
    kzgInterpPoly_natDegree_le S _ hS
  have hZdeg : (kzgZeroPoly S).natDegree ≤ d := by
    rw [kzgZeroPoly_natDegree]
    exact hS
  have hQdeg : (kzgMultiQuotient f S).natDegree ≤ d :=
    kzgMultiQuotient_natDegree_le hf hS
  rw [kzgCommit_setup hf, kzgCommit_setup hIdeg, kzgCommit_setup hQdeg, kzgCommitG1_setup hZdeg]
  rw [← sub_smul, pair_smul_generator_one, P.pair_smul_generator_smul_generator]
  have heval : (kzgMultiQuotient f S).eval τ * (kzgZeroPoly S).eval τ =
      f.eval τ - (kzgInterpPoly S (fun z => f.eval z)).eval τ := by
    have hmul := congrArg (fun p => Polynomial.eval τ p) (kzgMultiQuotient_mul_zeroPoly f S)
    simpa only [eval_mul, eval_sub] using hmul
  rw [heval]

theorem kzgInterpPoly_singleton {F : Type*} [Field F] (z : F) (y : F → F) :
    kzgInterpPoly ({z} : Finset F) y = C (y z) := by
  classical
  apply sub_eq_zero.mp
  have hdeg1 : (kzgInterpPoly ({z} : Finset F) y - C (y z)).natDegree ≤ 0 := by
    refine (natDegree_sub_le _ _).trans ?_
    have h0 : (kzgInterpPoly ({z} : Finset F) y).natDegree ≤ 0 := by
      by_cases hzero : kzgInterpPoly ({z} : Finset F) y = 0
      · simp [hzero]
      · have hlt : (kzgInterpPoly ({z} : Finset F) y).degree <
            (({z} : Finset F).card : WithBot ℕ) := by
          simpa only [kzgInterpPoly] using _root_.Lagrange.degree_interpolate_lt
            (s := ({z} : Finset F)) (v := id) (r := y) (Function.injective_id.injOn)
        rw [Polynomial.degree_eq_natDegree hzero, Finset.card_singleton] at hlt
        have hn : (kzgInterpPoly ({z} : Finset F) y).natDegree < 1 :=
          WithBot.coe_lt_coe.mp hlt
        omega
    simp [h0]
  have hval : (kzgInterpPoly ({z} : Finset F) y - C (y z)).eval z = 0 := by
    rw [eval_sub, kzgInterpPoly_eval _ _ (Finset.mem_singleton_self z), eval_C, sub_self]
  have hct := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg1)
  rw [hct, eval_C] at hval
  rw [hct, hval, map_zero]

/-- On a singleton set `{z}` under `KZGSRS.setup` (`1 ≤ d`), `kzgVerifyMulti` agrees identically
with `kzgVerifySingle`. -/
theorem kzgVerifyMulti_singleton (τ : ZMod (P.G₀.order desc)) (hd : 1 ≤ d)
    (comm : P.G₀.Carrier desc) (z : ZMod (P.G₀.order desc))
    (y : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    let srs := KZGSRS.setup P desc d τ
    kzgVerifyMulti srs comm {z} y π = kzgVerifySingle srs comm z (y z) π := by
  have hS : ({z} : Finset (ZMod (P.G₀.order desc))).card ≤ d := by simpa using hd
  have hZ : kzgZeroPoly ({z} : Finset (ZMod (P.G₀.order desc))) = X - C z := by
    simp [kzgZeroPoly]
  have hZdeg : (kzgZeroPoly ({z} : Finset (ZMod (P.G₀.order desc)))).natDegree ≤ d := by
    rw [kzgZeroPoly_natDegree]
    exact hS
  rw [Bool.eq_iff_iff, kzgVerifyMulti_eq_true_iff, kzgVerifySingle_eq_true_iff]
  rw [kzgInterpPoly_singleton, kzgCommit_C, kzgCommitG1_setup hZdeg, hZ]
  simp only [KZGSRS.setup, Fin.val_zero, pow_zero, one_smul, eval_sub, eval_X, eval_C, sub_smul]

/-- Algebraic divisor trapdoor extraction for multi-point equivocation on subset `S` (`S.card ≤ d`):
if two accepting batch openings `(y₁, π₁)` and `(y₂, π₂)` satisfy `(I₁).eval τ ≠ (I₂).eval τ`,
then `(Z_S).eval τ ≠ 0` and
`((I₂).eval τ - (I₁).eval τ)⁻¹ • (π₁ - π₂) = ((Z_S).eval τ)⁻¹ • g₀`. -/
theorem extractDivisorTrapdoor_of_multiEquivocation (τ : ZMod (P.G₀.order desc))
    (comm : P.G₀.Carrier desc) (S : Finset (ZMod (P.G₀.order desc))) (hS : S.card ≤ d)
    (y₁ y₂ : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π₁ π₂ : P.G₀.Carrier desc)
    (hne : (kzgInterpPoly S y₁).eval τ ≠ (kzgInterpPoly S y₂).eval τ)
    (hv₁ : kzgVerifyMulti (KZGSRS.setup P desc d τ) comm S y₁ π₁ = true)
    (hv₂ : kzgVerifyMulti (KZGSRS.setup P desc d τ) comm S y₂ π₂ = true) :
    let srs := KZGSRS.setup P desc d τ
    let δ := (kzgInterpPoly S y₂).eval τ - (kzgInterpPoly S y₁).eval τ
    let w := δ⁻¹ • (π₁ - π₂)
    (kzgZeroPoly S).eval τ ≠ 0 ∧
      w = ((kzgZeroPoly S).eval τ)⁻¹ • P.G₀.generator desc ∧
      P.pair desc w (kzgCommitG1 srs (kzgZeroPoly S)) = P.GT.generator desc := by
  rw [kzgVerifyMulti_eq_true_iff] at hv₁ hv₂
  have hI₁ : (kzgInterpPoly S y₁).natDegree ≤ d := kzgInterpPoly_natDegree_le S y₁ hS
  have hI₂ : (kzgInterpPoly S y₂).natDegree ≤ d := kzgInterpPoly_natDegree_le S y₂ hS
  have hZdeg : (kzgZeroPoly S).natDegree ≤ d := by
    rw [kzgZeroPoly_natDegree]
    exact hS
  rw [kzgCommit_setup hI₁, kzgCommitG1_setup hZdeg] at hv₁
  rw [kzgCommit_setup hI₂, kzgCommitG1_setup hZdeg] at hv₂
  obtain ⟨ht, hw, hpair⟩ := pairing_extract_inverse_eq comm
    ((kzgInterpPoly S y₁).eval τ) ((kzgInterpPoly S y₂).eval τ)
    ((kzgZeroPoly S).eval τ) π₁ π₂ hne hv₁ hv₂
  exact ⟨ht, hw, by simpa only [kzgCommitG1_setup hZdeg] using hpair⟩

end MultiPoint

end Cslib.Crypto.Protocols.KZG
