/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Protocols.Neo.CCS
public import CslibFrontier.Foundations.Algebra.Negacyclic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Pay-per-Bit Ajtai Ring Commitments, Strong Sampling Sets, and Module-SIS Binding

Formalizes the lattice commitment and norm-decomposition foundations of Neo and SuperNeo
([NguyenSetty2026], IACR ePrint 2026/242, Sections 2.2–2.3, 4, 7.5, and 8), built directly on top
of the canonical `Cslib.Crypto.moduleSISMap`, `Cslib.Crypto.ModuleSIS`, and `Cslib.Negacyclic`
spine.

## Scope

This module formalizes:

1. **Centered `ℓ_∞` norm and norm-preserving embeddings (Definition 3, Sections 2.2–2.3)**:
   proves centered triangle inequalities (`abs_valMinAbs_intCast_le`, `abs_valMinAbs_sub_le`,
   `abs_valMinAbs_sum_le`) alongside Mathlib's `ZMod.valMinAbs_natAbs_eq_min`, and
   proves exact norm preservation for both the SuperNeo packed embedding (`packNegacyclic`) and the
   Neo SIMD embedding (`neoEmbed`) relative to `ModuleSIS.inInfNormBound` and `SIS.inInfNormBound`.
2. **Signed base-`b` decomposition `split_b` and pay-per-bit Ajtai commitments (Section 2.3,
   Section 4, Section 7.5)**:
   defines computable sign-preserving base-`b` digit decomposition `signedDigit`, `splitIntVec`, and
   `splitZModVec`, proves exact reconstruction (`sum_pow_mul_signedDigit`, `sum_pow_smul_splitZMod`)
   and strict digit norm bounds (`abs_signedDigit_lt`, `valMinAbs_splitZMod_lt`), packages the
   module-homomorphic Ajtai commitment `ajtaiCommit` / `ajtaiCommitLin` directly over
   `Cslib.Crypto.moduleSISMap`, proves exact equivalence with `expandModuleMatrix` and
   `Cslib.Crypto.ajtaiHash`, and proves the pay-per-bit `w`-bit signed decomposition identity
   (`ajtaiCommit_payPerBit_decomp`).
3. **Strong sampling sets and expansion factors (Definition 6, Theorem 5)**:
   defines `StrongSamplingSet` over `Negacyclic (ZMod q) d`, proves Theorem 5's `X^d + 1`
   expansion-factor bound `T = d * M` directly from `Cslib.abs_negacyclicMul_le`
   (`expansion_bound_negacyclic`), and proves the exact `Π_RLC` linear-combination norm bound
   `(K + k) * T * (b - 1) < B` (`combineCEWitness_norm_lt_of_strongSamplingSet`).
4. **Ajtai `B`-binding and `(B, C)`-relaxed binding reductions to canonical `ModuleSIS`
   (Definitions 7–8, Theorem 6)**:
   proves deterministic collision-to-Module-SIS reductions for `B`-binding (`2 * B` / `2 * (B - 1)`)
   and `(B, C)`-relaxed binding (`4 * T * B` / `4 * T * (B - 1)`, specializing at `2 * B` to
   Section 8's `8 * T * B`), together with fixed-instance game advantage bounds directly against
   `Cslib.Crypto.moduleSISExperiment` (`ajtaiBindingAdvantage_le_moduleSISAdvantage`,
   `ajtaiRelaxedBindingAdvantage_le_moduleSISAdvantage`).
5. **Concrete Section 8 parameter verification (Section 8, p. 34)**:
   verifies the exact arithmetic side conditions (`nF = d * nR`, `nF + npad = 2 ^ s`, `B = b ^ k`,
   `(K + k) * T * (b - 1) < B`, and `8 * T * B < q / 2`) for Almost Goldilocks, Goldilocks, and
   Mersenne 61.

## Main definitions

* `Cslib.Crypto.Protocols.Neo.signedDigit`, `Cslib.Crypto.Protocols.Neo.splitZModVec`:
  computable signed base-`b` decomposition maps (`split_b`).
* `Cslib.Crypto.Protocols.Neo.ajtaiCommit`, `Cslib.Crypto.Protocols.Neo.ajtaiCommitLin`:
  `Negacyclic (ZMod q) d`-module homomorphic Ajtai commitments built directly on `moduleSISMap`.
* `Cslib.Crypto.Protocols.Neo.StrongSamplingSet`: strong sampling sets with invertible nonzero
  differences and `ℓ_∞` expansion factor `T`.
* `Cslib.Crypto.Protocols.Neo.IsBindingCollision`,
  `Cslib.Crypto.Protocols.Neo.IsRelaxedBindingCollision`,
  `Cslib.Crypto.Protocols.Neo.ajtaiBindingExperiment`,
  `Cslib.Crypto.Protocols.Neo.ajtaiRelaxedBindingExperiment`,
  `Cslib.Crypto.Protocols.Neo.bindingToModuleSIS`,
  `Cslib.Crypto.Protocols.Neo.relaxedBindingToModuleSIS`: Ajtai ring binding games and
  Module-SIS reductions.
* `Cslib.Crypto.Protocols.Neo.SuperNeoConcreteParams`,
  `Cslib.Crypto.Protocols.Neo.almostGoldilocksParams`,
  `Cslib.Crypto.Protocols.Neo.goldilocksParams`,
  `Cslib.Crypto.Protocols.Neo.mersenne61Params`: Section 8 concrete parameter sets.

## Main results

* `Cslib.Crypto.Protocols.Neo.abs_valMinAbs_sub_le`,
  `Cslib.Crypto.Protocols.Neo.abs_valMinAbs_sum_le`,
  `Cslib.Crypto.Protocols.Neo.inInfNormBound_packNegacyclic_iff`,
  `Cslib.Crypto.Protocols.Neo.inInfNormBound_neoEmbed_iff`: Definition 3 norm bounds and
  norm preservation of Neo and SuperNeo embeddings.
* `Cslib.Crypto.Protocols.Neo.sum_pow_smul_splitZModVec`,
  `Cslib.Crypto.Protocols.Neo.valMinAbs_splitZModVec_lt`,
  `Cslib.Crypto.Protocols.Neo.ajtaiCommit_payPerBit_decomp`: signed decomposition completeness and
  pay-per-bit Ajtai commitment scaling.
* `Cslib.Crypto.Protocols.Neo.expansion_bound_negacyclic`,
  `Cslib.Crypto.Protocols.Neo.combineCEWitness_norm_lt_of_strongSamplingSet`: Theorem 5 expansion
  factor for `X^d + 1` and linear-combination norm bound.
* `Cslib.Crypto.Protocols.Neo.isBindingCollision_to_moduleSIS`,
  `Cslib.Crypto.Protocols.Neo.isRelaxedBindingCollision_to_moduleSIS`,
  `Cslib.Crypto.Protocols.Neo.ajtaiBindingAdvantage_le_moduleSISAdvantage`,
  `Cslib.Crypto.Protocols.Neo.ajtaiRelaxedBindingAdvantage_le_moduleSISAdvantage`,
  `Cslib.Crypto.Protocols.Neo.isPPT_bindingToModuleSIS`,
  `Cslib.Crypto.Protocols.Neo.isPPT_relaxedBindingToModuleSIS`,
  `Cslib.Crypto.Protocols.Neo.ajtaiBindingAdvantage_negligible_of_moduleSIS`,
  `Cslib.Crypto.Protocols.Neo.ajtaiRelaxedBindingAdvantage_negligible_of_moduleSIS`: Theorem 6
  `B`-binding and `(B, C)`-relaxed binding reductions, uniform strict-PPT certificates, and
  asymptotic `Negligible` security under canonical `ModuleSIS`.
* `Cslib.Crypto.Protocols.Neo.almostGoldilocksParams_valid`,
  `Cslib.Crypto.Protocols.Neo.goldilocksParams_valid`,
  `Cslib.Crypto.Protocols.Neo.mersenne61Params_valid`: verified Section 8 parameter bounds.

## References

* [W. Nguyen and S. Setty, *Neo and SuperNeo: Post-quantum folding with pay-per-bit costs over
  small fields*][NguyenSetty2026], CRYPTO 2026 (IACR ePrint 2026/242), Sections 2.2–2.3, 4, 7.5, 8.
* [M. Ajtai, *Generating Hard Instances of Lattice Problems*][Ajtai1996].
* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module
  lattices*][LangloisStehle2015].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Neo

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Section 1: Centered `ℓ_∞` Norm and Norm-Preserving Embeddings (Definition 3) -/

section CenteredNorm

/-- The centered integer lift of any cast `(m : ZMod q)` never exceeds `|m|` in magnitude. -/
theorem abs_valMinAbs_intCast_le {q : ℕ} (m : ℤ) :
    |((m : ZMod q)).valMinAbs| ≤ |m| := by
  cases q with
  | zero =>
    exact le_rfl
  | succ q' =>
    have : NeZero (q' + 1) := inferInstance
    have hle : ((m : ZMod (q' + 1)).valMinAbs).natAbs ≤ m.natAbs := by
      have h1 := ZMod.natAbs_valMinAbs_le (m : ZMod (q' + 1))
      have hdiv : ((q' + 1 : ℕ) : ℤ) ∣ m - ((m : ZMod (q' + 1)).valMinAbs) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
      rcases hdiv with ⟨k, hk⟩
      push_cast at hk
      have hval : (m : ZMod (q' + 1)).valMinAbs = m - (q' + 1 : ℤ) * k := by linarith
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hval]
      · have hq : (q' + 1 : ℤ) ≤ |(q' + 1 : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
        have htri : |(q' + 1 : ℤ) * k| ≤ |m| + |(m : ZMod (q' + 1)).valMinAbs| := by
          have : (q' + 1 : ℤ) * k = m - (m : ZMod (q' + 1)).valMinAbs := by linarith
          rw [this]
          exact abs_sub _ _
        have h2 : 2 * ((m : ZMod (q' + 1)).valMinAbs).natAbs ≤ q' + 1 := by omega
        have h2z : 2 * |(m : ZMod (q' + 1)).valMinAbs| ≤ (q' + 1 : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast h2
        have hmabs : |(m : ZMod (q' + 1)).valMinAbs| ≤ |m| := by linarith
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hmabs
        exact_mod_cast hmabs
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact Nat.cast_le.mpr hle

/-- Difference triangle inequality for centered `ℓ_∞` norms in `ZMod q`. -/
theorem abs_valMinAbs_sub_le {q : ℕ} (a b : ZMod q) :
    |(a - b).valMinAbs| ≤ |a.valMinAbs| + |b.valMinAbs| := by
  calc |(a - b).valMinAbs|
      = |(((a.valMinAbs - b.valMinAbs : ℤ) : ZMod q)).valMinAbs| := by
        rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    _ ≤ |a.valMinAbs - b.valMinAbs| := abs_valMinAbs_intCast_le _
    _ ≤ |a.valMinAbs| + |b.valMinAbs| := abs_sub _ _

/-- Finite-sum triangle inequality for centered `ℓ_∞` norms in `ZMod q`. -/
theorem abs_valMinAbs_sum_le {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    |(∑ i ∈ s, f i).valMinAbs| ≤ ∑ i ∈ s, |(f i).valMinAbs| := by
  calc |(∑ i ∈ s, f i).valMinAbs|
      = |(((∑ i ∈ s, (f i).valMinAbs : ℤ) : ZMod q)).valMinAbs| := by
        rw [Int.cast_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ => (ZMod.coe_valMinAbs (f i)).symm
    _ ≤ |∑ i ∈ s, (f i).valMinAbs| := abs_valMinAbs_intCast_le _
    _ ≤ ∑ i ∈ s, |(f i).valMinAbs| := Finset.abs_sum_le_sum_abs _ _

/-- **Norm preservation of SuperNeo's `packNegacyclic` embedding**
([NguyenSetty2026], Section 2.3, p. 15): packing `z : Fin (nR * d) → ZMod q` into
`Fin nR → Negacyclic (ZMod q) d` preserves `ℓ_∞` bounds identically. -/
@[simp]
theorem inInfNormBound_packNegacyclic_iff {q nR d β : ℕ} (z : Fin (nR * d) → ZMod q) :
    ModuleSIS.inInfNormBound β (fun j => (packNegacyclic z j).coeffs) ↔
      SIS.inInfNormBound β z := by
  rw [← ModuleSIS.inInfNormBound_flattenPolyVec_iff]
  change SIS.inInfNormBound β (unpackNegacyclic (packNegacyclic z)) ↔ _
  rw [unpackNegacyclic_packNegacyclic]

/-- **Norm preservation of Neo's `neoEmbed` SIMD embedding**
([NguyenSetty2026], Section 2.2, p. 14): packing `d` vectors `zs : Fin d → Fin n → ZMod q` along
coefficient slots preserves `ℓ_∞` bounds identically. -/
@[simp]
theorem inInfNormBound_neoEmbed_iff {q d n β : ℕ} (zs : Fin d → Fin n → ZMod q) :
    ModuleSIS.inInfNormBound β (fun i => (neoEmbed zs i).coeffs) ↔
      ∀ ℓ : Fin d, SIS.inInfNormBound β (zs ℓ) := by
  simp only [ModuleSIS.inInfNormBound, SIS.inInfNormBound, neoEmbed_coeffs]
  exact ⟨fun h ℓ i => h i ℓ, fun h i ℓ => h ℓ i⟩

end CenteredNorm

/-! ### Section 2: Signed Base-`b` Decomposition (`split_b`) and Pay-per-Bit Ajtai Commitments -/

section DecompositionAndAjtai

/-- Standard unsigned base-`b` reconstruction on `ℕ`: for `n < b^k`,
`∑ i : Fin k, b^i * ((n / b^i) % b) = n`. -/
private theorem sum_base_digits_nat (b : ℕ) :
    ∀ k n : ℕ, n < b ^ k → ∑ i : Fin k, b ^ i.val * ((n / b ^ i.val) % b) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | k + 1, n, hn => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, one_mul, Fin.val_succ]
    have hlt : n / b < b ^ k := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    have hih := sum_base_digits_nat b k (n / b) hlt
    have hshift : ∑ i : Fin k, b ^ (i.val + 1) * (n / b ^ (i.val + 1) % b) =
        b * ∑ i : Fin k, b ^ i.val * ((n / b) / b ^ i.val % b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm b (b ^ i.val)]
      ring
    rw [hshift, hih, add_comm]
    exact Nat.div_add_mod n b

/-- Computable sign-preserving base-`b` digit `i` of an integer `x`:
if `0 ≤ x`, returns `((x.natAbs / b^i) % b : ℤ)`, else its negation
([NguyenSetty2026], Section 4, p. 19). -/
def signedDigit (b : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  if 0 ≤ x then ((x.natAbs / b ^ i) % b : ℤ) else -((x.natAbs / b ^ i) % b : ℤ)

@[simp, scoped grind =]
theorem signedDigit_zero (b i : ℕ) : signedDigit b 0 i = 0 := by
  simp [signedDigit]

/-- Every digit of `signedDigit b x` satisfies `|signedDigit b x i| < b` for `0 < b`. -/
theorem abs_signedDigit_lt {b : ℕ} (hb : 0 < b) (x : ℤ) (i : ℕ) :
    |signedDigit b x i| < b := by
  unfold signedDigit
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_lt.mpr (Nat.mod_lt _ hb)
  · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_lt.mpr (Nat.mod_lt _ hb)

/-- Exact integer reconstruction of `signedDigit`: for `|x| < b^k`,
`∑ i : Fin k, b^i * signedDigit b x i = x`. -/
theorem sum_pow_mul_signedDigit {b k : ℕ} {x : ℤ} (hx : |x| < (b : ℤ) ^ k) :
    ∑ i : Fin k, (b : ℤ) ^ i.val * signedDigit b x i.val = x := by
  have hnat : x.natAbs < b ^ k := by
    have h1 : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
    exact_mod_cast h1.symm ▸ hx
  have hsum : (∑ i : Fin k, (b : ℤ) ^ i.val * ((x.natAbs / b ^ i.val) % b : ℤ)) =
      (x.natAbs : ℤ) := by
    exact_mod_cast sum_base_digits_nat b k x.natAbs hnat
  unfold signedDigit
  split_ifs with h0
  · rw [hsum, Int.natAbs_of_nonneg h0]
  · simp_rw [mul_neg, Finset.sum_neg_distrib, hsum]
    have hneg : x < 0 := lt_of_not_ge h0
    omega

/-- Coordinatewise signed base-`b` decomposition `split_b` on vectors over `ZMod q`
([NguyenSetty2026], Section 4 & Section 7.5, pp. 19, 33). -/
def splitZModVec {q m : ℕ} (b k : ℕ) (z : Fin m → ZMod q) : Fin k → Fin m → ZMod q :=
  fun i j => (signedDigit b (z j).valMinAbs i.val : ZMod q)

/-- Every decomposed slice of `splitZModVec` has strict `ℓ_∞` norm `< b` when `0 < b`. -/
theorem valMinAbs_splitZModVec_lt {q m b k : ℕ} (hb : 0 < b) (z : Fin m → ZMod q)
    (i : Fin k) (j : Fin m) :
    |(splitZModVec b k z i j).valMinAbs| < b :=
  lt_of_le_of_lt (abs_valMinAbs_intCast_le _) (abs_signedDigit_lt hb _ _)

/-- Exact recombination of `splitZModVec`: if every coordinate of `z` has `|(z j).valMinAbs| < b^k`,
then `∑ i : Fin k, ((b : ZMod q) ^ i.val) • splitZModVec b k z i = z`. -/
theorem sum_pow_smul_splitZModVec {q m b k : ℕ} {z : Fin m → ZMod q}
    (hz : ∀ j, |(z j).valMinAbs| < (b : ℤ) ^ k) :
    ∑ i : Fin k, ((b : ZMod q) ^ i.val) • splitZModVec b k z i = z := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, splitZModVec]
  have hcast : ∑ i : Fin k, (b : ZMod q) ^ i.val * (signedDigit b (z j).valMinAbs i.val : ZMod q) =
      (((∑ i : Fin k, (b : ℤ) ^ i.val * signedDigit b (z j).valMinAbs i.val : ℤ)) : ZMod q) := by
    push_cast
    rfl
  rw [hcast, sum_pow_mul_signedDigit (hz j), ZMod.coe_valMinAbs]

/-- Ring-vector Ajtai commitment `c = A *ᵥ z` over `Negacyclic (ZMod q) d`
([NguyenSetty2026], Definition 8, p. 20), built directly on `Cslib.Crypto.moduleSISMap`. -/
def ajtaiCommit {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin nR → Negacyclic (ZMod q) d) : Fin κ → Negacyclic (ZMod q) d :=
  A *ᵥ z

/-- `ajtaiCommit` packaged as a `Negacyclic (ZMod q) d`-module homomorphism
([NguyenSetty2026], Theorem 6, p. 20), plugging directly into `CCSRel` and `CERel`. -/
def ajtaiCommitLin {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)) :
    (Fin nR → Negacyclic (ZMod q) d) →ₗ[Negacyclic (ZMod q) d]
      (Fin κ → Negacyclic (ZMod q) d) :=
  Matrix.mulVecLin A

@[simp, scoped grind =]
theorem ajtaiCommitLin_apply {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin nR → Negacyclic (ZMod q) d) :
    ajtaiCommitLin A z = ajtaiCommit A z := rfl

/-- Exact bridge between `ajtaiCommit` and canonical `Cslib.Crypto.moduleSISMap`. -/
theorem ajtaiCommit_coeffs_eq_moduleSISMap {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin nR → Negacyclic (ZMod q) d) :
    (fun i => (ajtaiCommit A z i).coeffs) =
      moduleSISMap (A.map Negacyclic.coeffs) (fun j => (z j).coeffs) := by
  funext i
  simp only [ajtaiCommit, Matrix.mulVec, dotProduct, Negacyclic.coeffs_sum, Negacyclic.coeffs_mul,
    moduleSISMap, Matrix.map_apply]

/-- `ajtaiCommit A z = 0` iff `moduleSISMap (A.map coeffs) (coeffs ∘ z) = 0`. -/
@[simp, scoped grind =]
theorem ajtaiCommit_eq_zero_iff_moduleSISMap {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin nR → Negacyclic (ZMod q) d) :
    ajtaiCommit A z = 0 ↔
      moduleSISMap (A.map Negacyclic.coeffs) (fun j => (z j).coeffs) = 0 := by
  rw [← ajtaiCommit_coeffs_eq_moduleSISMap]
  simp only [funext_iff, Pi.zero_apply, Negacyclic.ext_iff, Negacyclic.coeffs_zero]

/-- Flattening `ajtaiCommit A z` equals multiplying `expandModuleMatrix (A.map coeffs)` by
`unpackNegacyclic z` (and hence `ajtaiHash` on centered lifts). -/
theorem unpackNegacyclic_ajtaiCommit {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin nR → Negacyclic (ZMod q) d) :
    unpackNegacyclic (ajtaiCommit A z) =
      expandModuleMatrix (A.map Negacyclic.coeffs) *ᵥ unpackNegacyclic z := by
  rw [unpackNegacyclic, ajtaiCommit_coeffs_eq_moduleSISMap, ← expandModuleMatrix_mulVec]
  rfl

/-- Bridge to canonical `Cslib.Crypto.ajtaiHash`: committing to `z` equals `ajtaiHash` on the
expanded module matrix applied to the centered lift of `unpackNegacyclic z`. -/
theorem unpackNegacyclic_ajtaiCommit_eq_ajtaiHash {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin nR → Negacyclic (ZMod q) d) :
    unpackNegacyclic (ajtaiCommit A z) =
      ajtaiHash (expandModuleMatrix (A.map Negacyclic.coeffs))
        (SIS.liftCentered (unpackNegacyclic z)) := by
  rw [unpackNegacyclic_ajtaiCommit, ajtaiHash, SIS.intCast_comp_liftCentered]

/-- **Pay-per-bit Ajtai commitment decomposition** ([NguyenSetty2026], Section 2.3, pp. 15–16):
any `w`-bit signed witness vector `z` (`|(z p).valMinAbs| < 2^w`) decomposes into `w` ternary
signed-bit vectors `z_i = splitZModVec 2 w z i` (each with `|z_i| ≤ 1`) whose Ajtai commitments
recombine linearly with powers of `2`. In particular, for `w = 1` (binary/ternary witnesses),
committing reduces to a single pass of rotation-column additions without general multiplications. -/
theorem ajtaiCommit_payPerBit_decomp {κ nR d q w : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d))
    (z : Fin (nR * d) → ZMod q)
    (hz : ∀ p, |(z p).valMinAbs| < (2 : ℤ) ^ w) :
    ajtaiCommit A (packNegacyclic z) =
      ∑ i : Fin w, ((2 : ZMod q) ^ i.val) •
        ajtaiCommit A (packNegacyclic (splitZModVec 2 w z i)) ∧
      ∀ i p, |(splitZModVec 2 w z i p).valMinAbs| ≤ 1 := by
  refine ⟨?_, fun i p => by
    have hlt := valMinAbs_splitZModVec_lt (b := 2) (k := w) (by omega) z i p
    omega⟩
  have hrec := sum_pow_smul_splitZModVec hz
  have hpack : packNegacyclic z =
      ∑ i : Fin w, ((2 : ZMod q) ^ i.val) • packNegacyclic (splitZModVec 2 w z i) := by
    conv_lhs => rw [← hrec]
    funext j
    ext ℓ
    simp only [packNegacyclic, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_sum,
      Negacyclic.coeffs_smul, Finset.sum_apply, Pi.smul_apply, unflattenPolyVec, Nat.cast_ofNat]
  rw [hpack]
  have hsmul (c : ZMod q) (v : Fin nR → Negacyclic (ZMod q) d) :
      ajtaiCommit A (c • v) = c • ajtaiCommit A v := by
    change A *ᵥ (c • v) = c • (A *ᵥ v)
    rw [← algebraMap_smul (Negacyclic (ZMod q) d), Matrix.mulVec_smul, algebraMap_smul]
  rw [ajtaiCommit, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => hsmul _ _

end DecompositionAndAjtai

/-! ### Section 3: Strong Sampling Sets and Expansion Factors (Definition 6 & Theorem 5) -/

section StrongSampling

/-- A **strong sampling set** `C ⊆ Negacyclic (ZMod q) d` with expansion factor `T`
([NguyenSetty2026], Definition 6, p. 19): every nonzero difference `a - b` (`a, b ∈ C`) is
invertible in `Negacyclic (ZMod q) d`, and multiplying by any `ρ ∈ C` expands centered `ℓ_∞` norms
by at most `T`. -/
structure StrongSamplingSet (q d : ℕ) (C : Finset (Negacyclic (ZMod q) d)) (T : ℕ) : Prop where
  /-- Distinct challenges in `C` have invertible difference. -/
  diff_isUnit : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → IsUnit (a - b)
  /-- Multiplication by any `ρ ∈ C` expands centered `ℓ_∞` norms by at most `T`. -/
  expansion_le : ∀ ρ ∈ C, ∀ v : Negacyclic (ZMod q) d, ∀ β : ℕ,
    (∀ i, |(v.coeffs i).valMinAbs| ≤ β) →
    ∀ i, |((ρ * v).coeffs i).valMinAbs| ≤ T * β

/-- **Theorem 5 (Expansion factor for `X^d + 1`)** ([NguyenSetty2026], Section 4, p. 20):
for the power-of-two cyclotomic `Φ(X) = X^d + 1`, multiplying by `ρ` with `‖ρ‖_∞ ≤ M` expands
centered `ℓ_∞` norms by at most `T = d * M` (without the extra factor of `2`), proved directly
from `Cslib.abs_negacyclicMul_le`. -/
theorem expansion_bound_negacyclic {q d M β : ℕ}
    {ρ v : Negacyclic (ZMod q) d}
    (hρ : ∀ i, |(ρ.coeffs i).valMinAbs| ≤ M)
    (hv : ∀ i, |(v.coeffs i).valMinAbs| ≤ β) (i : Fin d) :
    |((ρ * v).coeffs i).valMinAbs| ≤ (d * M : ℕ) * β := by
  have hcast : (ρ * v).coeffs i =
      ((negacyclicMul (fun j => (ρ.coeffs j).valMinAbs)
        (fun j => (v.coeffs j).valMinAbs) i : ℤ) : ZMod q) := by
    have hmap := congrFun (map_negacyclicMul (Int.castRingHom (ZMod q))
      (fun j => (ρ.coeffs j).valMinAbs) (fun j => (v.coeffs j).valMinAbs)) i
    have hρc : (Int.castRingHom (ZMod q) ∘ fun j => (ρ.coeffs j).valMinAbs) = ρ.coeffs :=
      funext fun j => ZMod.coe_valMinAbs (ρ.coeffs j)
    have hvc : (Int.castRingHom (ZMod q) ∘ fun j => (v.coeffs j).valMinAbs) = v.coeffs :=
      funext fun j => ZMod.coe_valMinAbs (v.coeffs j)
    rw [hρc, hvc] at hmap
    exact hmap.symm
  rw [hcast]
  calc |((negacyclicMul (fun j => (ρ.coeffs j).valMinAbs)
          (fun j => (v.coeffs j).valMinAbs) i : ℤ) : ZMod q).valMinAbs|
      ≤ |negacyclicMul (fun j => (ρ.coeffs j).valMinAbs)
          (fun j => (v.coeffs j).valMinAbs) i| := abs_valMinAbs_intCast_le _
    _ ≤ (d : ℤ) * M * β := abs_negacyclicMul_le hρ hv i
    _ = ((d * M : ℕ) : ℤ) * β := by push_cast; ring

/-- Multiplying by a difference `Δ = ρ₁ - ρ₂` (`ρ₁, ρ₂ ∈ C`) expands centered `ℓ_∞` norms by at
most `2 * T`. -/
theorem diff_expansion_le_of_strongSamplingSet {q d T β : ℕ}
    {C : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C T)
    {ρ₁ ρ₂ : Negacyclic (ZMod q) d} (hρ₁ : ρ₁ ∈ C) (hρ₂ : ρ₂ ∈ C)
    (v : Negacyclic (ZMod q) d) (hv : ∀ i, |(v.coeffs i).valMinAbs| ≤ β) (i : Fin d) :
    |(((ρ₁ - ρ₂) * v).coeffs i).valMinAbs| ≤ (2 * T : ℕ) * β := by
  have hsub : ((ρ₁ - ρ₂) * v).coeffs i = (ρ₁ * v).coeffs i - (ρ₂ * v).coeffs i := by
    rw [sub_mul, Negacyclic.coeffs_sub, Pi.sub_apply]
  rw [hsub]
  have h1 := hC.expansion_le ρ₁ hρ₁ v β hv i
  have h2 := hC.expansion_le ρ₂ hρ₂ v β hv i
  calc |((ρ₁ * v).coeffs i - (ρ₂ * v).coeffs i).valMinAbs|
      ≤ |((ρ₁ * v).coeffs i).valMinAbs| + |((ρ₂ * v).coeffs i).valMinAbs| :=
        abs_valMinAbs_sub_le _ _
    _ ≤ (T : ℤ) * β + (T : ℤ) * β := add_le_add h1 h2
    _ = ((2 * T : ℕ) : ℤ) * β := by push_cast; ring

/-- **Norm bound for `Π_RLC` linear combinations** ([NguyenSetty2026], Definition 22 & Lemma 11,
pp. 29, 48): if `ρ_i ∈ C` for a strong sampling set with expansion factor `T`, each `z_i` has
`ℓ_∞` norm `< b`, and `ℓ * T * (b - 1) < B`, then `combineCEWitness ρ zs` has `ℓ_∞` norm `< B`. -/
theorem combineCEWitness_norm_lt_of_strongSamplingSet {q nR d ℓ T b B : ℕ}
    {C : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C T)
    (ρ : Fin ℓ → Negacyclic (ZMod q) d) (hρ : ∀ i, ρ i ∈ C)
    (zs : Fin ℓ → Fin (nR * d) → ZMod q)
    (hz : ∀ i p, |(zs i p).valMinAbs| < b)
    (hB : ℓ * T * (b - 1) < B) :
    ∀ p, |(combineCEWitness ρ zs p).valMinAbs| < B := by
  intro p
  obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  have hval : combineCEWitness ρ zs (finProdFinEquiv (j, r)) =
      ∑ i : Fin ℓ, (ρ i * packNegacyclic (zs i) j).coeffs r := by
    simp only [combineCEWitness, unpackNegacyclic, flattenPolyVec_apply, Finset.sum_apply,
      Negacyclic.coeffs_sum, Pi.smul_apply, smul_eq_mul]
  rw [hval]
  have hterm (i : Fin ℓ) : |((ρ i * packNegacyclic (zs i) j).coeffs r).valMinAbs| ≤
      (T : ℤ) * (b - 1 : ℕ) := by
    refine hC.expansion_le (ρ i) (hρ i) (packNegacyclic (zs i) j) (b - 1) ?_ r
    intro s
    have hlt := hz i (finProdFinEquiv (j, s))
    simp only [packNegacyclic, Negacyclic.coeffs_ofCoeffs, unflattenPolyVec]
    omega
  calc |(∑ i : Fin ℓ, (ρ i * packNegacyclic (zs i) j).coeffs r).valMinAbs|
      ≤ ∑ i : Fin ℓ, |((ρ i * packNegacyclic (zs i) j).coeffs r).valMinAbs| :=
        abs_valMinAbs_sum_le _ _
    _ ≤ ∑ _i : Fin ℓ, ((T : ℤ) * (b - 1 : ℕ)) := Finset.sum_le_sum fun i _ => hterm i
    _ = ((ℓ * T * (b - 1) : ℕ) : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ < B := Nat.cast_lt.mpr hB

end StrongSampling

/-! ### Section 4: Ajtai `B`-Binding & `(B, C)`-Relaxed Binding via Module-SIS (Theorem 6) -/

section BindingReductions

/-- Centered integer lift of a `Negacyclic (ZMod q) d` vector into `Fin nR → Fin d → ℤ`. -/
def liftRingVec {nR d q : ℕ} (z : Fin nR → Negacyclic (ZMod q) d) : Fin nR → Fin d → ℤ :=
  fun j ℓ => ((z j).coeffs ℓ).valMinAbs

@[simp, scoped grind =]
theorem intCast_liftRingVec {nR d q : ℕ} (z : Fin nR → Negacyclic (ZMod q) d) (j : Fin nR)
    (ℓ : Fin d) :
    ((liftRingVec z j ℓ : ℤ) : ZMod q) = (z j).coeffs ℓ :=
  ZMod.coe_valMinAbs _

/-- `liftRingVec z = 0` iff `z = 0`. -/
@[simp, scoped grind =]
theorem liftRingVec_eq_zero_iff {nR d q : ℕ} (z : Fin nR → Negacyclic (ZMod q) d) :
    liftRingVec z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext j; ext ℓ
    have hj := congrFun (congrFun h j) ℓ
    simp only [liftRingVec, Pi.zero_apply] at hj
    have := congrArg (Int.cast (R := ZMod q)) hj
    simpa only [ZMod.coe_valMinAbs, Int.cast_zero, Pi.zero_apply, Negacyclic.coeffs_zero] using this
  · rintro rfl
    funext j ℓ
    simp [liftRingVec, ZMod.valMinAbs_zero]

/-- A **`B`-binding collision** for Ajtai ring commitment matrix `A`
([NguyenSetty2026], Definition 7, p. 20): distinct vectors `z₁ ≠ z₂` with `‖z₁‖_∞, ‖z₂‖_∞ < B` and
`ajtaiCommit A z₁ = ajtaiCommit A z₂`. -/
def IsBindingCollision {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)) (B : ℕ)
    (z₁ z₂ : Fin nR → Negacyclic (ZMod q) d) : Prop :=
  z₁ ≠ z₂ ∧
  (∀ j ℓ, |((z₁ j).coeffs ℓ).valMinAbs| < B) ∧
  (∀ j ℓ, |((z₂ j).coeffs ℓ).valMinAbs| < B) ∧
  ajtaiCommit A z₁ = ajtaiCommit A z₂

instance {κ nR d q : ℕ} (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)) (B : ℕ)
    (z₁ z₂ : Fin nR → Negacyclic (ZMod q) d) : Decidable (IsBindingCollision A B z₁ z₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **Theorem 6(a) (`B`-binding to Module-SIS)** ([NguyenSetty2026], Section 4, p. 20):
every `B`-binding collision `(z₁, z₂)` yields a canonical `ModuleSIS.IsSolution` for
`A.map Negacyclic.coeffs` with `ℓ_∞` bound `2 * (B - 1)` (strictly `< 2 * B`). -/
theorem isBindingCollision_to_moduleSIS {κ nR d q B : ℕ}
    {A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)}
    {z₁ z₂ : Fin nR → Negacyclic (ZMod q) d}
    (h : IsBindingCollision A B z₁ z₂) :
    ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (2 * (B - 1))
      (liftRingVec z₁ - liftRingVec z₂) := by
  obtain ⟨hne, hz₁, hz₂, hcomm⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hsub
    apply hne
    funext j; ext ℓ
    have h0 := congrFun (congrFun hsub j) ℓ
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, liftRingVec] at h0
    have := congrArg (Int.cast (R := ZMod q)) h0
    simpa only [ZMod.coe_valMinAbs] using this
  · intro j ℓ
    have h1 := hz₁ j ℓ
    have h2 := hz₂ j ℓ
    simp only [Pi.sub_apply, liftRingVec]
    have htri := abs_sub ((z₁ j).coeffs ℓ).valMinAbs ((z₂ j).coeffs ℓ).valMinAbs
    omega
  · have hcast : (fun j ℓ => ((liftRingVec z₁ - liftRingVec z₂) j ℓ : ZMod q)) =
        fun j => (z₁ j - z₂ j).coeffs := by
      funext j ℓ
      simp [liftRingVec]
    rw [hcast]
    have hzero : ajtaiCommit A (z₁ - z₂) = 0 := by
      rw [ajtaiCommit, Matrix.mulVec_sub]
      change ajtaiCommit A z₁ - ajtaiCommit A z₂ = 0
      rw [hcomm, sub_self]
    exact (ajtaiCommit_eq_zero_iff_moduleSISMap A (z₁ - z₂)).mp hzero

/-- Membership in the difference set `C - C`. -/
def InDiffSet {q d : ℕ} (C : Finset (Negacyclic (ZMod q) d)) (Δ : Negacyclic (ZMod q) d) : Prop :=
  ∃ ρ₁ ∈ C, ∃ ρ₂ ∈ C, Δ = ρ₁ - ρ₂

instance {q d : ℕ} (C : Finset (Negacyclic (ZMod q) d)) (Δ : Negacyclic (ZMod q) d) :
    Decidable (InDiffSet C Δ) :=
  inferInstanceAs (Decidable (∃ _ ∈ C, ∃ _ ∈ C, _))

/-- A **`(B, C)`-relaxed binding collision** for Ajtai ring commitment matrix `A`
([NguyenSetty2026], Definition 7, p. 20): a commitment `c`, differences `Δ₁, Δ₂ ∈ C - C`, and
openings `z₁, z₂` with `‖z₁‖_∞, ‖z₂‖_∞ < B`, `Δ₁ • c = A z₁`, `Δ₂ • c = A z₂`, and
`Δ₁ • z₂ ≠ Δ₂ • z₁`. -/
def IsRelaxedBindingCollision {κ nR d q : ℕ}
    (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)) (B : ℕ)
    (C : Finset (Negacyclic (ZMod q) d))
    (c : Fin κ → Negacyclic (ZMod q) d)
    (Δ₁ Δ₂ : Negacyclic (ZMod q) d)
    (z₁ z₂ : Fin nR → Negacyclic (ZMod q) d) : Prop :=
  InDiffSet C Δ₁ ∧ InDiffSet C Δ₂ ∧
  Δ₁ • c = ajtaiCommit A z₁ ∧
  Δ₂ • c = ajtaiCommit A z₂ ∧
  (∀ j ℓ, |((z₁ j).coeffs ℓ).valMinAbs| < B) ∧
  (∀ j ℓ, |((z₂ j).coeffs ℓ).valMinAbs| < B) ∧
  Δ₁ • z₂ ≠ Δ₂ • z₁

instance {κ nR d q : ℕ} (A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)) (B : ℕ)
    (C : Finset (Negacyclic (ZMod q) d)) (c : Fin κ → Negacyclic (ZMod q) d)
    (Δ₁ Δ₂ : Negacyclic (ZMod q) d) (z₁ z₂ : Fin nR → Negacyclic (ZMod q) d) :
    Decidable (IsRelaxedBindingCollision A B C c Δ₁ Δ₂ z₁ z₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- **Theorem 6(b) (`(B, C)`-relaxed binding to Module-SIS)** ([NguyenSetty2026], Section 4, p. 20):
for any strong sampling set `C` with expansion factor `T`, every `(B, C)`-relaxed binding collision
`(c, Δ₁, Δ₂, z₁, z₂)` produces a canonical `ModuleSIS.IsSolution` for `A.map Negacyclic.coeffs`
with `ℓ_∞` bound `4 * T * (B - 1)` (strictly `< 4 * T * B`, specializing at `2 * B` to Section 8's
`8 * T * B`). -/
theorem isRelaxedBindingCollision_to_moduleSIS {κ nR d q B T : ℕ}
    {A : Matrix (Fin κ) (Fin nR) (Negacyclic (ZMod q) d)}
    {C : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C T)
    {c : Fin κ → Negacyclic (ZMod q) d}
    {Δ₁ Δ₂ : Negacyclic (ZMod q) d}
    {z₁ z₂ : Fin nR → Negacyclic (ZMod q) d}
    (h : IsRelaxedBindingCollision A B C c Δ₁ Δ₂ z₁ z₂) :
    ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (4 * T * (B - 1))
      (liftRingVec (Δ₁ • z₂ - Δ₂ • z₁)) := by
  obtain ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, hc₁, hc₂, hz₁, hz₂, hne⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, liftRingVec_eq_zero_iff, sub_eq_zero]
    exact hne
  · intro j ℓ
    have hle₁ : ∀ s, |((z₁ j).coeffs s).valMinAbs| ≤ (B - 1 : ℕ) := fun s => by
      have := hz₁ j s; omega
    have hle₂ : ∀ s, |((z₂ j).coeffs s).valMinAbs| ≤ (B - 1 : ℕ) := fun s => by
      have := hz₂ j s; omega
    have hd₁ := diff_expansion_le_of_strongSamplingSet hC ha₁ hb₁ (z₂ j) hle₂ ℓ
    have hd₂ := diff_expansion_le_of_strongSamplingSet hC ha₂ hb₂ (z₁ j) hle₁ ℓ
    have hsub : (((a₁ - b₁) • z₂ - (a₂ - b₂) • z₁) j).coeffs ℓ =
        ((a₁ - b₁) * z₂ j).coeffs ℓ - ((a₂ - b₂) * z₁ j).coeffs ℓ := by
      simp
    simp only [liftRingVec]
    rw [hsub]
    calc |(((a₁ - b₁) * z₂ j).coeffs ℓ - ((a₂ - b₂) * z₁ j).coeffs ℓ).valMinAbs|
        ≤ |(((a₁ - b₁) * z₂ j).coeffs ℓ).valMinAbs| +
            |(((a₂ - b₂) * z₁ j).coeffs ℓ).valMinAbs| := abs_valMinAbs_sub_le _ _
      _ ≤ ((2 * T : ℕ) : ℤ) * (B - 1 : ℕ) + ((2 * T : ℕ) : ℤ) * (B - 1 : ℕ) :=
          add_le_add hd₁ hd₂
      _ = ((4 * T * (B - 1) : ℕ) : ℤ) := by push_cast; ring
  · have hcast : (fun j ℓ => (liftRingVec ((a₁ - b₁) • z₂ - (a₂ - b₂) • z₁) j ℓ : ZMod q)) =
        fun j => (((a₁ - b₁) • z₂ - (a₂ - b₂) • z₁) j).coeffs := by
      funext j ℓ; exact intCast_liftRingVec _ j ℓ
    rw [hcast, ← ajtaiCommit_eq_zero_iff_moduleSISMap]
    change A *ᵥ ((a₁ - b₁) • z₂ - (a₂ - b₂) • z₁) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change (a₁ - b₁) • ajtaiCommit A z₂ - (a₂ - b₂) • ajtaiCommit A z₁ = 0
    rw [← hc₁, ← hc₂, smul_smul, smul_smul, mul_comm (a₁ - b₁) (a₂ - b₂), sub_self]

/-- Fixed-instance Ajtai `B`-binding experiment ([NguyenSetty2026], Definition 7, p. 20) over
uniform `A : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q)`. -/
noncomputable def ajtaiBindingExperiment (q : ℕ) [NeZero q] {κ nR d : ℕ} (B : ℕ)
    (F : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q) →
      ProbComp ((Fin nR → Negacyclic (ZMod q) d) × (Fin nR → Negacyclic (ZMod q) d))) :
    ProbComp Bool := do
  let A ← ProbComp.uniform (Matrix (Fin κ) (Fin nR) (Fin d → ZMod q))
  let (z₁, z₂) ← F A
  return decide (IsBindingCollision (A.map Negacyclic.ofCoeffs) B z₁ z₂)

/-- Module-SIS solver built from a `B`-binding collision finder. -/
def bindingToModuleSIS {κ nR d q : ℕ}
    (F : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q) →
      ProbComp ((Fin nR → Negacyclic (ZMod q) d) × (Fin nR → Negacyclic (ZMod q) d)))
    (A : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q)) : ProbComp (Fin nR → Fin d → ℤ) := do
  let (z₁, z₂) ← F A
  return liftRingVec z₁ - liftRingVec z₂

/-- **Game-level `B`-binding reduction to canonical `moduleSISExperiment`**
([NguyenSetty2026], Theorem 6, p. 20): every `B`-binding adversary's advantage is bounded above by
`bindingToModuleSIS F`'s advantage in `moduleSISExperiment q (2 * (B - 1))`. -/
theorem ajtaiBindingAdvantage_le_moduleSISAdvantage (q : ℕ) [NeZero q] {κ nR d : ℕ} (B : ℕ)
    (F : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q) →
      ProbComp ((Fin nR → Negacyclic (ZMod q) d) × (Fin nR → Negacyclic (ZMod q) d))) :
    Game.succProbability (ProbComp.eval (ajtaiBindingExperiment q B F)) ≤
      Game.succProbability
        (ProbComp.eval (moduleSISExperiment q (2 * (B - 1)) (bindingToModuleSIS F))) := by
  simp only [ajtaiBindingExperiment, moduleSISExperiment, bindingToModuleSIS, bind_assoc,
    ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun A _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨z₁, z₂⟩ _ => ?_
  have hmap : (A.map Negacyclic.ofCoeffs).map Negacyclic.coeffs = A := by
    ext i j ℓ; rfl
  by_cases h : IsBindingCollision (A.map Negacyclic.ofCoeffs) B z₁ z₂
  · have hsol := isBindingCollision_to_moduleSIS h
    rw [hmap] at hsol
    simp [Game.succProbability, h, hsol]
  · simp [Game.succProbability, h]

/-- Output tuple of a `(B, C)`-relaxed binding adversary: `(c, Δ₁, Δ₂, z₁, z₂)`. -/
structure RelaxedBindingOutput (κ nR d q : ℕ) where
  /-- Target commitment `c ∈ R_q^κ`. -/
  comm : Fin κ → Negacyclic (ZMod q) d
  /-- First challenge difference `Δ₁ ∈ C - C`. -/
  delta₁ : Negacyclic (ZMod q) d
  /-- Second challenge difference `Δ₂ ∈ C - C`. -/
  delta₂ : Negacyclic (ZMod q) d
  /-- First short relaxed opening `z₁`. -/
  open₁ : Fin nR → Negacyclic (ZMod q) d
  /-- Second short relaxed opening `z₂`. -/
  open₂ : Fin nR → Negacyclic (ZMod q) d

/-- Fixed-instance Ajtai `(B, C)`-relaxed binding experiment
([NguyenSetty2026], Definition 7, p. 20). -/
noncomputable def ajtaiRelaxedBindingExperiment (q : ℕ) [NeZero q] {κ nR d : ℕ} (B : ℕ)
    (C : Finset (Negacyclic (ZMod q) d))
    (F : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q) → ProbComp (RelaxedBindingOutput κ nR d q)) :
    ProbComp Bool := do
  let A ← ProbComp.uniform (Matrix (Fin κ) (Fin nR) (Fin d → ZMod q))
  let out ← F A
  return decide (IsRelaxedBindingCollision (A.map Negacyclic.ofCoeffs) B C
    out.comm out.delta₁ out.delta₂ out.open₁ out.open₂)

/-- Module-SIS solver built from a `(B, C)`-relaxed binding adversary. -/
def relaxedBindingToModuleSIS {κ nR d q : ℕ}
    (F : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q) → ProbComp (RelaxedBindingOutput κ nR d q))
    (A : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q)) : ProbComp (Fin nR → Fin d → ℤ) := do
  let out ← F A
  return liftRingVec (out.delta₁ • out.open₂ - out.delta₂ • out.open₁)

/-- **Game-level `(B, C)`-relaxed binding reduction to canonical `moduleSISExperiment`**
([NguyenSetty2026], Theorem 6, p. 20): for any strong sampling set `C` with expansion factor `T`,
every `(B, C)`-relaxed binding adversary's advantage is bounded above by
`relaxedBindingToModuleSIS F`'s advantage in `moduleSISExperiment q (4 * T * (B - 1))`. -/
theorem ajtaiRelaxedBindingAdvantage_le_moduleSISAdvantage (q : ℕ) [NeZero q] {κ nR d B T : ℕ}
    {C : Finset (Negacyclic (ZMod q) d)} (hC : StrongSamplingSet q d C T)
    (F : Matrix (Fin κ) (Fin nR) (Fin d → ZMod q) → ProbComp (RelaxedBindingOutput κ nR d q)) :
    Game.succProbability (ProbComp.eval (ajtaiRelaxedBindingExperiment q B C F)) ≤
      Game.succProbability
        (ProbComp.eval (moduleSISExperiment q (4 * T * (B - 1))
          (relaxedBindingToModuleSIS F))) := by
  simp only [ajtaiRelaxedBindingExperiment, moduleSISExperiment, relaxedBindingToModuleSIS,
    bind_assoc, ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun A _ =>
    Game.succProbability_bind_mono_on_support _ fun out _ => ?_
  have hmap : (A.map Negacyclic.ofCoeffs).map Negacyclic.coeffs = A := by
    ext i j ℓ; rfl
  by_cases h : IsRelaxedBindingCollision (A.map Negacyclic.ofCoeffs) B C
      out.comm out.delta₁ out.delta₂ out.open₁ out.open₂
  · have hsol := isRelaxedBindingCollision_to_moduleSIS hC h
    rw [hmap] at hsol
    simp [Game.succProbability, h, hsol]
  · simp [Game.succProbability, h]

/-! #### Uniform Strict-PPT Efficiency Certificates and Asymptotic Module-SIS Corollaries -/

/-- Family-level typed Ajtai `B`-binding collision finder for a `ModuleSISParams` family `M`. -/
abbrev AjtaiBindingFinder (M : ModuleSISParams) : Type :=
  (κ : ℕ) → Matrix (Fin (M.d κ)) (Fin (M.k κ)) (Fin (M.n κ) → ZMod (M.q κ)) →
    ProbComp ((Fin (M.k κ) → Negacyclic (ZMod (M.q κ)) (M.n κ)) ×
      (Fin (M.k κ) → Negacyclic (ZMod (M.q κ)) (M.n κ)))

/-- A typed Ajtai binding finder is uniform strict PPT when a single PPT machine reads `M.encInput`
and writes the framed pair `(ModuleSIS.encodeVec (liftRingVec p.1),
ModuleSIS.encodeVec (liftRingVec p.2))`. -/
def AjtaiBindingFinder.IsPPT {M : ModuleSISParams} (F : AjtaiBindingFinder M) : Prop :=
  IsPPTOn M.encInput (encProd encBits encBits) fun x =>
    (fun p => (ModuleSIS.encodeVec (liftRingVec p.1), ModuleSIS.encodeVec (liftRingVec p.2))) <$>
      F x.secParam x.matrix

private def subEncodedIntVecs (p : List Bool × List Bool) : List Bool :=
  encList encIntBin
    (((Decoder.list Decoder.intBin).decode p.1).zip
      ((Decoder.list Decoder.intBin).decode p.2) |>.map fun q => q.1 - q.2)

private theorem subEncodedIntVecs_encodeVec {k n : ℕ} (u v : Fin k → Fin n → ℤ) :
    subEncodedIntVecs (ModuleSIS.encodeVec u, ModuleSIS.encodeVec v) =
      ModuleSIS.encodeVec (u - v) := by
  simp only [subEncodedIntVecs, ModuleSIS.encodeVec, SIS.encodeVec, Decoder.decode_enc]
  refine congrArg (encList encIntBin) (List.ext_getElem (by simp) fun i h₁ _ => ?_)
  simp [flattenPolyVec]

/-- `bindingToModuleSIS` is a uniform strict PPT `ModuleSIS` solver whenever the typed Ajtai
binding finder `F` is uniform strict PPT. -/
theorem isPPT_bindingToModuleSIS {M : ModuleSISParams} {F : AjtaiBindingFinder M} (hF : F.IsPPT) :
    ModuleSISParams.Solver.IsPPT (fun κ => bindingToModuleSIS (F κ)) := by
  have _ := (Decoder.list Decoder.intBin).computableInPolyTime
  have hsub : ComputableInPolyTime subEncodedIntVecs (encProd encBits encBits) encBits := by
    unfold subEncodedIntVecs
    exact ComputableInPolyTime.encoding_comp (by realize_ppt)
  refine (hF.map hsub).congr fun x => ?_
  simp only [bindingToModuleSIS, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_comp, PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg ((F x.secParam x.matrix).eval.bind) (funext fun ⟨z₁, z₂⟩ => ?_)
  exact congrArg PMF.pure (subEncodedIntVecs_encodeVec (liftRingVec z₁) (liftRingVec z₂))

private theorem moduleSISExperiment_mono_bound (q : ℕ) [NeZero q] {d k n β₁ β₂ : ℕ}
    (hβ : β₁ ≤ β₂)
    (S : Matrix (Fin d) (Fin k) (Fin n → ZMod q) → ProbComp (Fin k → Fin n → ℤ)) :
    Game.succProbability (ProbComp.eval (moduleSISExperiment q β₁ S)) ≤
      Game.succProbability (ProbComp.eval (moduleSISExperiment q β₂ S)) := by
  simp only [moduleSISExperiment, ProbComp.eval_bind]
  refine Game.succProbability_bind_mono_on_support _ fun A _ =>
    Game.succProbability_bind_mono_on_support _ fun z _ => ?_
  by_cases h : ModuleSIS.IsSolution A β₁ z
  · have h2 : ModuleSIS.IsSolution A β₂ z :=
      ⟨h.1, fun j ℓ => (h.2.1 j ℓ).trans (by exact_mod_cast hβ), h.2.2⟩
    simp [Game.succProbability, h, h2]
  · simp [Game.succProbability, h]

/-- **Asymptotic `B`-binding under canonical `ModuleSIS`** ([NguyenSetty2026], Theorem 6(a),
p. 20): if `ModuleSIS M` holds and `2 * (B κ - 1) ≤ M.β κ`, then every uniform strict PPT Ajtai
binding finder has negligible advantage in `ajtaiBindingExperiment`. -/
theorem ajtaiBindingAdvantage_negligible_of_moduleSIS {M : ModuleSISParams}
    (B : ℕ → ℕ) (hB : ∀ κ, 2 * (B κ - 1) ≤ M.β κ) (hMSIS : ModuleSIS M)
    (F : AjtaiBindingFinder M) (hF : F.IsPPT) :
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval (ajtaiBindingExperiment (M.q κ) (B κ) (F κ))) :=
  negligible_of_le (hMSIS (fun κ => bindingToModuleSIS (F κ)) (isPPT_bindingToModuleSIS hF))
    fun κ => (ajtaiBindingAdvantage_le_moduleSISAdvantage (M.q κ) (B κ) (F κ)).trans
      (moduleSISExperiment_mono_bound (M.q κ) (hB κ) (bindingToModuleSIS (F κ)))

/-- Canonical residue-list encoding of a `Negacyclic (ZMod q) d` ring element. -/
def encodeNegacyclicResidues {q d : ℕ} (a : Negacyclic (ZMod q) d) : List ℕ :=
  List.ofFn fun i => (a.coeffs i).val

/-- Canonical residue-list encoding of a ring vector `Fin nR → Negacyclic (ZMod q) d`. -/
def encodeNegacyclicVecResidues {q nR d : ℕ} (v : Fin nR → Negacyclic (ZMod q) d) :
    List (List ℕ) :=
  List.ofFn fun j => encodeNegacyclicResidues (v j)

/-- Residue-list tuple encoding the four opening components `(delta₁, delta₂, open₁, open₂)` of a
`RelaxedBindingOutput`. -/
def encodeRelaxedOpening {κ nR d q : ℕ} (out : RelaxedBindingOutput κ nR d q) :
    List ℕ × List ℕ × List (List ℕ) × List (List ℕ) :=
  (encodeNegacyclicResidues out.delta₁, encodeNegacyclicResidues out.delta₂,
    encodeNegacyclicVecResidues out.open₁, encodeNegacyclicVecResidues out.open₂)

/-- Encoding on `(List ℕ × List ℕ × List (List ℕ) × List (List ℕ))` used by PPT relaxed-binding
adversaries. -/
abbrev encRelaxedOpening :
    (List ℕ × List ℕ × List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encProd (encList encNat)
    (encProd (encList encNat) (encProd (encList (encList encNat)) (encList (encList encNat))))

/-- Family-level typed Ajtai `(B, C)`-relaxed binding finder for a `ModuleSISParams` family `M`. -/
abbrev AjtaiRelaxedBindingFinder (M : ModuleSISParams) : Type :=
  (κ : ℕ) → Matrix (Fin (M.d κ)) (Fin (M.k κ)) (Fin (M.n κ) → ZMod (M.q κ)) →
    ProbComp (RelaxedBindingOutput (M.d κ) (M.k κ) (M.n κ) (M.q κ))

/-- A typed Ajtai relaxed-binding finder is uniform strict PPT when one PPT machine reads
`M.encInput` and outputs `encodeRelaxedOpening` under `encRelaxedOpening`. -/
def AjtaiRelaxedBindingFinder.IsPPT {M : ModuleSISParams}
    (F : AjtaiRelaxedBindingFinder M) : Prop :=
  IsPPTOn M.encInput encRelaxedOpening fun x => encodeRelaxedOpening <$> F x.secParam x.matrix

private def centeredResidue (z : ℤ) (q : ℕ) : ℤ :=
  let r : ℕ := (z % (q : ℤ)).toNat
  if r ≤ q / 2 then (r : ℤ) else (r : ℤ) - (q : ℤ)

private theorem centeredResidue_eq_valMinAbs {q : ℕ} [NeZero q] (z : ℤ) :
    centeredResidue z q = (z : ZMod q).valMinAbs := by
  have hnn : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hval : (z : ZMod q).val = (z % (q : ℤ)).toNat := by
    have h1 : ((z : ZMod q).val : ℤ) = z % (q : ℤ) := ZMod.val_intCast z
    omega
  simp only [centeredResidue, ZMod.valMinAbs_def_pos, hval, Int.toNat_of_nonneg hnn]

private def negacyclicCrossCoeff (n q : ℕ) (d₁ d₂ z₁ z₂ : List ℕ) (ℓ : ℕ) : ℤ :=
  centeredResidue
    (((List.range n).map fun s =>
      let idx := if s ≤ ℓ then ℓ - s else n + ℓ - s
      let term : ℤ :=
        ((d₁.getD idx 0 : ℕ) : ℤ) * ((z₂.getD s 0 : ℕ) : ℤ) -
          ((d₂.getD idx 0 : ℕ) : ℤ) * ((z₁.getD s 0 : ℕ) : ℤ)
      if s ≤ ℓ then term else -term).sum) q

private def relaxedCrossDiffList (k n q : ℕ)
    (o : List ℕ × List ℕ × List (List ℕ) × List (List ℕ)) : List ℤ :=
  (List.range (k * n)).map fun idx =>
    negacyclicCrossCoeff n q o.1 o.2.1
      (o.2.2.1.getD (idx / n) []) (o.2.2.2.getD (idx / n) []) (idx % n)

private theorem getD_ofFn_of_lt {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem negacyclicCrossCoeff_eq {q n : ℕ} [NeZero q]
    (d₁ d₂ z₁ z₂ : Negacyclic (ZMod q) n) (ℓ : Fin n) :
    negacyclicCrossCoeff n q (encodeNegacyclicResidues d₁) (encodeNegacyclicResidues d₂)
        (encodeNegacyclicResidues z₁) (encodeNegacyclicResidues z₂) ℓ.val =
      ((d₁ * z₂ - d₂ * z₁).coeffs ℓ).valMinAbs := by
  rw [negacyclicCrossCoeff, centeredResidue_eq_valMinAbs]
  congr 1
  have hcastSum :
      ((((List.range n).map fun s =>
        let idx := if s ≤ ℓ.val then ℓ.val - s else n + ℓ.val - s
        let term : ℤ :=
          (((encodeNegacyclicResidues d₁).getD idx 0 : ℕ) : ℤ) *
            (((encodeNegacyclicResidues z₂).getD s 0 : ℕ) : ℤ) -
          (((encodeNegacyclicResidues d₂).getD idx 0 : ℕ) : ℤ) *
            (((encodeNegacyclicResidues z₁).getD s 0 : ℕ) : ℤ)
        if s ≤ ℓ.val then term else -term).sum : ℤ) : ZMod q) =
      ∑ s : Fin n,
        (rotMatrix d₁.coeffs ℓ s * z₂.coeffs s - rotMatrix d₂.coeffs ℓ s * z₁.coeffs s) := by
    have hlistSum : ∀ (f : ℕ → ℤ), ((List.range n).map f).sum = ∑ s : Fin n, f s.val := fun f => by
      rw [← List.sum_ofFn, List.ofFn_eq_map, List.finRange_eq_pmap_range]
      simp [List.map_pmap]
    rw [hlistSum, Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : s.val < n := s.isLt
    simp only [rotMatrix, Matrix.of_apply]
    by_cases h : s.val ≤ ℓ.val
    · have hidx : ℓ.val - s.val < n := by omega
      simp only [h, ↓reduceIte, ↓reduceDIte, encodeNegacyclicResidues,
        getD_ofFn_of_lt _ _ hidx, getD_ofFn_of_lt _ _ hs,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hidx : n + ℓ.val - s.val < n := by omega
      simp only [h, ↓reduceIte, ↓reduceDIte, encodeNegacyclicResidues,
        getD_ofFn_of_lt _ _ hidx, getD_ofFn_of_lt _ _ hs,
        Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  rw [hcastSum, Finset.sum_sub_distrib]
  simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_mul, negacyclicMul,
    Matrix.mulVec, dotProduct]

private theorem encList_relaxedCrossDiffList_eq {κ nR d q : ℕ} [NeZero q]
    (out : RelaxedBindingOutput κ nR d q) :
    encList encIntBin (relaxedCrossDiffList nR d q (encodeRelaxedOpening out)) =
      ModuleSIS.encodeVec (liftRingVec (out.delta₁ • out.open₂ - out.delta₂ • out.open₁)) := by
  simp only [ModuleSIS.encodeVec, SIS.encodeVec]
  refine congrArg (encList encIntBin)
    (List.ext_getElem (by simp [relaxedCrossDiffList]) fun i hi _ => ?_)
  have hi' : i < nR * d := by simpa [relaxedCrossDiffList] using hi
  have hdPos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · simp at hi'
    · exact hpos
  have hj : i / d < nR := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hℓ : i % d < d := Nat.mod_lt i hdPos
  have hsymm : finProdFinEquiv.symm ⟨i, hi'⟩ = (⟨i / d, hj⟩, ⟨i % d, hℓ⟩) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    exact (Nat.mod_add_div i d).symm
  simp only [relaxedCrossDiffList, encodeRelaxedOpening, encodeNegacyclicVecResidues,
    List.getElem_map, List.getElem_range, List.getElem_ofFn, flattenPolyVec, Function.comp_apply,
    hsymm, Function.uncurry, getD_ofFn_of_lt _ _ hj, liftRingVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  exact negacyclicCrossCoeff_eq out.delta₁ out.delta₂ (out.open₁ ⟨i / d, hj⟩)
    (out.open₂ ⟨i / d, hj⟩) ⟨i % d, hℓ⟩

private theorem computableInPolyTime_relaxedCrossDiffWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (List ℕ) × List (List ℕ)) =>
        encList encIntBin (relaxedCrossDiffList p.1.1 p.1.2.1 p.1.2.2 p.2))
      (encProd (encProd encUnary (encProd encUnary encNat)) encRelaxedOpening) encBits := by
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (List ℕ) × List (List ℕ)) =>
        relaxedCrossDiffList p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd encUnary encNat)) encRelaxedOpening)
      (encList encIntBin) := by
    realize_ppt [relaxedCrossDiffList, negacyclicCrossCoeff, centeredResidue]
  exact hlist.encoding_comp

private theorem computableInPolyTime_moduleSIS_secParam {M : ModuleSISParams} :
    ComputableInPolyTime (fun x : M.Input => x.secParam) M.encInput encUnary :=
  (ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.of_eq (f := ModuleSISParams.Input.words) fun _ => rfl)

/-- `relaxedBindingToModuleSIS` is a uniform strict PPT `ModuleSIS` solver whenever `M.k` and `M.n`
are unary polynomial-time, `M.q` is binary polynomial-time, and the relaxed-binding finder `F` is
uniform strict PPT. -/
theorem isPPT_relaxedBindingToModuleSIS {M : ModuleSISParams}
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat)
    {F : AjtaiRelaxedBindingFinder M} (hF : F.IsPPT) :
    ModuleSISParams.Solver.IsPPT (fun κ => relaxedBindingToModuleSIS (F κ)) := by
  have _ := computableInPolyTime_moduleSIS_secParam (M := M)
  have _ := computableInPolyTime_relaxedCrossDiffWord
  have _ : IsPPTOn M.encInput encRelaxedOpening fun x =>
      encodeRelaxedOpening <$> F x.secParam x.matrix := hF
  have hraw : IsPPTOn M.encInput encBits fun x =>
      (fun o => encList encIntBin
        (relaxedCrossDiffList (M.k x.secParam) (M.n x.secParam) (M.q x.secParam) o)) <$>
        (encodeRelaxedOpening <$> F x.secParam x.matrix) := by
    realize_ppt
  refine hraw.congr fun x => ?_
  simp only [relaxedBindingToModuleSIS, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_comp, PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg ((F x.secParam x.matrix).eval.bind) (funext fun out => ?_)
  exact congrArg PMF.pure (encList_relaxedCrossDiffList_eq out)

/-- **Asymptotic `(B, C)`-relaxed binding under canonical `ModuleSIS`** ([NguyenSetty2026],
Theorem 6(b), p. 20): if `ModuleSIS M` holds with polynomial-time `M.k`, `M.n`, `M.q`, each `C κ`
is a `StrongSamplingSet` with expansion factor `T κ`, and `4 * T κ * (B κ - 1) ≤ M.β κ`, then every
uniform strict PPT relaxed-binding finder has negligible advantage in
`ajtaiRelaxedBindingExperiment`. -/
theorem ajtaiRelaxedBindingAdvantage_negligible_of_moduleSIS {M : ModuleSISParams}
    (hk : ComputableInPolyTime M.k encUnary encUnary)
    (hn : ComputableInPolyTime M.n encUnary encUnary)
    (hq : ComputableInPolyTime M.q encUnary encNat)
    (B T : ℕ → ℕ) (C : ∀ κ, Finset (Negacyclic (ZMod (M.q κ)) (M.n κ)))
    (hC : ∀ κ, StrongSamplingSet (M.q κ) (M.n κ) (C κ) (T κ))
    (hB : ∀ κ, 4 * T κ * (B κ - 1) ≤ M.β κ) (hMSIS : ModuleSIS M)
    (F : AjtaiRelaxedBindingFinder M) (hF : F.IsPPT) :
    Negligible fun κ =>
      Game.succProbability
        (ProbComp.eval (ajtaiRelaxedBindingExperiment (M.q κ) (B κ) (C κ) (F κ))) :=
  negligible_of_le
    (hMSIS (fun κ => relaxedBindingToModuleSIS (F κ)) (isPPT_relaxedBindingToModuleSIS hk hn hq hF))
    fun κ => (ajtaiRelaxedBindingAdvantage_le_moduleSISAdvantage (M.q κ) (hC κ) (F κ)).trans
      (moduleSISExperiment_mono_bound (M.q κ) (hB κ) (relaxedBindingToModuleSIS (F κ)))

end BindingReductions

/-! ### Section 5: Concrete Section 8 Parameter Verification -/

section ConcreteParams

/-- Concrete parameter tuple for SuperNeo ([NguyenSetty2026], Section 8, p. 34). -/
structure SuperNeoConcreteParams where
  /-- Prime modulus `q`. -/
  q : ℕ
  /-- Cyclotomic index `η`. -/
  eta : ℕ
  /-- Cyclotomic degree `d = φ(η)`. -/
  d : ℕ
  /-- Ajtai module rank `κ`. -/
  kappa : ℕ
  /-- Log constraint count `s = log₂ m`. -/
  s : ℕ
  /-- Flattened base-field length `nF`. -/
  nF : ℕ
  /-- Packed ring-vector length `nR`. -/
  nR : ℕ
  /-- Zero-padding length `npad = 2^s - nF`. -/
  npad : ℕ
  /-- Base decomposition norm bound `b`. -/
  b : ℕ
  /-- Number of decomposed CE instances `k`. -/
  k : ℕ
  /-- Maximum number of incoming CCS instances `K`. -/
  K : ℕ
  /-- Folded norm bound `B = b^k`. -/
  B : ℕ
  /-- Strong sampling set expansion factor `T`. -/
  T : ℕ

/-- Arithmetic validity conditions required by Definition 1, Definition 22, and Section 8
([NguyenSetty2026], pp. 18, 29, 34). -/
def SuperNeoConcreteParams.Valid (p : SuperNeoConcreteParams) : Prop :=
  p.nF = p.d * p.nR ∧
  p.nF + p.npad = 2 ^ p.s ∧
  p.B = p.b ^ p.k ∧
  (p.K + p.k) * p.T * (p.b - 1) < p.B ∧
  8 * p.T * p.B < p.q / 2

/-- Section 8.1 Almost Goldilocks parameters: `q = (2^64 - 2^32 + 1) - 32`, `Φ = X^64 + 1`
([NguyenSetty2026], Section 8.1, p. 34). -/
def almostGoldilocksParams : SuperNeoConcreteParams where
  q := 2 ^ 64 - 2 ^ 32 + 1 - 32
  eta := 128
  d := 64
  kappa := 15
  s := 33
  nF := 2 ^ 33
  nR := 2 ^ 27
  npad := 0
  b := 2
  k := 13
  K := 50
  B := 2 ^ 13
  T := 128

/-- Section 8.2 Goldilocks parameters: `q = 2^64 - 2^32 + 1`, `Φ = X^54 + X^27 + 1`
([NguyenSetty2026], Section 8.2, p. 34). -/
def goldilocksParams : SuperNeoConcreteParams where
  q := 2 ^ 64 - 2 ^ 32 + 1
  eta := 81
  d := 54
  kappa := 18
  s := 30
  nF := 2 ^ 30 - 46
  nR := 19884107
  npad := 46
  b := 2
  k := 14
  K := 61
  B := 2 ^ 14
  T := 216

/-- Section 8.3 Mersenne 61 parameters: `q = 2^61 - 1`, `Φ = X^54 + X^27 + 1`
([NguyenSetty2026], Section 8.3, p. 34). -/
def mersenne61Params : SuperNeoConcreteParams where
  q := 2 ^ 61 - 1
  eta := 81
  d := 54
  kappa := 18
  s := 28
  nF := 2 ^ 28 - 52
  nR := 4971026
  npad := 52
  b := 2
  k := 14
  K := 61
  B := 2 ^ 14
  T := 216

/-- Section 8.1 Almost Goldilocks parameters satisfy all Definition 22 and Section 8 bounds. -/
theorem almostGoldilocksParams_valid : almostGoldilocksParams.Valid := by
  dsimp only [SuperNeoConcreteParams.Valid, almostGoldilocksParams]
  omega

/-- Section 8.2 Goldilocks parameters satisfy all Definition 22 and Section 8 bounds. -/
theorem goldilocksParams_valid : goldilocksParams.Valid := by
  dsimp only [SuperNeoConcreteParams.Valid, goldilocksParams]
  omega

/-- Section 8.3 Mersenne 61 parameters satisfy all Definition 22 and Section 8 bounds. -/
theorem mersenne61Params_valid : mersenne61Params.Valid := by
  dsimp only [SuperNeoConcreteParams.Valid, mersenne61Params]
  omega

end ConcreteParams

/-! ### Section 6: Concrete Small-Field Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete `signedDigit` base-2 decomposition of `-5` in `3` bits (`-5 = -1 - 0*2 - 1*4`). -/
private example : ∑ i : Fin 3, (2 : ℤ) ^ i.val * signedDigit 2 (-5) i.val = -5 :=
  sum_pow_mul_signedDigit (b := 2) (k := 3) (x := -5) (by decide)

/-- Concrete `splitZModVec` reconstruction and norm bound over `ZMod 23`. -/
private example :
    let z : Fin 2 → ZMod 23 := ![5, -6]
    (∑ i : Fin 3, ((2 : ZMod 23) ^ i.val) • splitZModVec 2 3 z i = z) ∧
    (∀ i j, |(splitZModVec 2 3 z i j).valMinAbs| ≤ 1) := by
  refine ⟨sum_pow_smul_splitZModVec fun j => ?_, fun i j => ?_⟩
  · fin_cases j <;> decide
  · have h := valMinAbs_splitZModVec_lt (b := 2) (k := 3) (by omega)
      (![5, -6] : Fin 2 → ZMod 23) i j
    omega

/-- Concrete pay-per-bit Ajtai commitment decomposition on a 2-bit `ZMod 7` witness. -/
private example :
    let A : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
      !![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]]
    let z : Fin (2 * 2) → ZMod 7 := ![1, -1, 2, -2]
    ajtaiCommit A (packNegacyclic z) =
      ∑ i : Fin 2, ((2 : ZMod 7) ^ i.val) •
        ajtaiCommit A (packNegacyclic (splitZModVec 2 2 z i)) := by
  intro A z
  exact (ajtaiCommit_payPerBit_decomp A z fun p => by fin_cases p <;> decide).1

/-- Concrete `IsBindingCollision` maps to canonical `ModuleSIS.IsSolution` via Theorem 6(a). -/
private example :
    let A : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
      !![1, Negacyclic.ofCoeffs ![6, 0]]
    let z₁ : Fin 2 → Negacyclic (ZMod 7) 2 := ![1, 1]
    let z₂ : Fin 2 → Negacyclic (ZMod 7) 2 := ![0, 0]
    ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (2 * (2 - 1))
      (liftRingVec z₁ - liftRingVec z₂) := by
  refine isBindingCollision_to_moduleSIS ?_
  decide

/-- Concrete `StrongSamplingSet` over `Negacyclic (ZMod 7) 2`, relaxed binding to `ModuleSIS`,
and `CERel` linear combination witness (`ceRel_linearCombo`). -/
private example :
    let smallChalSet : Finset (Negacyclic (ZMod 7) 2) :=
      Finset.univ.filter fun a => decide (∀ i : Fin 2, |(a.coeffs i).valMinAbs| ≤ 1) = true
    let A₁ : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
      !![1, Negacyclic.ofCoeffs ![6, 0]]
    let A₂ : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
      !![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]]
    let L := ajtaiCommitLin A₂
    let S : CCSStructure (ZMod 7) 2 ((1 + 1) * 2) 1 := { M := fun _ _ _ => 0, f := 0 }
    have hnF : (1 + 1) * 2 ≤ 2 ^ 2 := by omega
    let r : Fin 2 → ZMod 7 := ![1, 2]
    let z : Fin ((1 + 1) * 2) → ZMod 7 := ![1, 0, 1, 0]
    let u : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 2 1 :=
      { comm := L (packNegacyclic z)
        pubIn := ![1, 0]
        point := r
        evalFlat := negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF) (packNegacyclic z)) r
        evalMat := fun j => negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic z)) r }
    let ρ : Fin 1 → Negacyclic (ZMod 7) 2 := ![1]
    StrongSamplingSet 7 2 smallChalSet 2 ∧
    ModuleSIS.IsSolution (A₁.map Negacyclic.coeffs) (4 * 2 * (2 - 1))
      (liftRingVec ((1 : Negacyclic (ZMod 7) 2) • (![0, 0] : Fin 2 → Negacyclic (ZMod 7) 2) -
        (1 : Negacyclic (ZMod 7) 2) • ![1, 1])) ∧
    CERel S hnF 3 L (combineCEInstance ρ r ![u]) (combineCEWitness ρ ![z]) := by
  intro smallChalSet A₁ A₂ L S hnF r z u ρ
  have hunit : ∀ a : Negacyclic (ZMod 7) 2, a ≠ 0 → IsUnit a := fun a ha => by
    have hex : ∀ x : Negacyclic (ZMod 7) 2, x ≠ 0 → ∃ y : Negacyclic (ZMod 7) 2, x * y = 1 := by
      decide
    exact isUnit_iff_exists_inv.mpr (hex a ha)
  have hSS : StrongSamplingSet 7 2 smallChalSet 2 :=
    { diff_isUnit := fun a _ b _ hab => hunit (a - b) (sub_ne_zero.mpr hab)
      expansion_le := fun ρ hρ v β hv i => by
        have hρ' : ∀ j : Fin 2, |(ρ.coeffs j).valMinAbs| ≤ 1 := by
          simp only [smallChalSet, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq] at hρ
          exact hρ
        simpa only [mul_one] using expansion_bound_negacyclic hρ' hv i }
  have hsat : CERel S hnF 2 L u z :=
    { comm_eq := rfl
      pubIn_eq := by decide
      norm_lt := fun i => by fin_cases i <;> decide
      evalFlat_eq := rfl
      evalMat_eq := fun _ => rfl }
  have hcoll : IsRelaxedBindingCollision A₁ 2 smallChalSet ![0] 1 1 ![1, 1] ![0, 0] := by
    have h1mem : (1 : Negacyclic (ZMod 7) 2) ∈ smallChalSet := by
      simp only [smallChalSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      decide
    have h0mem : (0 : Negacyclic (ZMod 7) 2) ∈ smallChalSet := by
      simp only [smallChalSet, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      decide
    refine ⟨⟨1, h1mem, 0, h0mem, (sub_zero _).symm⟩, ⟨1, h1mem, 0, h0mem, (sub_zero _).symm⟩,
      by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨hSS, isRelaxedBindingCollision_to_moduleSIS hSS hcoll, ?_⟩
  refine ceRel_linearCombo ρ r ![u] ![z] (fun i => by fin_cases i; rfl)
    (fun i => by fin_cases i; exact hsat) ?_
  refine combineCEWitness_norm_lt_of_strongSamplingSet hSS (b := 2) ρ
    (fun i => by fin_cases i; decide) ![z] (fun i p => by fin_cases i; fin_cases p <;> decide)
    (by omega)

/-- Section 8 concrete parameter sets are all arithmetically valid. -/
private example : almostGoldilocksParams.Valid ∧ goldilocksParams.Valid ∧ mersenne61Params.Valid :=
  ⟨almostGoldilocksParams_valid, goldilocksParams_valid, mersenne61Params_valid⟩

end ConcreteWitnesses

end Cslib.Crypto.Protocols.Neo
