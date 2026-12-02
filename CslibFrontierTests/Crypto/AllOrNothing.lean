/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AllOrNothing
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Tests for Information-Theoretic All-or-Nothing Transforms

Executable `decide` checks and exact `PMF` evaluations over `ZMod 7`, `ZMod 11`, and `ZMod 3`
covering every public definition, instance, and theorem of
`CslibFrontier/Crypto/Primitives/AllOrNothing.lean`, together with non-vacuous negative boundary
witnesses (Stinson `s = 1`, `s = 2`, and `s = 5` mod `3` degeneracies, naive additive padding
leaking `m₀ - m₁` and `m₁`, and `|O| = 2 > r = 1` leakage for reversed-Vandermonde). All fixtures
are hoisted to `@[expose] def` in lowerCamelCase.
-/

public section

namespace CslibFrontierTests.Crypto.AllOrNothing

open Cslib.Crypto.Primitives.AllOrNothing Cslib.Probability
open scoped ENNReal Matrix

/-- Four distinct evaluation points in `ZMod 7`, including `0`. -/
@[expose] def evalPts4Mod7 : Fin 4 → ZMod 7 := ![0, 1, 2, 3]

/-- Five distinct evaluation points in `ZMod 11`, including `0`. -/
@[expose] def evalPts5Mod11 : Fin 5 → ZMod 11 := ![0, 2, 5, 7, 10]

/-- Three distinct evaluation points in `ZMod 7` for the `(k = 2, r = 1)` sharpness check. -/
@[expose] def evalPts3Mod7 : Fin 3 → ZMod 7 := ![0, 1, 2]

/-- Explicit inverse of `revVandermonde evalPts3Mod7` over `ZMod 7`. -/
@[expose] def revVand3Inv7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  ![![4, 6, 4], ![2, 2, 3], ![1, 0, 0]]

/-- Naive single-mask additive padding `(m₀, m₁, r) ↦ (m₀ + r, m₁ + r, r)` over `ZMod 7`. -/
@[expose] def naivePad7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]]

/-- Explicit inverse of `naivePad7` over `ZMod 7` (where `6 = -1`). -/
@[expose] def naivePadInv7 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  ![![1, 0, 6], ![0, 1, 6], ![0, 0, 1]]

/-- Observed output subset `{0, 3}` of size `2 = r` inside `Fin 4`. -/
@[expose] def obsPair4 : Finset (Fin 4) := {0, 3}

/-- Observed output subset `{2}` of size `1 < r = 2` inside `Fin 4`. -/
@[expose] def obsSingle4 : Finset (Fin 4) := {2}

/-- Observed output subset `{0, 2, 4}` of size `3 = r` inside `Fin 5`. -/
@[expose] def obsTriple5 : Finset (Fin 5) := {0, 2, 4}

/-- Observed output subset `{0}` of size `1 = r` inside `Fin 3`. -/
@[expose] def obsFirst3 : Finset (Fin 3) := {0}

/-- Observed output subset `{0, 1}` of size `2 > r = 1` inside `Fin 3`. -/
@[expose] def obsFirstTwo3 : Finset (Fin 3) := {0, 1}

/-- Sample 2-block message over `ZMod 7`. -/
@[expose] def msg7A : Fin 2 → ZMod 7 := ![1, 4]

/-- Alternate 2-block message over `ZMod 7` with different block difference and sum. -/
@[expose] def msg7B : Fin 2 → ZMod 7 := ![5, 2]

/-- Sample 1-block randomness over `ZMod 7`. -/
@[expose] def rand1Mod7 : Fin 1 → ZMod 7 := ![4]

/-- Sample 3-block message over `ZMod 11`. -/
@[expose] def msg3Mod11 : Fin 3 → ZMod 11 := ![1, 4, 9]

/-- Sample 1-block randomness over `ZMod 11`. -/
@[expose] def rand1Mod11 : Fin 1 → ZMod 11 := ![6]

/-- Sample 2-block message over `ZMod 11`. -/
@[expose] def msg2Mod11 : Fin 2 → ZMod 11 := ![3, 8]

/-- Sample 3-block ciphertext vector over `ZMod 7`. -/
@[expose] def ct3Mod7 : Fin 3 → ZMod 7 := ![2, 5, 1]

/-- Sample 2-block vector over `ZMod 7` for the `s = 2` Stinson degeneracy witness. -/
@[expose] def vec2Mod7 : Fin 2 → ZMod 7 := ![5, 3]

/-- Sample 5-block vector over `ZMod 3` for the `(5 : ZMod 3) - 2 = 0` Stinson degeneracy. -/
@[expose] def vec5Mod3 : Fin 5 → ZMod 3 := ![2, 1, 0, 2, 1]

/-- Local primality witness for `3`. -/
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Local primality witness for `11`. -/
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Executable round-trip inversion (`instDecidableEqInput` positive and negative branches),
singular `s = 1` collapse, Stinson `s = 2` (mod `7`) and `s = 5` (mod `3`) deterministic leakage,
naive additive padding difference and coordinate leaks, and `|O| = 2 > r = 1` leakage on
`revVandermonde evalPts3Mod7`. -/
theorem roundtrip_and_leakage_decide :
    invertWith (stinsonInv (ZMod 7) 3)
        (transform (stinsonMatrix (ZMod 7) 3) msg7A rand1Mod7) = ⟨msg7A, rand1Mod7⟩ ∧
    invertWith (stinsonInv (ZMod 7) 3)
        (transform (stinsonMatrix (ZMod 7) 3) msg7A rand1Mod7) ≠ ⟨msg7B, rand1Mod7⟩ ∧
    invertWith (stinsonInv (ZMod 11) 4)
        (transform (stinsonMatrix (ZMod 11) 4) msg3Mod11 rand1Mod11) =
      ⟨msg3Mod11, rand1Mod11⟩ ∧
    invertWith revVand3Inv7 (transform (revVandermonde evalPts3Mod7) msg7A rand1Mod7) =
      ⟨msg7A, rand1Mod7⟩ ∧
    stinsonMatrix (ZMod 7) 1 = 0 ∧
    stinsonInv (ZMod 7) 2 0 0 = 0 ∧
    recoverCoord (stinsonInv (ZMod 7) 2) 0 0
        (puncture 0 (stinsonMatrix (ZMod 7) 2 *ᵥ vec2Mod7)) = vec2Mod7 0 ∧
    stinsonInv (ZMod 3) 5 0 0 = 0 ∧
    recoverCoord (stinsonInv (ZMod 3) 5) 0 0
        (puncture 0 (stinsonMatrix (ZMod 3) 5 *ᵥ vec5Mod3)) = vec5Mod3 0 ∧
    (∀ r : Fin 1 → ZMod 7,
      transform naivePad7 msg7A r 0 - transform naivePad7 msg7A r 1 = msg7A 0 - msg7A 1) ∧
    naivePadInv7 1 0 = 0 ∧
    recoverCoord naivePadInv7 1 0 (puncture 0 (naivePad7 *ᵥ ![1, 4, 3])) = 4 ∧
    (∀ r : Fin 1 → ZMod 7,
      transform (revVandermonde evalPts3Mod7) msg7A r 1 -
        transform (revVandermonde evalPts3Mod7) msg7A r 0 = msg7A 0 + msg7A 1) := by
  decide +kernel

private theorem observedDist_ne_of_diff {M : Matrix (Fin 3) (Fin 3) (ZMod 7)}
    {m₁ m₂ : Fin 2 → ZMod 7} {c₁ c₂ : ZMod 7} (hc : c₁ ≠ c₂)
    (h₁ : ∀ r : Fin 1 → ZMod 7, transform (k := 2) (r := 1) M m₁ r 0 -
      transform (k := 2) (r := 1) M m₁ r 1 = c₁)
    (h₂ : ∀ r : Fin 1 → ZMod 7, transform (k := 2) (r := 1) M m₂ r 0 -
      transform (k := 2) (r := 1) M m₂ r 1 = c₂) :
    observedDist (k := 2) (r := 1) M obsFirstTwo3 m₁ ≠
      observedDist (k := 2) (r := 1) M obsFirstTwo3 m₂ := by
  intro heq
  have hmem : (fun i : obsFirstTwo3 => transform (k := 2) (r := 1) M m₁ 0 i.val) ∈
      (observedDist (k := 2) (r := 1) M obsFirstTwo3 m₁).support := by
    rw [observedDist, PMF.mem_support_map_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype 0, rfl⟩
  rw [heq, observedDist, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, _, hr⟩ := hmem
  have h0 : transform (k := 2) (r := 1) M m₂ r 0 = transform (k := 2) (r := 1) M m₁ 0 0 :=
    congrFun hr ⟨0, by decide⟩
  have h1 : transform (k := 2) (r := 1) M m₂ r 1 = transform (k := 2) (r := 1) M m₁ 0 1 :=
    congrFun hr ⟨1, by decide⟩
  have heqc : c₂ = c₁ := by
    rw [← h₂ r, h0, h1, h₁ 0]
  exact hc heqc.symm

/-- Exact algebraic round-trip, bijectivity, Stinson `1`-AONT (positive `s = 3` mod `7`, `s = 4`
mod `11`; negative `s = 2` mod `7`, `s = 5` mod `3`, and `naivePad7`), exact `(343 : ℝ≥0∞)⁻¹`
joint point mass, and `recoverCoord_puncture_eq` instantiation. -/
theorem stinson_one_aont_and_inverses :
    invert (k := 2) (r := 1) (stinsonMatrix (ZMod 7) 3)
        (transform (k := 2) (r := 1) (stinsonMatrix (ZMod 7) 3) msg7A rand1Mod7) =
      ⟨msg7A, rand1Mod7⟩ ∧
    transform (k := 2) (r := 1) (stinsonMatrix (ZMod 7) 3)
        (invertWith (k := 2) (r := 1) (stinsonInv (ZMod 7) 3) ct3Mod7).msg
        (invertWith (k := 2) (r := 1) (stinsonInv (ZMod 7) 3) ct3Mod7).rand = ct3Mod7 ∧
    Function.Bijective
        (fun inp : Input (ZMod 7) 2 1 =>
          transform (k := 2) (r := 1) (stinsonMatrix (ZMod 7) 3) inp.msg inp.rand) ∧
    (stinsonMatrix (ZMod 7) 3)⁻¹ = stinsonInv (ZMod 7) 3 ∧
    IsLinearOneAONT (stinsonMatrix (ZMod 7) 3) ∧
    IsLinearOneAONT (stinsonMatrix (ZMod 11) 4) ∧
    ¬ IsLinearOneAONT (stinsonMatrix (ZMod 7) 2) ∧
    ¬ IsLinearOneAONT (stinsonMatrix (ZMod 3) 5) ∧
    ¬ IsLinearOneAONT naivePad7 ∧
    (PMF.uniformOfFintype (Fin 3 → ZMod 7)).map
        (fun x => (puncture 1 (stinsonMatrix (ZMod 7) 3 *ᵥ x), x 0)) (0, 5) =
      (343 : ℝ≥0∞)⁻¹ ∧
    recoverCoord naivePadInv7 1 0 (puncture 0 (naivePad7 *ᵥ ![1, 4, 3])) = 4 := by
  have hs7 : ((3 : ℕ) : ZMod 7) - 1 ≠ 0 := by decide
  have hs11 : ((4 : ℕ) : ZMod 11) - 1 ≠ 0 := by decide
  have hs2 : ((2 : ℕ) : ZMod 7) - 1 ≠ 0 := by decide
  have hs5 : ((5 : ℕ) : ZMod 3) - 1 ≠ 0 := by decide
  have hmulR : stinsonMatrix (ZMod 7) (2 + 1) * stinsonInv (ZMod 7) (2 + 1) = 1 :=
    stinsonMatrix_mul_stinsonInv hs7
  have hdet3 : IsUnit (stinsonMatrix (ZMod 7) (2 + 1)).det := isUnit_det_stinsonMatrix hs7
  have hpadMul : naivePadInv7 * naivePad7 = 1 := by decide
  have hpadMulR : naivePad7 * naivePadInv7 = 1 := by decide
  have hpadDet : IsUnit naivePad7.det := Matrix.isUnit_det_of_left_inverse hpadMul
  have hpadInv : naivePad7⁻¹ = naivePadInv7 := Matrix.inv_eq_right_inv hpadMulR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact invert_transform (k := 2) (r := 1) hdet3 msg7A rand1Mod7
  · exact transform_invertWith (k := 2) (r := 1) hmulR ct3Mod7
  · exact transform_bijective (k := 2) (r := 1) hdet3
  · exact stinsonMatrix_inv_eq hs7
  · exact (isLinearOneAONT_stinsonMatrix_iff (by decide) hs7).mpr (by decide)
  · exact (isLinearOneAONT_stinsonMatrix_iff (by decide) hs11).mpr (by decide)
  · intro h
    exact (isLinearOneAONT_stinsonMatrix_iff (by decide) hs2).mp h (by decide)
  · intro h
    exact (isLinearOneAONT_stinsonMatrix_iff (by decide) hs5).mp h (by decide)
  · intro h
    have hnz := (isLinearOneAONT_iff hpadDet).mp h 1 0
    rw [hpadInv] at hnz
    exact hnz (by decide)
  · have hinv01 : (stinsonMatrix (ZMod 7) 3)⁻¹ 0 1 ≠ 0 := by
      rw [stinsonMatrix_inv_eq hs7]
      decide +kernel
    rw [map_puncture_coord_eq_uniform (isUnit_det_stinsonMatrix hs7) hinv01,
      PMF.uniformOfFintype_apply]
    have hsub : Fintype.card {j : Fin 3 // j ≠ 1} = 2 := by decide
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      ZMod.card, hsub]
    norm_num
  · exact recoverCoord_puncture_eq hpadMul (by decide) ![1, 4, 3]

/-- Exact `PMF` uniformity point masses for `revVandermonde` (`|O| ≤ r` over `ZMod 7` and
`ZMod 11`) and `naivePad7` (`|O| = 1`), plus sharp `|O| = 2 > r = 1` distinguishability. -/
theorem vandermonde_and_padding_observedDist :
    observedDist (k := 2) (r := 2) (revVandermonde evalPts4Mod7) obsPair4 msg7A (fun _ => 2) =
      (49 : ℝ≥0∞)⁻¹ ∧
    observedDist (k := 2) (r := 2) (revVandermonde evalPts4Mod7) obsSingle4 msg7A (fun _ => 6) =
      (7 : ℝ≥0∞)⁻¹ ∧
    observedDist (k := 2) (r := 3) (revVandermonde evalPts5Mod11) obsTriple5 msg2Mod11
        (fun _ => 4) =
      (1331 : ℝ≥0∞)⁻¹ ∧
    observedDist (k := 2) (r := 1) naivePad7 obsFirst3 msg7A (fun _ => 3) = (7 : ℝ≥0∞)⁻¹ ∧
    observedDist (k := 2) (r := 1) naivePad7 obsFirstTwo3 msg7A ≠
      observedDist (k := 2) (r := 1) naivePad7 obsFirstTwo3 msg7B ∧
    observedDist (k := 2) (r := 1) (revVandermonde evalPts3Mod7) obsFirstTwo3 msg7A ≠
      observedDist (k := 2) (r := 1) (revVandermonde evalPts3Mod7) obsFirstTwo3 msg7B := by
  have hcardPair : obsPair4.card = 2 := by decide
  have hcardSingle : obsSingle4.card = 1 := by decide
  have hcardTriple : obsTriple5.card = 3 := by decide
  have hcardFirst : obsFirst3.card = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [revVandermonde_observedDist_eq_uniform (k := 2) (r := 2) (by decide) (by decide) msg7A,
      PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ZMod.card, hcardPair]
    norm_num
  · rw [revVandermonde_observedDist_eq_uniform (k := 2) (r := 2) (by decide) (by decide) msg7A,
      PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ZMod.card, hcardSingle]
    norm_num
  · rw [revVandermonde_observedDist_eq_uniform (k := 2) (r := 3) (by decide) (by decide) msg2Mod11,
      PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ZMod.card, hcardTriple]
    norm_num
  · have hsubDet : IsUnit (naivePad7.submatrix (fun _ : Fin 1 => (0 : Fin 3))
        (Fin.natAdd 2)).det := isUnit_iff_ne_zero.mpr (by decide)
    rw [observedDist_eq_uniform_of_exists_unit_submatrix (k := 2) (r := 1) (fun _ => 0)
        (by decide) hsubDet msg7A, PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ZMod.card, hcardFirst]
    norm_num
  · exact observedDist_ne_of_diff (c₁ := 4) (c₂ := 3) (by decide) (by decide) (by decide)
  · exact observedDist_ne_of_diff (c₁ := 2) (c₂ := 0) (by decide) (by decide) (by decide)

end CslibFrontierTests.Crypto.AllOrNothing
