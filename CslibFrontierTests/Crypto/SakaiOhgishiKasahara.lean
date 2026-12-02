/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.SakaiOhgishiKasahara

/-!
# Tests for Sakai–Ohgishi–Kasahara non-interactive identity-based key exchange (SOK-NIKE)

Executable `decide` checks, exact `PMF` instantiations, and negative boundary witnesses for
`Cslib.Crypto.SakaiOhgishiKasahara` over `ZMod 7`, `ZMod 11`, and `ZMod 7 × ZMod 7` (all fixtures
hoisted to `@[expose] def` in lowerCamelCase with zero `let` bindings in theorem types):

1. Symmetric Type-1 key agreement, KGC escrow equality, and self-session (`idA = idB`) over
   `ZMod 7` and `ZMod 11` using `LinearMap.mul`.
2. Asymmetric Type-2/3 ordered-role agreement (`deriveKeyLeft = deriveKeyRight`) and unordered
   swap-invariant agreement (`deriveKeySym`) over `ZMod 7`, `ZMod 11`, and a non-symmetric
   bilinear form on `ZMod 7 × ZMod 7`.
3. Exact `PMF` uniformity (`7⁻¹` and `11⁻¹` point masses) over both `msk` and peer identity
   elements, plus master-secret injectivity (`eq_msk_of_deriveKey_eq`,
   `eq_msk_of_deriveKeyLeft_eq`).
4. Negative boundary witnesses: `msk = 0` collapses all keys to `0`; `pair (H idA) (H idB) = 0`
   collapses the derived key to `0`; a skew-symmetric bilinear form on `ZMod 7 × ZMod 7` breaks
   Type-1 symmetry `deriveKey_symm`; and mismatched `msk' ≠ msk` breaks agreement.
-/

public section

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib.Crypto.SakaiOhgishiKasahara
open Cslib.Probability
open scoped ENNReal

/-- Symmetric multiplication pairing parameters on `ZMod q`. -/
@[expose] def symMulParams (q : ℕ) : Params (ZMod q) (ZMod q) q where
  pair := LinearMap.mul (ZMod q) (ZMod q)
  pair_symm x y := mul_comm x y

/-- Asymmetric multiplication pairing parameters on `ZMod q`. -/
@[expose] def asymMulParams (q : ℕ) : AsymParams (ZMod q) (ZMod q) (ZMod q) q where
  pair := LinearMap.mul (ZMod q) (ZMod q)

/-- Identity map on `Fin 3 → ZMod q` sending `0 ↦ 2, 1 ↦ 5, 2 ↦ 0`. -/
@[expose] def idHash (q : ℕ) : Fin 3 → ZMod q
  | 0 => 2
  | 1 => 5
  | 2 => 0

/-- Second identity map on `Fin 3 → ZMod q` sending `0 ↦ 3, 1 ↦ 4, 2 ↦ 0`. -/
@[expose] def idHash2 (q : ℕ) : Fin 3 → ZMod q
  | 0 => 3
  | 1 => 4
  | 2 => 0

/-- Skew-symmetric symplectic form `((a₁, a₂), (b₁, b₂)) ↦ a₁ * b₂ - a₂ * b₁` on
`ZMod 7 × ZMod 7`. -/
@[expose] def skewPair7 :
    (ZMod 7 × ZMod 7) →ₗ[ZMod 7] (ZMod 7 × ZMod 7) →ₗ[ZMod 7] ZMod 7 where
  toFun
    | (a₁, a₂) =>
      { toFun := fun | (b₁, b₂) => a₁ * b₂ - a₂ * b₁
        map_add' := fun ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by dsimp only; ring
        map_smul' := fun s ⟨b₁, b₂⟩ => by
          simp only [Prod.smul_mk, smul_eq_mul, RingHom.id_apply]
          ring }
  map_add' := fun
    | (a₁, a₂), (c₁, c₂) => by
      refine LinearMap.ext fun ⟨b₁, b₂⟩ => ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.mk_add_mk]
      ring
  map_smul' := fun
    | s, (a₁, a₂) => by
      refine LinearMap.ext fun ⟨b₁, b₂⟩ => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_mk,
        smul_eq_mul, RingHom.id_apply]
      ring

/-- Non-symmetric, non-skew-symmetric bilinear form `((a₁, a₂), (b₁, b₂)) ↦ a₁ * b₁ + 2 * a₁ * b₂`
on `ZMod 7 × ZMod 7`. -/
@[expose] def asymProdParams7 : AsymParams (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) 7 where
  pair :=
    { toFun := fun
        | (a₁, _) =>
          { toFun := fun | (b₁, b₂) => a₁ * b₁ + 2 * a₁ * b₂
            map_add' := fun ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by dsimp only; ring
            map_smul' := fun s ⟨b₁, b₂⟩ => by
              simp only [Prod.smul_mk, smul_eq_mul, RingHom.id_apply]
              ring }
      map_add' := fun
        | (a₁, _), (c₁, _) => by
          refine LinearMap.ext fun ⟨b₁, b₂⟩ => ?_
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.mk_add_mk]
          ring
      map_smul' := fun
        | s, (a₁, _) => by
          refine LinearMap.ext fun ⟨b₁, b₂⟩ => ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_mk,
            smul_eq_mul, RingHom.id_apply]
          ring }

/-- Basis-vector identity map `0 ↦ (1, 0), 1 ↦ (0, 1)` on `ZMod 7 × ZMod 7`. -/
@[expose] def prodHash7 : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- Second identity map `0 ↦ (1, 1), 1 ↦ (2, 1)` on `ZMod 7 × ZMod 7`. -/
@[expose] def prodHash7B : Fin 2 → ZMod 7 × ZMod 7
  | 0 => (1, 1)
  | 1 => (2, 1)

/-- Executable Type-1 and Type-2/3 key agreement, escrow, and self-session checks over `ZMod 7`,
`ZMod 11`, and `ZMod 7 × ZMod 7`. -/
theorem agreement_and_escrow_decide :
    deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 0) (idHash 7) 1 =
      deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 1) (idHash 7) 0 ∧
    deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 0) (idHash 7) 1 =
      escrowKey (symMulParams 7) 3 (idHash 7) 0 1 ∧
    deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 0) (idHash 7) 0 =
      escrowKey (symMulParams 7) 3 (idHash 7) 0 0 ∧
    deriveKey (symMulParams 11) (extractSk (4 : ZMod 11) (idHash 11) 0) (idHash 11) 1 =
      deriveKey (symMulParams 11) (extractSk (4 : ZMod 11) (idHash 11) 1) (idHash 11) 0 ∧
    deriveKeyLeft (asymMulParams 11) (extractSk (4 : ZMod 11) (idHash 11) 0) (idHash2 11) 1 =
      deriveKeyRight (asymMulParams 11) (idHash 11) 0 (extractSk (4 : ZMod 11) (idHash2 11) 1) ∧
    deriveKeyLeft asymProdParams7 (extractSk (3 : ZMod 7) prodHash7 0) prodHash7B 1 =
      deriveKeyRight asymProdParams7 prodHash7 0 (extractSk (3 : ZMod 7) prodHash7B 1) ∧
    deriveKeySym asymProdParams7
        (extractSk (3 : ZMod 7) prodHash7 0) (extractSk (3 : ZMod 7) prodHash7B 0)
        prodHash7 prodHash7B 1 =
      deriveKeySym asymProdParams7
        (extractSk (3 : ZMod 7) prodHash7 1) (extractSk (3 : ZMod 7) prodHash7B 1)
        prodHash7 prodHash7B 0 ∧
    deriveKeySym asymProdParams7
        (extractSk (3 : ZMod 7) prodHash7 0) (extractSk (3 : ZMod 7) prodHash7B 0)
        prodHash7 prodHash7B 1 ≠ 0 := by
  decide

/-- Negative boundary witnesses: `msk = 0` collapses keys to `0`; zero pairing value (`id = 2`)
collapses key to `0`; skew-symmetric `skewPair7` breaks Type-1 symmetry; and mismatched `msk' = 4`
vs `msk = 3` breaks agreement. -/
theorem negative_boundaries_decide :
    (∀ i j : Fin 3,
      deriveKey (symMulParams 7) (extractSk (0 : ZMod 7) (idHash 7) i) (idHash 7) j = 0) ∧
    deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 0) (idHash 7) 2 = 0 ∧
    skewPair7 (extractSk (3 : ZMod 7) prodHash7 0) (prodHash7 1) ≠
      skewPair7 (extractSk (3 : ZMod 7) prodHash7 1) (prodHash7 0) ∧
    deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 0) (idHash 7) 1 ≠
      deriveKey (symMulParams 7) (extractSk (4 : ZMod 7) (idHash 7) 1) (idHash 7) 0 := by
  decide

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Local primality witness for `11`. -/
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem mul_left_nondeg (q : ℕ) (a : ZMod q)
    (ha : LinearMap.mul (ZMod q) (ZMod q) a = 0) : a = 0 := by
  have h1 := LinearMap.congr_fun ha 1
  simpa only [LinearMap.mul_apply', mul_one, LinearMap.zero_apply] using h1

/-- Exact `PMF` uniformity (`7⁻¹` and `11⁻¹` point masses) over both `msk` and peer identity
elements, plus master-secret injectivity instantiations. -/
theorem pmf_uniformity_and_injectivity :
    (PMF.uniformOfFintype (ZMod 7)).map
        (fun msk => deriveKey (symMulParams 7) (extractSk msk (idHash 7) 0) (idHash 7) 1) 5 =
      (7 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (ZMod 11)).map
        (fun msk => deriveKeyLeft (asymMulParams 11) (extractSk msk (idHash 11) 0)
          (idHash2 11) 1) 6 =
      (11 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (ZMod 7)).map
        (fun msk => deriveKeySym asymProdParams7 (extractSk msk prodHash7 0)
          (extractSk msk prodHash7B 0) prodHash7 prodHash7B 1) 2 =
      (7 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (ZMod 7)).map
        (fun hB => deriveKey (symMulParams 7) (extractSk (3 : ZMod 7) (idHash 7) 0) id hB) 4 =
      (7 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (ZMod 11)).map
        (fun hB =>
          deriveKeyLeft (asymMulParams 11) (extractSk (4 : ZMod 11) (idHash 11) 0) id hB) 9 =
      (11 : ℝ≥0∞)⁻¹ ∧
    (∀ m₁ m₂ : ZMod 7,
      deriveKey (symMulParams 7) (extractSk m₁ (idHash 7) 0) (idHash 7) 1 =
        deriveKey (symMulParams 7) (extractSk m₂ (idHash 7) 0) (idHash 7) 1 → m₁ = m₂) ∧
    (∀ m₁ m₂ : ZMod 11,
      deriveKeyLeft (asymMulParams 11) (extractSk m₁ (idHash 11) 0) (idHash2 11) 1 =
        deriveKeyLeft (asymMulParams 11) (extractSk m₂ (idHash 11) 0) (idHash2 11) 1 →
        m₁ = m₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_deriveKey_msk_uniform (ZMod.card 7) (symMulParams 7) (idHash 7) 0 1 (by decide),
      PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · rw [map_deriveKeyLeft_msk_uniform (ZMod.card 11) (asymMulParams 11) (idHash 11) (idHash2 11)
      0 1 (by decide), PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · rw [map_deriveKeySym_msk_uniform (ZMod.card 7) asymProdParams7 prodHash7 prodHash7B 0 1
      (by decide), PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · rw [map_deriveKey_peer_uniform (ZMod.card 7) (symMulParams 7) (mul_left_nondeg 7)
      (by decide) (idHash 7) 0 (by decide), PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · rw [map_deriveKeyLeft_peer_uniform (ZMod.card 11) (asymMulParams 11) (mul_left_nondeg 11)
      (by decide) (idHash 11) 0 (by decide), PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · intro m₁ m₂ h
    exact eq_msk_of_deriveKey_eq (symMulParams 7) (idHash 7) 0 1 (by decide) h
  · intro m₁ m₂ h
    exact eq_msk_of_deriveKeyLeft_eq (asymMulParams 11) (idHash 11) (idHash2 11) 0 1 (by decide) h

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara
