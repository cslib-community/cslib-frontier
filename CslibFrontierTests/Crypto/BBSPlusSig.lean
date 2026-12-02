/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for BBS+ multi-message bilinear signatures

Executable `decide` and exact `PMF` tests for `Cslib.Crypto.BBSPlusSig` over `ZMod 7` (`r = 2`) and
`ZMod 11` (`r = 1, 2`) using multiplication pairing:

1. Signing, verification completeness, `A`-uniqueness, and exhaustive nonce checks over `ZMod 7`.
2. Blinded Pedersen issuance (`blindSignVal`, `unblind`) and randomized verification rewrite over
   `ZMod 11` (`r = 1` and `r = 2`).
3. Exact `PMF` hiding of `msgCommit` and uniform `(q - 1) * q` mass of `signDist` over `ZMod 7`.
4. Negative boundary witnesses (`e = -x` rejection, tampered message/scalar/`A`, degenerate zero
   pairing breaking uniqueness and accepting `e = -x`).
-/

public section

namespace CslibFrontierTests.Crypto.BBSPlusSig

open scoped ENNReal
open Cslib.Crypto.BBSPlusSig

/-- Computable multiplication pairing `ZMod q × ZMod q → ZMod q` for `decide` tests. -/
@[expose] def zmodMulPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q :=
  { toFun := fun a =>
      { toFun := fun b => a * b
        map_add' := fun b₁ b₂ => mul_add a b₁ b₂
        map_smul' := fun c b => by
          simp only [smul_eq_mul, RingHom.id_apply]
          ring }
    map_add' := fun a₁ a₂ => LinearMap.ext fun b => add_mul a₁ a₂ b
    map_smul' := fun c a => LinearMap.ext fun b => by
      simp only [smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.smul_apply]
      ring }

/-- Concrete `ZMod 7` (`r = 2`) BBS+ parameters. -/
@[expose] def params7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, 3, ![2, 5], 2, zmodMulPair 7⟩

/-- Concrete `ZMod 7` secret key `x = 3` and public key `pk7 = 3 • 2`. -/
@[expose] def pk7 : ZMod 7 := (3 : ZMod 7) • params7.g₂

/-- Concrete `ZMod 7` two-message vector `![2, 5]`. -/
@[expose] def m7 : Fin 2 → ZMod 7 := ![2, 5]

/-- Concrete `ZMod 7` honest signature on `m7` with `e = 2, s = 1`. -/
@[expose] def sig7 : Sig (ZMod 7) 7 := signVal params7 3 m7 2 1

/-- Concrete `ZMod 11` (`r = 2`) BBS+ parameters. -/
@[expose] def params11₂ : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 2 :=
  ⟨2, 3, ![5, 7], 4, zmodMulPair 11⟩

/-- Concrete `ZMod 11` (`r = 1`) BBS+ parameters. -/
@[expose] def params11₁ : Params (ZMod 11) (ZMod 11) (ZMod 11) 11 1 :=
  ⟨2, 3, ![5], 4, zmodMulPair 11⟩

/-- Concrete `ZMod 11` secret key `x = 5` public key. -/
@[expose] def pk11 : ZMod 11 := (5 : ZMod 11) • params11₂.g₂

/-- Concrete `ZMod 11` two-message vector `![4, 9]`. -/
@[expose] def m11₂ : Fin 2 → ZMod 11 := ![4, 9]

/-- Concrete `ZMod 11` single-message vector `![8]`. -/
@[expose] def m11₁ : Fin 1 → ZMod 11 := ![8]

/-- Degenerate zero-pairing `ZMod 7` parameters for negative uniqueness/nonce tests. -/
@[expose] def zeroParams7 : Params (ZMod 7) (ZMod 7) (ZMod 7) 7 2 :=
  ⟨1, 3, ![2, 5], 2, 0⟩

/-- Over `ZMod 7`, `sign params7 3 m7 2 1 = some sig7`, `sig7` verifies, `sig7.A` is the unique
accepting `A`-element, and every `e : ZMod 7` with `3 + e ≠ 0` produces a valid signature. -/
theorem zmod7_sign_verify_and_unique_decide :
    sign params7 3 m7 2 1 = some sig7 ∧
      Verify params7 pk7 m7 sig7 ∧
      (∀ A : ZMod 7, Verify params7 pk7 m7 ⟨A, 2, 1⟩ → A = sig7.A) ∧
      (∀ e : ZMod 7, (3 : ZMod 7) + e = 0 → sign params7 3 m7 e 1 = none) ∧
      (∀ e : ZMod 7, (3 : ZMod 7) + e ≠ 0 →
        sign params7 3 m7 e 1 = some (signVal params7 3 m7 e 1) ∧
          Verify params7 pk7 m7 (signVal params7 3 m7 e 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Blinded commitment fixture over `ZMod 11` (`r = 2`). -/
@[expose] def comm11₂ : ZMod 11 :=
  (6 : ZMod 11) • params11₂.h₀ + ∑ i : Fin 2, m11₂ i • params11₂.h i

/-- Unblinded signature fixture over `ZMod 11` (`r = 2`). -/
@[expose] def unblinded11₂ : Sig (ZMod 11) 11 :=
  unblind 6 (blindSignVal params11₂ 5 comm11₂ 3 2)

/-- Blinded commitment fixture over `ZMod 11` (`r = 1`). -/
@[expose] def comm11₁ : ZMod 11 :=
  (4 : ZMod 11) • params11₁.h₀ + ∑ i : Fin 1, m11₁ i • params11₁.h i

/-- Unblinded signature fixture over `ZMod 11` (`r = 1`). -/
@[expose] def unblinded11₁ : Sig (ZMod 11) 11 :=
  unblind 4 (blindSignVal params11₁ 5 comm11₁ 3 1)

/-- Over `ZMod 11` (`r = 2` and `r = 1`), blinded Pedersen issuance + unblinding recovers `signVal`
and passes `Verify`, and the split randomized equation `pair_smul_split` holds concretely for
blinding scalar `r₁ = 5`. -/
theorem zmod11_blind_issue_and_split_decide :
    unblinded11₂ = signVal params11₂ 5 m11₂ 3 (2 + 6) ∧
      Verify params11₂ pk11 m11₂ unblinded11₂ ∧
      params11₂.pair ((5 : ZMod 11) • unblinded11₂.A) pk11 =
        params11₂.pair ((5 : ZMod 11) • msgCommit params11₂ unblinded11₂.s m11₂ -
          ((5 : ZMod 11) * unblinded11₂.e) • unblinded11₂.A) params11₂.g₂ ∧
      unblinded11₁ = signVal params11₁ 5 m11₁ 3 (1 + 4) ∧
      Verify params11₁ pk11 m11₁ unblinded11₁ ∧
      params11₁.pair ((5 : ZMod 11) • unblinded11₁.A) pk11 =
        params11₁.pair ((5 : ZMod 11) • msgCommit params11₁ unblinded11₁.s m11₁ -
          ((5 : ZMod 11) * unblinded11₁.e) • unblinded11₁.A) params11₁.g₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Primality witness for `q = 7` scoped to test fixtures. -/
scoped instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ZMod 7`, uniform `s` makes `msgCommit params7 s m7` uniform over `ZMod 7`,
`ValidNonce 7 3` has cardinality `6`, `signDist params7 3 m7 sig7 = 42⁻¹`, and every signature in
the support of `signDist` passes `Verify`. -/
theorem pmf_hiding_and_signDist_zmod7 :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod 7)).map (fun s => msgCommit params7 s m7) =
        Cslib.Probability.PMF.uniformOfFintype (ZMod 7) ∧
      Fintype.card (ValidNonce 7 3) = 6 ∧
      signDist params7 3 m7 sig7 = (42 : ℝ≥0∞)⁻¹ ∧
      (∀ sig ∈ (signDist params7 3 m7).support, Verify params7 pk7 m7 sig) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact map_msgCommit_eq params7 (by decide) (ZMod.card 7) m7
  · simpa using card_validNonce (q := 7) 3
  · simpa [sig7] using signDist_apply_signVal params7 3 m7 2 1 (by decide)
  · intro sig hmem
    exact verify_of_mem_support_signDist params7 3 m7 sig hmem

/-- Negative boundaries: (1) `e = -x` (`4` mod `7`, `6` mod `11`) gives `sign = none` and fails
`Verify` for every `A`; (2) tampering with a message coordinate, `s`, or `A` breaks `Verify`; and
(3) the degenerate zero pairing `zeroParams7` breaks `A`-uniqueness and accepts `e = -x`. -/
theorem negative_boundary_witnesses_decide :
    sign params7 3 m7 4 1 = none ∧
      (∀ A : ZMod 7, ¬ Verify params7 pk7 m7 ⟨A, 4, 1⟩) ∧
      sign params11₂ 5 m11₂ 6 2 = none ∧
      (∀ A : ZMod 11, ¬ Verify params11₂ pk11 m11₂ ⟨A, 6, 2⟩) ∧
      ¬ Verify params7 pk7 ![2, 6] sig7 ∧
      ¬ Verify params7 pk7 m7 ⟨sig7.A, sig7.e, sig7.s + 1⟩ ∧
      ¬ Verify params7 pk7 m7 ⟨sig7.A + 1, sig7.e, sig7.s⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨0, 2, 1⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨1, 2, 1⟩ ∧
      Verify zeroParams7 pk7 m7 ⟨0, 4, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end CslibFrontierTests.Crypto.BBSPlusSig
