/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Groth16

/-!
# Groth16 R1CS-to-QAP and Pairing Verification: Executable and Boundary Tests

Concrete `decide`, polynomial, and exact-`PMF` tests exercising `Cslib.Crypto.Protocols.Groth16`
on the 2-constraint quadratic circuit `x * x = z`, `(1 + z) * (1 + x) = out` (`ℓ = 2` public wires
`[1, out]`, `n = 2` private wires `[x, z]`, roots `0, 1`):

* **`ZMod 7` (`out = 1`, two distinct valid witnesses `x = 2, z = 4` with nonzero quotient `C 3`
  and `x = 0, z = 0` with nonzero quotient `C 1`):**
  - Executable `decide` checks on `R1CS.Satisfies`, concrete `ProvingKey`/`VerifyingKey`
    (`α = 2, β = 3, γ = 5, δ = 4, τ = 3`), `prove`, `verify`, and `rerand` across all `49`
    blinding pairs `(r, s)`.
  - Exact R1CS ↔ QAP equivalence (`toQAP_satisfies_iff`), exact `PMF` equality
    `proveDist ... priv7a = simDist = proveDist ... priv7b`, and exact point mass `(49 : ℝ≥0∞)⁻¹`.
* **Negative boundary witnesses:**
  - Unsatisfied witness `(x = 2, z = 5)` over `ZMod 7` fails both `R1CS.Satisfies` and
    `(cubicR1CS 7).toQAP roots01 |>.Satisfies`.
  - Tampered `elemC` (and tampered `elemA`) fail `verify` by `decide` over `ZMod 7`.
  - Degenerate `δ = 0` verifying key accepts `(A, B) = (3, 1)` with every `elemC`, which `vk7`
    rejects for `elemC = 1` (demonstrating why `td.delta ≠ 0` is essential).
-/

public section

namespace CslibFrontierTests.Crypto.Groth16

open Cslib.Crypto.Protocols.Groth16 Cslib.Probability Polynomial
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Two-constraint quadratic R1CS `x * x = z`, `(1 + z) * (1 + x) = out` over `ZMod q` with public
wires `[1, out]` and private wires `[x, z]`. -/
@[expose] def cubicR1CS (q : ℕ) : R1CS q 2 2 2 where
  matA
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 3 => 1
    | _, _ => 0
  matB
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 2 => 1
    | _, _ => 0
  matC
    | 0, 3 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Distinct constraint roots `0, 1 : ZMod q`. -/
@[expose] def roots01 (q : ℕ) : Fin 2 → ZMod q
  | 0 => 0
  | 1 => 1

/-- Public input `[1, 1]` over `ZMod 7`. -/
@[expose] def pub7 : Fin 2 → ZMod 7
  | 0 => 1
  | 1 => 1

/-- First valid private witness `(x = 2, z = 4)` for `out = 1` over `ZMod 7`. -/
@[expose] def priv7a : Fin 2 → ZMod 7
  | 0 => 2
  | 1 => 4

/-- Second valid private witness `(x = 0, z = 0)` for `out = 1` over `ZMod 7`. -/
@[expose] def priv7b : Fin 2 → ZMod 7
  | 0 => 0
  | 1 => 0

/-- Invalid private witness `(x = 2, z = 5)` over `ZMod 7`. -/
@[expose] def priv7Bad : Fin 2 → ZMod 7
  | 0 => 2
  | 1 => 5

/-- Trapdoor `(α = 2, β = 3, γ = 5, δ = 4, τ = 3)` over `ZMod q`. -/
@[expose] def tdSample (q : ℕ) : Trapdoor q :=
  ⟨2, 3, 5, 4, 3⟩

/-- Multiplication bilinear pairing on `ZMod q`. -/
@[expose] def mulPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q :=
  LinearMap.mul (ZMod q) (ZMod q)

/-- Proving key for `cubicR1CS 7` at `tdSample 7` (`g₁ = g₂ = 1`, `d = 2`), hand-evaluated from
`setupPK` (not machine-checked against it). -/
@[expose] def pk7 : ProvingKey 2 2 2 (ZMod 7) (ZMod 7) where
  alphaG1 := 2
  betaG1 := 3
  betaG2 := 3
  deltaG1 := 4
  deltaG2 := 4
  uG1
    | 0 => 3
    | 1 => 0
    | 2 => 5
    | 3 => 3
  vG1
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 0
  vG2
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 0
  lG1
    | 0 => 6
    | 1 => 0
  hG1
    | 0 => 5
    | 1 => 1

/-- Verifying key for `cubicR1CS 7` at `tdSample 7`, hand-evaluated from `setupVK`. -/
@[expose] def vk7 : VerifyingKey 2 (ZMod 7) (ZMod 7) (ZMod 7) where
  alphaBetaGT := 6
  gammaG2 := 5
  deltaG2 := 4
  icG1
    | 0 => 3
    | 1 => 2

/-- Degenerate verifying key with `deltaG2 = 0` over `ZMod 7`. -/
@[expose] def vk7ZeroDelta : VerifyingKey 2 (ZMod 7) (ZMod 7) (ZMod 7) where
  alphaBetaGT := 6
  gammaG2 := 5
  deltaG2 := 0
  icG1
    | 0 => 3
    | 1 => 2

/-- Constant quotient coefficient vector `[c, 0]` of length `2`. -/
@[expose] def constH {q : ℕ} (c : ZMod q) : Fin 2 → ZMod q
  | 0 => c
  | 1 => 0

/-- Computable unit `3 : (ZMod 7)ˣ` (inverse `5`, since `3 * 5 = 15 = 1`). -/
@[expose] def unit3Mod7 : (ZMod 7)ˣ :=
  Units.mk 3 5 (by decide) (by decide)

/-- Executable `decide` tests over `ZMod 7`: both valid witnesses satisfy `cubicR1CS 7`,
`priv7Bad` fails, `prove pk7` equals `⟨2, 0, 1⟩` at `(r = 6, s = 5)` and passes `verify` across all
`49` blinding pairs for both witnesses, `rerand` preserves verification, tampered `elemC`/`elemA`
fail, and `vk7ZeroDelta` accepts `⟨3, 1, c'⟩` for every `c'`. -/
theorem groth16_zmod7_executable :
    (cubicR1CS 7).Satisfies pub7 priv7a ∧
    (cubicR1CS 7).Satisfies pub7 priv7b ∧
    ¬ (cubicR1CS 7).Satisfies pub7 priv7Bad ∧
    prove pk7 pub7 priv7a (constH 3) 6 5 = ⟨2, 0, 1⟩ ∧
    (∀ r s : ZMod 7, verify (mulPair 7) vk7 pub7 (prove pk7 pub7 priv7a (constH 3) r s)) ∧
    (∀ r s : ZMod 7, verify (mulPair 7) vk7 pub7 (prove pk7 pub7 priv7b (constH 1) r s)) ∧
    verify (mulPair 7) vk7 pub7 (rerand vk7 ⟨2, 0, 1⟩ unit3Mod7 4) ∧
    ¬ verify (mulPair 7) vk7 pub7 ⟨2, 0, 2⟩ ∧
    ¬ verify (mulPair 7) vk7 pub7 ⟨3, 1, 1⟩ ∧
    (∀ c' : ZMod 7, verify (mulPair 7) vk7ZeroDelta pub7 ⟨3, 1, c'⟩) := by
  decide

/-- R1CS ↔ QAP equivalence, negative unsatisfied-QAP witness, exact `PMF` perfect zero-knowledge
simulation `proveDist = simDist` for both distinct witnesses `priv7a` and `priv7b` over `ZMod 7`,
and exact point mass `(49 : ℝ≥0∞)⁻¹` on the simulated proof at `(aRand, bRand) = (2, 5)`. -/
theorem groth16_zmod7_qap_and_zk_pmf :
    ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7a ∧
    ¬ ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7Bad ∧
    (∃ h₁ h₂ : Polynomial (ZMod 7),
      proveDist ((cubicR1CS 7).toQAP (roots01 7)) 2 (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 priv7a h₁ =
      simDist ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7) pub7 ∧
      proveDist ((cubicR1CS 7).toQAP (roots01 7)) 2 (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 priv7a h₁ =
      proveDist ((cubicR1CS 7).toQAP (roots01 7)) 2 (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 priv7b h₂) ∧
    simDist ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7) pub7
      (simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 2 5) = (49 : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective (roots01 7) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hsatA : ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7a :=
    ((cubicR1CS 7).toQAP_satisfies_iff hinj pub7 priv7a).mpr (by decide)
  have hsatB : ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7b :=
    ((cubicR1CS 7).toQAP_satisfies_iff hinj pub7 priv7b).mpr (by decide)
  have hbad : ¬ ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7Bad := by
    rw [(cubicR1CS 7).toQAP_satisfies_iff hinj pub7 priv7Bad]
    decide
  rcases hsatA with ⟨h₁, hres₁⟩
  rcases hsatB with ⟨h₂, hres₂⟩
  have hdeg₁ := (cubicR1CS 7).toQAP_quotient_coeff_eq_zero hinj pub7 priv7a hres₁
  have hdeg₂ := (cubicR1CS 7).toQAP_quotient_coeff_eq_zero hinj pub7 priv7b hres₂
  have hδ : (tdSample 7).delta ≠ 0 := by decide
  refine ⟨⟨h₁, hres₁⟩, hbad, ⟨h₁, h₂,
    proveDist_eq_simDist _ 2 1 1 hδ pub7 priv7a hres₁ hdeg₁,
    proveDist_witnessIndistinguishable _ 2 1 1 hδ pub7 priv7a priv7b hres₁ hdeg₁ hres₂ hdeg₂⟩, ?_⟩
  rw [simDist, PMF.bind_apply, tsum_eq_single (2 : ZMod 7)]
  · rw [PMF.uniformOfFintype_apply, ZMod.card, PMF.map_apply, tsum_eq_single (5 : ZMod 7)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, ↓reduceIte]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 7))]
      norm_num
    · intro b hb
      have hne : simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 5 ≠
        simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 b := fun h => by
        have hB := congrArg Proof.elemB h
        simp only [simProof, smul_eq_mul, mul_one] at hB
        exact hb hB.symm
      simp only [hne, ↓reduceIte]
  · intro a ha
    have hzero : ((PMF.uniformOfFintype (ZMod 7)).map fun bRand =>
        simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 a bRand)
        (simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 5) = 0 := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      intro b _
      have hne : simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 5 ≠
        simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 a b := fun h => by
        have hA := congrArg Proof.elemA h
        simp only [simProof, smul_eq_mul, mul_one] at hA
        exact ha hA.symm
      simp only [hne, ↓reduceIte]
    rw [hzero, mul_zero]

end CslibFrontierTests.Crypto.Groth16
