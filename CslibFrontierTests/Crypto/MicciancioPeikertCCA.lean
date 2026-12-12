/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Regularity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for Micciancio–Peikert trapdoor CCA encryption

1. **LHL-compatible concrete parameter regime (`exampleParams_valid`)**: instantiates
   `MP12Params.Valid` at `n = 2`, `f = X ^ 2 + X + 1`, `w = 12`, `mbar = 25 > n * w = 24`,
   `B_R = 1`, `B_e = 1`, `B₁ = 500`, and checks `smudgingBound 2 12 25 1 1 500 = 600 / 1001 < 1`.
2. **CHK-transformed MP12 correctness and signature-tamper rejection**: builds an injective
   verification-key map `encodeBoolTag : Bool → {u : Fin 2 → ZMod 2 // u ≠ 0}` and a correct
   `Signature.Scheme`, verifies `(mp12Scheme exampleParams).cca2Decrypt` recovers every honestly
   encrypted bit via `mp12_cca2_correct`, and checks that tampering with the signature causes
   `cca2Decrypt` to reject (`none`).
3. **Malformed-ciphertext rejection boundary**: on a zero trapdoor/public key under nonzero tag
   `![1, 0]`, a valid zero ciphertext decrypts to `some false`, whereas a ciphertext whose
   `e_bar` component violates `IsShortErr` (`200 > B_e = 1`) is rejected by `mp12Decrypt` (`none`).
4. **Discharged LHL-free concrete regime (`lhlParamsBinary_valid`, `lhlParamsCBD_valid`)**: at
   `n = 2`, `w = 14`, `mbar = 42`, `B_R = 1`, `B_e = 1`, `B₁ = 2000`, checks
   `2 * lhlBound 2 42 14 + smudgingBound 2 14 42 1 1 2000 = 7 / 32 + 1176 / 4001 < 1` together with
   discharged `CloseTo (lhlReal _) uniform (lhlBound 2 42 14)`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Polynomial
open scoped NNReal

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]
    decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private noncomputable def exampleParams : MP12Params 2 25 12 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 500
  trapS := sampleTrapdoorMatrix 25 2 12 1
  ebarS := sampleBox (Fin 25) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem exampleParams_valid : exampleParams.Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le R hR := (mem_support_sampleTrapdoorMatrix_iff 25 2 12 1 R).mp hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 25) (B := 1) he
  e0_le e he := by
    simp only [exampleParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  margin := by
    dsimp only [exampleParams]
    norm_num
  margin_e := by
    dsimp only [exampleParams]
    norm_num

/-- Concrete LHL-compatible regime check: `n = 2`, `w = 12`, `mbar = 25 > n * w = 24`,
`B_R = 1`, `B_e = 1`, `B₁ = 500` satisfies `MP12Params.Valid 1` and gives
`smudgingBound = 600 / 1001 < 1`. -/
example :
    exampleParams.Valid 1 ∧
    2 * 12 < 25 ∧
    (smudgingBound 2 12 25 1 1 500 : ℝ) = 600 / 1001 ∧
    (smudgingBound 2 12 25 1 1 500 : ℝ) < 1 := by
  refine ⟨exampleParams_valid, by norm_num, ?_, ?_⟩ <;>
  · simp only [smudgingBound, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_one]
    norm_num

private def encodeBoolTag (b : Bool) : {u : Fin 2 → ZMod 2 // u ≠ 0} :=
  if b then ⟨![0, 1], by decide⟩ else ⟨![1, 0], by decide⟩

private theorem encodeBoolTag_injective : Function.Injective encodeBoolTag := by
  intro a b hab
  cases a <;> cases b <;> simp [encodeBoolTag] at hab ⊢

private abbrev tagMatchOTS : Signature.Scheme Bool Bool (CtBody 2 25 12) Bool where
  keyGen := pure (true, true)
  sign sk ct := pure (sk ^^ (ct.payload == 0))
  verify vk ct σ := σ == (vk ^^ (ct.payload == 0))

private theorem tagMatchOTS_correct : tagMatchOTS.Correct := by
  intro keys hkeys ct σ hσ
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
  subst hkeys hσ
  cases h : (ct.payload == 0) <;> simp [h]

/-- CHK-transformed MP12 decryption correctness via `mp12_cca2_correct` (with an injective
verification-key map into nonzero tags) and signature-tamper rejection (`none`). -/
example :
    Function.Injective encodeBoolTag ∧
    (∀ keys ∈ (ProbComp.eval (mp12Scheme exampleParams).keyGen).support, ∀ μ,
      ∀ c ∈ (ProbComp.eval ((mp12Scheme exampleParams).cca2Encrypt
          (OTS := tagMatchOTS) encodeBoolTag keys.1 μ)).support,
      (mp12Scheme exampleParams).cca2Decrypt (OTS := tagMatchOTS) encodeBoolTag keys.2 keys.1 c =
        some μ) ∧
    (mp12Scheme exampleParams).cca2Decrypt (OTS := tagMatchOTS) encodeBoolTag 0
      ⟨taggedMatrix 12 0 0 0, 0⟩ ⟨true, ⟨0, 0⟩, true⟩ = none :=
  ⟨encodeBoolTag_injective,
    fun _ hkeys μ _ hc => mp12_cca2_correct exampleParams exampleParams_valid encodeBoolTag
      tagMatchOTS_correct hkeys μ hc,
    by simp [TagPKE.cca2Decrypt]⟩

/-- Malformed-ciphertext boundary: on zero keys under nonzero tag `![1, 0]`, the valid zero
ciphertext decrypts to `some false`, whereas a ciphertext whose `e_bar` component equals `200`
(violating `IsShortErr` since `200 > B_e = 1`) is rejected with `none`. -/
example :
    let pk : PublicKey 2 25 12 := ⟨taggedMatrix 12 0 0 0, 0⟩
    let tag : Fin 2 → ZMod 2 := ![1, 0]
    mp12Decrypt exampleParams 0 pk tag ⟨0, 0⟩ = some false ∧
    mp12Decrypt exampleParams 0 pk tag ⟨Sum.elim (fun _ => 200) (fun _ => 0), 0⟩ = none := by
  have hu : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hH : frdMatrix 12 exampleParams.f ![1, 0] *
      (frdMatrix 12 exampleParams.f ![1, 0])⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (frdMatrix_isUnit exampleParams_valid.irreducible exampleParams_valid.natDegree hu))
  have hcols : (taggedMatrix 12 (0 : Matrix (Fin 2) (Fin 25) (ZMod (2 ^ 12)))
      (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ) 0).toCols₁ = 0 := Matrix.toCols₁_fromCols _ _
  have htag : tagMatrix exampleParams.f
      (⟨taggedMatrix 12 0 0 0, 0⟩ : PublicKey 2 25 12) ![1, 0] =
      taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0]) := by
    simp only [tagMatrix, taggedMatrix, taggedRightBlock, Matrix.toCols₁_fromCols,
      Matrix.toCols₂_fromCols, Matrix.zero_mul, sub_zero, zero_add]
  refine ⟨?_, ?_⟩
  · have hvec0 : (0 : Fin 25 ⊕ (Fin 2 × Fin 12) → ZMod (2 ^ 12)) =
        trapdoorLWE 12 (taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0])) 0 0 := by
      ext k
      rcases k with j | p <;> simp [trapdoorLWE]
    have hinv0 : invertLWE 12 0 (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ)
        (frdMatrix 12 exampleParams.f ![1, 0])
        (frdMatrix 12 exampleParams.f ![1, 0])⁻¹ 0 = (0, 0) := by
      rw [hvec0]
      exact invertLWE_trapdoorLWE 12 0 0 hH 0 0
        (fun p => by simp [projectedError]) (fun k => by simp)
    have hshort0 : IsShortErr exampleParams.Be exampleParams.B1
        (0 : Fin 25 ⊕ (Fin 2 × Fin 12) → ℤ) :=
      ⟨fun _ => by simp, fun _ => by simp⟩
    unfold mp12Decrypt mp12DecryptWith
    simp only [hu, ite_false, zero_add, hcols, htag, hinv0, hshort0, ← hvec0, and_self, ite_true,
      zero_dotProduct, sub_zero]
    rfl
  · let ebad : Fin 25 ⊕ (Fin 2 × Fin 12) → ℤ := Sum.elim (fun _ => 200) (fun _ => 0)
    have hvec : (Sum.elim (fun _ => 200) (fun _ => 0) : Fin 25 ⊕ (Fin 2 × Fin 12) → ZMod (2 ^ 12)) =
        trapdoorLWE 12 (taggedMatrix 12 0 0 (frdMatrix 12 exampleParams.f ![1, 0])) 0 ebad := by
      ext k
      rcases k with j | p <;> simp [trapdoorLWE, ebad]
    have hinv : invertLWE 12 0 (0 : Matrix (Fin 25) (Fin 2 × Fin 12) ℤ)
        (frdMatrix 12 exampleParams.f ![1, 0])
        (frdMatrix 12 exampleParams.f ![1, 0])⁻¹
        (Sum.elim (fun _ => 200) (fun _ => 0)) = (0, ebad) := by
      rw [hvec]
      refine invertLWE_trapdoorLWE 12 0 0 hH 0 ebad (fun p => ?_) (fun k => ?_)
      · simp [projectedError, ebad]
      · rcases k with j | p <;> simp [ebad]
    have hnot : ¬ IsShortErr exampleParams.Be exampleParams.B1 ebad := by
      intro hshort
      have h0 := hshort.1 0
      simp [exampleParams, ebad] at h0
    unfold mp12Decrypt mp12DecryptWith
    simp only [hu, ite_false, zero_add, hcols, hinv, hnot, and_false]

private noncomputable def lhlParamsBinary : MP12Params 2 42 14 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 2000
  trapS := sampleBinaryTrapdoor 42 2 14
  ebarS := sampleBox (Fin 42) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private noncomputable def lhlParamsCBD : MP12Params 2 42 14 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 2000
  trapS := sampleTrapdoorMatrix 42 2 14 1
  ebarS := sampleBox (Fin 42) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem lhlParamsBinary_valid : lhlParamsBinary.Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le _ hR := natAbs_le_one_of_mem_support_sampleBinaryTrapdoor hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 42) (B := 1) he
  e0_le e he := by
    simp only [lhlParamsBinary, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  margin := by dsimp only [lhlParamsBinary]; norm_num
  margin_e := by dsimp only [lhlParamsBinary]; norm_num

private theorem lhlParamsCBD_valid : lhlParamsCBD.Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le R hR := (mem_support_sampleTrapdoorMatrix_iff 42 2 14 1 R).mp hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 42) (B := 1) he
  e0_le e he := by
    simp only [lhlParamsCBD, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  margin := by dsimp only [lhlParamsCBD]; norm_num
  margin_e := by dsimp only [lhlParamsCBD]; norm_num

/-- Concrete LHL-discharged regime check: at `n = 2`, `w = 14`, `mbar = 42`, `B_R = 1`, `B_e = 1`,
`B₁ = 2000`, both binary and centered-binomial (`η = 1`) trapdoor samplers satisfy `Valid 1`,
`CloseTo (lhlReal _) uniform (lhlBound 2 42 14)`, and the total non-LWE statistical error is
`2 * lhlBound + smudgingBound = 7 / 32 + 1176 / 4001 < 1`. -/
example :
    lhlParamsBinary.Valid 1 ∧
    lhlParamsCBD.Valid 1 ∧
    CloseTo (lhlReal lhlParamsBinary) (PMF.uniformOfFintype _) (lhlBound 2 42 14) ∧
    CloseTo (lhlReal lhlParamsCBD) (PMF.uniformOfFintype _) (lhlBound 2 42 14) ∧
    (2 * (lhlBound 2 42 14 : ℝ) + (smudgingBound 2 14 42 1 1 2000 : ℝ)) = 7 / 32 + 1176 / 4001 ∧
    (2 * (lhlBound 2 42 14 : ℝ) + (smudgingBound 2 14 42 1 1 2000 : ℝ)) < 1 := by
  have hlhl : (lhlBound 2 42 14 : ℝ) = 7 / 64 := by
    simp only [lhlBound, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
      Real.coe_sqrt, NNReal.coe_pow]
    have hsq : Real.sqrt ((2 : ℝ) ^ (14 * 2) / (2 : ℝ) ^ 42) = 1 / 128 := by
      rw [show (2 : ℝ) ^ (14 * 2) / (2 : ℝ) ^ 42 = (1 / 128 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hsm : (smudgingBound 2 14 42 1 1 2000 : ℝ) = 1176 / 4001 := by
    simp only [smudgingBound, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_one]
    norm_num
  refine ⟨lhlParamsBinary_valid, lhlParamsCBD_valid,
    closeTo_lhlReal_of_binaryTrapdoor lhlParamsBinary rfl,
    closeTo_lhlReal_of_sampleTrapdoorMatrix lhlParamsCBD le_rfl rfl, ?_, ?_⟩ <;>
  · rw [hlhl, hsm]
    norm_num
