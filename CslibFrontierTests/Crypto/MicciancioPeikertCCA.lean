/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word
import CslibFrontier.Tactic.RealizePPT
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
5. **Word-level MP12 non-vacuity and boundary witnesses (`MicciancioPeikertCCA.Word`)**:
   instantiates `selTagCCA_of_decisionLWE`, `isEfficient_wordTagPKE`, and `isPPT_wordReduction`
   on a concrete non-vacuous parameter schedule (`n = 2`, `f = X ^ 2 + X + 1`, `η = 1`,
   `b1 = κ + 4`, `w = κ + 12`, `mbar = 4 * κ + 25`) and a concrete non-constant, input-reading,
   oracle-querying strict-PPT `WordSelTagAdversary`; checks word-level decryption correctness,
   challenge-tag oracle query rejection, and zero/wrong-length tag rejection.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Polynomial Turing.MultiTapeTM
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
  e1_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 2 × Fin 12) (B := 500) he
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

private noncomputable def lhlParams
    (trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)) : MP12Params 2 42 14 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 2000
  trapS := trapS
  ebarS := sampleBox (Fin 42) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem lhlParams_valid {trapS : ProbComp (Matrix (Fin 42) (Fin 2 × Fin 14) ℤ)}
    (htrap : ∀ R ∈ (ProbComp.eval trapS).support, ∀ j p, (R j p).natAbs ≤ 1) :
    (lhlParams trapS).Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le := htrap
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 42) (B := 1) he
  e0_le e he := by
    simp only [lhlParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox (ι := Unit) (B := 1) hx ()
  e1_le _ he := natAbs_le_of_mem_support_sampleBox (ι := Fin 2 × Fin 14) (B := 2000) he
  margin := by
    dsimp only [lhlParams]
    norm_num
  margin_e := by
    dsimp only [lhlParams]
    norm_num

/-- Concrete LHL-discharged regime check: at `n = 2`, `w = 14`, `mbar = 42`, `B_R = 1`, `B_e = 1`,
`B₁ = 2000`, both binary and centered-binomial (`η = 1`) trapdoor samplers satisfy `Valid 1`,
`CloseTo (lhlReal _) uniform (lhlBound 2 42 14)`, and the total non-LWE statistical error is
`2 * lhlBound + smudgingBound = 7 / 32 + 1176 / 4001 < 1`. -/
example :
    (lhlParams (sampleBinaryTrapdoor 42 2 14)).Valid 1 ∧
    (lhlParams (sampleTrapdoorMatrix 42 2 14 1)).Valid 1 ∧
    CloseTo (lhlReal (lhlParams (sampleBinaryTrapdoor 42 2 14))) (PMF.uniformOfFintype _)
      (lhlBound 2 42 14) ∧
    CloseTo (lhlReal (lhlParams (sampleTrapdoorMatrix 42 2 14 1))) (PMF.uniformOfFintype _)
      (lhlBound 2 42 14) ∧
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
  refine ⟨lhlParams_valid fun _ hR => natAbs_le_one_of_mem_support_sampleBinaryTrapdoor hR,
    lhlParams_valid fun R hR => (mem_support_sampleTrapdoorMatrix_iff 42 2 14 1 R).mp hR,
    closeTo_lhlReal_of_binaryTrapdoor _ rfl,
    closeTo_lhlReal_of_sampleTrapdoorMatrix _ le_rfl rfl, ?_, ?_⟩ <;>
  · rw [hlhl, hsm]
    norm_num

/-! ### Word-level MP12 non-vacuity and boundary witnesses -/

private theorem polyOfBits_true_true :
    polyOfBits [true, true] = (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  simp [polyOfBits, Finset.sum_range_succ]
  ring

private theorem concreteMargin (κ : ℕ) :
    4 * (2 ^ (κ + 4) + (4 * κ + 25) * 1) < 2 ^ (κ + 12) := by
  have hlt : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h1 : 2 ^ (κ + 4) = 16 * 2 ^ κ := by
    rw [pow_add]
    ring
  have h2 : 2 ^ (κ + 12) = 4096 * 2 ^ κ := by
    rw [pow_add]
    ring
  omega

private def probeSelTagAdv : WordSelTagAdversary where
  commit _ := pure ([true, false], [false, true])
  phase1 _ st pk := do
    let r1 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit [true, false] ++ pk)
    let r2 ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit st ++ pk)
    return (r1 ++ r2 ++ pk.take 1)
  phase2 _ st ct := do
    let r ← List.take 1 <$> ProbOracleComp.query ((), Cslib.Encoding.delimit [false, true] ++ ct)
    return (((st.headD false) != (r.headD false)) != (ct.headD false))

private theorem isPPT_probeSelTagAdv : probeSelTagAdv.IsPPT where
  commit := by realize_ppt [probeSelTagAdv]
  phase1 := by
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [probeSelTagAdv]
  phase2 := by
    have := Turing.MultiTapeTM.ComputableInPolyTime.delimit
    realize_ppt [probeSelTagAdv]

/-- Non-vacuity witness for `selTagCCA_of_decisionLWE`, `isEfficient_wordTagPKE`, and
`isPPT_wordReduction` on a concrete parameter schedule (`n = 2`, `f = X ^ 2 + X + 1`, `η = 1`,
`b1 = κ + 4`, `w = κ + 12`, `mbar = 4 * κ + 25`) and the non-constant oracle-querying
adversary `probeSelTagAdv`. -/
example :
    (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true])).IsEfficient ∧
    IsPPT encBool (wordReduction (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
      (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]) probeSelTagAdv) ∧
    (DecisionLWE (fun _ => 2) (fun κ => (4 * κ + 25) + 1) (fun κ => κ + 12)
        (fun κ => LWE.noiseLaw (κ + 12) 1) →
      (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
        (fun κ => κ + 4) (fun _ => [true, true])).SelTagCCA) := by
  have hn : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    by realize_ppt
  have hmbar : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => 4 * κ + 25) encUnary encUnary :=
    by realize_ppt
  have hw : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 12) encUnary encUnary :=
    by realize_ppt
  have hη : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary :=
    by realize_ppt
  have hb1 : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 4) encUnary encUnary :=
    by realize_ppt
  have hf : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => [true, true])
      encUnary encBits := by realize_ppt
  refine ⟨isEfficient_wordTagPKE hn hmbar hw hη hb1 hf,
    isPPT_wordReduction hn hmbar hw hη hb1 hf isPPT_probeSelTagAdv,
    fun hLWE => selTagCCA_of_decisionLWE hn hmbar hw hη hb1 hf (fun _ => by omega) (fun _ => rfl)
      (fun _ => polyOfBits_true_true ▸ irreducible_X_sq_add_X_add_one) concreteMargin
      (fun κ => by
        have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
        have h2 : 2 ^ (κ + 12) = 4096 * 2 ^ κ := by
          rw [pow_add]
          ring
        omega)
      (Filter.Eventually.of_forall fun κ => by omega)
      (Filter.Eventually.of_forall fun κ => by omega) hLWE⟩

/-- Word-level boundary witnesses: exact decryption correctness on valid tag `[true, false]` at
`κ = 0`, challenge-tag query rejection in `WordTagPKE.selTagOracle`, and rejection of zero
(`[false, false]`) and wrong-length (`[true]`) tags in `wordEncrypt` and `wordDecrypt`. -/
example :
    (∀ keys ∈ (ProbComp.eval (wordKeyGen (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
        0)).support, ∀ μ : Bool,
      ∀ ctWord ∈ (ProbComp.eval (wordEncrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12)
          (fun _ => 1) (fun κ => κ + 4) (fun _ => [true, true]) 0 keys.1 [true, false] μ)).support,
        wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
          (fun κ => κ + 4) (fun _ => [true, true]) 0 keys.2 keys.1 [true, false] ctWord =
          some μ) ∧
    (wordTagPKE (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
        (fun κ => κ + 4) (fun _ => [true, true])).selTagOracle 0 [] [] [true, false]
        ((), Cslib.Encoding.delimit [true, false] ++ [true, true]) () = pure ([], ()) ∧
    wordEncrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [false, false] true = pure [] ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [false, false] [] = none ∧
    wordDecrypt (fun _ => 2) (fun κ => 4 * κ + 25) (fun κ => κ + 12) (fun _ => 1)
      (fun κ => κ + 4) (fun _ => [true, true]) 0 [] [] [true] [] = none :=
  ⟨fun _ hkeys μ _ hct => wordTagPKE_correct_valid (by omega) rfl
      (polyOfBits_true_true ▸ irreducible_X_sq_add_X_add_one) (concreteMargin 0) (by norm_num)
      hkeys (by decide) μ hct,
    by simp [WordTagPKE.selTagOracle],
    wordEncrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [false, false] true (by decide),
    wordDecrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [] [false, false] [] (by decide),
    wordDecrypt_of_isValidTagWord_eq_false _ _ _ _ _ _ 0 [] [] [true] [] (by decide)⟩
