/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity, Boundary, and Attack Witnesses for CKKS `IND-CPA^D` and TFHE Variance

External-module witnesses (without `import all`) exercising
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE`:

1. **Stateful `IND-CPA^D` oracle boundary & `Eval` witness**: verifies `Dec` returns `none` on
   mismatching plaintext pairs `m₀ ≠ m₁`, returns `some (m + e)` when `m₀ = m₁`, and tracks
   homomorphic addition across `Eval` into subsequent `Dec` queries.
2. **Noise-flooding `IND-CPA^D` restoration witness (`< 1` smudging loss)**: instantiates
   `indCPADAdvantage_ckksFloodedFreshScheme_le` at `d = 2, q = 101, M_max = 4, B_e = 1, B_sm = 10,
   q_D = 1` with explicit smudging loss `4 / 21 < 1`.
3. **Algebraic Li–Micciancio key recovery (`d = 2, q = 17`)**: recovers a nontrivial secret
   `s = ![3, 5]` from an invertible-mask noisy ciphertext via both `centerLiftPoly` and complex-slot
   `CKKS.decrypt` + `CKKS.encode`.
4. **One-time passive vs. `IND-CPA^D` separation witnesses**: at prime `q = 17, d = 1` (`B_e = 1`),
   proves unit-mask closeness `1 / 17`, exact `IND-CPA^D` advantage `= 1` on unit-mask CKKS, exact
   advantage `= 16 / 17` on unmodified `CKKS.ciphertextLaw`, and exact advantage `= 1` on
   complex-slot `CKKS.decrypt` unit-mask CKKS at `d = 2, q = 17, Δ = 100`.
5. **TFHE blind-rotation additive noise variance and Chebyshev PBS decoding bounds**: under
   Rademacher (`±1`, mean `0`, variance `1`) RGSW errors, exercises exact `blindRotateNoise`
   phase decomposition, external-product variance `≤ 88`, 2-step adaptive blind-rotation variance
   `≤ 176`, per-coefficient Chebyshev tail `≤ 11 / 25 < 1`, and `< 1` PBS decoding-error bounds
   via both `succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance` (`q = 2048`) and
   `succProbability_pbsDecodeErrorGame_le_of_variance` (`pbsNoiseMarginOK` at `q = 65536`).
-/

namespace CslibFrontierTests.Crypto.CKKSAndTFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS
open Cslib.Crypto.RLWE.TFHE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Stateful `IND-CPA^D` Oracle Boundary and `Eval` Witness -/

/-- Concrete `IND-CPA^D` oracle boundary check at `d = 2, q = 17`: `Dec` blocks queries with
`m₀ ≠ m₁` (`none`), reveals `m + e` when `m₀ = m₁`, and `Eval` updates plaintexts and ciphertexts
consistently so `Dec` on the evaluated sum reveals `(m + m) + (e + e)`. -/
theorem witness_indCPADOracle_boundary :
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, 0]
    let scheme := standardCKKSScheme (d := 2) (q := 17) (PMF.pure 0) (PMF.pure e)
    let prog : ProbOracleComp
        (indCPADSpec (Negacyclic ℤ 2) (Ciphertext 2 17) Unit (Negacyclic ℤ 2))
        (Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2)) := do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
      let dMismatch ← ProbOracleComp.query (INDCPADQuery.dec 0)
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
      let dMatch ← ProbOracleComp.query (INDCPADQuery.dec 1)
      let _ ← ProbOracleComp.query (INDCPADQuery.eval () [1, 1])
      let dEval ← ProbOracleComp.query (INDCPADQuery.dec 2)
      return (dMismatch, dMatch, dEval)
    (ProbOracleComp.runWith (indCPADOracle scheme () 0 false) prog ⟨[]⟩).map Prod.fst =
      PMF.pure (none, some (m₀ + e), some ((m₀ + m₀) + (e + e))) := by
  intro e m₀ m₁ scheme prog
  have hne : m₀ ≠ m₁ := by
    intro h
    have h0 := congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h
    revert h0
    decide
  have hnw1 : ∀ i : Fin 2, |((m₀ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]; norm_num)
  have hnw2 : ∀ i : Fin 2, |(((m₀ + m₀) + (e + e)).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]; norm_num)
  simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPADOracle,
    scheme, standardCKKSScheme, runWith_norm, pmf_norm, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hne,
    Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, zero_add]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  have hph1 : centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) =
      m₀ + e := by
    rw [CKKS.phase_encrypt]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw1
  have hph2 : centerLiftPoly
      (((0 : Ciphertext 2 17) + CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e +
        CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) = (m₀ + m₀) + (e + e) := by
    rw [Ciphertext.phase_add, Ciphertext.phase_add, Ciphertext.phase_zero, zero_add,
      CKKS.phase_encrypt]
    have hsum : castPoly (q := 17) (m₀ + e) + castPoly (q := 17) (m₀ + e) =
        castPoly (q := 17) ((m₀ + m₀) + (e + e)) := by
      simp only [map_add]
      ring
    rw [hsum]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw2
  rw [hph1, hph2]

/-! ### 2. Noise-Flooding Restoration Bound Witness (`< 1` Loss) -/

/-- Concrete CKKS noise-flooding restoration witness at `d = 2, q = 101, M_max = 4, B_e = 1,
B_sm = 10, q_D = 1`: `indCPADAdvantage_ckksFloodedFreshScheme_le` bounds `IND-CPA^D` advantage by
the plaintext-simulated advantage `indCPADSimAdvantage` (whose game law equals passive `IND-CPA`
for `toPassiveAdversary`) plus `4 / 21 < 1`. -/
theorem witness_ckks_flooding_restoration
    (secretLaw : PMF (Negacyclic (ZMod 101) 2))
    (errorIntLaw : PMF (Negacyclic ℤ 2))
    (herr : ∀ e ∈ errorIntLaw.support, ∀ i : Fin 2, |e.coeffs i| ≤ (1 : ℤ))
    (A : INDCPADAdversary (BoundedPoly 2 4) (Ciphertext 2 101) Unit Empty (Negacyclic ℤ 2))
    (hA : DecQueryBounded A 1) :
    indCPADAdvantage (ckksFloodedFreshScheme (M_max := 4) 10 secretLaw errorIntLaw) A ≤
      indCPADSimAdvantage (ckksFloodedFreshScheme (M_max := 4) 10 secretLaw errorIntLaw)
        (fun _ m => ProbComp.eval (ckksIdealDecComp 10 m)) A +
      (4 / 21 : ℝ≥0) ∧ (4 / 21 : ℝ≥0) < 1 := by
  have hbase := indCPADAdvantage_ckksFloodedFreshScheme_le (d := 2) (q := 101) (M_max := 4)
    (B_e := 1) (B_sm := 10) secretLaw errorIntLaw herr (by decide) A hA
  have hval : (2 : ℝ≥0) * ((1 : ℕ) : ℝ≥0) *
      (((2 : ℕ) * (1 : ℕ) : ℝ≥0) / (2 * (10 : ℕ) + 1 : ℝ≥0)) = (4 / 21 : ℝ≥0) := by
    norm_num
  refine ⟨?_, by norm_num⟩
  simpa only [hval] using hbase

/-! ### 3. Algebraic Li–Micciancio Key Recovery (`d = 2, q = 17`) -/

/-- Concrete unit `1 + 2X ∈ Negacyclic (ZMod 17) 2` with inverse `7 + 3X` (`5 * 7 ≡ 1 mod 17`). -/
private def unitMask2_17 : (Negacyclic (ZMod 17) 2)ˣ where
  val := Negacyclic.ofCoeffs ![1, 2]
  inv := Negacyclic.ofCoeffs ![7, 3]
  val_inv := by
    ext i
    fin_cases i <;> decide
  inv_val := by
    ext i
    fin_cases i <;> decide

/-- Concrete deterministic Li–Micciancio secret-key recovery at `d = 2, q = 17` with nontrivial
secret `s = ![3, 5]`, invertible mask `1 + 2X`, plaintext `![2, -1]`, and nonzero noise `![1, -1]`,
for both centered-lift and complex-slot `CKKS.decrypt` (`Δ = 100`) observations. -/
theorem witness_liMicciancio_key_recovery_d2 :
    let s : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, 5]
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := CKKS.encrypt s unitMask2_17.val m e
    recoverSecret unitMask2_17 ct (centerLiftPoly (ct.phase s)) = s ∧
    recoverSecret unitMask2_17 ct
      (CKKS.encode (m := 1) le_rfl 100
        (CKKS.decrypt (pow_ne_zero 1 two_ne_zero) 100 s ct)) = s := by
  intro s m e ct
  have hnw : ∀ i : Fin 2, |((m + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m, e, Negacyclic.coeffs_add, Pi.add_apply]; norm_num)
  exact ⟨recoverSecret_encrypt_eq s unitMask2_17 m e hnw,
    recoverSecret_of_decrypt_eq (m := 1) le_rfl (by norm_num : (100 : ℝ) ≠ 0) s unitMask2_17 m e
      hnw⟩

/-! ### 4. One-Time Passive vs. `IND-CPA^D` Advantage `= 1` and `= 16 / 17` Separation -/

private noncomputable def ternaryErr1 : PMF (Negacyclic ℤ 1) :=
  (PMF.uniformOfFintype (Fin 3)).map fun k =>
    Negacyclic.ofCoeffs fun _ => if k = 0 then (-1 : ℤ) else if k = 1 then 0 else 1

private noncomputable def ternaryErr2 : PMF (Negacyclic ℤ 2) :=
  (PMF.uniformOfFintype (Fin 3)).map fun k =>
    Negacyclic.ofCoeffs fun _ => if k = 0 then (-1 : ℤ) else if k = 1 then 0 else 1

/-- Simultaneous passive-closeness and exact `IND-CPA^D` break witness at prime `q = 17, d = 1`:
1. `unitMaskLaw 1 17` is within `1 / 17` total-variation distance of uniform;
2. `liMicciancioAdversary` (1 decryption query) breaks unit-mask CKKS with exact advantage `1`;
3. the same adversary breaks unmodified `CKKS.ciphertextLaw` with exact advantage `16 / 17`. -/
theorem witness_liMicciancio_prime17_separation
    (secretLaw : PMF (Negacyclic (ZMod 17) 1)) :
    let m₀ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![0]
    let m₁ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![3]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    CloseTo (unitMaskLaw 1 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) 1))
      ((((17 : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) ∧
    DecQueryBounded (liMicciancioAdversary (q := 17) 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSScheme secretLaw ternaryErr1)
      (liMicciancioAdversary 1 m₀ m₁) = 1 ∧
    indCPADAdvantage (standardCKKSScheme secretLaw ternaryErr1)
      (liMicciancioAdversary 1 m₀ m₁) = 16 / 17 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hsupp : ∀ e ∈ ternaryErr1.support, ∀ i : Fin 1,
      e.coeffs i = -1 ∨ e.coeffs i = 0 ∨ e.coeffs i = 1 := by
    intro e he i
    simp only [ternaryErr1, PMF.support_map, Set.mem_image] at he
    obtain ⟨k, _, rfl⟩ := he
    fin_cases k <;> simp
  have herr : ∀ e ∈ ternaryErr1.support, ∀ i : Fin 1, |e.coeffs i| ≤ (1 : ℤ) := fun e he i => by
    rcases hsupp e he i with h | h | h <;> simp [h]
  have hnw0 : ∀ e ∈ ternaryErr1.support, ∀ i : Fin 1, |(e.coeffs i : ℝ)| < (17 : ℝ) / 2 :=
    fun e he i => by rcases hsupp e he i with h | h | h <;> (rw [h]; norm_num)
  have hnwL : ∀ e ∈ ternaryErr1.support, ∀ i : Fin 1, |((m₀ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 :=
    fun e he i => by
      rw [Fin.eq_zero i]
      rcases hsupp e he 0 with h | h | h <;>
        (simp only [Negacyclic.coeffs_add, Pi.add_apply, m₀, Matrix.cons_val_zero, h]; norm_num)
  have hnwR : ∀ e ∈ ternaryErr1.support, ∀ i : Fin 1, |((m₁ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 :=
    fun e he i => by
      rw [Fin.eq_zero i]
      rcases hsupp e he 0 with h | h | h <;>
        (simp only [Negacyclic.coeffs_add, Pi.add_apply, m₁, Matrix.cons_val_zero, h]; norm_num)
  have hsep : ∃ i : Fin 1, 2 * (1 : ℤ) < |m₁.coeffs i - m₀.coeffs i| :=
    ⟨0, by decide⟩
  have hstd := indCPADAdvantage_standardCKKSScheme_prime_eq 1 secretLaw ternaryErr1 m₀ m₁
    herr hnw0 hnwL hnwR hsep
  have h16 : (1 : ℝ≥0) - (17 : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : ((17 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    rw [NNReal.coe_sub hle]
    norm_num
  refine ⟨closeTo_unitMaskLaw_uniform_prime 17,
    decQueryBounded_liMicciancioAdversary 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSScheme_eq_one 1 secretLaw ternaryErr1 m₀ m₁
      herr hnw0 hnwL hnwR hsep,
    hstd.trans h16⟩

/-- Exact `IND-CPA^D` advantage `= 1` break witness against the complex-slot `CKKS.decrypt` oracle
at `d = 2` (`m = 1`), `q = 17`, `Δ = 100`, `B_e = 1`. -/
theorem witness_liMicciancio_decoded_d2_eq_one
    (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    indCPADAdvantage (unitMaskCKKSDecodedScheme (m := 1) 100 secretLaw ternaryErr2)
      (liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁) = 1 := by
  intro m₀ m₁
  have hsupp : ∀ e ∈ ternaryErr2.support, ∀ i : Fin 2,
      e.coeffs i = -1 ∨ e.coeffs i = 0 ∨ e.coeffs i = 1 := by
    intro e he i
    simp only [ternaryErr2, PMF.support_map, Set.mem_image] at he
    obtain ⟨k, _, rfl⟩ := he
    fin_cases k <;> simp
  have herr : ∀ e ∈ ternaryErr2.support, ∀ i : Fin 2, |e.coeffs i| ≤ (1 : ℤ) := fun e he i => by
    rcases hsupp e he i with h | h | h <;> simp [h]
  have hnw0 : ∀ e ∈ ternaryErr2.support, ∀ i : Fin 2, |(e.coeffs i : ℝ)| < (17 : ℝ) / 2 :=
    fun e he i => by rcases hsupp e he i with h | h | h <;> (rw [h]; norm_num)
  have hnwL : ∀ e ∈ ternaryErr2.support, ∀ i : Fin 2, |((m₀ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 :=
    fun e he i => by
      have hi := hsupp e he i
      fin_cases i <;> rcases hi with h | h | h <;>
        (simp only [Negacyclic.coeffs_add, Pi.add_apply, m₀, h]; norm_num)
  have hnwR : ∀ e ∈ ternaryErr2.support, ∀ i : Fin 2, |((m₁ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 :=
    fun e he i => by
      have hi := hsupp e he i
      fin_cases i <;> rcases hi with h | h | h <;>
        (simp only [Negacyclic.coeffs_add, Pi.add_apply, m₁, h]; norm_num)
  exact indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one (m := 1) le_rfl (by norm_num) 1
    secretLaw ternaryErr2 m₀ m₁ herr hnw0 hnwL hnwR ⟨0, by decide⟩

/-! ### 5. TFHE Blind-Rotation Additive Noise Variance and PBS Decoding Witnesses -/

private def rademacherVal (b : Bool) : ℤ := if b then 1 else -1

private theorem expect_rademacher :
    Probability.PMF.expect (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) = 0 := by
  simp only [Probability.PMF.expect, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, rademacherVal]
  norm_num

private theorem variance_rademacher :
    Probability.PMF.variance (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) = 1 := by
  rw [Probability.PMF.variance_eq_expect_sq_sub_sq, expect_rademacher, zero_pow two_ne_zero,
    sub_zero]
  simp only [Probability.PMF.expect, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, rademacherVal]
  norm_num

private def signLUT2048 : ZMod (2 * 4) → ZMod 2048 :=
  fun k => if k.val < 4 then (512 : ZMod 2048) else (-512 : ZMod 2048)

private theorem signLUT2048_negacyclic : IsNegacyclicLUT 4 2048 signLUT2048 := by
  intro k
  fin_cases k <;> decide

private def signLUT65536 : ZMod (2 * 4) → ZMod 65536 :=
  fun k => if k.val < 4 then (16384 : ZMod 65536) else (-16384 : ZMod 65536)

private theorem signLUT65536_negacyclic : IsNegacyclicLUT 4 65536 signLUT65536 := by
  intro k
  fin_cases k <;> decide

/-- Concrete TFHE external-product (`≤ 88`), 2-step adaptive blind-rotation additive variance
(`≤ 176`), and per-coefficient Chebyshev tail (`≤ 11 / 25 < 1` at `B = 20`) witness at `d = 4`,
`n = 2`, `q = 2048`, `b_g = 1`, `ℓ = 11` under Rademacher (`±1`, variance `1`) RGSW errors. -/
theorem witness_tfhe_blindRotate_variance_and_chebyshev
    (S : Negacyclic (ZMod 2048) 4) (s_in : Fin 2 → Bool)
    (a₀ a₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (ct : Ciphertext 4 2048) (a : Fin 2 → ZMod 8) (b : ZMod 8) (i : Fin 4) :
    let μ_step : RGSWCoeffIdx 4 11 → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    let μ : Fin 2 → RGSWCoeffIdx 4 11 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    Probability.PMF.variance (Probability.PMF.pi μ_step)
      (fun ω => ((rgswExtNoise 1 11 ct (rgswErrPoly₀ rademacherVal ω)
        (rgswErrPoly₁ rademacherVal ω)).coeffs i : ℝ)) ≤ 88 ∧
    Probability.PMF.variance (bkCoeffProductLaw μ)
      (fun ω => ((blindRotateNoiseOfSample 1 S s_in a₀ a₁ rademacherVal a b
        (testPoly signLUT2048) ω).coeffs i : ℝ)) ≤ 176 ∧
    ((bkCoeffProductLaw μ).toOuterMeasure
      {ω | (20 : ℝ) ≤ |((blindRotateNoiseOfSample 1 S s_in a₀ a₁ rademacherVal a b
        (testPoly signLUT2048) ω).coeffs i : ℝ)|}).toReal ≤ 11 / 25 := by
  intro μ_step μ
  have hmean : ∀ idx, Probability.PMF.expect (μ_step idx) (fun x => (rademacherVal x : ℝ)) = 0 :=
    fun _ => expect_rademacher
  have hvar : ∀ idx, Probability.PMF.variance (μ_step idx) (fun x => (rademacherVal x : ℝ)) ≤
      (1 : ℝ) ^ 2 := fun _ => by
    rw [variance_rademacher]
    norm_num
  have hext := variance_rgswExtNoise_le 1 11 ct rademacherVal μ_step 1 hmean hvar i
  have hbr := variance_blindRotateNoise_le 1 S s_in a₀ a₁ rademacherVal μ 1
    (fun _ => hmean) (fun _ => hvar) a b (testPoly signLUT2048) i
  have hcheb := blindRotateNoise_chebyshev_coeff_le 1 S s_in a₀ a₁ rademacherVal μ 1 20
    (by norm_num) (fun _ => hmean) (fun _ => hvar) a b (testPoly signLUT2048) i
  have h88 : rgswExtVarianceBound 4 1 11 1 = 88 := by
    unfold rgswExtVarianceBound
    norm_num
  have h176 : blindRotateVarianceBound 2 4 1 11 1 = 176 := by
    unfold blindRotateVarianceBound rgswExtVarianceBound
    norm_num
  refine ⟨hext.trans_eq h88, hbr.trans_eq h176, hcheb.trans ?_⟩
  rw [h176]
  norm_num

/-- Concrete `< 1` PBS decoding-error probability witnesses under Rademacher (`±1`, variance `1`)
bootstrapping-key noise via both:
1. `succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance` at `q = 2048, B_br = 100`
   (decoding error `≤ 176 / 101² < 1 / 50`);
2. `succProbability_pbsDecodeErrorGame_le_of_variance` via `TFHE.pbsNoiseMarginOK` at
   `q = 65536, ℓ = 16, B_rgsw = 20` (decoding error `≤ 256 / 441 < 1`). -/
theorem witness_tfhe_pbs_chebyshev_lt_one
    (sInLaw : PMF (Fin 2 → Bool))
    (sRLWE2048 : PMF (Negacyclic (ZMod 2048) 4))
    (sRLWE65536 : PMF (Negacyclic (ZMod 65536) 4)) :
    let μ11 : Fin 2 → RGSWCoeffIdx 4 11 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let μ16 : Fin 2 → RGSWCoeffIdx 4 16 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let ksk11 : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure 0
    let ksk16 : PMF (Fin 4 → Fin 16 → ℤ) := PMF.pure 0
    (pbsDecodeErrorGame 1 1 sInLaw sRLWE2048 (PMF.pure 0) (bkErrLawOfCoeff rademacherVal μ11)
      ksk11 signLUT2048 6 (3 : ZMod 4)).succProbability < 1 / 50 ∧
    (pbsDecodeErrorGame 1 1 sInLaw sRLWE65536 (PMF.pure 0) (bkErrLawOfCoeff rademacherVal μ16)
      ksk16 signLUT65536 6 (3 : ZMod 4)).succProbability < 1 := by
  intro μ11 μ16 ksk11 ksk16
  have hmean : ∀ {ℓ : ℕ} (_k : Fin 2) (_idx : RGSWCoeffIdx 4 ℓ),
      Probability.PMF.expect (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) = 0 :=
    fun _ _ => expect_rademacher
  have hvar : ∀ {ℓ : ℕ} (_k : Fin 2) (_idx : RGSWCoeffIdx 4 ℓ),
      Probability.PMF.variance (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) ≤
        (1 : ℝ) ^ 2 := fun _ _ => by
    rw [variance_rademacher]
    norm_num
  have htol2048 : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * ↑(0 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) + (1 + ↑(2 : ℕ)) / 2 →
      signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    have hlt2 : |(δ : ℚ)| < (2 : ℤ) := by
      have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
      rw [hmod] at hδ
      norm_num at hδ ⊢
      linarith
    rcases abs_lt.mp hlt2 with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  have htol65536 : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(65536 : ℕ) * ↑(0 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(65536 % (2 * 4) : ℕ) / ↑(65536 : ℕ) + (1 + ↑(2 : ℕ)) / 2 →
      signLUT65536 (6 + ↑δ) = signLUT65536 6 := by
    intro δ hδ
    have hlt2 : |(δ : ℚ)| < (2 : ℤ) := by
      have hmod : (↑(65536 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
      rw [hmod] at hδ
      norm_num at hδ ⊢
      linarith
    rcases abs_lt.mp hlt2 with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  constructor
  · have h1 := succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance (p := 4)
      1 1 0 100 0 sInLaw sRLWE2048 (PMF.pure 0) rademacherVal μ11 1 ksk11
      hmean hvar (by decide) (by decide) signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4)
      (by decide) (by decide) htol2048 0 0 (by simp [PMF.toOuterMeasure_pure_apply])
      (by simp [ksk11, PMF.toOuterMeasure_pure_apply])
    refine h1.trans_lt ?_
    simp only [zero_add, add_zero, blindRotateVarianceBound, rgswExtVarianceBound]
    rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
    norm_num
  · have hmargin : pbsNoiseMarginOK 2 4 1 16 20 1 16 0 4 65536 := by
      unfold pbsNoiseMarginOK
      decide
    have h2 := succProbability_pbsDecodeErrorGame_le_of_variance (p := 4)
      1 1 0 20 0 sInLaw sRLWE65536 (PMF.pure 0) rademacherVal μ16 1 ksk16
      hmean hvar (by decide) (by decide) signLUT65536 signLUT65536_negacyclic 6 (3 : ZMod 4)
      (by decide) hmargin htol65536 0 0 (by simp [PMF.toOuterMeasure_pure_apply])
      (by simp [ksk16, PMF.toOuterMeasure_pure_apply])
    refine h2.trans_lt ?_
    simp only [zero_add, add_zero]
    rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
    norm_num

end CslibFrontierTests.Crypto.CKKSAndTFHE
