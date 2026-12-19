/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.HQC.RMRS
public import CslibFrontier.Crypto.Protocols.HQC.SaltedFO
public import CslibFrontier.Crypto.Protocols.McEliece.NiederreiterKEM
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Code-Based PQC Verification Suite (HQC RMRS / Salted-FO and Classic McEliece)

Substantive executable, boundary, and instantiability checks for:

1. **HQC Concatenated RMRS Codec (`HQC-128`, `HQC-192`, `HQC-256`)**:
   kernel-checked dimensions, guaranteed decoding radii (`1535, 2719, 4799`), concatenated minimum
   distance bounds (`5952, 10560, 18880`), ring truncation identities, and an explicit weight-`1536`
   (`guaranteedRadius .hqc1 + 1`) sharpness boundary witness corrupting `16 = t₁ + 1` inner blocks
   to weight `96 = 32 * μ`.
2. **HQC Salted-FO (`FO^⊥_salted`)**:
   concrete `HQC-128` QROM message-space overhead non-vacuity at `q = 2^30`, plus a zero-failure
   salted-FO `CORR` hop instantiation where `2 * ω * ωᵣ + ωₑ ≤ Δ`.
3. **Classic McEliece Parameter Sanity (`mceliece348864`, `mceliece460896`, `mceliece6688128`)**:
   kernel-checked co-dimensions, dimensions, Goppa distance lower bounds, byte alignment, and code
   rate `> 1/2`.
4. **Multi-Error (`t = 2`) Binary Irreducible Goppa Code over `𝔽₈ = BinaryField 3`**:
   explicit construction of the `[8, ≥ 2, ≥ 5]` binary irreducible Goppa code `Γ(𝔽₈, X² + X + 1)`,
   proving irreducibility of `X² + X + 1` over `𝔽₈`, `d_min ≥ 5`, `dim ≥ 2` via
   `le_goppaDim_add_mul`, instantiating `goppaFiniteCodeOfIrreducible`, checking concrete
   weight-`2` syndrome recovery, `Fintype.card (McElieceError 8 2) = 28`, and nontrivial QROM
   overhead `4 / √28 < 1`.
-/

public section

namespace CslibFrontierTests.Crypto.CodeBasedPQC

open Cslib Cslib.BitString Polynomial Finset Cslib.Code Cslib.Quantum Cslib.Crypto Cslib.Crypto.HQC
open Cslib.Crypto.HQC.RMRS Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HQC
open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open Cslib.Crypto.Protocols.McEliece Cslib.Crypto.Protocols.McEliece.Goppa
open scoped NNReal

/-! ### 1. HQC-128 / HQC-192 / HQC-256 RMRS Parameters & Radius Sharpness Witness -/

/-- Kernel-checked HQC-128, HQC-192, and HQC-256 concatenated RMRS dimensions, decoding radii,
concatenated minimum distance bounds, and ring truncation identities. -/
theorem hqc_rmrs_parameters_verified :
    messageBits .hqc1 = 128 ∧
    codewordBits .hqc1 = 17664 ∧
    ringLen .hqc1 = 17669 ∧
    hqc128Params.codeLen = codewordBits .hqc1 ∧
    guaranteedRadius .hqc1 = 1535 ∧
    concatenatedMinDistBound .hqc1 = 5952 ∧
    messageBits .hqc3 = 192 ∧
    codewordBits .hqc3 = 35840 ∧
    ringLen .hqc3 = 35851 ∧
    hqc192Params.codeLen = codewordBits .hqc3 ∧
    guaranteedRadius .hqc3 = 2719 ∧
    concatenatedMinDistBound .hqc3 = 10560 ∧
    messageBits .hqc5 = 256 ∧
    codewordBits .hqc5 = 57600 ∧
    ringLen .hqc5 = 57637 ∧
    hqc256Params.codeLen = codewordBits .hqc5 ∧
    guaranteedRadius .hqc5 = 4799 ∧
    concatenatedMinDistBound .hqc5 = 18880 := by
  decide

/-- Explicit sharpness boundary error vector for `HQC-128` of weight `1536 = guaranteedRadius + 1`:
places exactly `96 = innerThreshold .hqc1` bit flips (32 flips in each of the 3 RM copies) in
each of the first `16 = capacity .hqc1 + 1` inner blocks and `0` elsewhere. -/
def rmrs128BoundaryError : BitString (codewordBits .hqc1) :=
  fun idx =>
    let q := (codewordIndexEquiv .hqc1).symm idx
    decide (q.fst.val < 16 ∧ (BitString.equivFin 7 q.snd.snd).val < 32)

private theorem weight_rmrs128BoundaryError_block (i : Fin (outerBlockLen .hqc1)) :
    weight (blockSlice .hqc1 rmrs128BoundaryError i) = if i.val < 16 then 96 else 0 := by
  have hslice : blockSlice .hqc1 rmrs128BoundaryError i = fun x =>
      decide (i.val < 16 ∧ (BitString.equivFin 7 x.snd).val < 32) := by
    funext x
    simp only [blockSlice, rmrs128BoundaryError, Equiv.symm_apply_apply]
  rw [hslice]
  by_cases hi : i.val < 16
  · rw [ite_eq_left hi]
    have hfilt : (Finset.univ.filter fun x : Fin (multiplicity .hqc1) × Code.RMPoint =>
        decide (i.val < 16 ∧ (BitString.equivFin 7 x.snd).val < 32) = true) =
        (Finset.univ : Finset (Fin (multiplicity .hqc1))) ×ˢ
          (Finset.univ.filter fun p : Code.RMPoint => (BitString.equivFin 7 p).val < 32) := by
      ext ⟨d, p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hi,
        Finset.mem_product]
    rw [weight, hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hrm : (Finset.univ.filter fun p : Code.RMPoint =>
        (BitString.equivFin 7 p).val < 32).card = 32 := by
      have heq : (Finset.univ.filter fun p : Code.RMPoint =>
          (BitString.equivFin 7 p).val < 32).card =
          (Finset.univ.filter fun k : Fin (2 ^ 7) => k.val < 32).card := by
        refine Finset.card_bij (fun p _ => BitString.equivFin 7 p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          exact (BitString.equivFin 7).injective h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨(BitString.equivFin 7).symm k, ?_, Equiv.apply_symm_apply _ k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact hk
      rw [heq]
      decide
    rw [hrm]
    decide
  · rw [ite_eq_right hi]
    rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp only [decide_eq_true_eq, hi, false_and, not_false_eq_true]

/-- **RMRS guaranteed radius sharpness witness (`HQC-128`)**: `rmrs128BoundaryError` has exact
binary Hamming weight `1536 = guaranteedRadius .hqc1 + 1` and drives `16 = capacity .hqc1 + 1`
inner blocks to error weight `≥ 96 = innerThreshold .hqc1`, exceeding the outer Reed--Solomon
capacity `t₁ = 15`. -/
theorem rmrs128BoundaryError_sharpness :
    weight rmrs128BoundaryError = guaranteedRadius .hqc1 + 1 ∧
    (Finset.univ.filter fun i : Fin (outerBlockLen .hqc1) =>
      innerThreshold .hqc1 ≤ weight (blockSlice .hqc1 rmrs128BoundaryError i)).card =
      HQCReedSolomonInstance.hqc1.capacity + 1 := by
  constructor
  · rw [weight_eq_sum_blockSlice]
    have hsum : (∑ i : Fin (outerBlockLen .hqc1),
        weight (blockSlice .hqc1 rmrs128BoundaryError i)) =
        ∑ i : Fin (outerBlockLen .hqc1), if i.val < 16 then 96 else 0 :=
      Finset.sum_congr rfl fun i _ => weight_rmrs128BoundaryError_block i
    rw [hsum]
    decide
  · have hfilt : (Finset.univ.filter fun i : Fin (outerBlockLen .hqc1) =>
        innerThreshold .hqc1 ≤ weight (blockSlice .hqc1 rmrs128BoundaryError i)) =
        Finset.univ.filter fun i : Fin (outerBlockLen .hqc1) => i.val < 16 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, weight_rmrs128BoundaryError_block]
      by_cases hi : i.val < 16
      · rw [ite_eq_left hi]
        exact ⟨fun _ => hi, fun _ => by decide⟩
      · rw [ite_eq_right hi]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h hi⟩
    rw [hfilt]
    decide

/-! ### 2. HQC Salted-FO Non-Vacuity & Zero-Failure Regime Instantiation -/

/-- Non-vacuity check for `hqc128SaltedFO_qrom_advantage_le_semiclassical` at `q = 2^30` quantum
queries: the message-and-salt QROM term `4 * 2^30 / √(2^128 * 2^128)` is strictly below
`2^(-90)`. -/
theorem hqc128SaltedFO_qrom_overhead_small :
    4 * ((2 : ℝ) ^ (30 : ℕ)) / Real.sqrt (((2 : ℝ) ^ (128 : ℕ)) * ((2 : ℝ) ^ (128 : ℕ))) <
      1 / ((2 : ℝ) ^ (90 : ℕ)) := by
  have hsq : Real.sqrt (((2 : ℝ) ^ (128 : ℕ)) * ((2 : ℝ) ^ (128 : ℕ))) = (2 : ℝ) ^ (128 : ℕ) :=
    Real.sqrt_mul_self (by positivity)
  rw [hsq]
  norm_num

/-- Sparse weight-`1` RMRS `PKEParams` over `HQC-128` geometry satisfying `2 * ω * ωᵣ + ωₑ ≤ Δ`
(`3 ≤ 1535`), witnessing the exact zero-failure regime of `hqcSaltedCORR_advantage_le`. -/
@[expose] def hqc128ZeroFailParams : PKEParams :=
  rmrsPKEParams .hqc1 1 1 1 (by decide) (by decide) (by decide)

/-- In the zero-failure regime (`2 * ω * ωᵣ + ωₑ ≤ Δ`), the salted-FO `CORR` hop advantage
vanishes identically (`= 0`). -/
theorem hqc128ZeroFail_saltedCORR_zero
    {JointPrefix RejectPrefix Sigma K : Type}
    [Finite JointPrefix] [Finite RejectPrefix] [Finite Sigma]
    [Fintype K] [Nonempty K]
    [DecidableEq JointPrefix] [DecidableEq RejectPrefix] [DecidableEq Sigma]
    (jointPrefix : PKEPublicKey hqc128ZeroFailParams → JointPrefix)
    (rejectionPrefix : PKEPublicKey hqc128ZeroFailParams → RejectPrefix)
    (rejectionSecret : PKESecretKey hqc128ZeroFailParams → Sigma)
    (challengeSetup : PKEPublicKey hqc128ZeroFailParams →
      ProbComp (Salted.Ciphertext (PKECiphertext hqc128ZeroFailParams) (BitString 128) × K))
    (A : Salted.RandomizedAdversary (PKEPublicKey hqc128ZeroFailParams) JointPrefix
      (PKEMessage hqc128ZeroFailParams) (BitString 128) RejectPrefix Sigma
      (PKECiphertext hqc128ZeroFailParams) K (PKECoins hqc128ZeroFailParams))
    {qRO qD : ℕ} (hbounds : A.QueryBounded qRO qD) :
    let S := hqcSaltedCORRScheme hqc128ZeroFailParams (rmrsEncode .hqc1) (rmrsDecode .hqc1)
      jointPrefix rejectionPrefix rejectionSecret
    Game.advantage
      (S.randomizedRealHandlerGame challengeSetup A)
      (S.randomizedSimHandlerGame challengeSetup A) = 0 := by
  have hdec : DecoderCorrects hqc128ZeroFailParams (rmrsEncode .hqc1) (rmrsDecode .hqc1) :=
    fun m e he => rmrsDecode_add_eq_of_weight_le .hqc1 m e he
  exact hqcSaltedCORR_advantage_eq_zero_of_weight_bound hqc128ZeroFailParams (rmrsEncode .hqc1)
    (rmrsDecode .hqc1) hdec (by decide) jointPrefix rejectionPrefix rejectionSecret challengeSetup
    A hbounds

/-! ### 3. Classic McEliece Parameter Sanity (`348864`, `460896`, `6688128`) -/

/-- Kernel-checked Classic McEliece parameter invariants: co-dimension `m * t`, dimension
`n - m * t`, binary Goppa distance lower bound `2 * t + 1`, byte alignment (`8 ∣ n`, `8 ∣ codim`,
`8 ∣ dim`), and code rate strictly above `1/2`. -/
theorem classicMcEliece_parameters_verified :
    mceliece348864.codim = 768 ∧
    mceliece348864.dim = 2720 ∧
    mceliece348864.minDistLower = 129 ∧
    8 ∣ mceliece348864.n ∧ 8 ∣ mceliece348864.codim ∧
    mceliece348864.n < 2 * mceliece348864.dim ∧
    mceliece460896.codim = 1248 ∧
    mceliece460896.dim = 3360 ∧
    mceliece460896.minDistLower = 193 ∧
    8 ∣ mceliece460896.n ∧ 8 ∣ mceliece460896.codim ∧
    mceliece460896.n < 2 * mceliece460896.dim ∧
    mceliece6688128.codim = 1664 ∧
    mceliece6688128.dim = 5024 ∧
    mceliece6688128.minDistLower = 257 ∧
    8 ∣ mceliece6688128.n ∧ 8 ∣ mceliece6688128.codim ∧
    mceliece6688128.n < 2 * mceliece6688128.dim := by
  decide

/-! ### 4. Multi-Error (`t = 2`) Binary Irreducible Goppa Code over `𝔽₈ = BinaryField 3` -/

/-- The quadratic polynomial `X^2 + X + 1` has no roots in `BinaryField 3` (`𝔽₈`): any root
would have multiplicative order dividing `3` and `7`, forcing `x = 1`, impossible in char `2`. -/
theorem eval_quad_ne_zero_gf8 (x : BinaryField 3) :
    (X ^ 2 + X + 1 : (BinaryField 3)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  intro h
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), zero_add, zero_add] at h
    exact one_ne_zero h
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, one_pow, CharTwo.add_self_eq_zero, zero_add] at h
    exact one_ne_zero h
  have hx3 : x ^ 3 = 1 := by
    have hmul : (x + 1) * (x ^ 2 + x + 1) = x ^ 3 + 1 := by
      have hring : (x + 1) * (x ^ 2 + x + 1) =
          x ^ 3 + (x ^ 2 + x ^ 2) + (x + x) + 1 := by ring
      rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    rw [h, mul_zero] at hmul
    exact CharTwo.add_eq_zero.mp hmul.symm
  have hx7 : x ^ 7 = 1 := by
    have hcard : Fintype.card (BinaryField 3) - 1 = 7 := by
      rw [BinaryField.card (by decide : (3 : ℕ) ≠ 0)]
      decide
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx0
  have heq : x = 1 := by
    calc
      x = x * (x ^ 3) ^ 2 := by rw [hx3, one_pow, mul_one]
      _ = x ^ 7 := by ring
      _ = 1 := hx7
  exact hx1 heq

private theorem natDegree_quad_gf8 :
    (X ^ 2 + X + 1 : (BinaryField 3)[X]).natDegree = 2 := by
  have hlt : (X + 1 : (BinaryField 3)[X]).natDegree < (X ^ 2 : (BinaryField 3)[X]).natDegree := by
    have h1 : (X + 1 : (BinaryField 3)[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_X, Polynomial.natDegree_one]
      decide
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- `X^2 + X + 1` is irreducible over `BinaryField 3` (`𝔽₈`). -/
theorem irreducible_quad_gf8 :
    Irreducible (X ^ 2 + X + 1 : (BinaryField 3)[X]) := by
  set g : (BinaryField 3)[X] := X ^ 2 + X + 1
  have hdeg : g.natDegree = 2 := natDegree_quad_gf8
  have hne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hab
      exact hne hab
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      exact hne hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro hc
      apply ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc
        apply hb0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
        set r : BinaryField 3 := -(a.coeff 0) * (a.coeff 1)⁻¹
        have hroot : a.eval r = 0 := by
          rw [ha_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C]
          have hcancel : a.coeff 1 * r = -(a.coeff 0) := by
            dsimp only [r]
            rw [mul_left_comm, mul_inv_cancel₀ hlc, mul_one]
          rw [hcancel, neg_add_cancel]
        have hgroot : g.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, hroot, zero_mul]
        exact eval_quad_ne_zero_gf8 r hgroot

/-- Concrete multi-error (`t = 2`) binary irreducible Goppa code `Γ(𝔽₈, X² + X + 1)` over
`BinaryField 3` (`n = 8`, `m = 3`, `t = 2`). -/
noncomputable def goppa8Params : GoppaParams (BinaryField 3) 8 where
  support := (BinaryField.equivFin (by decide : (3 : ℕ) ≠ 0)).symm.toEmbedding
  poly := X ^ 2 + X + 1
  poly_ne_zero := irreducible_quad_gf8.ne_zero
  eval_ne_zero i := eval_quad_ne_zero_gf8 _

/-- Binary Goppa distance doubling gives `d_min(Γ(𝔽₈, X² + X + 1)) ≥ 5 = 2 * 2 + 1`. -/
theorem five_le_minDist_goppa8Code :
    (5 : ℕ∞) ≤ minDist (goppaCode goppa8Params : Set (Fin 8 → ZMod 2)) := by
  have h := le_minDist_goppaCode_of_irreducible goppa8Params irreducible_quad_gf8
  have hdeg : goppa8Params.poly.natDegree = 2 := natDegree_quad_gf8
  have h5 : ((2 * 2 + 1 : ℕ) : ℕ∞) = 5 := by decide
  rw [hdeg, h5] at h
  exact h

/-- Classic Goppa dimension bound gives `dim_{𝔽₂}(Γ(𝔽₈, X² + X + 1)) ≥ 8 - 2 * 3 = 2`, certifying
a non-degenerate multi-error binary irreducible Goppa code. -/
theorem two_le_goppaDim_goppa8Code : 2 ≤ goppaDim goppa8Params := by
  have h := le_goppaDim_add_mul goppa8Params (BinaryField.basis (by decide : (3 : ℕ) ≠ 0))
  have hdeg : goppa8Params.poly.natDegree = 2 := natDegree_quad_gf8
  rw [hdeg] at h
  omega

/-- Genuine `McEliece.FiniteCode` instance constructed from `Γ(𝔽₈, X² + X + 1)` (`t = 2`). -/
noncomputable def goppa8FiniteCode :
    FiniteCode (goppaDim goppa8Params) (goppaCodim goppa8Params) 8 :=
  goppaFiniteCodeOfIrreducible goppa8Params irreducible_quad_gf8

/-- Non-vacuity check for `goppaNiederreiter_foQrom_advantage_le_semiclassical` on `goppa8Params`:
with `n = 8, t = 2` (`8.choose 2 = 28`) and `q = 1`, the QROM message-space overhead term
`4 / √28` is strictly less than `1`. -/
theorem goppa8Niederreiter_qrom_overhead_lt_one :
    4 * (1 : ℝ) / Real.sqrt ((8 : ℕ).choose goppa8Params.poly.natDegree : ℝ) < 1 := by
  have hdeg : goppa8Params.poly.natDegree = 2 := natDegree_quad_gf8
  rw [hdeg]
  have hchoose : (8 : ℕ).choose 2 = 28 := by decide
  rw [hchoose]
  norm_num
  rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  have h4 : (4 : ℝ) = Real.sqrt 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Concrete weight-`2` error recovery on the `[8, ≥ 2, ≥ 5]` binary irreducible Goppa `FiniteCode`:
`goppa8FiniteCode.synDecode` recovers `e₂ = Pi.single 0 1 + Pi.single 1 1` from its syndrome. -/
theorem goppa8FiniteCode_decodes_weight_two :
    let e₂ : Fin 8 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1
    goppa8FiniteCode.synDecode (Cslib.Code.syndrome goppa8FiniteCode.H e₂) = some e₂ := by
  intro e₂
  have hw : hammingNorm e₂ ≤ goppa8FiniteCode.t := by
    have hwt : hammingNorm e₂ = 2 := by decide
    have ht : goppa8FiniteCode.t = 2 := natDegree_quad_gf8
    omega
  exact goppa8FiniteCode.hsyn e₂ hw

/-- Exact message-space cardinality check for the `t = 2` Goppa Niederreiter KEM over `𝔽₈`:
`Fintype.card (McElieceError 8 goppa8FiniteCode.t) = 28`. -/
theorem card_mcElieceError_goppa8 :
    Fintype.card (McElieceError 8 goppa8FiniteCode.t) = 28 := by
  rw [card_mcElieceError]
  have ht : goppa8FiniteCode.t = 2 := natDegree_quad_gf8
  rw [ht]
  decide

end CslibFrontierTests.Crypto.CodeBasedPQC
