/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Concrete Noise Margins, Keyless Shift, and Module-LWE Transfers for RGSW

Formalizes worst-case noise margins and `< 1` advantage criteria, algebraic gadget-overflow and
rounding-margin sharpness counterexamples, the secret-free bijective RGSW ciphertext shift, and
concrete finite-control (`ControlProfile` / `WithinControlProfileUpTo`) transfers from rank-1
`(2 * ℓ)`-sample `ModuleLWE` for base-`2^b` RGSW encryption over `Negacyclic (ZMod q) d`.

1. **External-product / CMux noise margins and `< 1` error regimes**
   (`rgswExternalNoiseBound`, `cmuxTreeNoiseBound`, `monomialFoldNoiseBound`,
   `rgswConcreteError`, `rgswConcreteError_lt_one`, `rgswScaledDecryptCorrect_cmuxTree`):
   explicit worst-case `ℓ_∞` noise bounds for external products, depth-`k` CMux trees, and
   monomial folding, scaled-modulus decryption correctness under `ZMod.modulusSwitch`, and concrete
   `< 1` advantage criteria.
2. **Algebraic and margin sharpness** (`not_phase_rgswExternalProduct_of_overflow`,
   `not_phase_rgswCMux_of_overflow`, `not_modulusSwitch_two_of_noise_quarter_q`,
   `subsingleton_rgswCiphertext_of_zero_length`): exact necessity of `q ≤ 2 ^ (ℓ * b)` (failing
   whenever `2 ^ (ℓ * b) < q`, including `ℓ = 0` or `b = 0` for `1 < q`) and exact sharpness of
   the `< Q` binary rounding margin `2 * (2 * B_e) < Q` at `Q = 4 * H`, `e = H`.
3. **Keyless bijective mask-and-body shift and concrete finite-control transfers**
   (`rgswCiphertextLaw`, `rgswCiphertextLaw_eq_rgswEncrypt`, `shiftRGSWCt`,
   `rgswCiphertextLaw_eq_moduleLWE_map`, `rgsw_oneTime_advantage_le`, `WithinModuleLWEControl`,
   `rgswShiftControlProfile`, `rgsw_indistinguishableWithin_uniform_of_moduleLWEWith`,
   `rgsw_indistinguishableWithin_of_moduleLWEWith`,
   `rgsw_indistinguishableWithin_upTo_of_moduleLWEWith`,
   `rgsw_indistinguishable_of_moduleLWEWith`, `rgsw_indistinguishable_of_moduleLWE`):
   shifting `maskPart j` masks and `bodyPart j` bodies by `2^(j * b) • m` is a secret-free
   bijection transforming zero-message rank-1 `(2 * ℓ)`-sample `ModuleLWE` samples into
   `rgswCiphertextLaw` while leaving `uniformRGSWCiphertext` invariant, yielding concrete
   `ControlProfile` and `WithinControlProfileUpTo` transfers (`2 * ε`) and asymptotic recovery.

## References

Background references for RGSW encryption, CMux trees, and Module-LWE (primary PDFs were not
locally inspected for internal theorem or section locators):

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*][DucasEtAl2018],
  TCHES 2018.

## Main definitions

* `Cslib.Crypto.RLWE.rgswExternalNoiseBound`, `Cslib.Crypto.RLWE.cmuxTreeNoiseBound`,
  `Cslib.Crypto.RLWE.monomialFoldNoiseBound`, `Cslib.Crypto.RLWE.rgswConcreteError`: worst-case
  `ℓ_∞` noise bounds and concrete `2 * ε` distinguishing error bound.
* `Cslib.Crypto.RLWE.pairToRGSWEquiv`, `Cslib.Crypto.RLWE.rgswVecSplitEquiv`,
  `Cslib.Crypto.RLWE.encodeRGSW`, `Cslib.Crypto.RLWE.uniformRGSWCiphertext`,
  `Cslib.Crypto.RLWE.rgswCiphertextLaw`, `Cslib.Crypto.RLWE.shiftRGSWCt`,
  `Cslib.Crypto.RLWE.combineRGSWErrorLaw`, `Cslib.Crypto.RLWE.rgswEncodedEnsemble`:
  `(2 * ℓ)`-sample rank-1 Module-LWE bridge, keyless bijective shift, ciphertext law, and encoded
  word ensemble.
* `Cslib.Crypto.RLWE.WithinModuleLWEControl`, `Cslib.Crypto.RLWE.rgswShiftControlProfile`,
  `Cslib.Crypto.RLWE.rgswShiftControlBudget`: finite-control `ControlProfile` and scalar
  `StageControlBudget` adapters for `ModuleLWE.Distinguisher` and RGSW word reductions.

## Main results

* `Cslib.Crypto.RLWE.rgswConcreteError_lt_one`,
  `Cslib.Crypto.RLWE.rgswConcreteError_le_inv_two_pow`,
  `Cslib.Crypto.RLWE.rgswScaledDecryptCorrect_cmuxTree`: `< 1` advantage regimes and scaled
  modulus-switching decryption correctness after depth-`k` CMux evaluation.
* `Cslib.Crypto.RLWE.not_phase_rgswExternalProduct_of_overflow`,
  `Cslib.Crypto.RLWE.not_phase_rgswCMux_of_overflow`,
  `Cslib.Crypto.RLWE.not_modulusSwitch_two_of_noise_quarter_q`,
  `Cslib.Crypto.RLWE.subsingleton_rgswCiphertext_of_zero_length`: gadget-overflow, rounding-margin,
  and zero-length collapse counterexamples.
* `Cslib.Crypto.RLWE.rgswCiphertextLaw_eq_rgswEncrypt`,
  `Cslib.Crypto.RLWE.rgswCiphertextLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.rgsw_oneTime_advantage_le`: exact encryption-law transport and concrete
  two-hop `ModuleLWE` advantage bound.
* `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_uniform_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishableWithin_upTo_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.rgsw_indistinguishable_of_moduleLWE`: concrete finite-control transfers and
  asymptotic recovery from `DecisionModuleLWEWith` / `DecisionModuleLWE`.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Concrete RGSW Noise Margins, `< 1` Criteria, and Algebraic Sharpness -/

/-- Worst-case `ℓ_∞` noise bound `2 * ℓ * d * (2 ^ b - 1) * B_rgsw` added by a single base-`2^b`
RGSW external product or homomorphic CMux gate. -/
@[expose] def rgswExternalNoiseBound (d b ℓ B_rgsw : ℕ) : ℕ :=
  2 * ℓ * d * (2 ^ b - 1) * B_rgsw

/-- Worst-case `ℓ_∞` noise bound `k * (2 * ℓ * d * (2 ^ b - 1) * B_rgsw)` accumulated across a
depth-`k` binary CMux tree. -/
@[expose] def cmuxTreeNoiseBound (d b ℓ B_rgsw k : ℕ) : ℕ :=
  k * rgswExternalNoiseBound d b ℓ B_rgsw

/-- Worst-case `ℓ_∞` output noise bound `B_in + 2 * ℓ * d * (2 ^ b - 1) * B_rgsw` for RGSW
monomial folding on an input ciphertext of noise at most `B_in`. -/
@[expose] def monomialFoldNoiseBound (d b ℓ B_rgsw B_in : ℕ) : ℕ :=
  B_in + rgswExternalNoiseBound d b ℓ B_rgsw

/-- Two-hop concrete RGSW distinguishing error bound `2 * ε` from a `ModuleLWE` bound `ε`. -/
@[expose] def rgswConcreteError (ε : ℝ≥0) : ℝ≥0 :=
  2 * ε

/-- `rgswConcreteError ε < 1` whenever `ε < 1 / 2`. -/
theorem rgswConcreteError_lt_one {ε : ℝ≥0} (hε : ε < 1 / 2) : rgswConcreteError ε < 1 := by
  unfold rgswConcreteError
  have h : (2 : ℝ≥0) * ε < 2 * (1 / 2) := mul_lt_mul_of_pos_left hε (by norm_num)
  simpa using h

/-- If `ε ≤ 1 / 2 ^ (s + 1)`, then `rgswConcreteError ε ≤ 1 / 2 ^ s`. -/
theorem rgswConcreteError_le_inv_two_pow {s : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 / 2 ^ (s + 1)) :
    rgswConcreteError ε ≤ 1 / 2 ^ s := by
  unfold rgswConcreteError
  calc
    2 * ε ≤ 2 * (1 / 2 ^ (s + 1)) := mul_le_mul_of_nonneg_left hε zero_le
    _ = 1 / 2 ^ s := by rw [pow_succ']; field_simp

/-- Any margin `s ≥ 1` with `ε ≤ 1 / 2 ^ (s + 1)` yields a non-vacuous bound `< 1`. -/
theorem rgswConcreteError_lt_one_of_two_pow {s : ℕ} {ε : ℝ≥0} (hs : 1 ≤ s)
    (hε : ε ≤ 1 / 2 ^ (s + 1)) : rgswConcreteError ε < 1 :=
  (rgswConcreteError_le_inv_two_pow hε).trans_lt (by
    rw [one_div, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ (by norm_num) (by omega)))

/-- Depth-`k` CMux tree scaled modulus-switching correctness: when every leaf encrypts
`⌊Q / p⌋ • m_int j + eLeaf j` with `‖m_int j‖_∞ ≤ B_M` and `‖eLeaf j‖_∞ ≤ B_in` and the
combined margin satisfies
`2 * (p * (B_in + cmuxTreeNoiseBound d b ℓ B_rgsw k) + (Q % p) * B_M) < Q`, nearest-integer
scaling `ZMod.modulusSwitch p` of every output phase coefficient recovers the selected plaintext
polynomial modulo `p`. -/
theorem rgswScaledDecryptCorrect_cmuxTree {d Q p : ℕ} [NeZero Q] (b ℓ B_rgsw B_M B_in k : ℕ)
    (hq : Q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod Q) d)
    (bits : BitString k) (sel : Fin k → RGSWCiphertext d Q ℓ)
    (e₀ e₁ : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hsel : ∀ lvl, IsRGSW b s (if bits lvl then 1 else 0) (sel lvl) (e₀ lvl) (e₁ lvl))
    (he₀ : ∀ lvl j i, |(e₀ lvl j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ lvl j i, |(e₁ lvl j).coeffs i| ≤ B_rgsw)
    (cts : Fin (2 ^ k) → Ciphertext d Q) (m_int eLeaf : Fin (2 ^ k) → Negacyclic ℤ d)
    (hcts : ∀ j, (cts j).phase s = ((Q / p : ℕ) : ZMod Q) • castPoly (m_int j) +
      castPoly (eLeaf j))
    (hm : ∀ j i, |(m_int j).coeffs i| ≤ B_M) (he : ∀ j i, |(eLeaf j).coeffs i| ≤ B_in)
    (hmargin : 2 * (p * (B_in + cmuxTreeNoiseBound d b ℓ B_rgsw k) + (Q % p) * B_M) < Q)
    (i : Fin d) :
    let jStar := BitString.equivFin k bits
    ZMod.modulusSwitch p (((cmuxTree b ℓ k sel cts).phase s).coeffs i) =
      ((m_int jStar).coeffs i : ZMod p) := by
  dsimp only
  set jStar := BitString.equivFin k bits
  obtain ⟨e_tree, hph, hbd⟩ := phase_cmuxTree_bits b ℓ B_rgsw hq s k bits sel e₀ e₁
    hsel he₀ he₁ cts
  rw [hph, hcts jStar]
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, coeffs_mapPoly,
    Int.coe_castRingHom, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  set eTot : ℤ := (eLeaf jStar).coeffs i + e_tree.coeffs i
  have heTot : |eTot| ≤ (B_in + cmuxTreeNoiseBound d b ℓ B_rgsw k : ℕ) := by
    calc
      |eTot| ≤ |(eLeaf jStar).coeffs i| + |e_tree.coeffs i| := abs_add_le _ _
      _ ≤ (B_in : ℤ) + (cmuxTreeNoiseBound d b ℓ B_rgsw k : ℕ) :=
        add_le_add (he jStar i) (hbd i)
      _ = (B_in + cmuxTreeNoiseBound d b ℓ B_rgsw k : ℕ) := by push_cast; ring
  have hcast :
      (((Q / p : ℕ) : ZMod Q) * ((m_int jStar).coeffs i : ZMod Q) +
        (((eLeaf jStar).coeffs i : ZMod Q) + (e_tree.coeffs i : ZMod Q))) =
      ((((Q / p : ℕ) : ℤ) * (m_int jStar).coeffs i + eTot : ℤ) : ZMod Q) := by
    simp only [eTot, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [hcast]
  exact ZMod.modulusSwitch_scale_add_eq (hm jStar i) heTot hmargin

/-- At gadget length `ℓ = 0`, `RGSWCiphertext d q 0` is a subsingleton (carries no bits). -/
theorem subsingleton_rgswCiphertext_of_zero_length (d q : ℕ) :
    Subsingleton (RGSWCiphertext d q 0) :=
  ⟨fun _ _ => by
    ext j <;> exact j.elim0⟩

/-- At ring dimension `d = 0`, `RGSWCiphertext 0 q ℓ` is a subsingleton (zero ring extension). -/
theorem subsingleton_rgswCiphertext_of_zero_dim (q ℓ : ℕ) :
    Subsingleton (RGSWCiphertext 0 q ℓ) :=
  ⟨fun _ _ => by
    ext j i <;> exact i.elim0⟩

/-- When `2 ^ (ℓ * b) < q`, base-`2^b` gadget decomposition `polyDecomp b ℓ` collapses to `0` on
`(2 ^ (ℓ * b) : ZMod q) • 1` (covering overflow `q > 2^(ℓ * b)` as well as `b = 0` or `ℓ = 0`
when `1 < q`). -/
theorem polyDecomp_pow_eq_zero {d q : ℕ} (b ℓ : ℕ) (hq : 2 ^ (ℓ * b) < q) :
    polyDecomp b ℓ (((2 ^ (ℓ * b) : ℕ) : ZMod q) • (1 : Negacyclic (ZMod q) d)) = 0 := by
  funext j
  ext i
  simp only [coeffs_polyDecomp, Negacyclic.coeffs_smul, Pi.smul_apply, Negacyclic.coeffs_one,
    smul_eq_mul, Pi.zero_apply, Negacyclic.coeffs_zero, Int.natCast_eq_zero]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have hmul : ℓ * b = j.val * b + (ℓ - j.val) * b := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' j.isLt.le]
      have hdvd : 2 ^ b ∣ 2 ^ (ℓ * b) / 2 ^ (j.val * b) := by
        rw [hmul, pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        have hpos : 1 ≤ ℓ - j.val := Nat.sub_pos_of_lt j.isLt
        rw [← Nat.succ_pred_eq_of_pos hpos, Nat.succ_mul, pow_add]
        exact dvd_mul_left _ _
      exact Nat.mod_eq_zero_of_dvd hdvd
  · simp [hi]

/-- Under gadget overflow `2 ^ (ℓ * b) < q`, `rgswExternalProduct` annihilates
`⟨(2 ^ (ℓ * b) : ZMod q) • 1, 0⟩` for every `C : RGSWCiphertext d q ℓ`. -/
theorem rgswExternalProduct_pow_eq_zero_of_overflow {d q : ℕ} (b ℓ : ℕ)
    (hq : 2 ^ (ℓ * b) < q) (C : RGSWCiphertext d q ℓ) :
    rgswExternalProduct b ℓ C ⟨((2 ^ (ℓ * b) : ℕ) : ZMod q) • 1, 0⟩ = 0 := by
  have hz₀ := polyDecomp_pow_eq_zero (d := d) (q := q) b ℓ hq
  have hz₁ : polyDecomp b ℓ (0 : Negacyclic (ZMod q) d) = 0 := by
    ext j i
    simp
  rw [rgswExternalProduct_eq, hz₀, hz₁]
  ext <;> simp

/-- **Gadget-overflow necessity break for external product**: whenever `0 < d` and
`2 ^ (ℓ * b) < q`, even noiseless `IsRGSW b 1 1 C 0 0` violates `phase_rgswExternalProduct` on
`ct = ⟨(2 ^ (ℓ * b) : ZMod q) • 1, 0⟩`. -/
theorem not_phase_rgswExternalProduct_of_overflow {d q : ℕ} (hd : 0 < d) (b ℓ : ℕ)
    (hq : 2 ^ (ℓ * b) < q) (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) :
    let C := rgswEncrypt b (1 : Negacyclic (ZMod q) d) 1 a₀ a₁ 0 0
    let ct : Ciphertext d q := ⟨((2 ^ (ℓ * b) : ℕ) : ZMod q) • 1, 0⟩
    IsRGSW b 1 1 C 0 0 ∧
      (rgswExternalProduct b ℓ C ct).phase 1 ≠
        1 * ct.phase 1 + castPoly (rgswExtNoise b ℓ ct 0 0) := by
  intro C ct
  refine ⟨isRGSW_rgswEncrypt b 1 1 a₀ a₁ 0 0, fun heq => ?_⟩
  rw [rgswExternalProduct_pow_eq_zero_of_overflow b ℓ hq C, Ciphertext.phase_zero] at heq
  have hcoeff := congrArg (fun p => p.coeffs ⟨0, hd⟩) heq
  have hnoise : rgswExtNoise b ℓ ct (0 : Fin ℓ → Negacyclic ℤ d) 0 = 0 := by
    simp [rgswExtNoise]
  simp only [ct, hnoise, map_zero, add_zero, one_mul, Ciphertext.phase, zero_sub, mul_one,
    Negacyclic.coeffs_zero, Negacyclic.coeffs_neg, Negacyclic.coeffs_smul, Negacyclic.coeffs_one,
    Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul, mul_one] at hcoeff
  have hpow0 : ((2 ^ (ℓ * b) : ℕ) : ZMod q) = 0 := by
    simpa [neg_eq_zero] using hcoeff.symm
  have hval := congrArg ZMod.val hpow0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq, ZMod.val_zero] at hval
  exact (Nat.two_pow_pos (ℓ * b)).ne' hval

/-- **Gadget-overflow necessity break for CMux**: whenever `0 < d` and `2 ^ (ℓ * b) < q`,
`phase_rgswCMux_bool` with `bit = true` fails on `ct₀ = 0`,
`ct₁ = ⟨(2 ^ (ℓ * b) : ZMod q) • 1, 0⟩`. -/
theorem not_phase_rgswCMux_of_overflow {d q : ℕ} (hd : 0 < d) (b ℓ : ℕ)
    (hq : 2 ^ (ℓ * b) < q) (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) :
    let C := rgswEncrypt b (1 : Negacyclic (ZMod q) d) (if true then 1 else 0) a₀ a₁ 0 0
    let ct₀ : Ciphertext d q := 0
    let ct₁ : Ciphertext d q := ⟨((2 ^ (ℓ * b) : ℕ) : ZMod q) • 1, 0⟩
    (rgswCMux b ℓ C ct₀ ct₁).phase 1 ≠
      (if true then ct₁ else ct₀).phase 1 + castPoly (rgswExtNoise b ℓ (ct₁ - ct₀) 0 0) := by
  intro C ct₀ ct₁
  have hsub := not_phase_rgswExternalProduct_of_overflow hd b ℓ hq a₀ a₁
  have hC : C = rgswEncrypt b 1 1 a₀ a₁ 0 0 := by simp [C]
  have hsub0 : ct₁ - ct₀ = ct₁ := by
    ext <;> simp [ct₀]
  have hadd0 (c : Ciphertext d q) : ct₀ + c = c := by
    ext <;> simp [ct₀]
  have hlhs : (rgswCMux b ℓ C ct₀ ct₁).phase 1 =
      (rgswExternalProduct b ℓ (rgswEncrypt b 1 1 a₀ a₁ 0 0) ct₁).phase 1 := by
    rw [rgswCMux_eq, hC, hsub0, hadd0]
  have hrhs : (if true then ct₁ else ct₀).phase 1 +
        castPoly (rgswExtNoise b ℓ (ct₁ - ct₀) 0 0) =
      1 * ct₁.phase 1 + castPoly (rgswExtNoise b ℓ ct₁ 0 0) := by
    simp [hsub0]
  rw [hlhs, hrhs]
  exact hsub.2

/-- **Exact sharpness of binary modulus-switching margin**: at `Q = 4 * H` with `0 < H` (noise
`B_e = H` hitting the exact equality boundary `2 * (2 * B_e) = Q` of `2 * (2 * B_e) < Q`), integer
noise `e = H` causes `ZMod.modulusSwitch 2` to decode encrypted zero as `1 ≠ 0`. -/
theorem not_modulusSwitch_two_of_noise_quarter_q {H : ℕ} (hH : 0 < H) :
    ZMod.modulusSwitch 2 ((H : ℤ) : ZMod (4 * H)) ≠ (0 : ZMod 2) := by
  have hq : 4 * H ≠ 0 := by omega
  have hdiv : ((2 : ℕ) : ℚ) / ((4 * H : ℕ) : ℚ) * ((H : ℤ) : ℚ) = (1 / 2 : ℚ) := by
    have : (H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    push_cast
    field_simp
    ring
  have hround : round (1 / 2 : ℚ) = 1 := by
    rw [round_eq]
    norm_num
  rw [ZMod.modulusSwitch_intCast hq, hdiv, hround, Int.cast_one]
  exact one_ne_zero

/-! ### 2. Rank-1 `(2 * ℓ)`-Sample Module-LWE Bridge and Keyless RGSW Shift -/

/-- Index of the `j`-th `maskPart` component inside a `(2 * ℓ)`-row Module-LWE sample. -/
@[expose] def rgswMaskIdx {ℓ : ℕ} (j : Fin ℓ) : Fin (2 * ℓ) :=
  ⟨j.val, by omega⟩

/-- Index of the `j`-th `bodyPart` component inside a `(2 * ℓ)`-row Module-LWE sample. -/
@[expose] def rgswBodyIdx {ℓ : ℕ} (j : Fin ℓ) : Fin (2 * ℓ) :=
  ⟨ℓ + j.val, by omega⟩

/-- Equivalence between rank-1 `(2 * ℓ)`-sample `ModuleLWE` pairs and `RGSWCiphertext d q ℓ`. -/
@[expose] def pairToRGSWEquiv (d q ℓ : ℕ) :
    (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) ≃
      RGSWCiphertext d q ℓ where
  toFun p :=
    { maskPart := fun j =>
        ⟨Negacyclic.ofCoeffs (p.1 (rgswMaskIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswMaskIdx j))⟩
      bodyPart := fun j =>
        ⟨Negacyclic.ofCoeffs (p.1 (rgswBodyIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswBodyIdx j))⟩ }
  invFun C :=
    (Matrix.of fun k _ =>
      if h : k.val < ℓ then (C.maskPart ⟨k.val, h⟩).mask.coeffs
      else (C.bodyPart ⟨k.val - ℓ, by omega⟩).mask.coeffs,
     fun k =>
      if h : k.val < ℓ then (C.maskPart ⟨k.val, h⟩).body.coeffs
      else (C.bodyPart ⟨k.val - ℓ, by omega⟩).body.coeffs)
  left_inv p := by
    rcases p with ⟨A, v⟩
    ext k c
    · rw [Fin.eq_zero c]
      by_cases hk : k.val < ℓ
      · simp [hk, rgswMaskIdx]
      · have heq : (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (2 * ℓ)) = k := Fin.ext (by dsimp; omega)
        simp [hk, rgswBodyIdx, heq]
    · by_cases hk : k.val < ℓ
      · simp [hk, rgswMaskIdx]
      · have heq : (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (2 * ℓ)) = k := Fin.ext (by dsimp; omega)
        simp [hk, rgswBodyIdx, heq]
  right_inv C := by
    ext j i
    · simp [rgswMaskIdx, j.isLt]
    · simp [rgswMaskIdx, j.isLt]
    · have hnot : ¬ ℓ + j.val < ℓ := by omega
      simp [rgswBodyIdx, hnot]
    · have hnot : ¬ ℓ + j.val < ℓ := by omega
      simp [rgswBodyIdx, hnot]

@[simp] theorem pairToRGSWEquiv_apply_maskPart {d q ℓ : ℕ}
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))
    (j : Fin ℓ) :
    (pairToRGSWEquiv d q ℓ p).maskPart j =
      ⟨Negacyclic.ofCoeffs (p.1 (rgswMaskIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswMaskIdx j))⟩ :=
  rfl

@[simp] theorem pairToRGSWEquiv_apply_bodyPart {d q ℓ : ℕ}
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))
    (j : Fin ℓ) :
    (pairToRGSWEquiv d q ℓ p).bodyPart j =
      ⟨Negacyclic.ofCoeffs (p.1 (rgswBodyIdx j) 0), Negacyclic.ofCoeffs (p.2 (rgswBodyIdx j))⟩ :=
  rfl

/-- Canonical word encoding of `C : RGSWCiphertext d q ℓ` via `ModuleLWE.encodeSample`. -/
@[expose] def encodeRGSW {d q ℓ : ℕ} (C : RGSWCiphertext d q ℓ) : List Bool :=
  ModuleLWE.encodeSample ((pairToRGSWEquiv d q ℓ).symm C)

theorem encodeRGSW_injective {d q ℓ : ℕ} [NeZero q] :
    Function.Injective (encodeRGSW (d := d) (q := q) (ℓ := ℓ)) :=
  ModuleLWE.encodeSample_injective.comp (pairToRGSWEquiv d q ℓ).symm.injective

/-- Uniform distribution over `RGSWCiphertext d q ℓ`. -/
@[expose] noncomputable def uniformRGSWCiphertext (d q ℓ : ℕ) [NeZero q] :
    PMF (RGSWCiphertext d q ℓ) :=
  (PMF.uniformOfFintype ((Fin ℓ → Ciphertext d q) × (Fin ℓ → Ciphertext d q))).map
    fun p => ⟨p.1, p.2⟩

/-- Keyless bijective RGSW message shift: adds `2^(j * b) • m` to `maskPart j` masks and
`bodyPart j` bodies without needing the secret `s`. -/
@[expose] def shiftRGSWCt (b : ℕ) {d q ℓ : ℕ} (m : Negacyclic (ZMod q) d) :
    RGSWCiphertext d q ℓ ≃ RGSWCiphertext d q ℓ where
  toFun C :=
    { maskPart := fun j =>
        ⟨(C.maskPart j).mask + (2 ^ (j.val * b) : ZMod q) • m, (C.maskPart j).body⟩
      bodyPart := fun j =>
        ⟨(C.bodyPart j).mask, (C.bodyPart j).body + (2 ^ (j.val * b) : ZMod q) • m⟩ }
  invFun C :=
    { maskPart := fun j =>
        ⟨(C.maskPart j).mask - (2 ^ (j.val * b) : ZMod q) • m, (C.maskPart j).body⟩
      bodyPart := fun j =>
        ⟨(C.bodyPart j).mask, (C.bodyPart j).body - (2 ^ (j.val * b) : ZMod q) • m⟩ }
  left_inv C := by ext j i <;> simp
  right_inv C := by ext j i <;> simp

/-- `shiftRGSWCt b m` transported to `(2 * ℓ)`-sample rank-1 Module-LWE pairs. -/
@[expose] def shiftRGSWSample (b : ℕ) {d q ℓ : ℕ} (m : Negacyclic (ZMod q) d) :
    (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) ≃
      (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :=
  ((pairToRGSWEquiv d q ℓ).trans (shiftRGSWCt b m)).trans (pairToRGSWEquiv d q ℓ).symm

/-- Pushing forward a uniform `(2 * ℓ)`-sample rank-1 pair through `shiftRGSWCt` yields
`uniformRGSWCiphertext`. -/
theorem uniform_map_shiftRGSWCt (b : ℕ) {d q ℓ : ℕ} [NeZero q] (m : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
        (fun p => shiftRGSWCt b m (pairToRGSWEquiv d q ℓ p)) =
      uniformRGSWCiphertext d q ℓ := by
  let eOut : RGSWCiphertext d q ℓ ≃ (Fin ℓ → Ciphertext d q) × (Fin ℓ → Ciphertext d q) :=
    { toFun := fun C => (C.maskPart, C.bodyPart)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold uniformRGSWCiphertext
  relabel_uniform ((pairToRGSWEquiv d q ℓ).trans ((shiftRGSWCt b m).trans eOut))

/-- `shiftRGSWSample b m` preserves the uniform `(2 * ℓ) × 1` Module-LWE pair law. -/
theorem uniform_map_shiftRGSWSample (b : ℕ) {d q ℓ : ℕ} [NeZero q] (m : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
        (shiftRGSWSample b m) =
      PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv (shiftRGSWSample b m)

/-- Distribution of an RGSW ciphertext encrypting `m` with secret law `secretLaw` and half-error
laws `errMaskLaw`, `errBodyLaw`. -/
@[expose] noncomputable def rgswCiphertextLaw (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod q) d) : PMF (RGSWCiphertext d q ℓ) := do
  let s ← secretLaw
  let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
  let e₀ ← errMaskLaw
  let e₁ ← errBodyLaw
  return
    { maskPart := fun j => ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + e₀ j⟩
      bodyPart := fun j => ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b) : ZMod q) • m + e₁ j⟩ }

/-- `rgswCiphertextLaw` with integer-cast errors agrees with sampling `(s, a₀, a₁, e₀, e₁)` and
applying deterministic `rgswEncrypt`. -/
theorem rgswCiphertextLaw_eq_rgswEncrypt (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errInt₀ errInt₁ : PMF (Fin ℓ → Negacyclic ℤ d))
    (m : Negacyclic (ZMod q) d) :
    rgswCiphertextLaw b secretLaw
        (errInt₀.map fun e j => castPoly (e j)) (errInt₁.map fun e j => castPoly (e j)) m = do
      let s ← secretLaw
      let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let e₀ ← errInt₀
      let e₁ ← errInt₁
      return rgswEncrypt b s m a₀ a₁ e₀ e₁ := by
  simp only [rgswCiphertextLaw, pmf_norm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun a₀ => congrArg _ (funext fun a₁ =>
    congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => congrArg PMF.pure ?_)))))
  ext j i <;> simp [rgswEncrypt_maskPart, rgswEncrypt_bodyPart]

/-- Combine separate `Fin ℓ` mask and body polynomial error laws into a `(2 * ℓ)`-sample
`ModuleLWE` error vector law. -/
@[expose] noncomputable def combineRGSWErrorLaw {d q ℓ : ℕ}
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d)) :
    PMF (Fin (2 * ℓ) → Fin d → ZMod q) := do
  let e₀ ← errMaskLaw
  let e₁ ← errBodyLaw
  return fun k =>
    if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs
    else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs

private def matSplitEquiv (d q ℓ : ℕ) :
    Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) ≃
      (Fin ℓ → Negacyclic (ZMod q) d) × (Fin ℓ → Negacyclic (ZMod q) d) where
  toFun A :=
    (fun j => Negacyclic.ofCoeffs (A (rgswMaskIdx j) 0),
     fun j => Negacyclic.ofCoeffs (A (rgswBodyIdx j) 0))
  invFun p := Matrix.of fun k _ =>
    if h : k.val < ℓ then (p.1 ⟨k.val, h⟩).coeffs
    else (p.2 ⟨k.val - ℓ, by omega⟩).coeffs
  left_inv A := by
    ext k c
    rw [Fin.eq_zero c]
    by_cases hk : k.val < ℓ
    · simp [hk, rgswMaskIdx]
    · have heq : (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (2 * ℓ)) = k := Fin.ext (by dsimp; omega)
      simp [hk, rgswBodyIdx, heq]
  right_inv p := by
    rcases p with ⟨a₀, a₁⟩
    ext j i
    · simp [rgswMaskIdx, j.isLt]
    · have hnot : ¬ ℓ + j.val < ℓ := by omega
      simp [rgswBodyIdx, hnot]

/-- Equivalence splitting `(2 * ℓ)` row-polynomial vectors into `ℓ` mask and `ℓ` body vectors. -/
@[expose] def rgswVecSplitEquiv (d q ℓ : ℕ) :
    (Fin (2 * ℓ) → Fin d → ZMod q) ≃
      (Fin ℓ → Negacyclic (ZMod q) d) × (Fin ℓ → Negacyclic (ZMod q) d) where
  toFun v :=
    (fun j => Negacyclic.ofCoeffs (v (rgswMaskIdx j)),
     fun j => Negacyclic.ofCoeffs (v (rgswBodyIdx j)))
  invFun p k :=
    if h : k.val < ℓ then (p.1 ⟨k.val, h⟩).coeffs
    else (p.2 ⟨k.val - ℓ, by omega⟩).coeffs
  left_inv v := by
    ext k i
    by_cases hk : k.val < ℓ
    · simp [hk, rgswMaskIdx]
    · have heq : (⟨ℓ + (k.val - ℓ), by omega⟩ : Fin (2 * ℓ)) = k := Fin.ext (by dsimp; omega)
      simp [hk, rgswBodyIdx, heq]
  right_inv p := by
    rcases p with ⟨e₀, e₁⟩
    ext j i
    · simp [rgswMaskIdx, j.isLt]
    · have hnot : ¬ ℓ + j.val < ℓ := by omega
      simp [rgswBodyIdx, hnot]

private def rgswHalfSumEquiv (ℓ : ℕ) : Fin ℓ ⊕ Fin ℓ ≃ Fin (2 * ℓ) where
  toFun := Sum.elim rgswMaskIdx rgswBodyIdx
  invFun := fun k => if h : k.val < ℓ then .inl ⟨k.val, h⟩ else .inr ⟨k.val - ℓ, by omega⟩
  left_inv := fun x => by
    cases x with
    | inl j => simp [rgswMaskIdx, j.isLt]
    | inr j =>
      have hnot : ¬ ℓ + j.val < ℓ := by omega
      simp [rgswBodyIdx, hnot]
  right_inv := fun k => by
    dsimp only
    by_cases hk : k.val < ℓ
    · simp [hk, rgswMaskIdx]
    · rw [dite_eq_right hk]
      exact Fin.ext (by dsimp [Sum.elim, rgswBodyIdx]; omega)

/-- Independent coordinatewise `Fin (2 * ℓ) → noise` equals `combineRGSWErrorLaw` of two
independent `Fin ℓ → noise.map Negacyclic.ofCoeffs` halves. -/
theorem pi_eq_combineRGSWErrorLaw {d q ℓ : ℕ} [NeZero q]
    (noise : PMF (Fin d → ZMod q)) :
    (PMF.pi fun _ : Fin (2 * ℓ) => noise) =
      combineRGSWErrorLaw (PMF.pi fun _ : Fin ℓ => noise.map Negacyclic.ofCoeffs)
        (PMF.pi fun _ : Fin ℓ => noise.map Negacyclic.ofCoeffs) := by
  have hpi₀ : (PMF.pi fun _ : Fin ℓ => noise.map Negacyclic.ofCoeffs) =
      (PMF.pi fun _ : Fin ℓ => noise).map (fun v j => Negacyclic.ofCoeffs (v j)) :=
    Probability.PMF.pi_map (fun _ : Fin ℓ => noise) (fun _ => Negacyclic.ofCoeffs)
  rw [combineRGSWErrorLaw, hpi₀]
  ext v
  simp only [pmf_norm, Probability.PMF.pi_apply]
  change (∏ k : Fin (2 * ℓ), noise (v k)) =
    ((Probability.PMF.pi fun _ : Fin ℓ => noise).bind fun a =>
      (Probability.PMF.pi fun _ : Fin ℓ => noise).map fun b =>
        (rgswVecSplitEquiv d q ℓ).symm
          (fun j => Negacyclic.ofCoeffs (a j), fun j => Negacyclic.ofCoeffs (b j))) v
  have hprod : (∏ k : Fin (2 * ℓ), noise (v k)) =
      (∏ j : Fin ℓ, noise (v (rgswMaskIdx j))) *
        (∏ j : Fin ℓ, noise (v (rgswBodyIdx j))) := by
    rw [← Fintype.prod_equiv (rgswHalfSumEquiv ℓ)
      (fun x => noise (v (rgswHalfSumEquiv ℓ x))) _ fun _ => rfl, Fintype.prod_sum_type]
    rfl
  rw [hprod]
  let a0 : Fin ℓ → Fin d → ZMod q := fun j => v (rgswMaskIdx j)
  let b0 : Fin ℓ → Fin d → ZMod q := fun j => v (rgswBodyIdx j)
  have hpair :
      ((Probability.PMF.pi fun _ : Fin ℓ => noise).bind fun a =>
        (Probability.PMF.pi fun _ : Fin ℓ => noise).map fun b =>
          (rgswVecSplitEquiv d q ℓ).symm
            (fun j => Negacyclic.ofCoeffs (a j), fun j => Negacyclic.ofCoeffs (b j))) v =
      (Probability.PMF.pi fun _ : Fin ℓ => noise) a0 *
        (Probability.PMF.pi fun _ : Fin ℓ => noise) b0 := by
    rw [PMF.bind_apply]
    refine (tsum_eq_single a0 fun (a : Fin ℓ → Fin d → ZMod q) ha => ?_).trans ?_
    · rw [PMF.map_apply]
      have hzero : ∀ b : Fin ℓ → Fin d → ZMod q, v ≠ (rgswVecSplitEquiv d q ℓ).symm
          (fun j => Negacyclic.ofCoeffs (a j), fun j => Negacyclic.ofCoeffs (b j)) := by
        intro b hvb
        apply ha
        ext j i
        have := congrArg (fun u => u (rgswMaskIdx j) i) hvb
        simpa [rgswVecSplitEquiv, rgswMaskIdx, j.isLt, a0] using this.symm
      simp [hzero]
    · rw [PMF.map_apply]
      congr 1
      have heq : v = (rgswVecSplitEquiv d q ℓ).symm
          (fun j => Negacyclic.ofCoeffs (a0 j), fun j => Negacyclic.ofCoeffs (b0 j)) := by
        ext k i
        by_cases hk : k.val < ℓ
        · simp [rgswVecSplitEquiv, hk, a0, rgswMaskIdx]
        · have hk2 : rgswBodyIdx ⟨k.val - ℓ, by omega⟩ = k :=
            Fin.ext (by dsimp [rgswBodyIdx]; omega)
          simp [rgswVecSplitEquiv, hk, b0, hk2]
      refine (tsum_eq_single b0 fun (b : Fin ℓ → Fin d → ZMod q) hb => ?_).trans (by simp [heq])
      have hne : v ≠ (rgswVecSplitEquiv d q ℓ).symm
          (fun j => Negacyclic.ofCoeffs (a0 j), fun j => Negacyclic.ofCoeffs (b j)) := by
        intro hvb
        apply hb
        ext j i
        have := congrArg (fun u => u (rgswBodyIdx j) i) hvb
        have hnot : ¬ ℓ + j.val < ℓ := by omega
        simpa [rgswVecSplitEquiv, rgswBodyIdx, hnot, b0] using this.symm
      simp [hne]
  rw [hpair, Probability.PMF.pi_apply, Probability.PMF.pi_apply]

private theorem shiftRGSWCt_sample_pure_eq (b : ℕ) {d q ℓ : ℕ}
    (m : Negacyclic (ZMod q) d) (s : Fin 1 → Fin d → ZMod q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic (ZMod q) d) :
    ({ maskPart := fun j =>
          ⟨a₀ j + (2 ^ (j.val * b) : ZMod q) • m,
            (a₀ j + (2 ^ (j.val * b) : ZMod q) • m) * Negacyclic.ofCoeffs (s 0) +
              (2 ^ (j.val * b) : ZMod q) • (-m * Negacyclic.ofCoeffs (s 0)) + e₀ j⟩
       bodyPart := fun j =>
          ⟨a₁ j, a₁ j * Negacyclic.ofCoeffs (s 0) + (2 ^ (j.val * b) : ZMod q) • m + e₁ j⟩ } :
        RGSWCiphertext d q ℓ) =
      shiftRGSWCt b m (pairToRGSWEquiv d q ℓ
        ((matSplitEquiv d q ℓ).symm (a₀, a₁),
          ModuleLWE.sample ((matSplitEquiv d q ℓ).symm (a₀, a₁)) s
            (fun k => if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs
              else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs))) := by
  let A := (matSplitEquiv d q ℓ).symm (a₀, a₁)
  let err : Fin (2 * ℓ) → Fin d → ZMod q := fun k =>
    if h : k.val < ℓ then (e₀ ⟨k.val, h⟩).coeffs else (e₁ ⟨k.val - ℓ, by omega⟩).coeffs
  have hsample : ∀ (j : Fin ℓ),
      Negacyclic.ofCoeffs (ModuleLWE.sample A s err (rgswMaskIdx j)) =
        a₀ j * Negacyclic.ofCoeffs (s 0) + e₀ j ∧
      Negacyclic.ofCoeffs (ModuleLWE.sample A s err (rgswBodyIdx j)) =
        a₁ j * Negacyclic.ofCoeffs (s 0) + e₁ j := by
    intro j
    have hmod := ModuleLWE.ofCoeffs_comp_sample A s err
    constructor
    · have hj := congrFun hmod (rgswMaskIdx j)
      simpa [A, err, Matrix.mulVec_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        matSplitEquiv, rgswMaskIdx, j.isLt, Negacyclic.ofCoeffs_coeffs] using hj
    · have hj := congrFun hmod (rgswBodyIdx j)
      have hnot : ¬ ℓ + j.val < ℓ := by omega
      simpa [A, err, Matrix.mulVec_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        matSplitEquiv, rgswBodyIdx, hnot, Negacyclic.ofCoeffs_coeffs] using hj
  ext j i
  · simp [shiftRGSWCt, pairToRGSWEquiv, rgswMaskIdx, matSplitEquiv]
  · simp only [shiftRGSWCt, pairToRGSWEquiv]
    change _ = (Negacyclic.ofCoeffs (ModuleLWE.sample A s err (rgswMaskIdx j))).coeffs i
    rw [(hsample j).1]
    have hcalc : (a₀ j + (2 ^ (j.val * b) : ZMod q) • m) * Negacyclic.ofCoeffs (s 0) +
          (2 ^ (j.val * b) : ZMod q) • (-m * Negacyclic.ofCoeffs (s 0)) + e₀ j =
        a₀ j * Negacyclic.ofCoeffs (s 0) + e₀ j := by
      rw [add_mul, smul_mul_assoc, neg_mul, smul_neg,
        add_assoc (a₀ j * Negacyclic.ofCoeffs (s 0)), add_neg_cancel, add_zero]
    rw [hcalc]
  · simp [shiftRGSWCt, pairToRGSWEquiv, rgswBodyIdx, matSplitEquiv]
  · simp only [shiftRGSWCt, pairToRGSWEquiv]
    change _ = (Negacyclic.ofCoeffs (ModuleLWE.sample A s err (rgswBodyIdx j)) +
      (2 ^ (j.val * b) : ZMod q) • m).coeffs i
    rw [(hsample j).2, add_right_comm (a₁ j * Negacyclic.ofCoeffs (s 0)) _ (e₁ j)]

/-- Pushing forward rank-1 `(2 * ℓ)`-sample `ModuleLWE.sampleLaw` under
`shiftRGSWCt b m ∘ pairToRGSWEquiv d q ℓ` yields `rgswCiphertextLaw`. -/
theorem rgswCiphertextLaw_eq_moduleLWE_map (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Fin 1 → Fin d → ZMod q))
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod q) d) :
    rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m =
      (ModuleLWE.sampleLaw secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)).map
        fun p => shiftRGSWCt b m (pairToRGSWEquiv d q ℓ p) := by
  unfold rgswCiphertextLaw ModuleLWE.sampleLaw combineRGSWErrorLaw polyLaw
  simp only [pmf_norm]
  congr 1
  funext s
  let eA : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) ≃
      (Fin ℓ → Negacyclic (ZMod q) d) × (Fin ℓ → Negacyclic (ZMod q) d) :=
    (matSplitEquiv d q ℓ).trans
      ((Equiv.addRight (fun j : Fin ℓ => (2 ^ (j.val * b) : ZMod q) • m)).prodCongr
        (Equiv.refl _))
  relabel_uniform ← eA with A
  pmf_swap
  congr 1
  simpa [eA, Equiv.symm_apply_apply] using
    shiftRGSWCt_sample_pure_eq b m s (matSplitEquiv d q ℓ A).1 (matSplitEquiv d q ℓ A).2 _ _

/-- Concrete two-message distinguishing advantage bound for RGSW from rank-1 `(2 * ℓ)`-sample
`ModuleLWE.advantage`. -/
theorem rgsw_oneTime_advantage_le (b : ℕ) {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Fin 1 → Fin d → ZMod q))
    (errMaskLaw errBodyLaw : PMF (Fin ℓ → Negacyclic (ZMod q) d))
    (m₀ m₁ : Negacyclic (ZMod q) d) (D : RGSWCiphertext d q ℓ → ProbComp Bool) :
    Game.advantage
        ((rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m₀).bind fun C =>
          ProbComp.eval (D C))
        ((rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m₁).bind fun C =>
          ProbComp.eval (D C)) ≤
      ModuleLWE.advantage secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)
        (fun A v => D (shiftRGSWCt b m₀ (pairToRGSWEquiv d q ℓ (A, v)))) +
      ModuleLWE.advantage secretLaw (combineRGSWErrorLaw errMaskLaw errBodyLaw)
        (fun A v => D (shiftRGSWCt b m₁ (pairToRGSWEquiv d q ℓ (A, v)))) := by
  let errJoint := combineRGSWErrorLaw errMaskLaw errBodyLaw
  have hgame (m : Negacyclic (ZMod q) d) :
      (rgswCiphertextLaw b (polyLaw secretLaw) errMaskLaw errBodyLaw m).bind
          (fun C => ProbComp.eval (D C)) =
        ModuleLWE.realGame secretLaw errJoint
          (fun A v => D (shiftRGSWCt b m (pairToRGSWEquiv d q ℓ (A, v)))) := by
    rw [rgswCiphertextLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, errJoint]
    pmf_swap
  have hhop (m : Negacyclic (ZMod q) d) :
      Game.advantage
          (ModuleLWE.realGame secretLaw errJoint
            (fun A v => D (shiftRGSWCt b m (pairToRGSWEquiv d q ℓ (A, v)))))
          ((uniformRGSWCiphertext d q ℓ).bind fun C => ProbComp.eval (D C)) ≤
        ModuleLWE.advantage secretLaw errJoint
          (fun A v => D (shiftRGSWCt b m (pairToRGSWEquiv d q ℓ (A, v)))) := by
    have hrand : (uniformRGSWCiphertext d q ℓ).bind (fun C => ProbComp.eval (D C)) =
        ModuleLWE.randomGame
          (fun A v => D (shiftRGSWCt b m (pairToRGSWEquiv d q ℓ (A, v)))) := by
      rw [← uniform_map_shiftRGSWCt b m, PMF.bind_map, ModuleLWE.randomGame_eq]
      rfl
    rw [hrand]
    exact le_rfl
  rw [hgame m₀, hgame m₁]
  game_trans using [hhop m₀, hhop m₁]

/-! ### 3. Finite-Control Concrete Transfers and Asymptotic Recovery -/

/-- Encoded RGSW ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
@[expose] noncomputable def rgswEncodedEnsemble (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (rgswCiphertextLaw (b κ) (secret κ) (errMask κ) (errBody κ) (m κ)).map encodeRGSW

/-- Encoded uniform RGSW ciphertext ensemble at security parameter `κ`. -/
@[expose] noncomputable def rgswUniformEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (uniformRGSWCiphertext (d κ) (q κ) (ℓ κ)).map encodeRGSW

/-- Finite-control `ControlProfile` admissibility predicate for typed `ModuleLWE.Distinguisher`. -/
abbrev WithinModuleLWEControl (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (B : ControlProfile) (D : ModuleLWE.Distinguisher m d n q) : Prop :=
  WithinControlProfile (ModuleLWE.encInput m d n q) encBool κ B
    fun x => D x.secParam x.matrix x.target

/-- Any word distinguisher satisfying `WithinDistinguisherControl` lifts to `WithinModuleLWEControl`
for `ModuleLWE.Distinguisher.ofWords` with zero overhead. -/
theorem withinModuleLWEControl_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {κ : ℕ} {B : ControlProfile} {W : Crypto.Distinguisher}
    (hW : WithinDistinguisherControl κ B W) :
    WithinModuleLWEControl m d n q κ B (ModuleLWE.Distinguisher.ofWords W) := by
  obtain ⟨tapes, states, hfin, mach, ht, hs, hrun⟩ := hW
  refine ⟨tapes, states, hfin, mach, ht, hs, fun x => ?_⟩
  have hx : ModuleLWE.encInput m d n q x = encProd encUnary encBits x.words := by
    simp [ModuleLWE.encInput]
  rw [hx]
  dsimp only [ModuleLWE.Distinguisher.ofWords]
  exact hrun x.words

/-- Scalar finite-control `WithinControlProfileUpTo` lift from word distinguishers to
`ModuleLWE.Distinguisher.ofWords` with zero overhead. -/
theorem withinControlProfileUpTo_moduleLWE_ofWords {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {maxLen : ℕ → ℕ} {κ : ℕ} {B : StageControlBudget} {W : Crypto.Distinguisher}
    (hW : WithinControlProfileUpTo (encProd encUnary encBits) encBool maxLen κ B
      fun x => W x.1 x.2) :
    WithinControlProfileUpTo (ModuleLWE.encInput m d n q) encBool maxLen κ B
      fun x => ModuleLWE.Distinguisher.ofWords W x.secParam x.matrix x.target := by
  obtain ⟨T, hT, tapes, states, hfin, mach, ht, hs, hrun⟩ := hW
  refine ⟨T, hT, tapes, states, hfin, mach, ht, hs, fun x => ?_⟩
  have hx : ModuleLWE.encInput m d n q x = encProd encUnary encBits x.words := by
    simp [ModuleLWE.encInput]
  rw [hx]
  dsimp only [ModuleLWE.Distinguisher.ofWords]
  exact hrun x.words

/-- Step schedule achieved by word-level RGSW shift preprocessing with glue constants `(c, d)`
ahead of a distinguisher having step profile `t`. -/
@[expose] def rgswShiftSteps (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control `ControlProfile` lifted through word-level RGSW shift preprocessing with
reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def rgswShiftControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := rgswShiftSteps c d B.profile

/-- Scalar `StageControlBudget` lifted through word-level RGSW shift preprocessing with cap
`maxLen` and reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def rgswShiftControlBudget (kGlue sGlue c d maxLen : ℕ)
    (B : StageControlBudget) : StageControlBudget where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  steps := 2 * gluePoly c d maxLen + B.steps + 4

/-- Polynomial closure of `rgswShiftSteps`. -/
theorem polynomiallyBounded_rgswShiftSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (rgswShiftSteps c d t) := by
  have hg := polynomiallyBounded_gluePoly c d
  exact (((PolynomiallyBounded.const 2).mul hg).add
    ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)

private def rgswScaleRow (sc q : ℕ) (mCoeffs : List ℕ) : List ℕ :=
  mCoeffs.map fun c => (sc * c) % q

private def rgswMsgPowShiftRow (q b : ℕ) (mCoeffs : List ℕ) (j : ℕ) : List ℕ :=
  rgswScaleRow (powMod q 2 (j * b)) q mCoeffs

private def rgswMsgPowShifts (ℓ q b : ℕ) (mCoeffs : List ℕ) : List (List ℕ) :=
  (List.range ℓ).map (rgswMsgPowShiftRow q b mCoeffs)

private def rgswShiftAMat (ℓ q : ℕ) (aRes : List (List (List ℕ)))
    (shifts : List (List ℕ)) : List (List (List ℕ)) :=
  (List.range (2 * ℓ)).map fun k =>
    if k < ℓ then [addResidues q ((aRes.getD k []).getD 0 []) (shifts.getD k [])]
    else aRes.getD k []

private def rgswShiftBVec (ℓ q : ℕ) (bRes shifts : List (List ℕ)) : List (List ℕ) :=
  (List.range (2 * ℓ)).map fun k =>
    if k < ℓ then bRes.getD k []
    else addResidues q (bRes.getD k []) (shifts.getD (k - ℓ) [])

private def rgswShiftBFlat (ℓ d : ℕ) (bShifted : List (List ℕ)) : List ℕ :=
  (List.range (2 * ℓ * d)).map fun idx =>
    (bShifted.getD (idx / d) []).getD (idx % d) 0

private noncomputable def shiftRGSWWord (ℓ d q b : ℕ) (mCoeffs : List ℕ)
    (sw : List Bool) : List Bool :=
  let expand := Classical.choose exists_computableInPolyTime_encodeModuleMatrix
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  let shifts := rgswMsgPowShifts ℓ q b mCoeffs
  let aShifted := rgswShiftAMat ℓ q aRes shifts
  let bFlat := rgswShiftBFlat ℓ d (rgswShiftBVec ℓ q bRes shifts)
  encProd encBits (encList encNat)
    (expand ((((2 * ℓ, 1), d), q), aShifted), bFlat)

private theorem rgswMsgPowShifts_getD {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d) {j : ℕ} (hj : j < ℓ) :
    (rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)).getD j [] =
      polyResidues ((2 ^ (j * b) : ZMod q) • m.coeffs) := by
  unfold rgswMsgPowShifts rgswMsgPowShiftRow rgswScaleRow
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  refine List.ext_getElem (by simp [polyResidues]) fun i h₁ _ => ?_
  have hi : i < d := by simpa [polyResidues] using h₁
  simp only [polyResidues, List.getElem_map, List.getElem_ofFn, Pi.smul_apply, smul_eq_mul]
  rw [← ZMod.val_natCast, Nat.cast_mul, natCast_powMod (NeZero.ne q), ZMod.natCast_zmod_val]
  simp

/-- Extracts the column-`0` residue list at row `k` from encoded `ModuleLWE` matrices. -/
theorem rgswMatrixCol0Residue {m d q : ℕ}
    (A : Matrix (Fin m) (Fin 1) (Fin d → ZMod q)) {k : ℕ} (hk : k < m) :
    ((List.ofFn fun i : Fin m => polyVecResidues (A i)).getD k []).getD 0 [] =
      polyResidues (A ⟨k, hk⟩ 0) := by
  simp [List.getD_eq_getElem?_getD, hk, polyVecResidues]

private theorem shiftRGSWWord_encodeSample_aRes {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d)
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    let p' := shiftRGSWSample b m (A, v)
    rgswShiftAMat ℓ q (List.ofFn fun i : Fin (2 * ℓ) => polyVecResidues (A i))
        (rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)) =
      List.ofFn fun i : Fin (2 * ℓ) => List.ofFn fun j : Fin 1 =>
        List.ofFn fun r : Fin d => (p'.1 i j r).val := by
  intro p'
  unfold rgswShiftAMat
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk' : k < 2 * ℓ := by simpa using hk
  simp only [List.getElem_map, List.getElem_range]
  by_cases hlt : k < ℓ
  · simp only [hlt, ↓reduceIte]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp only [List.getElem_singleton, List.getElem_ofFn]
    rw [rgswMatrixCol0Residue A hk', rgswMsgPowShifts_getD b m hlt, addResidues_polyResidues]
    have hmask : p'.1 ⟨k, hk'⟩ ⟨0, Nat.zero_lt_one⟩ =
        A ⟨k, hk'⟩ 0 + (2 ^ (k * b) : ZMod q) • m.coeffs := by
      ext r
      simp [p', shiftRGSWSample, shiftRGSWCt, pairToRGSWEquiv, rgswMaskIdx, hlt]
    rw [hmask]
    rfl
  · simp only [hlt, ↓reduceIte, polyVecResidues]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hk', Option.getD_some]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp only [List.getElem_ofFn]
    have hbody : p'.1 ⟨k, hk'⟩ ⟨0, Nat.zero_lt_one⟩ = A ⟨k, hk'⟩ ⟨0, Nat.zero_lt_one⟩ := by
      ext r
      have hidx : (⟨ℓ + (k - ℓ), by omega⟩ : Fin (2 * ℓ)) = ⟨k, hk'⟩ :=
        Fin.ext (by dsimp; omega)
      simp [p', shiftRGSWSample, shiftRGSWCt, pairToRGSWEquiv, rgswBodyIdx, hlt, hidx]
    rw [hbody]
    rfl

private theorem shiftRGSWWord_encodeSample_bFlat {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d)
    (A : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q))
    (v : Fin (2 * ℓ) → Fin d → ZMod q) :
    let p' := shiftRGSWSample b m (A, v)
    rgswShiftBFlat ℓ d (rgswShiftBVec ℓ q (polyVecResidues v)
        (rgswMsgPowShifts ℓ q b (polyResidues m.coeffs))) =
      List.ofFn fun c : Fin (2 * ℓ * d) => (flattenPolyVec p'.2 c).val := by
  intro p'
  unfold rgswShiftBFlat rgswShiftBVec
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  have hidx' : idx < 2 * ℓ * d := by simpa using hidx
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx'
  have hdiv : idx / d < 2 * ℓ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
  have hmod : idx % d < d := Nat.mod_lt _ hd
  have hpair : finProdFinEquiv.symm ⟨idx, hidx'⟩ = (⟨idx / d, hdiv⟩, ⟨idx % d, hmod⟩) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [finProdFinEquiv_apply_val]
    exact (Nat.div_add_mod idx d).symm.trans (add_comm _ _)
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, flattenPolyVec,
    Function.comp_apply, hpair, Function.uncurry_apply_pair]
  have hrow :
      ((List.map (fun k => if k < ℓ then (polyVecResidues v).getD k []
          else addResidues q ((polyVecResidues v).getD k [])
            ((rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)).getD (k - ℓ) []))
          (List.range (2 * ℓ))).getD (idx / d) []) =
        if idx / d < ℓ then (polyVecResidues v).getD (idx / d) []
        else addResidues q ((polyVecResidues v).getD (idx / d) [])
          ((rgswMsgPowShifts ℓ q b (polyResidues m.coeffs)).getD (idx / d - ℓ) []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdiv,
      Option.map_some, Option.getD_some]
  rw [hrow]
  by_cases hlt : idx / d < ℓ
  · simp only [hlt, ↓reduceIte, polyVecResidues]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left hdiv, Option.getD_some, polyResidues, List.getElem?_ofFn, dite_eq_left hmod,
      Option.getD_some]
    have hv0 : p'.2 ⟨idx / d, hdiv⟩ = v ⟨idx / d, hdiv⟩ := by
      ext r
      simp [p', shiftRGSWSample, shiftRGSWCt, pairToRGSWEquiv, rgswMaskIdx, hlt]
    rw [hv0]
  · have hsub : idx / d - ℓ < ℓ := by omega
    simp only [hlt, ↓reduceIte, polyVecResidues]
    have hvrow : (List.ofFn fun i : Fin (2 * ℓ) => polyResidues (v i)).getD (idx / d) [] =
        polyResidues (v ⟨idx / d, hdiv⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hdiv, Option.getD_some]
    rw [hvrow, rgswMsgPowShifts_getD b m hsub, addResidues_polyResidues,
      List.getD_eq_getElem?_getD, polyResidues, List.getElem?_ofFn, dite_eq_left hmod,
      Option.getD_some]
    have hv1 : p'.2 ⟨idx / d, hdiv⟩ =
        v ⟨idx / d, hdiv⟩ + (2 ^ ((idx / d - ℓ) * b) : ZMod q) • m.coeffs := by
      ext r
      have hk : (⟨ℓ + (idx / d - ℓ), by omega⟩ : Fin (2 * ℓ)) = ⟨idx / d, hdiv⟩ :=
        Fin.ext (by dsimp; omega)
      simp [p', shiftRGSWSample, shiftRGSWCt, pairToRGSWEquiv, rgswBodyIdx, hlt, hk]
    rw [hv1]

private theorem shiftRGSWWord_encodeSample {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (m : Negacyclic (ZMod q) d)
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :
    shiftRGSWWord ℓ d q b (polyResidues m.coeffs) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (shiftRGSWSample b m p) := by
  rcases p with ⟨A, v⟩
  have hexpand := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).2
  unfold shiftRGSWWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec, shiftRGSWWord_encodeSample_aRes b m A v,
    shiftRGSWWord_encodeSample_bFlat b m A v]
  exact congrArg (fun x => encProd encBits (encList encNat) (x, _))
    (hexpand (2 * ℓ) 1 d q (NeZero.pos q) (shiftRGSWSample b m (A, v)).1)

private theorem computableInPolyTime_rgswScaleRow {α : Type} {input : α ↪ List Bool}
    {sc q : α → ℕ} {mCoeffs : α → List ℕ}
    (hsc : ComputableInPolyTime sc input encNat)
    (hq : ComputableInPolyTime q input encNat)
    (hm : ComputableInPolyTime mCoeffs input (encList encNat)) :
    ComputableInPolyTime (fun x => rgswScaleRow (sc x) (q x) (mCoeffs x))
      input (encList encNat) := by
  have _ := hsc
  have _ := hq
  have _ := hm
  realize_ppt [rgswScaleRow]

private theorem computableInPolyTime_rgswMsgPowShiftRow {α : Type} {input : α ↪ List Bool}
    {q b : α → ℕ} {mCoeffs : α → List ℕ} {j : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hb : ComputableInPolyTime b input encNat)
    (hm : ComputableInPolyTime mCoeffs input (encList encNat))
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => rgswMsgPowShiftRow (q x) (b x) (mCoeffs x) (j x))
      input (encList encNat) := by
  have hj_bin : ComputableInPolyTime j input encNat := by polytime
  have hsc : ComputableInPolyTime (fun x => powMod (q x) 2 (j x * b x)) input encNat :=
    computableInPolyTime_powMod hq (by polytime) (by polytime)
  exact computableInPolyTime_rgswScaleRow hsc hq hm

private theorem computableInPolyTime_rgswMsgPowShifts {α : Type} {input : α ↪ List Bool}
    {ℓ q b : α → ℕ} {mCoeffs : α → List ℕ}
    (hℓ : ComputableInPolyTime ℓ input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hb : ComputableInPolyTime b input encNat)
    (hm : ComputableInPolyTime mCoeffs input (encList encNat)) :
    ComputableInPolyTime (fun x => rgswMsgPowShifts (ℓ x) (q x) (b x) (mCoeffs x))
      input (encList (encList encNat)) := by
  have _ := computableInPolyTime_rgswMsgPowShiftRow
    (hq.comp (ComputableInPolyTime.fst input encUnary))
    (hb.comp (ComputableInPolyTime.fst input encUnary))
    (hm.comp (ComputableInPolyTime.fst input encUnary))
    (ComputableInPolyTime.snd input encUnary)
  realize_ppt [rgswMsgPowShifts]

private theorem computableInPolyTime_rgswShiftAMat {α : Type} {input : α ↪ List Bool}
    {ℓ q : α → ℕ} {aRes : α → List (List (List ℕ))} {shifts : α → List (List ℕ)}
    (hℓ : ComputableInPolyTime ℓ input encUnary) (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime aRes input (encList (encList (encList encNat))))
    (hs : ComputableInPolyTime shifts input (encList (encList encNat))) :
    ComputableInPolyTime (fun x => rgswShiftAMat (ℓ x) (q x) (aRes x) (shifts x))
      input (encList (encList (encList encNat))) := by
  have _ := hℓ
  have _ := hq
  have _ := ha
  have _ := hs
  realize_ppt [rgswShiftAMat]

private theorem computableInPolyTime_rgswShiftBVec {α : Type} {input : α ↪ List Bool}
    {ℓ q : α → ℕ} {bRes shifts : α → List (List ℕ)}
    (hℓ : ComputableInPolyTime ℓ input encUnary) (hq : ComputableInPolyTime q input encNat)
    (hb : ComputableInPolyTime bRes input (encList (encList encNat)))
    (hs : ComputableInPolyTime shifts input (encList (encList encNat))) :
    ComputableInPolyTime (fun x => rgswShiftBVec (ℓ x) (q x) (bRes x) (shifts x))
      input (encList (encList encNat)) := by
  have _ := hℓ
  have _ := hq
  have _ := hb
  have _ := hs
  realize_ppt [rgswShiftBVec]

private theorem computableInPolyTime_rgswShiftBFlat {α : Type} {input : α ↪ List Bool}
    {ℓ d : α → ℕ} {bShifted : α → List (List ℕ)}
    (hℓ : ComputableInPolyTime ℓ input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hb : ComputableInPolyTime bShifted input (encList (encList encNat))) :
    ComputableInPolyTime (fun x => rgswShiftBFlat (ℓ x) (d x) (bShifted x))
      input (encList encNat) := by
  have _ := hℓ
  have _ := hd
  have _ := hb
  realize_ppt [rgswShiftBFlat]

private theorem computableInPolyTime_rgswShiftPrep
    (d q b ℓ : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      (x.1, shiftRGSWWord (ℓ x.1) (d x.1) (q x.1) (b x.1) (mCoeffs x.1) x.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
  have hexpand := (Classical.choose_spec exists_computableInPolyTime_encodeModuleMatrix).1
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have hℓ' := hℓ.comp (ComputableInPolyTime.fst encUnary encBits)
  have hq' := hq.comp (ComputableInPolyTime.fst encUnary encBits)
  have hb' := hb.comp (ComputableInPolyTime.fst encUnary encBits)
  have hd' := hd.comp (ComputableInPolyTime.fst encUnary encBits)
  have hm' := hm.comp (ComputableInPolyTime.fst encUnary encBits)
  have hshifts := computableInPolyTime_rgswMsgPowShifts hℓ' hq' hb' hm'
  have hp : ComputableInPolyTime (fun x : ℕ × List Bool => ModuleLWE.sampleDecoder.decode x.2)
      (encProd encUnary encBits) (encProd encBits (encList encNat)) := by realize_ppt
  have haRes : ComputableInPolyTime (fun x : ℕ × List Bool =>
      ModuleLWE.entryResidues (2 * ℓ x.1) 1 (d x.1)
        ((Decoder.list (Decoder.list Decoder.nat)).decode
          (ModuleLWE.sampleDecoder.decode x.2).1))
      (encProd encUnary encBits) (encList (encList (encList encNat))) := by realize_ppt
  have hbRes : ComputableInPolyTime (fun x : ℕ × List Bool =>
      ModuleLWE.chunkResidues (2 * ℓ x.1) (d x.1) (ModuleLWE.sampleDecoder.decode x.2).2)
      (encProd encUnary encBits) (encList (encList encNat)) := by realize_ppt
  have haS := computableInPolyTime_rgswShiftAMat hℓ' hq' haRes hshifts
  have hbS := computableInPolyTime_rgswShiftBVec hℓ' hq' hbRes hshifts
  have hbF := computableInPolyTime_rgswShiftBFlat hℓ' hd' hbS
  have _ := hexpand
  realize_ppt [shiftRGSWWord]

private theorem exists_withinControlProfile_rgswShiftWord
    (d q b ℓ : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Crypto.Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinDistinguisherControl κ (rgswShiftControlProfile kGlue sGlue c dPow B)
          fun n sw => W n (shiftRGSWWord (ℓ n) (d n) (q n) (b n) (mCoeffs n) sw) := by
  have hprep := computableInPolyTime_rgswShiftPrep d q b ℓ mCoeffs hd hq hb hℓ hm
  obtain ⟨t₀, s₀, c, dPow, hc, hdPow, hprepCtrl⟩ := exists_prepare_controlTime hprep
  refine ⟨t₀ + 2, s₀ + compOverheadStates, c, dPow, hc, hdPow, fun κ B W hW => ?_⟩
  have hrun := hprepCtrl hW
  refine hrun.mono (by dsimp [rgswShiftControlProfile]; omega)
    (by dsimp [rgswShiftControlProfile]; omega) fun _ => le_rfl

private theorem rgsw_distinguishingGame_advantage_eq_moduleLWE (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ)) (W : Crypto.Distinguisher) (κ : ℕ) :
    let Wred : Crypto.Distinguisher := fun n sw =>
      W n (shiftRGSWWord (ℓ n) (d n) (q n) (b n) (polyResidues (m n).coeffs) sw)
    Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ))
        (distinguishingGame (rgswUniformEnsemble d q ℓ κ) (W κ)) =
      Game.advantage
        (ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ))
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) Wred κ))
        (ModuleLWE.randomGame
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) Wred κ)) := by
  intro Wred
  have hreal :
      distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ) =
        ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ))
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) Wred κ) := by
    simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw_eq_moduleLWE_map,
      ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw,
      ModuleLWE.Distinguisher.ofWords, Wred, encodeRGSW,
      shiftRGSWWord_encodeSample, pmf_norm]
    have heq (p : Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ))) :
        ((pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm
          (shiftRGSWCt (b κ) (m κ) (pairToRGSWEquiv (d κ) (q κ) (ℓ κ) p))) =
        shiftRGSWSample (b κ) (m κ) p := rfl
    simp_rw [heq]
    pmf_swap
  have hunif :
      distinguishingGame (rgswUniformEnsemble d q ℓ κ) (W κ) =
        ModuleLWE.randomGame
          (ModuleLWE.Distinguisher.ofWords (m := fun k => 2 * ℓ k) (d := fun _ => 1)
            (n := d) (q := q) Wred κ) := by
    rw [distinguishingGame_eq_bind, rgswUniformEnsemble, ← uniform_map_shiftRGSWCt (b κ) (m κ),
      ModuleLWE.randomGame_eq]
    simp only [ModuleLWE.Distinguisher.ofWords, Wred, Function.comp_def, encodeRGSW,
      shiftRGSWWord_encodeSample, pmf_norm]
    rfl
  rw [hreal, hunif]

/-- **Finite-control concrete RGSW vs. uniform transfer from `(2 * ℓ)`-sample rank-1
`ModuleLWE`**: fixed wrapper overheads `(kGlue, sGlue, c, dPow)` (independent of distinguisher and
security parameter) lift any concrete `WithinModuleLWEControl` bound `ε` to a
`WithinDistinguisherControl` indistinguishability bound between `rgswEncodedEnsemble` and
`rgswUniformEnsemble`. -/
theorem rgsw_indistinguishableWithin_uniform_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ)
        (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ))
        (fun W κ => distinguishingGame (rgswUniformEnsemble d q ℓ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => ε κ (rgswShiftControlProfile kGlue sGlue c dPow B) := by
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, hwrap⟩ :=
    exists_withinControlProfile_rgswShiftWord d q b ℓ (fun κ => polyResidues (m κ).coeffs)
      hd hq hb hℓ hm
  refine ⟨kGlue, sGlue, c, dPow, hc, hdPow, fun κ B W hW => ?_⟩
  let Wred : Crypto.Distinguisher := fun n sw =>
    W n (shiftRGSWWord (ℓ n) (d n) (q n) (b n) (polyResidues (m n).coeffs) sw)
  rw [rgsw_distinguishingGame_advantage_eq_moduleLWE]
  exact hLWE κ _ _ (withinModuleLWEControl_ofWords (hwrap κ B W hW))

private theorem rgswShiftSteps_mono {c₀ d₀ c₁ d₁ : ℕ} {t : ℕ → ℕ}
    (hc : c₀ ≤ c₁) (hd : d₀ ≤ d₁) (m : ℕ) :
    rgswShiftSteps c₀ d₀ t m ≤ rgswShiftSteps c₁ d₁ t m := by
  have hg : gluePoly c₀ d₀ m ≤ gluePoly c₁ d₁ m := gluePoly_mono hc hd le_rfl
  have hs := stepEnvelope_mono t hg
  simp only [rgswShiftSteps]
  omega

/-- **Finite-control two-message concrete RGSW transfer from `(2 * ℓ)`-sample rank-1 `ModuleLWE`**:
fixed wrapper overheads `(kGlue, sGlue, c, dPow)` lift any monotone `WithinModuleLWEControl` bound
`ε` to `2 * ε` (`rgswConcreteError`) between `rgswEncodedEnsemble ... m₀` and `m₁`. -/
theorem rgsw_indistinguishableWithin_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hmono : ∀ κ B₁ B₂, B₁.tapes ≤ B₂.tapes → B₁.states ≤ B₂.states →
      (∀ len, B₁.profile len ≤ B₂.profile len) → ε κ B₁ ≤ ε κ B₂)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ)
        (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) ε) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ) (W κ))
        (fun W κ => distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B => rgswConcreteError (ε κ (rgswShiftControlProfile kGlue sGlue c dPow B)) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hU₀⟩ :=
    rgsw_indistinguishableWithin_uniform_of_moduleLWEWith d q b ℓ secret errMask errBody m₀
      hd hq hb hℓ hm₀ hLWE
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hU₁⟩ :=
    rgsw_indistinguishableWithin_uniform_of_moduleLWEWith d q b ℓ secret errMask errBody m₁
      hd hq hb hℓ hm₁ hLWE
  refine ⟨max k₀ k₁, max s₀ s₁, max c₀ c₁, max d₀ d₁, le_trans hc₀ (le_max_left _ _),
    le_trans hd₀ (le_max_left _ _), fun κ B W hW => ?_⟩
  let B' := rgswShiftControlProfile (max k₀ k₁) (max s₀ s₁) (max c₀ c₁) (max d₀ d₁) B
  have hle₀ := (hU₀ κ B W hW).trans (hmono κ _ B'
    (Nat.add_le_add_left (le_max_left _ _) B.tapes)
    (Nat.add_le_add_left (le_max_left _ _) B.states)
    (fun len => rgswShiftSteps_mono (le_max_left _ _) (le_max_left _ _) len))
  have hle₁ := (hU₁ κ B W hW).trans (hmono κ _ B'
    (Nat.add_le_add_left (le_max_right _ _) B.tapes)
    (Nat.add_le_add_left (le_max_right _ _) B.states)
    (fun len => rgswShiftSteps_mono (le_max_right _ _) (le_max_right _ _) len))
  have htri :
      Game.advantage
          (distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ) (W κ))
          (distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ)
            (W κ)) ≤
        ε κ B' + ε κ B' := by
    game_trans using [hle₀, hle₁]
  simpa only [rgswConcreteError, two_mul] using htri

private theorem rgswShiftControlBudget_mono {k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁ maxLen : ℕ}
    {B : StageControlBudget} (hk : k₀ ≤ k₁) (hs : s₀ ≤ s₁) (hc : c₀ ≤ c₁) (hd : d₀ ≤ d₁) :
    (rgswShiftControlBudget k₀ s₀ c₀ d₀ maxLen B).tapes ≤
        (rgswShiftControlBudget k₁ s₁ c₁ d₁ maxLen B).tapes ∧
      (rgswShiftControlBudget k₀ s₀ c₀ d₀ maxLen B).states ≤
        (rgswShiftControlBudget k₁ s₁ c₁ d₁ maxLen B).states ∧
      (rgswShiftControlBudget k₀ s₀ c₀ d₀ maxLen B).steps ≤
        (rgswShiftControlBudget k₁ s₁ c₁ d₁ maxLen B).steps := by
  have hg : gluePoly c₀ d₀ maxLen ≤ gluePoly c₁ d₁ maxLen := gluePoly_mono hc hd le_rfl
  simp only [rgswShiftControlBudget]
  exact ⟨by omega, by omega, by omega⟩

/-- Scalar `StageControlBudget` RGSW vs. uniform transfer from `(2 * ℓ)`-sample rank-1
`ModuleLWE`. -/
theorem rgsw_indistinguishableWithin_upTo_uniform_of_moduleLWEWith (d q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat))
    {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0}
    (hmono : ∀ κ B₁ B₂, B₁.tapes ≤ B₂.tapes → B₁.states ≤ B₂.states → B₁.steps ≤ B₂.steps →
      ε κ B₁ ≤ ε κ B₂)
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun (D : ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q) κ =>
        ModuleLWE.randomGame (D κ))
      (fun κ B D => WithinControlProfileUpTo
        (ModuleLWE.encInput (fun k => 2 * ℓ k) (fun _ => 1) d q) encBool maxLen κ B
        fun x => D x.secParam x.matrix x.target) ε) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      Game.IndistinguishableWithin
        (fun (W : Crypto.Distinguisher) κ => distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ) (W κ))
        (fun (W : Crypto.Distinguisher) κ => distinguishingGame (rgswUniformEnsemble d q ℓ κ) (W κ))
        (fun κ B (W : Crypto.Distinguisher) => WithinControlProfileUpTo (encProd encUnary encBits)
          encBool (fun k => gluePoly c dPow (maxLen k)) κ B fun x => W x.1 x.2)
        fun κ B => ε κ (rgswShiftControlBudget kGlue sGlue c dPow (maxLen κ) B) := by
  let liftErr : ℕ → ControlProfile → ℝ≥0 := fun κ B =>
    ε κ ⟨B.tapes, B.states, stepEnvelope B.profile (maxLen κ)⟩
  have hlweProf : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun (D : ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q) κ =>
        ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) liftErr := by
    intro κ B D hD
    obtain ⟨tapes, states, hfin, mach, ht, hs, hrun⟩ := hD
    exact hLWE κ _ D ⟨B.profile, fun _ hle => le_stepEnvelope B.profile hle,
      tapes, states, hfin, mach, ht, hs, hrun⟩
  obtain ⟨kGlue, sGlue, c, dPow, hc, hdPow, hU⟩ :=
    rgsw_indistinguishableWithin_uniform_of_moduleLWEWith d q b ℓ secret errMask errBody m
      hd hq hb hℓ hm hlweProf
  refine ⟨kGlue, sGlue, c, dPow, hc, hdPow, fun κ B W hW => ?_⟩
  obtain ⟨T, hT, hWctrl⟩ := hW
  have hstep : stepEnvelope (rgswShiftSteps c dPow T) (maxLen κ) ≤
      (rgswShiftControlBudget kGlue sGlue c dPow (maxLen κ) B).steps := by
    refine stepEnvelope_le fun u hu => ?_
    have hglue : gluePoly c dPow u ≤ gluePoly c dPow (maxLen κ) :=
      gluePoly_mono le_rfl le_rfl hu
    have hTle : stepEnvelope T (gluePoly c dPow u) ≤ B.steps :=
      stepEnvelope_le fun w hw => hT w (hw.trans hglue)
    simp only [rgswShiftSteps, rgswShiftControlBudget]
    omega
  exact (hU κ ⟨B.tapes, B.states, T⟩ W hWctrl).trans
    (hmono κ _ (rgswShiftControlBudget kGlue sGlue c dPow (maxLen κ) B)
      (le_rfl) (le_rfl) hstep)

/-- Scalar `StageControlBudget` variant of `rgsw_indistinguishableWithin_of_moduleLWEWith`. -/
theorem rgsw_indistinguishableWithin_upTo_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0}
    (hmono : ∀ κ B₁ B₂, B₁.tapes ≤ B₂.tapes → B₁.states ≤ B₂.states → B₁.steps ≤ B₂.steps →
      ε κ B₁ ≤ ε κ B₂)
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun (D : ModuleLWE.Distinguisher (fun k => 2 * ℓ k) (fun _ => 1) d q) κ =>
        ModuleLWE.randomGame (D κ))
      (fun κ B D => WithinControlProfileUpTo
        (ModuleLWE.encInput (fun k => 2 * ℓ k) (fun _ => 1) d q) encBool maxLen κ B
        fun x => D x.secParam x.matrix x.target) ε) :
    ∃ kGlue sGlue c dPow : ℕ, 1 ≤ c ∧ 1 ≤ dPow ∧
      Game.IndistinguishableWithin
        (fun (W : Crypto.Distinguisher) κ => distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ) (W κ))
        (fun (W : Crypto.Distinguisher) κ => distinguishingGame
          (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ) (W κ))
        (fun κ B (W : Crypto.Distinguisher) => WithinControlProfileUpTo (encProd encUnary encBits)
          encBool (fun k => gluePoly c dPow (maxLen k)) κ B fun x => W x.1 x.2)
        fun κ B => rgswConcreteError
          (ε κ (rgswShiftControlBudget kGlue sGlue c dPow (maxLen κ) B)) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hU₀⟩ :=
    rgsw_indistinguishableWithin_upTo_uniform_of_moduleLWEWith d q b ℓ secret errMask errBody m₀
      hd hq hb hℓ hm₀ hmono hLWE
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hU₁⟩ :=
    rgsw_indistinguishableWithin_upTo_uniform_of_moduleLWEWith d q b ℓ secret errMask errBody m₁
      hd hq hb hℓ hm₁ hmono hLWE
  let kG := max k₀ k₁
  let sG := max s₀ s₁
  let cG := max c₀ c₁
  let dG := max d₀ d₁
  refine ⟨kG, sG, cG, dG, le_trans hc₀ (le_max_left _ _), le_trans hd₀ (le_max_left _ _),
    fun κ B W hW => ?_⟩
  obtain ⟨T, hT, hWctrl⟩ := hW
  have hW0 : WithinControlProfileUpTo (encProd encUnary encBits) encBool
      (fun k => gluePoly c₀ d₀ (maxLen k)) κ B fun x => W x.1 x.2 :=
    ⟨T, fun m hm => hT m (hm.trans (gluePoly_mono (le_max_left _ _) (le_max_left _ _) le_rfl)),
      hWctrl⟩
  have hW1 : WithinControlProfileUpTo (encProd encUnary encBits) encBool
      (fun k => gluePoly c₁ d₁ (maxLen k)) κ B fun x => W x.1 x.2 :=
    ⟨T, fun m hm => hT m (hm.trans (gluePoly_mono (le_max_right _ _) (le_max_right _ _) le_rfl)),
      hWctrl⟩
  obtain ⟨ht0, hs0, hst0⟩ := rgswShiftControlBudget_mono (maxLen := maxLen κ) (B := B)
    (le_max_left k₀ k₁) (le_max_left s₀ s₁) (le_max_left c₀ c₁) (le_max_left d₀ d₁)
  obtain ⟨ht1, hs1, hst1⟩ := rgswShiftControlBudget_mono (maxLen := maxLen κ) (B := B)
    (le_max_right k₀ k₁) (le_max_right s₀ s₁) (le_max_right c₀ c₁) (le_max_right d₀ d₁)
  have hle₀ := (hU₀ κ B W hW0).trans (hmono κ _ _ ht0 hs0 hst0)
  have hle₁ := (hU₁ κ B W hW1).trans (hmono κ _ _ ht1 hs1 hst1)
  have htri :
      Game.advantage
          (distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀ κ) (W κ))
          (distinguishingGame
            (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁ κ)
            (W κ)) ≤
        ε κ (rgswShiftControlBudget kG sG cG dG (maxLen κ) B) +
          ε κ (rgswShiftControlBudget kG sG cG dG (maxLen κ) B) := by
    game_trans using [hle₀, hle₁]
  simpa only [rgswConcreteError, two_mul] using htri

/-- Recover asymptotic `ComputationallyIndistinguishable` for RGSW ciphertexts from concrete
`WithinModuleLWEControl` bounds that are negligible along every polynomially bounded
`ControlProfile`. -/
theorem rgsw_indistinguishable_of_controlWithin (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hmono : ∀ κ B₁ B₂, B₁.tapes ≤ B₂.tapes → B₁.states ≤ B₂.states →
      (∀ len, B₁.profile len ≤ B₂.profile len) → ε κ B₁ ≤ ε κ B₂)
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ)
        (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => 2 * ℓ κ) (fun _ => 1) d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀)
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁) := by
  obtain ⟨kGlue, sGlue, c, dPow, -, -, hconc⟩ :=
    rgsw_indistinguishableWithin_of_moduleLWEWith d q b ℓ secret errMask errBody m₀ m₁
      hd hq hb hℓ hm₀ hm₁ hmono hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hpol : PolynomiallyBounded (rgswShiftControlProfile kGlue sGlue c dPow B).profile :=
    polynomiallyBounded_rgswShiftSteps hB
  have hbase := hneg (rgswShiftControlProfile kGlue sGlue c dPow B) hpol
  simpa only [rgswConcreteError, two_mul] using hbase.add_fun hbase

/-- Asymptotic two-message symmetric indistinguishability of RGSW ciphertexts from rank-1
`(2 * ℓ)`-sample `DecisionModuleLWEWith` (arbitrary secret and half-error laws). -/
theorem rgsw_indistinguishable_of_moduleLWEWith (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (errMask errBody : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic (ZMod (q κ)) (d κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun κ => 2 * ℓ κ) (fun _ => 1) d q secret
      (fun κ => combineRGSWErrorLaw (errMask κ) (errBody κ))) :
    ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₀)
      (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
      (hm : ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m)
        (rgswUniformEnsemble d q ℓ) := by
    intro W hW
    have hWredPPT : IsPPTOn (encProd encUnary encBits) encBool fun x =>
        W x.1 (shiftRGSWWord (ℓ x.1) (d x.1) (q x.1) (b x.1) (polyResidues (m x.1).coeffs) x.2) :=
      IsPPTOn.preprocess hW (computableInPolyTime_rgswShiftPrep d q b ℓ
        (fun κ => polyResidues (m κ).coeffs) hd hq hb hℓ hm)
    let Wred : Crypto.Distinguisher := fun n sw =>
      W n (shiftRGSWWord (ℓ n) (d n) (q n) (b n) (polyResidues (m n).coeffs) sw)
    have hadv : ∀ κ,
        Game.advantage
            (distinguishingGame
              (rgswEncodedEnsemble d q b ℓ (fun k => polyLaw (secret k)) errMask errBody m κ)
              (W κ))
            (distinguishingGame (rgswUniformEnsemble d q ℓ κ) (W κ)) =
          Game.advantage
            (distinguishingGame (ModuleLWE.realEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q secret
              (fun k => combineRGSWErrorLaw (errMask k) (errBody k)) κ) (Wred κ))
            (distinguishingGame
              (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ) (Wred κ)) := by
      intro κ
      rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
      exact rgsw_distinguishingGame_advantage_eq_moduleLWE d q b ℓ secret errMask errBody m W κ
    simpa only [hadv] using hlwe.encoded Wred hWredPPT
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Asymptotic two-message symmetric indistinguishability of RGSW ciphertexts from rank-1
`(2 * ℓ)`-sample `DecisionModuleLWE` (uniform secret and i.i.d. polynomial errors). -/
theorem rgsw_indistinguishable_of_moduleLWE (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hm₀ : ComputableInPolyTime (fun κ => polyResidues (m₀ κ).coeffs) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => polyResidues (m₁ κ).coeffs) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun κ => 2 * ℓ κ) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs)
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs) m₀)
      (rgswEncodedEnsemble d q b ℓ
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs)
        (fun κ => PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs) m₁) := by
  have hlwe' := (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe
  have heq : (fun κ => PMF.pi fun _ : Fin (2 * ℓ κ) => noise κ) =
      fun κ => combineRGSWErrorLaw
        (PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs)
        (PMF.pi fun _ : Fin (ℓ κ) => (noise κ).map Negacyclic.ofCoeffs) :=
    funext fun κ => pi_eq_combineRGSWErrorLaw (noise κ)
  rw [heq] at hlwe'
  exact rgsw_indistinguishable_of_moduleLWEWith d q b ℓ _ _ _ m₀ m₁ hd hq hb hℓ hm₀ hm₁ hlwe'

end Cslib.Crypto.RLWE
