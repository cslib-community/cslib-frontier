/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Crypto.Game.CloseTo.UniformNat
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Security and Noise-Margin Bounds for TFHE

Establishes concrete finite-control `(t, ε)` reductions, bootstrapping noise-margin regimes,
depth-independent refresh invariants, asymptotic recoveries, and exact `= 1` / `= 1 / 2` boundary
breaks for TFHE over scalar `LWECiphertext`, rank-1 `Negacyclic` accumulator ciphertexts, and
`(bk, ksk)` evaluation keys (`CslibFrontier.Crypto.Computational.RLWE.TFHE`):

1. **Scalar LWE & evaluation-key embedding**: embeds `TFHE.LWECiphertext n q` into rank-`n`,
   degree-`1` `ModuleLWE` (`lwePairToCtEquiv`, `lweCtLaw_eq_moduleLWE_map`), packages TFHE
   evaluation keys `TFHEEvalKey d n q ℓ ℓ_ks` (`bk`, `ksk`) with documented residue encodings and
   finite-precision `ProbComp.sampleModNat` simulation (`sampleApproxEvalKeyWord`), and specializes
   `ControlTime` finite-control profiles to `ModuleLWE` (`WithinModuleLWEControl`,
   `moduleLWE_of_controlWithin`).
2. **Noise-margin & bootstrapping `< 1` / `= 1` regimes**: proves `pbs_decode_correct_of_scaled`,
   the depth-independent refresh invariant `pbs_iter_correct`, the probabilistic error game
   `pbsDecodeErrorGame` with union bound `succProbability_pbsDecodeErrorGame_le` and `< 1` regime
   `succProbability_pbsDecodeErrorGame_lt_one`, and exact `= 1` overflow sharpness
   (`modulusSwitch_halfStep_ne_zero`, `succProbability_pbsDecodeErrorGame_halfModulus_eq_one`).
3. **Concrete `(t, ε)` reductions & finite-control transfers**: proves single-parameter and
   finite-control `ControlProfile` transfers via
   `ControlTime.exists_withinControlProfile_samplePrepare` (without constructed-reduction premises)
   for scalar LWE ciphertexts, RLWE `testPoly` accumulators, and 4-hop `(bk, ksk, ct)`
   evaluation-key + ciphertext reductions, together with `IsPPT` witnesses and asymptotic recovery
   via `indistinguishable_of_controlWithin`.
4. **Concrete PPT security breaks**: constructs explicit polynomial-time distinguishers achieving
   exact `advantage = 1` at dimension `n = 0` (`q ≥ 2`) and exact `advantage = 1 / 2` (and `1 / 4`
   against uniform) at `n = 1, q = 2` with uniform binary secret and zero noise.

## Scope

This module formalizes original concrete finite-control bounds, 4-hop `(bk, ksk, ct)` simulation
reductions, noise-margin refresh theorems, and boundary counterexamples over the TFHE definitions in
`CslibFrontier.Crypto.Computational.RLWE.TFHE`. No primary-source theorem/page locators are
claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.lweEncrypt`, `Cslib.Crypto.RLWE.TFHE.shiftLWECt`,
  `Cslib.Crypto.RLWE.TFHE.lwePairToCtEquiv`, `Cslib.Crypto.RLWE.TFHE.lweCtLaw`: scalar LWE
  encryption and rank-`n`, degree-`1` `ModuleLWE` correspondence.
* `Cslib.Crypto.RLWE.TFHE.TFHEEvalKey`, `Cslib.Crypto.RLWE.TFHE.encBkResidues`,
  `Cslib.Crypto.RLWE.TFHE.encKskResidues`, `Cslib.Crypto.RLWE.TFHE.encTFHEEvalKeyResidues`,
  `Cslib.Crypto.RLWE.TFHE.encodeTFHEEvalKey`, `Cslib.Crypto.RLWE.TFHE.tfheEvalKeyLaw`,
  `Cslib.Crypto.RLWE.TFHE.sampleApproxEvalKeyWord`: TFHE evaluation-key laws, documented canonical
  encodings, and `ProbComp.sampleModNat` simulator.
* `Cslib.Crypto.RLWE.TFHE.WithinModuleLWEControl`, `Cslib.Crypto.RLWE.TFHE.pbsNoiseMarginOK`,
  `Cslib.Crypto.RLWE.TFHE.pbsIter`, `Cslib.Crypto.RLWE.TFHE.pbsDecodeErrorGame`: finite-control
  `ModuleLWE` admissibility predicate, noise-margin check, iterated PBS, and decoding-error game.
* `Cslib.Crypto.RLWE.TFHE.shiftWordDistinguisher`,
  `Cslib.Crypto.RLWE.TFHE.secondShiftWordDistinguisher`,
  `Cslib.Crypto.RLWE.TFHE.evalShiftDistinguisher`: word-level plaintext-shift and evaluation-key
  sampling reductions.
* `Cslib.Crypto.RLWE.TFHE.zeroDimWordDistinguisher`,
  `Cslib.Crypto.RLWE.TFHE.zeroMaskZeroNoiseWordDistinguisher`: concrete PPT break distinguishers.

## Main results

* `Cslib.Crypto.RLWE.TFHE.moduleLWE_of_controlWithin`: recovers asymptotic `DecisionModuleLWEWith`
  from negligible finite-control bounds.
* `Cslib.Crypto.RLWE.TFHE.pbs_decode_correct_of_scaled`, `Cslib.Crypto.RLWE.TFHE.pbs_iter_correct`:
  scaled-phase decoding correctness and depth-independent noise-refresh invariance.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_lt_one`,
  `Cslib.Crypto.RLWE.TFHE.modulusSwitch_halfStep_ne_zero`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_halfModulus_eq_one`: probabilistic
  `< 1` union bound and exact `= 1` boundary overflow breaks.
* `Cslib.Crypto.RLWE.TFHE.lweCt_controlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.TFHE.rlweTestPoly_controlWithin_of_moduleLWE`,
  `Cslib.Crypto.RLWE.TFHE.tfheLweWithKey_controlWithin`,
  `Cslib.Crypto.RLWE.TFHE.tfheRlweWithKey_controlWithin`: concrete finite-control transfers and
  asymptotic indistinguishability recoveries.
* `Cslib.Crypto.RLWE.TFHE.advantage_zeroDimWordDistinguisher_eq_one`,
  `Cslib.Crypto.RLWE.TFHE.advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half`: exact `1` and
  `1 / 2` PPT distinguishing breaks.

## References

Background context on TFHE, LWE, and RLWE (original concrete finite-control and sharpness results):

* [I. Chillotti, N. Gama, M. Georgieva, M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016]
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Scalar LWE Embedding, Evaluation Keys, and Finite-Control Bridge -/

/-- Scalar TFHE LWE encryption of phase noise `e` under mask `a` and secret `s`:
`(a, a ⬝ᵥ s + e)`. -/
@[expose] def lweEncrypt {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) : LWECiphertext n q :=
  ⟨a, a ⬝ᵥ s + e⟩

@[simp] theorem lweEncrypt_mask {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) :
    (lweEncrypt s a e).mask = a := rfl

@[simp] theorem lweEncrypt_body {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) :
    (lweEncrypt s a e).body = a ⬝ᵥ s + e := rfl

/-- The phase of `lweEncrypt s a e` under `s` is `e`. -/
@[simp] theorem phase_lweEncrypt {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) :
    (lweEncrypt s a e).phase s = e := by
  simp [LWECiphertext.phase, lweEncrypt]

/-- Homomorphic plaintext-domain shift on a scalar TFHE LWE ciphertext: add `m` to the body. -/
@[expose] def shiftLWECt {n q : ℕ} (m : ZMod q) (ct : LWECiphertext n q) : LWECiphertext n q :=
  ⟨ct.mask, ct.body + m⟩

@[simp] theorem shiftLWECt_mask {n q : ℕ} (m : ZMod q) (ct : LWECiphertext n q) :
    (shiftLWECt m ct).mask = ct.mask := rfl

@[simp] theorem shiftLWECt_body {n q : ℕ} (m : ZMod q) (ct : LWECiphertext n q) :
    (shiftLWECt m ct).body = ct.body + m := rfl

/-- Shifting a scalar LWE ciphertext adds `m` to its decryption phase. -/
@[simp] theorem phase_shiftLWECt {n q : ℕ} (m : ZMod q) (s : Fin n → ZMod q)
    (ct : LWECiphertext n q) :
    (shiftLWECt m ct).phase s = ct.phase s + m := by
  simp only [LWECiphertext.phase, shiftLWECt]
  ring

/-- `shiftLWECt m` is an equivalence on `LWECiphertext n q`. -/
@[expose] def shiftLWECtEquiv (n q : ℕ) (m : ZMod q) : LWECiphertext n q ≃ LWECiphertext n q where
  toFun := shiftLWECt m
  invFun := shiftLWECt (-m)
  left_inv ct := by cases ct; simp [shiftLWECt]
  right_inv ct := by cases ct; simp [shiftLWECt]

/-- Equivalence between rank-`n`, degree-`1` `ModuleLWE` sample pairs `(A, b)` (`m = 1`) and
scalar `LWECiphertext n q`. -/
@[expose] def lwePairToCtEquiv (n q : ℕ) :
    Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q) ≃ LWECiphertext n q where
  toFun p := ⟨fun j => p.1 0 j 0, p.2 0 0⟩
  invFun ct := (fun _ j _ => ct.mask j, fun _ _ => ct.body)
  left_inv p := by
    rcases p with ⟨A, b⟩
    ext <;> simp [Fin.eq_zero]
  right_inv ct := by cases ct; rfl

/-- Embed a scalar secret law `Fin n → ZMod q` into a rank-`n`, degree-`1` `ModuleLWE` secret
law. -/
@[expose] noncomputable def lweSecretLaw {n q : ℕ} (sLaw : PMF (Fin n → ZMod q)) :
    PMF (Fin n → Fin 1 → ZMod q) :=
  sLaw.map fun s j _ => s j

/-- Embed a scalar error law `ZMod q` into a single-sample, degree-`1` `ModuleLWE` error law. -/
@[expose] noncomputable def lweErrorLaw {q : ℕ} (eLaw : PMF (ZMod q)) :
    PMF (Fin 1 → Fin 1 → ZMod q) :=
  eLaw.map fun e _ _ => e

/-- Uniform binary secret law `TFHE.binarySecret q s_in` for `s_in ← Boolⁿ`. -/
@[expose] noncomputable def uniformBinarySecretLaw (n q : ℕ) : PMF (Fin n → ZMod q) :=
  (PMF.uniformOfFintype (Fin n → Bool)).map (binarySecret q)

/-- Distribution of scalar TFHE LWE encryptions of `m : ZMod q`. -/
@[expose] noncomputable def lweCtLaw {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m : ZMod q) : PMF (LWECiphertext n q) := do
  let s ← sLaw
  let a ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e ← eLaw
  pure (shiftLWECt m (lweEncrypt s a e))

/-- Uniform distribution on `LWECiphertext n q`, transported from uniform rank-`n`, degree-`1`
`ModuleLWE` pairs. -/
@[expose] noncomputable def uniformLWECtLaw (n q : ℕ) [NeZero q] : PMF (LWECiphertext n q) :=
  (PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q))).map
      (lwePairToCtEquiv n q)

/-- Degree-`1` `ModuleLWE.sample` computes the standard scalar dot product plus noise. -/
theorem lwePairToCtEquiv_sample {n q : ℕ} (A : Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q))
    (s : Fin n → Fin 1 → ZMod q) (e : Fin 1 → Fin 1 → ZMod q) :
    lwePairToCtEquiv n q (A, ModuleLWE.sample A s e) =
      lweEncrypt (fun j => s j 0) (fun j => A 0 j 0) (e 0 0) := by
  ext
  · rfl
  · simp only [lwePairToCtEquiv, Equiv.coe_fn_mk, ModuleLWE.sample, moduleSISMap, Pi.add_apply,
      lweEncrypt_body, dotProduct, Finset.sum_apply]
    refine congrArg (· + e 0 0) (Finset.sum_congr rfl fun j _ => ?_)
    simp [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix]

private def maskColEquiv (n q : ℕ) :
    Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) ≃ (Fin n → ZMod q) where
  toFun A j := A 0 j 0
  invFun a _ j _ := a j
  left_inv A := by ext; simp [Fin.eq_zero]
  right_inv a := by funext j; rfl

/-- Scalar `lweCtLaw` equals `shiftLWECt m ∘ lwePairToCtEquiv n q` pushed forward from
`ModuleLWE.sampleLaw`. -/
theorem lweCtLaw_eq_moduleLWE_map {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m : ZMod q) :
    lweCtLaw sLaw eLaw m =
      (ModuleLWE.sampleLaw (lweSecretLaw sLaw) (lweErrorLaw eLaw)).map
        fun p => shiftLWECt m (lwePairToCtEquiv n q p) := by
  unfold lweCtLaw ModuleLWE.sampleLaw lweSecretLaw lweErrorLaw
  simp only [pmf_norm]
  refine congrArg sLaw.bind (funext fun s => ?_)
  rw [← PMF.uniformOfFintype_map_equiv (maskColEquiv n q), PMF.bind_map]
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
  refine congrArg eLaw.bind (funext fun e => ?_)
  rw [lwePairToCtEquiv_sample]
  simp only [maskColEquiv]
  rfl

/-- Canonical bitstring encoding of a scalar `LWECiphertext n q` as a rank-`n`, degree-`1`
`ModuleLWE` sample word `[b | A]`. -/
@[expose] def encodeLWECt {n q : ℕ} (ct : LWECiphertext n q) : List Bool :=
  ModuleLWE.encodeSample ((lwePairToCtEquiv n q).symm ct)

/-- `encodeLWECt` is injective for `[NeZero q]`. -/
theorem encodeLWECt_injective {n q : ℕ} [NeZero q] :
    Function.Injective (encodeLWECt (n := n) (q := q)) :=
  fun _ _ h => (lwePairToCtEquiv n q).symm.injective (ModuleLWE.encodeSample_injective h)

/-- Shifting a scalar `LWECiphertext` corresponds on words to `RLWE.shiftWord q [m.val]`. -/
theorem shiftWord_encodeLWECt {n q : ℕ} [NeZero q] (m : ZMod q) (ct : LWECiphertext n q) :
    shiftWord q [m.val] (encodeLWECt ct) = encodeLWECt (shiftLWECt m ct) := by
  unfold encodeLWECt ModuleLWE.encodeSample shiftWord
  simp only [Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext rfl ?_)
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  have hidx0 : idx = 0 := by simpa using hidx
  subst hidx0
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.getElem?_cons_zero, Option.getD_some]
  change (ct.body.val + m.val) % q = (ct.body + m).val
  have hval : ((ct.body.val + m.val : ℕ) : ZMod q).val = (ct.body.val + m.val) % q :=
    ZMod.val_natCast q (ct.body.val + m.val)
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hval.symm

/-- Packaged TFHE evaluation keys `(bk, ksk)`: bootstrapping key `bk` and LWE key-switching key
`ksk`. -/
@[ext]
structure TFHEEvalKey (d n q ℓ ℓ_ks : ℕ) where
  /-- Bootstrapping key encrypting binary LWE secret bits as RGSW ciphertexts under RLWE `S`. -/
  bk : Fin n → RGSWCiphertext d q ℓ
  /-- Key-switching key encrypting RLWE secret coefficients under output LWE secret `s_in`. -/
  ksk : LWEKeySwitchKey d n q ℓ_ks

/-- Total number of `ZMod q` coefficients in a TFHE bootstrapping key
`Fin n → RGSWCiphertext d q ℓ`. -/
@[expose] def bkResidueCount (d n ℓ : ℕ) : ℕ := n * (2 * (ℓ * (2 * d)))

/-- Total number of `ZMod q` entries in a TFHE LWE key-switching key
`LWEKeySwitchKey d n q ℓ_ks`. -/
@[expose] def kskResidueCount (d n ℓ_ks : ℕ) : ℕ := d * (ℓ_ks * (n + 1))

/-- Total number of `ZMod q` residues across a `TFHEEvalKey d n q ℓ ℓ_ks`. -/
@[expose] def evalKeyResidueCount (d n ℓ ℓ_ks : ℕ) : ℕ :=
  bkResidueCount d n ℓ + kskResidueCount d n ℓ_ks

/-- Row-major coordinate index equivalence for TFHE bootstrapping keys. -/
@[expose] def bkIdxEquiv (d n ℓ : ℕ) :
    Fin n × Fin 2 × Fin ℓ × Fin 2 × Fin d ≃ Fin (bkResidueCount d n ℓ) :=
  ((Equiv.refl (Fin n)).prodCongr
    (((Equiv.refl (Fin 2)).prodCongr
      (((Equiv.refl (Fin ℓ)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans finProdFinEquiv

/-- Row-major coordinate index equivalence for TFHE LWE key-switching keys. -/
@[expose] def kskIdxEquiv (d n ℓ_ks : ℕ) :
    Fin d × Fin ℓ_ks × Fin (n + 1) ≃ Fin (kskResidueCount d n ℓ_ks) :=
  ((Equiv.refl (Fin d)).prodCongr
    (((Equiv.refl (Fin ℓ_ks)).prodCongr (Equiv.refl (Fin (n + 1)))).trans
      finProdFinEquiv)).trans finProdFinEquiv

/-- Flatten `Fin n → RGSWCiphertext d q ℓ` to `Fin (bkResidueCount d n ℓ) → ZMod q`. -/
@[expose] def bkVectorEquiv (d n q ℓ : ℕ) :
    (Fin n → RGSWCiphertext d q ℓ) ≃ (Fin (bkResidueCount d n ℓ) → ZMod q) where
  toFun bk t :=
    let ⟨i, s, j, mb, c⟩ := (bkIdxEquiv d n ℓ).symm t
    let rgsw := bk i
    let ct := if s = 0 then rgsw.maskPart j else rgsw.bodyPart j
    if mb = 0 then ct.mask.coeffs c else ct.body.coeffs c
  invFun f i :=
    { maskPart := fun j =>
        { mask := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 0, j, 0, c))
          body := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 0, j, 1, c)) }
      bodyPart := fun j =>
        { mask := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 1, j, 0, c))
          body := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 1, j, 1, c)) } }
  left_inv bk := by
    funext i
    rcases hbk : bk i with ⟨mp, bp⟩
    refine congrArg₂ RGSWCiphertext.mk (funext fun j => ?_) (funext fun j => ?_) <;>
      exact Ciphertext.ext (Negacyclic.ext (funext fun c => by simp [hbk]))
        (Negacyclic.ext (funext fun c => by simp [hbk]))
  right_inv f := by
    funext t
    rcases hp : (bkIdxEquiv d n ℓ).symm t with ⟨i, s, j, mb, c⟩
    have ht : t = bkIdxEquiv d n ℓ (i, s, j, mb, c) := by
      rw [← hp, Equiv.apply_symm_apply]
    subst ht
    fin_cases s <;> fin_cases mb <;> simp

/-- Flatten `LWEKeySwitchKey d n q ℓ_ks` to `Fin (kskResidueCount d n ℓ_ks) → ZMod q`. -/
@[expose] def kskVectorEquiv (d n q ℓ_ks : ℕ) :
    LWEKeySwitchKey d n q ℓ_ks ≃ (Fin (kskResidueCount d n ℓ_ks) → ZMod q) where
  toFun ksk t :=
    let ⟨j, r, k⟩ := (kskIdxEquiv d n ℓ_ks).symm t
    let ct := ksk.entries j r
    Fin.lastCases ct.body ct.mask k
  invFun f :=
    { entries := fun j r =>
        { mask := fun k => f (kskIdxEquiv d n ℓ_ks (j, r, k.castSucc))
          body := f (kskIdxEquiv d n ℓ_ks (j, r, Fin.last n)) } }
  left_inv ksk := by
    rcases ksk with ⟨entries⟩
    refine congrArg LWEKeySwitchKey.mk (funext fun j => funext fun r => ?_)
    rcases hct : entries j r with ⟨m, b⟩
    simp [hct]
  right_inv f := by
    funext t
    rcases hp : (kskIdxEquiv d n ℓ_ks).symm t with ⟨j, r, k⟩
    have ht : t = kskIdxEquiv d n ℓ_ks (j, r, k) := by
      rw [← hp, Equiv.apply_symm_apply]
    subst ht
    refine Fin.lastCases ?_ (fun _ => ?_) k <;> simp

/-- Equivalence between `TFHEEvalKey d n q ℓ ℓ_ks` and flat `ZMod q` residue vectors
`(bk, ksk)` of sizes `bkResidueCount d n ℓ` and `kskResidueCount d n ℓ_ks`. -/
@[expose] def evalKeyEquiv (d n q ℓ ℓ_ks : ℕ) :
    TFHEEvalKey d n q ℓ ℓ_ks ≃
      (Fin (bkResidueCount d n ℓ) → ZMod q) × (Fin (kskResidueCount d n ℓ_ks) → ZMod q) where
  toFun ek := (bkVectorEquiv d n q ℓ ek.bk, kskVectorEquiv d n q ℓ_ks ek.ksk)
  invFun p := ⟨(bkVectorEquiv d n q ℓ).symm p.1, (kskVectorEquiv d n q ℓ_ks).symm p.2⟩
  left_inv ek := by cases ek; simp
  right_inv p := by cases p; simp

/-- Canonical flat residue list of a TFHE bootstrapping key `Fin n → RGSWCiphertext d q ℓ`
in row-major `bkIdxEquiv` order `((i, side), digit, polyPart, coeff)` with each `ZMod q`
residue converted to a natural via `ZMod.val`. -/
abbrev encBkResidues {d n q ℓ : ℕ} (bk : Fin n → RGSWCiphertext d q ℓ) : List ℕ :=
  List.ofFn fun idx : Fin (bkResidueCount d n ℓ) => (bkVectorEquiv d n q ℓ bk idx).val

/-- Canonical flat residue list of a TFHE LWE key-switching key `LWEKeySwitchKey d n q ℓ_ks`
in row-major `kskIdxEquiv` order `((j, digit), entry)` (`Fin.castSucc` for mask entries,
`Fin.last n` for body) with each `ZMod q` residue converted to a natural via `ZMod.val`. -/
abbrev encKskResidues {d n q ℓ_ks : ℕ} (ksk : LWEKeySwitchKey d n q ℓ_ks) : List ℕ :=
  List.ofFn fun idx : Fin (kskResidueCount d n ℓ_ks) => (kskVectorEquiv d n q ℓ_ks ksk idx).val

/-- Paired residue lists `(encBkResidues ek.bk, encKskResidues ek.ksk)` of a TFHE evaluation key,
before `encProd (encList encNat) (encList encNat)` framing. -/
abbrev encTFHEEvalKeyResidues (d n q ℓ ℓ_ks : ℕ) (ek : TFHEEvalKey d n q ℓ ℓ_ks) :
    List ℕ × List ℕ :=
  (encBkResidues ek.bk, encKskResidues ek.ksk)

/-- Canonical self-delimiting bitstring encoding of `TFHEEvalKey d n q ℓ ℓ_ks`: encodes the pair
`(encBkResidues ek.bk, encKskResidues ek.ksk)` with `encProd (encList encNat) (encList encNat)`. -/
@[expose] def encodeTFHEEvalKey {d n q ℓ ℓ_ks : ℕ} (ek : TFHEEvalKey d n q ℓ ℓ_ks) : List Bool :=
  encProd (encList encNat) (encList encNat) (encTFHEEvalKeyResidues d n q ℓ ℓ_ks ek)

/-- Joint bitstring encoding of a TFHE evaluation key paired with an already-encoded ciphertext
word: `encProd encBits encBits (encodeTFHEEvalKey ek, ctWord)`. -/
abbrev encodeEvalAndWord {d n q ℓ ℓ_ks : ℕ} (ek : TFHEEvalKey d n q ℓ ℓ_ks)
    (ctWord : List Bool) : List Bool :=
  encProd encBits encBits (encodeTFHEEvalKey ek, ctWord)

/-- `encodeTFHEEvalKey` is injective for `[NeZero q]`. -/
theorem encodeTFHEEvalKey_injective {d n q ℓ ℓ_ks : ℕ} [NeZero q] :
    Function.Injective (encodeTFHEEvalKey (d := d) (n := n) (q := q) (ℓ := ℓ) (ℓ_ks := ℓ_ks)) := by
  intro ek₁ ek₂ h
  unfold encodeTFHEEvalKey encTFHEEvalKeyResidues at h
  rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  apply (evalKeyEquiv d n q ℓ ℓ_ks).injective
  ext i
  · exact ZMod.val_injective q (congrFun (List.ofFn_injective h.1) i)
  · exact ZMod.val_injective q (congrFun (List.ofFn_injective h.2) i)

/-- Bootstrapping-key sampling distribution under RLWE secret `S` and binary LWE secret `s_in`,
drawing uniform masks `(a₀, a₁)` and RGSW error `(e₀, e₁)` from `bkErrLaw`. -/
@[expose] noncomputable def bkLaw {d q ℓ n : ℕ} [NeZero q] (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))) :
    PMF (Fin n → RGSWCiphertext d q ℓ) := do
  let a₀ ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let a₁ ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let err ← bkErrLaw
  pure fun i =>
    rgswEncrypt b_g S (if s_in i then 1 else 0) (a₀ i) (a₁ i) (err.1 i) (err.2 i)

/-- LWE key-switching-key sampling distribution encrypting `S.coeffs` under `s_out`, drawing
uniform masks `a` and scalar errors from `kskErrLaw`. -/
@[expose] noncomputable def lweKskLaw {d n q ℓ_ks : ℕ} [NeZero q] (b_ks : ℕ)
    (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    PMF (LWEKeySwitchKey d n q ℓ_ks) := do
  let a ← PMF.uniformOfFintype (Fin d → Fin ℓ_ks → Fin n → ZMod q)
  let e ← kskErrLaw
  pure { entries := fun j r =>
    lweEncrypt s_out (a j r) (2 ^ (r.val * b_ks) * S_in j + (e j r : ZMod q)) }

/-- Joint TFHE evaluation-key sampling distribution given fixed `(s_in, S)`. -/
@[expose] noncomputable def tfheEvalKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q] (b_g b_ks : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    PMF (TFHEEvalKey d n q ℓ ℓ_ks) := do
  let bk ← bkLaw b_g S s_in bkErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  pure ⟨bk, ksk⟩

/-- Exact uniform distribution over `TFHEEvalKey d n q ℓ ℓ_ks`, realized via independent uniform
`bk` and `ksk` residue vectors. -/
@[expose] noncomputable def uniformTFHEEvalKeyLaw (d n q ℓ ℓ_ks : ℕ) [NeZero q] :
    PMF (TFHEEvalKey d n q ℓ ℓ_ks) :=
  (PMF.uniformOfFintype
    ((Fin (bkResidueCount d n ℓ) → ZMod q) × (Fin (kskResidueCount d n ℓ_ks) → ZMod q))).map
      (evalKeyEquiv d n q ℓ ℓ_ks).symm

/-- Finite-precision PPT simulator for `uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks` mapped through
`encodeTFHEEvalKey`, sampling each `ZMod q` residue with `(q.size + prec)` fair bits via
`ProbComp.sampleModNat`. -/
@[expose] noncomputable def sampleApproxEvalKeyWord (q prec d n ℓ ℓ_ks : ℕ) :
    ProbComp (List Bool) := do
  let bkRes ← OracleComp.replicate (bkResidueCount d n ℓ)
    (ProbComp.sampleModNat (q.size + prec) q)
  let kskRes ← OracleComp.replicate (kskResidueCount d n ℓ_ks)
    (ProbComp.sampleModNat (q.size + prec) q)
  pure (encProd (encList encNat) (encList encNat) (bkRes, kskRes))

/-- `sampleApproxEvalKeyWord` is uniformly strict PPT whenever `(q, prec, d, n, ℓ, ℓ_ks)` are
efficiently computable in the parameter `κ` (`q` in binary, dimensions and `prec` in unary). -/
theorem isPPTOn_sampleApproxEvalKeyWord {q prec d n ℓ ℓ_ks : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary) :
    IsPPTOn encUnary encBits (fun κ =>
      sampleApproxEvalKeyWord (q κ) (prec κ) (d κ) (n κ) (ℓ κ) (ℓ_ks κ)) := by
  have hwidth : ComputableInPolyTime (fun κ => (q κ).size + prec κ) encUnary encUnary := by
    have hqsize : ComputableInPolyTime (fun κ => (q κ).size) encUnary encUnary := by
      simpa only [Function.comp_def, Encoding.encNat_apply, Nat.size_eq_bits_len] using
        ComputableInPolyTime.length_bits.comp hq.encoding_comp
    exact ComputableInPolyTime.unary_add.comp (hqsize.prod hprec)
  have hmod : IsPPTOn encUnary encNat (fun κ =>
      ProbComp.sampleModNat ((q κ).size + prec κ) (q κ)) :=
    isPPTOn_sampleModNat hwidth hq
  have hbkCount : ComputableInPolyTime (fun κ => bkResidueCount (d κ) (n κ) (ℓ κ))
      encUnary encUnary := by
    unfold bkResidueCount
    polytime
  have hkskCount : ComputableInPolyTime (fun κ => kskResidueCount (d κ) (n κ) (ℓ_ks κ))
      encUnary encUnary := by
    unfold kskResidueCount
    polytime
  have hbk := hmod.replicate hbkCount
  have hkskRaw : IsPPTOn (encProd encUnary (encList encNat)) (encList encNat)
      (fun p => OracleComp.replicate (kskResidueCount (d p.1) (n p.1) (ℓ_ks p.1))
        (ProbComp.sampleModNat ((q p.1).size + prec p.1) (q p.1))) :=
    IsPPTOn.preprocess (hmod.replicate hkskCount) (prepare := (Prod.fst : ℕ × List ℕ → ℕ))
      (by polytime)
  have hpair : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        encProd (encList encNat) (encList encNat) (p.1.2, p.2))
      (encProd (encProd encUnary (encList encNat)) (encList encNat)) encBits := by
    polytime
  exact hbk.bind_pair (hkskRaw.map_pair hpair)

private theorem closeTo_eval_replicate_sampleModNat (q prec k : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => List.ofFn fun i => (v i).val)
      (ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat (q.size + prec) q)))
      ((k : ℕ) * ((1 : ENNReal) / 2 ^ prec)) := by
  have hcoord : CloseTo
      ((PMF.uniformOfFintype (ZMod q)).map ZMod.val)
      (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q))
      ((1 : ENNReal) / 2 ^ prec) := by
    have hcast :
        (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map
          (fun r : ℕ => (r : ZMod q).val) =
          ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q) := by
      rw [← ProbComp.eval_map]
      congr 1
      simp only [ProbComp.sampleModNat, Functor.map_map, ZMod.val_natCast, Nat.mod_mod]
    simpa only [PMF.map_comp, Function.comp_def, hcast] using
      (closeTo_uniform_sampleModNat_residue q prec).map ZMod.val
  have h1 : CloseTo
      (PMF.piFin fun _ : Fin k => (PMF.uniformOfFintype (ZMod q)).map ZMod.val)
      (PMF.piFin fun _ : Fin k => ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q))
      ((k : ℕ) * ((1 : ENNReal) / 2 ^ prec)) :=
    CloseTo.piFin fun _ => hcoord
  have hunif :
      (PMF.piFin fun _ : Fin k => (PMF.uniformOfFintype (ZMod q)).map ZMod.val) =
        (PMF.uniformOfFintype (Fin k → ZMod q)).map fun v i => (v i).val := by
    rw [← ProbComp.eval_uniform (ZMod q)]
    simp_rw [← ProbComp.eval_map]
    rw [← ProbComp.eval_pi_eq_piFin, ProbComp.eval_pi_map,
      ProbComp.eval_pi_uniform (m := k) (α := fun _ => ZMod q)]
  rw [hunif, ← ProbComp.eval_pi_eq_piFin, ← OracleComp.replicateFin_eq_pi] at h1
  simpa only [PMF.map_comp, Function.comp_def, ← ProbComp.eval_map,
    OracleComp.map_ofFn_replicateFin] using h1.map (List.ofFn : (Fin k → ℕ) → List ℕ)

/-- Statistical distance between `encodeTFHEEvalKey` under `uniformTFHEEvalKeyLaw` and its
finite-precision `ProbComp.sampleModNat` simulator is at most `evalKeyResidueCount * 2^(-prec)`. -/
theorem closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord (d n q ℓ ℓ_ks prec : ℕ) [NeZero q] :
    CloseTo
      ((uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey)
      (ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks))
      ((evalKeyResidueCount d n ℓ ℓ_ks : ℕ) * ((1 : ENNReal) / 2 ^ prec)) := by
  have hunif :
      (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey =
        ((PMF.uniformOfFintype (Fin (bkResidueCount d n ℓ) → ZMod q)).map
            fun v => List.ofFn fun i => (v i).val).bind fun bkRes =>
          ((PMF.uniformOfFintype (Fin (kskResidueCount d n ℓ_ks) → ZMod q)).map
              fun w => List.ofFn fun j => (w j).val).map fun kskRes =>
            encProd (encList encNat) (encList encNat) (bkRes, kskRes) := by
    unfold uniformTFHEEvalKeyLaw encodeTFHEEvalKey encTFHEEvalKeyResidues evalKeyEquiv
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_comp]
    simp only [pmf_norm, Function.comp_def, encBkResidues, encKskResidues,
      Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  have happrox :
      ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks) =
        (ProbComp.eval (OracleComp.replicate (bkResidueCount d n ℓ)
            (ProbComp.sampleModNat (q.size + prec) q))).bind fun bkRes =>
          (ProbComp.eval (OracleComp.replicate (kskResidueCount d n ℓ_ks)
              (ProbComp.sampleModNat (q.size + prec) q))).map fun kskRes =>
            encProd (encList encNat) (encList encNat) (bkRes, kskRes) := by
    simp only [sampleApproxEvalKeyWord, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    rfl
  rw [hunif, happrox]
  have hbk := closeTo_eval_replicate_sampleModNat q prec (bkResidueCount d n ℓ)
  have hksk := closeTo_eval_replicate_sampleModNat q prec (kskResidueCount d n ℓ_ks)
  refine (hbk.bind fun bkRes _ => hksk.map fun kskRes =>
    encProd (encList encNat) (encList encNat) (bkRes, kskRes)).mono ?_
  simp only [evalKeyResidueCount, Nat.cast_add, add_mul, le_rfl]

/-- Finite-control admissibility for word-level `ModuleLWE` distinguishers at security parameter `κ`
under `ControlProfile` `B` (`WithinDistinguisherControl`), indexed by `(m, d, n, q)`. -/
abbrev WithinModuleLWEControl (_m _d _n _q : ℕ → ℕ)
    (κ : ℕ) (B : ControlTime.ControlProfile) (W : Distinguisher) : Prop :=
  WithinDistinguisherControl κ B W

/-- Recover asymptotic `DecisionModuleLWEWith` from negligible finite-control
`WithinModuleLWEControl` advantage bounds. -/
theorem moduleLWE_of_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (ModuleLWE.realEnsemble m d n q secret error κ) (W κ))
      (fun W κ => distinguishingGame (ModuleLWE.uniformEnsemble m d n q κ) (W κ))
      (WithinModuleLWEControl m d n q) ε)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => ε κ B) :
    DecisionModuleLWEWith m d n q secret error :=
  (decisionModuleLWEWith_iff_encoded m d n q secret error).mpr
    (indistinguishable_of_controlWithin hconc hneg)

/-! ### Section 2: Noise-Margin / Bootstrapping `< 1` Regimes and `= 1` Boundary Breaks -/

/-- Decidability margin predicate guaranteeing deterministic `ZMod.modulusSwitch p` decoding after
TFHE bootstrapping under bounded `RGSW` and `LWEKeySwitchKey` error
(`2 * p * B + 2 * (p - 1) * (q % p) < q`). -/
@[expose] def pbsNoiseMarginOK (n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q : ℕ) : Prop :=
  2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q

/-- Scaled-phase bootstrapping decoding correctness: combines `pbs_correct_of_scaled` with
`ZMod.modulusSwitch` rounding whenever `pbsNoiseMarginOK` holds. -/
theorem pbs_decode_correct_of_scaled {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (e_in : ℤ)
    (hph : ct_in.phase (binarySecret q s_in) = ↑(↑m.val * ↑(q / (2 * d)) + e_in))
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d)) / ↑q +
        (1 + ↑(BitString.weight s_in)) / 2 →
      f (m + ↑δ) = f m)
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q) :
    ZMod.modulusSwitch p ((pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in)) = outMsg ∧
      ∃ e_out : ℤ,
        (pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) = f m + ↑e_out ∧
        |e_out| ≤ ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) := by
  have hsc := pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in bk e₀ e₁
    hbk he₀ he₁ ksk e_ksk hksk heksk f hf ct_in m e_in hph htol
  have hdec := pbs_decode_correct b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in bk e₀ e₁
    hbk he₀ he₁ ksk e_ksk hksk heksk f hf ct_in m
    (↑m.val * ↑(q / (2 * d)) + e_in)
    (2 * ↑d / ↑q * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d)) / ↑q)
    outMsg hph ?_ ?_ hfout hmargin
  · exact ⟨hdec, hsc⟩
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hq_div : (q : ℚ) = 2 * d * ↑(q / (2 * d)) + ↑(q % (2 * d)) := by
      exact_mod_cast (Nat.div_add_mod q (2 * d)).symm
    have hmul : (2 * d : ℚ) * ((↑m.val * ↑(q / (2 * d)) + e_in : ℤ) : ℚ) - ↑m.val * ↑q =
        2 * ↑d * ↑e_in - ↑m.val * ↑(q % (2 * d)) := by
      have hsub : (2 * d : ℚ) * ((↑m.val * ↑(q / (2 * d)) + e_in : ℤ) : ℚ) =
          2 * d * (↑m.val * ↑(q / (2 * d)) + ↑e_in) := by
        push_cast; rfl
      rw [hsub]
      linear_combination -(m.val : ℚ) * hq_div
    have hq_abs : |(q : ℚ)| = q := abs_of_pos (Nat.cast_pos.mpr (NeZero.pos q))
    have h_abs1 : |2 * (d : ℚ) * e_in| = 2 * d * |(e_in : ℚ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have h_abs2 : |(m.val : ℚ) * ↑(q % (2 * d))| = m.val * ↑(q % (2 * d)) :=
      abs_of_nonneg (by positivity)
    calc
      |2 * ↑d / ↑q * ((↑m.val * ↑(q / (2 * d)) + e_in : ℤ) : ℚ) - ↑m.val|
          = |(2 * ↑d * ((↑m.val * ↑(q / (2 * d)) + e_in : ℤ) : ℚ) - ↑m.val * ↑q) / ↑q| := by
            congr 1; field_simp [hq0]
      _ = |(2 * ↑d * ↑e_in - ↑m.val * ↑(q % (2 * d))) / ↑q| := by rw [hmul]
      _ = |2 * ↑d * ↑e_in - ↑m.val * ↑(q % (2 * d))| / (q : ℚ) := by rw [abs_div, hq_abs]
      _ ≤ (|2 * ↑d * ↑e_in| + |↑m.val * ↑(q % (2 * d))|) / (q : ℚ) := by
            gcongr; exact abs_sub _ _
      _ = (2 * ↑d * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d))) / (q : ℚ) := by
            rw [h_abs1, h_abs2]
      _ = 2 * ↑d / ↑q * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d)) / ↑q := by ring
  · intro δ hδ
    apply htol δ
    exact hδ.trans_eq (by ring)

/-- Apply `t` sequential TFHE programmable bootstrapping steps driven by lookup tables `funs`. -/
@[expose] def pbsIter {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (funs : ℕ → ZMod (2 * d) → ZMod q) : ℕ → LWECiphertext n q → LWECiphertext n q
  | 0, ct => ct
  | t + 1, ct => pbs b_g b_ks bk ksk (funs t) (pbsIter b_g b_ks bk ksk funs t ct)

/-- Depth-independent refresh invariant for iterated TFHE bootstrapping: if every intermediate
lookup table outputs a scaled `ZMod (2 * d)` plaintext within the `max B_init pbsNoiseBound` drift
window, then after `t ≥ 1` steps the phase noise remains bounded by `pbsNoiseBound` (independent
of `t`). -/
theorem pbs_iter_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks B_init : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (funs : ℕ → ZMod (2 * d) → ZMod q) (msgs : ℕ → ZMod (2 * d))
    (hf_lut : ∀ r, IsNegacyclicLUT d q (funs r))
    (hf_next : ∀ r, funs r (msgs r) = (↑(↑(msgs (r + 1)).val * ↑(q / (2 * d)) : ℤ) : ZMod q))
    (htol : ∀ r (e_cur : ℤ),
      |e_cur| ≤ max (B_init : ℤ) ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) →
      ∀ δ : ℤ,
        |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(e_cur : ℚ)| + ↑(msgs r).val * ↑(q % (2 * d)) / ↑q +
          (1 + ↑(BitString.weight s_in)) / 2 →
        funs r (msgs r + ↑δ) = funs r (msgs r))
    (ct₀ : LWECiphertext n q) (e₀_in : ℤ)
    (hph₀ : ct₀.phase (binarySecret q s_in) = ↑(↑(msgs 0).val * ↑(q / (2 * d)) + e₀_in))
    (he₀_bd : |e₀_in| ≤ B_init) (t : ℕ) :
    ∃ e_t : ℤ,
      (pbsIter b_g b_ks bk ksk funs t ct₀).phase (binarySecret q s_in) =
        ↑(↑(msgs t).val * ↑(q / (2 * d)) + e_t) ∧
      |e_t| ≤ max (B_init : ℤ) ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) ∧
      (0 < t → |e_t| ≤ ↑(pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) := by
  induction t with
  | zero =>
    exact ⟨e₀_in, hph₀, le_trans he₀_bd (le_max_left _ _), fun h => (Nat.lt_irrefl 0 h).elim⟩
  | succ r ih =>
    obtain ⟨e_r, hph_r, hbd_r, _⟩ := ih
    obtain ⟨e_next, hph_next, hbd_next⟩ := pbs_correct_of_scaled b_g b_ks B_rgsw B_lweks
      hq_bg hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk (funs r) (hf_lut r)
      (pbsIter b_g b_ks bk ksk funs r ct₀) (msgs r) e_r hph_r (htol r e_r hbd_r)
    refine ⟨e_next, ?_, hbd_next.trans (le_max_right _ _), fun _ => hbd_next⟩
    simpa only [pbsIter, hf_next r, Int.cast_add] using hph_next

/-- Probabilistic TFHE bootstrapping decoding-error game: samples secret keys `(s_in, S)`,
uniform masks, and noisy `(ct_in, bk, ksk)`, runs `pbs`, and checks whether `modulusSwitch p`
fails to decode `outMsg`. -/
@[expose] noncomputable def pbsDecodeErrorGame {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let a_bk₀ ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let a_bk₁ ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let bkErr ← bkErrLaw
  let a_ksk ← PMF.uniformOfFintype (Fin d → Fin ℓ_ks → Fin n → ZMod q)
  let e_ksk ← kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)
  let bk : Fin n → RGSWCiphertext d q ℓ := fun i =>
    rgswEncrypt b_g S (if s_in i then 1 else 0) (a_bk₀ i) (a_bk₁ i) (bkErr.1 i) (bkErr.2 i)
  let ksk : LWEKeySwitchKey d n q ℓ_ks :=
    { entries := fun j r =>
        lweEncrypt (binarySecret q s_in) (a_ksk j r)
          (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
  let ct_out := pbs b_g b_ks bk ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

private theorem pbsDecodeError_bad_eq_false {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d) (a_in : Fin n → ZMod q)
    (e_in : ℤ) (he_in : |e_in| ≤ B_in)
    (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (bkErr : (Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))
    (hbkErr : ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (a_ksk : Fin d → Fin ℓ_ks → Fin n → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    ZMod.modulusSwitch p
      ((pbs b_g b_ks
          (fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a_bk₀ i) (a_bk₁ i)
            (bkErr.1 i) (bkErr.2 i))
          { entries := fun j r =>
              lweEncrypt (binarySecret q s_in) (a_ksk j r)
                (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
          f (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).phase
        (binarySecret q s_in)) = outMsg := by
  have hwt : BitString.weight s_in ≤ n := by
    simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => s_in i = true)
  refine (pbs_decode_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in _ _ _
    (fun i => isRGSW_rgswEncrypt b_g S _ (a_bk₀ i) (a_bk₁ i) (bkErr.1 i) (bkErr.2 i))
    (fun k j i => (hbkErr k j i).1) (fun k j i => (hbkErr k j i).2) _ e_ksk
    (fun j r => phase_lweEncrypt _ _ _) heksk f hf _ m e_in
    (phase_lweEncrypt _ _ _) (fun δ hδ => htol δ ?_) outMsg hfout hmargin).1
  have h1 : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast he_in
  have h2 : (BitString.weight s_in : ℚ) ≤ n := by exact_mod_cast hwt
  exact hδ.trans (by gcongr)

/-- Union-bound upper bound on `pbsDecodeErrorGame`: decoding failure probability is at most
`δ_in + δ_bk + δ_ksk` whenever `inErrLaw`, `bkErrLaw`, and `kskErrLaw` tail events have
probabilities at most `δ_in`, `δ_bk`, and `δ_ksk`. -/
theorem succProbability_pbsDecodeErrorGame_le {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_bk δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).succProbability ≤ δ_in + δ_bk + δ_ksk := by
  have houter :
      (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
        outMsg).toOuterMeasure {true} ≤ (δ_in : ENNReal) + δ_bk + δ_ksk := by
    unfold pbsDecodeErrorGame
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ ∅ {true} ((δ_in : ENNReal) + δ_bk + δ_ksk)
      fun s_in _ _ => ?_).trans (by simp)
    refine (PMF.toOuterMeasure_bind_le_add sRLWELaw _ ∅ {true} ((δ_in : ENNReal) + δ_bk + δ_ksk)
      fun S _ _ => ?_).trans (by simp)
    refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} ((δ_in : ENNReal) + δ_bk + δ_ksk)
      fun a_in _ _ => ?_).trans (by simp)
    refine (PMF.toOuterMeasure_bind_le_add inErrLaw _ {e | ¬ |e| ≤ (B_in : ℤ)} {true}
      ((δ_bk : ENNReal) + δ_ksk) fun e_in _ he_in => ?_).trans ?_
    · have he_in' : |e_in| ≤ B_in := not_not.mp he_in
      refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} ((δ_bk : ENNReal) + δ_ksk)
        fun a_bk₀ _ _ => ?_).trans (by simp)
      refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} ((δ_bk : ENNReal) + δ_ksk)
        fun a_bk₁ _ _ => ?_).trans (by simp)
      refine (PMF.toOuterMeasure_bind_le_add bkErrLaw _ _ {true} (δ_ksk : ENNReal)
        fun bkErr _ hbkErr => ?_).trans (add_le_add hbk le_rfl)
      have hbkErr' := not_not.mp hbkErr
      refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} (δ_ksk : ENNReal)
        fun a_ksk _ _ => ?_).trans (by simp)
      refine (PMF.toOuterMeasure_bind_le_add kskErrLaw _ _ {true} 0 fun e_ksk _ he_ksk =>
        ?_).trans (by simpa only [add_zero] using hksk)
      have he_ksk' := not_not.mp he_ksk
      have hdec := pbsDecodeError_bad_eq_false b_g b_ks B_in B_rgsw B_lweks hq_bg hq_ks f hf m
        outMsg hfout hmargin htol s_in S a_in e_in he_in' a_bk₀ a_bk₁ bkErr hbkErr' a_ksk
        e_ksk he_ksk'
      dsimp only
      rw [hdec]
      simp
    · exact (add_le_add hin le_rfl).trans_eq (add_assoc _ _ _).symm
  have hmem :
      (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
        outMsg) true ≤ ((δ_in + δ_bk + δ_ksk : ℝ≥0) : ENNReal) := by
    simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_add] using houter
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hmem).trans_eq (ENNReal.toNNReal_coe _)

/-- Strict `< 1` regime criterion for `pbsDecodeErrorGame`. -/
theorem succProbability_pbsDecodeErrorGame_lt_one {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    {δ_in δ_bk δ_ksk : ℝ≥0}
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hlt : δ_in + δ_bk + δ_ksk < 1) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).succProbability < 1 :=
  (succProbability_pbsDecodeErrorGame_le b_g b_ks B_in B_rgsw B_lweks sInLaw sRLWELaw inErrLaw
    bkErrLaw kskErrLaw hq_bg hq_ks f hf m outMsg hfout hmargin htol δ_in δ_bk δ_ksk hin hbk
    hksk).trans_lt hlt

/-- Exact boundary sharpness of the strict inequality `2 * p * B + 2 * (p - 1) * (q % p) < q`:
at `q = 2 * p * B` (`q % p = 0`), a zero-plaintext noise sample of magnitude `B` rounds to
`1 ≠ 0` under `ZMod.modulusSwitch p`. -/
theorem modulusSwitch_halfStep_ne_zero {p B : ℕ} (hp : 1 < p) (hB : 0 < B) :
    ZMod.modulusSwitch p ((B : ℤ) : ZMod (2 * p * B)) ≠ 0 := by
  let q := 2 * p * B
  have hq_pos : 0 < q := by positivity
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero p := ⟨by omega⟩
  have hle : B ≤ q / 2 := by
    change B ≤ (2 * p * B) / 2
    rw [Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    exact Nat.le_mul_of_pos_left B (by omega)
  have hval : ((B : ℕ) : ZMod q).valMinAbs = B :=
    (ZMod.valMinAbs_natCast_eq_self (n := q) (a := B)).mpr hle
  have hdiv : round ((p : ℚ) / q * (((B : ℤ) : ZMod q).valMinAbs : ℤ)) = 1 := by
    rw [show ((B : ℤ) : ZMod q) = ((B : ℕ) : ZMod q) from by simp, hval,
      ZMod.round_scale_eq_div hq_pos]
    have hnum : 2 * (p : ℤ) * B + q = 2 * q := by dsimp only [q]; push_cast; ring
    rw [hnum, Int.ediv_self (by positivity)]
  change ((round ((p : ℚ) / q * (((B : ℤ) : ZMod q).valMinAbs : ℤ)) : ℤ) : ZMod p) ≠ 0
  rw [hdiv]
  simp [ZMod.one_eq_zero_iff, hp.ne']

private theorem halfModulus_lwe_phase {d q n : ℕ} [NeZero d] (hdq : 2 * d ∣ q)
    (m : ZMod (2 * d)) (a : Fin n → ZMod q) (s_in : Fin n → Bool) :
    (lweEncrypt (binarySecret q s_in) a ↑(↑m.val * ↑(q / (2 * d)) + ((q / 2 : ℕ) : ℤ))).phase
      (binarySecret q s_in) = ↑(↑(m + d).val * ↑(q / (2 * d)) + (0 : ℤ)) := by
  rw [phase_lweEncrypt]
  obtain ⟨k, hk⟩ := hdq
  have hq2 : q / 2 = d * k := by rw [hk, mul_assoc]; simp
  have hqd : q / (2 * d) = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by have := NeZero.pos d; omega)]
  have hmd : (m + (d : ZMod (2 * d))).val = (m.val + d) % (2 * d) := by
    simp [ZMod.val_add, ZMod.val_natCast]
  have hmod : (↑(((m.val + d) % (2 * d)) * k) : ZMod q) = ↑((m.val + d) * k) := by
    have hdiv := Nat.div_add_mod (m.val + d) (2 * d)
    calc
      (↑(((m.val + d) % (2 * d)) * k) : ZMod q)
          = ↑(((m.val + d) % (2 * d)) * k) + ((q : ℕ) : ZMod q) * ↑((m.val + d) / (2 * d)) := by
            simp
      _ = ↑((2 * d * ((m.val + d) / (2 * d)) + (m.val + d) % (2 * d)) * k) := by
            push_cast [hk]; ring
      _ = ↑((m.val + d) * k) := by rw [hdiv]
  simp only [hqd, hq2, hmd, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hsum : ((m.val : ZMod q) * k + ↑(d * k)) = ↑((m.val + d) * k) := by
    push_cast; ring
  rw [hsum, ← hmod]
  push_cast
  rfl

private theorem neg_mul_div_zmod {d q p : ℕ} [NeZero p] (hpq : p ∣ q)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q)) :
    f (m + d) = (↑(↑(-outMsg).val * ↑(q / p) : ℤ) : ZMod q) := by
  rw [hf m, hfout]
  obtain ⟨t, ht⟩ := hpq
  have hqt : q / p = t := by rw [ht, Nat.mul_div_cancel_left _ (NeZero.pos p)]
  have hzero : ((((-outMsg).val + outMsg.val : ℕ) : ℤ) : ZMod p) = 0 := by simp
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  have hadd : (↑((-outMsg).val * t : ℤ) : ZMod q) + ↑((outMsg.val * t : ℤ)) = 0 := by
    have hmul : ((((-outMsg).val : ℤ) * t) + ((outMsg.val : ℤ) * t)) = ((p * t : ℕ) : ℤ) * u := by
      calc
        (((-outMsg).val : ℤ) * t) + ((outMsg.val : ℤ) * t)
            = ((((-outMsg).val + outMsg.val : ℕ) : ℤ)) * t := by push_cast; ring
        _ = (↑p * u) * t := by rw [hu]
        _ = ((p * t : ℕ) : ℤ) * u := by push_cast; ring
    rw [← Int.cast_add, hmul, Int.cast_mul, Int.cast_natCast, ← ht]
    simp
  rw [hqt]
  exact (eq_neg_of_add_eq_zero_left hadd).symm

private theorem halfModulus_pbs_eq_true {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ) (hdq : 2 * d ∣ q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 → f (m + ↑δ) = f m)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d) (a_in : Fin n → ZMod q)
    (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (bkErr : (Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))
    (hbkErr : ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (a_ksk : Fin d → Fin ℓ_ks → Fin n → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    decide (ZMod.modulusSwitch p
      ((pbs b_g b_ks
        (fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a_bk₀ i) (a_bk₁ i)
          (bkErr.1 i) (bkErr.2 i))
        { entries := fun j r =>
            lweEncrypt (binarySecret q s_in) (a_ksk j r)
              (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
        f (lweEncrypt (binarySecret q s_in) a_in
          ↑(↑m.val * ↑(q / (2 * d)) + ((q / 2 : ℕ) : ℤ)))).phase
        (binarySecret q s_in)) ≠ outMsg) = true := by
  have hwt : BitString.weight s_in ≤ n := by
    simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => s_in i = true)
  have htol' : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * |(0 : ℚ)| + ↑(m + (d : ZMod (2 * d))).val * ↑(q % (2 * d)) / ↑q +
        (1 + ↑(BitString.weight s_in)) / 2 →
      f ((m + d) + ↑δ) = f (m + d) := by
    intro δ hδ
    have hqmod : q % (2 * d) = 0 := Nat.mod_eq_zero_of_dvd hdq
    rw [hqmod, Nat.cast_zero, mul_zero, zero_div, add_zero, abs_zero, mul_zero, zero_add] at hδ
    have hδ' : |(δ : ℚ)| ≤ ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 := by
      rw [hqmod, Nat.cast_zero, mul_zero, zero_div, zero_add]
      have hwtQ : (BitString.weight s_in : ℚ) ≤ n := by exact_mod_cast hwt
      exact hδ.trans (by gcongr)
    have hadd : (m + (d : ZMod (2 * d))) + (δ : ZMod (2 * d)) = (m + δ) + d := by ring
    rw [hadd, hf, hf, htol δ hδ']
  have hdec := (pbs_decode_correct_of_scaled b_g b_ks B_rgsw B_lweks hq_bg hq_ks S s_in _ _ _
    (fun i => isRGSW_rgswEncrypt b_g S _ (a_bk₀ i) (a_bk₁ i) (bkErr.1 i) (bkErr.2 i))
    (fun k j i => (hbkErr k j i).1) (fun k j i => (hbkErr k j i).2)
    { entries := fun j r =>
        lweEncrypt (binarySecret q s_in) (a_ksk j r)
          (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
    e_ksk (fun j r => phase_lweEncrypt _ _ _) heksk f hf _ (m + d) 0
    (halfModulus_lwe_phase hdq m a_in s_in) htol' (-outMsg)
    (neg_mul_div_zmod hpq f hf m outMsg hfout) hmargin).1
  rw [hdec]
  exact decide_eq_true hne.symm

/-- Exact `= 1` bootstrapping input-overflow break: when `2 * d ∣ q`, `p ∣ q`, `outMsg ≠ -outMsg`,
and `inErrLaw` injects the half-modulus shift `q / 2`, `pbsDecodeErrorGame` outputs failure
with probability `1` for every mask and key in support. -/
theorem succProbability_pbsDecodeErrorGame_halfModulus_eq_one {d q ℓ ℓ_ks n p : ℕ} [NeZero d]
    [NeZero q] [NeZero p] (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hbk_supp : ∀ bkErr ∈ bkErrLaw.support,
      ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ e_ksk ∈ kskErrLaw.support, ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 → f (m + ↑δ) = f m) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
      kskErrLaw f m outMsg).succProbability = 1 := by
  have hfail :
      pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw
        kskErrLaw f m outMsg = PMF.pure true := by
    unfold pbsDecodeErrorGame
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s_in _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun S _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_in _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_bk₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_bk₁ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun bkErr hbkM =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a_ksk _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e_ksk hkskM => ?_
    rw [PMF.support_pure] at he
    obtain rfl := Set.mem_singleton_iff.mp he
    exact congrArg PMF.pure (halfModulus_pbs_eq_true b_g b_ks B_rgsw B_lweks hdq hpq hq_bg hq_ks
      f hf m outMsg hfout hne hmargin htol s_in S a_in a_bk₀ a_bk₁ bkErr (hbk_supp bkErr hbkM)
      a_ksk e_ksk (hksk_supp e_ksk hkskM))
  rw [hfail]
  simp [Game.succProbability]

/-- No `Game.SuccWithin` bound strictly below `1` can hold for `pbsDecodeErrorGame` under a
half-modulus input shift `q / 2` with `2 * d ∣ q`, `p ∣ q`, and `outMsg ≠ -outMsg`. -/
theorem not_pbsDecodeError_succWithin_of_halfModulus {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hpq : p ∣ q)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hbk_supp : ∀ bkErr ∈ bkErrLaw.support,
      ∀ k j i, |(bkErr.1 k j).coeffs i| ≤ B_rgsw ∧ |(bkErr.2 k j).coeffs i| ≤ B_rgsw)
    (hksk_supp : ∀ e_ksk ∈ kskErrLaw.support, ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 → f (m + ↑δ) = f m)
    {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) => pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw
        (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw f m outMsg)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro hsucc
  have h1 := hsucc 0 () () trivial
  have heq := succProbability_pbsDecodeErrorGame_halfModulus_eq_one b_g b_ks B_rgsw B_lweks
    sInLaw sRLWELaw bkErrLaw kskErrLaw hdq hpq hq_bg hq_ks hbk_supp hksk_supp f hf m outMsg
    hfout hne hmargin htol
  rw [heq] at h1
  exact not_lt_of_ge h1 hε

/-! ### Section 3: Concrete `(t, ε)` Reductions, Finite-Control Transfers, and Recovery -/

private theorem moduleLWE_realGame_eq_bind {m d n q : ℕ} [NeZero q]
    (sLaw : PMF (Fin d → Fin n → ZMod q)) (eLaw : PMF (Fin m → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.realGame sLaw eLaw D =
      (ModuleLWE.sampleLaw sLaw eLaw).bind fun p => ProbComp.eval (D p.1 p.2) := by
  unfold ModuleLWE.realGame ModuleLWE.realExperiment ModuleLWE.sampleLaw
  simp only [pmf_norm, ProbComp.eval_uniform]
  refine congrArg sLaw.bind (funext fun s => ?_)
  pmf_swap

/-- Single-parameter concrete advantage bound comparing real scalar LWE encryption `lweCtLaw`
of `m` against `uniformLWECtLaw n q` via one rank-`n`, degree-`1` `ModuleLWE` distinguisher call. -/
theorem lweCt_real_uniform_advantage_le {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m : ZMod q) (D : LWECiphertext n q → ProbComp Bool) :
    Game.advantage
        ((lweCtLaw sLaw eLaw m).bind fun ct => ProbComp.eval (D ct))
        ((uniformLWECtLaw n q).bind fun ct => ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage (lweSecretLaw sLaw) (lweErrorLaw eLaw)
        fun A b => D (shiftLWECt m (lwePairToCtEquiv n q (A, b))) := by
  let eShift :
      (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q)) ≃
        (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q)) :=
    (lwePairToCtEquiv n q).trans ((shiftLWECtEquiv n q m).trans (lwePairToCtEquiv n q).symm)
  have hunif :
      uniformLWECtLaw n q =
        (PMF.uniformOfFintype
          (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q))).map
          fun p => shiftLWECt m (lwePairToCtEquiv n q p) := by
    unfold uniformLWECtLaw
    calc
      (PMF.uniformOfFintype _).map (lwePairToCtEquiv n q)
          = ((PMF.uniformOfFintype _).map eShift).map (lwePairToCtEquiv n q) := by
              rw [PMF.uniformOfFintype_map_equiv eShift]
      _ = (PMF.uniformOfFintype _).map fun p => shiftLWECt m (lwePairToCtEquiv n q p) := by
              rw [PMF.map_comp]; rfl
  rw [lweCtLaw_eq_moduleLWE_map, hunif, PMF.bind_map, PMF.bind_map,
    ModuleLWE.advantage, moduleLWE_realGame_eq_bind, ModuleLWE.randomGame_eq]
  rfl

/-- Concrete one-time IND-CPA bound for scalar TFHE LWE encryption of `m₀` vs `m₁`, reducing to
two rank-`n`, degree-`1` `ModuleLWE` calls. -/
theorem lweCt_oneTime_advantage_le {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m₀ m₁ : ZMod q) (D : LWECiphertext n q → ProbComp Bool) :
    Game.advantage
        ((lweCtLaw sLaw eLaw m₀).bind fun ct => ProbComp.eval (D ct))
        ((lweCtLaw sLaw eLaw m₁).bind fun ct => ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage (lweSecretLaw sLaw) (lweErrorLaw eLaw)
          (fun A b => D (shiftLWECt m₀ (lwePairToCtEquiv n q (A, b)))) +
        ModuleLWE.advantage (lweSecretLaw sLaw) (lweErrorLaw eLaw)
          fun A b => D (shiftLWECt m₁ (lwePairToCtEquiv n q (A, b))) := by
  have htri := Game.advantage_triangle
    ((lweCtLaw sLaw eLaw m₀).bind fun ct => ProbComp.eval (D ct))
    ((uniformLWECtLaw n q).bind fun ct => ProbComp.eval (D ct))
    ((lweCtLaw sLaw eLaw m₁).bind fun ct => ProbComp.eval (D ct))
  rw [Game.advantage_comm ((uniformLWECtLaw n q).bind _) ((lweCtLaw sLaw eLaw m₁).bind _)] at htri
  exact htri.trans (add_le_add
    (lweCt_real_uniform_advantage_le sLaw eLaw m₀ D)
    (lweCt_real_uniform_advantage_le sLaw eLaw m₁ D))

/-- Distribution of RLWE test-polynomial accumulators encrypting `testPoly f` under rank-`1`,
degree-`d` secret and error laws. -/
@[expose] noncomputable def rlweTestPolyLaw {d q : ℕ} [NeZero q]
    (sLaw eLaw : PMF (Fin 1 → Fin d → ZMod q)) (f : ZMod (2 * d) → ZMod q) :
    PMF (Ciphertext d q) :=
  shiftCtLaw (polyLaw sLaw) (polyLaw eLaw) (testPoly f)

/-- Concrete one-time bound for RLWE test-polynomial accumulators encrypting `testPoly f₀` vs
`testPoly f₁`, specialized from `RLWE.shiftCt_oneTime_advantage_le`. -/
theorem rlweTestPoly_oneTime_advantage_le {d q : ℕ} [NeZero q]
    (sLaw eLaw : PMF (Fin 1 → Fin d → ZMod q)) (f₀ f₁ : ZMod (2 * d) → ZMod q)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((rlweTestPolyLaw sLaw eLaw f₀).bind fun ct => ProbComp.eval (D ct))
        ((rlweTestPolyLaw sLaw eLaw f₁).bind fun ct => ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage sLaw eLaw
          (fun A b => D (shiftCt (testPoly f₀) (pairToCtEquiv d q (A, b)))) +
        ModuleLWE.advantage sLaw eLaw
          fun A b => D (shiftCt (testPoly f₁) (pairToCtEquiv d q (A, b))) :=
  shiftCt_oneTime_advantage_le sLaw eLaw (testPoly f₀) (testPoly f₁) D

/-- Encoded ensemble of scalar TFHE LWE ciphertexts encrypting `m κ`. -/
@[expose] noncomputable def lweCtEnsemble (n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) (eLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (lweCtLaw (sLaw κ) (eLaw κ) (m κ)).map encodeLWECt

/-- Encoded ensemble of RLWE test-polynomial accumulator ciphertexts encrypting `testPoly (f κ)`. -/
@[expose] noncomputable def rlweTestPolyEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (rlweTestPolyLaw (sLaw κ) (eLaw κ) (f κ)).map encodeCiphertext

/-- Joint TFHE real view with scalar LWE ciphertext `(ek, ct)`: samples `(s_in, S)`, evaluation
key `(bk, ksk)` under `(s_in, S)`, and scalar LWE ciphertext encrypting `m` under `s_in`. -/
@[expose] noncomputable def tfheLweWithKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (ctErrLaw : PMF (ZMod q))
    (m : ZMod q) : PMF (TFHEEvalKey d n q ℓ ℓ_ks × LWECiphertext n q) := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let bk ← bkLaw b_g S s_in bkErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  let a ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e ← ctErrLaw
  pure (⟨bk, ksk⟩, shiftLWECt m (lweEncrypt (binarySecret q s_in) a e))

/-- Key-decoupling base law pairing real `TFHEEvalKey` with raw rank-`n`, degree-`1`
`ModuleLWE` sample `(A, A · binarySecret s_in + e_ct)`. -/
@[expose] noncomputable def tfheLweKeyRealBaseEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (do
    let s_in ← sInLaw κ
    let S ← sRLWELaw κ
    let bk ← bkLaw (b_g κ) S s_in (bkErrLaw κ)
    let ksk ← lweKskLaw (b_ks κ) (binarySecret (q κ) s_in) S.coeffs (kskErrLaw κ)
    let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin (n κ)) (Fin 1 → ZMod (q κ)))
    let e ← lweErrorLaw (ctErrLaw κ)
    let sample := (A, ModuleLWE.sample A (fun j _ => binarySecret (q κ) s_in j) e)
    pure (encodeEvalAndWord ⟨bk, ksk⟩ (ModuleLWE.encodeSample sample)))

/-- Hybrid key-decoupling base law pairing `uniformTFHEEvalKeyLaw` with raw rank-`n`, degree-`1`
`ModuleLWE` sample `(A, A · binarySecret s_in + e_ct)`. -/
@[expose] noncomputable def tfheLweKeyHybridBaseEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
      (fun κ => lweErrorLaw (ctErrLaw κ)) κ).map fun ctWord =>
      encodeEvalAndWord ek ctWord

/-- Encoded joint TFHE real view `(ek(s_in, S), lweEncrypt(s_in, m))`. -/
@[expose] noncomputable def tfheLweWithKeyEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (tfheLweWithKeyLaw (b_g κ) (b_ks κ) (sInLaw κ) (sRLWELaw κ) (bkErrLaw κ) (kskErrLaw κ)
    (ctErrLaw κ) (m κ)).map fun p => encodeEvalAndWord p.1 (encodeLWECt p.2)

/-- Encoded ideal uniform view `(ek_unif, ModuleLWE_unif)` for scalar TFHE with evaluation key. -/
@[expose] noncomputable def tfheLweUniformViewEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ).map fun ctWord =>
      encodeEvalAndWord ek ctWord

/-- Joint TFHE real view with RLWE test-polynomial accumulator `(ek, ct)`: samples `(s_in, S)`,
evaluation key `(bk, ksk)` under `(s_in, S)`, and RLWE accumulator encrypting `testPoly f` under
`S`. -/
@[expose] noncomputable def tfheRlweWithKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q] (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Fin 1 → Fin d → ZMod q))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (rlweErrLaw : PMF (Fin 1 → Fin d → ZMod q))
    (f : ZMod (2 * d) → ZMod q) : PMF (TFHEEvalKey d n q ℓ ℓ_ks × Ciphertext d q) := do
  let s_in ← sInLaw
  let s_vec ← sRLWELaw
  let S := Negacyclic.ofCoeffs (s_vec 0)
  let bk ← bkLaw b_g S s_in bkErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))
  let e ← rlweErrLaw
  pure (⟨bk, ksk⟩, shiftCt (testPoly f) (pairToCtEquiv d q (A, ModuleLWE.sample A s_vec e)))

/-- Key-decoupling base law pairing real `TFHEEvalKey` with raw rank-`1`, degree-`d` `ModuleLWE`
sample `(A, A · S + e_rlwe)`. -/
@[expose] noncomputable def tfheRlweKeyRealBaseEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (do
    let s_in ← sInLaw κ
    let s_vec ← sRLWELaw κ
    let S := Negacyclic.ofCoeffs (s_vec 0)
    let bk ← bkLaw (b_g κ) S s_in (bkErrLaw κ)
    let ksk ← lweKskLaw (b_ks κ) (binarySecret (q κ) s_in) S.coeffs (kskErrLaw κ)
    let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
    let e ← rlweErrLaw κ
    pure (encodeEvalAndWord ⟨bk, ksk⟩ (ModuleLWE.encodeSample (A, ModuleLWE.sample A s_vec e))))

/-- Hybrid key-decoupling base law pairing `uniformTFHEEvalKeyLaw` with raw rank-`1`, degree-`d`
`ModuleLWE` sample `(A, A · S + e_rlwe)`. -/
@[expose] noncomputable def tfheRlweKeyHybridBaseEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw κ).map
      fun ctWord => encodeEvalAndWord ek ctWord

/-- Encoded joint TFHE real view `(ek(s_in, S), rlweEncrypt(S, testPoly f))`. -/
@[expose] noncomputable def tfheRlweWithKeyEnsemble (d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (tfheRlweWithKeyLaw (b_g κ) (b_ks κ) (sInLaw κ) (sRLWELaw κ) (bkErrLaw κ) (kskErrLaw κ)
    (rlweErrLaw κ) (f κ)).map fun p => encodeEvalAndWord p.1 (encodeCiphertext p.2)

/-- Encoded ideal uniform view `(ek_unif, ModuleLWE_unif)` for RLWE accumulators with evaluation
key. -/
@[expose] noncomputable def tfheRlweUniformViewEnsemble (d q ℓ ℓ_ks n : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) : PMF (List Bool) :=
  (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).bind fun ek =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map fun ctWord =>
      encodeEvalAndWord ek ctWord

/-- Word-level `Distinguisher` reduction shifting a `ModuleLWE` sample word by `mCoeffs κ`
modulo `q κ` using `RLWE.shiftWord`. -/
@[expose] def shiftWordDistinguisher (q : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ word => W κ (shiftWord (q κ) (mCoeffs κ) word)

/-- Deterministic word-level shift acting on the second component of an `encProd encBits encBits`
encoded pair `(ekWord, ctWord)`. -/
@[expose] def shiftSecondWord (q : ℕ) (mCoeffs : List ℕ) (jointWord : List Bool) : List Bool :=
  let p := (Decoder.bits.pair Decoder.bits).decode jointWord
  encProd encBits encBits (p.1, shiftWord q mCoeffs p.2)

/-- Word-level `Distinguisher` reduction shifting the ciphertext component of `(ekWord, ctWord)`
via `shiftSecondWord`. -/
@[expose] def secondShiftWordDistinguisher (q : ℕ → ℕ) (mCoeffs : ℕ → List ℕ)
    (W : Distinguisher) : Distinguisher :=
  fun κ word => W κ (shiftSecondWord (q κ) (mCoeffs κ) word)

/-- Word-level `Distinguisher` reduction sampling an evaluation key word from `samp κ`, shifting the
ciphertext sample word by `mCoeffs κ`, and forwarding `(ekWord, shiftedWord)` to `W κ`. -/
@[expose] def evalShiftDistinguisher (samp : ℕ → ProbComp (List Bool)) (q : ℕ → ℕ)
    (mCoeffs : ℕ → List ℕ) (W : Distinguisher) : Distinguisher :=
  fun κ ctWord => do
    let ekWord ← samp κ
    W κ (encProd encBits encBits (ekWord, shiftWord (q κ) (mCoeffs κ) ctWord))

/-- Polynomial-time computability of `shiftSecondWord`. -/
theorem computableInPolyTime_shiftSecondWord {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => shiftSecondWord (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hsh := computableInPolyTime_shiftWord hq hm
  unfold shiftSecondWord
  polytime

/-- `shiftWordDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_shiftWordDistinguisher {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ} {W : Distinguisher}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hW : IsPPT encBool W) :
    IsPPT encBool (shiftWordDistinguisher q mCoeffs W) :=
  IsPPTOn.preprocess hW ((ComputableInPolyTime.fst _ _).prod (computableInPolyTime_shiftWord hq hm))

/-- `secondShiftWordDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_secondShiftWordDistinguisher {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ} {W : Distinguisher}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hW : IsPPT encBool W) :
    IsPPT encBool (secondShiftWordDistinguisher q mCoeffs W) :=
  IsPPTOn.preprocess hW
    ((ComputableInPolyTime.fst _ _).prod (computableInPolyTime_shiftSecondWord hq hm))

private theorem computableInPolyTime_evalShiftPre {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (p.1.1, encProd encBits encBits (p.2, shiftWord (q p.1.1) (mCoeffs p.1.1) p.1.2)))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
  have hsh := computableInPolyTime_shiftWord hq hm
  polytime

/-- `evalShiftDistinguisher` preserves uniform strict PPT whenever `samp` is `IsPPTOn`. -/
theorem isPPT_evalShiftDistinguisher {samp : ℕ → ProbComp (List Bool)} {q : ℕ → ℕ}
    {mCoeffs : ℕ → List ℕ} {W : Distinguisher}
    (hsamp : IsPPTOn encUnary encBits samp)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat))
    (hW : IsPPT encBool W) :
    IsPPT encBool (evalShiftDistinguisher samp q mCoeffs W) := by
  have hs : IsPPTOn (encProd encUnary encBits) encBits fun x => samp x.1 :=
    hsamp.preprocess (by polytime)
  exact hs.bind_pair (IsPPTOn.preprocess hW (computableInPolyTime_evalShiftPre hq hm))

private theorem exists_withinControl_detPreprocess {prep : ℕ × List Bool → List Bool}
    (hprep : ComputableInPolyTime prep (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (κ : ℕ) (B : ControlTime.ControlProfile)
      (W : Distinguisher),
      WithinDistinguisherControl κ B W →
      WithinDistinguisherControl κ (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)
        fun n word => W n (prep (n, word)) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBool fun _ => pure true :=
    (ComputableInPolyTime.const true).isPPTOn
  have hcomp : ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => (p.1.1, prep p.1))
      (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (hprep.comp (ComputableInPolyTime.fst _ _))
  obtain ⟨k, s, c, d, hc, hd, hwrap⟩ :=
    ControlTime.exists_withinControlProfile_samplePrepare hsamp hcomp
  refine ⟨k, s, c, d, hc, hd, fun κ B W hW => ?_⟩
  simpa only [pure_bind] using hwrap κ B (fun x => W x.1 x.2) hW

/-- Explicit finite-control transfer for `evalShiftDistinguisher` with fixed `(kGlue, sGlue, c, d)`
independent of `B` and `W`. -/
theorem exists_withinDistinguisherControl_evalShift {samp : ℕ → ProbComp (List Bool)}
    {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hsamp : IsPPTOn encUnary encBits samp)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ∃ kGlue sGlue c d, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (κ : ℕ) (B : ControlTime.ControlProfile)
      (W : Distinguisher),
      WithinDistinguisherControl κ B W →
      WithinDistinguisherControl κ (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)
        (evalShiftDistinguisher samp q mCoeffs W) := by
  have hs : IsPPTOn (encProd encUnary encBits) encBits fun x => samp x.1 :=
    hsamp.preprocess (by polytime)
  obtain ⟨k, s, c, d, hc, hd, hwrap⟩ := ControlTime.exists_withinControlProfile_samplePrepare hs
    (computableInPolyTime_evalShiftPre hq hm)
  exact ⟨k, s, c, d, hc, hd, fun κ B W hW => hwrap κ B (fun x => W x.1 x.2) hW⟩

private theorem distinguishingGame_map {α : Type} (μ : PMF α) (f : α → List Bool)
    (w : List Bool → ProbComp Bool) :
    distinguishingGame (μ.map f) w = Game.withSetup μ fun a => w (f a) := by
  unfold distinguishingGame Game.withSetup
  rw [PMF.bind_map]
  rfl

private theorem lweCtEnsemble_eq_map_shiftWord {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) (eLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) :
    lweCtEnsemble n q sLaw eLaw m κ =
      (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
        (fun κ => lweSecretLaw (sLaw κ)) (fun κ => lweErrorLaw (eLaw κ)) κ).map
        (shiftWord (q κ) [(m κ).val]) := by
  unfold lweCtEnsemble ModuleLWE.realEnsemble
  rw [lweCtLaw_eq_moduleLWE_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  dsimp only [Function.comp_apply]
  have henc : encodeLWECt (lwePairToCtEquiv (n κ) (q κ) p) = ModuleLWE.encodeSample p := by
    simp [encodeLWECt]
  rw [← henc, shiftWord_encodeLWECt]

private theorem moduleLWE_uniformEnsemble_map_shiftWord_lwe {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) :
    (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ).map
        (shiftWord (q κ) [(m κ).val]) =
      ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ := by
  let eShift := (lwePairToCtEquiv (n κ) (q κ)).trans
    ((shiftLWECtEquiv (n κ) (q κ) (m κ)).trans (lwePairToCtEquiv (n κ) (q κ)).symm)
  unfold ModuleLWE.uniformEnsemble
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv eShift, PMF.map_comp]
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  dsimp only [Function.comp_apply]
  have henc : encodeLWECt (lwePairToCtEquiv (n κ) (q κ) p) = ModuleLWE.encodeSample p := by
    simp [encodeLWECt]
  rw [← henc, shiftWord_encodeLWECt]
  simp [encodeLWECt, eShift, shiftLWECtEquiv]

private theorem moduleLWE_uniformEnsemble_map_shiftWord_rlwe {d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) :
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
        (shiftWord (q κ) (coeffResidues (testPoly (f κ)))) =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := by
  have hcancel1 (m_q : Negacyclic (ZMod (q κ)) (d κ)) (ct : Ciphertext (d κ) (q κ)) :
      shiftCt (-m_q) (shiftCt m_q ct) = ct := by
    simp [shiftCt]
  have hcancel2 (m_q : Negacyclic (ZMod (q κ)) (d κ)) (ct : Ciphertext (d κ) (q κ)) :
      shiftCt m_q (shiftCt (-m_q) ct) = ct := by
    simp [shiftCt]
  let shiftE :
      (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) ≃
        (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :=
    { toFun := shiftSample (testPoly (f κ))
      invFun := shiftSample (-testPoly (f κ))
      left_inv := fun p => by
        dsimp only [shiftSample]
        rw [Equiv.apply_symm_apply, hcancel1, Equiv.symm_apply_apply]
      right_inv := fun p => by
        dsimp only [shiftSample]
        rw [Equiv.apply_symm_apply, hcancel2, Equiv.symm_apply_apply] }
  unfold ModuleLWE.uniformEnsemble
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv shiftE, PMF.map_comp]
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  exact shiftWord_encodeSample (testPoly (f κ)) p

/-- Finite-control `(t, ε)` security transfer from `WithinModuleLWEControl` (rank `n`, degree `1`)
to scalar TFHE LWE ciphertexts encrypting `m₀` vs `m₁`, with fixed machine overheads independent
of `B` and `W`. -/
theorem lweCt_controlWithin_of_moduleLWE {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {eLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → ZMod (q κ)}
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => [(m₀ κ).val]) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => [(m₁ κ).val]) encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
          (fun κ => lweSecretLaw (sLaw κ)) (fun κ => lweErrorLaw (eLaw κ)) κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE) :
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (lweCtEnsemble n q sLaw eLaw m₀ κ) (W κ))
        (fun W κ => distinguishingGame (lweCtEnsemble n q sLaw eLaw m₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          εLWE κ (ControlTime.samplePrepareControlProfile k₀ s₀ c₀ d₀ B) +
          εLWE κ (ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁ B) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hwrap₀⟩ :=
    exists_withinControl_detPreprocess (computableInPolyTime_shiftWord hq hm₀)
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hwrap₁⟩ :=
    exists_withinControl_detPreprocess (computableInPolyTime_shiftWord hq hm₁)
  refine ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, fun κ B W hW => ?_⟩
  have hadv (m : (κ : ℕ) → ZMod (q κ))
      {k s c d : ℕ} (hwrap : WithinDistinguisherControl κ
        (ControlTime.samplePrepareControlProfile k s c d B)
        (shiftWordDistinguisher q (fun κ => [(m κ).val]) W)) :
      Game.advantage (distinguishingGame (lweCtEnsemble n q sLaw eLaw m κ) (W κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ)) ≤
        εLWE κ (ControlTime.samplePrepareControlProfile k s c d B) := by
    rw [lweCtEnsemble_eq_map_shiftWord, distinguishingGame_map,
      ← moduleLWE_uniformEnsemble_map_shiftWord_lwe m κ, distinguishingGame_map]
    exact hLWE κ _ (shiftWordDistinguisher q (fun κ => [(m κ).val]) W) hwrap
  have htri := Game.advantage_triangle
    (distinguishingGame (lweCtEnsemble n q sLaw eLaw m₀ κ) (W κ))
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
    (distinguishingGame (lweCtEnsemble n q sLaw eLaw m₁ κ) (W κ))
  rw [Game.advantage_comm (distinguishingGame (ModuleLWE.uniformEnsemble _ _ _ _ κ) (W κ))]
    at htri
  exact htri.trans (add_le_add (hadv m₀ (hwrap₀ κ B W hW)) (hadv m₁ (hwrap₁ κ B W hW)))

/-- Asymptotic IND-CPA recovery for scalar TFHE LWE ciphertexts from concrete finite-control
`WithinModuleLWEControl` bounds. -/
theorem lweCt_indistinguishable_of_controlWithin {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {eLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → ZMod (q κ)}
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => [(m₀ κ).val]) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => [(m₁ κ).val]) encUnary (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
          (fun κ => lweSecretLaw (sLaw κ)) (fun κ => lweErrorLaw (eLaw κ)) κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B) :
    ComputationallyIndistinguishable
      (lweCtEnsemble n q sLaw eLaw m₀) (lweCtEnsemble n q sLaw eLaw m₁) := by
  obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, _, _, _, _, hconc⟩ :=
    lweCt_controlWithin_of_moduleLWE hq hm₀ hm₁ hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB => Negligible.add ?_ ?_
  · exact hneg _ (ControlTime.polynomiallyBounded_samplePrepareSteps hB)
  · exact hneg _ (ControlTime.polynomiallyBounded_samplePrepareSteps hB)

/-- Direct asymptotic recovery from `DecisionModuleLWEWith` (`(1, n, 1, q)`) to scalar TFHE LWE
ciphertexts. -/
theorem lweCt_indistinguishable_of_moduleLWEWith {n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {eLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → ZMod (q κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => [(m₀ κ).val]) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => [(m₁ κ).val]) encUnary (encList encNat))
    (hLWE : DecisionModuleLWEWith (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw (sLaw κ)) (fun κ => lweErrorLaw (eLaw κ))) :
    ComputationallyIndistinguishable
      (lweCtEnsemble n q sLaw eLaw m₀) (lweCtEnsemble n q sLaw eLaw m₁) := by
  rw [decisionModuleLWEWith_iff_encoded] at hLWE
  intro W hW
  have hadv (m : (κ : ℕ) → ZMod (q κ))
      (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat)) :
      Negligible fun κ =>
        Game.advantage (distinguishingGame (lweCtEnsemble n q sLaw eLaw m κ) (W κ))
          (distinguishingGame
            (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ)) := by
    have hred := hLWE (shiftWordDistinguisher q (fun κ => [(m κ).val]) W)
      (isPPT_shiftWordDistinguisher hq hm hW)
    refine negligible_of_le hred fun κ => ?_
    rw [lweCtEnsemble_eq_map_shiftWord, distinguishingGame_map,
      ← moduleLWE_uniformEnsemble_map_shiftWord_lwe m κ, distinguishingGame_map]
    exact le_rfl
  refine negligible_of_le ((hadv m₀ hm₀).add (hadv m₁ hm₁)) fun κ => ?_
  have htri := Game.advantage_triangle
    (distinguishingGame (lweCtEnsemble n q sLaw eLaw m₀ κ) (W κ))
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
    (distinguishingGame (lweCtEnsemble n q sLaw eLaw m₁ κ) (W κ))
  rw [Game.advantage_comm (distinguishingGame (ModuleLWE.uniformEnsemble _ _ _ _ κ) (W κ))]
    at htri
  exact htri

private theorem rlweTestPolyEnsemble_eq_map_shiftWord {d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) :
    rlweTestPolyEnsemble d q sLaw eLaw f κ =
      (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sLaw eLaw κ).map
        (shiftWord (q κ) (coeffResidues (testPoly (f κ)))) := by
  unfold rlweTestPolyEnsemble rlweTestPolyLaw ModuleLWE.realEnsemble
  rw [shiftCtLaw_eq_moduleLWE_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun p => ?_)
  dsimp only [Function.comp_apply]
  have heq :
      encodeCiphertext (shiftCt (testPoly (f κ)) (pairToCtEquiv (d κ) (q κ) p)) =
        ModuleLWE.encodeSample (shiftSample (testPoly (f κ)) p) := by
    simp [encodeCiphertext, shiftCt, shiftSample, pairToCtEquiv]
  rw [heq, ← shiftWord_encodeSample]

/-- Finite-control `(t, ε)` security transfer from rank-`1`, degree-`d` `WithinModuleLWEControl`
to RLWE test-polynomial accumulators encrypting `testPoly (f₀ κ)` vs `testPoly (f₁ κ)`. -/
theorem rlweTestPoly_controlWithin_of_moduleLWE {d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f₀ f₁ : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hf₀ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₀ κ))) encUnary
      (encList encNat))
    (hf₁ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₁ κ))) encUnary
      (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sLaw eLaw κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE) :
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f₀ κ) (W κ))
        (fun W κ => distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f₁ κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          εLWE κ (ControlTime.samplePrepareControlProfile k₀ s₀ c₀ d₀ B) +
          εLWE κ (ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁ B) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hwrap₀⟩ :=
    exists_withinControl_detPreprocess (computableInPolyTime_shiftWord hq hf₀)
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hwrap₁⟩ :=
    exists_withinControl_detPreprocess (computableInPolyTime_shiftWord hq hf₁)
  refine ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, fun κ B W hW => ?_⟩
  have hadv (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ))
      {k s c d' : ℕ} (hwrap : WithinDistinguisherControl κ
        (ControlTime.samplePrepareControlProfile k s c d' B)
        (shiftWordDistinguisher q (fun κ => coeffResidues (testPoly (f κ))) W)) :
      Game.advantage (distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f κ) (W κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ)) ≤
        εLWE κ (ControlTime.samplePrepareControlProfile k s c d' B) := by
    rw [rlweTestPolyEnsemble_eq_map_shiftWord, distinguishingGame_map,
      ← moduleLWE_uniformEnsemble_map_shiftWord_rlwe f κ, distinguishingGame_map]
    exact hLWE κ _ (shiftWordDistinguisher q (fun κ => coeffResidues (testPoly (f κ))) W) hwrap
  have htri := Game.advantage_triangle
    (distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f₀ κ) (W κ))
    (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
    (distinguishingGame (rlweTestPolyEnsemble d q sLaw eLaw f₁ κ) (W κ))
  rw [Game.advantage_comm (distinguishingGame (ModuleLWE.uniformEnsemble _ _ _ _ κ) (W κ))]
    at htri
  exact htri.trans (add_le_add (hadv f₀ (hwrap₀ κ B W hW)) (hadv f₁ (hwrap₁ κ B W hW)))

/-- Asymptotic IND-CPA recovery for RLWE test-polynomial accumulators from concrete finite-control
`WithinModuleLWEControl` bounds. -/
theorem rlweTestPoly_indistinguishable_of_controlWithin {d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLaw eLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f₀ f₁ : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hf₀ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₀ κ))) encUnary
      (encList encNat))
    (hf₁ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₁ κ))) encUnary
      (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sLaw eLaw κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B) :
    ComputationallyIndistinguishable
      (rlweTestPolyEnsemble d q sLaw eLaw f₀) (rlweTestPolyEnsemble d q sLaw eLaw f₁) := by
  obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, _, _, _, _, hconc⟩ :=
    rlweTestPoly_controlWithin_of_moduleLWE hq hf₀ hf₁ hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB => Negligible.add ?_ ?_
  · exact hneg _ (ControlTime.polynomiallyBounded_samplePrepareSteps hB)
  · exact hneg _ (ControlTime.polynomiallyBounded_samplePrepareSteps hB)

private theorem fourHop_approx_swap {d n q ℓ ℓ_ks prec : ℕ} (mCoeffs : List ℕ)
    (src : PMF (List Bool)) (w : List Bool → ProbComp Bool) :
    distinguishingGame
        ((ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks)).bind fun ekW =>
          src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w =
      distinguishingGame src (fun ctW => do
        let ekW ← sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks
        w (encProd encBits encBits (ekW, shiftWord q mCoeffs ctW))) := by
  unfold distinguishingGame Game.withSetup
  simp only [pmf_norm, ProbComp.eval_bind]
  exact PMF.bind_comm _ _ _

private theorem fourHop_exact_approx_le {d n q ℓ ℓ_ks prec : ℕ} [NeZero q] (mCoeffs : List ℕ)
    (src : PMF (List Bool)) (w : List Bool → ProbComp Bool) :
    Game.advantage
      (distinguishingGame (((uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey).bind
        fun ekW => src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w)
      (distinguishingGame
        ((ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks)).bind fun ekW =>
          src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w) ≤
      (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) := by
  have hclose := closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord d n q ℓ ℓ_ks prec
  have hcoe :
      ((evalKeyResidueCount d n ℓ ℓ_ks : ℕ) * ((1 : ENNReal) / 2 ^ prec)) =
        (((evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) : ℝ≥0) : ENNReal) := by
    push_cast; simp [one_div, ENNReal.inv_pow]
  simpa only [distinguishingGame, Game.withSetup, PMF.bind_bind] using
    Game.advantage_bind_le_of_closeTo (hclose.mono hcoe.le) fun ekW =>
      Game.withSetup (src.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)) w

private theorem fourHop_evalKey_advantage_le
    {d n q ℓ ℓ_ks prec : ℕ} [NeZero q] (mCoeffs : List ℕ)
    (keyRealBase keyHybridBase mReal mUnif realView unifView : PMF (List Bool))
    (hReal : realView = keyRealBase.map (shiftSecondWord q mCoeffs))
    (hHybrid : keyHybridBase =
      (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).bind fun ek =>
        mReal.map fun w => encodeEvalAndWord ek w)
    (hUnif : unifView =
      (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).bind fun ek =>
        mUnif.map fun w => encodeEvalAndWord ek w)
    (hmUnifShift : mUnif.map (shiftWord q mCoeffs) = mUnif)
    (w : List Bool → ProbComp Bool) :
    Game.advantage (distinguishingGame realView w) (distinguishingGame unifView w) ≤
      Game.advantage
          (distinguishingGame keyRealBase fun x => w (shiftSecondWord q mCoeffs x))
          (distinguishingGame keyHybridBase fun x => w (shiftSecondWord q mCoeffs x)) +
        Game.advantage
          (distinguishingGame mReal (fun ctW => do
            let ekW ← sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks
            w (encProd encBits encBits (ekW, shiftWord q mCoeffs ctW))))
          (distinguishingGame mUnif (fun ctW => do
            let ekW ← sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks
            w (encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)))) +
        2 * (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec) := by
  let hybridView := keyHybridBase.map (shiftSecondWord q mCoeffs)
  let exactEkW := (uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey
  let approxSamp := ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks)
  let approxView (src : PMF (List Bool)) : PMF (List Bool) :=
    approxSamp.bind fun ekW => src.map fun ctW =>
      encProd encBits encBits (ekW, shiftWord q mCoeffs ctW)
  have h1 : Game.advantage (distinguishingGame realView w) (distinguishingGame hybridView w) =
      Game.advantage
        (distinguishingGame keyRealBase fun x => w (shiftSecondWord q mCoeffs x))
        (distinguishingGame keyHybridBase fun x => w (shiftSecondWord q mCoeffs x)) := by
    rw [hReal, distinguishingGame_map, distinguishingGame_map]; rfl
  have hhyb_eq : hybridView = exactEkW.bind fun ekW =>
      mReal.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW) := by
    simp only [hybridView, hHybrid, exactEkW, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    refine congrArg (uniformTFHEEvalKeyLaw _ _ _ _ _).bind (funext fun ek => ?_)
    refine congrArg mReal.map (funext fun ctW => ?_)
    dsimp only [Function.comp_apply, shiftSecondWord, encodeEvalAndWord]
    rw [Decoder.decode_enc]
  have hunif_eq : unifView = exactEkW.bind fun ekW =>
      mUnif.map fun ctW => encProd encBits encBits (ekW, shiftWord q mCoeffs ctW) := by
    simp only [hUnif, exactEkW, PMF.bind_map]
    refine congrArg (uniformTFHEEvalKeyLaw _ _ _ _ _).bind (funext fun ek => ?_)
    conv_lhs => rw [← hmUnifShift, PMF.map_comp]
    rfl
  let a12 := Game.advantage (distinguishingGame realView w) (distinguishingGame hybridView w)
  let a23 := Game.advantage (distinguishingGame hybridView w)
    (distinguishingGame (approxView mReal) w)
  let a34 := Game.advantage (distinguishingGame (approxView mReal) w)
    (distinguishingGame (approxView mUnif) w)
  let a45 := Game.advantage (distinguishingGame (approxView mUnif) w)
    (distinguishingGame unifView w)
  let eps := (evalKeyResidueCount d n ℓ ℓ_ks : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec)
  have h2 : a23 ≤ eps := by
    dsimp only [a23, approxView, eps]
    rw [hhyb_eq]
    exact fourHop_exact_approx_le (d := d) (n := n) (ℓ := ℓ) (ℓ_ks := ℓ_ks) (prec := prec)
      mCoeffs mReal w
  have h4 : a45 ≤ eps := by
    dsimp only [a45, approxView, eps]
    rw [hunif_eq, Game.advantage_comm]
    exact fourHop_exact_approx_le (d := d) (n := n) (ℓ := ℓ) (ℓ_ks := ℓ_ks) (prec := prec)
      mCoeffs mUnif w
  have h3 := congrArg₂ Game.advantage
    (fourHop_approx_swap (d := d) (n := n) (q := q) (ℓ := ℓ) (ℓ_ks := ℓ_ks) (prec := prec)
      mCoeffs mReal w)
    (fourHop_approx_swap (d := d) (n := n) (q := q) (ℓ := ℓ) (ℓ_ks := ℓ_ks) (prec := prec)
      mCoeffs mUnif w)
  have htri1 := Game.advantage_triangle (distinguishingGame realView w)
    (distinguishingGame hybridView w) (distinguishingGame unifView w)
  have htri2 := Game.advantage_triangle (distinguishingGame hybridView w)
    (distinguishingGame (approxView mReal) w) (distinguishingGame unifView w)
  have htri3 := Game.advantage_triangle (distinguishingGame (approxView mReal) w)
    (distinguishingGame (approxView mUnif) w) (distinguishingGame unifView w)
  have hsum : Game.advantage (distinguishingGame realView w) (distinguishingGame unifView w) ≤
      a12 + (a23 + (a34 + a45)) :=
    htri1.trans (add_le_add le_rfl (htri2.trans (add_le_add le_rfl htri3)))
  have hbd : a12 + (a23 + (a34 + a45)) ≤ a12 + (eps + (a34 + eps)) :=
    add_le_add le_rfl (add_le_add h2 (add_le_add le_rfl h4))
  refine (hsum.trans hbd).trans_eq ?_
  dsimp only [a12, a34, eps]
  rw [h1, h3]
  ring

private theorem tfheLweWithKeyEnsemble_eq_map_shiftSecondWord {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ)))
    (m : (κ : ℕ) → ZMod (q κ)) (κ : ℕ) :
    tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m κ =
      (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        ctErrLaw κ).map (shiftSecondWord (q κ) [(m κ).val]) := by
  unfold tfheLweWithKeyEnsemble tfheLweWithKeyLaw tfheLweKeyRealBaseEnsemble lweErrorLaw
  simp only [pmf_norm]
  refine congrArg (sInLaw κ).bind (funext fun s_in => ?_)
  refine congrArg (sRLWELaw κ).bind (funext fun S => ?_)
  refine congrArg (bkLaw (b_g κ) S s_in (bkErrLaw κ)).bind (funext fun bk => ?_)
  refine congrArg (lweKskLaw (b_ks κ) (binarySecret (q κ) s_in) S.coeffs (kskErrLaw κ)).bind
    (funext fun ksk => ?_)
  rw [← PMF.uniformOfFintype_map_equiv (maskColEquiv (n κ) (q κ)), PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
  refine congrArg (ctErrLaw κ).bind (funext fun e => ?_)
  dsimp only [shiftSecondWord, encodeEvalAndWord]
  rw [Decoder.decode_enc]
  simp only [maskColEquiv]
  refine congrArg (fun x => PMF.pure (encProd encBits encBits (encodeTFHEEvalKey ⟨bk, ksk⟩, x))) ?_
  have hsample := lwePairToCtEquiv_sample A (fun j _ => binarySecret (q κ) s_in j) (fun _ _ => e)
  have hct : encodeLWECt (lwePairToCtEquiv (n κ) (q κ) (A, ModuleLWE.sample A
      (fun j _ => binarySecret (q κ) s_in j) (fun _ _ => e))) =
      ModuleLWE.encodeSample (A, ModuleLWE.sample A (fun j _ => binarySecret (q κ) s_in j)
        (fun _ _ => e)) := by
    simp [encodeLWECt]
  rw [← hct, shiftWord_encodeLWECt, hsample]
  rfl

private theorem tfheRlweWithKeyEnsemble_eq_map_shiftSecondWord {d q ℓ ℓ_ks n b_g b_ks : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    (sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool))
    (sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))))
    (kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ))
    (rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)) (κ : ℕ) :
    tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw
        f κ =
      (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        rlweErrLaw κ).map (shiftSecondWord (q κ) (coeffResidues (testPoly (f κ)))) := by
  unfold tfheRlweWithKeyEnsemble tfheRlweWithKeyLaw tfheRlweKeyRealBaseEnsemble
  simp only [pmf_norm]
  refine congrArg (sInLaw κ).bind (funext fun s_in => ?_)
  refine congrArg (sRLWELaw κ).bind (funext fun s_vec => ?_)
  refine congrArg (bkLaw (b_g κ) _ s_in (bkErrLaw κ)).bind (funext fun bk => ?_)
  refine congrArg (lweKskLaw (b_ks κ) (binarySecret (q κ) s_in) _ (kskErrLaw κ)).bind
    (funext fun ksk => ?_)
  refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
  refine congrArg (rlweErrLaw κ).bind (funext fun e => ?_)
  dsimp only [shiftSecondWord, encodeEvalAndWord]
  rw [Decoder.decode_enc]
  refine congrArg (fun x => PMF.pure (encProd encBits encBits (encodeTFHEEvalKey ⟨bk, ksk⟩, x))) ?_
  have heq :
      encodeCiphertext (shiftCt (testPoly (f κ))
        (pairToCtEquiv (d κ) (q κ) (A, ModuleLWE.sample A s_vec e))) =
        ModuleLWE.encodeSample (shiftSample (testPoly (f κ)) (A, ModuleLWE.sample A s_vec e)) := by
    simp only [encodeCiphertext, shiftSample]
  rw [heq, ← shiftWord_encodeSample]

/-- 4-hop concrete finite-control transfer for joint TFHE evaluation key `(bk, ksk)` paired with a
scalar LWE ciphertext encrypting `m κ`: combines key-decoupling (`hKey`), rank-`n` degree-`1`
`ModuleLWE` (`hLWE`), and `sampleModNat` key simulation precision `prec`. -/
theorem tfheLweWithKey_controlWithin {d q ℓ ℓ_ks n b_g b_ks prec : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m : (κ : ℕ) → ZMod (q κ)}
    {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat))
    (hKey : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sInLaw ctErrLaw κ) (W κ))
      WithinDistinguisherControl εKey)
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
          (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
          (fun κ => lweErrorLaw (ctErrLaw κ)) κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE) :
    ∃ kKey sKey cKey dKey kLWE sLWE cLWE dLWE,
      1 ≤ cKey ∧ 1 ≤ dKey ∧ 1 ≤ cLWE ∧ 1 ≤ dLWE ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks
          sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m κ) (W κ))
        (fun W κ => distinguishingGame (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          εKey κ (ControlTime.samplePrepareControlProfile kKey sKey cKey dKey B) +
          εLWE κ (ControlTime.samplePrepareControlProfile kLWE sLWE cLWE dLWE B) +
          2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) *
            ((1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨kKey, sKey, cKey, dKey, hcKey, hdKey, hwrapKey⟩ :=
    exists_withinControl_detPreprocess (computableInPolyTime_shiftSecondWord hq hm)
  obtain ⟨kLWE, sLWE, cLWE, dLWE, hcLWE, hdLWE, hwrapLWE⟩ :=
    exists_withinDistinguisherControl_evalShift
      (isPPTOn_sampleApproxEvalKeyWord hq hprec hd hn hℓ hℓks) hq hm
  refine ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE,
    fun κ B W hW => ?_⟩
  have h4 := fourHop_evalKey_advantage_le (prec := prec κ) [(m κ).val]
    (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
      ctErrLaw κ)
    (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n sInLaw ctErrLaw κ)
    (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
      (fun κ => lweErrorLaw (ctErrLaw κ)) κ)
    (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ)
    (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m κ)
    (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n κ)
    (tfheLweWithKeyEnsemble_eq_map_shiftSecondWord sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m κ)
    rfl rfl (moduleLWE_uniformEnsemble_map_shiftWord_lwe m κ) (W κ)
  exact h4.trans (add_le_add (add_le_add
    (hKey κ _ (secondShiftWordDistinguisher q (fun κ => [(m κ).val]) W) (hwrapKey κ B W hW))
    (hLWE κ _ (evalShiftDistinguisher (fun κ =>
        sampleApproxEvalKeyWord (q κ) (prec κ) (d κ) (n κ) (ℓ κ) (ℓ_ks κ))
        q (fun κ => [(m κ).val]) W) (hwrapLWE κ B W hW))) le_rfl)

/-- 4-hop concrete finite-control transfer for joint TFHE evaluation key `(bk, ksk)` paired with an
RLWE test-polynomial accumulator `testPoly (f κ)`: combines key-decoupling (`hKey`), rank-`1`
degree-`d` `ModuleLWE` (`hLWE`), and `sampleModNat` key simulation precision `prec`. -/
theorem tfheRlweWithKey_controlWithin {d q ℓ ℓ_ks n b_g b_ks prec : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hf : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f κ))) encUnary
      (encList encNat))
    (hKey : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sRLWELaw rlweErrLaw κ) (W κ))
      WithinDistinguisherControl εKey)
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE) :
    ∃ kKey sKey cKey dKey kLWE sLWE cLWE dLWE,
      1 ≤ cKey ∧ 1 ≤ dKey ∧ 1 ≤ cLWE ∧ 1 ≤ dLWE ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks
          sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw f κ) (W κ))
        (fun W κ => distinguishingGame (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n κ) (W κ))
        WithinDistinguisherControl
        fun κ B =>
          εKey κ (ControlTime.samplePrepareControlProfile kKey sKey cKey dKey B) +
          εLWE κ (ControlTime.samplePrepareControlProfile kLWE sLWE cLWE dLWE B) +
          2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) *
            ((1 / 2 : ℝ≥0) ^ prec κ) := by
  obtain ⟨kKey, sKey, cKey, dKey, hcKey, hdKey, hwrapKey⟩ :=
    exists_withinControl_detPreprocess (computableInPolyTime_shiftSecondWord hq hf)
  obtain ⟨kLWE, sLWE, cLWE, dLWE, hcLWE, hdLWE, hwrapLWE⟩ :=
    exists_withinDistinguisherControl_evalShift
      (isPPTOn_sampleApproxEvalKeyWord hq hprec hd hn hℓ hℓks) hq hf
  refine ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, hcKey, hdKey, hcLWE, hdLWE,
    fun κ B W hW => ?_⟩
  have h4 := fourHop_evalKey_advantage_le (prec := prec κ) (coeffResidues (testPoly (f κ)))
    (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
      rlweErrLaw κ)
    (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n sRLWELaw rlweErrLaw κ)
    (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw κ)
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
    (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
      rlweErrLaw f κ)
    (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n κ)
    (tfheRlweWithKeyEnsemble_eq_map_shiftSecondWord sInLaw sRLWELaw bkErrLaw kskErrLaw
      rlweErrLaw f κ)
    rfl rfl (moduleLWE_uniformEnsemble_map_shiftWord_rlwe f κ) (W κ)
  exact h4.trans (add_le_add (add_le_add
    (hKey κ _ (secondShiftWordDistinguisher q (fun κ => coeffResidues (testPoly (f κ))) W)
      (hwrapKey κ B W hW))
    (hLWE κ _ (evalShiftDistinguisher (fun κ =>
        sampleApproxEvalKeyWord (q κ) (prec κ) (d κ) (n κ) (ℓ κ) (ℓ_ks κ))
        q (fun κ => coeffResidues (testPoly (f κ))) W) (hwrapLWE κ B W hW))) le_rfl)

/-- Asymptotic recovery for joint TFHE evaluation key paired with scalar LWE encryption from
negligible key-decoupling, negligible `ModuleLWE`, and negligible `sampleModNat` precision error. -/
theorem tfheLweWithKey_indistinguishable_of_controlWithin {d q ℓ ℓ_ks n b_g b_ks prec : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {m : (κ : ℕ) → ZMod (q κ)}
    {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat))
    (hKey : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sInLaw ctErrLaw κ) (W κ))
      WithinDistinguisherControl εKey)
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
          (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
          (fun κ => lweErrorLaw (ctErrLaw κ)) κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE)
    (hnegKey : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εKey κ B)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B)
    (hnegPrec : Negligible fun κ =>
      2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec κ)) :
    ComputationallyIndistinguishable
      (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw ctErrLaw m)
      (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n) := by
  obtain ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, _, _, _, _, hconc⟩ :=
    tfheLweWithKey_controlWithin hq hprec hd hn hℓ hℓks hm hKey hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB =>
    ((hnegKey _ ?_).add (hnegLWE _ ?_)).add hnegPrec
  · exact ControlTime.polynomiallyBounded_samplePrepareSteps hB
  · exact ControlTime.polynomiallyBounded_samplePrepareSteps hB

/-- Asymptotic recovery for joint TFHE evaluation key paired with RLWE test-polynomial
accumulators from negligible key-decoupling, negligible `ModuleLWE`, and negligible `sampleModNat`
precision error. -/
theorem tfheRlweWithKey_indistinguishable_of_controlWithin {d q ℓ ℓ_ks n b_g b_ks prec : ℕ → ℕ}
    [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εKey εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hf : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f κ))) encUnary
      (encList encNat))
    (hKey : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sRLWELaw rlweErrLaw κ) (W κ))
      WithinDistinguisherControl εKey)
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εLWE)
    (hnegKey : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εKey κ B)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B)
    (hnegPrec : Negligible fun κ =>
      2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec κ)) :
    ComputationallyIndistinguishable
      (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        rlweErrLaw f)
      (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n) := by
  obtain ⟨kKey, sKey, cKey, dKey, kLWE, sLWE, cLWE, dLWE, _, _, _, _, hconc⟩ :=
    tfheRlweWithKey_controlWithin hq hprec hd hn hℓ hℓks hf hKey hLWE
  refine indistinguishable_of_controlWithin hconc fun B hB =>
    ((hnegKey _ ?_).add (hnegLWE _ ?_)).add hnegPrec
  · exact ControlTime.polynomiallyBounded_samplePrepareSteps hB
  · exact ControlTime.polynomiallyBounded_samplePrepareSteps hB

/-! ### Section 4: Concrete PPT Security Break Witnesses -/

/-- Word-level PPT distinguisher for zero-dimension LWE (`n = 0`, `q ≥ 2`): checks whether
`q κ ≤ 4 * (body % q κ)` (separating `0` from `q / 2` for every `q ≥ 2`). -/
@[expose] def zeroDimWordDistinguisher (q : ℕ → ℕ) : Distinguisher :=
  fun κ word =>
    let p := (Decoder.bits.pair Decoder.nat.list).decode word
    pure (decide (q κ ≤ 4 * (p.2.getD 0 0 % q κ)))

private theorem computableInPolyTime_decodeSecondHead :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.bits.pair Decoder.nat.list).decode p.2).2.getD 0 0)
      (encProd encUnary encBits) encNat := by
  have hdec := (Decoder.bits.pair Decoder.nat.list).computableInPolyTime
  have hp2 : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.bits.pair Decoder.nat.list).decode p.2).2)
      (encProd encUnary encBits) (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (hdec.comp (ComputableInPolyTime.snd _ _))
  polytime

/-- `zeroDimWordDistinguisher` is uniformly strict PPT whenever `q` is efficiently computable in
binary. -/
theorem isPPT_zeroDimWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPT encBool (zeroDimWordDistinguisher q) := by
  refine ComputableInPolyTime.isPPTOn ?_
  have hmod : ComputableInPolyTime (fun p : ℕ × List Bool =>
      ((Decoder.bits.pair Decoder.nat.list).decode p.2).2.getD 0 0 % q p.1)
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.binary_mod' computableInPolyTime_decodeSecondHead
      (hq.comp (ComputableInPolyTime.fst _ _))
  have hmul : ComputableInPolyTime (fun p : ℕ × List Bool =>
      4 * (((Decoder.bits.pair Decoder.nat.list).decode p.2).2.getD 0 0 % q p.1))
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hmod
  exact ComputableInPolyTime.binary_le' (hq.comp (ComputableInPolyTime.fst _ _)) hmul

/-- `zeroDimWordDistinguisher` admits an explicit polynomially bounded `WithinDistinguisherControl`
witness. -/
theorem exists_withinDistinguisherControl_zeroDimWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B (zeroDimWordDistinguisher q) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_zeroDimWordDistinguisher hq)

private theorem zeroDimWordDistinguisher_encodeLWECt {q : ℕ} [NeZero q] (qfn : ℕ → ℕ) (κ : ℕ)
    (hq : qfn κ = q) (ct : LWECiphertext 0 q) :
    zeroDimWordDistinguisher qfn κ (encodeLWECt ct) = pure (decide (q ≤ 4 * ct.body.val)) := by
  unfold zeroDimWordDistinguisher encodeLWECt ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  have hhead : (List.ofFn fun c : Fin (1 * 1) =>
      (flattenPolyVec ((lwePairToCtEquiv 0 q).symm ct).2 c).val).getD 0 0 = ct.body.val := by
    simp [lwePairToCtEquiv, flattenPolyVec, List.ofFn_succ, Function.uncurry]
  rw [hq, hhead, Nat.mod_eq_of_lt (ZMod.val_lt ct.body)]

/-- Exact `advantage = 1` PPT break at dimension `n = 0` (`q ≥ 2`, zero ciphertext noise) between
`m₀ = 0` and `m₁ = q / 2`. -/
theorem advantage_zeroDimWordDistinguisher_eq_one {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin 0 → ZMod (q κ))) {κ : ℕ} (hq : 2 ≤ q κ) :
    Game.advantage
      (distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (zeroDimWordDistinguisher q κ))
      (distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
          (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ)
        (zeroDimWordDistinguisher q κ)) = 1 := by
  have hle : q κ ≤ 4 * (q κ / 2) := by omega
  have h0_eq :
      distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ)
          (zeroDimWordDistinguisher q κ) = PMF.pure false := by
    unfold distinguishingGame Game.withSetup lweCtEnsemble lweCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    have hbody : (shiftLWECt (0 : ZMod (q κ)) (lweEncrypt s a 0)).body = 0 := by
      simp [shiftLWECt, lweEncrypt, dotProduct]
    change ProbComp.eval (zeroDimWordDistinguisher q κ (encodeLWECt _)) = PMF.pure false
    rw [zeroDimWordDistinguisher_encodeLWECt q κ rfl, hbody]
    simp [NeZero.ne (q κ)]
  have h1_eq :
      distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
            (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ)
          (zeroDimWordDistinguisher q κ) = PMF.pure true := by
    unfold distinguishingGame Game.withSetup lweCtEnsemble lweCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    have hbody : (shiftLWECt ((q κ / 2 : ℕ) : ZMod (q κ)) (lweEncrypt s a 0)).body =
        ((q κ / 2 : ℕ) : ZMod (q κ)) := by
      simp [shiftLWECt, lweEncrypt, dotProduct]
    change ProbComp.eval (zeroDimWordDistinguisher q κ (encodeLWECt _)) = PMF.pure true
    rw [zeroDimWordDistinguisher_encodeLWECt q κ rfl, hbody]
    have hval : (((q κ / 2 : ℕ) : ZMod (q κ))).val = q κ / 2 :=
      ZMod.val_natCast_of_lt (by omega)
    rw [hval]
    simp [hle]
  rw [h0_eq, h1_eq]
  rw [Game.advantage]
  simp only [Game.succProbability, PMF.pure_apply]
  rw [NNReal.nnDist_eq]
  norm_num

/-- At dimension `n = 0` (`2 ≤ q κ` and zero ciphertext noise), scalar TFHE LWE cannot satisfy
asymptotic `ComputationallyIndistinguishable`. -/
theorem not_lweCt_indistinguishable_zeroDim {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin 0 → ZMod (q κ))) (hq_poly : ComputableInPolyTime q encUnary encNat)
    (hq : ∀ κ, 2 ≤ q κ) :
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
        (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ)))) := by
  intro hind
  have hneg := hind (zeroDimWordDistinguisher q) (isPPT_zeroDimWordDistinguisher hq_poly)
  have h1 : ∀ κ,
      Game.advantage
        (distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ)
          (zeroDimWordDistinguisher q κ))
        (distinguishingGame
          (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
            (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ)
          (zeroDimWordDistinguisher q κ)) = 1 := fun κ =>
    advantage_zeroDimWordDistinguisher_eq_one sLaw (hq κ)
  simp_rw [h1] at hneg
  have h0 := hneg 0
  simp only [pow_zero, one_mul] at h0
  exact absurd (tendsto_const_nhds_iff.mp h0) (by norm_num)

/-- No `Game.IndistinguishableWithin` bound with `ε κ B < 1` holds at `n = 0` (`2 ≤ q κ`). -/
theorem not_lweCt_controlWithin_zeroDim {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin 0 → ZMod (q κ))) (hq_poly : ComputableInPolyTime q encUnary encNat)
    {κ : ℕ} (hq : 2 ≤ q κ) {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hε : ∀ B, PolynomiallyBounded B.profile → ε κ B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) q sLaw (fun _ => PMF.pure 0)
          (fun κ => ((q κ / 2 : ℕ) : ZMod (q κ))) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro hind
  obtain ⟨B, hB, hw⟩ := exists_withinDistinguisherControl_zeroDimWordDistinguisher hq_poly
  have hle := hind κ B (zeroDimWordDistinguisher q) (hw κ)
  rw [advantage_zeroDimWordDistinguisher_eq_one sLaw hq] at hle
  exact not_lt_of_ge hle (hε B hB)

/-- Word-level PPT distinguisher for zero-noise binary-secret LWE at `n = 1, q = 2`: accepts iff
`mask 0 % q κ = 0 ∧ body % q κ = 1`. -/
@[expose] def zeroMaskZeroNoiseWordDistinguisher (q : ℕ → ℕ) : Distinguisher :=
  fun κ word =>
    let p := (Decoder.bits.pair Decoder.nat.list).decode word
    let mat := Decoder.nat.list.list.decode p.1
    pure (decide ((mat.getD 0 []).getD 0 1 % q κ = 0) && decide (p.2.getD 0 0 % q κ = 1))

/-- `zeroMaskZeroNoiseWordDistinguisher` is uniformly strict PPT whenever `q` is efficiently
computable in binary. -/
theorem isPPT_zeroMaskZeroNoiseWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPT encBool (zeroMaskZeroNoiseWordDistinguisher q) := by
  refine ComputableInPolyTime.isPPTOn ?_
  have hdec1 := (Decoder.bits.pair Decoder.nat.list).computableInPolyTime
  have hdec2 := Decoder.nat.list.list.computableInPolyTime
  have hmat : ComputableInPolyTime (fun p : ℕ × List Bool =>
      Decoder.nat.list.list.decode ((Decoder.bits.pair Decoder.nat.list).decode p.2).1)
      (encProd encUnary encBits) (encList (encList encNat)) :=
    hdec2.comp ((ComputableInPolyTime.fst _ _).comp (hdec1.comp (ComputableInPolyTime.snd _ _)))
  have hrow : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (Decoder.nat.list.list.decode ((Decoder.bits.pair Decoder.nat.list).decode p.2).1).getD 0 [])
      (encProd encUnary encBits) (encList encNat) := by
    polytime
  have hent : ComputableInPolyTime (fun p : ℕ × List Bool =>
      ((Decoder.nat.list.list.decode ((Decoder.bits.pair Decoder.nat.list).decode p.2).1).getD 0
        []).getD 0 1)
      (encProd encUnary encBits) encNat := by
    polytime
  have hleft : ComputableInPolyTime (fun p : ℕ × List Bool =>
      decide (((Decoder.nat.list.list.decode
        ((Decoder.bits.pair Decoder.nat.list).decode p.2).1).getD 0 []).getD 0 1 % q p.1 = 0))
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod' hent (hq.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.const 0)
  have hright : ComputableInPolyTime (fun p : ℕ × List Bool =>
      decide (((Decoder.bits.pair Decoder.nat.list).decode p.2).2.getD 0 0 % q p.1 = 1))
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod' computableInPolyTime_decodeSecondHead
        (hq.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.bool_and.comp (hleft.prod hright)

/-- `zeroMaskZeroNoiseWordDistinguisher` admits an explicit polynomially bounded
`WithinDistinguisherControl` witness. -/
theorem exists_withinDistinguisherControl_zeroMaskZeroNoiseWordDistinguisher {q : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ κ, WithinDistinguisherControl κ B (zeroMaskZeroNoiseWordDistinguisher q) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn (isPPT_zeroMaskZeroNoiseWordDistinguisher hq)

private theorem zeroMaskZeroNoiseWordDistinguisher_encodeLWECt (κ : ℕ) (ct : LWECiphertext 1 2) :
    zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) κ (encodeLWECt ct) =
      pure (decide (ct.mask 0 = 0) && decide (ct.body = 1)) := by
  unfold zeroMaskZeroNoiseWordDistinguisher encodeLWECt ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  unfold ModuleSIS.encodeMatrix SIS.encodeMatrix
  rw [Decoder.decode_enc]
  have hmat : (((List.ofFn fun r : Fin (1 * 1) =>
      List.ofFn fun c : Fin (1 * 1) =>
        (expandModuleMatrix ((lwePairToCtEquiv 1 2).symm ct).1 r c).val).getD 0 []).getD 0 1) =
      (ct.mask 0).val := by
    simp [lwePairToCtEquiv, expandModuleMatrix, rotMatrix, List.ofFn_succ, Fin.eq_zero]
  have hbody : (List.ofFn fun c : Fin (1 * 1) =>
      (flattenPolyVec ((lwePairToCtEquiv 1 2).symm ct).2 c).val).getD 0 0 = ct.body.val := by
    simp [lwePairToCtEquiv, flattenPolyVec, List.ofFn_succ, Function.uncurry]
  rw [hmat, hbody, Nat.mod_eq_of_lt (ZMod.val_lt (ct.mask 0)),
    Nat.mod_eq_of_lt (ZMod.val_lt ct.body)]
  refine congrArg pure (congrArg₂ (· && ·) ?_ ?_)
  · have h0 : ∀ x : ZMod 2, decide (x.val = 0) = decide (x = 0) := by decide
    exact h0 (ct.mask 0)
  · have h1 : ∀ y : ZMod 2, decide (y.val = 1) = decide (y = 1) := by decide
    exact h1 ct.body

/-- Exact `advantage = 1 / 2` PPT distinguishing break at `n = 1, q = 2` with uniform binary
secret `uniformBinarySecretLaw 1 2` and zero noise, distinguishing `m₀ = 0` from `m₁ = 1`. -/
theorem advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half (κ : ℕ) :
    Game.advantage
      (distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) κ))
      (distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) κ)) = 1 / 2 := by
  let D := zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) κ
  have h0_eq :
      distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) D = PMF.pure false := by
    unfold distinguishingGame Game.withSetup lweCtEnsemble lweCtLaw
    simp only [pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    change ProbComp.eval (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) κ (encodeLWECt _)) =
      PMF.pure false
    rw [zeroMaskZeroNoiseWordDistinguisher_encodeLWECt]
    have hfalse : ¬ (a 0 = 0 ∧ a ⬝ᵥ s = 1) := by
      rintro ⟨hm, hb⟩
      simp [dotProduct, hm] at hb
    simp only [shiftLWECt, lweEncrypt, add_zero]
    by_cases hm : a 0 = 0
    · have hb : a ⬝ᵥ s ≠ 1 := fun h => hfalse ⟨hm, h⟩
      simp [hm, hb]
    · simp [hm]
  have h1_succ :
      (distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
            (fun _ => PMF.pure 0) (fun _ => 1) κ) D).succProbability = 1 / 2 := by
    unfold distinguishingGame Game.withSetup Game.succProbability lweCtEnsemble lweCtLaw
    simp only [pmf_norm, PMF.bind_apply]
    have hinner : ∀ s : Fin 1 → ZMod 2,
        (∑' a : Fin 1 → ZMod 2,
          (PMF.uniformOfFintype (Fin 1 → ZMod 2)) a *
            (ProbComp.eval (D (encodeLWECt (shiftLWECt 1 (lweEncrypt s a 0))))) true) =
          (1 / 2 : ENNReal) := by
      intro s
      have hev : ∀ a : Fin 1 → ZMod 2,
          ProbComp.eval (D (encodeLWECt (shiftLWECt (1 : ZMod 2) (lweEncrypt s a 0)))) true =
            if a 0 = 0 then (1 : ENNReal) else 0 := by
        intro a
        change (ProbComp.eval (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) κ
          (encodeLWECt (shiftLWECt 1 (lweEncrypt s a 0))))) true = _
        rw [zeroMaskZeroNoiseWordDistinguisher_encodeLWECt]
        by_cases ha : a 0 = 0 <;> simp [shiftLWECt, lweEncrypt, dotProduct, ha]
      simp_rw [hev, tsum_fintype]
      let a₀ : Fin 1 → ZMod 2 := fun _ => 0
      have hsum : (∑ a : Fin 1 → ZMod 2,
          (PMF.uniformOfFintype (Fin 1 → ZMod 2)) a * (if a 0 = 0 then (1 : ENNReal) else 0)) =
          (PMF.uniformOfFintype (Fin 1 → ZMod 2)) a₀ * 1 := by
        rw [Finset.sum_eq_single a₀]
        · simp [a₀]
        · intro a _ hne
          have ha0 : a 0 ≠ 0 := fun h0 => hne (funext fun i => by fin_cases i; exact h0)
          simp [ha0]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hsum, PMF.uniformOfFintype_apply]
      norm_num
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [show (1 / 2 : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) from by norm_num]
    exact ENNReal.toNNReal_coe (1 / 2 : ℝ≥0)
  have h0_succ :
      (distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) D).succProbability = 0 := by
    rw [h0_eq]; simp [Game.succProbability]
  change Game.advantage
    (distinguishingGame
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 0) κ) D)
    (distinguishingGame
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 1) κ) D) = 1 / 2
  rw [Game.advantage, h0_succ, h1_succ, NNReal.nnDist_eq]
  norm_num

/-- At `n = 1, q = 2`, uniform binary secret, and zero noise, scalar TFHE LWE cannot satisfy
asymptotic `ComputationallyIndistinguishable`. -/
theorem not_lweCt_indistinguishable_zeroNoiseBinary :
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 1)) := by
  intro hind
  have hneg := hind (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2))
    (isPPT_zeroMaskZeroNoiseWordDistinguisher (ComputableInPolyTime.const 2))
  simp_rw [advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half] at hneg
  have h0 := hneg 0
  simp only [pow_zero, one_mul] at h0
  exact absurd (tendsto_const_nhds_iff.mp h0) (by norm_num)

/-- No `Game.IndistinguishableWithin` bound with `ε κ B < 1 / 2` holds at `n = 1, q = 2`, uniform
binary secret, and zero noise. -/
theorem not_lweCt_controlWithin_zeroNoiseBinary {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    {κ : ℕ} (hε : ∀ B, PolynomiallyBounded B.profile → ε κ B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl ε := by
  intro hind
  obtain ⟨B, hB, hw⟩ := exists_withinDistinguisherControl_zeroMaskZeroNoiseWordDistinguisher
    (ComputableInPolyTime.const 2)
  have hle := hind κ B (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2)) (hw κ)
  rw [advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half κ] at hle
  exact not_lt_of_ge hle (hε B hB)

end Cslib.Crypto.RLWE.TFHE
