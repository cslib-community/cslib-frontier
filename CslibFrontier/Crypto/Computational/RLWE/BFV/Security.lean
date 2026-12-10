/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# BFV Single-Ciphertext Indistinguishability from Rank-1 Module-LWE and Circular Security

Formalizes concrete and asymptotic single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability for the Brakerski–Fan–Vercauteren (BFV) scale-invariant Ring-LWE FHE scheme
over `Negacyclic (ZMod q) d`:

1. **Rank-1 Module-LWE ciphertext law and concrete one-time bound** (`ciphertextLaw`,
   `ciphertextLaw_eq_encrypt`, `ciphertextLaw_eq_moduleLWE_map`, `oneTime_advantage_le`): shifting
   a rank-1 Module-LWE sample `(a, b) ↦ (a, b + Δ • m)` is a bijection on `Ciphertext d q` for
   **any** `[NeZero q]` (with no coprimality requirement between `t` and `q`, covering power-of-two
   moduli `q = 2^k` and `t = 2`), bounding single-ciphertext distinguishing advantage between two
   fixed plaintexts `m₀, m₁` by twice the rank-1 `ModuleLWE.advantage`.
2. **Asymptotic single-ciphertext indistinguishability from `DecisionModuleLWEWith` /
   `DecisionModuleLWE`** (`scaledMsgCoeffs`, `encodeCiphertext`, `encodedEnsemble`,
   `oneTime_indistinguishable_of_moduleLWEWith`, `oneTime_indistinguishable_of_moduleLWE`):
   realizes ciphertext shifting on `ModuleLWE.encodeSample` words in strict polynomial time
   (`ComputableInPolyTime`) and derives `ComputationallyIndistinguishable` single-ciphertext
   ensembles for fixed deterministic plaintext families `m₀, m₁`.
3. **Explicit relinearization circular security** (`kskLaw`, `withRelinKeyLaw`,
   `withUniformRelinKeyLaw`, `relin_oneTime_advantage_le`, `CircularSecure`,
   `relin_oneTime_indistinguishable_of_circularSecure`): separates the concrete four-hop joint
   `(rlk, ct)` distinguishing advantage into circular-security and Module-LWE terms, and states the
   novel library assumption `CircularSecure` for unscaled relinearization keys (`s^2 → s`) together
   with the asymptotic single-ciphertext indistinguishability step.

## Scope

All security statements here prove **single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability** (and joint `(rlk, ct)` single-ciphertext indistinguishability under
`CircularSecure`) against uniform strict-PPT word distinguishers, with no public key, no chosen-
plaintext encryption oracle, and no adversary message choice (not full IND-CPA). Arbitrary
secret/error laws are parameterized by the caller (matching `DecisionModuleLWEWith`), and
correctness requires short secrets/errors whose bounds are separate from the uniform-secret
specialization `oneTime_indistinguishable_of_moduleLWE`. Primary paper PDFs were not locally
inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.pairToCtEquiv`, `Cslib.Crypto.RLWE.BFV.shiftCt`: rank-1 Module-LWE pair
  identification and ciphertext shift.
* `Cslib.Crypto.RLWE.BFV.polyLaw`, `Cslib.Crypto.RLWE.BFV.scalePlain`,
  `Cslib.Crypto.RLWE.BFV.uniformCiphertext`, `Cslib.Crypto.RLWE.BFV.ciphertextLaw`: ciphertext
  distributions over `Ciphertext d q`.
* `Cslib.Crypto.RLWE.BFV.scaledMsgCoeffs`, `Cslib.Crypto.RLWE.BFV.encodeCiphertext`,
  `Cslib.Crypto.RLWE.BFV.encodedEnsemble`: canonical word-level ciphertext encodings and ensembles.
* `Cslib.Crypto.RLWE.BFV.kskLaw`, `Cslib.Crypto.RLWE.BFV.uniformKSK`,
  `Cslib.Crypto.RLWE.BFV.withRelinKeyLaw`, `Cslib.Crypto.RLWE.BFV.withUniformRelinKeyLaw`,
  `Cslib.Crypto.RLWE.BFV.encodeKSK`, `Cslib.Crypto.RLWE.BFV.encodeRelinAndSample`,
  `Cslib.Crypto.RLWE.BFV.circularRealEnsemble`, `Cslib.Crypto.RLWE.BFV.circularIdealEnsemble`,
  `Cslib.Crypto.RLWE.BFV.CircularSecure`, `Cslib.Crypto.RLWE.BFV.relinEncodedEnsemble`: unscaled
  relinearization-key laws and the novel circular-security assumption.

## Main results

* `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_encrypt`,
  `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.BFV.uniform_map_shiftCt`, `Cslib.Crypto.RLWE.BFV.oneTime_advantage_le`:
  encryption-law bridge, exact Module-LWE law transport, and concrete single-ciphertext advantage
  bound.
* `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_moduleLWE`: asymptotic single-ciphertext
  symmetric indistinguishability from rank-1 `DecisionModuleLWEWith` and `DecisionModuleLWE`.
* `Cslib.Crypto.RLWE.BFV.relin_oneTime_advantage_le`,
  `Cslib.Crypto.RLWE.BFV.relin_oneTime_indistinguishable_of_circularSecure`: concrete four-hop
  joint `(rlk, ct)` advantage bound and asymptotic step under `CircularSecure`.

## References

Background references for BFV security and circular-security assumptions (primary PDFs were not
locally inspected for internal theorem/section locators):

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Rank-1 Module-LWE Bridge and Concrete Single-Ciphertext Indistinguishability -/

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `Ciphertext d q`. -/
@[expose] def pairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ Ciphertext d q where
  toFun p := ⟨Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)⟩
  invFun ct := (Matrix.of fun _ _ => ct.mask.coeffs, fun _ => ct.body.coeffs)
  left_inv p := Prod.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl)
    (funext fun i => by fin_cases i; rfl)
  right_inv _ := rfl

@[simp] theorem pairToCtEquiv_apply (d q : ℕ)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    pairToCtEquiv d q p = ⟨Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)⟩ := rfl

/-- Shift an RLWE ciphertext `(mask, body)` by a scaled message `m_scaled`:
`(mask, body) ↦ (mask, body + m_scaled)`. -/
@[expose] def shiftCt {d q : ℕ} (m_scaled : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Ciphertext d q :=
  ⟨ct.mask, ct.body + m_scaled⟩

private def shiftCtEquiv {d q : ℕ} (m_scaled : Negacyclic (ZMod q) d) :
    Ciphertext d q ≃ Ciphertext d q where
  toFun := shiftCt m_scaled
  invFun ct := ⟨ct.mask, ct.body - m_scaled⟩
  left_inv ct := by simp [shiftCt]
  right_inv ct := by simp [shiftCt]

private def shiftSample {d q : ℕ} (m_scaled : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (shiftCt m_scaled (pairToCtEquiv d q p))

/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev polyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) :=
  L.map fun v => Negacyclic.ofCoeffs (v 0)

/-- Scaled plaintext embedding `Δ • castPoly (plainLift m)` in `Negacyclic (ZMod q) d`. -/
@[expose] def scalePlain {d q t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic (ZMod q) d :=
  (delta q t : ZMod q) • castPoly (plainLift m)

/-- Uniform distribution over `Ciphertext d q`. -/
@[expose] noncomputable def uniformCiphertext (d q : ℕ) [NeZero q] : PMF (Ciphertext d q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun p => ⟨p.1, p.2⟩

/-- Distribution of a BFV ciphertext `(a, a * s + e + Δ • m)` encrypting `m`. -/
@[expose] noncomputable def ciphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) := do
  let s ← secretLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return ⟨a, a * s + e + scalePlain (q := q) m⟩

/-- `ciphertextLaw` with integer-cast errors agrees with sampling `s`, uniform `a`, and integer
error `v`, then applying `BFV.encrypt`. -/
theorem ciphertextLaw_eq_encrypt {d q t : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw (errorIntLaw.map castPoly) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let v ← errorIntLaw
      return encrypt t s a v m := by
  simp only [ciphertextLaw, encrypt, scalePlain, pmf_norm, map_add]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure ?_)))
  congr 1
  ext i
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, coeffs_mapPoly, Int.coe_castRingHom,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

private theorem uniform_map_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
  let eMat : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun A => Negacyclic.ofCoeffs (A 0 0)
      invFun := fun a => Matrix.of fun _ _ => a.coeffs
      left_inv := fun A => Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  exact PMF.uniformOfFintype_map_equiv eMat

private theorem ofCoeffs_sample_one {d q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (s e : Fin 1 → Fin d → ZMod q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
  ext i
  simp [ModuleLWE.sample, moduleSISMap]

private theorem uniform_map_shiftSample {d q : ℕ} [NeZero q]
    (m_scaled : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (shiftSample m_scaled) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (shiftCtEquiv m_scaled)).trans (pairToCtEquiv d q).symm)

/-- BFV-to-ModuleLWE law identity: pushing forward rank-1 `ModuleLWE.sampleLaw` through
`(a, b) ↦ (a, b + Δ • m)` yields `ciphertextLaw` for any modulus `q` (no coprimality needed). -/
theorem ciphertextLaw_eq_moduleLWE_map {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic (ZMod t) d) :
    ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q p)) := by
  unfold ciphertextLaw ModuleLWE.sampleLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← uniform_map_mat, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]

/-- Pushing forward a uniform rank-1 pair under `shiftCt m_scaled` yields `uniformCiphertext`. -/
theorem uniform_map_shiftCt {d q : ℕ} [NeZero q] (m_scaled : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => shiftCt m_scaled (pairToCtEquiv d q p)) =
      uniformCiphertext d q := by
  unfold uniformCiphertext
  let eProd : Ciphertext d q ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d :=
    { toFun := fun ct => (ct.mask, ct.body)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  relabel_uniform ((pairToCtEquiv d q).trans ((shiftCtEquiv m_scaled).trans eProd))

/-- Concrete single-ciphertext, fixed-two-message symmetric distinguishing advantage bound for BFV
from rank-1 `ModuleLWE`, valid for any modulus `q` (including powers of two `q = 2^k` with
`t = 2`). -/
theorem oneTime_advantage_le {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (scalePlain (q := q) m₀) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (scalePlain (q := q) m₁) (pairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic (ZMod t) d) :
      (ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q (A, b)))) := by
    rw [ciphertextLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw]
    pmf_swap
  have hhop (m : Negacyclic (ZMod t) d) :
      Game.advantage
          (ModuleLWE.realGame secretLaw errorLaw (fun A b =>
            D (shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q (A, b)))))
          ((uniformCiphertext d q).bind fun ct => ProbComp.eval (D ct)) ≤
        ModuleLWE.advantage secretLaw errorLaw (fun A b =>
          D (shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q (A, b)))) := by
    have hrand : (uniformCiphertext d q).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q (A, b)))) := by
      rw [← uniform_map_shiftCt (scalePlain (q := q) m), PMF.bind_map, ModuleLWE.randomGame_eq]
      rfl
    rw [hrand]
    exact le_rfl
  rw [hgame m₀, hgame m₁]
  game_trans using [hhop m₀, hhop m₁]

/-! ### Asymptotic Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

/-- Canonical residue list of `scalePlain (q := q) m` for rank-1 `flattenPolyVec`. -/
@[expose] def scaledMsgCoeffs {d t : ℕ} (q : ℕ) (m : Negacyclic (ZMod t) d) : List ℕ :=
  List.ofFn fun c : Fin (1 * d) =>
    (flattenPolyVec (fun _ : Fin 1 => (scalePlain (q := q) m).coeffs) c).val

private def shiftWord (q : ℕ) (mScaledCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let shiftedB := (List.range p.2.length).map fun idx =>
    (p.2.getD idx 0 + mScaledCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (p.1, shiftedB)

private theorem shiftWord_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    shiftWord q (scaledMsgCoeffs q m) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (shiftSample (scalePlain (q := q) m) p) := by
  rcases p with ⟨A, b⟩
  let m_sc : Negacyclic (ZMod q) d := scalePlain (q := q) m
  unfold shiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · refine congrArg ModuleSIS.encodeMatrix (Matrix.ext fun i j => ?_)
    fin_cases i
    fin_cases j
    rfl
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, scaledMsgCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (shiftSample m_sc (A, b)).2 ⟨c, hc'⟩ =
        flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec (fun _ : Fin 1 => m_sc.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, shiftSample,
        shiftCt, pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]
      rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show (((flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_sc.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_sc.coeffs) ⟨c, hc'⟩ by simp [Nat.cast_add])

private theorem computableInPolyTime_shiftWord
    {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => shiftWord (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  unfold shiftWord
  have hshiftedB : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range
            ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.length).map
          fun idx =>
            (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.getD idx 0 +
              (mCoeffs p.1).getD idx 0) % q p.1)
      (encProd encUnary encBits) (encList encNat) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  polytime

/-- Canonical word-level encoding of a BFV ciphertext via `ModuleLWE.encodeSample`. -/
@[expose] def encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample ((pairToCtEquiv d q).symm ct)

/-- Encoded BFV ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
@[expose] noncomputable def encodedEnsemble (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of BFV from
rank-1 `DecisionModuleLWEWith`: shifting `(a, a * s + e) ↦ (a, a * s + e + Δ • m)` in polynomial
time requires no coprimality between `t κ` and `q κ` and yields `ComputationallyIndistinguishable`
ciphertext ensembles for any two poly-time computable scaled plaintext families `m₀, m₁`. -/
theorem oneTime_indistinguishable_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => scaledMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => scaledMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => scaledMsgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    have hmap := (DecisionModuleLWEWith.encoded hlwe).map
      (f := fun κ word => shiftWord (q κ) (scaledMsgCoeffs (q κ) (m κ)) word)
      (@computableInPolyTime_shiftWord q (fun κ => scaledMsgCoeffs (q κ) (m κ)) hq hm)
    have hL : (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
          (shiftWord (q κ) (scaledMsgCoeffs (q κ) (m κ)))) =
        encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m :=
      funext fun κ => by
        rw [ModuleLWE.realEnsemble, encodedEnsemble, ciphertextLaw_eq_moduleLWE_map,
          PMF.map_comp, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext (shiftWord_encodeSample (m κ)))
    have hR : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
          (shiftWord (q κ) (scaledMsgCoeffs (q κ) (m κ)))) =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q := funext fun κ => by
      rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
        show (shiftWord (q κ) (scaledMsgCoeffs (q κ) (m κ)) ∘ ModuleLWE.encodeSample) =
          (ModuleLWE.encodeSample ∘ shiftSample (scalePlain (q := q κ) (m κ))) from
          funext fun p => shiftWord_encodeSample (m κ) p,
        ← PMF.map_comp, uniform_map_shiftSample (scalePlain (q := q κ) (m κ))]
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of BFV from
rank-1 `DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem oneTime_indistinguishable_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => scaledMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => scaledMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  oneTime_indistinguishable_of_moduleLWEWith d q t _ _ m₀ m₁ hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### Explicit BFV Relinearization Circular Security -/

/-- Distribution of an unscaled BFV KSK encrypting `2^(j * b) • s_in` under secret `s`
(no `t` factor on errors). -/
@[expose] noncomputable def kskLaw {d q : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (errorLaw : PMF (Negacyclic (ZMod q) d))
    (s s_in : Negacyclic (ZMod q) d) : PMF (KeySwitchKey d q ℓ) :=
  (PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorLaw
    return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

/-- Uniform distribution over `KeySwitchKey d q ℓ`. -/
@[expose] noncomputable def uniformKSK (d q ℓ : ℕ) [NeZero q] : PMF (KeySwitchKey d q ℓ) :=
  (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

/-- Joint distribution of an unscaled BFV relinearization key (`s^2 → s`) paired with a BFV
encryption of `m` under the same secret `s`. -/
@[expose] noncomputable def withRelinKeyLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (KeySwitchKey d q ℓ × Ciphertext d q) := do
  let s ← secretLaw
  let rlk ← kskLaw ℓ b errorLaw s (s ^ 2)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return (rlk, ⟨a, a * s + e + scalePlain (q := q) m⟩)

/-- Hybrid joint distribution with an independent uniform relinearization key. -/
@[expose] noncomputable def withUniformRelinKeyLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic (ZMod t) d) :
    PMF (KeySwitchKey d q ℓ × Ciphertext d q) := do
  let rlk ← uniformKSK d q ℓ
  let ct ← ciphertextLaw secretLaw errorLaw m
  return (rlk, ct)

/-- Four-hop concrete single-ciphertext BFV distinguishing advantage bound with an unscaled
relinearization key: separates circular-security advantage (decoupling `rlk(s)` from `s`) from
rank-1 `ModuleLWE` advantage. -/
theorem relin_oneTime_advantage_le {d q t ℓ : ℕ} [NeZero q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : KeySwitchKey d q ℓ × Ciphertext d q → ProbComp Bool) :
    let evalD (p : PMF (KeySwitchKey d q ℓ × Ciphertext d q)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG m := evalD (withRelinKeyLaw ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m)
    let unifG m := evalD (withUniformRelinKeyLaw ℓ (polyLaw secretLaw) (polyLaw errorLaw) m)
    let D_lwe m A b_vec := do
      let raw ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
      D (⟨fun j => ⟨(raw j).1, (raw j).2⟩⟩,
        shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q (A, b_vec)))
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifG m₀) + Game.advantage (realG m₁) (unifG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let secP := polyLaw secretLaw
  let errP := polyLaw errorLaw
  let evalD (p : PMF (KeySwitchKey d q ℓ × Ciphertext d q)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_unif (ct : Ciphertext d q) : ProbComp Bool := do
    let raw ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
    D (⟨fun j => ⟨(raw j).1, (raw j).2⟩⟩, ct)
  have hhyb_eq (m : Negacyclic (ZMod t) d) :
      evalD (withUniformRelinKeyLaw ℓ secP errP m) =
        (ciphertextLaw secP errP m).bind fun ct => ProbComp.eval (D_unif ct) := by
    simp only [evalD, withUniformRelinKeyLaw, uniformKSK, D_unif, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  have hmid := oneTime_advantage_le secretLaw errorLaw m₀ m₁ D_unif
  rw [← hhyb_eq m₀, ← hhyb_eq m₁] at hmid
  have hchain : Game.advantage (evalD (withRelinKeyLaw ℓ b secP errP m₀))
      (evalD (withRelinKeyLaw ℓ b secP errP m₁)) ≤
      Game.advantage (evalD (withRelinKeyLaw ℓ b secP errP m₀))
        (evalD (withUniformRelinKeyLaw ℓ secP errP m₀)) +
      (ModuleLWE.advantage secretLaw errorLaw (fun A b_vec =>
          D_unif (shiftCt (scalePlain (q := q) m₀) (pairToCtEquiv d q (A, b_vec)))) +
       ModuleLWE.advantage secretLaw errorLaw (fun A b_vec =>
          D_unif (shiftCt (scalePlain (q := q) m₁) (pairToCtEquiv d q (A, b_vec))))) +
      Game.advantage (evalD (withRelinKeyLaw ℓ b secP errP m₁))
        (evalD (withUniformRelinKeyLaw ℓ secP errP m₁)) := by
    game_trans [evalD (withUniformRelinKeyLaw ℓ secP errP m₀),
      evalD (withUniformRelinKeyLaw ℓ secP errP m₁)] using [le_rfl, hmid, le_rfl]
  exact hchain.trans_eq (by ac_rfl)

/-- Canonical encoding of a BFV key-switching key `ksk : KeySwitchKey d q ℓ`. -/
@[expose] def encodeKSK {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) : List Bool :=
  encList encBits (List.ofFn fun j : Fin ℓ => encodeCiphertext (ksk.entries j))

/-- Canonical encoding of `(rlk, sampleWord)`. -/
@[expose] def encodeRelinAndSample {d q ℓ : ℕ} (rlk : KeySwitchKey d q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encProd encBits encBits (encodeKSK rlk, sampleWord)

/-- Real BFV circular-security ensemble: unscaled `rlk(s)` paired with `(a, a * s + e)`. -/
@[expose] noncomputable def circularRealEnsemble (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secret κ
  let sP := Negacyclic.ofCoeffs (s 0)
  let rlk ← kskLaw (ℓ κ) (b κ) (polyLaw (error κ)) sP (sP ^ 2)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
  let e ← error κ
  return encodeRelinAndSample rlk (ModuleLWE.encodeSample (A, ModuleLWE.sample A s e))

/-- Ideal BFV circular-security ensemble: uniform `rlk` paired with uniform `(a, u)`. -/
@[expose] noncomputable def circularIdealEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) := do
  let rlk ← uniformKSK (d κ) (q κ) (ℓ κ)
  let p ← PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ)))
  return encodeRelinAndSample rlk (ModuleLWE.encodeSample p)

/-- Explicit BFV circular-security assumption for unscaled relinearization keys (`s^2 → s`),
stating `ComputationallyIndistinguishable` between `circularRealEnsemble` and
`circularIdealEnsemble`. This assumption is novel to this library: it packages the joint
pseudorandomness of an unscaled gadget key-switching key for `s^2` together with a rank-1
Module-LWE sample under the same secret `s`, against uniform strict-PPT word distinguishers.
Dropping the relinearization key implies rank-1 `DecisionModuleLWEWith`; unlike
`Encryption.CircularSecure` (bitwise key self-encryption), it covers quadratic key-switching keys
used by BFV relinearization and is plausible for standard nondegenerate RLWE parameter families. -/
@[expose] def CircularSecure (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (circularRealEnsemble d q b ℓ secret error)
    (circularIdealEnsemble d q ℓ)

/-- Encoded joint ensemble of BFV relinearization key `rlk` and encryption of `m`. -/
@[expose] noncomputable def relinEncodedEnsemble (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (withRelinKeyLaw (ℓ κ) (b κ) (polyLaw (secret κ))
    (polyLaw (error κ)) (m κ)).map fun x => encodeRelinAndSample x.1 (encodeCiphertext x.2)

/-- Step deriving asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability
with an unscaled BFV relinearization key from `CircularSecure`: the joint encoded distributions
`(rlk, ct(m₀))` and `(rlk, ct(m₁))` are `ComputationallyIndistinguishable`. -/
theorem relin_oneTime_indistinguishable_of_circularSecure (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => scaledMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => scaledMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hcirc : CircularSecure d q b ℓ secret error) :
    ComputationallyIndistinguishable (relinEncodedEnsemble d q t b ℓ secret error m₀)
      (relinEncodedEnsemble d q t b ℓ secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => scaledMsgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable (relinEncodedEnsemble d q t b ℓ secret error m)
        (circularIdealEnsemble d q ℓ) := by
    let post : ℕ → List Bool → List Bool := fun κ word =>
      let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
      encProd encBits encBits (pair.1, shiftWord (q κ) (scaledMsgCoeffs (q κ) (m κ)) pair.2)
    have hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
        (encProd encUnary encBits) encBits := by
      have hsw := computableInPolyTime_shiftWord hq hm
      dsimp only [post]
      polytime
    have hpost_apply (κ : ℕ) (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ))
        (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
        post κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
          encodeRelinAndSample rlk (ModuleLWE.encodeSample
            (shiftSample (scalePlain (q := q κ) (m κ)) p)) := by
      simp only [post, encodeRelinAndSample, Decoder.decode_enc, shiftWord_encodeSample]
    have hmap := hcirc.map (f := post) hpost
    have hL : (fun κ => (circularRealEnsemble d q b ℓ secret error κ).map (post κ)) =
        relinEncodedEnsemble d q t b ℓ secret error m := funext fun κ => by
      unfold circularRealEnsemble relinEncodedEnsemble withRelinKeyLaw
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk => ?_))
      rw [← uniform_map_mat, PMF.bind_map]
      dsimp only [Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun A =>
        congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
      rw [hpost_apply]
      refine congrArg (encodeRelinAndSample rlk)
        (congrArg ModuleLWE.encodeSample (congrArg (pairToCtEquiv (d κ) (q κ)).symm ?_))
      simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]
    have hR : (fun κ => (circularIdealEnsemble d q ℓ κ).map (post κ)) =
        circularIdealEnsemble d q ℓ := funext fun κ => by
      unfold circularIdealEnsemble
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun rlk => ?_)
      conv_rhs => rw [← uniform_map_shiftSample (scalePlain (q := q κ) (m κ)), PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun p => congrArg PMF.pure (hpost_apply κ rlk p))
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

end Cslib.Crypto.RLWE.BFV
