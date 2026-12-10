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
public import CslibFrontier.Crypto.Computational.RLWE.RankOne

import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime

/-!
# BFV Single-Ciphertext Indistinguishability from Rank-1 Module-LWE and Circular Security

Formalizes concrete and asymptotic single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability for the Brakerski–Fan–Vercauteren (BFV) scale-invariant Ring-LWE FHE scheme
over `Negacyclic (ZMod q) d`:

1. **Rank-1 Module-LWE ciphertext law and concrete one-time bound** (`ciphertextLaw`,
   `ciphertextLaw_eq_encrypt`, `oneTime_advantage_le`, via the shared Module-LWE transport
   `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map`): shifting
   a rank-1 Module-LWE sample `(a, b) ↦ (a, b + Δ • m)` is a bijection on `Ciphertext d q` for
   **any** `[NeZero q]` (with no coprimality requirement between `t` and `q`, covering power-of-two
   moduli `q = 2^k` and `t = 2`), bounding single-ciphertext distinguishing advantage between two
   fixed plaintexts `m₀, m₁` by twice the rank-1 `ModuleLWE.advantage`.
2. **Asymptotic single-ciphertext indistinguishability from `DecisionModuleLWEWith` /
   `DecisionModuleLWE`** (`encodedEnsemble`, `oneTime_indistinguishable_of_moduleLWEWith`,
   `oneTime_indistinguishable_of_moduleLWE`): instantiates the shared body-shift transport
   `Cslib.Crypto.RLWE.shiftCt_indistinguishable_uniform_of_moduleLWEWith` at `Δ • m` and derives
   `ComputationallyIndistinguishable` single-ciphertext ensembles for fixed deterministic plaintext
   families `m₀, m₁`.
3. **Explicit relinearization circular security** (shared `Cslib.Crypto.RLWE.kskLaw`,
   `withRelinKeyLaw`, `withUniformRelinKeyLaw`, `relin_oneTime_advantage_le`, `CircularSecure`,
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

* `Cslib.Crypto.RLWE.BFV.scalePlain`, `Cslib.Crypto.RLWE.BFV.ciphertextLaw`,
  `Cslib.Crypto.RLWE.BFV.encodedEnsemble`: scaled plaintext, ciphertext law, and encoded
  ensemble, built on the shared rank-1 bridge and body shift `Cslib.Crypto.RLWE.shiftCt`.
* `Cslib.Crypto.RLWE.BFV.withRelinKeyLaw`, `Cslib.Crypto.RLWE.BFV.withUniformRelinKeyLaw`,
  `Cslib.Crypto.RLWE.BFV.encodeRelinAndSample`,
  `Cslib.Crypto.RLWE.BFV.circularRealEnsemble`, `Cslib.Crypto.RLWE.BFV.circularIdealEnsemble`,
  `Cslib.Crypto.RLWE.BFV.CircularSecure`, `Cslib.Crypto.RLWE.BFV.relinEncodedEnsemble`: unscaled
  relinearization-key laws and the novel circular-security assumption.

## Main results

* `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_encrypt`,
  `Cslib.Crypto.RLWE.BFV.oneTime_advantage_le`:
  encryption-law bridge (using `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map` for Module-LWE
  law transport) and concrete single-ciphertext advantage bound.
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

/-- Scaled plaintext embedding `Δ • castPoly (plainLift m)` in `Negacyclic (ZMod q) d`. -/
@[expose] def scalePlain {d q t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic (ZMod q) d :=
  (delta q t : ZMod q) • castPoly (plainLift m)

/-- Distribution of a BFV ciphertext `(a, a * s + e + Δ • m)` encrypting `m`. -/
@[expose] noncomputable def ciphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) :=
  shiftCtLaw secretLaw errorLaw (scalePlain (q := q) m)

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
  simp only [ciphertextLaw, shiftCtLaw, encrypt, scalePlain, pmf_norm, map_add]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure ?_)))
  congr 1
  ext i
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, coeffs_mapPoly, Int.coe_castRingHom,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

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
        D (shiftCt (scalePlain (q := q) m₁) (pairToCtEquiv d q (A, b)))) :=
  shiftCt_oneTime_advantage_le secretLaw errorLaw
    (scalePlain (q := q) m₀) (scalePlain (q := q) m₁) D

/-! ### Asymptotic Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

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
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) :=
  shiftCtLaw_indistinguishable_of_moduleLWEWith d q hlwe
    (fun κ => scalePlain (q := q κ) (m₀ κ)) (fun κ => scalePlain (q := q κ) (m₁ κ)) hq hm₀ hm₁

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of BFV from
rank-1 `DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem oneTime_indistinguishable_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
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
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    (hcirc : CircularSecure d q b ℓ secret error) :
    ComputationallyIndistinguishable (relinEncodedEnsemble d q t b ℓ secret error m₀)
      (relinEncodedEnsemble d q t b ℓ secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => coeffResidues (scalePlain (q := q κ) (m κ))) encUnary (encList encNat)) :
      ComputationallyIndistinguishable (relinEncodedEnsemble d q t b ℓ secret error m)
        (circularIdealEnsemble d q ℓ) := by
    let post : ℕ → List Bool → List Bool := fun κ word =>
      let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
      encProd encBits encBits
        (pair.1, shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) pair.2)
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
      rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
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
