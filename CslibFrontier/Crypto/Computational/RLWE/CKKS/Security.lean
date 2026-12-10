/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Eval
public import CslibFrontier.Crypto.Computational.RLWE.RankOne

/-!
# CKKS Single-Ciphertext Indistinguishability from Rank-1 Module-LWE

Formalizes concrete and asymptotic single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability for CKKS [CheonKimKimSong2017] over `Negacyclic (ZMod q) d` directly from
rank-1 Module-LWE [LyubashevskyPeikertRegev2010]:

1. **Rank-1 Module-LWE ciphertext law and concrete one-time bound (`ciphertextLaw`,
   `ciphertextLaw_eq_encrypt`, `oneTime_advantage_le`, via
   `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map`)**:
   shifting a rank-1 Module-LWE sample `(a, b) ↦ (a, b + castPoly m)` is a bijection on
   `Ciphertext d q` for any `[NeZero q]` and arbitrary secret/error distributions, bounding
   single-ciphertext distinguishing advantage between two fixed encoded plaintexts `m₀, m₁` by
   twice the rank-1 `ModuleLWE.advantage`.
2. **Asymptotic single-ciphertext indistinguishability (`encodedEnsemble`,
   `oneTime_indistinguishable_of_moduleLWEWith`, `oneTime_indistinguishable_of_moduleLWE`)**:
   instantiates the shared body-shift transport
   `Cslib.Crypto.RLWE.shiftCt_indistinguishable_uniform_of_moduleLWEWith` at `castPoly m` and
   derives `ComputationallyIndistinguishable` single-ciphertext ensembles from rank-1
   `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## Scope

All security statements here prove **single-ciphertext, fixed-two-message symmetric eavesdropping
indistinguishability** against uniform strict-PPT word distinguishers, with no public key, no
relinearization/rotation evaluation keys in the adversary view, no chosen-plaintext encryption
oracle, and no adversary message choice (not full IND-CPA). Secret and error distributions are
parameterized by the caller (`DecisionModuleLWEWith`); correctness requires short secrets/errors
whose bounds are separate from the uniform-secret specialization
`oneTime_indistinguishable_of_moduleLWE`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ciphertextLaw`, `Cslib.Crypto.RLWE.CKKS.encodedEnsemble`: ciphertext
  law and encoded ensemble, built on the shared rank-1 bridge and body shift
  `Cslib.Crypto.RLWE.shiftCt`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ciphertextLaw_eq_encrypt`,
  `Cslib.Crypto.RLWE.CKKS.oneTime_advantage_le` (with exact Module-LWE law transport given by
  `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map`).
* `Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWE`.

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017]
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010]
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Rank-1 Module-LWE Ciphertext Law and Concrete One-Time Bound -/

/-- Distribution of a CKKS ciphertext `⟨a, a * s + e + castPoly m⟩` encrypting `m`. -/
noncomputable def ciphertextLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic ℤ d) : PMF (Ciphertext d q) :=
  shiftCtLaw secretLaw errorLaw (castPoly m)

theorem ciphertextLaw_eq {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) :
    ciphertextLaw secretLaw errorLaw m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← errorLaw
      return ⟨a, a * s + e + castPoly m⟩ := by rfl

/-- `ciphertextLaw` with integer-cast errors agrees with sampling `s`, uniform `a`, and integer
error `e`, then applying `CKKS.encrypt`. -/
theorem ciphertextLaw_eq_encrypt {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic ℤ d) :
    ciphertextLaw secretLaw (errorIntLaw.map castPoly) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← errorIntLaw
      return encrypt s a m e := by
  simp only [ciphertextLaw, shiftCtLaw, encrypt_eq, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_)))
  congr 1
  ring

/-- Concrete single-ciphertext, fixed-two-message symmetric distinguishing advantage bound for CKKS
from rank-1 `ModuleLWE`, valid for any modulus `q` and arbitrary secret/error distributions. -/
theorem oneTime_advantage_le {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic ℤ d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₀) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₁) (pairToCtEquiv d q (A, b)))) :=
  shiftCt_oneTime_advantage_le secretLaw errorLaw (castPoly m₀) (castPoly m₁) D

/-! ### Asymptotic Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

/-- Encoded CKKS ciphertext ensemble encrypting integer plaintext family `m κ` at security
parameter `κ`. -/
noncomputable def encodedEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

theorem encodedEnsemble_eq (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) :
    encodedEnsemble d q secret error m κ =
      (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext := by rfl

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of CKKS from
rank-1 `DecisionModuleLWEWith` for any two poly-time computable encoded plaintext families
`m₀, m₁`. -/
theorem oneTime_indistinguishable_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₀ κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₁ κ)))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) :=
  shiftCtLaw_indistinguishable_of_moduleLWEWith d q hlwe
    (fun κ => castPoly (q := q κ) (m₀ κ)) (fun κ => castPoly (q := q κ) (m₁ κ)) hq hm₀ hm₁

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of CKKS from
rank-1 `DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem oneTime_indistinguishable_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₀ κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₁ κ)))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  oneTime_indistinguishable_of_moduleLWEWith d q _ _ m₀ m₁ hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

end Cslib.Crypto.RLWE.CKKS
