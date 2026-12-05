/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup
public import CslibFrontier.Crypto.Computational.Encryption.StageTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.FourHop

/-!
# Concrete security for Cramer–Shoup encryption

This module gives a concrete `(t, q, ε)` single-challenge IND-CCA2 (1CCA) bound for
Multiplicative Cramer–Shoup encryption in the framework of `Game.IndistinguishableWithin`, from a
concrete DDH bound against step-bounded distinguishers and a concrete collision-resistance bound
against step-bounded collision finders, and recovers the asymptotic theorem
`DDH.cramerShoupMsgIdealINDCCA2` from the concrete premises.

An adversary is measured by a resource tuple `r = (T_D, T_C, q₁, q₂)`
(`WithinCramerShoupResources`): it makes at most `q₁` decryption queries before and at most `q₂`
after the challenge on honest runs, the DDH reductions `cramerShoupMsgToDDHDistinguisher` built from
it run within step profile `T_D`, and the collision finders `cramerShoupMsgToCollisionFinder` built
from it run within step profile `T_C`. The time of these reductions is the adversary's time plus the
simulation of the decryption oracle with the secret key; the library has no explicit step-count
simulation of oracle interpretation, so their step profiles are part of the resource tuple. The
bound is that of [BonehShoup2023], equation (12.19), in the two-run single-bit form:

  `Adv_1CCA(A) ≤ 2 * ε_DDH n T_D + 2 * ε_CR n T_C + (2 * q₁ + 2 * q₂ + 2) / m n + 42 / 2 ^ n`,

where `m n` lower-bounds the group order and `42 / 2 ^ n` is the loss of the `sampleModNat`
exponent draws inside the reductions. For the native strict-PPT scheme over a keyed hash, the bound
grows by `16 / 2 ^ n` (`indcca2Within_cramerShoup`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHProfile`: concrete step-profile predicate on DDH
  distinguishers.
* `Cslib.Crypto.WithinCollisionProfile`: concrete step-profile predicate on collision finders.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinCramerShoupResources`: the `(T_D, T_C, q₁, q₂)`
  resource predicate on 1CCA adversaries.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2Within_cramerShoupMsgCCA2Game`: concrete
  `(t, q, ε)` 1CCA security of the ideal-sampling game.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcca2Within_cramerShoup`: concrete `(t, q, ε)` 1CCA security
  of the native strict-PPT scheme `(cramerShoupKeyGenProb, cramerShoupEncryptProb,
  cramerShoupDecryptOpt)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddh_of_ddhWithin`,
  `Cslib.Crypto.collisionResistantForOn_of_succWithin`: concrete premises with negligible error
  imply the asymptotic premises.
* `Cslib.Crypto.PrimeOrderGroupFamily.cramerShoupMsgIdealINDCCA2_of_concrete`: asymptotic recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 12.5.3,
  Theorem 12.9 and equation (12.19), printed pp. 489–493, and Exercise 12.27, printed pp. 521–522.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- A collision finder runs within the step profile `T` of its encoded input
`encProd encUnary encParam (n, d)`. -/
abbrev WithinCollisionProfile {Param : Type} (encParam : Param ↪ List Bool) (n : ℕ) (T : ℕ → ℕ)
    (finder : CollisionFinderFor Param) : Prop :=
  WithinStepProfile (encProd encUnary encParam) (encProd encBits encBits) n T
    (fun p => finder p.1 p.2)

/-- Concrete collision resistance against step-profile collision finders, with a success bound
negligible along every polynomial profile, implies asymptotic `CollisionResistantForOn`. -/
theorem collisionResistantForOn_of_succWithin {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)] {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d} {valid : ℕ → Param → List Bool → Bool}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hCR : Game.SuccWithin (collisionGameFor setup H valid) (WithinCollisionProfile encParam) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    CollisionResistantForOn encParam setup H valid :=
  indistinguishable_of_withinStepProfile
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr hCR) hneg

namespace PrimeOrderGroupFamily

open Encryption Game

variable (F : PrimeOrderGroupFamily)

/-- A DDH distinguisher runs within the step profile `T` of its encoded input `F.encDDHInput`. -/
abbrev WithinDDHProfile (n : ℕ) (T : ℕ → ℕ) (distinguisher : F.DDHDistinguisher) : Prop :=
  WithinStepProfile F.encDDHInput encBool n T fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

variable {F} in
/-- Concrete DDH against step-profile distinguishers, with an advantage bound negligible along every
polynomial profile, implies the asymptotic DDH assumption `F.DDH setup`. -/
theorem ddh_of_ddhWithin {setup : ℕ → PMF F.Desc} {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHProfile ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    F.DDH setup :=
  indistinguishable_of_withinStepProfile hDDH hneg

/-- Concrete resources `r = (T_D, T_C, q₁, q₂)` of a 1CCA adversary against Multiplicative
Cramer–Shoup at parameter `n`: honest Phase 1 and Phase 2 decryption-query bounds `q₁` and `q₂`,
and step profiles `T_D` and `T_C` of the DDH reductions and collision finders built from it, for
both challenge bits. -/
def WithinCramerShoupResources (hasAD : Bool) {Msg AD : Type}
    (encodeMsg : F.Desc × Msg → List Bool) (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool) (n : ℕ) (r : (ℕ → ℕ) × (ℕ → ℕ) × ℕ × ℕ)
    (adversary : ADCCA2AdversaryOf Msg AD) : Prop :=
  match r with
  | (T_D, T_C, q₁, q₂) =>
    F.HonestPhase1QueryBound setup adversary n q₁ ∧
    F.HonestPhase2QueryBound hasAD encodeAD setup H isElem adversary n q₂ ∧
    (∀ bit, F.WithinDDHProfile n T_D
      (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary bit)) ∧
    ∀ bit, WithinCollisionProfile F.encDesc n T_C
      (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary bit)

/-- The explicit concrete 1CCA error for resources `r = (T_D, T_C, q₁, q₂)`, DDH error `εD`,
collision error `εC`, and group-order lower bound `m`. -/
noncomputable def cramerShoupConcreteError (εD εC : ℕ → (ℕ → ℕ) → ℝ≥0) (m : ℕ → ℕ) (n : ℕ)
    (r : (ℕ → ℕ) × (ℕ → ℕ) × ℕ × ℕ) : ℝ≥0 :=
  match r with
  | (T_D, T_C, q₁, q₂) =>
    2 * εD n T_D + 2 * εC n T_C + ((2 * q₁ + 2 * q₂ + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) + 42 / 2 ^ n

/-- **Concrete `(t, q, ε)` 1CCA security of the ideal-sampling Cramer–Shoup game** (after
[BonehShoup2023], Theorem 12.9, equation (12.19), and Exercise 12.27). If every DDH distinguisher
with step profile `T` has advantage at most `εD n T`, every collision finder for the well-formed
hash inputs with step profile `T` succeeds with probability at most `εC n T`, and every supported
group at parameter `n` has order at least `m n > 0`, then every adversary with resources
`(T_D, T_C, q₁, q₂)` has 1CCA advantage in `cramerShoupMsgCCA2Game` at most
`cramerShoupConcreteError εD εC m n (T_D, T_C, q₁, q₂)`. -/
theorem indcca2Within_cramerShoupMsgCCA2Game (hasAD : Bool) {Msg AD : Type}
    (encodeMsg : F.Desc × Msg → List Bool) (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hAD : ∀ p, hasAD = true ∨ encodeAD p = [])
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {εD εC : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHProfile εD)
    (hCR : SuccWithin (collisionGameFor setup (F.cramerShoupHashMod H)
      fun _ => F.isCramerShoupHashInput hasAD isElem) (WithinCollisionProfile F.encDesc) εC) :
    IndistinguishableWithin
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary false n)
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary true n)
      (F.WithinCramerShoupResources hasAD encodeMsg encodeAD setup H isElem)
      (cramerShoupConcreteError εD εC m) := by
  rintro n ⟨T_D, T_C, q₁, q₂⟩ adversary ⟨hq₁, hq₂, hD, hC⟩
  refine (F.advantage_cramerShoupMsgCCA2Game_le_ideal_of_honest_bounds hasAD encodeMsg encodeAD
    setup H isElem hmem hAD adversary n q₁ q₂ (m n) (hm0 n) (hm n) hq₁ hq₂).trans ?_
  have hddh : Game.advantage
      (F.ddhRealGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary false) n)
      (F.ddhRandomGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary false) n) +
    Game.advantage
      (F.ddhRealGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary true) n)
      (F.ddhRandomGame setup
        (F.cramerShoupMsgToDDHDistinguisher hasAD encodeMsg encodeAD H isElem adversary true) n) ≤
      2 * εD n T_D := by
    rw [two_mul]
    exact add_le_add (hDDH n T_D _ (hD false)) (hDDH n T_D _ (hD true))
  have hcr : Game.succProbability
      (collisionGameFor setup (F.cramerShoupHashMod H)
        (fun _ => F.isCramerShoupHashInput hasAD isElem)
        (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary false) n) +
    Game.succProbability
      (collisionGameFor setup (F.cramerShoupHashMod H)
        (fun _ => F.isCramerShoupHashInput hasAD isElem)
        (F.cramerShoupMsgToCollisionFinder hasAD encodeMsg encodeAD H isElem adversary true) n) ≤
      2 * εC n T_C := by
    rw [two_mul]
    exact add_le_add (hCR n T_C _ (hC false)) (hCR n T_C _ (hC true))
  simp only [cramerShoupCCA2Bound, cramerShoupConcreteError]
  calc _ = _ + _ + _ + _ := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add hddh hcr) le_rfl) le_rfl

/-- **Concrete `(t, q, ε)` 1CCA security of the native Multiplicative Cramer–Shoup scheme** (after
[BonehShoup2023], Exercise 12.27, proved by the method of Theorem 12.9). For the strict-PPT scheme
`(cramerShoupKeyGenProb d keyLen, cramerShoupEncryptProb H d, cramerShoupDecryptOpt H isElem d)`
over group descriptions `d n` of order at least `m n > 0` and a keyed hash with `keyLen n`-bit keys,
concrete DDH and collision resistance for the keyed family `F.withKey` with setup
`withKeySetup (fun n => PMF.pure (d n)) keyLen` give, for every word adversary whose resources over
`F.withKey` are `r`, the 1CCA advantage bound `cramerShoupConcreteError εD εC m n r + 16 / 2 ^ n`.
The extra `16 / 2 ^ n` is the `sampleModNat` loss of key generation and encryption for both
challenge bits. -/
theorem indcca2Within_cramerShoup {H : F.withKey.Desc × List Bool → List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {d : ℕ → F.Desc} {keyLen : ℕ → ℕ} {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, m n ≤ F.order (d n)) {εD εC : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin
      (F.withKey.ddhRealGame (F.withKeySetup (fun n => PMF.pure (d n)) keyLen))
      (F.withKey.ddhRandomGame (F.withKeySetup (fun n => PMF.pure (d n)) keyLen))
      F.withKey.WithinDDHProfile εD)
    (hCR : SuccWithin (collisionGameFor (F.withKeySetup (fun n => PMF.pure (d n)) keyLen)
      (F.withKey.cramerShoupHashMod H)
      fun _ => F.withKey.isCramerShoupHashInput false (F.isElemWithKey isElem))
      (WithinCollisionProfile F.withKey.encDesc) εC) :
    IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (cca2GameOn (F.cramerShoupValid isElem d) encBits (F.cramerShoupKeyGenProb d keyLen)
          (F.cramerShoupEncryptProb H d) (F.cramerShoupDecryptOpt H isElem d) adversary false n))
      (fun adversary n => ProbComp.eval
        (cca2GameOn (F.cramerShoupValid isElem d) encBits (F.cramerShoupKeyGenProb d keyLen)
          (F.cramerShoupEncryptProb H d) (F.cramerShoupDecryptOpt H isElem d) adversary true n))
      (fun n r (adversary : WordCCA2Adversary) =>
        F.withKey.WithinCramerShoupResources false Prod.snd (fun _ => [])
          (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem) n r
          adversary.toADUnit)
      fun n r => cramerShoupConcreteError εD εC m n r + 16 / 2 ^ n := by
  intro n r adversary hA
  have horder : ∀ n, ∀ p ∈ (F.withKeySetup (fun n => PMF.pure (d n)) keyLen n).support,
      m n ≤ F.withKey.order p := fun n p hp => by
    obtain ⟨hd', -⟩ := F.mem_support_withKeySetup (d := p.1) (k := p.2) hp
    simpa only [PrimeOrderGroupFamily.withKey, (PMF.mem_support_pure_iff _ _).mp hd'] using hm n
  have hideal := F.withKey.indcca2Within_cramerShoupMsgCCA2Game false Prod.snd (fun _ => [])
    (F.withKeySetup (fun n => PMF.pure (d n)) keyLen) H (F.isElemWithKey isElem)
    (F.isElemWithKey_iff hmem) (fun _ => .inr rfl) hm0 horder hDDH hCR n r adversary.toADUnit hA
  have h₀ := F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary
    false n
  have h₁ := F.advantage_cca2GameOn_cramerShoupGroupCCA2Game_le H isElem hmem d keyLen adversary
    true n
  have h16 : (16 : ℝ≥0) / 2 ^ n = 8 / 2 ^ n + 8 / 2 ^ n := by rw [← add_div]; norm_num
  refine (Game.advantage_four_hop_le h₀ h₁).trans ?_
  dsimp only
  rw [h16]
  calc (8 / 2 ^ n : ℝ≥0) + _ + 8 / 2 ^ n = _ + (8 / 2 ^ n + 8 / 2 ^ n) := by ring
    _ ≤ _ := add_le_add hideal le_rfl

/-- **Asymptotic recovery of ideal-sampling 1CCA security from the concrete premises** (after
[BonehShoup2023], Theorem 12.9 and Exercise 12.27): concrete DDH against step-profile distinguishers
and concrete collision resistance against step-profile collision finders, each with an error
negligible along every polynomial profile, give the hypotheses of `DDH.cramerShoupMsgIdealINDCCA2`
and hence asymptotic 1CCA security of `cramerShoupMsgCCA2Game` against strict oracle PPT
adversaries. -/
theorem cramerShoupMsgIdealINDCCA2_of_concrete (hasAD : Bool) {Msg AD : Type}
    {encMsg : Msg ↪ List Bool} {encAD : AD ↪ List Bool}
    {encodeMsg : F.Desc × Msg → List Bool} {encodeAD : F.Desc × AD → List Bool}
    (hencMsg : ComputableInPolyTime encodeMsg (encProd F.encDesc encMsg) encBits)
    (hencAD : ComputableInPolyTime encodeAD (encProd F.encDesc encAD) encBits)
    {setup : ℕ → PMF F.Desc} {H : F.Desc × List Bool → List Bool}
    {isElem : F.Desc × List Bool → Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hAD : ∀ p, hasAD = true ∨ encodeAD p = [])
    {εD εC : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHProfile εD)
    (hnegD : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => εD n T)
    (hCR : SuccWithin (collisionGameFor setup (F.cramerShoupHashMod H)
      fun _ => F.isCramerShoupHashInput hasAD isElem) (WithinCollisionProfile F.encDesc) εC)
    (hnegC : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => εC n T)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    Game.Indistinguishable
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary false n)
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary true n)
      (ADCCA2AdversaryOf.IsPPT encMsg encAD) :=
  (ddh_of_ddhWithin hDDH hnegD).cramerShoupMsgIdealINDCCA2 hasAD hencMsg hencAD hH hisElem hmem
    hAD (collisionResistantForOn_of_succWithin hCR hnegC) hm0 hm hinv hdesc

end PrimeOrderGroupFamily

end Cslib.Crypto
