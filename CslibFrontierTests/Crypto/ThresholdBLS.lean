/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ThresholdBLS
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for Boldyreva Threshold BLS Signatures

Concrete `ZMod 11` pairing tests reusing `CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields`:
1. Standard BLS signing, deterministic uniqueness, and tampering rejection (`blsVerify`).
2. `(2, 3)`-threshold BLS (`threshold = 1`, `n = 3`) over `ZMod 11`: partial signature verification,
   exact aggregation equality across distinct quorums `{0, 1}` and `{1, 2}`, and partial-signature
   corruption detection (`blsVerifyPartial_tamper_false`, `blsAggregateSig_tampered_ne`).
3. `(3, 5)`-threshold BLS (`threshold = 2`, `n = 5`) over `ZMod 11`: quorum independence between
   `{0, 2, 4}` and `{1, 3, 4}`, `2`-threshold verification-key privacy
   (`dealBLSKeys_vk_indistinguishable`), and algebraic share simulation
   (`blsPartialSig_of_agg_and_shares`).
4. Explicit rogue-key attack witness over `ZMod 11` (`rogueKeyForge` for `pkHonest = 5`,
   `skAdv = 3`, `hm = 8`, yielding `rogueKeyPK = 9` and valid signature `blsSign 3 8 = 2`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ThresholdBLS

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.ThresholdBLS
open Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups

def tblsPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    tblsPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [tblsPairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

def params23 : Shamir.Params (ZMod 11) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val : ZMod 11) + 1
  point_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by decide)
  point_nonzero := by
    intro i
    fin_cases i <;> decide

def params35 : Shamir.Params (ZMod 11) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val : ZMod 11) + 1
  point_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by decide)
  point_nonzero := by
    intro i
    fin_cases i <;> decide

def coeffs23 : Shamir.Randomness params23 := ![3]

def coeffs35 : Shamir.Randomness params35 := ![2, 5]

theorem standardBLS_zmod11 :
    let pk := blsPubKey (P := testPairing) (desc := d11) 4
    let sig := blsSign (P := testPairing) (desc := d11) 4 5
    blsVerify pk 5 sig = true ∧
      blsVerify pk 5 (sig + 1) = false ∧
      sig = (9 : ZMod 11) := by
  refine ⟨blsVerify_blsSign (P := testPairing) (desc := d11) 4 5,
    blsVerify_tamper_sig_false (P := testPairing) (desc := d11) 4 5 (by decide), ?_⟩
  simp only [blsSign, smul_eq_mul]
  decide

theorem threshold23_quorum_agreement_zmod11 :
    let keys := dealBLSKeys (P := testPairing) (desc := d11) params23 coeffs23 4
    let σ := fun i : Fin 3 =>
      blsSign (P := testPairing) (desc := d11) (Shamir.share params23 coeffs23 4 i) 5
    (∀ i, blsVerifyPartial keys i 5 (σ i) = true) ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ =
        blsSign (P := testPairing) (desc := d11) 4 5 ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {1, 2} σ =
        blsSign (P := testPairing) (desc := d11) 4 5 ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ =
        blsAggregateSig (P := testPairing) (desc := d11) params23 {1, 2} σ ∧
      blsVerify keys.pk 5 (blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ) =
        true := by
  have hauth01 : Shamir.authorized params23 {0, 1} := by
    change params23.threshold < ({0, 1} : Finset (Fin 3)).card
    decide
  have hauth12 : Shamir.authorized params23 {1, 2} := by
    change params23.threshold < ({1, 2} : Finset (Fin 3)).card
    decide
  have hpart : ∀ i : Fin 3,
      blsVerifyPartial (dealBLSKeys (P := testPairing) (desc := d11) params23 coeffs23 4) i 5
        (blsSign (P := testPairing) (desc := d11) (Shamir.share params23 coeffs23 4 i) 5) =
        true :=
    fun i => blsVerifyPartial_honest (P := testPairing) (desc := d11) params23 coeffs23 4 i 5
  refine ⟨hpart,
    blsAggregateSig_eq_blsSign (P := testPairing) (desc := d11) params23 coeffs23 4 hauth01 5 _
      (fun i _ => hpart i),
    blsAggregateSig_eq_blsSign (P := testPairing) (desc := d11) params23 coeffs23 4 hauth12 5 _
      (fun i _ => hpart i),
    blsAggregateSig_quorum_independent (P := testPairing) (desc := d11) params23 coeffs23 4
      hauth01 hauth12 5 _ _ (fun i _ => hpart i) (fun i _ => hpart i),
    blsVerify_blsAggregateSig (P := testPairing) (desc := d11) params23 coeffs23 4 hauth01 5 _
      (fun i _ => hpart i)⟩

theorem threshold23_tamper_detected_zmod11 :
    let keys := dealBLSKeys (P := testPairing) (desc := d11) params23 coeffs23 4
    let σ := fun i : Fin 3 =>
      blsSign (P := testPairing) (desc := d11) (Shamir.share params23 coeffs23 4 i) 5
    blsVerifyPartial keys 0 5 (σ 0 + 1) = false ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1}
          (Function.update σ 0 (σ 0 + 1)) ≠
        blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ := by
  refine ⟨blsVerifyPartial_tamper_false (P := testPairing) (desc := d11) params23 coeffs23 4 0
      (5 : testPairing.G₀.Carrier d11) (by decide),
    blsAggregateSig_tampered_ne (P := testPairing) (desc := d11) params23 {0, 1} _ (by simp)
      (by decide)⟩

theorem threshold35_quorum_and_privacy_zmod11 :
    let keys := dealBLSKeys (P := testPairing) (desc := d11) params35 coeffs35 6
    let σ := fun i : Fin 5 =>
      blsSign (P := testPairing) (desc := d11) (Shamir.share params35 coeffs35 6 i) 7
    blsAggregateSig (P := testPairing) (desc := d11) params35 {0, 2, 4} σ =
        blsAggregateSig (P := testPairing) (desc := d11) params35 {1, 3, 4} σ ∧
      blsVerify keys.pk 7
        (blsAggregateSig (P := testPairing) (desc := d11) params35 {0, 2, 4} σ) = true ∧
      (PMF.uniformOfFintype (Shamir.Randomness params35)).map
          (fun c (i : ({0, 3} : Finset (Fin 5))) =>
            (dealBLSKeys (P := testPairing) (desc := d11) params35 c 6).vk i) =
        (PMF.uniformOfFintype (Shamir.Randomness params35)).map
          (fun c (i : ({0, 3} : Finset (Fin 5))) =>
            (dealBLSKeys (P := testPairing) (desc := d11) params35 c 9).vk i) ∧
      σ 4 =
        (Lagrange.basis (Finset.insertNone ({0, 3} : Finset (Fin 5)))
              params35.pointOrZero none).eval (params35.point 4) •
            blsSign (P := testPairing) (desc := d11) 6 7 +
          ∑ l ∈ ({0, 3} : Finset (Fin 5)),
            (Lagrange.basis (Finset.insertNone ({0, 3} : Finset (Fin 5)))
                params35.pointOrZero (some l)).eval (params35.point 4) • σ l := by
  have hauthA : Shamir.authorized params35 {0, 2, 4} := by
    change params35.threshold < ({0, 2, 4} : Finset (Fin 5)).card
    decide
  have hauthB : Shamir.authorized params35 {1, 3, 4} := by
    change params35.threshold < ({1, 3, 4} : Finset (Fin 5)).card
    decide
  have hpart : ∀ i : Fin 5,
      blsVerifyPartial (dealBLSKeys (P := testPairing) (desc := d11) params35 coeffs35 6) i 7
        (blsSign (P := testPairing) (desc := d11) (Shamir.share params35 coeffs35 6 i) 7) =
        true :=
    fun i => blsVerifyPartial_honest (P := testPairing) (desc := d11) params35 coeffs35 6 i 7
  refine ⟨blsAggregateSig_quorum_independent (P := testPairing) (desc := d11) params35 coeffs35 6
      hauthA hauthB 7 _ _ (fun i _ => hpart i) (fun i _ => hpart i),
    blsVerify_blsAggregateSig (P := testPairing) (desc := d11) params35 coeffs35 6 hauthA 7 _
      (fun i _ => hpart i),
    dealBLSKeys_vk_indistinguishable (P := testPairing) (desc := d11) params35 {0, 3}
      (by decide) 6 9,
    blsPartialSig_of_agg_and_shares (P := testPairing) (desc := d11) params35 coeffs35 6
      (by decide) 4 7⟩

theorem rogueKey_attack_zmod11 :
    let pkHonest : testPairing.G₁.Carrier d11 := (5 : ZMod 11)
    let pkRogue := rogueKeyPK (P := testPairing) (desc := d11) pkHonest 3
    let sigRogue := blsSign (P := testPairing) (desc := d11) 3 8
    naiveMultisigVerify pkHonest pkRogue 8 sigRogue = true ∧
      pkRogue = (9 : ZMod 11) ∧ sigRogue = (2 : ZMod 11) := by
  refine ⟨rogueKeyForge (P := testPairing) (desc := d11) (5 : ZMod 11) 3 8, ?_, ?_⟩
  · simp only [rogueKeyPK, blsPubKey, smul_eq_mul, mul_one]
    decide
  · simp only [blsSign, smul_eq_mul]
    decide

end CslibFrontierTests.Crypto.ThresholdBLS
