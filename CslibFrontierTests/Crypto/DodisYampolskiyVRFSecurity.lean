/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Dodis–Yampolskiy VRF security and `q`-DBDHI assumption clients

An ordinary `module` client of `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security`:

1. **Checked `rfl` encoding layouts & `fun_prop` certificates:** verifies that
   `encWordSecretKey`, `encWordPublicKey`, `encWordKeyPair`, `encWordEvalOutput`,
   `encWordChooseInput`, `encWordChoice`, and `encWordGuessInput` preserve the exact encoded bit
   strings of the former nested `encProd` tuple encodings, and checks `fun_prop` synthesis for
   `dyWordKeyGen`, `dyWordEvalWithProof`, and `dyWordVerify`.
2. **Pairing fixture (`primePairing`):** instantiates `PairingGroupFamily` over the additive
   prime-order residue groups `ZMod p` from `CslibFrontierTests.Crypto.PrimeFieldGroups`.
3. **Concrete word-level execution & boundary checks (`d5`, `d7`):** tests `dyWordEvalWithProof`,
   `dyWordVerify`, rejection at the undefined input `(s + x) ≡ 0 (mod q)`, rejection of tampered
   outputs/proofs, `dyWordVerify_dyWordEvalWithProof`, and identity-base rejection at `g₀' = 0`.
4. **Nonvacuity witness (`not_qDbdhi_const`):** derives `¬ P.QDBDHI degree fun _ => PMF.pure d`
   directly from `PairingGroupFamily.QDBDHI.negligible_expected_inv_order` for every pairing
   family `P`, degree bound `degree`, and fixed group descriptor `d`.
5. **Bertrand-prime asymptotic instantiation:** certifies an adaptive oracle-querying
   `VRFAdversary.IsPPT` witness (`queryVrfAdversary`) and instantiates
   `PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure` on Bertrand primes `2 ^ n < p ≤ 2 * 2 ^ n`.
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.DodisYampolskiyVRFSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.DodisYampolskiyVRF Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Checked encoding-layout equalities and `fun_prop` composition -/

example (δ s : ℕ) : encWordSecretKey ⟨δ, s⟩ = encProd encNat encNat (δ, s) := rfl

example (baseWord pkWord : List Bool) :
    encWordPublicKey ⟨baseWord, pkWord⟩ = encProd encBits encBits (baseWord, pkWord) := rfl

example (δ s : ℕ) (baseWord pkWord : List Bool) :
    encWordKeyPair ⟨⟨δ, s⟩, ⟨baseWord, pkWord⟩⟩ =
      encProd (encProd encNat encNat) (encProd encBits encBits) ((δ, s), (baseWord, pkWord)) := rfl

example (valueWord proofWord : List Bool) :
    encWordEvalOutput ⟨valueWord, proofWord⟩ =
      encProd encBits encBits (valueWord, proofWord) := rfl

example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (baseWord pkWord : List Bool) :
    encWordChooseInput P ⟨n, d, ⟨baseWord, pkWord⟩⟩ =
      encProd encUnary encBits
        (n, encProd P.G₀.encDesc (encProd encBits encBits) (d, (baseWord, pkWord))) := rfl

example (xStar : ℕ) (stateWord : List Bool) :
    encWordChoice ⟨xStar, stateWord⟩ = encProd encNat encBits (xStar, stateWord) := rfl

example (n : ℕ) (yStarWord stateWord : List Bool) :
    encWordGuessInput ⟨n, yStarWord, stateWord⟩ =
      encProd encUnary (encProd encBits encBits) (n, (yStarWord, stateWord)) := rfl

example (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encWordKeyPair
      (fun p => dyWordKeyGen P p.1 p.2) := by fun_prop

example (P : PairingGroupFamily) (sk : WordSecretKey) (pk : WordPublicKey) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => dyWordEvalWithProof P p.1 sk pk p.2)
      (encProd P.G₀.encDesc encNat) (encSilentOption encWordEvalOutput) := by fun_prop

example (P : PairingGroupFamily) (pk : WordPublicKey) (x : ℕ) :
    ComputableInPolyTime (fun p : P.G₀.Desc × WordEvalOutput => dyWordVerify P p.1 pk x p.2)
      (encProd P.G₀.encDesc encWordEvalOutput) encBool := by fun_prop

/-! ### Pairing fixture over `primeFields` -/

/-- Multiplication modulo `p` of encoded residues. -/
private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric pairing family over `ZMod p` (`G₀ = G₁ = GT = ZMod p` with generator `1` and pairing
`(u, v) ↦ u * v`). -/
private abbrev primePairing : PairingGroupFamily where
  G₀ := primeFields
  G₁ := primeFields.self
  GT := primeFields.self
  pair d := LinearMap.mul (ZMod d.val) (ZMod d.val)
  pair_generator _ := by simp [primeFields, self]
  pairEncoded := primePairEncoded
  pairEncoded_encode p u v := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
    have hxy := ComputableInPolyTime.snd' hp
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hxy.fst')
        (Decoder.nat.computableInPolyTime.comp hxy.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp

/-! ### Concrete word-level VRF execution, rejection, and uniqueness on `d5` and `d7` -/

private abbrev d5 : PrimeDesc := ⟨5, by norm_num⟩
private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

-- On `d7` with secret `⟨δ = 2, s = 3⟩` and public key `⟨Nat.bits 2, Nat.bits 3⟩`:
-- at `x = 1`, `3 + 1 = 4`, `4⁻¹ ≡ 2 (mod 7)`, `π = 2 * 2 = 4`, `y = 4 * 1 = 4`.
example :
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 1 =
      some ⟨Nat.bits 4, Nat.bits 4⟩ := by
  rw [show (⟨Nat.bits 2, Nat.bits 3⟩ : WordPublicKey) =
        ⟨primePairing.G₀.encode d7 (2 : ZMod 7), Nat.bits 3⟩ from rfl,
    dyWordEvalWithProof_eq_evalWithProof]
  dsimp only [dyParams, Params.evalWithProof, Params.eval, Params.proof, Params.target,
    primePairing, primeFields, self]
  split_ifs with h
  · exact absurd h (by decide)
  · rw [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
    decide +kernel

example :
    dyWordVerify primePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 4, Nat.bits 4⟩ = true := by
  change dyWordVerify primePairing d7
    ⟨primePairing.G₀.encode d7 (2 : ZMod 7), primePairing.G₁.encode d7 (3 : ZMod 7)⟩ 1
    ⟨primePairing.GT.encode d7 (4 : ZMod 7), primePairing.G₀.encode d7 (4 : ZMod 7)⟩ = true
  rw [dyWordVerify_iff_verify]
  dsimp only [dyParams, Params.verify, Params.target, primePairing, primeFields, self]
  decide +kernel

-- Undefined input boundary: `3 + 4 = 7 ≡ 0 (mod 7)`, so `dyWordEvalWithProof` returns `none`.
example :
    dyWordEvalWithProof primePairing d7 ⟨2, 3⟩ ⟨Nat.bits 2, Nat.bits 3⟩ 4 = none := by
  decide

-- Tampered value or proof is rejected by `dyWordVerify`.
example :
    dyWordVerify primePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 5, Nat.bits 4⟩ = false ∧
      dyWordVerify primePairing d7 ⟨Nat.bits 2, Nat.bits 3⟩ 1 ⟨Nat.bits 4, Nat.bits 5⟩ =
        false := by
  rw [show (⟨Nat.bits 2, Nat.bits 3⟩ : WordPublicKey) =
        ⟨primePairing.G₀.encode d7 (2 : ZMod 7), primePairing.G₁.encode d7 (3 : ZMod 7)⟩ from rfl]
  have h5 : (Nat.bits 5 : List Bool) = primePairing.GT.encode d7 (5 : ZMod 7) := rfl
  have h4 : (Nat.bits 4 : List Bool) = primePairing.G₀.encode d7 (4 : ZMod 7) := rfl
  have h4T : (Nat.bits 4 : List Bool) = primePairing.GT.encode d7 (4 : ZMod 7) := rfl
  have h5₀ : (Nat.bits 5 : List Bool) = primePairing.G₀.encode d7 (5 : ZMod 7) := rfl
  refine ⟨?_, ?_⟩
  · rw [h5, h4, Bool.eq_false_iff, ne_eq, dyWordVerify_iff_verify]
    dsimp only [dyParams, Params.verify, Params.target, primePairing, primeFields, self]
    decide +kernel
  · rw [h4T, h5₀, Bool.eq_false_iff, ne_eq, dyWordVerify_iff_verify]
    dsimp only [dyParams, Params.verify, Params.target, primePairing, primeFields, self]
    decide +kernel

-- Completeness on `d5` via `dyWordVerify_dyWordEvalWithProof`:
-- with `⟨δ = 2, s = 1⟩` at `x = 2`, `(1 + 2)⁻¹ ≡ 2 (mod 5)`, `π = 4`, `y = 4`.
example :
    dyWordEvalWithProof primePairing d5 ⟨2, 1⟩
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩ 2 =
      some ⟨Nat.bits 4, Nat.bits 4⟩ ∧
      dyWordVerify primePairing d5
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩
        2 ⟨Nat.bits 4, Nat.bits 4⟩ = true := by
  have hev :
      dyWordEvalWithProof primePairing d5 ⟨2, 1⟩
        ⟨primePairing.G₀.encode d5 ((2 : ZMod 5) • primePairing.G₀.generator d5),
         primePairing.G₁.encode d5 ((1 : ZMod 5) • primePairing.G₁.generator d5)⟩ 2 =
        some ⟨Nat.bits 4, Nat.bits 4⟩ := by
    rw [dyWordEvalWithProof_eq_evalWithProof]
    dsimp only [dyParams, Params.evalWithProof, Params.eval, Params.proof, Params.target,
      primePairing, primeFields, self]
    split_ifs with h
    · exact absurd h (by decide)
    · rw [Option.map_some, Option.some.injEq, WordEvalOutput.mk.injEq]
      decide +kernel
  exact ⟨hev, dyWordVerify_dyWordEvalWithProof primePairing d5 ⟨2, 1⟩ _ (by decide) 2 hev⟩

-- Identity-base boundary (malformed key with `g₀' = 0`): `dyWordVerify` rejects `⟨0, -2 • g₁⟩` at
-- `x = 2` even for pairs `⟨y, π⟩` with `y = pair π g₁` that satisfy both pairing checks.
example :
    dyWordVerify primePairing d5
      ⟨primePairing.G₀.encode d5 0,
       primePairing.G₁.encode d5 ((-(2 : ZMod 5)) • primePairing.G₁.generator d5)⟩
      2 ⟨primePairing.GT.encode d5 (1 : ZMod 5), primePairing.G₀.encode d5 (1 : ZMod 5)⟩ =
      false ∧
    dyWordVerify primePairing d5
      ⟨primePairing.G₀.encode d5 0,
       primePairing.G₁.encode d5 ((-(2 : ZMod 5)) • primePairing.G₁.generator d5)⟩
      2 ⟨primePairing.GT.encode d5 0, primePairing.G₀.encode d5 0⟩ =
      false :=
  ⟨Bool.eq_false_iff.mpr <| (dyWordVerify_iff_verify primePairing d5 0 _ 2 _ _).not.mpr
    (fun ⟨h0, _⟩ => h0 rfl),
    Bool.eq_false_iff.mpr <| (dyWordVerify_iff_verify primePairing d5 0 _ 2 _ _).not.mpr
    (fun ⟨h0, _⟩ => h0 rfl)⟩

/-! ### Nonvacuity of `PairingGroupFamily.QDBDHI` -/

/-- **`q`-DBDHI fails for every fixed pairing group**, as an immediate corollary of
`QDBDHI.negligible_expected_inv_order`. -/
private theorem not_qDbdhi_const (P : PairingGroupFamily) (degree : ℕ → ℕ) (d : P.G₀.Desc) :
    ¬ P.QDBDHI degree fun _ => PMF.pure d := fun hQDBDHI =>
  not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero)) <|
    hQDBDHI.negligible_expected_inv_order.congr fun _ => by
      simp [PMF.pure_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-! ### Adaptive PPT VRF adversary and Bertrand-prime asymptotic instantiation -/

/-- Adaptive VRF adversary making one evaluation oracle query on `0`, adapting `xStar ∈ {1, 2}`
from the oracle reply, threading `pk.baseWord` and oracle response bits into `stateWord`, and
reading `(yStarWord, stateWord)` in `guess`. -/
private def queryVrfAdversary : VRFAdversary primePairing where
  choose _ _ pk := do
    let resp ← List.take 1 <$> ProbOracleComp.query ((), [])
    return ⟨if resp.headD false then 2 else 1, List.take 1 pk.baseWord ++ resp⟩
  guess _ yStarWord stateWord := pure (yStarWord.headD false == stateWord.headD false)

private theorem queryVrfAdversary_isPPT : queryVrfAdversary.IsPPT := by
  refine ⟨?_, ?_⟩
  · apply IsOraclePPTOn.bind_with (middle := encBits)
    · fun_prop
    · let E := encProd (encWordChooseInput primePairing) encBits
      have hresp : ComputableInPolyTime
          (fun q : WordChooseInput primePairing × List Bool => q.2) E encBits :=
        ComputableInPolyTime.snd _ _
      have hbase : ComputableInPolyTime
          (fun q : WordChooseInput primePairing × List Bool => q.1.pk.baseWord) E encBits := by
        fun_prop
      have hhead := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        hresp
      have hxStar : ComputableInPolyTime
          (fun q : WordChooseInput primePairing × List Bool =>
            if q.2.headD false then 2 else 1) E encNat :=
        (ComputableInPolyTime.ite_decide (.decide_eq' hhead (.const true))
          (.const 2) (.const 1)).of_enc_eq fun _ => congrArg encNat (by simp)
      have htake := ComputableInPolyTime.bitsTakeWithInput hbase (.const 1)
      have hst : ComputableInPolyTime
          (fun q : WordChooseInput primePairing × List Bool =>
            List.take 1 q.1.pk.baseWord ++ q.2) E encBits :=
        ComputableInPolyTime.bitsAppend htake hresp
      exact (encWordChoice_mk_polyTime hxStar hst).isOraclePPTOn
  · have hy : ComputableInPolyTime (fun x : WordGuessInput => x.yStarWord)
        encWordGuessInput encBits := by fun_prop
    have hst : ComputableInPolyTime (fun x : WordGuessInput => x.stateWord)
        encWordGuessInput encBits := by fun_prop
    have hb1 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hy
    have hb2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hst
    exact (hb1.beq hb2).isPPTOn

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private def bertrandPrime (n : ℕ) : primePairing.G₀.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

-- Discharging the unary polynomial-time bound for `B n = n + 1` and `B n ≤ degree n` leaves only
-- the `QDBDHI` premise on `primePairing` (which fails on `ZMod p` as witnessed by
-- `not_qDbdhi_const`).
example
    (hQDBDHI : primePairing.QDBDHI (fun n => n + 1) fun n => PMF.pure (bertrandPrime n)) :
    Negligible fun n => Game.advantage
      (dyVrfRealGame primePairing (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) queryVrfAdversary n)
      (dyVrfIdealGame primePairing (fun n => n + 1)
        (fun n => PMF.pure (bertrandPrime n)) queryVrfAdversary n) := by
  have hB : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 1)
  have hdeg : ∀ᶠ n in Filter.atTop, n + 1 ≤ n + 1 :=
    Filter.Eventually.of_forall fun _ => le_rfl
  exact QDBDHI.dyVrfPreChallengeSecure primePairing hB hdeg hQDBDHI
    queryVrfAdversary queryVrfAdversary_isPPT

end CslibFrontierTests.Crypto.DodisYampolskiyVRFSecurity
