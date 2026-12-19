/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.UniformRelabel

/-!
# Canonical word Schnorr in the random-oracle model

The statement remains an actual group element, while commitments and responses are arbitrary
words. Verification uses the shared fixed-group protocol `schnorrWordSigma` from
`CslibFrontier.Crypto.Computational.SchnorrIdentification`, which calls `encodeSchnorrVerify` with
the canonical public-key encoding. An accepted commitment therefore has a group meaning without a
group decoder. Response words are interpreted modulo the group order, including noncanonical
scalar representations.

The Fiat–Shamir instance retains the entire word hash domain. Only signer/verifier hash points use
`encProd encBits encBits`; other words remain ordinary keys in the same random oracle. Native
forger composition, efficient forking, sampled-simulator security bounds, and actual
key-generation/signing approximation hops live in `EncodedROM`, `StatisticalROM`, `ForkPass`, and
`Security`.

## Main definitions

* `schnorrWordSimulate`: the encoded perfect Schnorr simulator for `schnorrWordSigma`.
* `schnorrWordROMScheme`: the shared-ROM scheme with the entire word query domain.

## Main results

* `schnorrWordSigma_complete`: honest completeness of `schnorrWordSigma`.
* `schnorrWordSigma_specialHVZK`: perfect simulation of canonical honest transcripts.
* `schnorrWordSigma_commit_map_fst_le`, `schnorrWordROMScheme_correct`: commitment unpredictability
  and correctness in the shared word random oracle.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 19.2 and 19.4. This module instantiates the existing Schnorr and Fiat–Shamir results.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

/-- On encoded commitments, the word verifier agrees with typed Schnorr after interpreting the
response scalar. No assumption on the response word is required. -/
theorem schnorrWordSigma_accepts_encode_iff {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (u t : F.Carrier d) (z : List Bool) (c : BitString m) :
    (F.schnorrWordSigma d m).Accepts u (F.encode d t) c z ↔
      (F.schnorrBitSigma d hm).Accepts u t c (ofBits z : ZMod (F.order d)) := by
  rw [F.schnorrWordSigma_accepts_iff, (F.encode_injective d).eq_iff]
  change t = _ ↔ (schnorr _ _).Accepts _ _ _ _
  rw [schnorr_accepts_iff, show (F.challengeEmbedding d hm) c =
    (ofBits (List.ofFn c) : ZMod (F.order d)) from rfl]
  exact ⟨fun h => by rw [h, sub_add_cancel], fun h => eq_sub_iff_add_eq.mpr h.symm⟩

/-- Honest word transcripts are exactly the encodings of the existing typed transcripts. -/
theorem schnorrWordSigma_transcript {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (x : ZMod (F.order d)) (u : F.Carrier d) (c : BitString m) :
    (F.schnorrWordSigma d m).transcript x u c =
      ((F.schnorrBitSigma d hm).transcript x u c).map
        (Prod.map (F.encode d) (F.encScalar d)) := by
  simp only [SigmaProtocol.transcript, schnorrWordSigma, schnorrBitSigma, schnorr, linear,
    PMF.map_comp]
  rfl

/-- The word instance retains honest completeness. -/
theorem schnorrWordSigma_complete (m : ℕ) :
    (F.schnorrWordSigma d m).Complete fun x u => x • F.generator d = u := by
  intro x u hxu c tz htz
  simp only [SigmaProtocol.transcript, schnorrWordSigma, PMF.map_comp, Function.comp_def,
    PMF.mem_support_map_iff] at htz
  obtain ⟨r, -, rfl⟩ := htz
  rw [F.schnorrWordSigma_accepts_iff]
  simp only [ofBits_bits, ZMod.natCast_zmod_val, add_smul, mul_smul, hxu, add_sub_cancel_right]

/-- Encode the existing perfect Schnorr simulator. -/
noncomputable def schnorrWordSimulate {m : ℕ} (u : F.Carrier d) (c : BitString m) :
    PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun z =>
    (F.encode d (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u),
      F.encScalar d z)

/-- Perfect special honest-verifier zero knowledge of the actual word instance. -/
theorem schnorrWordSigma_specialHVZK (m : ℕ) :
    (F.schnorrWordSigma d m).SpecialHVZK (fun x u => x • F.generator d = u)
      (F.schnorrWordSimulate d) where
  accepts u c tz htz := by
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
    rw [F.schnorrWordSigma_accepts_iff]
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]
  transcript_eq x u hxu c := by
    simp only [SigmaProtocol.transcript, schnorrWordSigma, schnorrWordSimulate, PMF.map_comp,
      Function.comp_def]
    relabel_uniform ← (· + (ofBits (List.ofFn c) : ZMod (F.order d)) * x) with r
    simp only [add_smul, mul_smul, hxu, add_sub_cancel_right]
    rfl

/-- Encoding preserves the Schnorr commitment bound for every word, with zero mass outside the
canonical encoding range. -/
theorem schnorrWordSigma_commit_map_fst_le (m : ℕ) (x : ZMod (F.order d)) (u : F.Carrier d)
    (t : List Bool) :
    ((F.schnorrWordSigma d m).commit x u).map Prod.fst t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  have hmap : ((F.schnorrWordSigma d m).commit x u).map Prod.fst =
      (((F.schnorrFamily (0, d)).commit x u).map Prod.fst).map (F.encode d) := by
    simp only [schnorrWordSigma, schnorrFamily, schnorr, linear, PMF.map_comp]; rfl
  rw [hmap, PMF.map_apply]
  by_cases ht : ∃ v, F.encode d v = t
  · obtain ⟨v, rfl⟩ := ht
    simp only [(F.encode_injective d).eq_iff, tsum_ite_eq']
    exact schnorr_commit_map_fst_le (F.generator_ne_zero d) x u v
  · simp [show ∀ v, t ≠ F.encode d v from fun v h => ht ⟨v, h.symm⟩]

/-- Canonical word Schnorr signatures in the existing shared random-oracle game. Public keys
remain actual group elements; messages, signature components and every hash query are words.
Key generation and signing randomness use the ideal uniform scalar law. -/
noncomputable def schnorrWordROMScheme (m : ℕ) :
    Scheme (F.Carrier d) (ZMod (F.order d) × F.Carrier d) (List Bool)
      (List Bool × List Bool) (List Bool) (BitString m) :=
  fiatShamir (encProd encBits encBits) (F.schnorrWordSigma d m)
    (schnorrKeyGen (F.generator d))

/-- Final verification queries the encoded message/commitment pair and invokes the native verifier.
Every other hash word remains available to the adversary. -/
@[schnorr_fork_simps]
theorem schnorrWordROMScheme_verify (m : ℕ) (u : F.Carrier d) (msg : List Bool)
    (sig : List Bool × List Bool) :
    (F.schnorrWordROMScheme d m).verify u msg sig =
      (fun c => F.schnorrSigVerifyBits (d, F.encode d u, msg, sig, List.ofFn c)) <$>
        OracleComp.query (encProd encBits encBits (msg, sig.1)) := rfl

/-- With canonical commitment coins, signing invokes the existing native signing arithmetic on
exactly the challenge returned by the shared random oracle. -/
@[schnorr_fork_simps]
theorem schnorrWordROMScheme_sign (m : ℕ) (x r : ZMod (F.order d)) (u : F.Carrier d)
    (msg : List Bool) :
    (F.schnorrWordROMScheme d m).sign (x, u) msg (F.encode d (r • F.generator d), r) =
      (fun c => F.schnorrSignCoins (d, F.encScalar d x, msg, F.encScalar d r, List.ofFn c)) <$>
        OracleComp.query (encProd encBits encBits (msg, F.encode d (r • F.generator d))) := by
  simp only [schnorrWordROMScheme, fiatShamir, schnorrWordSigma, schnorrSignCoins_encScalar]
  rfl

/-- Honest word signatures verify in the shared cache. -/
theorem schnorrWordROMScheme_correct (m : ℕ) : (F.schnorrWordROMScheme d m).Correct :=
  fiatShamir_correct (encProd encBits encBits) (F.schnorrWordSigma_complete d m)
    fun _ h => mem_support_schnorrKeyGen h

end Cslib.Crypto.PrimeOrderGroupFamily
