/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Uniform
import CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP
import CslibFrontier.Crypto.Computational.Encryption.Roulette
import CslibFrontier.Crypto.Computational.Encryption.StreamMalleability
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Authenticated encryption, half-block, stream malleability, and roulette tests
-/

/-!
## Tests for real/ideal authenticated encryption and half-block encryption

The ideal oracle rejects every decryption query, and the real oracle rejects only ciphertexts it
returned earlier. The identity cipher on `2 n`-bit blocks satisfies every law of `BlockCipher`; its
half-block scheme drops the nonce from every word of length `2 n` and rejects all other words, so
the all-ones forger always wins and the scheme is not authenticated encryption.
-/

namespace CslibFrontierTests.Crypto.RealIdealAEAndHalfBlock

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### The real and ideal oracles -/

-- The ideal oracle rejects every decryption query, and encryption queries of the wrong length.
example (E : SymmetricCipher) (n : ℕ) (k ct : List Bool) :
    ProbComp.eval ((E.aeIdealOracle n k (true, ct)).run ()) = PMF.pure ([], ()) := by
  simp [SymmetricCipher.aeIdealOracle, StateT.run]
example (E : SymmetricCipher) (k : List Bool) :
    ProbComp.eval ((E.aeIdealOracle 2 k (false, [true])).run ()) = PMF.pure ([], ()) := by
  simp [SymmetricCipher.aeIdealOracle, StateT.run]

-- The real oracle answers a decryption query on a returned ciphertext with `[]`, and decrypts
-- a fresh one.
example (E : SymmetricCipher) (n : ℕ) (k ct : List Bool) :
    ProbComp.eval (E.aeRealOracle n k (true, ct) [ct]) = PMF.pure ([], [ct]) := by
  simp [SymmetricCipher.aeRealOracle]
example (E : SymmetricCipher) (n : ℕ) (k ct : List Bool) :
    ProbComp.eval (E.aeRealOracle n k (true, ct) []) =
      PMF.pure (encSilentOption encBits (E.decrypt n k ct), []) := by
  simp [SymmetricCipher.aeRealOracle]

/-! ### Half-block encryption over the identity cipher -/

/-- The identity block cipher on `2 n`-bit blocks with `n`-bit keys. It is a permutation for every
key but is not pseudorandom. -/
def idCipher : BlockCipher where
  keyLen := id
  blockLen n := 2 * n
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    ComputableInPolyTime.id'
  encrypt _ _ block := block
  decrypt _ _ block := block
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt _ _ _ _ hblock := hblock
  length_decrypt _ _ _ _ hblock := hblock
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

theorem blockLen_idCipher (n : ℕ) : idCipher.blockLen n = 2 * n := rfl

/-- The half-block scheme over the identity cipher. -/
noncomputable abbrev scheme : SymmetricCipher := idCipher.halfBlockCipher blockLen_idCipher

-- Decryption drops the nonce from a word of length `2 n` and rejects every other length.
example : scheme.decrypt 1 [] [true, false] = some [false] := rfl
example : scheme.decrypt 2 [true, true] [true, false, true, true] = some [true, true] := rfl
example : scheme.decrypt 1 [] [true] = none := rfl

end CslibFrontierTests.Crypto.RealIdealAEAndHalfBlock

/-!
## Tests for the malleability of stream encryption

Checks of `CslibFrontier/Crypto/Computational/Encryption/IVStream/Malleability.lean` and
`CslibFrontier/Crypto/Computational/Encryption/StreamMalleability.lean` as an ordinary `module`
client: the counter-mode step of Boneh–Shoup Section 9.2.1 as an instance of
`ivStreamDecrypt_ivStreamXorBody`, a mask shorter than the message for which the conclusion of
`ivStreamXorBody_mem_support_ivStreamEncrypt` fails, the advantage-`1` corollary and the
CPA-but-not-CCA separation for `prfCipher`, and `n = 0`, where the CCA attack fails.
-/

section

namespace CslibFrontierTests.Crypto.StreamMalleability

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### Counter mode: `ĉ[1] := c[1] ⊕ u ⊕ v` -/

/-- The book's counter-mode step is the mask `(u ⊕ v) ‖ 0`: from an encryption of `u ‖ m` under
randomized counter mode (`ctrWordEncrypt family` is `ivStreamEncrypt (ctrWordKeystream family)`)
it gives a ciphertext that decrypts to `v ‖ m`, for `n`-bit `u`, `v` and whole-block `m`. -/
example {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k u v m ct : List Bool}
    (hk : k.length = n) (hu : u.length = n) (hv : v.length = n) (hm : m.length % n = 0)
    (hct : ct ∈ (ProbComp.eval (ivStreamEncrypt (ctrWordKeystream family) n k (u ++ m))).support) :
    ivStreamDecrypt (ctrWordKeystream family) n k
        (ivStreamXorBody n (List.zipWith xor u v ++ List.replicate m.length false) ct) =
      some (v ++ m) := by
  have hmask : List.zipWith xor (u ++ m)
      (List.zipWith xor u v ++ List.replicate m.length false) = v ++ m := by
    rw [List.zipWith_append (by simp [hu, hv]),
      BitString.zipWith_xor_self_left u v (hu.trans hv.symm)]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hmask]
  exact ivStreamDecrypt_ivStreamXorBody (fun iv _ => length_ctrWordKeystream hlen hk iv _)
    (by simp [hu, hm]) (by simp [hu, hv]) hct

/-! ### The mask must be at least as long as the message -/

/-- A keystream whose bits depend on the number of blocks. -/
def blockCountKeystream (_ : ℕ) (_ _ : List Bool) (blocks : ℕ) : List Bool :=
  if blocks = 1 then [true] else List.replicate blocks false

/-- Without `msg.length ≤ delta.length` the conclusion of
`ivStreamXorBody_mem_support_ivStreamEncrypt` fails: for `msg = [false, false]` and the one-bit
mask `[false]`, the modified ciphertext `[false, false]` is not an encryption of `[false]`, whose
encryptions end in `true`. -/
example : ∃ ct ∈ (ProbComp.eval (ivStreamEncrypt blockCountKeystream 1 [] [false, false])).support,
    ivStreamXorBody 1 [false] ct ∉ (ProbComp.eval (ivStreamEncrypt blockCountKeystream 1 []
      (List.zipWith xor [false, false] [false]))).support := by
  simp only [ivStreamEncrypt, ivModeEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    BitString.mem_support_uniformList_iff]
  refine ⟨[false, false, false], ⟨[false], rfl, rfl⟩, ?_⟩
  rintro ⟨iv, -, h⟩
  simp only [ivStreamXorBody, blockCountKeystream] at h
  rcases iv with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h

/-! ### `prfCipher` -/

/-- A length-preserving family, computable in polynomial time. -/
def xorFamily (key query : List Bool) : List Bool :=
  List.zipWith xor key query

theorem xorFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => xorFamily pair.1 pair.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.bitsZipWithInput xor (by fun_prop) (by fun_prop)

theorem xorFamily_length (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

/-- The adversary's advantage is exactly `1` for every family and every `1 ≤ n`. -/
example (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval ((prfCipher family hpoly hlen).ccaOneTimeGame prfCipherCCAAdversary false n))
      (ProbComp.eval ((prfCipher family hpoly hlen).ccaOneTimeGame prfCipherCCAAdversary true n)) =
      1 := by
  rw [eval_ccaOneTimeGame_prfCipher family hpoly hlen false hn,
    eval_ccaOneTimeGame_prfCipher family hpoly hlen true hn]
  simp [Game.advantage, Game.succProbability]

/-- Boneh–Shoup's conclusion in Section 9.2.1 for the one-block cipher: CPA-secure for a
pseudorandom family, and yet not CCA-secure. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfCipher family hprf.polyTime hprf.length_eq).INDCPA ∧
      ¬ (prfCipher family hprf.polyTime hprf.length_eq).INDCCA :=
  ⟨hprf.indcpa_prfCipher, not_indcca_prfCipher family hprf.polyTime hprf.length_eq⟩

/-- At `n = 0` the modified ciphertext is the challenge ciphertext, which the oracle refuses to
decrypt, so the adversary always outputs `false`. -/
theorem eval_ccaOneTimeGame_prfCipher_zero (bit : Bool) :
    ProbComp.eval ((prfCipher xorFamily xorFamily_polyTime xorFamily_length).ccaOneTimeGame
      prfCipherCCAAdversary bit 0) = PMF.pure false := by
  simp only [SymmetricCipher.ccaOneTimeGame, prfCipherCCAAdversary,
    SymmetricCipher.maulCCAAdversary, SymmetricCipher.oneTimeCCAOracle, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits,
    List.replicate_zero, ite_self, List.isEmpty_nil, List.length_nil, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  obtain rfl : ct = [] := List.eq_nil_of_length_eq_zero
    (prfCipher_ciphertext_length xorFamily xorFamily_polyTime xorFamily_length 0 k hk _ rfl ct
      hct)
  simp [ivStreamXorBody]

/-- So `1 ≤ n` is needed in `eval_ccaOneTimeGame_prfCipher`: at `n = 0` the advantage is `0`. -/
example : Game.advantage
    (ProbComp.eval ((prfCipher xorFamily xorFamily_polyTime xorFamily_length).ccaOneTimeGame
      prfCipherCCAAdversary false 0))
    (ProbComp.eval ((prfCipher xorFamily xorFamily_polyTime xorFamily_length).ccaOneTimeGame
      prfCipherCCAAdversary true 0)) = 0 := by
  rw [eval_ccaOneTimeGame_prfCipher_zero false, eval_ccaOneTimeGame_prfCipher_zero true]
  simp [Game.advantage]

end CslibFrontierTests.Crypto.StreamMalleability

end

/-!
## Internet roulette tests

Asymptotic clients of `CslibFrontier.Crypto.Computational.Encryption.Roulette`:
uniform strict PPT clients of `DEMOneTimeKeyINDCPAOf.negligible_rouletteDEMAdvantage`, and a
counterexample showing that challenge admissibility on `(r, 0)` pairs cannot be dropped.
-/

namespace CslibFrontierTests.Crypto.Roulette

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section AsymptoticClients

/-- A constant-bet PPT adversary has negligible DEM Internet roulette advantage. -/
example {encIndex : Fin 37 ↪ List Bool} {encBet : RouletteBet ↪ List Bool}
    {keyLen : ℕ → ℕ} {encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool)}
    (hdem : DEMOneTimeKeyINDCPAOf encIndex keyLen encryptSym) :
    Negligible (rouletteDEMAdvantage keyLen encryptSym fun _ _ => pure .high) := by
  have hA : Probability.IsPPT encBet fun _ _ => pure RouletteBet.high :=
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encBet) RouletteBet.high).isPPT
  exact hdem.negligible_rouletteDEMAdvantage hA

/-- A ciphertext-reading PPT adversary has negligible DEM Internet roulette advantage. -/
example {encIndex : Fin 37 ↪ List Bool} {encBet : RouletteBet ↪ List Bool}
    {keyLen : ℕ → ℕ} {encryptSym : ℕ → List Bool → Fin 37 → ProbComp (List Bool)}
    (hdem : DEMOneTimeKeyINDCPAOf encIndex keyLen encryptSym) :
    Negligible (rouletteDEMAdvantage keyLen encryptSym fun _ ct =>
      pure (if ct.getD 0 false then .high else .low)) := by
  let chooseBet : List Bool → RouletteBet := fun ct => if ct.getD 0 false then .high else .low
  have hbit : ComputableInPolyTime (fun ct : List Bool => ct.getD 0 false) encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput .id' (.const 0) false
  have hmap : ComputableInPolyTime (fun b : Bool => if b then RouletteBet.high else .low)
      encBool encBet :=
    ComputableInPolyTime.of_finite _
  have hA : Probability.IsPPT encBet fun _ ct => pure (chooseBet ct) :=
    (hmap.comp hbit).isPPT
  exact hdem.negligible_rouletteDEMAdvantage hA

end AsymptoticClients

section Counterexamples

/-- Necessity of admitting `(r, 0)` pairs: for a transparent cipher and an admissibility predicate
requiring equal challenge messages (`decide (m₀ = m₁)`, which rejects `(1, 0)`), the
semantic-security reduction's advantage is `0` while the concrete Internet roulette advantage is
`18 / 37`. -/
example :
    ∃ (E : Cipher Unit (Fin 37) (Fin 37)) (sampleKey : ProbComp Unit)
      (valid : Fin 37 → Fin 37 → Bool) (A : Fin 37 → ProbComp RouletteBet),
      rouletteAdvantage E sampleKey A = (18 : ℝ≥0) / 37 ∧
        Experiment.advantage
          (E.oneTimeExperiment sampleKey valid
            (rouletteReduction (ProbComp.uniform (Fin 37)) A) false)
          (E.oneTimeExperiment sampleKey valid
            (rouletteReduction (ProbComp.uniform (Fin 37)) A) true) = 0 := by
  let E : Cipher Unit (Fin 37) (Fin 37) := ⟨fun _ r => pure r, fun _ c => pure c⟩
  let sampleKey : ProbComp Unit := pure ()
  let valid : Fin 37 → Fin 37 → Bool := fun m₀ m₁ => decide (m₀ = m₁)
  let betOf : Fin 37 → RouletteBet := fun r => if 19 ≤ r.val then .high else .low
  let A : Fin 37 → ProbComp RouletteBet := fun c => pure (betOf c)
  refine ⟨E, sampleKey, valid, A, ?_, ?_⟩
  · have hwin : ∀ r : Fin 37, rouletteWin r (betOf r) = decide (r.val ≠ 0) := by
      intro r
      fin_cases r <;> decide
    have hcard : ({r : Fin 37 | decide (r.val ≠ 0) = true} : Finset (Fin 37)).card = 36 := by
      decide
    have hprob : Pr[rouletteExperiment E sampleKey A] = 36 / 37 := by
      have heval : ProbComp.eval (rouletteExperiment E sampleKey A) =
          (PMF.uniformOfFintype (Fin 37)).map fun r => decide (r.val ≠ 0) := by
        simp only [rouletteExperiment, E, sampleKey, A, ProbComp.eval_bind, ProbComp.eval_uniform,
          ProbComp.eval_pure, PMF.pure_bind, hwin]
        rfl
      change ((ProbComp.eval (rouletteExperiment E sampleKey A)) true).toReal = 36 / 37
      rw [heval, Probability.PMF.toReal_uniformOfFintype_map_apply_true,
        Finset.dens_eq_card_div_card, hcard, Fintype.card_fin]
      norm_num
    apply NNReal.eq
    rw [rouletteAdvantage, coe_nnDist, Real.dist_eq, hprob]
    norm_num
  · have heval_eq :
        ProbComp.eval (E.oneTimeExperiment sampleKey valid
            (rouletteReduction (ProbComp.uniform (Fin 37)) A) false) =
          ProbComp.eval (E.oneTimeExperiment sampleKey valid
            (rouletteReduction (ProbComp.uniform (Fin 37)) A) true) := by
      simp only [Cipher.oneTimeExperiment, lrExperiment, rouletteReduction, E, sampleKey, valid,
        A, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
      congr 1; funext r
      by_cases hr : r.1.msg₀ = r.1.msg₁ <;> simp [hr]
    simp [Experiment.advantage, heval_eq]

end Counterexamples

end CslibFrontierTests.Crypto.Roulette
