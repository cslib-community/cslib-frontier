/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encETMCallerParam`, `encETMCaller`, `encETMReq`, `encETMHandlerIn`, and `encETMPostIn`
-- (on private structures `ETMCallerParam`, `ETMCaller`, `ETMReq`, `ETMHandlerIn`, and
-- `ETMPostIn`) in `Encryption.EncryptThenMAC` match their former nested `encProd` layouts
-- bit-for-bit.
import all CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Probability.BitString
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC.PartialTag
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Encrypt-then-MAC, Partial-Tag Counterexample, and Encoding Tests

Consolidated concrete tests for Encrypt-then-MAC, partial-tag IV-tampering counterexamples,
and private `enc_structure` layout preservation for `Encryption.EncryptThenMAC`.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.EncryptThenMAC

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete message-echo family `fun _ x => x`, used to exercise `prfCipher` and
`prfEncryptThenMAC` on concrete inputs. -/
def echoFamily (_ x : List Bool) : List Bool := x

theorem echoFamily_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => echoFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  dsimp [echoFamily]
  polytime

theorem echoFamily_length (key query : List Bool) (h : query.length = key.length) :
    (echoFamily key query).length = key.length :=
  h

/-- Concrete instantiation of the randomized `prfCipher` on `echoFamily`. -/
noncomputable def echoPrfCipher : SymmetricCipher :=
  prfCipher echoFamily echoFamily_polyTime echoFamily_length

/-- Concrete instantiation of `prfEncryptThenMAC` on `echoFamily`, combining `echoPrfCipher`
(`2 * n`-bit ciphertexts) with reindexed `prfMAC` (`msgLen n = 2 * n`). -/
noncomputable def echoPrfEtM : SymmetricCipher :=
  prfEncryptThenMAC echoFamily echoFamily_polyTime echoFamily_length

-- Valid `prfCipher` ciphertext `r ++ (r ⊕ m)` decrypts back to `m`.
example :
    echoPrfCipher.decrypt 2 [true, false] [true, false, false, true] =
      some [true, true] := by
  rfl

-- `prfCipher.encrypt` is genuinely randomized: two distinct ciphertexts of the same plaintext
-- `[true, true]` under the same key `[true, false]` both lie in the support of `encrypt`.
example :
    [false, false, true, true] ∈
        (ProbComp.eval (echoPrfCipher.encrypt 2 [true, false] [true, true])).support ∧
      [true, false, false, true] ∈
        (ProbComp.eval (echoPrfCipher.encrypt 2 [true, false] [true, true])).support ∧
      ([false, false, true, true] : List Bool) ≠ [true, false, false, true] := by
  simp only [echoPrfCipher, prfCipher, echoFamily, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff,
    BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
  refine ⟨⟨[false, false], rfl, rfl⟩, ⟨[true, false], rfl, rfl⟩, by decide⟩

-- Wrong-length ciphertext is rejected by `prfCipher.decrypt`.
example :
    echoPrfCipher.decrypt 2 [true, false] [true, false, false] = none := by
  rfl

-- Valid `encryptThenMAC` ciphertext decrypts back to the original `n`-bit plaintext.
example :
    echoPrfEtM.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      (encProd encBits encBits
        ([true, false, false, true], [true, false, false, true])) =
    some [true, true] := by
  rfl

-- Tampering with the MAC tag causes `encryptThenMAC.decrypt` to reject with `none`.
example :
    echoPrfEtM.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      (encProd encBits encBits
        ([true, false, false, true], [true, false, false, false])) =
    none := by
  rfl

-- Non-canonical framing is rejected by `encryptThenMAC.decrypt`.
example :
    echoPrfEtM.decrypt 2
      (encProd encBits encBits ([true, false], [false, true, true, false]))
      [false, true] =
    none := by
  rfl

/- ### Concrete Reduction Certificates and Quantitative Bounds on `echoPrfCipher` and `echoPrfEtM`
-/

/-- Concrete reindexed `prfMAC` on `echoFamily` authenticating `2 * n`-bit ciphertexts. -/
noncomputable def echoPrfMAC : MACScheme :=
  (prfMAC echoFamily echoFamily_polyTime).reindex (fun n => 2 * n) (by polytime)

/-- Zero-query CPA distinguisher that always outputs `false`. -/
def zeroCPAAdversary : OracleDistinguisher :=
  fun _ _ => ProbOracleComp.sample (pure false)

theorem isOraclePPT_zeroCPAAdversary : IsOraclePPT encBool zeroCPAAdversary := by
  have hbody : IsPPTOn (encProd encUnary encBits) encBool
      (fun _ : ℕ × List Bool => (pure false : ProbComp Bool)) :=
    (ComputableInPolyTime.const false).isPPTOn
  exact hbody.isOraclePPTOn.isOraclePPT

theorem isQueryBounded_zeroCPAAdversary (n : ℕ) :
    (zeroCPAAdversary n []).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample (pure false)

/-- Zero-query CI adversary that outputs `0^n`. -/
def zeroCIAdversary : CIAdversary :=
  fun n _ => ProbOracleComp.sample (pure (List.replicate n false))

theorem isOraclePPT_zeroCIAdversary : IsOraclePPT encBits zeroCIAdversary := by
  have hrep : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by polytime
  exact hrep.isPPTOn.isOraclePPTOn.isOraclePPT

-- Composed closed-game `IsPPT` and Theorem 9.2 / Theorem 5.2 reduction `IsOraclePPT` certificates
-- on `echoPrfCipher` and `echoPrfMAC`.
example (bit : Bool) :
    IsPPT encBool
      (fun n _ =>
        echoPrfMAC.sufCmaGame
          (etmToMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfCipher.cpaGame (etmToCPAAdversary echoPrfMAC zeroCPAAdversary) bit n) ∧
    IsOraclePPT encBool
      (cpaToPrfDistinguisher (etmToCPAAdversary echoPrfMAC zeroCPAAdversary) bit) :=
  ⟨echoPrfMAC.isPPT_sufCmaGame
    (isOraclePPT_etmToMACForger echoPrfCipher echoPrfMAC (by polytime) isOraclePPT_zeroCIAdversary),
   echoPrfCipher.isPPT_cpaGame
    (isOraclePPT_etmToCPAAdversary echoPrfMAC isOraclePPT_zeroCPAAdversary) bit,
   isOraclePPT_cpaToPrfDistinguisher
    (isOraclePPT_etmToCPAAdversary echoPrfMAC isOraclePPT_zeroCPAAdversary) bit⟩

-- Quantitative Theorem 9.2 and Theorem 5.2 equations and bounds instantiated on `echoPrfCipher`,
-- `echoPrfMAC`, and `echoPrfEtM`.
example (n : ℕ) :
    Game.succProbability (ProbComp.eval (echoPrfEtM.ciGame zeroCIAdversary n)) =
      Game.succProbability
        (ProbComp.eval
          (echoPrfMAC.sufCmaGame
            (etmToMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary) n)) := by
  have htag (km : List Bool) (hkm : km ∈ (ProbComp.eval (echoPrfMAC.keyGen n)).support)
      (c : List Bool) (_hc : c.length = echoPrfMAC.msgLen n)
      (tag : List Bool) (htag : tag ∈ (ProbComp.eval (echoPrfMAC.sign km c)).support) :
      tag.length ≤ 2 * n := by
    change km ∈ (ProbComp.eval (BitString.sampleList (2 * n))).support at hkm
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hkm
    change tag ∈ (ProbComp.eval (pure (prfOracle echoFamily km.length km c))).support at htag
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    unfold prfOracle
    split_ifs with hlen
    · exact (echoFamily_length km c hlen).le.trans hkm.le
    · simp
  exact succProbability_ciGame_encryptThenMAC_eq echoPrfCipher echoPrfMAC
    (prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length)
    (fun n => 2 * n) zeroCIAdversary n htag

example (n Q : ℕ) (cpaAdv : OracleDistinguisher)
    (hq : (etmToCPAAdversary echoPrfMAC cpaAdv n []).IsQueryBounded Q) :
    (Game.advantage
        (ProbComp.eval (echoPrfEtM.cpaGame cpaAdv false n))
        (ProbComp.eval (echoPrfEtM.cpaGame cpaAdv true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (prfRealGame id echoFamily
            (cpaToPrfDistinguisher (etmToCPAAdversary echoPrfMAC cpaAdv) false) n))
        (ProbComp.eval
          (prfIdealGame id id
            (cpaToPrfDistinguisher (etmToCPAAdversary echoPrfMAC cpaAdv) false) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval
          (prfRealGame id echoFamily
            (cpaToPrfDistinguisher (etmToCPAAdversary echoPrfMAC cpaAdv) true) n))
        (ProbComp.eval
          (prfIdealGame id id
            (cpaToPrfDistinguisher (etmToCPAAdversary echoPrfMAC cpaAdv) true) n)) : ℝ) +
      2 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  have heq :
      Game.advantage
        (ProbComp.eval (echoPrfEtM.cpaGame cpaAdv false n))
        (ProbComp.eval (echoPrfEtM.cpaGame cpaAdv true n)) =
      Game.advantage
        (ProbComp.eval
          (echoPrfCipher.cpaGame (etmToCPAAdversary echoPrfMAC cpaAdv) false n))
        (ProbComp.eval
          (echoPrfCipher.cpaGame (etmToCPAAdversary echoPrfMAC cpaAdv) true n)) :=
    advantage_cpaGame_encryptThenMAC_eq echoPrfCipher echoPrfMAC
      (prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length)
      cpaAdv n
  rw [heq]
  exact advantage_cpaGame_prfCipher_le echoFamily echoFamily_polyTime echoFamily_length
    (etmToCPAAdversary echoPrfMAC cpaAdv) n Q hq

example (n : ℕ) :
    (Game.advantage
        (ProbComp.eval (echoPrfCipher.cpaGame zeroCPAAdversary false n))
        (ProbComp.eval (echoPrfCipher.cpaGame zeroCPAAdversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame id echoFamily (cpaToPrfDistinguisher zeroCPAAdversary false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher zeroCPAAdversary false) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (prfRealGame id echoFamily (cpaToPrfDistinguisher zeroCPAAdversary true) n))
        (ProbComp.eval
          (prfIdealGame id id (cpaToPrfDistinguisher zeroCPAAdversary true) n)) : ℝ) := by
  have h := advantage_cpaGame_prfCipher_le echoFamily echoFamily_polyTime echoFamily_length
    zeroCPAAdversary n 0 (isQueryBounded_zeroCPAAdversary n)
  simpa [echoPrfCipher] using h

/- ### One-Time Encrypt-then-MAC and Query-Count Preservation Certificates -/

theorem isQueryBounded_zeroCIAdversary (n : ℕ) :
    (zeroCIAdversary n []).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample (pure (List.replicate n false))

-- Composed closed-game `IsPPT` and query-bound preservation certificates for multi-query and
-- one-time Theorem 9.2 reductions on `echoPrfCipher` and `echoPrfMAC`.
example (bit : Bool) (n : ℕ) :
    IsPPT encBool
      (fun n _ =>
        echoPrfMAC.sufOneTimeGame
          (etmToOneTimeMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary) n) ∧
    IsPPT encBool
      (fun n _ =>
        echoPrfCipher.cpaOneTimeGame
          (etmToOneTimeCPAAdversary echoPrfMAC zeroCPAAdversary) bit n) ∧
    (etmToMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary n []).IsQueryBounded
      0 ∧
    (etmToOneTimeMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary n
      []).IsQueryBounded 0 ∧
    (etmToCPAAdversary echoPrfMAC zeroCPAAdversary n []).IsQueryBounded 0 ∧
    (etmToOneTimeCPAAdversary echoPrfMAC zeroCPAAdversary n []).IsQueryBounded 0 :=
  ⟨echoPrfMAC.isPPT_sufOneTimeGame
    (isOraclePPT_etmToOneTimeMACForger echoPrfCipher echoPrfMAC (by polytime)
      isOraclePPT_zeroCIAdversary),
   echoPrfCipher.isPPT_cpaOneTimeGame
    (isOraclePPT_etmToOneTimeCPAAdversary echoPrfMAC isOraclePPT_zeroCPAAdversary) bit,
   isQueryBounded_etmToMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary n []
    (isQueryBounded_zeroCIAdversary n),
   isQueryBounded_etmToOneTimeMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary n
    [] (isQueryBounded_zeroCIAdversary n),
   isQueryBounded_etmToCPAAdversary echoPrfMAC zeroCPAAdversary n []
    (isQueryBounded_zeroCPAAdversary n),
   isQueryBounded_etmToOneTimeCPAAdversary echoPrfMAC zeroCPAAdversary n []
    (isQueryBounded_zeroCPAAdversary n)⟩

-- Quantitative one-time Theorem 9.2 equalities instantiated on `echoPrfCipher`, `echoPrfMAC`, and
-- `echoPrfEtM`.
example (n : ℕ) :
    Game.succProbability (ProbComp.eval (echoPrfEtM.ciOneTimeGame zeroCIAdversary n)) =
      Game.succProbability
        (ProbComp.eval
          (echoPrfMAC.sufOneTimeGame
            (etmToOneTimeMACForger echoPrfCipher echoPrfMAC (fun n => 2 * n) zeroCIAdversary)
            n)) ∧
    Game.advantage
        (ProbComp.eval (echoPrfEtM.cpaOneTimeGame zeroCPAAdversary false n))
        (ProbComp.eval (echoPrfEtM.cpaOneTimeGame zeroCPAAdversary true n)) =
      Game.advantage
        (ProbComp.eval
          (echoPrfCipher.cpaOneTimeGame
            (etmToOneTimeCPAAdversary echoPrfMAC zeroCPAAdversary) false n))
        (ProbComp.eval
          (echoPrfCipher.cpaOneTimeGame
            (etmToOneTimeCPAAdversary echoPrfMAC zeroCPAAdversary) true n)) := by
  have htag (km : List Bool) (hkm : km ∈ (ProbComp.eval (echoPrfMAC.keyGen n)).support)
      (c : List Bool) (_hc : c.length = echoPrfMAC.msgLen n)
      (tag : List Bool) (htag : tag ∈ (ProbComp.eval (echoPrfMAC.sign km c)).support) :
      tag.length ≤ 2 * n := by
    change km ∈ (ProbComp.eval (BitString.sampleList (2 * n))).support at hkm
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hkm
    change tag ∈ (ProbComp.eval (pure (prfOracle echoFamily km.length km c))).support at htag
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    unfold prfOracle
    split_ifs with hlen
    · exact (echoFamily_length km c hlen).le.trans hkm.le
    · simp
  exact ⟨succProbability_ciOneTimeGame_encryptThenMAC_eq echoPrfCipher echoPrfMAC
    (prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length)
    (fun n => 2 * n) zeroCIAdversary n htag,
   advantage_cpaOneTimeGame_encryptThenMAC_eq echoPrfCipher echoPrfMAC
    (prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length)
    zeroCPAAdversary n⟩

end CslibFrontierTests.Crypto.EncryptThenMAC

end

section

namespace CslibFrontierTests.Crypto.EncryptThenMACPartialTag

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-- Toy length-preserving family returning its query unchanged. -/
def echoFamily (_ x : List Bool) : List Bool := x

theorem echoFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => echoFamily pair.1 pair.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.snd encBits encBits

theorem echoFamily_length (key query : List Bool) (hq : query.length = key.length) :
    (echoFamily key query).length = key.length :=
  hq

/-- Toy deterministic MAC scheme whose tag equals the message itself (`msgLen n = n`). -/
def echoMAC : MACScheme where
  msgLen n := n
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ msg tag := msg == tag
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by polytime
  verify_sign n km _ msg _ tag htag := by
    change tag ∈ (ProbComp.eval (pure msg)).support at htag
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    exact beq_self_eq_true _

/-- Concrete `prfCipherPartialTag` instantiated with `echoFamily` and `echoMAC`. -/
private noncomputable def echoPrfPartialTag : SymmetricCipher :=
  prfCipherPartialTag echoFamily echoFamily_polyTime echoFamily_length echoMAC (fun _ => rfl)

/- ### Concrete checks: `flipHeadBit`, IV-bit-flip forgery, and body tamper rejection -/

-- `flipHeadBit` flips the leading bit of a non-empty bit string.
example : flipHeadBit [false, true, true, false] = [true, true, true, false] :=
  rfl

-- Flipping the first bit of the unauthenticated IV changes the framed ciphertext while still
-- passing `echoPrfPartialTag.decrypt`, whereas tampering with the MAC-protected body fails.
example :
    let ke := [true, false]
    let km : List Bool := []
    let k := encProd encBits encBits (ke, km)
    let cFull := [false, true, true, false]
    let tag := [true, false]
    let honestCt := encProd encBits encBits (cFull, tag)
    let flippedIvCt := encProd encBits encBits (flipHeadBit cFull, tag)
    let tamperedBodyCt := encProd encBits encBits ([false, true, true, true], tag)
    flippedIvCt ≠ honestCt ∧
    echoPrfPartialTag.decrypt 2 k honestCt = some [true, true] ∧
    (echoPrfPartialTag.decrypt 2 k flippedIvCt).isSome = true ∧
    echoPrfPartialTag.decrypt 2 k tamperedBodyCt = none ∧
    echoPrfPartialTag.decrypt 2 k [false, true] = none := by
  simp only [echoPrfPartialTag, prfCipherPartialTag, encryptThenMAC, partialTagMAC, echoMAC,
    flipHeadBit]
  decide

/- ### `CiphertextLengthLE` bound, `n = 0` & short-`ctBound` failures, and `n = 2` win -/

/-- Honest ciphertexts of `echoPrfPartialTag` on `n`-bit plaintexts have length `≤ 5 * n + 1`. -/
private theorem echoPrfPartialTag_ctBound (n : ℕ) :
    echoPrfPartialTag.CiphertextLengthLE n (5 * n + 1) := by
  intro k hk msg hmsg ct hct
  simp only [echoPrfPartialTag, prfCipherPartialTag, encryptThenMAC, partialTagMAC,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk hct
  obtain ⟨ke, hke, km, _, rfl⟩ := hk
  rw [undelimit_encProd_encBits] at hct
  obtain ⟨cFull, hcFull, tag, htag, rfl⟩ := hct
  have hcFullLen : cFull.length = 2 * n :=
    prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length n ke hke
      msg hmsg cFull hcFull
  have hcHalf : cFull.length / 2 = n := by rw [hcFullLen]; omega
  rw [hcHalf] at htag
  change tag ∈ (ProbComp.eval (pure (cFull.drop n))).support at htag
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
  subst htag
  simp only [length_encProd, encBits_apply, List.length_drop, hcFullLen]
  omega

-- At `n = 0` (`1 ≤ n` violated), `flipHeadBit [] = [true]`, so `partialTagCIAdversary`
-- outputs a `1`-bit candidate that fails the `2 * 0`-bit length check in decryption, losing
-- `ciOneTimeGame` with probability `1`.
example :
    ProbComp.eval
        (echoPrfPartialTag.ciOneTimeGame (partialTagCIAdversary (fun m => 5 * m + 1)) 0) =
      PMF.pure false := by
  simp only [SymmetricCipher.ciOneTimeGame, partialTagCIAdversary, SymmetricCipher.maulCIAdversary,
    runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  have hk' := hk
  simp only [echoPrfPartialTag, prfCipherPartialTag, encryptThenMAC, partialTagMAC,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk'
  obtain ⟨ke, hke, km, _, rfl⟩ := hk'
  simp only [SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil,
    List.length_replicate, beq_self_eq_true, Bool.and_self, ↓reduceIte, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  rw [List.take_of_length_le (echoPrfPartialTag_ctBound 0 _ hk [] rfl ct hct)]
  simp only [echoPrfPartialTag, prfCipherPartialTag, encryptThenMAC, partialTagMAC,
    undelimit_encProd_encBits, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨cFull, hcFull, tag, _, rfl⟩ := hct
  have hcFullLen : cFull.length = 2 * 0 :=
    prfCipher_ciphertext_length echoFamily echoFamily_polyTime echoFamily_length 0 ke hke
      [] rfl cFull hcFull
  have hNil : cFull = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hNil
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    show flipHeadBit [] = [true] from rfl]
  simp only [echoPrfPartialTag, prfCipherPartialTag, encryptThenMAC, partialTagMAC,
    undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  simp

-- When `ctBound` violates `CiphertextLengthLE` (`ctBound _ = 0` at `n = 2`), the reply is cut to
-- `[]`, producing an ill-sized forgery that fails decryption, so the adversary loses
-- `ciOneTimeGame`.
example :
    ProbComp.eval
        (echoPrfPartialTag.ciOneTimeGame (partialTagCIAdversary (fun _ => 0)) 2) =
      PMF.pure false := by
  simp only [SymmetricCipher.ciOneTimeGame, partialTagCIAdversary, SymmetricCipher.maulCIAdversary,
    runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp only [SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil,
    List.length_replicate, beq_self_eq_true, Bool.and_self, ↓reduceIte, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp [echoPrfPartialTag, prfCipherPartialTag, encryptThenMAC, partialTagMAC, flipHeadBit,
    undelimit]

-- For `n = 2 ≥ 1`, `partialTagCIAdversary` wins `ciOneTimeGame` with probability `1`, satisfies
-- `IsOraclePPT` and 1-query boundedness, and yields an `IsPPT` closed game.
example :
    IsOraclePPT encBits (partialTagCIAdversary (fun m => 5 * m + 1)) ∧
    (partialTagCIAdversary (fun m => 5 * m + 1) 2 []).IsQueryBounded 1 ∧
    IsPPT encBool
      (fun n _ => echoPrfPartialTag.ciOneTimeGame (partialTagCIAdversary (fun m => 5 * m + 1)) n) ∧
    ProbComp.eval
        (echoPrfPartialTag.ciOneTimeGame (partialTagCIAdversary (fun m => 5 * m + 1)) 2) =
      PMF.pure true :=
  ⟨isOraclePPT_partialTagCIAdversary (by polytime),
   isQueryBounded_partialTagCIAdversary (fun m => 5 * m + 1) 2 [],
   echoPrfPartialTag.isPPT_ciOneTimeGame (isOraclePPT_partialTagCIAdversary (by polytime)),
   eval_ciOneTimeGame_prfCipherPartialTag_partialTagCIAdversary echoFamily echoFamily_polyTime
     echoFamily_length echoMAC (fun _ => rfl) (fun m => 5 * m + 1) (by decide)
     (echoPrfPartialTag_ctBound 2)⟩

/- ### Non-vacuous `PseudorandomFunction` / `prfMAC` instantiation -/

end CslibFrontierTests.Crypto.EncryptThenMACPartialTag

end

section

namespace Cslib.Crypto

open Turing.MultiTapeTM

example (n : ℕ) (aux : List Bool) :
    encETMCallerParam ⟨n, aux⟩ = encProd encUnary encBits (n, aux) := rfl

example (n : ℕ) (aux key : List Bool) :
    encETMCaller ⟨⟨n, aux⟩, key⟩ =
      encProd (encProd encUnary encBits) encBits ((n, aux), key) := rfl

example (tag : Unit) (msg : List Bool) :
    encETMReq ⟨tag, msg⟩ = encProd (encFinEnum Unit) encBits (tag, msg) := rfl

example {S : Type} (encS : S ↪ List Bool) (n : ℕ) (aux key : List Bool) (tag : Unit)
    (msg : List Bool) (state : S) :
    encETMHandlerIn S encS ⟨⟨⟨n, aux⟩, key⟩, ⟨tag, msg⟩, state⟩ =
      encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) encS)
        (((n, aux), key), ((tag, msg), state)) := rfl

example {α S : Type} (encA : α ↪ List Bool) (encS : S ↪ List Bool) (n : ℕ) (aux key : List Bool)
    (out : α) (state : S) :
    encETMPostIn α S encA encS ⟨⟨⟨n, aux⟩, key⟩, out, state⟩ =
      encProd (encProd (encProd encUnary encBits) encBits) (encProd encA encS)
        (((n, aux), key), (out, state)) := rfl

end Cslib.Crypto

end
