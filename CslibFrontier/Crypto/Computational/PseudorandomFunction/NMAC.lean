/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade
import CslibFrontier.Crypto.Primitives.UHF.Cascade
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Security of nested MAC as a pseudorandom function

NMAC applies the base PRF under an independent key to a cascade digest embedded in the PRF's
input space. This module uses the zero-padding embedding of [BonehShoup2023], v0.6, §6.5.1.2,
printed p. 234 and Figure 6.5b on p. 233. At level `n` the two keys and replies have `n` bits.
The block width may be larger than `n`. Valid messages have zero to the prescribed number of
whole blocks. Both games answer malformed words with the empty word.

## Main definitions

* `Cslib.Crypto.PRF.nmacDigest`: the zero-padded cascade digest for outer PRF evaluation.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOver.nmac_indistinguishable`: the zero-padding word model
  of Theorem 6.7 against uniform strict oracle-PPT tests.
* `Cslib.Crypto.PRF.advantage_nmac_le`: the pointwise bound (6.20) with the exact
  digest-collision pair count.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Evaluate the cascade on complete blocks, then append zeros to embed its output in a block.
The number of zeros is the block width at level `n` minus the inner key length. -/
@[expose] def PRF.nmacDigest (width : ℕ → ℕ) (F : List Bool → List Bool → List Bool)
    (n : ℕ) (key msg : List Bool) : List Bool :=
  cascadeFamily width F key msg ++ List.replicate (width n - key.length) false

/-- The padded digest occupies exactly one block if the inner key fits in that block. -/
theorem PRF.length_nmacDigest {width : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {n : ℕ} {key : List Bool} (hk : key.length ≤ width n) (msg : List Bool) :
    (PRF.nmacDigest width F n key msg).length = width n := by
  rw [PRF.nmacDigest, List.length_append, length_cascadeFamily hlen, List.length_replicate,
    Nat.add_sub_of_le hk]

/-- Polynomial-time evaluation of the cascade and its fixed zero padding. The encoding
frames the unary level before the key and message words. -/
theorem PRF.computableInPolyTime_nmacDigest {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hlen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hF : ComputableInPolyTime (fun p => F p.1 p.2) (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p => PRF.nmacDigest width F p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  have _ := computableInPolyTime_cascadeFamily hWidth hlen hF
  realize_ppt [PRF.nmacDigest]

private theorem multiQueryGame_nmacDigest {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (ℓ : ℕ → ℕ) (guess : ℕ × ℕ → ProbComp (List (List Bool))) (n : ℕ)
    (hFits : n ≤ width n) :
    UHF.multiQueryGame pure (fun k _ => PRF.boundedBlockWordValid width ℓ k)
      (PRF.hashThenPRFWordHash id width (PRF.nmacDigest width F)) guess n =
    UHF.multiQueryGame pure (fun _ d => PRF.boundedBlockWordValid width ℓ d)
      (fun _ d (key : BitString d) => cascadeFamily width F (List.ofFn key)) guess n := by
  rw [PRF.multiQueryGame_hashThenPRFWordHash_eq guess n
    (fun key msg hk _ => PRF.length_nmacDigest hlen (hk.trans_le hFits) msg)]
  refine UHF.multiQueryGame_congr (fun _ _ => rfl) fun _ _ key left right _ _ => ?_
  constructor
  · exact List.append_cancel_right
  · intro h
    simp only [PRF.nmacDigest, h]

/-- Theorem 6.7 of [BonehShoup2023], v0.6, §6.5.1.2, printed p. 234, for word NMAC with the
zero-padding embedding. A PRF from `width n` bits to `n` bits with `n`-bit keys yields a PRF on
zero to `ℓ n` whole blocks. The width and block cap are computable in polynomial time in unary.
The real game uses independent uniform keys. The ideal uses a lazy random function on the same
domain. Uniform strict oracle-PPT tests have negligible distinguishing advantage. -/
theorem PseudorandomFunctionOver.nmac_indistinguishable
    {width ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id F)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hFits : ∀ n, n ≤ width n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.hashThenPRFWordRealGame id
        (PRF.boundedBlockWordValid width ℓ) (PRF.nmacDigest width F) F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id
        (PRF.boundedBlockWordValid width ℓ) A (n, []))).map Prod.fst) (IsOraclePPT encBool) := by
  intro A hA
  let valid := PRF.boundedBlockWordValid width ℓ
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hWidth hℓ
  have hOuter := hF.secure _ (PRF.isOraclePPT_hashThenPRFWordReduction (keyLen := id) (outLen := id)
    (valid := valid) (H := PRF.nmacDigest width F) .id' .id' hValid
    (PRF.computableInPolyTime_nmacDigest hWidth hF.length_eq hF.polyTime) hA)
  have _ := PRF.isPPTOn_hashThenPRFWordIdealQueries (valid := valid) (outLen := id) .id' hValid hA
  have hCascade := hF.isMultiQueryUHF_cascade hWidth hℓ (valid := valid) hValid
    (fun _ _ h => (PRF.boundedBlockWordValid_spec.mp h).1)
    (fun _ _ h => (PRF.boundedBlockWordValid_spec.mp h).2)
    (negligible_inv_two_pow_comp_of_le hFits)
  have _ := hCascade.negligible_succProbability
    (fun p : ℕ × ℕ => PRF.hashThenPRFWordIdealQueries id valid A (p.1, [])) (by realize_ppt)
  negligible using fun n => by
    have hDigestWidth (key msg : List Bool) (hk : key.length = n) :=
      PRF.length_nmacDigest hF.length_eq (hk.trans_le (hFits n)) msg
    simpa only [valid, multiQueryGame_nmacDigest hF.length_eq ℓ _ n (hFits n)] using
      PRF.advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id) valid
        (PRF.nmacDigest width F) F n
        (fun key msg hk _ => hDigestWidth key msg hk)
        (fun key hashKey msg hk hh _ =>
          hk ▸ (hF.length_eq key _ (hk.symm ▸ hDigestWidth hashKey msg hh)).le) A

/-- The pointwise word-model bound (6.20) of [BonehShoup2023], v0.6, §6.5.1.2, printed p. 234,
with the exact digest-collision pair count. The cascade digest fits in one base-PRF block.
Both wrappers are strict oracle PPT and make at most `Q` queries at level `n`. The outer
wrapper forwards padded digests under a sampled cascade key. The inner wrapper uses the
ideal query collector when a delimiter is needed. At positive width, if the query cap exceeds
the alphabet size, the birthday term already bounds advantage by one. The choice of inner
program may depend on `n`. -/
theorem PRF.advantage_nmac_le
    {width ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p => F p.1 p.2) (encProd encBits encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) (n Q : ℕ)
    (hQ : (A n []).IsQueryBounded Q) (hFits : n ≤ width n) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let outer := PRF.hashThenPRFWordReduction id id valid (PRF.nmacDigest width F) A
    IsOraclePPT encBool outer ∧ (outer n []).IsQueryBounded Q ∧
    ∃ inner : OracleDistinguisher, IsOraclePPT encBool inner ∧ (inner n []).IsQueryBounded Q ∧
      Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (PRF.nmacDigest width F) F A n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
        Game.advantage (ProbComp.eval (prfRealGame width F outer n))
            (ProbComp.eval (prfIdealGame width id outer n)) +
          ((Q * (ℓ n + 1) : ℕ) * Game.advantage (ProbComp.eval (prfRealGame width F inner n))
            (ProbComp.eval (prfIdealGame width id inner n)) + Q.choose 2 / (2 : ℝ≥0) ^ n) := by
  intro valid outer
  let guess := fun p : ℕ × ℕ => PRF.hashThenPRFWordIdealQueries id valid A (p.1, [])
  have hValid := PRF.computableInPolyTime_boundedBlockWordValid hWidth hℓ
  have hOuterPPT : IsOraclePPT encBool outer :=
    PRF.isOraclePPT_hashThenPRFWordReduction (keyLen := id) (outLen := id) (valid := valid)
      (H := PRF.nmacDigest width F) .id' .id' hValid
      (PRF.computableInPolyTime_nmacDigest hWidth hLen hEval) hA
  refine ⟨hOuterPPT, PRF.isQueryBounded_hashThenPRFWordReduction id id valid _ hQ, ?_⟩
  by_cases hLarge : 0 < width n ∧ 2 ^ width n < Q
  · refine ⟨fun _ _ => pure false, (ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn,
      .pure _ _, (Game.advantage_le_one _ _).trans ?_⟩
    have hAlphabet : 2 ≤ 2 ^ width n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hLarge.1
    have hChoose : Q ≤ Q.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
      exact Nat.mul_le_mul_left _ (by omega)
    have hCount : (2 : ℕ) ^ n ≤ Q.choose 2 :=
      (Nat.pow_le_pow_right (by decide) hFits).trans (hLarge.2.le.trans hChoose)
    have hBirthday : (1 : ℝ≥0) ≤ Q.choose 2 / (2 : ℝ≥0) ^ n := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hCount
    exact (hBirthday.trans le_add_self).trans le_add_self
  have _ := PRF.isPPTOn_hashThenPRFWordIdealQueries (valid := valid) (outLen := id) .id' hValid hA
  have hBound := UHF.succProbability_multiQueryGame_cascade_le_pointwise
    (valid := valid) guess n (ℓ n) Q hWidth hValid hLen hEval (by realize_ppt [guess])
    (fun _ h => (PRF.boundedBlockWordValid_spec.mp h).1)
    (fun _ h => (PRF.boundedBlockWordValid_spec.mp h).2)
    (fun hw _ => Nat.le_of_not_gt (fun hq => hLarge ⟨hw, hq⟩))
    (fun _ => PRF.length_le_of_mem_support_hashThenPRFWordIdealQueries hQ)
  obtain ⟨inner, hppt, hQuery, hCollision⟩ := hBound
  refine ⟨inner, hppt, hQuery, ?_⟩
  have hDigestWidth (key msg : List Bool) (hk : key.length = n) :=
    PRF.length_nmacDigest hLen (hk.trans_le hFits) msg
  refine (PRF.advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id) valid
    (PRF.nmacDigest width F) F n
    (fun key msg hk _ => hDigestWidth key msg hk)
    (fun key hashKey msg hk hh _ =>
      hk ▸ (hLen key _ (hk.symm ▸ hDigestWidth hashKey msg hh)).le) A).trans ?_
  rw [multiQueryGame_nmacDigest hLen ℓ guess n hFits]
  exact add_le_add le_rfl hCollision

end Cslib.Crypto
