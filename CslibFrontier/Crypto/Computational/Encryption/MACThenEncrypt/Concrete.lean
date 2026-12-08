/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge
public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.RandomPads
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Conditional Concrete Reduction Steps for MAC-then-Encrypt

This module packages the positive reduction inequalities for `macThenEncrypt` from
`CslibFrontier/Crypto/Computational/Encryption/MACThenEncrypt.lean`,
`CslibFrontier/Crypto/Computational/Encryption/MACThenEncrypt/EncForge.lean`, and
`CslibFrontier/Crypto/Computational/Encryption/MACThenEncrypt/RandomPads.lean` into generic
resource-parametric `Game.IndistinguishableWithin` and `Game.SuccWithin` step helpers (the
corresponding query-budget preservation lemmas live alongside the reductions in those parent
modules and in
`CslibFrontier/Crypto/Computational/Encryption/Authenticated/Malleability.lean`).

## Model and scope (`#4088`, `#640`, `#5285`, `#5293`, `#11120`)

* All three theorems below are **conditional algebraic reduction step helpers** taking explicit
  reduction-admissibility hypotheses (`hred`, `hredPRF`, `hredIdeal`), with no encoded TM/Word-RAM
  running-time or `#5285` description-size certificate. In particular, under `#5285`, instantiating
  `Within` predicates with unbounded-description computational classes (such as `IsOraclePPT`,
  `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not by itself yield satisfiable
  computational bounds or an asymptotic adversary schedule.
* `ci_macThenEncrypt_prfCipher_succWithin_le_freshPads_of_reduction_le` lifts only the random-pads
  hop (step (9.13) of [BonehShoup2023], Theorem 9.3); the remaining Game 1 ideal-MAC steps
  bounding `mteForgetfulOracle` / `mteIdealFinal` are not formalized here (`#640`).

## Main results

* `Cslib.Crypto.cpa_macThenEncrypt_indistinguishableWithin_of_reduction_le`: conditional IND-CPA
  reduction step from `E` at `ptLen n` to `macThenEncrypt E M ptLen`.
* `Cslib.Crypto.encForge_macThenEncrypt_succWithin_of_reduction_le`: conditional plaintext-integrity
  (`encForgeGame`) reduction step from `M`'s `eufCmaGame` to `macThenEncrypt E M ptLen`.
* `Cslib.Crypto.ci_macThenEncrypt_prfCipher_succWithin_le_freshPads_of_reduction_le`: conditional
  PRF + birthday hop to the forgetful-pad Game 1 for `macThenEncrypt (prfCipher family) M ptLen`
  (`#640`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.4.1, Section 9.4.4, Theorem 9.3 (pp. 373–377), and Section 9.13, Exercise 9.15(a)
  (p. 395).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 5.2, Definition 5.2 (p. 151).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- **Conditional IND-CPA step helper (`#4088`, `#5285`, `#11120`):** given a concrete IND-CPA
bound `(WithinCPA, ε)` for `E`, ciphertext length bounds `ctBound (ptLen n)` at `ptLen n`, and a
resource embedding `mapRes` for `mteToCPAAdversary M ptLen ctBound adv`, `macThenEncrypt E M ptLen`
satisfies concrete `Within`-IND-CPA with bound `fun n r => ε (ptLen n) (mapRes n r)`. Under
`#5285`, instantiating `Within` or `WithinCPA` with unbounded-description computational classes
(such as `IsOraclePPT`, `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not yield
satisfiable computational bounds or an asymptotic adversary schedule. -/
theorem cpa_macThenEncrypt_indistinguishableWithin_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) {Resource ResourceCPA : Type*}
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    {WithinCPA : ℕ → ResourceCPA → OracleDistinguisher → Prop}
    (mapRes : ℕ → Resource → ResourceCPA)
    {ε : ℕ → ResourceCPA → ℝ≥0}
    (hctBound : ∀ n, E.CiphertextLengthLE (ptLen n) (ctBound (ptLen n)))
    (hred : ∀ n r adv, Within n r adv →
      WithinCPA (ptLen n) (mapRes n r) (mteToCPAAdversary M ptLen ctBound adv))
    (hcpa : Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (E.cpaGame adv false m))
      (fun adv m => ProbComp.eval (E.cpaGame adv true m)) WithinCPA ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adv true n))
      Within (fun n r => ε (ptLen n) (mapRes n r)) := by
  intro n r adv hw
  dsimp only
  rw [← eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound adv
      false n (hctBound n),
    ← eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound adv
      true n (hctBound n)]
  exact hcpa (ptLen n) (mapRes n r) (mteToCPAAdversary M ptLen ctBound adv) (hred n r adv hw)

/-- **Conditional plaintext-integrity step helper (`#4088`, `#5285`, `#11120`):** given an upper
bound `tagBound n` on tag lengths produced by `M`, a concrete EUF-CMA bound `(WithinMAC, ε)` for
`M`, and a resource embedding `mapRes` for `mteToMACForger`, `macThenEncrypt E M ptLen` satisfies
concrete `Within`-unforgeability (`encForgeGame`) with bound `fun n r => ε n (mapRes n r)`. Under
`#5285`, instantiating `Within` or `WithinMAC` with unbounded-description computational classes
(such as `IsOraclePPT`, `Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not yield
satisfiable computational bounds or an asymptotic adversary schedule. -/
theorem encForge_macThenEncrypt_succWithin_of_reduction_le
    (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {Resource ResourceMAC : Type*}
    (Within : ℕ → Resource → CIAdversary → Prop)
    {WithinMAC : ℕ → ResourceMAC → Forger → Prop}
    (mapRes : ℕ → Resource → ResourceMAC)
    {ε : ℕ → ResourceMAC → ℝ≥0}
    (hred : ∀ n r adv, Within n r adv →
      WithinMAC n (mapRes n r) (mteToMACForger E M ptLen tagBound adv))
    (hmac : Game.SuccWithin (fun f n => ProbComp.eval (M.eufCmaGame f n)) WithinMAC ε) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).encForgeGame adv n))
      Within (fun n r => ε n (mapRes n r)) := by
  intro n r adv hw
  exact (succProbability_encForgeGame_macThenEncrypt_le E M ptLen hptLenPoly hmsgLen hpairLen
    tagBound adv n (htagBound n)).trans
    (hmac n (mapRes n r) (mteToMACForger E M ptLen tagBound adv) (hred n r adv hw))

/-- **Conditional PRF + birthday + ideal-MAC CI step (`#4088`, `#640`, `#5285`, `#11120`):** given
a concrete PRF bound `(WithinPRF, εPRF)` at `ptLen n` and a concrete ideal forgetful-MAC bound
`(WithinIdeal, εIdeal)`, `macThenEncrypt (prfCipher family) M ptLen` satisfies concrete `ciGame`
unforgeability with loss `εPRF (ptLen n) (mapResPRF n r) + q.choose 2 * 2^(-(ptLen n)) + εIdeal n
(mapResIdeal n r)`. The unfinished Game 1 ideal-MAC step bounding `mteForgetfulOracle` /
`mteIdealFinal` is tracked in `#640`. Under `#5285`, instantiating `Within`, `WithinPRF`, or
`WithinIdeal` with unbounded-description computational classes (such as `IsOraclePPT`,
`Game.WithinOracleTime`, or `Game.WithinTimeAndQueries`) does not yield satisfiable computational
bounds or an asymptotic adversary schedule. -/
theorem ci_macThenEncrypt_prfCipher_succWithin_le_freshPads_of_reduction_le
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    {Resource ResourcePRF ResourceIdeal : Type*}
    (Within : ℕ → Resource → CIAdversary → Prop)
    (qBound : ℕ → Resource → ℕ)
    {WithinPRF : ℕ → ResourcePRF → OracleDistinguisher → Prop}
    (mapResPRF : ℕ → Resource → ResourcePRF)
    {εPRF : ℕ → ResourcePRF → ℝ≥0}
    {WithinIdeal : ℕ → ResourceIdeal → CIAdversary → Prop}
    (mapResIdeal : ℕ → Resource → ResourceIdeal)
    {εIdeal : ℕ → ResourceIdeal → ℝ≥0}
    (hq : ∀ n r adv, Within n r adv → Game.WithinQueries n (qBound n r) adv)
    (hredPRF : ∀ n r adv, Within n r adv →
      WithinPRF (ptLen n) (mapResPRF n r) (mteCIToPrfDistinguisher M ptLen adv))
    (hprf : Game.IndistinguishableWithin
      (fun d m => ProbComp.eval (prfRealGame id family d m))
      (fun d m => ProbComp.eval (prfIdealGame id id d m)) WithinPRF εPRF)
    (hredIdeal : ∀ n r adv, Within n r adv → WithinIdeal n (mapResIdeal n r) adv)
    (hideal : Game.SuccWithin
      (fun adv n => (ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
          (mteIdealFinal M n (ptLen n) km))
      WithinIdeal εIdeal) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen).ciGame
          adv n))
      Within
      (fun n r =>
        εPRF (ptLen n) (mapResPRF n r) +
          ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ +
          εIdeal n (mapResIdeal n r)) := by
  intro n r adv hw
  have hfresh := eval_ciGame_macThenEncrypt_prfCipher_le_freshPads family hpoly hlen M ptLen
    hptLenPoly hmono hmsgLen hpairLen adv (fun _ => qBound n r) n (hq n r adv hw)
  have hprfBound := hprf (ptLen n) (mapResPRF n r)
    (mteCIToPrfDistinguisher M ptLen adv) (hredPRF n r adv hw)
  have hidealBound := hideal n (mapResIdeal n r) adv (hredIdeal n r adv hw)
  dsimp only at hprfBound hidealBound
  have hbirth : (((((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ : ℝ≥0) : ℝ≥0∞)) =
      ↑((qBound n r).choose 2) * (1 / 2 ^ ptLen n) := by
    rw [one_div, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv (by positivity),
      ENNReal.coe_pow]
    rfl
  have hidealTrue : ((ProbComp.eval (M.keyGen n)).bind fun km =>
      (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
        (mteIdealFinal M n (ptLen n) km)) true ≤ ↑(εIdeal n (mapResIdeal n r)) := by
    have hcoe : ((ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
          (mteIdealFinal M n (ptLen n) km)) true =
        (Game.succProbability ((ProbComp.eval (M.keyGen n)).bind fun km =>
          (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
            (mteIdealFinal M n (ptLen n) km)) : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm
    rw [hcoe]
    exact ENNReal.coe_le_coe.mpr hidealBound
  have hbound : ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen
      hpairLen).ciGame adv n).eval true ≤
      ((εPRF (ptLen n) (mapResPRF n r) +
        ((qBound n r).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ +
        εIdeal n (mapResIdeal n r) : ℝ≥0) : ℝ≥0∞) := by
    refine hfresh.trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_add, hbirth]
    exact add_le_add (add_le_add (ENNReal.coe_le_coe.mpr hprfBound) le_rfl) hidealTrue
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top hbound

end Cslib.Crypto
