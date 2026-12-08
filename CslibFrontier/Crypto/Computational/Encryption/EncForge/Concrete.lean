/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.EncForge
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of fresh-message encryption unforgeability (`EncForge`)

Concrete `Game.SuccWithin` transfers and certified `0`-query vs. `1`-query forgery separations for
`Cslib.Crypto.SymmetricCipher.encForgeGame` and `Cslib.Crypto.SymmetricCipher.EncForge`:

* **Concrete `CI ⇒ EncForge` transfer:** `encForge_succWithin_of_ci` transfers concrete
  `(Within, ε)` ciphertext-integrity bounds to `encForgeGame` with zero overhead and zero loss.
* **Concrete Encrypt-then-MAC `EUFCMA ⇒ EncForge` transfer:**
  `encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma` preserves exact query counts `q`
  under `Game.WithinQueries` via `isQueryBounded_etmToMACForger`.
* **Certified `0`-query-`2⁻ⁿ` vs. `1`-query-`1` separation (`keyTagXorCipher`):** a keyed-tag
  one-time XOR scheme without ciphertext freshness protection achieves concrete `0`-query security
  `≤ (2 ^ n)⁻¹` (`succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le`,
  `keyTagXorCipher_zeroQuery_succWithin`), yet is broken with probability `1` in `1` query for
  every `n ≥ 1` by mauling the payload with `flipHeadBit`
  (`succProbability_encForgeGame_keyTagXorCipher_oneQuery`, `isOraclePPT_flipHeadMaul`,
  `not_keyTagXorCipher_encForge`).

## Main definitions

* `Cslib.Crypto.keyTagXorCipher`: symmetric cipher separating `0`-query `(2 ^ n)⁻¹` security from
  `1`-query `EncForge` insecurity.

## Main results

* `Cslib.Crypto.SymmetricCipher.encForge_succWithin_of_ci`: concrete zero-loss ciphertext-integrity
  to `encForgeGame` transfer.
* `Cslib.Crypto.encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma`: concrete query-bounded
  Encrypt-then-MAC transfer from `EUFCMA`.
* `Cslib.Crypto.succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le`,
  `Cslib.Crypto.keyTagXorCipher_zeroQuery_succWithin`: `2⁻ⁿ` concrete `0`-query bound for
  `keyTagXorCipher`.
* `Cslib.Crypto.succProbability_encForgeGame_keyTagXorCipher_oneQuery`,
  `Cslib.Crypto.isOraclePPT_flipHeadMaul`, `Cslib.Crypto.not_keyTagXorCipher_encForge`: exact `1`
  forgery probability in `1` query for `n ≥ 1` and asymptotic `EncForge` refutation.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 5.2 (Definition 5.2, p. 151) and Exercise 5.5 (p. 165).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 9.1 and 9.4.1 (pp. 358–368).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace SymmetricCipher

/-! ### Concrete `CI ⇒ EncForge` transfer -/

/-- Zero-loss, zero-overhead concrete `CI ⇒ EncForge` transfer over any resource predicate `Within`.
-/
theorem encForge_succWithin_of_ci {Resource : Type*} (E : SymmetricCipher)
    {Within : ℕ → Resource → CIAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hci : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) Within ε) :
    Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n)) Within ε :=
  fun n r A hw => (E.succProbability_encForgeGame_le_ciGame A n).trans (hci n r A hw)

end SymmetricCipher

/-! ### Concrete Encrypt-then-MAC `EUFCMA ⇒ EncForge` transfer -/

/-- Query-preserving concrete `Game.WithinQueries` transfer for
`(encryptThenMAC E M hctLen).encForgeGame` from `M.eufCmaGame`, using
`isQueryBounded_etmToMACForger`. -/
theorem encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      Game.WithinQueries ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame A n))
      Game.WithinQueries ε := by
  intro n q A hq
  refine (succProbability_encForgeGame_encryptThenMAC_le E M hctLen tagBound A n
    (htagBound n)).trans ?_
  exact hmac n q (etmToMACForger E M tagBound A)
    (isQueryBounded_etmToMACForger E M tagBound A n [] hq)

/-! ### Certified `0`-query-`2⁻ⁿ` vs `1`-query-`1` separation (`keyTagXorCipher`) -/

private noncomputable def keyTagXorKeyGen (n : ℕ) : ProbComp (List Bool) := do
  let k₁ ← BitString.sampleList n
  let k₂ ← BitString.sampleList n
  return k₁ ++ k₂

private def keyTagXorEncrypt (k msg : List Bool) : ProbComp (List Bool) :=
  pure (k.take msg.length ++ List.zipWith xor (k.drop msg.length) msg)

private def keyTagXorDecrypt (n : ℕ) (k ct : List Bool) : Option (List Bool) :=
  if ct.length == 2 * n && ct.take n == k.take n then
    some (List.zipWith xor (k.drop n) (ct.drop n))
  else
    none

private theorem isPPTOn_keyTagXorEncrypt :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => keyTagXorEncrypt p.2.1 p.2.2) := by
  have htake : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.1.take p.2.2.length)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
  have hdrop : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.1.drop p.2.2.length)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)
  have hxor : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.zipWith xor (p.2.1.drop p.2.2.length) p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.bitsZipWithInput xor hdrop (by fun_prop)
  exact (ComputableInPolyTime.bitsAppend htake hxor).isPPTOn.congr fun ⟨_, _, _⟩ => rfl

private theorem computableInPolyTime_keyTagXorDecrypt :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => keyTagXorDecrypt p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  let EIn := encProd encUnary (encProd encBits encBits)
  have htakeCt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.take p.1)
      EIn encBits := ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
  have htakeK : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.take p.1)
      EIn encBits := ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.length == 2 * p.1)
      EIn encBool := ComputableInPolyTime.beq (encB := encUnary) (by fun_prop) (by fun_prop)
  have heq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2.take p.1 == p.2.1.take p.1)
      EIn encBool := ComputableInPolyTime.beq (encB := encBits) htakeCt htakeK
  have hdropK : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.drop p.1)
      EIn encBits := ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)
  have hdropCt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.drop p.1)
      EIn encBits := ComputableInPolyTime.bitsDropWithInput (by fun_prop) (by fun_prop)
  have hzip : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => List.zipWith xor (p.2.1.drop p.1) (p.2.2.drop p.1))
      EIn encBits := ComputableInPolyTime.bitsZipWithInput xor hdropK hdropCt
  exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_and.comp (hlen.prod heq))
    ((ComputableInPolyTime.optionSome encBits).comp hzip) (ComputableInPolyTime.const none)

private theorem decrypt_encrypt_keyTagXor :
    ∀ n k, k ∈ (ProbComp.eval (keyTagXorKeyGen n)).support →
      ∀ msg, msg.length = n → ∀ ct ∈ (ProbComp.eval (keyTagXorEncrypt k msg)).support,
        keyTagXorDecrypt n k ct = some msg := by
  intro n k hk msg hmsg ct hct
  simp only [keyTagXorKeyGen, keyTagXorEncrypt, keyTagXorDecrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk hct ⊢
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hk
  have hk₁Len : k₁.length = n := BitString.length_of_mem_support_uniformList hk₁
  have hk₂Len : k₂.length = n := BitString.length_of_mem_support_uniformList hk₂
  subst hct
  have htake : (k₁ ++ k₂).take msg.length = k₁ := by rw [hmsg, ← hk₁Len, List.take_left]
  have hdrop : (k₁ ++ k₂).drop msg.length = k₂ := by rw [hmsg, ← hk₁Len, List.drop_left]
  have hctLen : (k₁ ++ List.zipWith xor k₂ msg).length = 2 * n := by
    have hzip : (List.zipWith xor k₂ msg).length = n := by simp [hk₂Len, hmsg]
    simp [hk₁Len, hzip, two_mul]
  rw [htake, hdrop]
  simp only [hctLen, beq_self_eq_true, ← hk₁Len, List.take_left, List.drop_left,
    Bool.and_self, ↓reduceIte]
  congr 1
  exact BitString.zipWith_xor_self_left k₂ msg (by rw [hk₂Len, hmsg])

/-- Symmetric cipher storing a uniform `n`-bit secret authentication prefix `k.take n` alongside a
uniform `n`-bit OTP mask `k.drop n`: `0`-query forgery probability is bounded by `(2 ^ n)⁻¹`, while
a single encryption query exposes `k.take n` and lets a `1`-query adversary maul the payload into a
fresh plaintext. -/
noncomputable def keyTagXorCipher : SymmetricCipher where
  keyGen := keyTagXorKeyGen
  encrypt _ k msg := keyTagXorEncrypt k msg
  decrypt := keyTagXorDecrypt
  ctSpace n ct := ct.length == 2 * n
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp_all [keyTagXorDecrypt]
  keyGen_ppt := by unfold keyTagXorKeyGen; ppt
  encrypt_ppt := isPPTOn_keyTagXorEncrypt
  decrypt_polyTime := computableInPolyTime_keyTagXorDecrypt
  decrypt_encrypt := decrypt_encrypt_keyTagXor

/-- Every `0`-query adversary (`Game.WithinQueries n 0`) wins `keyTagXorCipher.encForgeGame` with
probability at most `(2 ^ n)⁻¹`. -/
theorem succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le
    (A : CIAdversary) (n : ℕ) (hq : Game.WithinQueries n 0 A) :
    Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame A n)) ≤
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let runFixed := ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun (_ : Unit × List Bool) (s : List (List Bool)) => pure ([], s)))
    (A n [])).run ([] : List (List Bool)))
  have hrun (k : List Bool) :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyTagXorCipher.encForgeOracle n k)) (A n [])).run []) = runFixed := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    dsimp only [runFixed]
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    exact ProbOracleComp.runWith_of_isQueryBounded_zero _ _ hq []
  rw [SymmetricCipher.encForgeGame, Game.succProbability, ← ENNReal.coe_le_coe]
  refine (ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)).le.trans ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  simp_rw [hrun]
  simp only [keyTagXorCipher, keyTagXorKeyGen, keyTagXorDecrypt, BitString.eval_sampleList,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  simp_rw [PMF.bind_comm (BitString.uniformList n) runFixed]
  rw [PMF.bind_apply]
  refine le_trans
    (tsum_le_tsum (g := fun out => runFixed out * (((2 : ℝ≥0) ^ n : ℝ≥0)⁻¹ : ℝ≥0∞))
      fun out => mul_le_mul_of_nonneg_left ?_ zero_le) ?_
  · rw [PMF.bind_apply]
    by_cases hlen : (out.1.length == 2 * n) = true
    · simp only [hlen, Bool.true_and]
      refine le_trans (tsum_le_tsum (g := fun k₁ => (BitString.uniformList n) k₁ *
          if out.1.take n = k₁ then (1 : ℝ≥0∞) else 0) fun k₁ => ?_) ?_
      · by_cases hk₁Len : k₁.length = n
        · rw [PMF.bind_apply]
          have htakeK : ∀ k₂, (k₁ ++ k₂).take n = k₁ := fun _ => hk₁Len ▸ List.take_left
          simp only [htakeK, beq_iff_eq]
          split_ifs with heq
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            calc ∑' k₂, (BitString.uniformList n) k₂ * PMF.pure _ true
              _ ≤ ∑' k₂, (BitString.uniformList n) k₂ * 1 :=
                  tsum_le_tsum fun k₂ => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
              _ = 1 := by simp
          · simp
        · simp only [(PMF.apply_eq_zero_iff (BitString.uniformList n) k₁).mpr (fun hmem =>
              hk₁Len (BitString.length_of_mem_support_uniformList hmem)), zero_mul, zero_le]
      · rw [tsum_eq_single (out.1.take n)]
        · simp only [↓reduceIte, mul_one]
          simpa only [one_div, ENNReal.coe_inv (pow_ne_zero n two_ne_zero),
            ENNReal.coe_pow, ENNReal.coe_ofNat] using
            BitString.uniformList_apply_le n (out.1.take n)
        · intro k₁ hk₁
          simp [hk₁.symm]
    · simp [hlen]
  · exact le_of_eq (by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
        ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat])

/-- Concrete `0`-query bound `(WithinQueries _ 0, (2 ^ n)⁻¹)` for `keyTagXorCipher.encForgeGame`. -/
theorem keyTagXorCipher_zeroQuery_succWithin :
    Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 0 A)
      (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) :=
  fun n _ A hw => succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le A n hw

private theorem length_flipHeadBit_of_pos {xs : List Bool} (h : 0 < xs.length) :
    (flipHeadBit xs).length = xs.length := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

/-- `maulCIAdversary` flipping the first payload bit after the `n`-bit authentication prefix
breaks `keyTagXorCipher.encForgeGame` with exact probability `1` for every `n ≥ 1`. -/
theorem succProbability_encForgeGame_keyTagXorCipher_oneQuery (n : ℕ) (hn : 1 ≤ n) :
    Game.succProbability
        (ProbComp.eval (keyTagXorCipher.encForgeGame
          (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
            false (fun n => 2 * n)) n)) =
      1 := by
  have hgame : ProbComp.eval (keyTagXorCipher.encForgeGame
      (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
        false (fun n => 2 * n)) n) = PMF.pure true := by
    simp only [SymmetricCipher.encForgeGame, SymmetricCipher.maulCIAdversary, keyTagXorCipher,
      keyTagXorKeyGen, keyTagXorEncrypt, keyTagXorDecrypt, BitString.eval_sampleList, interp_norm,
      pmf_norm]
    rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
    rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ => ?_
    simp only [SymmetricCipher.encForgeOracle, StateT.run, List.length_replicate,
      beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hk₁Len : k₁.length = n := BitString.length_of_mem_support_uniformList hk₁
    have hk₂Len : k₂.length = n := BitString.length_of_mem_support_uniformList hk₂
    let pay := List.zipWith xor k₂ (List.replicate n false)
    have hpayLen : pay.length = n := by simp [pay, hk₂Len]
    have hflipLen : (flipHeadBit pay).length = n := by
      rw [length_flipHeadBit_of_pos (hpayLen.symm ▸ hn), hpayLen]
    have htakeK : (k₁ ++ k₂).take n = k₁ := hk₁Len ▸ List.take_left
    have hdropK : (k₁ ++ k₂).drop n = k₂ := hk₁Len ▸ List.drop_left
    have htakeP : (k₁ ++ pay).take n = k₁ := hk₁Len ▸ List.take_left
    have hdropP : (k₁ ++ pay).drop n = pay := hk₁Len ▸ List.drop_left
    have hctLen : (k₁ ++ pay).length = 2 * n := by simp [hk₁Len, hpayLen, two_mul]
    have hmaulLen : (k₁ ++ flipHeadBit pay).length = 2 * n := by simp [hk₁Len, hflipLen, two_mul]
    rw [htakeK, hdropK, List.take_of_length_le hctLen.le, htakeP, hdropP]
    simp only [hmaulLen, beq_self_eq_true, ← hk₁Len, List.take_left, List.drop_left,
      Bool.and_self, ↓reduceIte, Option.isSome_some, Option.getD_some, Bool.true_and,
      List.contains_cons, List.contains_nil, Bool.or_false]
    congr 1
    rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro heq
    have hinv := congrArg (List.zipWith xor k₂) heq
    rw [BitString.zipWith_xor_self_left k₂ (flipHeadBit pay) (by rw [hk₂Len, hflipLen])] at hinv
    exact flipHeadBit_ne_self pay (hinv.trans (by simp [pay, hk₁Len]))
  rw [hgame]
  simp [Game.succProbability]

/-- The `flipHeadBit` payload-mauling adversary is uniformly strict oracle PPT. -/
theorem isOraclePPT_flipHeadMaul :
    IsOraclePPT encBits
      (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
        false (fun n => 2 * n)) := by
  have hmaulPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take p.1 ++ flipHeadBit (p.2.drop p.1))
      (encProd encUnary encBits) encBits := by
    fun_prop
  exact SymmetricCipher.isOraclePPT_maulCIAdversary
    (maul := fun n ct => ct.take n ++ flipHeadBit (ct.drop n)) hmaulPoly false
    (show ComputableInPolyTime (fun n => 2 * n) encUnary encUnary by polytime)

/-- `keyTagXorCipher` fails `EncForge` unconditionally despite `2⁻ⁿ` `0`-query security. -/
theorem not_keyTagXorCipher_encForge : ¬ keyTagXorCipher.EncForge := by
  intro henc
  have hneg := henc.negligible _ isOraclePPT_flipHeadMaul
  have h1 : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame _ n)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn =>
      (succProbability_encForgeGame_keyTagXorCipher_oneQuery n hn).ge⟩
  exact not_negligible_const one_ne_zero (by negligible eventually h1)

end Cslib.Crypto
