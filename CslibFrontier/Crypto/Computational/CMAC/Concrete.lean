/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CMAC
public import CslibFrontier.Crypto.Computational.CBCMAC.Concrete
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity

/-!
# Concrete `(t, q, ε)` security for word-model CMAC with independent masks

This module lifts the randomized prefix-free encoding reduction of
`CslibFrontier/Crypto/Computational/CMAC.lean` and
`CslibFrontier/Crypto/Computational/PseudorandomFunction/RandomizedPrefixFree.lean` together with
the concrete CBC-MAC bounds of `CslibFrontier/Crypto/Computational/CBCMAC/Concrete.lean` into the
`Game.IndistinguishableWithin` / `Game.WithinTimeAndQueries` framework of
`CslibFrontier/Crypto/Game/Concrete.lean`, without modifying existing source files or introducing
new hardness assumption predicates.

For any `IsOraclePPT` distinguisher `A` making at most `q` queries on `boundedBitWordValid id ℓ`,
we extract two explicit PRF distinguishers `B, C` (each making at most `q * (ℓ n + 1)` queries)
bounding the CMAC independent-mask distinguishing advantage by
`PRF_adv(B) + PRF_adv(C) + q² · (ℓ n + 1)² / 2ⁿ + choose q 2 / 2ⁿ`.

## Main results

* `Cslib.Crypto.exists_prefixFreeReductions_cmacIndependentMasks`: concrete prefix-free CBC-MAC
  reduction pair `B, C` preserving query budget `q` and bounding CMAC advantage up to
  `choose q 2 / 2 ^ n`.
* `Cslib.Crypto.exists_prfReductions_cmacIndependentMasks`,
  `Cslib.Crypto.exists_isOraclePPT_prfReductions_cmacIndependentMasks`: concrete PRF reduction pairs
  with explicit `q * (ℓ n + 1)` query bounds, `IsOraclePPT` witnesses, and error
  `q² · (ℓ n + 1)² / 2ⁿ + choose q 2 / 2ⁿ`.
* `Cslib.Crypto.indistinguishableWithin_cmacIndependentMasks_queries`,
  `Cslib.Crypto.indistinguishableWithin_cmacIndependentMasks_of_prfQueries`: concrete `(t, q, ε)`
  `Game.IndistinguishableWithin` bounds for `cmacRpfWord` composed with `cbcMacFamily`.
* `Cslib.Crypto.advantage_cmacIndependentMasks_le_of_withinTimeAndQueries`: concrete `(t, q, ε)`
  transfer under `Game.WithinTimeAndQueries` PRF security.
* `Cslib.Crypto.cmacIndependentMasks_word_indistinguishable_of_withinTimeAndQueries`: asymptotic
  recovery of `Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable`
  directly via the concrete reductions and `(t, q, ε)` PRF security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Version 0.6,
  Section 6.7 (Definition 6.6 and Theorem 6.9, pp. 236–238) and Section 6.10 (pp. 241–243).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF
open scoped NNReal

/-! ### Randomized prefix-free encoding properties for `cmacRpfWord` -/

private theorem length_cmacRpfWord_eq {n : ℕ} (hn : 0 < n) (key msg : List Bool) :
    (cmacRpfWord n key msg).length =
      (if (0 < msg.length) && (msg.length % n == 0) then msg
        else BitString.pad10star n msg).length := by
  let aligned := (0 < msg.length) && (msg.length % n == 0)
  let word := if aligned then msg else BitString.pad10star n msg
  let mask := if aligned then BitString.listRow n 0 key else BitString.listRow n 1 key
  have hle : n ≤ word.length := by
    dsimp only [word, aligned]
    split_ifs with ha
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
      exact Nat.le_of_dvd ha.1 (Nat.dvd_of_mod_eq_zero ha.2)
    · rw [BitString.length_pad10star hn]
      exact Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  have hmask : mask.length = n := by
    dsimp only [mask]
    split_ifs <;> exact BitString.length_listRow _ _ _
  have hdrop : (word.drop (word.length - n)).length = n := by
    rw [List.length_drop, Nat.sub_sub_self hle]
  have hval : cmacRpfWord n key msg =
      word.take (word.length - n) ++ (word.drop (word.length - n)).zipWith Bool.xor mask := by
    unfold cmacRpfWord
    simp [hn.ne', aligned, word, mask]
  rw [hval, List.length_append, List.length_take, List.length_zipWith, hdrop, hmask,
    Nat.min_self, Nat.min_eq_left (Nat.sub_le _ _), Nat.sub_add_cancel hle]

private theorem cmacRpfWord_ne_nil {n : ℕ} (hn : 0 < n) (key msg : List Bool) :
    cmacRpfWord n key msg ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [length_cmacRpfWord_eq hn] at hlen
  split_ifs at hlen with ha
  · simp only [List.length_nil, Bool.and_eq_true, decide_eq_true_eq] at hlen ha
    omega
  · rw [BitString.length_pad10star hn, List.length_nil] at hlen
    exact (Nat.mul_pos (Nat.succ_pos _) hn).ne' hlen

private theorem cbcBlockValid_cmacRpfWord {ℓ : ℕ → ℕ} {n : ℕ} (key msg : List Bool)
    (hmsg : boundedBitWordValid id ℓ n msg = true) :
    cbcBlockValid (fun i => ℓ i + 1) n (cmacRpfWord n key msg) = true := by
  have hm : 0 < n ∧ msg.length ≤ n * ℓ n := by
    simpa [boundedBitWordValid, id_eq, Bool.and_eq_true, decide_eq_true_eq] using hmsg
  rcases hm with ⟨hn, hlen⟩
  rw [cbcBlockValid, length_cmacRpfWord_eq hn]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  split_ifs with ha
  · refine ⟨⟨ha.1, ha.2⟩, hlen.trans ?_⟩
    rw [Nat.mul_comm n (ℓ n)]
    exact Nat.mul_le_mul_right n (Nat.le_succ _)
  · rw [BitString.length_pad10star hn, Nat.mul_mod_left]
    refine ⟨⟨Nat.mul_pos (Nat.succ_pos _) hn, rfl⟩, ?_⟩
    exact Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.div_le_of_le_mul hlen))

private theorem isRandPrefixFreeEncoding_cmacRpfWord (ℓ : ℕ → ℕ) (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList (n + n)))
      (fun key (q : {w : List Bool // boundedBitWordValid id ℓ n w = true}) =>
        cmacRpfWord n key q.val)
      ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ENNReal) := by
  have hvalidPos (m : {w : List Bool // boundedBitWordValid id ℓ n w = true}) : 0 < n :=
    (of_decide_eq_true m.property).1
  refine ⟨fun key m => cmacRpfWord_ne_nil (hvalidPos m) key m.val, fun a b hab => ?_⟩
  have hn := hvalidPos a
  have hsample : ProbComp.eval (BitString.sampleList (n + n)) =
      (PMF.uniformOfFintype (BitString n × BitString n)).map
        fun k => List.ofFn k.1 ++ List.ofFn k.2 := by
    rw [BitString.eval_sampleList, BitString.uniformList,
      ← PMF.uniformOfFintype_map_equiv (Fin.appendEquiv (α := Bool) n n), PMF.map_comp]
    congr 1 with k : 1
    exact List.ofFn_fin_append k.1 k.2
  rw [hsample, PMF.toOuterMeasure_map_apply]
  have hpre :
      (fun k : BitString n × BitString n =>
        PrefixCompatible (cmacRpfWord n (List.ofFn k.1 ++ List.ofFn k.2) a.val)
          (cmacRpfWord n (List.ofFn k.1 ++ List.ofFn k.2) b.val)) =
      fun k : BitString n × BitString n =>
        PrefixCompatible ((cmacRpf n k a.val).flatMap List.ofFn)
          ((cmacRpf n k b.val).flatMap List.ofFn) := by
    funext ⟨k₁, k₂⟩
    rw [cmacRpfWord_eq_flatMap, cmacRpfWord_eq_flatMap]
  simpa only [Set.preimage_ofPred_eq, hpre, ENNReal.coe_inv (pow_ne_zero n two_ne_zero),
    ENNReal.coe_pow, ENNReal.coe_ofNat] using
    ((isRandPrefixFreeEncoding_cmacRpf hn).flatMap_ofFn hn).prob_le (Subtype.val_injective.ne hab)

private theorem two_mul_cbcCollision_eq (n q l : ℕ) :
    (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) +
      (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) =
      (q : ℝ≥0) ^ 2 * ((l : ℝ≥0) + 1) ^ 2 / 2 ^ n := by
  apply NNReal.eq
  push_cast
  field_simp
  ring

/-! ### Concrete CMAC PRF reductions and `(t, q, ε)` security bounds -/

/-- **Concrete prefix-free CBC-MAC reduction pair for word-model CMAC**: every strict
oracle-PPT distinguisher `A` on `boundedBitWordValid id ℓ` reduces to two query-preserving
prefix-free distinguishers `B, C` on `cbcBlockValid (fun i => ℓ i + 1)` with explicit mask
collision error `(q.choose 2 : ℝ≥0) / 2 ^ n`. -/
theorem exists_prefixFreeReductions_cmacIndependentMasks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      IsPrefixFreeOraclePPT (cbcBlockValid (fun i => ℓ i + 1)) id B ∧
      IsPrefixFreeOraclePPT (cbcBlockValid (fun i => ℓ i + 1)) id C ∧
      ∀ n q, (A n []).IsQueryBounded q →
        (B n []).IsQueryBounded q ∧ (C n []).IsQueryBounded q ∧
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
              (cbcMacFamily family) A n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
          Game.advantage
              (ProbComp.eval
                (prfRealGameOn (cbcBlockValid (fun i => ℓ i + 1)) (cbcMacFamily family) B n))
              (ProbComp.eval (prfIdealGameOn (cbcBlockValid (fun i => ℓ i + 1)) id B n)) +
            Game.advantage
              (ProbComp.eval
                (prfRealGameOn (cbcBlockValid (fun i => ℓ i + 1)) (cbcMacFamily family) C n))
              (ProbComp.eval (prfIdealGameOn (cbcBlockValid (fun i => ℓ i + 1)) id C n)) +
            (q.choose 2 : ℝ≥0) / 2 ^ n := by
  have hpolyValid : ComputableInPolyTime (fun p : ℕ × List Bool => boundedBitWordValid id ℓ p.1 p.2)
      (encProd encUnary encBits) encBool := by
    polytime [boundedBitWordValid]
  obtain ⟨B, C, hB, hC, hbound⟩ := exists_prefixFreeReductions_randomizedPrecomposition
    (seed := fun n => BitString.sampleList (n + n))
    (valid := boundedBitWordValid id ℓ)
    (targetValid := cbcBlockValid (fun i => ℓ i + 1))
    (encode := cmacRpfWord) (outLen := id) (F := cbcMacFamily family)
    (ε := fun n => ((2 : ℝ≥0) ^ n)⁻¹)
    (isPPTOn_sampleList.preprocess (by fun_prop)) hpolyValid computableInPolyTime_cmacRpfWord
    (by fun_prop) (isRandPrefixFreeEncoding_cmacRpfWord ℓ)
    (fun _ key _ msg hmsg => cbcBlockValid_cmacRpfWord key msg hmsg)
    (fun k _ _ => length_cbcMacFamily hlen k _) hA
  refine ⟨B, C, hB, hC, fun n q hq => ?_⟩
  simpa only [div_eq_mul_inv] using hbound n q hq

/-- **Concrete PRF reduction pair for word-model CMAC**: composes
`exists_prefixFreeReductions_cmacIndependentMasks` with `cbcMacToPrfConcrete` so both target
PRF distinguishers `B, C` carry explicit `q * (ℓ n + 1)` query bounds and total birthday +
mask-collision loss `q² · (ℓ n + 1)² / 2ⁿ + choose q 2 / 2ⁿ`. -/
theorem exists_prfReductions_cmacIndependentMasks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      ∀ n q, (A n []).IsQueryBounded q →
        (B n []).IsQueryBounded (q * (ℓ n + 1)) ∧
        (C n []).IsQueryBounded (q * (ℓ n + 1)) ∧
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
              (cbcMacFamily family) A n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
          Game.advantage (ProbComp.eval (prfRealGame id family B n))
              (ProbComp.eval (prfIdealGame id id B n)) +
            Game.advantage (ProbComp.eval (prfRealGame id family C n))
              (ProbComp.eval (prfIdealGame id id C n)) +
            (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B₀, C₀, hB₀, hC₀, hbound⟩ := exists_prefixFreeReductions_cmacIndependentMasks hlen hℓ hA
  refine ⟨cbcMacToPrfConcrete (fun i => ℓ i + 1) B₀, cbcMacToPrfConcrete (fun i => ℓ i + 1) C₀,
    fun n q hq => ?_⟩
  obtain ⟨hBq, hCq, hadv⟩ := hbound n q hq
  refine ⟨isQueryBounded_cbcMacToPrfConcrete _ B₀ hBq, isQueryBounded_cbcMacToPrfConcrete _ C₀ hCq,
    ?_⟩
  have hB := advantage_cbcMac_concrete_le hlen (fun i => ℓ i + 1) B₀ hBq (hB₀.2 n)
  have hC := advantage_cbcMac_concrete_le hlen (fun i => ℓ i + 1) C₀ hCq (hC₀.2 n)
  simp only [Nat.cast_add, Nat.cast_one] at hB hC
  calc
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
          (cbcMacFamily family) A n))
        (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      ≤ _ := hadv
    _ ≤ (Game.advantage (ProbComp.eval (prfRealGame id family (cbcMacToPrfConcrete _ B₀) n))
            (ProbComp.eval (prfIdealGame id id (cbcMacToPrfConcrete _ B₀) n)) +
          (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n)) +
        (Game.advantage (ProbComp.eval (prfRealGame id family (cbcMacToPrfConcrete _ C₀) n))
            (ProbComp.eval (prfIdealGame id id (cbcMacToPrfConcrete _ C₀) n)) +
          (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n)) +
        (q.choose 2 : ℝ≥0) / 2 ^ n := add_le_add (add_le_add hB hC) le_rfl
    _ = Game.advantage (ProbComp.eval (prfRealGame id family (cbcMacToPrfConcrete _ B₀) n))
          (ProbComp.eval (prfIdealGame id id (cbcMacToPrfConcrete _ B₀) n)) +
        Game.advantage (ProbComp.eval (prfRealGame id family (cbcMacToPrfConcrete _ C₀) n))
          (ProbComp.eval (prfIdealGame id id (cbcMacToPrfConcrete _ C₀) n)) +
        (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n := by
          rw [add_add_add_comm, two_mul_cbcCollision_eq, add_assoc _ _ ((q.choose 2 : ℝ≥0) / 2 ^ n)]

/-- **Certified strict oracle-PPT concrete PRF reduction pair for word-model CMAC**: pairs
`IsOraclePPT encBool` certificates for both PRF distinguishers with the explicit concrete collision
and mask-collision error bound. -/
theorem exists_isOraclePPT_prfReductions_cmacIndependentMasks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      IsOraclePPT encBool B ∧ IsOraclePPT encBool C ∧
      ∀ n q, (A n []).IsQueryBounded q →
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
              (cbcMacFamily family) A n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
          Game.advantage (ProbComp.eval (prfRealGame id family B n))
              (ProbComp.eval (prfIdealGame id id B n)) +
            Game.advantage (ProbComp.eval (prfRealGame id family C n))
              (ProbComp.eval (prfIdealGame id id C n)) +
            (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B₀, C₀, hB₀, hC₀, hbound⟩ := exists_prefixFreeReductions_cmacIndependentMasks hlen hℓ hA
  have hℓ1 : ComputableInPolyTime (fun i => ℓ i + 1) encUnary encUnary :=
    hℓ.unary_add' (ComputableInPolyTime.const 1)
  refine ⟨cbcMacToPrfDistinguisher (fun i => ℓ i + 1) B₀,
    cbcMacToPrfDistinguisher (fun i => ℓ i + 1) C₀,
    isOraclePPT_cbcMacToPrfDistinguisher hℓ1 hB₀.1,
    isOraclePPT_cbcMacToPrfDistinguisher hℓ1 hC₀.1, fun n q hq => ?_⟩
  obtain ⟨hBq, hCq, hadv⟩ := hbound n q hq
  have hB := advantage_cbcMac_le hlen (fun i => ℓ i + 1) B₀ hBq (hB₀.2 n)
  have hC := advantage_cbcMac_le hlen (fun i => ℓ i + 1) C₀ hCq (hC₀.2 n)
  simp only [Nat.cast_add, Nat.cast_one] at hB hC
  refine hadv.trans ((add_le_add (add_le_add hB hC) le_rfl).trans_eq ?_)
  rw [add_add_add_comm, two_mul_cbcCollision_eq, add_assoc]

/-- Query-bounded concrete security for word-model CMAC with independent masks against any
query-bounded PRF. -/
theorem indistinguishableWithin_cmacIndependentMasks_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
        (cbcMacFamily family) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      (fun n q A => Game.WithinQueries n q A ∧ IsOraclePPT (Operation := Unit) encBool A)
      (fun n q =>
        2 * ε_prf n (q * (ℓ n + 1)) +
          (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n) := by
  rintro n q A ⟨hq, hA⟩
  obtain ⟨B, C, hred⟩ := exists_prfReductions_cmacIndependentMasks hlen hℓ hA
  obtain ⟨hBq, hCq, hadv⟩ := hred n q hq
  refine hadv.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [two_mul]
  exact add_le_add (hprf n (q * (ℓ n + 1)) B hBq) (hprf n (q * (ℓ n + 1)) C hCq)

/-- **Concrete `(t, q, ε)` `WithinTimeAndQueries` security for word-model CMAC with independent
masks** against a query-bounded PRF. -/
theorem indistinguishableWithin_cmacIndependentMasks_of_prfQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
        (cbcMacFamily family) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      (fun n r A =>
        Game.WithinTimeAndQueries encBool n r A ∧ IsOraclePPT (Operation := Unit) encBool A)
      (fun n r =>
        2 * ε_prf n (r.2 * (ℓ n + 1)) +
          (r.2 : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (r.2.choose 2 : ℝ≥0) / 2 ^ n) :=
  fun n r A ⟨⟨_, hq⟩, hA⟩ =>
    indistinguishableWithin_cmacIndependentMasks_queries hlen hℓ hprf n r.2 A ⟨hq, hA⟩

/-- **Concrete `(t, q, ε)` reduction transfer for word-model CMAC with independent masks** against
a PRF assumed secure under `Game.WithinTimeAndQueries`. -/
theorem advantage_cmacIndependentMasks_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      IsOraclePPT encBool B ∧ IsOraclePPT encBool C ∧
      ∀ {n q tB tC : ℕ}, (A n []).IsQueryBounded q →
        (B n []).IsQueryBounded (q * (ℓ n + 1)) →
        (C n []).IsQueryBounded (q * (ℓ n + 1)) →
        Game.WithinOracleTime encBool n tB B →
        Game.WithinOracleTime encBool n tC C →
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
              (cbcMacFamily family) A n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n)) ≤
          ε_prf n (tB, q * (ℓ n + 1)) + ε_prf n (tC, q * (ℓ n + 1)) +
            (q : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B₀, C₀, hB₀, hC₀, hbound⟩ := exists_prefixFreeReductions_cmacIndependentMasks hlen hℓ hA
  have hℓ1 : ComputableInPolyTime (fun i => ℓ i + 1) encUnary encUnary :=
    hℓ.unary_add' (ComputableInPolyTime.const 1)
  refine ⟨cbcMacToPrfDistinguisher (fun i => ℓ i + 1) B₀,
    cbcMacToPrfDistinguisher (fun i => ℓ i + 1) C₀,
    isOraclePPT_cbcMacToPrfDistinguisher hℓ1 hB₀.1,
    isOraclePPT_cbcMacToPrfDistinguisher hℓ1 hC₀.1,
    fun {n q tB tC} hq hBq hCq htB htC => ?_⟩
  obtain ⟨hB₀q, hC₀q, hadv⟩ := hbound n q hq
  have hB := (advantage_cbcMac_le hlen (fun i => ℓ i + 1) B₀ hB₀q (hB₀.2 n)).trans
    (add_le_add (hprf n (tB, q * (ℓ n + 1)) _ ⟨htB, hBq⟩) le_rfl)
  have hC := (advantage_cbcMac_le hlen (fun i => ℓ i + 1) C₀ hC₀q (hC₀.2 n)).trans
    (add_le_add (hprf n (tC, q * (ℓ n + 1)) _ ⟨htC, hCq⟩) le_rfl)
  simp only [Nat.cast_add, Nat.cast_one] at hB hC
  refine hadv.trans ((add_le_add (add_le_add hB hC) le_rfl).trans_eq ?_)
  rw [add_add_add_comm, two_mul_cbcCollision_eq, add_assoc]

/-! ### Asymptotic recovery from concrete `(t, q, ε)` PRF security -/

/-- Recover `PseudorandomFunction.cmacIndependentMasks_word_indistinguishable` directly from
concrete `(t, q, ε)` PRF security via `exists_isOraclePPT_prfReductions_cmacIndependentMasks`. -/
theorem cmacIndependentMasks_word_indistinguishable_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
        (cbcMacFamily family) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  let hF : PseudorandomFunction family :=
    { polyTime := hpoly
      length_eq := hlen
      secure := Game.Indistinguishable.of_timeAndQueryBounded _ hprf hneg }
  intro A hA
  obtain ⟨B, C, hB, hC, hbound⟩ :=
    exists_isOraclePPT_prfReductions_cmacIndependentMasks hlen hℓ hA
  obtain ⟨c, d, hbounds⟩ := hA.query_bounds
  let Q : ℕ → ℕ := fun n => c * (n + 2) ^ d
  have hQpoly : PolynomiallyBounded Q :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 2)).pow d)
  have hQ (n : ℕ) : (A n []).IsQueryBounded (Q n) := by
    simpa only [Q, List.length_nil, Nat.add_zero] using (hbounds n []).1
  have hcoll : Negligible fun n =>
      (Q n : ℝ≥0) ^ 2 * ((ℓ n : ℝ≥0) + 1) ^ 2 / 2 ^ n := by
    have hpolyTerm : PolynomiallyBounded fun n => (Q n) ^ 2 * (ℓ n + 1) ^ 2 :=
      (hQpoly.pow 2).mul ((hℓ.polynomiallyBounded.add (.const 1)).pow 2)
    simpa only [div_eq_mul_inv, mul_comm, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      using negligible_inv_two_pow.polynomiallyBounded_mul hpolyTerm
  have hmask : Negligible fun n => ((Q n).choose 2 : ℝ≥0) / 2 ^ n := by
    simpa only [div_eq_mul_inv, mul_comm] using
      negligible_inv_two_pow.polynomiallyBounded_mul hQpoly.choose_two
  exact negligible_of_le (((hF.secure B hB).add (hF.secure C hC)).add (hcoll.add hmask))
    fun n => (hbound n (Q n) (hQ n)).trans_eq (by
      dsimp only [Pi.add_apply]
      simp only [add_assoc])

end Cslib.Crypto
