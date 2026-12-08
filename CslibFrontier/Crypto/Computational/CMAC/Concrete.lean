/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CMAC
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete finite reductions for word-model CMAC with independent masks

This module packages concrete finite-resource reduction witnesses for word-model CMAC with
independent masks (`CslibFrontier/Crypto/Computational/CMAC.lean`), reusing
`CslibFrontier/Crypto/Computational/CMAC.lean`'s `IsRandPrefixFreeEncoding` lemmas and
`CslibFrontier/Crypto/Computational/CBCMAC.lean`'s `cbcMacToPrfDistinguisher`:

* `Cslib.Crypto.exists_prefixFreeReductions_cmacIndependentMasks`: for any `IsOraclePPT`
  distinguisher `A` on `boundedBitWordValid id ℓ`, extracts two prefix-free CBC-MAC distinguishers
  `B, C` preserving the query bound `q` with mask-collision error `choose q 2 / 2 ^ n`.
* `Cslib.Crypto.exists_prfReductions_cmacIndependentMasks`: unified reduction theorem extracting a
  single pair `B, C : OracleDistinguisher` carrying **both** uniform strict `IsOraclePPT encBool`
  witnesses and explicit `q * (ℓ n + 1)` query bounds alongside the finite birthday + mask-collision
  bound `q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + choose q 2 / 2 ^ n`.

For uniform `IsOraclePPT` asymptotic security of `cmacRpfWord` composed with `cbcMacFamily`, see
`Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable` in
`CslibFrontier/Crypto/Computational/CMAC.lean`.

## Main results

* `Cslib.Crypto.exists_prefixFreeReductions_cmacIndependentMasks`: concrete prefix-free CBC-MAC
  reduction pair `B, C` preserving query budget `q` and bounding CMAC advantage up to
  `choose q 2 / 2 ^ n`.
* `Cslib.Crypto.exists_prfReductions_cmacIndependentMasks`: unified concrete PRF reduction pair
  `B, C` with `IsOraclePPT encBool` witnesses, explicit `q * (ℓ n + 1)` query bounds, and finite
  error `q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + choose q 2 / 2 ^ n`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Version 0.6,
  Section 6.7 (Definition 6.6 and Theorem 6.9, pp. 236–238) and Section 6.10 (pp. 241–243).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF
open scoped NNReal

/-! ### Randomized prefix-free encoding reuse for `cmacRpfWord` -/

private theorem cbcBlockValid_cmacRpfWord {ℓ : ℕ → ℕ} {n : ℕ} (key msg : List Bool)
    (hmsg : boundedBitWordValid id ℓ n msg = true) :
    cbcBlockValid (fun i => ℓ i + 1) n (cmacRpfWord n key msg) = true := by
  have hm : 0 < n ∧ msg.length ≤ n * ℓ n := by
    simpa [boundedBitWordValid, id_eq, Bool.and_eq_true, decide_eq_true_eq] using hmsg
  rcases hm with ⟨hn, hlen⟩
  let k1 := BitString.ofList n key
  let k2 := BitString.ofList n (key.drop n)
  let blocks := cmacRpf n (k1, k2) msg
  have hne : blocks ≠ [] := (isRandPrefixFreeEncoding_cmacRpf hn).ne_nil (k1, k2) msg
  have hlenB : blocks.length ≤ ℓ n + 1 :=
    length_cmacRpf_le hn (Nat.succ_pos (ℓ n)) _ (hlen.trans (Nat.mul_le_mul_left n (Nat.le_succ _)))
  have hword : (cmacRpfWord n key msg).length = blocks.length * n := by
    dsimp only [blocks, k1, k2]
    rw [cmacRpfWord_eq_ofList n key msg]
    simp [List.length_flatMap, List.length_ofFn]
  rw [cbcBlockValid, hword]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨Nat.mul_pos (List.length_pos_of_ne_nil hne) hn, Nat.mul_mod_left _ _⟩,
    Nat.mul_le_mul_right n hlenB⟩

private theorem isRandPrefixFreeEncoding_cmacRpfWord (ℓ : ℕ → ℕ) (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList (n + n)))
      (fun key (q : {w : List Bool // boundedBitWordValid id ℓ n w = true}) =>
        cmacRpfWord n key q.val)
      ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ENNReal) := by
  have hvalidPos (m : {w : List Bool // boundedBitWordValid id ℓ n w = true}) : 0 < n :=
    (of_decide_eq_true m.property).1
  refine ⟨fun key m => ?_, fun a b hab => ?_⟩
  · have hm := cbcBlockValid_cmacRpfWord key m.val m.property
    simp only [cbcBlockValid, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact List.ne_nil_of_length_pos hm.1.1
  · have hn := hvalidPos a
    rw [eval_sampleList_cmac_masks, PMF.toOuterMeasure_map_apply]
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

/-! ### Concrete CMAC prefix-free and unified PRF reductions -/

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

/-- **Unified concrete PRF reduction pair for word-model CMAC**: composes
`exists_prefixFreeReductions_cmacIndependentMasks` with `cbcMacToPrfDistinguisher` so a single
pair of PRF distinguishers `B, C` carries **both** uniform strict `IsOraclePPT encBool` witnesses
and explicit `q * (ℓ n + 1)` query bounds, alongside the finite birthday + mask-collision loss
`q ^ 2 * (ℓ n + 1) ^ 2 / 2 ^ n + choose q 2 / 2 ^ n`. -/
theorem exists_prfReductions_cmacIndependentMasks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A) :
    ∃ B C : OracleDistinguisher,
      IsOraclePPT encBool B ∧ IsOraclePPT encBool C ∧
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
  have hℓ1 : ComputableInPolyTime (fun i => ℓ i + 1) encUnary encUnary :=
    hℓ.unary_add' (ComputableInPolyTime.const 1)
  refine ⟨cbcMacToPrfDistinguisher (fun i => ℓ i + 1) B₀,
    cbcMacToPrfDistinguisher (fun i => ℓ i + 1) C₀,
    isOraclePPT_cbcMacToPrfDistinguisher hℓ1 hB₀.1,
    isOraclePPT_cbcMacToPrfDistinguisher hℓ1 hC₀.1, fun n q hq => ?_⟩
  obtain ⟨hBq, hCq, hadv⟩ := hbound n q hq
  refine ⟨isQueryBounded_cbcMacToPrfDistinguisher _ B₀ hBq,
    isQueryBounded_cbcMacToPrfDistinguisher _ C₀ hCq, ?_⟩
  have hB := advantage_cbcMac_le hlen (fun i => ℓ i + 1) B₀ hBq (hB₀.2 n)
  have hC := advantage_cbcMac_le hlen (fun i => ℓ i + 1) C₀ hCq (hC₀.2 n)
  simp only [Nat.cast_add, Nat.cast_one] at hB hC
  refine hadv.trans ((add_le_add (add_le_add hB hC) le_rfl).trans_eq ?_)
  rw [add_add_add_comm, two_mul_cbcCollision_eq, add_assoc]

end Cslib.Crypto
