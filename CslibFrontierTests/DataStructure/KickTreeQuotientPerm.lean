/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.KickTree.QuotientPerm

/-!
# Tests for universal key-quotienting bijection (`KickTree.QuotientPerm`)

Verifies:
* concrete forward/inverse round-trip bijectivity (`quotientPermDecode ∘ quotientPermEncode` and
  `quotientPermEncode ∘ quotientPermDecode`, plus bit-level `caseBEquiv` evaluation) in both
  **Case A** (`m + caseAGap c n ≤ a`) and **Case B** (`a < m + caseAGap c n`, including tight
  `a = m` with `0`-bit quotients and odd intra-shard suffix width `suffixBits a m`), together with
  intra-shard suffix injectivity (`injOn_yR_of_caseBShard_eq`);
* universal full-quotient bit-width bound `mul_fullQuotBits_le_clog_choose` across `n = 0`,
  `U < n`, `U = n`, `U = 2 * n`, and super-exponential `U = 2 ^ (2 ^ n)`;
* non-vacuity of `prob_fullQuotientPerm_forall_mem_le`,
  `prob_fullQuotientPerm_forall_mem_perKey_le`, and `prob_concreteCaseB_shardLoad_outside_le`
  across both tight small universes (`U = n`, `U = 2 * n`) and super-exponential universes
  (`U = 2 ^ (2 ^ n)`).
-/

public section

namespace CslibFrontierTests.DataStructure.KickTreeQuotientPerm

open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.KickTree
open Cslib.Probability Finset

/-! ## 1. Concrete round-trip bijectivity in Case A and Case B -/

/-- Sample round bundle in **Case A** (`c = 0, n = 2, m = 1, a = 5`, where
`m + caseAGap 0 2 = 1 + 3 = 4 ≤ 5 = a`). -/
def sampleCaseARounds : QuotientPermRounds 5 1 0 2 where
  caseA :=
    { g₀ := fun x => ⟨(11 * x.val + 5) % 16, Nat.mod_lt _ (by decide)⟩
      g₁ := fun q => ⟨(q.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ }
  caseB :=
    { fShard := fun _ => 0
      nrBlocks := fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ }

example : 1 + caseAGap 0 2 ≤ 5 := by decide

/-- Case A forward-then-inverse and inverse-then-forward bijectivity on all `32` keys, plus a
concrete check that `quotientPermEncode` scrambles keys nontrivially. -/
theorem caseA_roundtrip_and_nontrivial :
    (∀ u : Fin 32,
      quotientPermDecode (by decide : 1 ≤ 5) sampleCaseARounds
        (quotientPermEncode (by decide : 1 ≤ 5) sampleCaseARounds u) = u) ∧
    (∀ p : Fin 2 × Fin 16,
      quotientPermEncode (by decide : 1 ≤ 5) sampleCaseARounds
        (quotientPermDecode (by decide : 1 ≤ 5) sampleCaseARounds p) = p) ∧
    quotientPermEncode (by decide : 1 ≤ 5) sampleCaseARounds ⟨13, by decide⟩ ≠
      (⟨1, by decide⟩, ⟨6, by decide⟩) := by
  decide

/-- Concrete 2-block **Case B** round functions at tight `a = m = 2` (`0`-bit quotients, odd
`suffixBits 2 2 = 1`). -/
def sampleCaseBTight2 : CaseBRounds 2 2 2 where
  fShard := fun y => ⟨(y.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  nrBlocks := fun r =>
    { f₀ := fun _ => ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩
      f₁ := fun _ => 0
      f₂ := fun _ => ⟨(r.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ }

example : 2 < 2 + caseAGap 0 4 ∧ suffixBits 2 2 % 2 = 1 := by decide

/-- Concrete bit-level evaluation and round-trip bijectivity of `caseBEquiv` at tight `a = m = 2`
across all `4` keys and `Fin 4 × Fin 1` pairs. -/
theorem caseB_tight_roundtrip :
    (∀ u : Fin 4,
      (caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2).symm
        (caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2 u) = u) ∧
    (∀ p : Fin 4 × Fin 1,
      caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2
        ((caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2).symm p) = p) ∧
    (caseBEquiv (by decide : 2 ≤ 2) sampleCaseBTight2 ⟨0, by decide⟩).1 ≠ ⟨0, by decide⟩ := by
  simp only [caseBEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, nrComposedEquiv_succ,
    nrComposedEquiv_zero]
  decide

/-- Concrete 2-block **Case B** round functions with odd `suffixBits 4 3 = 3` (`m = 3, a = 4`). -/
def sampleCaseBOdd2 : CaseBRounds 4 3 2 where
  fShard := fun y => ⟨(y.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  nrBlocks := fun r =>
    { f₀ := fun zL => ⟨(zL.val + r.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
      f₁ := fun zR => ⟨(zR.val + r.val) % 2, Nat.mod_lt _ (by decide)⟩
      f₂ := fun wL => ⟨(3 * wL.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ }

example : 4 < 3 + caseAGap 0 8 ∧ suffixBits 4 3 = 3 := by decide

/-- Odd-suffix (`a' = 3`) Case B bit-level round-trip across all `16` keys, nontrivial key
scrambling, `quotientPermDecode` / `quotientPermEncode` round-trip, and intra-shard suffix
injectivity. -/
theorem caseB_oddSuffix_roundtrip (rFull : QuotientPermRounds 4 3 0 8) :
    (caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2).symm
      (caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2 ⟨11, by decide⟩) = ⟨11, by decide⟩ ∧
    caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2
      ((caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2).symm (⟨5, by decide⟩, ⟨1, by decide⟩)) =
        (⟨5, by decide⟩, ⟨1, by decide⟩) ∧
    caseBEquiv (by decide : 3 ≤ 4) sampleCaseBOdd2 ⟨11, by decide⟩ ≠
      (⟨3, by decide⟩, ⟨1, by decide⟩) ∧
    (∀ u : Fin 16,
      quotientPermDecode (by decide : 3 ≤ 4) rFull
        (quotientPermEncode (by decide : 3 ≤ 4) rFull u) = u) ∧
    Set.InjOn (keySuffix (by decide : 3 ≤ 4))
      {u : Fin 16 | caseBShard (by decide : 3 ≤ 4) sampleCaseBOdd2 u = 0} := by
  refine ⟨?_, ?_, ?_,
    fun u => quotientPermDecode_quotientPermEncode (by decide : 3 ≤ 4) rFull u,
    injOn_yR_of_caseBShard_eq (by decide : 3 ≤ 4) sampleCaseBOdd2 0⟩
  · simp only [caseBEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, nrComposedEquiv_succ,
      nrComposedEquiv_zero]
    decide
  · simp only [caseBEquiv, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.coe_refl, nrComposedEquiv_succ,
      nrComposedEquiv_zero]
    decide
  · simp only [caseBEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      nrComposedEquiv_succ, nrComposedEquiv_zero]
    decide

/-! ## 2. Full-quotient bit-width bound across boundary regimes -/

/-- Concrete evaluation of `fullQuotBits` and `mul_fullQuotBits_le_clog_choose` at `n = 0`,
`U < n`, `U = n = 8` (`fullQuotBits 8 8 = 0`), and `U = 8, n = 4` (`fullQuotBits 8 4 = 1`). -/
example :
    0 * fullQuotBits 100 0 ≤ Nat.clog 2 ((100 : ℕ).choose 0) + 2 * 0 ∧
    fullQuotBits 8 8 = 0 ∧
    fullQuotBits 8 4 = 1 ∧
    8 * fullQuotBits 8 8 ≤ Nat.clog 2 ((8 : ℕ).choose 8) + 2 * 8 ∧
    8 * fullQuotBits 5 8 ≤ Nat.clog 2 ((5 : ℕ).choose 8) + 2 * 8 ∧
    4 * fullQuotBits 8 4 ≤ Nat.clog 2 ((8 : ℕ).choose 4) + 2 * 4 := by
  decide

/-- Symbolic check at super-exponential `U = 2 ^ (2 ^ n)` for both `mul_fullQuotBits_le_clog_choose`
and `mul_fullQuotBits_add_valBits_le_optBits`. -/
theorem fullQuotBits_superexponential_bound (n V : ℕ) :
    n * fullQuotBits (2 ^ (2 ^ n)) n ≤ Nat.clog 2 ((2 ^ (2 ^ n)).choose n) + 2 * n ∧
    n * (fullQuotBits (2 ^ (2 ^ n)) n + FeistelQuotient.valBits V) ≤
      Dynamic.optBits (2 ^ (2 ^ n)) V n + 2 * n :=
  ⟨mul_fullQuotBits_le_clog_choose _ _, mul_fullQuotBits_add_valBits_le_optBits _ _ _⟩

/-! ## 3. Non-vacuity across `U = n`, `U = 2n`, and `U = 2 ^ (2 ^ n)` -/

private def zeroQuotientPermSeed (a m b_aux c n : ℕ) : QuotientPermSeed a m b_aux c n where
  top := fun _ _ _ => 0
  α₀ := 0
  botA₀ := fun _ _ => 0
  α₁ := 0
  botA₁₂ := fun _ _ => 0
  botShard := fun _ _ => 0
  botNR := ⟨fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩
  botAuxB := fun _ _ => 0

private theorem simpleTabEval_zero_table {β : Type*} {d M : ℕ} (y : Fin d → β) :
    simpleTabEval (fun (_ : Fin d) (_ : β) => (0 : Fin (2 ^ M))) y = 0 := by
  apply Fin.ext
  dsimp only [simpleTabEval]
  have h0 : (Cslib.BitString.equivFin M).symm (0 : Fin (2 ^ M)) = 0 :=
    (Cslib.BitString.equivFin M).symm_apply_eq.mpr
      (Fin.ext (Cslib.BitString.val_equivFin_false M).symm)
  simp only [h0, Finset.sum_const_zero]
  exact Cslib.BitString.val_equivFin_false M

private theorem doubleTabHash_zero_bot {c d b U M : ℕ}
    (T₁ : DoubleTabTopSeed c d b) (u : Fin U) :
    doubleTabHash c d b U M T₁ (fun _ _ => 0) u = 0 :=
  simpleTabEval_zero_table _

private theorem nrComposedEquiv_zero_blocks (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin t → NRBlockFuncs a'),
      (∀ r x, (blks r).f₀ x = 0) → (∀ r x, (blks r).f₁ x = 0) → (∀ r x, (blks r).f₂ x = 0) →
      ∀ u : Fin (2 ^ a'), nrComposedEquiv a' t blks u = u
  | 0, _, _, _, _, _ => by simp [nrComposedEquiv_zero]
  | t + 1, blks, hf₀, hf₁, hf₂, u => by
      rw [nrComposedEquiv_succ, Equiv.trans_apply,
        nrComposedEquiv_zero_blocks a' t (fun i => blks i.castSucc)
          (fun i => hf₀ i.castSucc) (fun i => hf₁ i.castSucc) (fun i => hf₂ i.castSucc) u]
      dsimp only [nrBlockEquiv, Equiv.permCongr_apply, nrPairBlock, Equiv.trans_apply,
        Equiv.symm_symm, FeistelPerm.feistelRightEquiv_apply, FeistelPerm.feistelPairEquiv_apply,
        FeistelPerm.feistelPair, FeistelPerm.feistelHead]
      rw [hf₀, hf₁, hf₂]
      simp

private theorem toOuterMeasure_toReal_pos_of_mem {α : Type*} [Fintype α] [Nonempty α]
    {E : Set α} {x : α} (hx : x ∈ E) :
    0 < ((PMF.uniformOfFintype α).toOuterMeasure E).toReal := by
  have hpos : 0 < (PMF.uniformOfFintype α).toOuterMeasure E := by
    have h1 : (PMF.uniformOfFintype α) x ≤ (PMF.uniformOfFintype α).toOuterMeasure E := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact (PMF.uniformOfFintype α).toOuterMeasure.mono (Set.singleton_subset_iff.mpr hx)
    refine lt_of_lt_of_le ?_ h1
    simp [PMF.uniformOfFintype_apply]
  have hle1 : (PMF.uniformOfFintype α).toOuterMeasure E ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum (Set.indicator_le_self E _)).trans_eq
      (PMF.uniformOfFintype α).tsum_coe
  exact ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)

private theorem not_caseA_self {n : ℕ} (h4n : 4 ≤ n) :
    ¬ (bucketIndexBits n + caseAGap 0 n ≤ FeistelQuotient.keyBits n) := by
  have hkey_le : FeistelQuotient.keyBits n ≤ bucketIndexBits n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  have hclog2 : 2 ≤ Nat.clog 2 (max n 2) :=
    (by decide : 2 = Nat.clog 2 4).trans_le (Nat.clog_mono_right 2 (by omega))
  unfold caseAGap
  omega

private theorem fullBucket_zeroSeed_val {n : ℕ} (h4n : 4 ≤ n) (u : Fin n)
    (hu : u.val < 2 ^ bucketIndexBits n) :
    (fullBucket (le_rfl : n ≤ n)
      (zeroQuotientPermSeed (FeistelQuotient.keyBits n) (bucketIndexBits n) 2 0 n) u).val =
      u.val := by
  have hnr : ∀ y : Fin (2 ^ suffixBits (FeistelQuotient.keyBits n) (bucketIndexBits n)),
      nrComposedEquiv (suffixBits (FeistelQuotient.keyBits n) (bucketIndexBits n)) (nrRounds 0)
        (concreteRounds (zeroQuotientPermSeed (FeistelQuotient.keyBits n)
          (bucketIndexBits n) 2 0 n)).caseB.nrBlocks y = y :=
    nrComposedEquiv_zero_blocks _ _ _
      (fun _ x => by
        dsimp only [concreteRounds, zeroQuotientPermSeed]
        exact doubleTabHash_zero_bot _ x)
      (fun _ x => by
        dsimp only [concreteRounds, zeroQuotientPermSeed]
        exact doubleTabHash_zero_bot _ x)
      (fun _ x => by
        dsimp only [concreteRounds, zeroQuotientPermSeed]
        exact doubleTabHash_zero_bot _ x)
  have hfsh : ∀ y : Fin (2 ^ suffixBits (FeistelQuotient.keyBits n) (bucketIndexBits n)),
      (concreteRounds (zeroQuotientPermSeed (FeistelQuotient.keyBits n)
        (bucketIndexBits n) 2 0 n)).caseB.fShard y = 0 := fun x => by
    dsimp only [concreteRounds, zeroQuotientPermSeed]
    exact doubleTabHash_zero_bot _ x
  have hxor : ∀ {k : ℕ} (x : Fin (2 ^ k)), x ^^^ 0 = x := fun x => by simp
  have hcb : (caseBEquiv (bucketIndexBits_le_keyBits (le_rfl : n ≤ n))
      (concreteRounds (zeroQuotientPermSeed (FeistelQuotient.keyBits n)
        (bucketIndexBits n) 2 0 n)).caseB (embedKey u)).1 =
      (FeistelPerm.bitDomainEquiv (shardBits_le_bucketBits (bucketIndexBits n))).symm
        ((FeistelPerm.bitDomainEquiv (shardBits_le_of_le
            (bucketIndexBits_le_keyBits (le_rfl : n ≤ n))) (embedKey u)).1 ^^^
          (concreteRounds (zeroQuotientPermSeed (FeistelQuotient.keyBits n)
            (bucketIndexBits n) 2 0 n)).caseB.fShard
            (FeistelPerm.bitDomainEquiv (shardBits_le_of_le
              (bucketIndexBits_le_keyBits (le_rfl : n ≤ n))) (embedKey u)).2,
         (suffixSplitEquiv (bucketIndexBits_le_keyBits (le_rfl : n ≤ n))
           (nrComposedEquiv (suffixBits (FeistelQuotient.keyBits n) (bucketIndexBits n))
             (nrRounds 0)
             (concreteRounds (zeroQuotientPermSeed (FeistelQuotient.keyBits n)
               (bucketIndexBits n) 2 0 n)).caseB.nrBlocks
             (FeistelPerm.bitDomainEquiv (shardBits_le_of_le
               (bucketIndexBits_le_keyBits (le_rfl : n ≤ n))) (embedKey u)).2)).1) := rfl
  dsimp only [fullBucket, concreteBucket, quotientPermEquiv]
  simp only [not_caseA_self h4n, ↓reduceIte]
  rw [hcb, hfsh, hnr, hxor]
  change u.val % 2 ^ shardBits (bucketIndexBits n) +
      2 ^ shardBits (bucketIndexBits n) *
        ((u.val / 2 ^ shardBits (bucketIndexBits n)) %
          2 ^ localBucketBits (bucketIndexBits n)) = u.val
  have hloc_div : u.val / 2 ^ shardBits (bucketIndexBits n) <
      2 ^ localBucketBits (bucketIndexBits n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel (shardBits_le_bucketBits _)]
    exact hu
  rw [Nat.mod_eq_of_lt hloc_div, Nat.mod_add_div]

private theorem fullAux_zeroSeed_eq_zero {n : ℕ} (h4n : 4 ≤ n) (u : Fin n) :
    fullAux (le_rfl : n ≤ n)
      (zeroQuotientPermSeed (FeistelQuotient.keyBits n) (bucketIndexBits n) 2 0 n) u = 0 := by
  dsimp only [fullAux, concreteAux]
  simp only [not_caseA_self h4n, ↓reduceIte]
  dsimp only [zeroQuotientPermSeed]
  exact doubleTabHash_zero_bot _ _

/-- Tight `U = n` (`0`-bit quotients, Case B) non-vacuity of `prob_fullQuotientPerm_forall_mem_le`
and `fullDecode` round-trip key recovery, using a 2-bucket target set `{0, 2 ^ shardBits m}`
inside shard `0` with an explicit positive-measure witness (`0 < p_hit`). -/
theorem fullQuotientPerm_tight_universe_nonvacuous :
    let n := quotientPermThreshold 0
    let m := bucketIndexBits n
    let hpow_lt_m : 2 ^ shardBits m < 2 ^ m :=
      Nat.pow_lt_pow_right Nat.one_lt_two
        (Nat.div_lt_self
          (Nat.log_pos Nat.one_lt_two
            (le_trans (by decide : 2 ≤ 4) (four_le_quotientPermThreshold 0)))
          Nat.one_lt_two)
    let hpow_lt_n : 2 ^ shardBits m < n :=
      hpow_lt_m.trans_le
        (Nat.pow_log_le_self 2
          (lt_of_lt_of_le (by decide : 0 < 4) (four_le_quotientPermThreshold 0)).ne')
    let u₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 4) (four_le_quotientPermThreshold 0)⟩
    let u₁ : Fin n := ⟨2 ^ shardBits m, hpow_lt_n⟩
    let b₀ : Fin (2 ^ m) := 0
    let b₁ : Fin (2 ^ m) := ⟨2 ^ shardBits m, hpow_lt_m⟩
    let T : Finset (Fin n) := {u₀, u₁}
    let B : Finset (Fin (2 ^ m)) := {b₀, b₁}
    ∃ hnU : n ≤ n,
      (∀ (θ : QuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) (u : Fin n),
        fullDecode hnU θ (fullBucket hnU θ u, fullQuot hnU θ u) = embedKey u) ∧
      let p_hit := ((PMF.uniformOfFintype
          (QuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n)).toOuterMeasure
        {θ | ∀ u ∈ T,
          fullBucket hnU θ u ∈ B ∧
          fullAux hnU θ u ∈ ({0} : Finset (Fin (2 ^ 2)))}).toReal
      0 < p_hit ∧
      p_hit ≤ (((2 : ℝ) / (2 ^ m : ℝ)) * ((1 : ℝ) / (2 ^ 2 : ℝ))) ^ 2 + 1 / (n : ℝ) := by
  intro n m hpow_lt_m hpow_lt_n u₀ u₁ b₀ b₁ T B
  have h4n : 4 ≤ n := four_le_quotientPermThreshold 0
  refine ⟨le_rfl, fun θ u => fullDecode_fullBucket_fullQuot le_rfl θ u, ?_, ?_⟩
  · refine toOuterMeasure_toReal_pos_of_mem
      (x := zeroQuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) ?_
    intro u hu
    refine ⟨?_, mem_singleton.mpr (fullAux_zeroSeed_eq_zero h4n u)⟩
    rcases mem_insert.mp hu with rfl | hu₁
    · have hfb : fullBucket (le_rfl : n ≤ n)
          (zeroQuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) u₀ = b₀ :=
        Fin.ext (fullBucket_zeroSeed_val h4n u₀ (Nat.two_pow_pos m))
      rw [hfb]
      exact mem_insert_self _ _
    · rw [mem_singleton.mp hu₁]
      have hfb : fullBucket (le_rfl : n ≤ n)
          (zeroQuotientPermSeed (FeistelQuotient.keyBits n) m 2 0 n) u₁ = b₁ :=
        Fin.ext (fullBucket_zeroSeed_val h4n u₁ hpow_lt_m)
      rw [hfb]
      exact mem_insert_of_mem (mem_singleton_self _)
  · have h2κ : 2 ≤ quotientPermInd 0 n := (quotientPermInd_le_self_of_threshold le_rfl).2.1
    have hne_u : u₀ ≠ u₁ := fun h =>
      (Nat.two_pow_pos (shardBits m)).ne' (congrArg Fin.val h).symm
    have hne_b : b₀ ≠ b₁ := fun h =>
      (Nat.two_pow_pos (shardBits m)).ne' (congrArg Fin.val h).symm
    have hT_card : #T = 2 := card_pair hne_u
    have hB_card : #B = 2 := card_pair hne_b
    have hB_shard : ∀ b ∈ B, bucketShard m b = 0 := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb₁
      · apply Fin.ext
        simp [b₀, bucketShard, FeistelPerm.bitDomainEquiv, FeistelQuotient.keyLow]
      · rw [mem_singleton.mp hb₁]
        apply Fin.ext
        simp [b₁, bucketShard, FeistelPerm.bitDomainEquiv, FeistelQuotient.keyLow]
    have hbound := prob_fullQuotientPerm_forall_mem_le (U := n) (b_aux := 2) (c := 0) (n := n)
      le_rfl le_rfl (S := T) (T := T) (by omega) Subset.rfl (by omega)
      0 B hB_shard ({0} : Finset (Fin (2 ^ 2)))
    simpa only [hT_card, hB_card, card_singleton, Nat.cast_ofNat, Nat.cast_one, zero_add,
      pow_one] using hbound

/-- Per-key multiplicative bound `prob_fullQuotientPerm_forall_mem_perKey_le` across both
`U = 2 * n` (Case B) and super-exponential `U = 2 ^ (2 ^ n)` (Case A, strictly violating
`log U ≤ poly(log n)`). -/
theorem fullQuotientPerm_perKey_small_and_huge_nonvacuous :
    let n := quotientPermThreshold 0
    ∀ U : ℕ, (U = 2 * n ∨ U = 2 ^ (2 ^ n)) →
      ∃ hnU : n ≤ U,
        ∀ (B : Fin U → Finset (Fin (2 ^ bucketIndexBits n))),
          (∀ u : Fin U, ∀ b ∈ B u, bucketShard (bucketIndexBits n) b = 0) →
          ∀ (A : Fin U → Finset (Fin (2 ^ 3))) (T : Finset (Fin U)),
            #T ≤ quotientPermInd 0 n →
            let Seed := QuotientPermSeed (FeistelQuotient.keyBits U) (bucketIndexBits n) 3 0 n
            ((PMF.uniformOfFintype Seed).toOuterMeasure
              {θ | ∀ u ∈ T, fullBucket hnU θ u ∈ B u ∧ fullAux hnU θ u ∈ A u}).toReal ≤
              2 * (∏ u ∈ T, (((#(B u) : ℝ) / (2 ^ bucketIndexBits n : ℝ)) *
                ((#(A u) : ℝ) / (2 ^ 3 : ℝ)))) + 1 / (n : ℝ) := by
  intro n U hU
  have hnU : n ≤ U := by
    rcases hU with rfl | rfl
    · omega
    · exact Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
  refine ⟨hnU, fun B hB A T hT => ?_⟩
  obtain ⟨_, _, hκ_n, _⟩ := quotientPermInd_le_self_of_threshold (c := 0) (n := n) le_rfl
  have hbound := prob_fullQuotientPerm_forall_mem_perKey_le (b_aux := 3) (c := 0)
    hnU le_rfl (S := T) (T := T) (hT.trans hκ_n) Subset.rfl hT 0 B (fun u _ => hB u) A
  simpa only [zero_add, pow_one] using hbound

private theorem card_halfDomain128 :
    #(univ.filter fun u : Fin 128 =>
        (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).1 = 0) = 64 := by
  let emb : Fin (2 ^ (7 - shardBits 2)) ↪ Fin 128 :=
    ⟨fun y => (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7)).symm (0, y),
     fun _ _ h =>
       (Prod.mk.inj ((FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7)).symm.injective
         h)).2⟩
  have heq : (univ.filter fun u : Fin 128 =>
      (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).1 = 0) = univ.map emb := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      refine ⟨(FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).2, ?_⟩
      change (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7)).symm (0, _) = u
      rw [← h, Prod.mk.eta, Equiv.symm_apply_apply]
    · rintro ⟨y, rfl⟩
      change ((FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7))
        ((FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7)).symm (0, y))).1 = 0
      rw [Equiv.apply_symm_apply]
  rw [heq, card_map, card_univ, Fintype.card_fin]
  decide

/-- Non-vacuity of `prob_concreteCaseB_shardLoad_outside_le` at `n = quotientPermThreshold 0`,
`a = 7, m = 2` (`2` shards, 64-key half-domain `S = {u : Fin 128 | (bitDomainEquiv _ u).1 = 0}`,
mean load `32`), `k_mom = 3`, and `a_dev = 24`, proving both positive failure probability
`0 < p_bad` (witnessed by the all-zero seed sending all `64` keys in `S` to shard `0`) and a
nontrivial failure bound `≤ 65 / 128 < 1`. -/
theorem shardLoad_concentration_nonvacuous :
    let n := quotientPermThreshold 0
    let S : Finset (Fin 128) :=
      univ.filter fun u => (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).1 = 0
    let p_bad := ((PMF.uniformOfFintype (QuotientPermSeed 7 2 1 0 n)).toOuterMeasure
      {θ | ∃ σ : Fin 2,
        (24 : ℝ) ≤ |(#(S.filter
            fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ u) = σ) : ℝ) -
          32|}).toReal
    let rhs := 1 / (8 * (n : ℝ) ^ 2) + 4 * ((3 : ℝ) * 3 * 32 / 24 ^ 2) ^ 3
    0 < p_bad ∧ p_bad ≤ rhs ∧ rhs ≤ 65 / 128 := by
  intro n S p_bad rhs
  have h4n : 4 ≤ n := four_le_quotientPermThreshold 0
  have hb_pos : 1 ≤ quotientPermCharBits n := by rw [quotientPermCharBits_eq]; omega
  have hm_hi : 2 ≤ 8 * quotientPermCharBits n := by omega
  have hclog2 : 2 ≤ Nat.clog 2 (max n 2) := by
    calc 2 = Nat.clog 2 4 := by decide
      _ ≤ Nat.clog 2 (max n 2) := Nat.clog_mono_right 2 (by omega)
  have hcaseB : 7 < 2 + caseAGap 0 n := by unfold caseAGap; omega
  have hnotA : ¬ (2 + caseAGap 0 n ≤ 7) := not_le.mpr hcaseB
  have hk_ind : 2 * 3 ≤ quotientPermInd 0 n := by rw [quotientPermInd_eq]; omega
  have hS_card : #S = 64 := card_halfDomain128
  have hp_pos : 0 < p_bad := by
    let θ₀ : QuotientPermSeed 7 2 1 0 n := zeroQuotientPermSeed 7 2 1 0 n
    refine toOuterMeasure_toReal_pos_of_mem (x := θ₀) ⟨0, ?_⟩
    have hfilt : S.filter
        (fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ₀ u) = 0) = S := by
      refine filter_true_of_mem fun u hu => ?_
      have hu0 : (FeistelPerm.bitDomainEquiv (by decide : shardBits 2 ≤ 7) u).1 = 0 :=
        (mem_filter.mp hu).2
      have hsh : bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ₀ u) =
          caseBShard (by decide : 2 ≤ 7) (concreteRounds θ₀).caseB u := by
        simp [concreteBucket, quotientPermEquiv, hnotA, caseBShard]
      rw [hsh, caseBShard_eq_feistelHead]
      dsimp only [FeistelPerm.feistelHead, concreteRounds, θ₀, zeroQuotientPermSeed]
      rw [hu0, doubleTabHash_zero_bot]
      simp
    rw [hfilt, hS_card]
    norm_num
  have h := prob_concreteCaseB_shardLoad_outside_le (b_aux := 1) (c := 0) (k_mom := 3)
    (a := 7) (m := 2) (n := n) (by decide) hcaseB le_rfl hm_hi (by decide) hk_ind
    S (a_dev := 24) (by rw [hS_card]; simp [shardBits]; norm_num) (by norm_num)
  have hp_le : p_bad ≤ rhs := by
    have hset :
        {θ : QuotientPermSeed 7 2 1 0 n | ∃ σ : Fin 2,
          (24 : ℝ) ≤ |(#(S.filter
              fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ u) = σ) : ℝ) - 32|} =
        {θ | ∃ σ : Fin (2 ^ shardBits 2),
          (24 : ℝ) ≤ |(#(S.filter
              fun u => bucketShard 2 (concreteBucket (by decide : 2 ≤ 7) θ u) = σ) : ℝ) -
            (#S : ℝ) / (2 ^ shardBits 2 : ℝ)|} := by
      ext θ
      exact exists_congr fun σ => by rw [hS_card]; norm_num [shardBits]
    have hrhs :
        1 / (8 * (n : ℝ) ^ 2) +
          (2 : ℝ) ^ 2 *
            ((3 : ℝ) * 3 * ((#S : ℝ) / (2 ^ shardBits 2 : ℝ)) / 24 ^ 2) ^ 3 = rhs := by
      rw [hS_card]
      norm_num [rhs, shardBits]
    dsimp only [p_bad]
    rw [hset, ← hrhs]
    exact h
  refine ⟨hp_pos, hp_le, ?_⟩
  have hn_sq : (128 : ℝ) ≤ 8 * (n : ℝ) ^ 2 := by
    have h4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4n
    nlinarith
  have hinv : 1 / (8 * (n : ℝ) ^ 2) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) hn_sq
  have htail : (4 : ℝ) * ((3 : ℝ) * 3 * 32 / 24 ^ 2) ^ 3 = 1 / 2 := by norm_num
  dsimp only [rhs]
  linarith

end CslibFrontierTests.DataStructure.KickTreeQuotientPerm
