/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Single-mask CMAC (`k₁ = k₂`) 2-query PPT collision separation in the word model

Complements independent-mask CMAC with a tight concrete necessity counterexample
(`[BonehShoup2023]`, §6.10):

* `Cslib.Crypto.PRF.cmacSingleMaskWord` and `Cslib.Crypto.PRF.cmacSingleMaskWord_nil_eq_onePad`:
  single-mask CMAC (`k₁ = k₂`) collides deterministically on `[]` and `1 ‖ 0^(n - 1)` for every
  `n > 0` and `n`-bit mask key.
* `cmacSingleMaskCollisionAdv`, `isOraclePPT_cmacSingleMaskCollisionAdv`,
  `isQueryBounded_cmacSingleMaskCollisionAdv`, `advantage_cmacSingleMaskCollisionAdv_eq`, and
  `not_indistinguishableWithin_cmacSingleMask`: an explicit 2-query uniform strict oracle-PPT
  distinguisher breaking single-mask CMAC against every length-preserving block family `F` with
  exact advantage `1 - 2 ^ (-n)` whenever `n > 0` and `1 ≤ ℓ n`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Single-mask CMAC (`k₁ = k₂`) 2-query PPT collision separation -/

/-- Single-mask variant of CMAC's word encoding, reusing the same `n`-bit mask for both aligned
and padded messages (`[BonehShoup2023]`, §6.10). -/
@[expose] def PRF.cmacSingleMaskWord (n : ℕ) (key msg : List Bool) : List Bool :=
  PRF.cmacRpfWord n (key ++ key) msg

/-- For every `n > 0` and `n`-bit key `key`, single-mask CMAC collides deterministically on `[]`
and `1 ‖ 0^(n - 1)`. -/
theorem PRF.cmacSingleMaskWord_nil_eq_onePad {n : ℕ} (hn : 0 < n) {key : List Bool}
    (hkey : key.length = n) :
    PRF.cmacSingleMaskWord n key [] =
      PRF.cmacSingleMaskWord n key (true :: List.replicate (n - 1) false) := by
  have hne : (n == 0) = false := beq_false_of_ne hn.ne'
  have hpad : BitString.pad10star n [] = true :: List.replicate (n - 1) false := by
    unfold BitString.pad10star
    have hmod : (n - (([] : List Bool).length + 1) % n) % n = n - 1 := by
      rcases eq_or_ne n 1 with rfl | hge
      · simp
      · have hgt : 1 < n := by omega
        rw [List.length_nil, zero_add, Nat.mod_eq_of_lt hgt, Nat.mod_eq_of_lt (by omega)]
    rw [List.nil_append, hmod]
  have hlenOne : (true :: List.replicate (n - 1) false).length = n := by
    rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]
  have hr0 : BitString.listRow n 0 (key ++ key) = key := by
    simp [BitString.listRow, hkey]
  have hr1 : BitString.listRow n 1 (key ++ key) = key := by
    simp [BitString.listRow, hkey]
  have hbranch0 : PRF.cmacSingleMaskWord n key [] =
      List.zipWith xor (true :: List.replicate (n - 1) false) key := by
    simp [PRF.cmacSingleMaskWord, PRF.cmacRpfWord, hne, hpad, hlenOne, hr1]
  have hbranch1 : PRF.cmacSingleMaskWord n key (true :: List.replicate (n - 1) false) =
      List.zipWith xor (true :: List.replicate (n - 1) false) key := by
    simp [PRF.cmacSingleMaskWord, PRF.cmacRpfWord, hne, hlenOne, hn, hr0]
  exact hbranch0.trans hbranch1.symm

/-- 2-query PPT word distinguisher checking whether CMAC assigns equal tags to `[]` and
`1 ‖ 0^(n - 1)`. -/
@[expose] noncomputable def cmacSingleMaskCollisionAdv : OracleDistinguisher := fun n _ => do
  let t₀ ← List.take n <$> ProbOracleComp.query ((), [])
  let t₁ ← List.take n <$> ProbOracleComp.query ((), true :: List.replicate (n - 1) false)
  return t₀ == t₁

/-- `cmacSingleMaskCollisionAdv` is uniform strict oracle PPT. -/
theorem isOraclePPT_cmacSingleMaskCollisionAdv :
    IsOraclePPT encBool cmacSingleMaskCollisionAdv := by
  let EIn := encProd encUnary encBits
  have hq1 : IsOraclePPTOn EIn encBits
      (fun p : ℕ × List Bool => List.take p.1 <$> ProbOracleComp.query ((), [])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const []) (by dsimp only [EIn]; fun_prop)
  let EPost := encProd EIn encBits
  have hq2 : IsOraclePPTOn EPost encBool
      (fun p : (ℕ × List Bool) × List Bool =>
        (fun t₁ => p.2 == t₁) <$>
          (List.take p.1.1 <$>
            ProbOracleComp.query ((), true :: List.replicate (p.1.1 - 1) false))) := by
    have hmsg : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => true :: List.replicate (p.1.1 - 1) false)
        EPost encBits := by dsimp only [EPost, EIn]; polytime
    have hnPost : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
        EPost encUnary := by dsimp only [EPost, EIn]; fun_prop
    refine (IsOraclePPTOn.query_take () hmsg hnPost).map_with ?_
    dsimp only [EPost, EIn]
    polytime
  exact (hq1.bind_with hq2).isOraclePPT

/-- `cmacSingleMaskCollisionAdv` makes at most `2` oracle queries at every security parameter. -/
theorem isQueryBounded_cmacSingleMaskCollisionAdv (n : ℕ) :
    (cmacSingleMaskCollisionAdv n []).IsQueryBounded 2 := by
  unfold cmacSingleMaskCollisionAdv
  have h1 : (List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])).IsQueryBounded
        1 := by
    change OracleComp.IsCostBounded _ _ 1
    rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.isCostBounded_query _ _
  change OracleComp.IsCostBounded _ _ (1 + 1)
  refine h1.bind fun _ => ?_
  rw [bind_pure_comp, OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.isCostBounded_query _ _

private theorem boundedBitWordValid_collisionPair (ℓ : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (hℓ : 1 ≤ ℓ n) :
    PRF.boundedBitWordValid id ℓ n [] = true ∧
      PRF.boundedBitWordValid id ℓ n (true :: List.replicate (n - 1) false) = true := by
  have hval0 : PRF.boundedBitWordValid id ℓ n [] = true := by
    simp [PRF.boundedBitWordValid, hn]
  have hval1 : PRF.boundedBitWordValid id ℓ n (true :: List.replicate (n - 1) false) = true := by
    have hlen1 : (true :: List.replicate (n - 1) false).length ≤ n * ℓ n := by
      calc (true :: List.replicate (n - 1) false).length = n := by
            rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]
        _ ≤ n * ℓ n := Nat.le_mul_of_pos_right n hℓ
    simpa [PRF.boundedBitWordValid, hn] using hlen1
  exact ⟨hval0, hval1⟩

/-- Against any length-preserving block function `F`, single-mask CMAC causes
`cmacSingleMaskCollisionAdv` to accept with probability `1` whenever `n > 0` and `1 ≤ ℓ n`. -/
theorem eval_cmacSingleMaskRealGame_collisionAdv
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (F key query).length = key.length)
    (ℓ : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ n) :
    ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
      (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F)
      cmacSingleMaskCollisionAdv n) = PMF.pure true := by
  obtain ⟨hval0, hval1⟩ := boundedBitWordValid_collisionPair ℓ hn hℓ
  simp only [PRF.randomizedPrecompositionRealGame, ProbComp.eval_bind, BitString.eval_sampleList,
    cmacSingleMaskCollisionAdv]
  refine (PMF.bind_congr_on_support (BitString.uniformList n) _ _ fun K hK => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support (BitString.uniformList n) _ _ fun k hk => ?_).trans
    (PMF.bind_const _ _)
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
  have hKLen : K.length = n := BitString.length_of_mem_support_uniformList hK
  have hcmacLen : ∀ msg, (cbcMacFamily F K (PRF.cmacSingleMaskWord n k msg)).length = n :=
    fun msg => by simpa [hKLen] using length_cbcMacFamily hlen K (PRF.cmacSingleMaskWord n k msg)
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, map_pure, pure_bind, ProbComp.eval_pure]
  simp [hval0, hval1, PRF.cmacSingleMaskWord_nil_eq_onePad hn hkLen,
    List.take_of_length_le (hcmacLen _).le]

/-- In the ideal PRF game, `cmacSingleMaskCollisionAdv` accepts with exact probability `2 ^ (-n)`
whenever `n > 0` and `1 ≤ ℓ n`. -/
theorem eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (ℓ : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (hℓ : 1 ≤ ℓ n) :
    ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id
      cmacSingleMaskCollisionAdv n) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  obtain ⟨hval0, hval1⟩ := boundedBitWordValid_collisionPair ℓ hn hℓ
  have hrun :
      ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id
        cmacSingleMaskCollisionAdv n) =
      (BitString.uniformList n).bind fun t₀ =>
        (BitString.uniformList n).bind fun t₁ => PMF.pure (t₀ == t₁) := by
    unfold prfIdealGameOn
    rw [ProbComp.eval_map]
    change PMF.map Prod.fst (ProbComp.eval
      (((cmacSingleMaskCollisionAdv n []).runState fun req =>
        cachedRandomFunctionOracle (PRF.boundedBitWordValid id ℓ n) n req.2).run [])) = _
    rw [ProbOracleComp.eval_runState]
    have horacle (q : List Bool) (cache : List (List Bool × List Bool)) :
        ProbComp.eval (cachedRandomFunctionOracle (PRF.boundedBitWordValid id ℓ n) n q cache) =
          cachedDistOracle (PRF.boundedBitWordValid id ℓ n) (BitString.uniformList n) q cache := by
      rw [cachedRandomFunctionOracle, eval_cachedSamplerOracle, BitString.eval_sampleList]
    simp only [cmacSingleMaskCollisionAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, horacle, cachedDistOracle, hval0,
      hval1, ↓reduceIte, memoize, List.lookup_nil, pmf_norm, Prod.map_apply, id_eq]
    refine PMF.bind_congr_on_support (BitString.uniformList n) _ _ fun t₀ ht₀ => ?_
    have hlookup : ([([], t₀)].lookup (true :: List.replicate (n - 1) false)) = none := rfl
    simp only [hlookup, pmf_norm, Prod.map_apply, id_eq]
    refine PMF.bind_congr_on_support (BitString.uniformList n) _ _ fun t₁ ht₁ => ?_
    have hl0 : t₀.length = n := BitString.length_of_mem_support_uniformList ht₀
    have hl1 : t₁.length = n := BitString.length_of_mem_support_uniformList ht₁
    simp [List.take_of_length_le hl0.le, List.take_of_length_le hl1.le]
  rw [hrun, BitString.uniformList]
  simp only [PMF.bind_map, PMF.bind_apply, Function.comp_def, PMF.uniformOfFintype_apply,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hinner (x : BitString n) :
      (∑' y : BitString n, ((2 : ℝ≥0∞) ^ n)⁻¹ * PMF.pure (List.ofFn x == List.ofFn y) true) =
        ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    rw [tsum_fintype, Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [PMF.pure_apply, hy.symm, List.ofFn_injective.ne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- Exact distinguishing advantage `1 - 2 ^ (-n)` of the 2-query PPT distinguisher
`cmacSingleMaskCollisionAdv` against single-mask CMAC. -/
theorem advantage_cmacSingleMaskCollisionAdv_eq
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (F key query).length = key.length)
    (ℓ : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ n) :
    Game.advantage
        (ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
          (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F)
          cmacSingleMaskCollisionAdv n))
        (ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id
          cmacSingleMaskCollisionAdv n)) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hreal := eval_cmacSingleMaskRealGame_collisionAdv hlen ℓ hn hℓ
  have hideal := eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true ℓ hn hℓ
  rw [← NNReal.coe_inj, Game.coe_advantage]
  dsimp only [Game.succProbability]
  rw [hreal, hideal]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat, NNReal.coe_one, NNReal.coe_inv,
    NNReal.coe_pow, NNReal.coe_ofNat]
  have hle : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr (one_le_pow₀ one_le_two)
  have hnn : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 := by exact_mod_cast hle
  rw [abs_of_nonneg (sub_nonneg.mpr hle), NNReal.coe_sub hnn]
  simp

/-- **Necessity of two independent masks in CMAC**: for every length-preserving block family `F`,
single-mask CMAC fails `Game.IndistinguishableWithin` against 2-query PPT distinguishers at
every `n > 0` with `1 ≤ ℓ n` and `ε n 2 < 1 - 2 ^ (-n)`. -/
theorem not_indistinguishableWithin_cmacSingleMask
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (F key query).length = key.length)
    (ℓ : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hbad : ∃ n : ℕ, 0 < n ∧ 1 ≤ ℓ n ∧ ε n 2 < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id A n))
      (fun n q A => IsOraclePPT encBool A ∧ (A n []).IsQueryBounded q) ε := by
  intro hind
  obtain ⟨n, hn, hℓ, hε⟩ := hbad
  have hadv := hind n 2 cmacSingleMaskCollisionAdv
    ⟨isOraclePPT_cmacSingleMaskCollisionAdv, isQueryBounded_cmacSingleMaskCollisionAdv n⟩
  rw [advantage_cmacSingleMaskCollisionAdv_eq hlen ℓ hn hℓ] at hadv
  exact absurd hadv (not_le_of_gt hε)

end Cslib.Crypto
