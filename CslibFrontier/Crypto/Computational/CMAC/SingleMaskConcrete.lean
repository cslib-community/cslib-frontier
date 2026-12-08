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
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Single-mask CMAC (`k₁ = k₂`) 2-query PPT collision separation in the word model

An original separation showing the insecurity of single-mask CMAC (`k₁ = k₂`), contrasting with
independent-mask CMAC (`cmacIndependentMasks_word_indistinguishable`, `#5801`; see
`[BonehShoup2023]`, §6.10, for background on CMAC's two-mask encoding, which itself derives two
distinct dependent masks from `E(k, 0^n)`):

* `Cslib.Crypto.PRF.cmacSingleMaskWord` and `Cslib.Crypto.PRF.cmacSingleMaskWord_nil_eq_onePad`:
  single-mask CMAC (`k₁ = k₂`) collides deterministically on `[]` and `1 ‖ 0^(n - 1)` for every
  `n > 0` and `n`-bit mask key.
* `cmacSingleMaskCollisionAdv`, `isOraclePPT_cmacSingleMaskCollisionAdv`,
  `isQueryBounded_cmacSingleMaskCollisionAdv`, `advantage_cmacSingleMaskCollisionAdv_eq`: an
  explicit 2-query uniform strict oracle-PPT distinguisher breaking single-mask CMAC against every
  block family `F` with exact advantage `1 - 2 ^ (-n)` whenever `1 ≤ ℓ n`.
* `not_indistinguishable_cmacSingleMask` and `not_indistinguishableWithin_cmacSingleMask_queries`:
  single-mask CMAC fails the asymptotic `Game.Indistinguishable` property against
  `IsOraclePPT` distinguishers (the property `cmacIndependentMasks_word_indistinguishable` proves
  for independent masks) whenever `1 ≤ ℓ n` infinitely often, and fails every concrete
  `Game.WithinQueries` bound `ε n 2 < 1 - 2 ^ (-n)`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Single-mask CMAC (`k₁ = k₂`) 2-query PPT collision separation -/

/-- Single-mask variant of CMAC's word encoding, setting `k₁ = k₂ = key` for both aligned and padded
messages (for background on CMAC's two-mask encoding, see `[BonehShoup2023]`, §6.10). -/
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
    simpa using BitString.pad10star_of_dvd hn (msg := []) (dvd_zero n)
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
noncomputable def cmacSingleMaskCollisionAdv : OracleDistinguisher := fun n _ => do
  let t₀ ← List.take n <$> ProbOracleComp.query ((), [])
  let t₁ ← List.take n <$> ProbOracleComp.query ((), true :: List.replicate (n - 1) false)
  return t₀ == t₁

/-- `cmacSingleMaskCollisionAdv` is uniform strict oracle PPT. -/
theorem isOraclePPT_cmacSingleMaskCollisionAdv :
    IsOraclePPT encBool cmacSingleMaskCollisionAdv := by
  unfold cmacSingleMaskCollisionAdv
  realize_ppt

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

/-- Against any block function `F`, single-mask CMAC causes `cmacSingleMaskCollisionAdv` to accept
with probability `1` whenever `n > 0` and `1 ≤ ℓ n`: both queries reach `cbcMacFamily F` as the same
word. -/
private theorem eval_cmacSingleMaskRealGame_collisionAdv
    {F : List Bool → List Bool → List Bool} (ℓ : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ n) :
    ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
      (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F)
      cmacSingleMaskCollisionAdv n) = PMF.pure true := by
  obtain ⟨hval0, hval1⟩ := boundedBitWordValid_collisionPair ℓ hn hℓ
  simp only [PRF.randomizedPrecompositionRealGame, ProbComp.eval_bind, BitString.eval_sampleList,
    cmacSingleMaskCollisionAdv]
  refine (PMF.bind_congr_on_support (BitString.uniformList n) _ _ fun K _ => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support (BitString.uniformList n) _ _ fun k hk => ?_).trans
    (PMF.bind_const _ _)
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, map_pure, pure_bind, ProbComp.eval_pure]
  simp [hval0, hval1, PRF.cmacSingleMaskWord_nil_eq_onePad hn hkLen]

/-- In the ideal PRF game, `cmacSingleMaskCollisionAdv` accepts with exact probability `2 ^ (-n)`
whenever `n > 0` and `1 ≤ ℓ n`. -/
private theorem eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (ℓ : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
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
  have hbeq (x y : BitString n) : (List.ofFn x == List.ofFn y) = decide (x = y) :=
    Bool.eq_iff_iff.mpr (by simp [List.ofFn_injective.eq_iff])
  simp only [PMF.bind_map, Function.comp_def, hbeq]
  refine PMF.bind_apply_of_forall _ fun x => ?_
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    PMF.uniformOfFintype_bind_decide_eq_apply_true x

/-- Exact distinguishing advantage `1 - 2 ^ (-n)` of the 2-query PPT distinguisher
`cmacSingleMaskCollisionAdv` against single-mask CMAC whenever `1 ≤ ℓ n`, for every block
family `F` (at `n = 0`, all queries are rejected and both games return `true`, giving `0`). -/
theorem advantage_cmacSingleMaskCollisionAdv_eq
    {F : List Bool → List Bool → List Bool} (ℓ : ℕ → ℕ) {n : ℕ} (hℓ : 1 ≤ ℓ n) :
    Game.advantage
        (ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
          (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F)
          cmacSingleMaskCollisionAdv n))
        (ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id
          cmacSingleMaskCollisionAdv n)) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hreal :
        ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
          (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F)
          cmacSingleMaskCollisionAdv 0) = PMF.pure true := by
      simp only [PRF.randomizedPrecompositionRealGame, ProbComp.eval_bind,
        BitString.eval_sampleList, cmacSingleMaskCollisionAdv]
      refine (PMF.bind_congr_on_support (BitString.uniformList 0) _ _ fun _ _ => ?_).trans
        (PMF.bind_const _ _)
      refine (PMF.bind_congr_on_support (BitString.uniformList 0) _ _ fun _ _ => ?_).trans
        (PMF.bind_const _ _)
      simp [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbComp.eval_pure]
    have hideal :
        ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id
          cmacSingleMaskCollisionAdv 0) = PMF.pure true := by
      unfold prfIdealGameOn
      rw [ProbComp.eval_map]
      change PMF.map Prod.fst (ProbComp.eval
        (((cmacSingleMaskCollisionAdv 0 []).runState fun req =>
          cachedRandomFunctionOracle (PRF.boundedBitWordValid id ℓ 0) 0 req.2).run [])) = _
      rw [ProbOracleComp.eval_runState]
      have horacle (q : List Bool) (cache : List (List Bool × List Bool)) :
          ProbComp.eval (cachedRandomFunctionOracle (PRF.boundedBitWordValid id ℓ 0) 0 q cache) =
            PMF.pure ([], cache) := by
        rw [cachedRandomFunctionOracle, eval_cachedSamplerOracle]
        simp [cachedDistOracle, PRF.boundedBitWordValid]
      simp [cmacSingleMaskCollisionAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, horacle, pmf_norm]
    rw [hreal, hideal, Game.advantage_self]
    norm_num
  · have hnn : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    rw [eval_cmacSingleMaskRealGame_collisionAdv ℓ hn hℓ, ← NNReal.coe_inj,
      Game.coe_advantage_pure_true_left,
      eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true ℓ hn hℓ, NNReal.coe_sub hnn]
    simp

/-- **Insecurity of single-mask CMAC (`k₁ = k₂`)** (original separation; see `[BonehShoup2023]`,
§6.10, for background on CMAC's two-mask encoding): for every block family `F`, single-mask CMAC
fails `Game.Indistinguishable` against uniform strict oracle-PPT distinguishers whenever `1 ≤ ℓ n`
for infinitely many `n`. Distinct masks are therefore required (though not necessarily independent
ones); independent-mask CMAC is proved secure for pseudorandom `F` in
`cmacIndependentMasks_word_indistinguishable`. -/
theorem not_indistinguishable_cmacSingleMask {F : List Bool → List Bool → List Bool}
    (ℓ : ℕ → ℕ) (hℓ : ∃ᶠ n in Filter.atTop, 1 ≤ ℓ n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  intro hind
  refine not_negligible_of_frequently_ge (c := 2⁻¹) (by norm_num) ?_
    (hind _ isOraclePPT_cmacSingleMaskCollisionAdv)
  refine (hℓ.and_eventually (Filter.eventually_gt_atTop 0)).mono fun n ⟨h1, hn⟩ => ?_
  have h2 : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (le_self_pow₀ one_le_two hn.ne')
  rw [advantage_cmacSingleMaskCollisionAdv_eq ℓ h1, le_tsub_iff_right (h2.trans (by norm_num))]
  calc (2⁻¹ : ℝ≥0) + ((2 : ℝ≥0) ^ n)⁻¹ ≤ 2⁻¹ + 2⁻¹ := add_le_add le_rfl h2
    _ = 1 := by norm_num

/-- Concrete query-bounded form of the separation: single-mask CMAC fails every
`Game.WithinQueries` bound with `ε n 2 < 1 - 2 ^ (-n)` at some `n` with `1 ≤ ℓ n`, witnessed by
the 2-query `cmacSingleMaskCollisionAdv`. -/
theorem not_indistinguishableWithin_cmacSingleMask_queries
    {F : List Bool → List Bool → List Bool} (ℓ : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0} {n : ℕ}
    (hℓ : 1 ≤ ℓ n) (hε : ε n 2 < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (PRF.randomizedPrecompositionRealGame BitString.sampleList
        (PRF.boundedBitWordValid id ℓ) PRF.cmacSingleMaskWord (cbcMacFamily F) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (PRF.boundedBitWordValid id ℓ) id A n))
      Game.WithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n 2 cmacSingleMaskCollisionAdv
    (isQueryBounded_cmacSingleMaskCollisionAdv n)
    (hε.trans_eq (advantage_cmacSingleMaskCollisionAdv_eq ℓ hℓ).symm)

end Cslib.Crypto
