/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree.Concrete
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete tests for PRF precomposition and randomized prefix-free encodings

Non-vacuity and sharpness sanity checks for `Precomposition.Concrete` and
`RandomizedPrefixFree.Concrete`: finite injective/`pad10star` transfers, two-query
collision and extension breaks, outer-measure prefix collisions, `2 * δ + (q.choose 2) * ε`
transfers, and small-randomness (`r = 0` / high seed-collision) attacks.
-/

namespace CslibFrontierTests.Crypto.ConcretePrfPrecompRandomizedPrefixFree

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. `Precomposition.Concrete` finite instantiations and collision/extension breaks -/

private def tagEncode : ℕ → List Bool → List Bool :=
  fun _ w => [true] ++ w ++ [false]

private theorem computableInPolyTime_tagEncode :
    ComputableInPolyTime (fun p : ℕ × List Bool => tagEncode p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hp := ComputableInPolyTime.snd encUnary encBits
  exact ((ComputableInPolyTime.const [true]).bitsAppend hp).bitsAppend
    (ComputableInPolyTime.const [false])

private theorem tagEncode_inj (n : ℕ) :
    Set.InjOn (tagEncode n) {q | decide (q.length ≤ n) = true} := by
  intro x _ y _ hxy
  simpa [tagEncode] using hxy

private theorem computableInPolyTime_boundedLen :
    ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ p.1))
      (encProd encUnary encBits) encBool := by
  have hfst := ComputableInPolyTime.fst encUnary encBits
  have hsnd := ComputableInPolyTime.snd encUnary encBits
  exact hsnd.length_bits_comp.unary_le' hfst

/-- Non-vacuous finite injective precomposition transfer (`WithinOraclePPTQueries`), instantiated
with `tagEncode` and `δ := fun _ _ => 1`. -/
theorem test_precompose_injective_finite :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (fun n w => decide (w.length ≤ n))
          (fun k q => (fun _ _ => [false, true]) k (tagEncode k.length q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (fun n w => decide (w.length ≤ n)) (fun _ => 2) A n))
      WithinOraclePPTQueries (fun _ _ => 1) :=
  precompose_injective_indistinguishableWithin_pptQueries
    (valid := fun n w => decide (w.length ≤ n)) (encode := tagEncode) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (ε := fun _ _ => 1)
    (targetValid := fun n w => decide (w.length ≤ n + 2))
    (hF := fun _ _ _ _ => Game.advantage_le_one _ _)
    computableInPolyTime_boundedLen
    computableInPolyTime_tagEncode
    (ComputableInPolyTime.const 2)
    (fun _ q hq => by
      simp only [decide_eq_true_eq, tagEncode, List.length_append, List.length_singleton] at hq ⊢
      omega)
    tagEncode_inj
    (fun _ _ _ => rfl)

/-- Non-vacuous finite `pad10star` (`toBitwise`) transfer (`WithinOraclePPTQueries`). -/
theorem test_toBitwise_finite :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid (fun _ => 2) (fun _ => 1))
          (fun k q => (fun _ _ => [false, true]) k (BitString.pad10star 2 q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid (fun _ => 2) (fun _ => 1)) (fun _ => 2) A n))
      WithinOraclePPTQueries (fun _ _ => 1) :=
  toBitwise_indistinguishableWithin_pptQueries
    (F := fun _ _ => [false, true])
    (hF := fun _ _ _ _ => Game.advantage_le_one _ _)
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
    (fun _ _ _ => rfl)

/-- Exact concrete collision advantage `1 - 2 ^ (-2) = 3 / 4` when `encode` collapses distinct
valid inputs `[false]` and `[true]`. -/
theorem test_precompose_collision_advantage :
    Game.advantage
      (ProbComp.eval (prfRealGameOn (fun _ w => decide (w.length ≤ 2))
        (fun k q => (fun _ _ => [true, false]) k
          ((fun _ (_ : List Bool) => ([] : List Bool)) k.length q))
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y)) 2))
      (ProbComp.eval (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2)
        (twoQueryRelationDistinguisher (fun _ => 2) (fun _ => [false]) (fun _ => [true])
          (fun _ y => y)) 2)) = 3 / 4 := by
  have hadv := advantage_twoQueryCollision_precompose_eq
    (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ (_ : List Bool) => ([] : List Bool)) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true]) (n := 2)
    (by decide) (by decide) (by decide) rfl (fun _ _ => by decide)
  norm_num at hadv
  have hrhs : (1 - 1 / 4 : ℝ≥0) = 3 / 4 := NNReal.coe_injective (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)
  dsimp only at hadv ⊢
  exact hadv.trans hrhs

private theorem within_twoQueryRelation_fixed (outLen : ℕ → ℕ) (x₀ x₁ : ℕ → List Bool)
    (ext : ℕ → List Bool → List Bool)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hx₁ : ComputableInPolyTime x₁ encUnary encBits)
    (hext : ComputableInPolyTime (fun p : ℕ × List Bool => ext p.1 p.2)
      (encProd encUnary encBits) encBits) (n : ℕ) :
    WithinOraclePPTQueries n 2 (twoQueryRelationDistinguisher outLen x₀ x₁ ext) :=
  ⟨isOraclePPT_twoQueryRelationDistinguisher hout hx₀ hx₁ hext,
    isQueryBounded_twoQueryRelationDistinguisher outLen x₀ x₁ ext n []⟩

/-- Concrete collision break refuting `Game.IndistinguishableWithin` over `WithinOraclePPTQueries`
below `3 / 4`. -/
theorem test_precompose_collision_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (prfRealGameOn (fun _ w => decide (w.length ≤ 2))
            (fun k q => (fun _ _ => [true, false]) k
              ((fun _ (_ : List Bool) => ([] : List Bool)) k.length q)) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        WithinOraclePPTQueries (fun _ _ => 1 / 2) :=
  not_precompose_indistinguishableWithin_of_collision
    (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ (_ : List Bool) => ([] : List Bool)) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true]) (n := 2)
    (r := 2) (by decide) (by decide) (by decide) rfl (fun _ _ => by decide)
    (within_twoQueryRelation_fixed (fun _ => 2) (fun _ => [false]) (fun _ => [true])
      (fun _ y => y) (ComputableInPolyTime.const 2) (ComputableInPolyTime.const [false])
      (ComputableInPolyTime.const [true]) (ComputableInPolyTime.snd encUnary encBits) 2)
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Concrete extension break (`F k [true, false] = F k [true]`, `outLen = 1`) refuting
`Game.IndistinguishableWithin` below `1 / 2`. -/
theorem test_precompose_extension_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (prfRealGameOn (fun _ w => decide (0 < w.length))
            (fun k q => (fun _ w => w.take 1) k ((fun _ w => w) k.length q)) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (0 < w.length)) (fun _ => 1) A m))
        WithinOraclePPTQueries (fun _ _ => 1 / 4) :=
  not_precompose_indistinguishableWithin_of_extension
    (valid := fun _ w => decide (0 < w.length)) (encode := fun _ w => w) (outLen := fun _ => 1)
    (F := fun _ w => w.take 1) (x₀ := fun _ => [true]) (x₁ := fun _ => [true, false])
    (ext := fun _ y => y) (n := 1) (r := 2)
    (by decide) (by decide) (by decide) (fun _ _ => by simp) (fun _ _ => rfl)
    (within_twoQueryRelation_fixed (fun _ => 1) (fun _ => [true]) (fun _ => [true, false])
      (fun _ y => y) (ComputableInPolyTime.const 1) (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.const [true, false]) (ComputableInPolyTime.snd encUnary encBits) 1)
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-! ### 2. `RandomizedPrefixFree.Concrete` finite bounds, transfers, and collision breaks -/

/-- Non-vacuous finite `2 ^ (-2)` prefix-collision outer-measure check on a genuine `2`-query
program using `cachedIdealPrefixConflict_pow_two_prob_le` and
`isRandPrefixFreeEncoding_append_singleton`. -/
theorem test_cachedIdealPrefixConflict_pow_two :
    let program : WordOracleComp Unit Bool := do
      let _ ← ProbOracleComp.query ((), [false, false])
      let _ ← ProbOracleComp.query ((), [true, true])
      return true
    let valid : List Bool → Bool := fun w => decide (w.length = 2)
    let enc : {w : List Bool // valid w = true} → List (BitString 2) := fun m =>
      [fun i => m.val[i.val]'(by
        have h := m.property
        simp only [valid, decide_eq_true_eq] at h
        omega)]
    let rpf : BitString 2 → {w : List Bool // valid w = true} → List (BitString 2) :=
      fun k msg => enc msg ++ [k]
    let queries := (ProbComp.eval ((program.runState fun req =>
      cachedRandomFunctionOracle valid 2 req.2).run [])).map
      (fun result => (result.2.map Prod.fst).toFinset.subtype (fun w => valid w = true))
    (queries.bind fun s => (PMF.uniformOfFintype (BitString 2)).map (s, ·)).toOuterMeasure
      {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
        PrefixCompatible (rpf outcome.2 a) (rpf outcome.2 b)} ≤
      ((2 : ℕ).choose 2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 2 := by
  intro program valid enc rpf
  have hinj : Function.Injective enc := by
    intro a b hab
    have ha : a.val.length = 2 := by simpa [valid] using a.property
    have hb : b.val.length = 2 := by simpa [valid] using b.property
    have hget : (fun i : Fin 2 => a.val[i.val]'(by omega)) =
        (fun i : Fin 2 => b.val[i.val]'(by omega)) := by
      simpa [enc] using hab
    apply Subtype.ext
    refine List.ext_getElem (ha.trans hb.symm) fun i hi _ => ?_
    exact congrFun hget ⟨i, hi.trans_eq ha⟩
  have hbase : IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString 2))
      (fun k (m : List (BitString 2)) => m ++ [k]) ((2 : ℝ≥0∞) ^ 2)⁻¹ := by
    have h := isRandPrefixFreeEncoding_append_singleton (BitString 2)
    rw [show (Fintype.card (BitString 2) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 by
      simp [Fintype.card_bool, Fintype.card_fin]
      norm_num] at h
    exact h
  have hQ : program.IsQueryBounded 2 :=
    ((ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), [false, false])).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), [true, true])).bind fun _ => .pure _ 0).mono (by decide)
  exact cachedIdealPrefixConflict_pow_two_prob_le 2 valid (hbase.comp_injective hinj) 2 hQ

/-- Concrete finite `2 ^ (-2)` query-bounded randomized precomposition transfer via
`randomizedPrecomposition_indistinguishableWithin_pow_two`. -/
theorem test_randomizedPrecomposition_pow_two_finite :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 2)
          (fun _ q => decide (q.length = 2)) (fun _ key q => q ++ key)
          (fun _ _ => [true, false]) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (fun _ q => decide (q.length = 2)) (fun _ => 2) A n))
      WithinOraclePPTQueries
      (fun _ q => 2 * 1 + (q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 2) := by
  have hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (p.2.length = 2)) (encProd encUnary encBits) encBool := by
    fun_prop
  have heval : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2 ++ p.2.1) (encKeyedInput encBits) encBits := by
    have hsnd := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
    exact hsnd.snd'.bitsAppend hsnd.fst'
  have hrpf (n : ℕ) : IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList 2))
      (fun key (q : {w : List Bool // decide (w.length = 2) = true}) => q.val ++ key)
      (((2 : ℝ≥0) ^ 2 : ℝ≥0∞)⁻¹) := by
    refine ⟨fun _ q => ?_, fun {m₀ m₁} hne => ?_⟩
    · have hq := q.property
      simp only [decide_eq_true_eq] at hq
      intro hnil
      have hlen : (q.val ++ _).length = 0 := congrArg List.length hnil
      simp [hq] at hlen
    · have hm₀ := m₀.property; have hm₁ := m₁.property
      simp only [decide_eq_true_eq] at hm₀ hm₁
      have hempty : {key : List Bool | PrefixCompatible (m₀.val ++ key) (m₁.val ++ key)} = ∅ := by
        ext key
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hpc
        have hlen : (m₀.val ++ key).length = (m₁.val ++ key).length := by simp [hm₀, hm₁]
        rcases hpc with hp | hp
        · exact hne (Subtype.ext (List.append_cancel_right (hp.eq_of_length hlen)))
        · exact hne (Subtype.ext (List.append_cancel_right (hp.eq_of_length hlen.symm)).symm)
      rw [hempty]
      simp
  exact randomizedPrecomposition_indistinguishableWithin_pow_two
    (seed := fun _ => BitString.sampleList 2) (valid := fun _ q => decide (q.length = 2))
    (targetValid := fun _ w => decide (w.length = 4))
    (encode := fun _ key q => q ++ key) (outLen := fun _ => 2)
    (F := fun _ _ => [true, false]) (r := fun _ => 2) (δ := fun _ _ => 1)
    (by change IsPPTOn encUnary encBits (fun _ => BitString.sampleList 2); ppt)
    hvalid heval
    (ComputableInPolyTime.const 2) hrpf
    (fun _ key hkey q hq => by
      have hklen := BitString.length_of_mem_support_uniformList (by simpa using hkey)
      simp only [decide_eq_true_eq] at hq ⊢
      simp [hq, hklen])
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => Game.advantage_le_one _ _)

/-- Zero-randomness (`r = 0`) deterministic collision break against
`randomizedPrecompositionRealGame` over `WithinOraclePPTQueries`. -/
theorem test_randomizedPrecomposition_r0_collision_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 0)
            (fun _ w => decide (w.length ≤ 2)) (fun _ _ _ => [true])
            (fun _ _ => [false, true]) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        WithinOraclePPTQueries (fun _ _ => 1 / 2) :=
  not_randomizedPrecomposition_indistinguishableWithin_of_collision
    (seed := fun _ => BitString.sampleList 0) (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ _ _ => [true]) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true])
    (n := 2) (r := 2)
    (by decide) (by decide) (by decide) (fun _ _ => rfl) (fun _ _ _ _ => by decide)
    (within_twoQueryRelation_fixed (fun _ => 2) (fun _ => [false]) (fun _ => [true])
      (fun _ y => y) (ComputableInPolyTime.const 2) (ComputableInPolyTime.const [false])
      (ComputableInPolyTime.const [true]) (ComputableInPolyTime.snd encUnary encBits) 2)
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

/-- Probabilistic `50%` (`1`-bit seed) collision break refuting `Game.IndistinguishableWithin` below
`1 / 2 - 1 / 4 = 1 / 4`. -/
theorem test_randomizedPrecomposition_seedCollision_break :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval
          (randomizedPrecompositionRealGame (fun _ => BitString.sampleList 1)
            (fun _ w => decide (w.length ≤ 2))
            (fun _ key x => if key == [false] then [true] else x)
            (fun _ _ => [false, true]) A m))
        (fun A m => ProbComp.eval
          (prfIdealGameOn (fun _ w => decide (w.length ≤ 2)) (fun _ => 2) A m))
        WithinOraclePPTQueries (fun _ _ => 1 / 8) := by
  have hprob : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((ProbComp.eval (BitString.sampleList 1)).map fun key =>
      decide ((if key == [false] then [true] else [false]) =
        if key == [false] then [true] else [true])) true := by
    have hcard : (Finset.univ.filter fun f : Fin 1 → Bool =>
        List.ofFn f = [false]).card = 1 := by decide
    have hsingle : BitString.uniformList 1 [false] = (1 / 2 : ℝ≥0∞) := by
      have h := BitString.uniformList_map_apply id 1 [false]
      simp only [PMF.map_id, id_eq, hcard, Nat.cast_one] at h
      norm_num at h
      rw [one_div]
      exact h
    rw [BitString.eval_sampleList, PMF.map_apply]
    refine le_trans ?_ (le_tsum _ [false])
    simp [hsingle]
  exact not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    (seed := fun _ => BitString.sampleList 1) (valid := fun _ w => decide (w.length ≤ 2))
    (encode := fun _ key x => if key == [false] then [true] else x) (outLen := fun _ => 2)
    (F := fun _ _ => [false, true]) (x₀ := fun _ => [false]) (x₁ := fun _ => [true])
    (p := 1 / 2) (n := 2) (r := 2)
    (by decide) (by decide) (by decide) hprob
    (within_twoQueryRelation_fixed (fun _ => 2) (fun _ => [false]) (fun _ => [true])
      (fun _ y => y) (ComputableInPolyTime.const 2) (ComputableInPolyTime.const [false])
      (ComputableInPolyTime.const [true]) (ComputableInPolyTime.snd encUnary encBits) 2)
    (NNReal.coe_lt_coe.mp <| by
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num)

end CslibFrontierTests.Crypto.ConcretePrfPrecompRandomizedPrefixFree
