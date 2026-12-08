/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.RealGame
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerSwitch
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.BitString

/-!
# Multi-query bound for the PMAC0 inner mask

The PMAC0 inner mask samples its fair bits once per game. Replacing the induced
mask residue by a uniform residue costs at most `2⁻ⁿ` for the batch as a whole.
The uniform mask has pairwise collision bound `1/p`, as used in the PMAC0
comparison of [BonehShoup2023], v0.6, §7.3.3, printed p. 266.

## Main results

* `Cslib.Crypto.PRF.pmac0Mask_multiQueryGame_le`: the mask collision bound with one sampling error.
* `Cslib.Crypto.PRF.advantage_pmac0MaskInner_le`: the comparison with the ideal table on the
  canonical tagged words.
* `Cslib.Crypto.PRF.advantage_pmac0DigestInner_le`: the inner switch for the real game.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped ENNReal NNReal

private theorem closeTo_pmac0Mask_multiQueryGame (p ℓ width : ℕ → ℕ) (n : ℕ) [NeZero (p n)]
    (guess : ProbComp (List (List Bool))) :
    CloseTo
      (UHF.multiQueryGame pure (fun k _ => pmac0TaggedWordValid (p k) (ℓ k) (width k))
        (hashThenPRFWordHash (fun k => pmac0MaskKeyWidth (p k) k) width
          (pmac0MaskWordHash p ℓ width)) (fun _ => guess) n)
      (UHF.multiQueryGame pure (fun _ _ => pmac0TaggedWordValid (p n) (ℓ n) (width n))
        (fun _ _ (mask : ZMod (p n)) word => BitString.ofList (width n)
          (pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, word⟩)) (fun _ => guess) n)
      (1 / 2 ^ n) := by
  have hmask := (closeTo_uniform_pmac0MaskKey (p n) n).symm
  simp only [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp,
    Function.comp_def] at hmask
  simp only [UHF.multiQueryGame, Game.withSetup_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun ms _ => ?_
  have hwin := hmask.bind_left (fun mask => PMF.pure (decide
      (∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ pmac0TaggedWordValid (p n) (ℓ n) (width n) m = true ∧
        pmac0TaggedWordValid (p n) (ℓ n) (width n) m' = true ∧
        BitString.ofList (width n) (pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, m⟩) =
          BitString.ofList (width n) (pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, m'⟩))))
  simp only [PMF.bind_map, Function.comp_def, ZMod.val_natCast] at hwin
  simp only [hashThenPRFWordHash, pmac0MaskWordHash]
  convert hwin using 1
  congr 1

/-- At a prime modulus and a cap at most the modulus, the tagged word batch game has the
exact unordered-pair term plus one fair-bit sampling error. The binary residue fits in
the declared width. -/
theorem pmac0Mask_multiQueryGame_le (p ℓ width : ℕ → ℕ) (n Q : ℕ) [Fact (p n).Prime]
    (hcap : ℓ n ≤ p n) (hfit : p n ≤ 2 ^ width n) (guess : ProbComp (List (List Bool)))
    (hQ : ∀ ms ∈ (ProbComp.eval guess).support, ms.length ≤ Q) :
    UHF.multiQueryGame pure (fun k _ => pmac0TaggedWordValid (p k) (ℓ k) (width k))
      (hashThenPRFWordHash (fun k => pmac0MaskKeyWidth (p k) k) width
        (pmac0MaskWordHash p ℓ width)) (fun _ => guess) n true ≤
      ((Q.choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n := by
  let : NeZero (p n) := ⟨(Fact.out : (p n).Prime).ne_zero⟩
  have hp := (Fact.out : (p n).Prime).pos
  have hclose := closeTo_pmac0Mask_multiQueryGame p ℓ width n guess {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hclose
  refine hclose.trans (add_le_add ?_ le_rfl)
  let hash (mask : ZMod (p n)) (word : List Bool) :=
    BitString.ofList (width n) (pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, word⟩)
  have hcollision (m m' : List Bool) (hne : m ≠ m')
      (hm : pmac0TaggedWordValid (p n) (ℓ n) (width n) m = true)
      (hm' : pmac0TaggedWordValid (p n) (ℓ n) (width n) m' = true) :
      (PMF.uniformOfFintype (ZMod (p n))).toOuterMeasure
        {mask | hash mask m = hash mask m'} ≤ 1 / (p n : ℝ≥0∞) := by
    refine le_trans ?_
      (isUniversalHash_pmac0MaskedWord (p n) (ℓ n) (width n) hcap ⟨m, hm⟩ ⟨m', hm'⟩
        (fun h => hne (congrArg Subtype.val h)))
    apply PMF.toOuterMeasure_mono
    intro mask ⟨heq, _⟩
    have hleft := length_pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, m⟩ hp hfit
    have hright := length_pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, m'⟩ hp hfit
    exact BitString.ofList_injOn _ hleft hright heq
  have hdiv : ((1 / (p n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = 1 / (p n : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr hp.ne'), ENNReal.coe_one, ENNReal.coe_natCast]
  have hbound := UHF.succProbability_multiQueryGame_le_of_isUniversalHash pure
    (fun _ _ => pmac0TaggedWordValid (p n) (ℓ n) (width n)) (fun _ _ => hash)
    (fun _ => guess) n (Q := Q) (ε := 1 / p n)
    (fun _ _ m m' hne hm hm' => by simpa only [hdiv] using hcollision m m' hne hm hm')
    (fun _ _ => hQ)
  rw [← Game.coe_succProbability_ennreal]
  have hbound' := ENNReal.coe_le_coe.mpr hbound
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, hdiv] at hbound'
  simpa only [div_eq_mul_inv, one_mul] using hbound'

/-- The inner hash-then-PRF switch for the encoded PMAC0 mask. The real game samples
independent mask and PRF keys. Both games reject noncanonical queries, and the
ideal game memoizes random replies to canonical requests. The modulus must fit the
declared width and the PRF replies on encoded residues must fit the cap at the tested level.
The explicit wrapper is certified by `isOraclePPT_pmac0MaskReduction`. -/
theorem advantage_pmac0MaskInner_le {p ℓ width outLen : ℕ → ℕ}
    (F : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hF : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → (F key query).length ≤ outLen n)
    (hcap : ℓ n ≤ p n) (hfit : p n ≤ 2 ^ width n)
    (hQ : (A n []).IsQueryBounded Q) :
    let valid := fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)
    let keyLen := fun k => pmac0MaskKeyWidth (p k) k
    let H := pmac0MaskWordHash p ℓ width
    let B := hashThenPRFWordReduction keyLen outLen valid H A
    (Game.advantage (ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) : ℝ≥0∞) ≤
      (Game.advantage (ProbComp.eval (prfRealGame width F B n))
        (ProbComp.eval (prfIdealGame width outLen B n)) : ℝ≥0∞) +
        (((Q.choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n) := by
  intro valid keyLen H B
  have hImage (key word : List Bool) :=
    pmac0MaskWordHash_width_and_residue (ℓ := ℓ) hfit (Fact.out : (p n).Prime).pos key word
  have h := advantage_hashThenPRFWord_le_add_multiQuery (keyLen := keyLen) valid H F n
    (fun key word _ _ => (hImage key word).1)
    (fun key hashKey word hk _ _ => by
      obtain ⟨hwidth, hresidue⟩ := hImage hashKey word
      exact hF key _ hk hwidth hresidue) A
  have hc := pmac0Mask_multiQueryGame_le p ℓ width n Q hcap hfit
    (hashThenPRFWordIdealQueries outLen valid A (n, []))
    (fun _ => length_le_of_mem_support_hashThenPRFWordIdealQueries hQ)
  rw [← Game.coe_succProbability_ennreal] at hc
  exact (ENNReal.coe_le_coe.mpr h).trans (by
    rw [ENNReal.coe_add]
    exact add_le_add le_rfl hc)

/-- In the flat-word PMAC0 reduction, replacing the sampled affine mask and keyed inner
oracle by a uniform tagged table costs the inner PRF advantage plus the mask collision
and sampling losses. At most `Q` message queries produce at most `Q * ℓ n` tagged calls.
The compared games both run the same independently keyed outer evaluator.
Inner replies on encoded residues must supply the digest-width prefix. The bound covers
all block caps, including the over-cap case where either no queries occur or the pair
term already dominates the advantage. -/
theorem advantage_pmac0DigestInner_le
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length)
    (hfit : p n ≤ 2 ^ width n)
    (hQ : (A n []).IsQueryBounded Q) :
    let B := pmac0DigestReduction p ℓ width digestWidth outWidth outer A
    let valid := fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)
    let keyLen := fun k => pmac0MaskKeyWidth (p k) k
    let H := pmac0MaskWordHash p ℓ width
    let C := hashThenPRFWordReduction keyLen digestWidth valid H B
    (Game.advantage
      (ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
      (ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth B n)) : ℝ≥0∞) ≤
      (Game.advantage (ProbComp.eval (prfRealGame width inner C n))
        (ProbComp.eval (prfIdealGame width digestWidth C n)) : ℝ≥0∞) +
        ((((Q * ℓ n).choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n) := by
  intro B valid keyLen H C
  by_cases hcap : ℓ n ≤ p n
  · let cappedInner (key query : List Bool) := (inner key query).take (digestWidth n)
    have hprefix (key query : List Bool) (hk : key.length = n) (hq : query.length = width n)
        (hr : BitString.binaryValue query < p n) :
        digestWidth n ≤ (cappedInner key query).length := by
      simp [cappedInner, List.length_take, hinner key query hk hq hr]
    rw [eval_pmac0RealWordGame_congr_inner (inner' := cappedInner) outer A n hfit
      (fun _ _ _ _ _ => by simp [cappedInner, List.take_take])]
    rw [← eval_hashThenPRFWordRealGame_pmac0DigestReduction cappedInner outer A n hfit hprefix]
    rw [← eval_pmac0DigestReduction_idealRun p ℓ width digestWidth outWidth outer A n]
    rw [show prfRealGame width inner C n = prfRealGame width cappedInner C n from
      (prfRealGame_hashThenPRFWordReduction_take_reply
        keyLen width digestWidth valid H inner B n).symm]
    exact advantage_pmac0MaskInner_le cappedInner B n (Q * ℓ n)
      (fun _ _ _ _ _ => List.length_take_le _ _) hcap hfit
      (isQueryBounded_pmac0DigestReduction p ℓ width digestWidth outWidth outer hQ)
  by_cases hzero : Q = 0
  · subst Q
    let emptyOracle : Unit × List Bool → ProbComp (List Bool) := fun _ => pure []
    have hrun (oracle : Unit × List Bool → ProbComp (List Bool)) :
        ProbComp.eval ((A n []).run oracle) = ProbComp.eval ((A n []).run emptyOracle) :=
      hQ.eval_run_eq_of_zero oracle emptyOracle
    have hreal : ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n) =
        ProbComp.eval ((A n []).run emptyOracle) := by
      simp only [pmac0RealWordGame, ProbComp.eval_bind, hrun, PMF.bind_const]
    have hideal : ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth B n) =
        ProbComp.eval ((A n []).run emptyOracle) := by
      simp only [B, prfIdealGame, run_pmac0DigestReduction_randomFunctionOracle,
        ProbComp.eval_bind, hrun, PMF.bind_const]
    rw [hreal, hideal, Game.advantage_self, ENNReal.coe_zero]
    exact zero_le
  have hloss := one_le_pmac0MaskPairTerm_of_modulus_lt_cap
    (Fact.out : (p n).Prime).pos (Nat.lt_of_not_ge hcap) (Nat.pos_of_ne_zero hzero)
  have hadv :
      (Game.advantage
        (ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
        (ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth B n)) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast Game.advantage_le_one _ _
  exact hadv.trans (hloss.trans (le_add_left (le_add_right le_rfl)))

end Cslib.Crypto.PRF
