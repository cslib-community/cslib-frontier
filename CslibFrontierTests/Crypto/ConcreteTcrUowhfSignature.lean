/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.NaorYungUOWHF.Concrete
import CslibFrontier.Crypto.Computational.TCRSignature.Concrete
import CslibFrontierTests.Crypto.KeyedHashFixture
import CslibFrontier.Tactic.PPT

/-!
# Tests for concrete-security reductions and sharpness attacks on TCR, Naor–Yung, and signatures

Standalone private regression suite exercising concrete finite-parameter bounds, PPT certificates,
and `Game.SuccWithin.not_of_lt` refutations (never instantiating `Game.SuccWithin` with asymptotic
`IsPPT` / `IsOraclePPT` and introducing no refutable hypotheses):

1. `TargetCollisionResistant.Concrete`: `WithinMsgLen`, tree-capacity overflow sharpness via
   `treeOverflowFinder` and generalized `fixedTreeOverflowFinder 2`, `targetedPairHash` CR-vs-TCR
   separation (including the exact `0` bound at `n = 0` and `1 / 4` bound vs. `= 1` break at
   `n = 3`), and `xorTargetHash id` TCR-vs-eTCR separation (`= 0` vs. `= 1` at `n = 2`).
2. `NaorYungUOWHF.Concrete`: invertibility sharpness (`naorYungStepInvertBreak`) on `id` and
   `bitComplement` (`≥ 7 / 8` at `n = 1`), and non-injectivity sharpness
   (`naorYungStepHeadFlipFinder`, `= 1` at `n = 2`).
3. `TCRSignature.Concrete`: `pairReuseIndexedForger` / `WordSignatureScheme.fixedPairForger` against
   `zeroKeyedHashFamily` (`= 1`) and `halfCollideHashFamily` (`= 1 / 2`), and
   `fixedKeyTargetedForger` against `fixedKeyHashSign echoOneTimeSig targetedPairHashFamily` (`= 1`
   at both `n = 0` and `n = 2`), using a minimal local echo signature fixture.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteTcrUowhfSignature

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. TargetCollisionResistant.Concrete -/

private def dummyCompression (_ : ℕ) (_ _ : List Bool) : List Bool := []

private example (n : ℕ) :
    TargetCollisionFinder.WithinMsgLen (fun m => m) n (n, n)
      { choose := fun m => pure (List.replicate m false, [])
        find := fun _ _ K => pure K } := by
  refine ⟨fun choice hchoice => ?_, fun choice _ K hK m₁ hm₁ => ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm₁
    subst hm₁
    exact (BitString.length_of_mem_support_uniformList hK).le

private example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => (j + 1) * id j)
            (uowhfTreeHash dummyCompression id (fun j => j + 1)) (fun _ _ => true) A m))
        (fun _ (_ : Unit) A => A = treeOverflowFinder) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.SuccWithin.not_of_lt 2 () treeOverflowFinder rfl <| by
    rw [succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one]
    norm_num

private example :
    (fixedTreeOverflowFinder 2).IsPPT ∧
      ¬ Game.SuccWithin
          (fun A m => ProbComp.eval
            (targetCollisionGame (fun j => (j + 1) * id j)
              (uowhfTreeHash dummyCompression id (fun j => j + 1)) (fun _ _ => true) A m))
          (fun _ (_ : Unit) A => A = fixedTreeOverflowFinder 2) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨isPPT_fixedTreeOverflowFinder 2,
    Game.SuccWithin.not_of_lt 2 () (fixedTreeOverflowFinder 2) rfl <| by
      rw [succProbability_targetCollisionGame_uowhfTreeHash_fixedOverflow_eq_one]
      norm_num⟩

private example (A : TargetCollisionFinder) :
    Game.succProbability
        (ProbComp.eval
          (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A 0)) = 0 ∧
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A 3)) ≤
        (1 / 4 : ℝ≥0) := by
  have hwithin := succWithin_targetCollisionGame_targetedPairHash (fun _ (_ : Unit) _ => True)
  refine ⟨le_antisymm (by simpa using hwithin 0 () A trivial) zero_le, ?_⟩
  have h3 := hwithin 3 () A trivial
  have hnum : (if (3 : ℕ) = 0 then 0 else (2 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) = 1 / 4 := by norm_num
  exact h3.trans_eq hnum

private example :
    Probability.IsPPT (encProd encBits encBits) targetedPairCollisionFinder ∧
      ¬ Game.SuccWithin
          (fun C m => ProbComp.eval
            (collisionGame targetedPairHash (fun j x => x.length == j) C m))
          (fun _ (_ : Unit) C => C = targetedPairCollisionFinder) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨isPPT_targetedPairCollisionFinder,
    Game.SuccWithin.not_of_lt 3 () targetedPairCollisionFinder rfl <| by
      rw [succProbability_collisionGame_targetedPairHash_eq_one (by decide : 1 ≤ 3)]
      norm_num⟩

private example :
    Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame id (xorTargetHash id) (fun m x => x.length == m) A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      flipPairEnhancedAdversary.IsPPT ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame id (xorTargetHash id) (fun j x => x.length == j) E m))
          (fun _ (_ : Unit) E => E = flipPairEnhancedAdversary) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨succWithin_targetCollisionGame_xorTargetHash_id _,
    isPPT_flipPairEnhancedAdversary,
    Game.SuccWithin.not_of_lt 2 () flipPairEnhancedAdversary rfl <| by
      rw [succProbability_enhancedTargetCollisionGame_xorTargetHash_id_eq_one (by decide : 1 ≤ 2)]
      norm_num⟩

/-! ### 2. NaorYungUOWHF.Concrete -/

private def bitComplement (w : List Bool) : List Bool :=
  w.map Bool.not

private theorem computableInPolyTime_bitComplement :
    ComputableInPolyTime bitComplement encBits encBits :=
  ComputableInPolyTime.bitsMapWithInput (.id') (by polytime)

private theorem length_bitComplement (w : List Bool) : (bitComplement w).length = w.length := by
  simp [bitComplement]

private theorem bitComplement_involutive (w : List Bool) : bitComplement (bitComplement w) = w := by
  have hnot : Bool.not ∘ Bool.not = id := funext Bool.not_not
  simp [bitComplement, List.map_map, hnot]

private example :
    (7 / 8 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (fun m => m + 2) (naorYungStep id)
            (fun m w => w.length == m + 2) (naorYungStepInvertBreak id id) 1)) := by
  have h := succProbability_targetCollisionGame_naorYungStep_invertBreak_ge
    (f := id) (inv := id) (n := 1) fun y hy => ⟨rfl, hy⟩
  have hval : (7 / 8 : ℝ≥0) ≤ 1 - 1 / (2 ^ (1 + 2) : ℝ≥0) := by
    rw [le_tsub_iff_right (div_le_one_of_le₀ (by norm_num) zero_le)]
    norm_num
  exact hval.trans h

private example :
    (naorYungStepInvertBreak bitComplement bitComplement).IsPPT ∧
      ¬ Game.SuccWithin
          (fun A m => ProbComp.eval
            (targetCollisionGame (fun j => j + 2) (naorYungStep bitComplement)
              (fun j w => w.length == j + 2) A m))
          (fun _ (_ : Unit) A => A = naorYungStepInvertBreak bitComplement bitComplement)
          (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨isPPT_naorYungStepInvertBreak computableInPolyTime_bitComplement
      computableInPolyTime_bitComplement,
    Game.SuccWithin.not_of_lt 1 () (naorYungStepInvertBreak bitComplement bitComplement) rfl <| by
      have h := succProbability_targetCollisionGame_naorYungStep_invertBreak_ge
        (f := bitComplement) (inv := bitComplement) (n := 1)
        (fun y hy => ⟨bitComplement_involutive y, (length_bitComplement y).trans hy⟩)
      exact lt_of_lt_of_le (by rw [lt_tsub_iff_right]; norm_num) h⟩

private def zeroHead (w : List Bool) : List Bool :=
  match w with
  | [] => []
  | _ :: xs => false :: xs

private example :
    naorYungStepHeadFlipFinder.IsPPT ∧
      ¬ Game.SuccWithin
          (fun A m => ProbComp.eval
            (targetCollisionGame (fun j => j + 2) (naorYungStep zeroHead)
              (fun j w => w.length == j + 2) A m))
          (fun _ (_ : Unit) A => A = naorYungStepHeadFlipFinder) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨isPPT_naorYungStepHeadFlipFinder,
    Game.SuccWithin.not_of_lt 2 () naorYungStepHeadFlipFinder rfl <| by
      rw [succProbability_targetCollisionGame_naorYungStep_headFlip_eq_one (f := zeroHead) rfl]
      norm_num⟩

/-! ### 3. TCRSignature.Concrete -/

/-- Minimal deterministic echo `SignatureScheme` with empty keys (`verify _ msg sig := sig == msg`),
distinct from `lengthOneTime` in `CslibFrontierTests.Crypto.TCRSignature`. -/
private noncomputable def echoOneTimeSig : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

private theorem echoOneTimeSig_sigBound (H : KeyedHashFamily) (n : ℕ)
    (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (echoOneTimeSig.keyGen (TCRSignature.otsParam H n))).support)
    (msg : List Bool) (hmsg : msg.length = TCRSignature.otsParam H n)
    (ots : List Bool) (hots : ots ∈ (ProbComp.eval (echoOneTimeSig.sign keys.2 msg)).support) :
    ots.length ≤ TCRSignature.otsParam H n := by
  simp only [echoOneTimeSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hots
  subst hots
  exact hmsg.le

private example :
    let rb : ℕ → ℕ := fun n => 2 * n + 1 + TCRSignature.otsParam zeroKeyedHashFamily n
    let F := TCRSignature.pairReuseIndexedForger [false] [true] rb
    Probability.IsOraclePPT encIndexedSignedMessage F ∧
      (∀ m pk, (F m pk).IsQueryBounded 1) ∧
      ¬ Game.SuccWithin
          (fun A m => ProbComp.eval
            ((TCRSignature.scheme echoOneTimeSig zeroKeyedHashFamily).indexedEufCmaGame A m))
          (fun _ (_ : Unit) A => A = F) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let rb : ℕ → ℕ := fun n => 2 * n + 1 + TCRSignature.otsParam zeroKeyedHashFamily n
  let F := TCRSignature.pairReuseIndexedForger [false] [true] rb
  have hbound : ComputableInPolyTime rb encUnary encUnary := by
    have := TCRSignature.computableInPolyTime_otsParam zeroKeyedHashFamily
    polytime [rb]
  refine ⟨TCRSignature.isOraclePPT_pairReuseIndexedForger [false] [true] hbound,
    fun m pk => TCRSignature.isQueryBounded_pairReuseIndexedForger _ _ _ m pk,
    Game.SuccWithin.not_of_lt 2 () F rfl ?_⟩
  have hge := TCRSignature.succProbability_indexedEufCmaGame_pairReuse_ge echoOneTimeSig
    zeroKeyedHashFamily (by decide : ([false] : List Bool) ≠ [true]) rb
    (TCRSignature.otsParam zeroKeyedHashFamily) 2
    (echoOneTimeSig_sigBound zeroKeyedHashFamily 2) (by dsimp only [rb]; simp)
  have hcol : TCRSignature.keyedHashCollisionProb zeroKeyedHashFamily 2 [false] [true] = 1 := by
    simp [TCRSignature.keyedHashCollisionProb]
  exact lt_of_lt_of_le (by norm_num) (hcol ▸ hge)

private def halfCollideHashFamily : KeyedHashFamily where
  keyLen _ := 1
  digestLen n := n + 1
  eval n k m :=
    if k.take 1 == [true] then List.replicate (n + 1) false
    else m.headD false :: List.replicate n false
  keyLen_polyTime := .const 1
  digestLen_polyTime := by polytime
  le_digestLen _ := Nat.le_succ _
  polyTime := by polytime
  length_eq n _ _ _ := by split_ifs <;> simp

private theorem keyedHashCollisionProb_halfCollide :
    TCRSignature.keyedHashCollisionProb halfCollideHashFamily 1 [false] [true] = 1 / 2 := by
  have hunif : BitString.uniformList 1 ([true]) = (1 / 2 : ℝ≥0∞) := by
    rw [BitString.uniformList, PMF.map_apply, tsum_eq_single (fun _ => true)]
    · split_ifs with hc
      · rw [PMF.uniformOfFintype_apply]
        norm_num
      · exact absurd rfl hc
    · intro r hr
      have hne : ([true] : List Bool) ≠ List.ofFn r := fun heq =>
        hr (List.ofFn_injective (by simpa using heq.symm))
      simp only [hne, ↓reduceIte]
  simp only [TCRSignature.keyedHashCollisionProb, PMF.bind_apply, PMF.pure_apply,
    halfCollideHashFamily]
  rw [tsum_eq_single ([true] : List Bool)]
  · simp [hunif, ENNReal.toNNReal_ofNat]
  · intro k hk
    by_cases hlen : k.length = 1
    · rcases List.exists_cons_of_length_eq_add_one hlen with ⟨b, bs, rfl⟩
      rcases List.length_eq_zero_iff.mp (by simpa using hlen) with rfl
      cases b
      · simp
      · exact absurd rfl hk
    · have hz : BitString.uniformList 1 k = 0 :=
        Classical.byContradiction fun hne => hlen (BitString.length_of_mem_support_uniformList hne)
      simp [hz]

private example :
    let rb : ℕ → ℕ := fun n => 3 + TCRSignature.otsParam halfCollideHashFamily n
    let F := WordSignatureScheme.fixedPairForger rb [false] [true]
    Probability.IsOraclePPT (encProd encBits encBits) F ∧
      (∀ m pk, (F m pk).IsQueryBounded 1) ∧
      ¬ Game.SuccWithin
          (fun A m => ProbComp.eval
            ((TCRSignature.wordScheme echoOneTimeSig halfCollideHashFamily).eufCmaGame A m))
          (fun _ (_ : Unit) A => A = F) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  let rb : ℕ → ℕ := fun n => 3 + TCRSignature.otsParam halfCollideHashFamily n
  let F := WordSignatureScheme.fixedPairForger rb [false] [true]
  have hbound : ComputableInPolyTime rb encUnary encUnary := by
    have := TCRSignature.computableInPolyTime_otsParam halfCollideHashFamily
    polytime [rb]
  refine ⟨WordSignatureScheme.isOraclePPT_fixedPairForger hbound [false] [true],
    fun m pk => WordSignatureScheme.isQueryBounded_fixedPairForger _ _ _ m pk,
    Game.SuccWithin.not_of_lt 1 () F rfl ?_⟩
  have hge := TCRSignature.succProbability_wordScheme_eufCmaGame_pairReuse_ge echoOneTimeSig
    halfCollideHashFamily (by decide : ([false] : List Bool) ≠ [true]) rb
    (TCRSignature.otsParam halfCollideHashFamily) 1
    (echoOneTimeSig_sigBound halfCollideHashFamily 1)
    (by dsimp only [rb]; simp [halfCollideHashFamily])
  exact lt_of_lt_of_le (by rw [keyedHashCollisionProb_halfCollide]; norm_num) hge

private example (n : ℕ) :
    let rb := TCRSignature.otsParam TCRSignature.targetedPairHashFamily
    let F := TCRSignature.fixedKeyTargetedForger rb
    Probability.IsOraclePPT (encProd encBits encBits) F ∧
      (∀ m pk, (F m pk).IsQueryBounded 1) ∧
      ¬ Game.SuccWithin
          (fun A m => ProbComp.eval
            ((TCRSignature.fixedKeyHashSign echoOneTimeSig
              TCRSignature.targetedPairHashFamily).eufCmaGame A m))
          (fun _ (_ : Unit) A => A = F) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let rb := TCRSignature.otsParam TCRSignature.targetedPairHashFamily
  let F := TCRSignature.fixedKeyTargetedForger rb
  refine ⟨TCRSignature.isOraclePPT_fixedKeyTargetedForger
      (TCRSignature.computableInPolyTime_otsParam TCRSignature.targetedPairHashFamily),
    fun m pk => TCRSignature.isQueryBounded_fixedKeyTargetedForger _ m pk,
    Game.SuccWithin.not_of_lt n () F rfl ?_⟩
  rw [TCRSignature.succProbability_fixedKeyHashSign_targetedPairHash_eq_one echoOneTimeSig rb n
    (echoOneTimeSig_sigBound TCRSignature.targetedPairHashFamily n)]
  norm_num

end CslibFrontierTests.Crypto.ConcreteTcrUowhfSignature
