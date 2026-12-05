/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
import CslibFrontier.Crypto.Computational.NaorYungUOWHF.Concrete
import CslibFrontier.Crypto.Computational.TCRSignature.Concrete
import CslibFrontierTests.Crypto.KeyedHashFixture

/-!
# Tests for concrete-security reductions and sharpness attacks on TCR, Naor–Yung, and signatures

Exercises:
1. `TargetCollisionResistant.Concrete`: CR/eTCR/TCR transfers, `WithinMsgLen`, tree-capacity
   overflow sharpness (`treeOverflowFinder`, `fixedTreeOverflowFinder`), `targetedPairHash`
   CR-vs-TCR separation at `n = 3`, and `xorMaskHash` TCR-vs-eTCR separation at `n = 2`.
2. `NaorYungUOWHF.Concrete`: end-to-end `naorYungHashInverter` PPT certificate and transfer,
   invertibility sharpness (`naorYungStepInvertBreak`) on `id` and bitwise complement (`≥ 7 / 8`
   at `n = 1`), and non-injectivity sharpness (`naorYungStepHeadFlipFinder`, `= 1` at `n = 2`).
3. `TCRSignature.Concrete`: `pairReuseIndexedForger` / `pairReuseWordForger` against both
   `zeroKeyedHashFamily` (`= 1`) and a 1-bit `halfCollideHashFamily` (`≥ 1 / 2`), and
   `fixedKeyTargetedForger` against `fixedKeyHashSign testOneTimeScheme targetedPairHashFamily`
   (`= 1` at `n = 2`).
-/

namespace CslibFrontierTests.Crypto.ConcreteTcrUowhfSignature

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. TargetCollisionResistant.Concrete -/

private def dummyCompression (_ : ℕ) (_ _ : List Bool) : List Bool := []

example :
    TargetCollisionFinder.IsPPT
      { choose := fun n => pure (List.replicate n false, [])
        find := fun _ m _ => pure m } := by
  refine ⟨?_, ?_⟩
  · ppt
  · ppt

example (A : TargetCollisionFinder) (hA : A.IsPPT) :
    Probability.IsPPT (encProd encBits encBits) A.toCollisionFinder :=
  hA.toCollisionFinder

example (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (A : TargetCollisionFinder) (n : ℕ) :
    ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n) =
      ProbComp.eval (collisionGame H valid A.toCollisionFinder n) :=
  eval_targetCollisionGame_toCollisionFinder_eq H valid A n

example (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    {R : Type} (W : ℕ → R → CollisionFinder → Prop) {ε : ℕ → R → ℝ≥0}
    (hCR : Game.SuccWithin (fun C n => ProbComp.eval (collisionGame H valid C n)) W ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A n))
      (fun n r A => W n r A.toCollisionFinder) ε :=
  succWithin_targetCollisionGame_of_collision_of_reduction hCR (fun _ r => r) fun _ _ _ h => h

example {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {R : Type} (W : ℕ → R → EnhancedTargetCollisionFinder → Prop) {ε : ℕ → R → ℝ≥0}
    (hETCR : Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen H valid E n)) W ε) :
    Game.SuccWithin (fun A n => ProbComp.eval (targetCollisionGame keyLen H valid A n))
      (fun n r A => W n r A.toEnhancedFinder) ε :=
  succWithin_targetCollisionGame_of_enhanced_of_reduction hETCR (fun _ r => r) fun _ _ _ h => h

example {keyLen : ℕ → ℕ} {H : ℕ → List Bool → List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    {R : Type} (W : ℕ → R → TargetCollisionFinder → Prop) {ε : ℕ → R → ℝ≥0}
    (hTCR : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame keyLen H valid T n)) W ε) :
    Game.SuccWithin
      (fun E n => ProbComp.eval (enhancedTargetCollisionGame keyLen (appendKeyHash H) valid E n))
      (fun n r E => W n r E.toTargetFinder) ε :=
  succWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction hTCR
    (fun _ r => r) fun _ _ _ h => h

example (n : ℕ) :
    TargetCollisionFinder.WithinMsgLen (fun m => m) n (n, 0)
      { choose := fun m => pure (List.replicate m false, [])
        find := fun _ _ _ => pure [] } := by
  refine ⟨fun choice hchoice => ?_, fun choice _ _ _ m₁ hm₁ => ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm₁
    subst hm₁
    simp

example :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * id m)
          (uowhfTreeHash dummyCompression id (fun m => m + 1))
          (fun _ _ => true) treeOverflowFinder 2)) = 1 :=
  succProbability_targetCollisionGame_uowhfTreeHash_overflow_eq_one
    dummyCompression id (fun m => m + 1) 2

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => (j + 1) * id j)
            (uowhfTreeHash dummyCompression id (fun j => j + 1)) (fun _ _ => true) A m))
        (fun _ (_ : Unit) A => A = treeOverflowFinder) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_targetCollisionGame_uowhfTreeHash_of_overflow
    dummyCompression id (fun m => m + 1) 2 () rfl (by norm_num)

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => (j + 1) * id j)
            (uowhfTreeHash dummyCompression id (fun j => j + 1)) (fun _ _ => true) A m))
        (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_targetCollisionGame_uowhfTreeHash_fixedOverflow
    dummyCompression id (fun m => m + 1) () isPPT_fixedTreeOverflowFinder (by norm_num)

example :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A n))
      (fun _ (_ : Unit) A => A.IsPPT)
      (fun n _ => if n = 0 then 1 else (2 : ℝ≥0) / (2 ^ n : ℝ≥0)) :=
  succWithin_targetCollisionGame_targetedPairHash _

example : ((if (3 : ℕ) = 0 then 1 else (2 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) : ℝ≥0) = 1 / 4 := by
  norm_num

example :
    Game.succProbability
      (ProbComp.eval
        (collisionGame targetedPairHash (fun m x => x.length == m)
          targetedPairCollisionFinder 3)) = 1 :=
  succProbability_collisionGame_targetedPairHash_eq_one (by decide : 1 ≤ 3)

example :
    ¬ Game.SuccWithin
        (fun C m => ProbComp.eval
          (collisionGame targetedPairHash (fun j x => x.length == j) C m))
        (fun _ (_ : Unit) C => Probability.IsPPT (encProd encBits encBits) C)
        (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_succWithin_collisionGame_targetedPairHash (by decide : 1 ≤ 3) ()
    isPPT_targetedPairCollisionFinder (by norm_num)

example :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame id xorMaskHash (fun m x => x.length == m) A n))
      (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => 0) :=
  succWithin_targetCollisionGame_xorMaskHash _

example :
    ¬ Game.SuccWithin
        (fun E m => ProbComp.eval
          (enhancedTargetCollisionGame id xorMaskHash (fun j x => x.length == j) E m))
        (fun _ (_ : Unit) E => E.IsPPT) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_enhancedTargetCollisionGame_xorMaskHash (by decide : 1 ≤ 2) ()
    isPPT_flipPairEnhancedAdversary (by norm_num)

/-! ### 2. NaorYungUOWHF.Concrete -/

/-- Bitwise complement permutation used to test `naorYungStepInvertBreak` on a non-identity map. -/
def bitComplement (w : List Bool) : List Bool :=
  w.map Bool.not

theorem computableInPolyTime_bitComplement :
    ComputableInPolyTime bitComplement encBits encBits :=
  ComputableInPolyTime.bitsMapWithInput (.id') (by polytime)

theorem length_bitComplement (w : List Bool) : (bitComplement w).length = w.length := by
  simp [bitComplement]

theorem bitComplement_involutive (w : List Bool) : bitComplement (bitComplement w) = w := by
  have hnot : Bool.not ∘ Bool.not = id := funext Bool.not_not
  simp [bitComplement, List.map_map, hnot]

example (A : TargetCollisionFinder) (hA : A.IsPPT) :
    Probability.IsPPT encBits (naorYungHashInverter id (fun _ => 1) A) :=
  isPPT_naorYungHashInverter ComputableInPolyTime.id' (.const 1) hA

example {R : Type} (W : ℕ → R → Inverter → Prop) {ε : ℕ → R → ℝ≥0}
    (hInv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame id I m)) W ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep id)
          (fun m w => w.length == m + 2) A n))
      (fun n r A => W (n + 2) r (naorYungStepInverter id A))
      (fun n r => ε (n + 2) r) :=
  succWithin_targetCollisionGame_naorYungStep_of_reduction
    (fun _ => rfl) Function.bijective_id hInv (fun _ r => r) fun _ _ _ h => h

example {f : List Bool → List Bool} (hf_len : ∀ w, (f w).length = w.length)
    (hf_bij : Function.Bijective f)
    (hf : ComputableInPolyTime f encBits encBits)
    (hInv : Game.SuccWithin (fun I m => ProbComp.eval (inversionGame f I m))
      (fun _ (_ : Unit) I => Probability.IsPPT encBits I) (fun _ _ => (1 / 4 : ℝ≥0))) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame (naorYungHash hf).keyLen (naorYungHash hf).eval
          (fun _ _ => true) A n))
      (fun n (_ : Unit) A =>
        1 ≤ n ∧ A.WithinMsgLen (naorYungHash hf).keyLen n (1, 2 ^ n - 1) ∧ A.IsPPT)
      (fun n _ =>
        (dyadicSize ((n + 1) * 1) : ℝ≥0) * (dyadicSize (n + 1) : ℝ≥0) * (1 / 4 : ℝ≥0)) :=
  succWithin_targetCollisionGame_naorYungHash_of_reduction hf hf_len hf_bij
    (maxBlocks := fun _ => 1) (fun n hn => ⟨le_rfl, Nat.one_lt_two_pow (by omega)⟩)
    hInv (fun _ _ => ()) fun _ _ _ ⟨hn, hlen, hA⟩ =>
      ⟨hn, hlen, isPPT_naorYungHashInverter hf (.const 1) hA⟩

example :
    (7 / 8 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval
          (targetCollisionGame (fun m => m + 2) (naorYungStep id)
            (fun m w => w.length == m + 2) (naorYungStepInvertBreak id id) 1)) := by
  have h := succProbability_targetCollisionGame_naorYungStep_invertBreak_ge
    (f := id) (inv := id) (n := 1) (by simp) fun y hy => ⟨rfl, hy⟩
  have hval : (7 / 8 : ℝ≥0) ≤ 1 - 1 / (2 ^ (1 + 2) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub]
    · push_cast
      norm_num
    · rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
  exact hval.trans h

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => j + 2) (naorYungStep bitComplement)
            (fun j w => w.length == j + 2) A m))
        (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_targetCollisionGame_naorYungStep_of_invertible
    (f := bitComplement) (inv := bitComplement) (n := 1) ()
    (by simp [length_bitComplement])
    (fun y hy => ⟨bitComplement_involutive y, (length_bitComplement y).trans hy⟩)
    (isPPT_naorYungStepInvertBreak computableInPolyTime_bitComplement
      computableInPolyTime_bitComplement)
    (by rw [lt_tsub_iff_right]; norm_num)

/-- Non-injective test map that resets the first bit to `false`. -/
def zeroHead (w : List Bool) : List Bool :=
  match w with
  | [] => []
  | _ :: xs => false :: xs

example :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => m + 2) (naorYungStep zeroHead)
          (fun m w => w.length == m + 2) naorYungStepHeadFlipFinder 2)) = 1 :=
  succProbability_targetCollisionGame_naorYungStep_headFlip_eq_one (f := zeroHead) (n := 2) rfl

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          (targetCollisionGame (fun j => j + 2) (naorYungStep zeroHead)
            (fun j w => w.length == j + 2) A m))
        (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_targetCollisionGame_naorYungStep_of_headCollision
    (f := zeroHead) (n := 2) () rfl isPPT_naorYungStepHeadFlipFinder (by norm_num)

/-! ### 3. TCRSignature.Concrete -/

/-- Minimal deterministic length-checking `SignatureScheme` for concrete signature tests. -/
noncomputable def testOneTimeScheme : SignatureScheme where
  keyGen n := pure (List.replicate n false, List.replicate n false)
  sign _ msg := pure msg
  verify pk msg sig := (pk.length == msg.length) && (sig.length == msg.length)
  keyGen_ppt :=
    (((ComputableInPolyTime.bitsReplicate false).prod
      (ComputableInPolyTime.bitsReplicate false)).of_enc_eq fun _ => rfl).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by
    let encRest := encProd encBits encBits
    have hpkLen :=
      (ComputableInPolyTime.fst encBits encRest).trans ComputableInPolyTime.length_bits
    have hrest := ComputableInPolyTime.snd encBits encRest
    have hmsgLen := hrest.fst'.trans ComputableInPolyTime.length_bits
    have hsigLen := hrest.snd'.trans ComputableInPolyTime.length_bits
    exact ((hpkLen.unary_beq hmsgLen).bool_and'
      (hsigLen.unary_beq hmsgLen)).of_enc_eq fun _ => rfl
  verify_sign n keys hkeys msg hmsg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsig
    subst hkeys
    subst hsig
    simp [hmsg]

private theorem testOneTimeScheme_sigBound (H : KeyedHashFamily) (n : ℕ)
    (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (testOneTimeScheme.keyGen (TCRSignature.otsParam H n))).support)
    (msg : List Bool) (hmsg : msg.length = TCRSignature.otsParam H n)
    (ots : List Bool) (hots : ots ∈ (ProbComp.eval (testOneTimeScheme.sign keys.2 msg)).support) :
    ots.length ≤ TCRSignature.otsParam H n := by
  simp only [testOneTimeScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hots
  subst hots
  exact hmsg.le

example (H : KeyedHashFamily)
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (testOneTimeScheme.eufOneTimeGame F m))
      (fun _ (_ : Unit) F => Probability.IsOraclePPT (encProd encBits encBits) F)
      (fun _ _ => (1 / 8 : ℝ≥0)))
    (hH : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      (fun _ (_ : Unit) T => T.IsPPT) (fun _ _ => (1 / 8 : ℝ≥0))) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        ((TCRSignature.scheme testOneTimeScheme H).indexedEufCmaGame A n))
      (fun _ (_ : Unit) A =>
        ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
          (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ),
          (∀ (input : ℕ × List Bool) (State : Type)
            (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
            (OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
                (encIndexedSignedMessage <$> A input.1 input.2)).run s =
            (OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
                (machine.runOracle
                  (c * ((encProd encUnary encBits input).length + 1) ^ d)
                  (encProd encUnary encBits input))).run s) ∧
          Probability.IsOraclePPT (encProd encBits encBits)
            (TCRSignature.oneTimeForger H (TCRSignature.otsParam H) machine c d) ∧
          (TCRSignature.tcrAdversary testOneTimeScheme H machine c d).IsPPT)
      (fun _ _ => (1 / 8 : ℝ≥0) + 1 / 8) :=
  TCRSignature.succWithin_indexedEufCmaGame_tcrSignature_of_reduction testOneTimeScheme H
    (TCRSignature.otsParam H) (testOneTimeScheme_sigBound H) hS hH (fun _ _ => ()) (fun _ _ => ())
    fun _ _ _ h => h

example :
    TCRSignature.keyedHashCollisionProb zeroKeyedHashFamily 2 [false] [true] = 1 := by
  simp [TCRSignature.keyedHashCollisionProb]

example :
    Probability.IsOraclePPT encIndexedSignedMessage
      (TCRSignature.pairReuseIndexedForger [false] [true]
        (fun n => 2 * n + 1 + TCRSignature.otsParam zeroKeyedHashFamily n)) := by
  have hbound : ComputableInPolyTime
      (fun n => 2 * n + 1 + TCRSignature.otsParam zeroKeyedHashFamily n) encUnary encUnary := by
    have := TCRSignature.computableInPolyTime_otsParam zeroKeyedHashFamily
    polytime
  exact TCRSignature.isOraclePPT_pairReuseIndexedForger [false] [true] hbound

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          ((TCRSignature.scheme testOneTimeScheme zeroKeyedHashFamily).indexedEufCmaGame A m))
        (fun _ (_ : Unit) A =>
          Probability.IsOraclePPT encIndexedSignedMessage A ∧
          ∀ m pk, (A m pk).IsQueryBounded 1)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let rb : ℕ → ℕ := fun n => 2 * n + 1 + TCRSignature.otsParam zeroKeyedHashFamily n
  have hbound : ComputableInPolyTime rb encUnary encUnary := by
    have := TCRSignature.computableInPolyTime_otsParam zeroKeyedHashFamily
    polytime [rb]
  have hcol :
      (1 / 2 : ℝ≥0) < TCRSignature.keyedHashCollisionProb zeroKeyedHashFamily 2 [false] [true] := by
    have h1 : TCRSignature.keyedHashCollisionProb zeroKeyedHashFamily 2 [false] [true] = 1 := by
      simp [TCRSignature.keyedHashCollisionProb]
    rw [h1]
    norm_num
  exact TCRSignature.not_succWithin_indexedEufCmaGame_pairReuse testOneTimeScheme
    zeroKeyedHashFamily (by decide : ([false] : List Bool) ≠ [true]) rb
    (TCRSignature.otsParam zeroKeyedHashFamily) (n := 2) ()
    (testOneTimeScheme_sigBound zeroKeyedHashFamily 2) (by dsimp only [rb]; simp)
    ⟨TCRSignature.isOraclePPT_pairReuseIndexedForger [false] [true] hbound,
      fun m pk => TCRSignature.isQueryBounded_pairReuseIndexedForger _ _ _ m pk⟩
    hcol

/-- 1-bit-key hash family colliding with exact probability `1 / 2` on `[false]` and `[true]`:
when `k.take 1 = [true]` it collapses every input to `0^(n+1)`; otherwise it outputs
`m.headD false :: 0^n`. -/
def halfCollideHashFamily : KeyedHashFamily where
  keyLen _ := 1
  digestLen n := n + 1
  eval n k m :=
    if k.take 1 == [true] then List.replicate (n + 1) false
    else m.headD false :: List.replicate n false
  keyLen_polyTime := .const 1
  digestLen_polyTime := by polytime
  le_digestLen _ := Nat.le_succ _
  polyTime := by
    let encIn := encProd encUnary (encProd encBits encBits)
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary :=
      .fst _ _
    have hk := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).fst'
    have hm := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).snd'
    have hcond := ComputableInPolyTime.beq
      (hk.bitsTakeWithInput (.const 1)) (.const (encIn := encIn) [true])
    have htail := (ComputableInPolyTime.bitsReplicate false).comp hn
    have htrueBranch := (ComputableInPolyTime.bitsReplicate false).comp
      (hn.unary_add' (.const 1))
    have hheadT := ComputableInPolyTime.bitsAppend (.const (encIn := encIn) [true]) htail
    have hheadF := ComputableInPolyTime.bitsAppend (.const (encIn := encIn) [false]) htail
    have hfalseBranch := ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (hm.bitsTakeWithInput (.const 1)) (.const (encIn := encIn) [true]))
      hheadT hheadF
    refine (hcond.ite htrueBranch hfalseBranch).of_enc_eq fun ⟨n, k, m⟩ => ?_
    cases m with
    | nil => simp
    | cons b bs => cases b <;> simp
  length_eq n _ _ _ := by split_ifs <;> simp

@[simp]
theorem halfCollideHashFamily_keyLen (n : ℕ) : halfCollideHashFamily.keyLen n = 1 := rfl

theorem keyedHashCollisionProb_halfCollide :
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
  have hdec (k : List Bool) :
      decide (halfCollideHashFamily.eval 1 k [false] = halfCollideHashFamily.eval 1 k [true]) =
        (k.take 1 == [true]) := by
    by_cases h : k.take 1 = [true]
    · simp [halfCollideHashFamily, h]
    · simp [halfCollideHashFamily, h]
  simp only [TCRSignature.keyedHashCollisionProb, PMF.bind_apply, PMF.pure_apply,
    halfCollideHashFamily_keyLen, hdec]
  rw [tsum_eq_single ([true] : List Bool)]
  · simp [hunif, ENNReal.toNNReal_ofNat]
  · intro k hk
    by_cases hlen : k.length = 1
    · rcases List.exists_cons_of_length_eq_add_one hlen with ⟨b, bs, rfl⟩
      have hbs : bs.length = 0 := by simpa using hlen
      rcases List.length_eq_zero_iff.mp hbs with rfl
      cases b with
      | false => simp
      | true => exact absurd rfl hk
    · have hz : BitString.uniformList 1 k = 0 := by
        by_contra hne
        exact hlen (BitString.length_of_mem_support_uniformList hne)
      simp [hz]

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          ((TCRSignature.wordScheme testOneTimeScheme halfCollideHashFamily).eufCmaGame A m))
        (fun _ (_ : Unit) A =>
          Probability.IsOraclePPT (encProd encBits encBits) A ∧
          ∀ m pk, (A m pk).IsQueryBounded 1)
        (fun _ _ => (1 / 4 : ℝ≥0)) := by
  let rb : ℕ → ℕ := fun n => 3 + TCRSignature.otsParam halfCollideHashFamily n
  have hbound : ComputableInPolyTime rb encUnary encUnary := by
    have := TCRSignature.computableInPolyTime_otsParam halfCollideHashFamily
    polytime [rb]
  have hcol :
      (1 / 4 : ℝ≥0) <
        TCRSignature.keyedHashCollisionProb halfCollideHashFamily 1 [false] [true] := by
    rw [keyedHashCollisionProb_halfCollide]
    norm_num
  exact TCRSignature.not_succWithin_wordScheme_eufCmaGame_pairReuse testOneTimeScheme
    halfCollideHashFamily (by decide : ([false] : List Bool) ≠ [true]) rb
    (TCRSignature.otsParam halfCollideHashFamily) (n := 1) ()
    (testOneTimeScheme_sigBound halfCollideHashFamily 1)
    (by dsimp only [rb]; simp [halfCollideHashFamily])
    ⟨TCRSignature.isOraclePPT_pairReuseWordForger [false] [true] hbound,
      fun m pk => TCRSignature.isQueryBounded_pairReuseWordForger _ _ _ m pk⟩
    hcol

example :
    Game.succProbability
      (ProbComp.eval
        ((TCRSignature.fixedKeyHashSign testOneTimeScheme
          TCRSignature.targetedPairHashFamily).eufCmaGame
            (TCRSignature.fixedKeyTargetedForger
              (fun n => TCRSignature.otsParam TCRSignature.targetedPairHashFamily n)) 2)) = 1 :=
  TCRSignature.succProbability_fixedKeyHashSign_targetedPairHash_eq_one testOneTimeScheme
    (fun n => TCRSignature.otsParam TCRSignature.targetedPairHashFamily n) (by decide : 1 ≤ 2)
    (testOneTimeScheme_sigBound TCRSignature.targetedPairHashFamily 2)

example :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval
          ((TCRSignature.fixedKeyHashSign testOneTimeScheme
            TCRSignature.targetedPairHashFamily).eufCmaGame A m))
        (fun _ (_ : Unit) A =>
          Probability.IsOraclePPT (encProd encBits encBits) A ∧
          ∀ m pk, (A m pk).IsQueryBounded 1)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  TCRSignature.not_succWithin_fixedKeyHashSign_targetedPairHash testOneTimeScheme
    (fun n => TCRSignature.otsParam TCRSignature.targetedPairHashFamily n) (by decide : 1 ≤ 2) ()
    (testOneTimeScheme_sigBound TCRSignature.targetedPairHashFamily 2)
    ⟨TCRSignature.isOraclePPT_fixedKeyTargetedForger
      (TCRSignature.computableInPolyTime_otsParam TCRSignature.targetedPairHashFamily),
      fun m pk => TCRSignature.isQueryBounded_fixedKeyTargetedForger _ m pk⟩
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteTcrUowhfSignature
