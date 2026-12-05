/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Concrete
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for multi-challenge, interleaved, malleable, and sloppy CCA security

Exercises `CslibFrontier.Crypto.Computational.Encryption.CCA.Concrete` on finite concrete schemes:
* Constant dummy scheme (`constKeyGen`, `constEncrypt`, `constDecrypt`): concrete `0`-error
  batch multi-challenge and adaptive interleaved multi-challenge `IND-CCA2` transfers, zero-loss
  backward transfers (`of_multi`, `of_interleaved`), non-adaptive `1CCA` (`q₂ = 0`), and `IND-CPA`.
* Malleable bit cipher (`echoEncrypt`, `echoDecrypt`, `maulAdversary`): certified `1`-query PPT
  refutations across `1CCA`, batch multi-challenge CCA, and adaptive interleaved CCA below `1`.
* Sloppy decryption (`sloppyEncrypt`, `sloppyDecrypt`, `sloppyAdversary`): certified `1`-query PPT
  refutations across `1CCA`, batch multi-challenge CCA, and adaptive interleaved CCA below `1`.
* Sharpness witness for multi-challenge repetition: explicit `Fin 4` leakage channel whose
  `1`-trial distinguishing advantage is `1 / 4` whereas `3` independent trials amplify the
  distinguishing advantage to `37 / 64 = 1 - (3 / 4) ^ 3 > 1 / 4`.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption.Tests

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Trivial test key generator returning empty keys. -/
def constKeyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])

/-- Constant dummy encryption returning the empty ciphertext. -/
def constEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) := fun _ _ _ => pure []

/-- Constant dummy decryption always returning `none`. -/
def constDecrypt : ℕ → List Bool → List Bool → Option Bool := fun _ _ _ => none

private theorem constEncrypt_isPPTOn :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, m⟩ => constEncrypt n pk m) :=
  (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

private theorem constScheme_cca2_zero {Resource : Type} (Q₁ Q₂ : ℕ → Resource → ℕ) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary true n))
      (fun _ r adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun m => Q₁ m r) (fun m => Q₂ m r))
      (fun _ _ => 0) := by
  intro n _ adversary _
  have heq :
      cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt adversary
        false n =
      cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt adversary
        true n := by
    simp only [cca2GameOn, constEncrypt, ↓reduceIte]
  simp only [heq, Game.advantage_self, le_rfl]

/-- Batch multi-challenge `0`-error concrete security for `constEncrypt`. -/
theorem constScheme_multi_zero :
    Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2MultiGameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary true n))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 2) (fun _ => 3) ∧
        ∀ m, MultiCCA2AdversaryOf.ChallengeBounded encBool constKeyGen constDecrypt (fun _ => 3)
          adversary m)
      (fun _ _ => (0 : ℝ≥0)) := by
  have h := cca2MultiGameOn_indistinguishableWithin_of_single (Resource := Unit) encBool
    (fun _ _ _ _ => true) constKeyGen constEncrypt constDecrypt (fun _ _ => 1) (fun _ => 3)
    (fun _ _ => 2) (fun _ _ => 3) (fun _ _ => 0)
    (ComputableInPolyTime.const true) constEncrypt_isPPTOn
    (ComputableInPolyTime.const 1)
    (fun _ _ _ _ => by simp [constDecrypt, encOption])
    (ComputableInPolyTime.const 3)
    (constScheme_cca2_zero (Resource := Unit) (fun _ _ => 2) (fun _ _ => 3))
  simpa only [mul_zero] using h

/-- Adaptive interleaved multi-challenge `0`-error concrete security for `constEncrypt`. -/
theorem constScheme_interleaved_zero :
    Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary n =>
        ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary true n))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 3) (fun _ => 1) (fun _ => 2))
      (fun _ _ => (0 : ℝ≥0)) := by
  have h := interleavedCca2GameOn_indistinguishableWithin_of_single (Resource := Unit) encBool
    (fun _ _ _ _ => true) constKeyGen constEncrypt constDecrypt (fun _ _ => 1) (fun _ => 3)
    (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 0)
    (ComputableInPolyTime.const true) constEncrypt_isPPTOn
    (ComputableInPolyTime.const 1)
    (fun _ _ _ _ => by simp [constDecrypt, encOption])
    (ComputableInPolyTime.const 3)
    (constScheme_cca2_zero (Resource := Unit) (fun _ _ => 3 * (1 + 1)) (fun _ _ => 3 * (1 + 1) + 2))
  simpa only [mul_zero] using h

/-- Zero-loss backward transfer from batch multi-challenge security to `1CCA`. -/
theorem constScheme_cca2_of_multi :
    Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary n =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary true n))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 2) (fun _ => 3))
      (fun _ _ => (0 : ℝ≥0)) :=
  cca2GameOn_indistinguishableWithin_of_multi (Resource := Unit)
    (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt (fun _ => 3)
    (fun _ _ => 2) (fun _ _ => 3) (fun _ _ => 0) (fun _ => by omega) constScheme_multi_zero

/-- Zero-loss backward transfer from interleaved multi-challenge security to `1CCA`. -/
theorem constScheme_cca2_of_interleaved :
    Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary n =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt adversary true n))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 1) (fun _ => 2))
      (fun _ _ => (0 : ℝ≥0)) :=
  cca2GameOn_indistinguishableWithin_of_interleaved (Resource := Unit)
    (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt (fun _ => 3)
    (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 0) (fun _ => by omega) constScheme_interleaved_zero

/-- Concrete `1CCA` to non-adaptive `1CCA` to `IND-CPA` transfer chain on `constEncrypt`. -/
theorem constScheme_cpa_of_cca1 :
    Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary n =>
        ProbComp.eval (gameOn (fun _ _ _ _ => true) constKeyGen constEncrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn (fun _ _ _ _ => true) constKeyGen constEncrypt adversary true n))
      (fun _ _ adversary => adversary.IsPPT encBool) (fun _ _ => (0 : ℝ≥0)) :=
  cpaGameOn_indistinguishableWithin_of_cca2 (Resource := Unit)
    (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (cca2NonAdaptive_indistinguishableWithin_of_cca2 (Resource := Unit)
      (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (constScheme_cca2_zero (Resource := Unit) (fun _ _ => 0) (fun _ _ => 0)))

/-- Bit-echo cipher sending `false` to `[]` and `true` to `[true]`. -/
def echoEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ m => pure (if m then [true] else [])

/-- Matching decryption for `echoEncrypt`. -/
def echoDecrypt : ℕ → List Bool → List Bool → Option Bool := fun _ _ ct =>
  match ct with
  | [] => some false
  | [true] => some true
  | _ => none

private theorem echo_correct (n : ℕ) :
    PKE.Correct
      { keyGen := constKeyGen n, encrypt := echoEncrypt n, decrypt := echoDecrypt n } := by
  intro kp hkp m ct hct
  simp only [constKeyGen, echoEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkp hct
  subst hct
  cases m <;> rfl

/-- Malleability transform swapping `[]` and `[true]`. -/
def maulFlip : ℕ → List Bool → List Bool → List Bool :=
  fun _ _ ct => if ct.isEmpty then [true] else []

/-- Target encoded reply matching `echoDecrypt` of `maulFlip` when challenge bit is `true`. -/
def maulTarget : ℕ → List Bool → List Bool :=
  fun _ _ => encOption encBool (some false)

private theorem isPPT_echoMaulAdversary :
    (maulAdversary (fun _ _ => false) (fun _ _ => true) maulFlip maulTarget).IsPPT encBool := by
  refine isPPT_maulAdversary (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
    ?_ (ComputableInPolyTime.const (encOption encBool (some false)))
  have hct : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => let (_, _, ct) := p; ct)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
  have hempty : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => let (_, _, ct) := p; ct.isEmpty)
      (encProd encUnary (encProd encBits encBits)) encBool := by
    have : ComputableInPolyTime List.isEmpty encBits encBool := by fun_prop
    exact this.comp hct
  exact ComputableInPolyTime.ite hempty (ComputableInPolyTime.const [true])
    (ComputableInPolyTime.const [])

/-- Malleable `echoEncrypt` is refuted in `1CCA` by `1`-query PPT `maulAdversary` below `1 / 2`. -/
theorem echo_not_cca2_below_half :
    ¬ Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary k =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt
          echoDecrypt adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt
          echoDecrypt adversary true k))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_cca2GameOn_indistinguishableWithin_of_maulAdversary
    (Resource := Unit) (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt echoDecrypt
    (fun _ _ => false) (fun _ _ => true) maulFlip maulTarget
    (fun _ _ adversary => adversary.IsPPT encBool ∧
      adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (fun _ _ => rfl) ?_
    ⟨isPPT_echoMaulAdversary, isQueryBounded_maulAdversary _ _ _ _⟩ (by norm_num)
  intro bit _ _ ct hct
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  cases bit <;> simp [maulFlip, echoDecrypt, maulTarget, encOption]

/-- Malleable `echoEncrypt` is refuted in batch multi-challenge CCA2 below `1 / 2`. -/
theorem echo_not_multi_below_half :
    ¬ Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt
          echoDecrypt adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt
          echoDecrypt adversary true k))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_cca2MultiGameOn_indistinguishableWithin_of_maulAdversary
    (Resource := Unit) (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt echoDecrypt
    (fun _ _ => false) (fun _ _ => true) maulFlip maulTarget
    (fun _ _ adversary => adversary.IsPPT encBool ∧
      adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (fun _ _ => rfl) ?_
    ⟨CCA2AdversaryOf.isPPT_toMulti isPPT_echoMaulAdversary,
      CCA2AdversaryOf.isQueryBounded_toMulti (isQueryBounded_maulAdversary _ _ _ _)⟩ (by norm_num)
  intro bit _ _ ct hct
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  cases bit <;> simp [maulFlip, echoDecrypt, maulTarget, encOption]

/-- Malleable `echoEncrypt` is refuted in adaptive interleaved CCA2 below `1 / 2`. -/
theorem echo_not_interleaved_below_half :
    ¬ Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt
          echoDecrypt adversary false k))
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt
          echoDecrypt adversary true k))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_interleavedCca2GameOn_indistinguishableWithin_of_maulAdversary
    (Resource := Unit) (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt echoDecrypt
    (fun _ _ => false) (fun _ _ => true) maulFlip maulTarget
    (fun _ _ adversary => adversary.IsPPT encBool ∧
      adversary.IsQueryBounded (fun _ => 1) (fun _ => 0) (fun _ => 1))
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (fun _ _ => rfl) ?_
    ⟨isPPT_toInterleaved isPPT_echoMaulAdversary,
      (isQueryBounded_maulAdversary _ _ _ _).toInterleaved⟩ (by norm_num)
  intro bit _ _ ct hct
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  cases bit <;> simp [maulFlip, echoDecrypt, maulTarget, encOption]

/-- Sloppy `echoEncrypt` is refuted in `1CCA` by `1`-query PPT `sloppyAdversary` below `1 / 2`. -/
theorem sloppy_not_cca2_below_half :
    ¬ Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary k =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen
          (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen
          (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adversary true k))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_cca2GameOn_indistinguishableWithin_of_sloppy
    (Resource := Unit) (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt echoDecrypt
    (fun _ _ => false) (fun _ _ => true)
    (fun _ _ adversary => adversary.IsPPT encBool ∧
      adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (echo_correct 0) (fun _ _ => rfl)
    (fun _ _ => by decide)
    ⟨isPPT_sloppyAdversary (ComputableInPolyTime.const false) (ComputableInPolyTime.const true),
      isQueryBounded_sloppyAdversary encBool _ _⟩
    (by norm_num)

/-- Sloppy `echoEncrypt` is refuted in batch multi-challenge CCA2 below `1 / 2`. -/
theorem sloppy_not_multi_below_half :
    ¬ Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn (fun _ _ _ _ => true) encBool constKeyGen
          (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adversary false k))
      (fun adversary k =>
        ProbComp.eval (cca2MultiGameOn (fun _ _ _ _ => true) encBool constKeyGen
          (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adversary true k))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_cca2MultiGameOn_indistinguishableWithin_of_sloppy
    (Resource := Unit) (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt echoDecrypt
    (fun _ _ => false) (fun _ _ => true)
    (fun _ _ adversary => adversary.IsPPT encBool ∧
      adversary.IsQueryBounded (fun _ => 0) (fun _ => 1))
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (echo_correct 0) (fun _ _ => rfl)
    (fun _ _ => by decide)
    ⟨CCA2AdversaryOf.isPPT_toMulti
        (isPPT_sloppyAdversary (ComputableInPolyTime.const false)
          (ComputableInPolyTime.const true)),
      CCA2AdversaryOf.isQueryBounded_toMulti (isQueryBounded_sloppyAdversary encBool _ _)⟩
    (by norm_num)

/-- Sloppy `echoEncrypt` is refuted in adaptive interleaved CCA2 below `1 / 2`. -/
theorem sloppy_not_interleaved_below_half :
    ¬ Game.IndistinguishableWithin (Resource := Unit)
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool constKeyGen
          (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adversary false k))
      (fun adversary k =>
        ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool constKeyGen
          (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adversary true k))
      (fun _ _ adversary => adversary.IsPPT encBool ∧
        adversary.IsQueryBounded (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_interleavedCca2GameOn_indistinguishableWithin_of_sloppy
    (Resource := Unit) (fun _ _ _ _ => true) encBool constKeyGen echoEncrypt echoDecrypt
    (fun _ _ => false) (fun _ _ => true)
    (fun _ _ adversary => adversary.IsPPT encBool ∧
      adversary.IsQueryBounded (fun _ => 1) (fun _ => 0) (fun _ => 1))
    (fun _ _ => (1 / 2 : ℝ≥0)) 0 () (echo_correct 0) (fun _ _ => rfl)
    (fun _ _ => by decide)
    ⟨isPPT_toInterleaved (isPPT_sloppyAdversary (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)),
      (isQueryBounded_sloppyAdversary encBool _ _).toInterleaved⟩
    (by norm_num)

/-- Single `1 / 4`-leaky challenge trial returning `true` iff `bit = true` and `u = 0` on
`Fin 4`. -/
noncomputable def leakyTrial (bit : Bool) : ProbComp Bool := do
  let u ← ProbComp.unifFin 3
  return (decide (u.val = 0) && bit)

/-- Three independent `1 / 4`-leaky challenge trials taking the logical OR. -/
noncomputable def leakyTriple (bit : Bool) : ProbComp Bool := do
  let r₁ ← leakyTrial bit
  let r₂ ← leakyTrial bit
  let r₃ ← leakyTrial bit
  return (r₁ || r₂ || r₃)

private theorem inv_four_coe : ((↑(3 + 1 : ℕ) : ℝ≥0∞)⁻¹) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have h : (↑(3 + 1 : ℕ) : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  rw [h, ← ENNReal.coe_inv (by norm_num), one_div]

private theorem one_div_four_coe : (1 : ℝ≥0∞) / 4 = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  rw [h1, h4, ← ENNReal.coe_div (by norm_num)]

private theorem three_div_four_coe : (3 : ℝ≥0∞) / 4 = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have h3 : (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  rw [h3, h4, ← ENNReal.coe_div (by norm_num)]

private theorem thirtyseven_div_sixtyfour_coe :
    (37 : ℝ≥0∞) / 64 = ((37 / 64 : ℝ≥0) : ℝ≥0∞) := by
  have h37 : (37 : ℝ≥0∞) = ((37 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  have h64 : (64 : ℝ≥0∞) = ((64 : ℝ≥0) : ℝ≥0∞) := by norm_cast
  rw [h37, h64, ← ENNReal.coe_div (by norm_num)]

private theorem leakyTrial_false_eval : (ProbComp.eval (leakyTrial false)) = PMF.pure false := by
  refine PMF.ext fun b => ?_
  simp only [leakyTrial, Bool.and_false, ProbComp.eval_bind, ProbComp.eval_unifFin,
    ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
    Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  cases b
  · simp only [↓reduceIte, mul_one, inv_four_coe]
    have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by norm_cast
    rw [h1]
    simp only [← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero]

private theorem leakyTrial_true_eval_true :
    (ProbComp.eval (leakyTrial true)) true = (1 : ℝ≥0∞) / 4 := by
  simp only [leakyTrial, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Bool.and_true, PMF.pure_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  have h0 : decide ((0 : Fin 4).val = 0) = true := rfl
  have h1 : decide ((1 : Fin 4).val = 0) = false := rfl
  have h2 : decide ((2 : Fin 4).val = 0) = false := rfl
  have h3 : decide ((3 : Fin 4).val = 0) = false := rfl
  simp only [Fin.isValue, h0, h1, h2, h3, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero,
    add_zero, inv_four_coe, one_div_four_coe]

private theorem leakyTrial_true_eval_false :
    (ProbComp.eval (leakyTrial true)) false = (3 : ℝ≥0∞) / 4 := by
  simp only [leakyTrial, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
    PMF.bind_apply, PMF.uniformOfFintype_apply, Bool.and_true, PMF.pure_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_four]
  have h0 : decide ((0 : Fin 4).val = 0) = true := rfl
  have h1 : decide ((1 : Fin 4).val = 0) = false := rfl
  have h2 : decide ((2 : Fin 4).val = 0) = false := rfl
  have h3 : decide ((3 : Fin 4).val = 0) = false := rfl
  simp only [Fin.isValue, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
    mul_one, inv_four_coe, three_div_four_coe, ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num

/-- Single-trial `Fin 4` leakage advantage is `1 / 4`. -/
theorem leakyTrial_advantage :
    Game.advantage (ProbComp.eval (leakyTrial false)) (ProbComp.eval (leakyTrial true)) =
      (1 : ℝ≥0) / 4 := by
  rw [Game.advantage, leakyTrial_false_eval, Game.succProbability, Game.succProbability]
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero,
    leakyTrial_true_eval_true, ENNReal.toNNReal_div, ENNReal.toNNReal_one,
    ENNReal.toNNReal_ofNat]
  rw [NNReal.nndist_eq]
  norm_num

/-- Three-trial `Fin 4` repetition advantage amplifies from `1 / 4` to `37 / 64`. -/
theorem leakyTriple_advantage :
    Game.advantage (ProbComp.eval (leakyTriple false)) (ProbComp.eval (leakyTriple true)) =
      (37 : ℝ≥0) / 64 := by
  have hfalse : ProbComp.eval (leakyTriple false) = PMF.pure false := by
    simp only [leakyTriple, ProbComp.eval_bind, leakyTrial_false_eval, PMF.pure_bind,
      Bool.false_or, ProbComp.eval_pure]
  have htrue : (ProbComp.eval (leakyTriple true)) true = (37 : ℝ≥0∞) / 64 := by
    simp only [leakyTriple, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
    simp only [tsum_fintype, Fintype.sum_bool, leakyTrial_true_eval_true,
      leakyTrial_true_eval_false, Bool.or_true, Bool.or_false,
      ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero, one_div_four_coe,
      three_div_four_coe, thirtyseven_div_sixtyfour_coe, ← ENNReal.coe_mul, ← ENNReal.coe_add,
      ENNReal.coe_inj]
    norm_num
  rw [Game.advantage, hfalse, Game.succProbability, Game.succProbability]
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, htrue,
    ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]
  rw [NNReal.nndist_eq]
  norm_num

/-- Sharpness witness: `3`-trial advantage strictly exceeds the `1`-trial advantage `1 / 4`,
confirming why the challenge-count factor in Theorem 12.1 cannot be dropped. -/
theorem multi_amplification_sharpness :
    Game.advantage (ProbComp.eval (leakyTrial false)) (ProbComp.eval (leakyTrial true)) <
      Game.advantage (ProbComp.eval (leakyTriple false)) (ProbComp.eval (leakyTriple true)) := by
  rw [leakyTrial_advantage, leakyTriple_advantage]
  norm_num

end Cslib.Crypto.Encryption.Tests
