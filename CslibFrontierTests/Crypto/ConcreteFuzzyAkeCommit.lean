/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Commitment.Concrete
import CslibFrontier.Crypto.Computational.FuzzyExtractor.Concrete
import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTConcrete
import CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest

/-!
# Concrete security and non-vacuity tests for Commitment, FuzzyExtractor, and AnonymousToken CRT

Positive concrete instantiations and non-vacuity refutations for:

1. **Commitment (`Commitment/Concrete.lean`)**:
   * Generic scheme hiding: positive `schemeHiding_indistinguishableWithin` on `trivialScheme`;
     non-vacuity refutation on `alwaysBadBitScheme` (`Experiment.advantage = 1`).
   * Naor statistical binding: `naorBinding_succWithin` and `rep`-parallel
     `naorBindingParallel_threeMul_succWithin` for a length-`3 * n` generator; test-local
     zero-length binding non-vacuity check (`length = 0`).
   * Naor hiding break: non-vacuity refutation on a constant-`false` generator.
2. **FuzzyExtractor (`FuzzyExtractor/Concrete.lean`)**:
   * Unconditional uniform-noise instantiations of
     `lweFuzzyExtractor_indistinguishableWithin_of_reduction_le`,
     `commonMatrixWeakReuse_indistinguishableWithin_of_reduction_le`, and
     `lweEncryptStrongReuse_indistinguishableWithin_of_reduction_le` (`εLWE = 0`).
   * Unconditional strong-reusability break:
     `not_commonMatrixStrongReuse_indistinguishableWithin` with `unitDecoder`
     (`δ = 1 / 5`, `q = 5`, `k = 1`), refuting `ε = 1 / 2` since `3 / 5 > 1 / 2`.
3. **AnonymousToken CRT (`AnonymousToken/CRTConcrete.lean`)**:
   * Conditional decoupling smoke check `crtDecouple_indistinguishableWithin_of_reduction_le` with
     uniform `IV` and constant-commitment toy setup.
   * Unconditional `2`-query Issue-to-Spend concrete attack
     `crtIssueSpend_not_indistinguishableWithin` over `ZMod 2`
     (`nMult = 2`, `lam = 2`, `nMask = 2`, `kGates = 2`, `rSub = 1`), refuting `ε = 1 / 4` since
     `1 - (2⁻¹ ^ 2 + 2⁻¹ ^ 2) = 1 / 2 > 1 / 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFuzzyAkeCommit

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Commitment Cslib.Crypto.FuzzyExtractor Cslib.Crypto.AnonymousToken
open CslibFrontierTests.Crypto.Computational.FuzzyExtractorTest
open scoped ENNReal NNReal

/-! ### 1. Commitment concrete bounds and refutations -/

private def trivialScheme : Scheme Unit Bool Unit Unit where
  keyGen := pure ()
  commit _ _ := pure ((), ())
  verify _ _ _ _ := true

private theorem trivialScheme_perfectlyHiding (k : Unit) : trivialScheme.PerfectlyHidingAt k :=
  fun _ _ => rfl

example :
    Game.IndistinguishableWithin
      (fun A n => schemeHidingGame (fun _ => trivialScheme) A false n)
      (fun A n => schemeHidingGame (fun _ => trivialScheme) A true n)
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, TwoStage Unit (MessagePair Bool) Unit Bool Unit) => True)
      (fun _ _ => 0) := by
  simpa [trivialScheme, Game.succProbability, ProbComp.eval_map, ProbComp.eval_pure] using
    schemeHiding_indistinguishableWithin (Resource := Unit) (fun _ => trivialScheme)
      (fun _ _ => false) (fun _ k _ => trivialScheme_perfectlyHiding k)
      (fun (_ : ℕ) (_ : Unit) _ => True)

private def alwaysBadBitScheme : Scheme Unit Bool Bool Bool where
  keyGen := pure ()
  commit _ m := pure (m, m)
  verify _ m c o := (m == c) && (c == o)

private def bitDistinguisher : TwoStage Unit (MessagePair Bool) Bool Bool Unit where
  choose _ := pure (⟨false, true⟩, ())
  guess _ c := pure c

example :
    ¬ Game.IndistinguishableWithin
      (fun A n => schemeHidingGame (fun _ => alwaysBadBitScheme) A false n)
      (fun A n => schemeHidingGame (fun _ => alwaysBadBitScheme) A true n)
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, TwoStage Unit (MessagePair Bool) Bool Bool Unit) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 0 () (fun _ => bitDistinguisher) trivial
  have hadv : Experiment.advantage (alwaysBadBitScheme.hidingExperiment bitDistinguisher false)
      (alwaysBadBitScheme.hidingExperiment bitDistinguisher true) = 1 := by
    simp [Experiment.advantage, Game.advantage, Game.succProbability, Scheme.hidingExperiment,
      Scheme.commitment, alwaysBadBitScheme, bitDistinguisher, lrExperiment]
  change Experiment.advantage (alwaysBadBitScheme.hidingExperiment bitDistinguisher false)
    (alwaysBadBitScheme.hidingExperiment bitDistinguisher true) ≤ (1 / 2 : ℝ≥0) at hle
  rw [hadv] at hle
  exact absurd hle (by norm_num)

private def pad3Generator (s : List Bool) : List Bool :=
  List.replicate (3 * s.length) false

private theorem length_pad3Generator (s : List Bool) :
    (pad3Generator s).length = 3 * s.length :=
  List.length_replicate

example :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment pad3Generator (3 * n) n (A n) 2))
      (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, ℕ → List Bool → ProbComp (List Bool × List Bool)) =>
        True)
      (fun n _ => (1 / 2 : ℝ≥0) ^ (n * 2)) :=
  naorBindingParallel_threeMul_succWithin (Resource := Unit) length_pad3Generator
    (fun _ => le_rfl) (fun _ => 2) _

example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (naorBindingExperiment (fun _ => []) 0 m (A m)))
      (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, List Bool → ProbComp (List Bool × List Bool)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 1 () (fun m _ => pure (List.replicate m false, List.replicate m true)) trivial
  have h1 : Game.succProbability (ProbComp.eval (naorBindingExperiment (fun _ => []) 0 1
      (fun _ => pure (List.replicate 1 false, List.replicate 1 true)))) = 1 := by
    simp [Game.succProbability, naorBindingExperiment, BitString.listXor]
  rw [h1] at hle
  exact absurd hle (by norm_num)

private def constFalseGenerator (_ : List Bool) : List Bool :=
  [false]

private def constNaorReceiver : CommitmentReceiver where
  choose _ _ := pure (([true], (false, true)), [])
  guess _ _ c := pure (c.headD false)

example :
    ¬ Game.IndistinguishableWithin
      (fun r n => naorHidingGame constFalseGenerator (fun _ => []) r false n)
      (fun r n => naorHidingGame constFalseGenerator (fun _ => []) r true n)
      (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, CommitmentReceiver) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 1 () (fun _ => constNaorReceiver) trivial
  have hadv : Game.advantage
      (naorHidingGame constFalseGenerator (fun _ => []) (fun _ => constNaorReceiver) false 1)
      (naorHidingGame constFalseGenerator (fun _ => []) (fun _ => constNaorReceiver) true 1) =
      1 := by
    simp [naorHidingGame, commitmentHidingGame, constNaorReceiver, naorCommit,
      constFalseGenerator, BitString.listXor, Game.advantage, Game.succProbability]
  rw [hadv] at hle
  exact absurd hle (by norm_num)

/-! ### 2. FuzzyExtractor concrete uniform reductions and strong-reusability break -/

example
    (decode : ∀ _ : ℕ, Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16) →
      (Fin 4 → ZMod 16) → ProbComp (Option (Fin (1 + 1) → ZMod 16))) :
    Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor 4 1 1 16 (decode κ)).realGame
        (PMF.uniformOfFintype _) (D κ))
      (fun D κ => (lweFuzzyExtractor 4 1 1 16 (decode κ)).idealGame
        (PMF.uniformOfFintype _) (D κ))
      (fun (_ : ℕ) (_ : Unit) (_ : LWEFuzzyExtractorDistinguisher (fun _ => 4) (fun _ => 1)
        (fun _ => 1) (fun _ => 16)) => True)
      (fun _ _ => 0) := by
  simpa using lweFuzzyExtractor_indistinguishableWithin_of_reduction_le (Resource := Unit)
    (m := fun _ => 4) (k := fun _ => 1) (l := fun _ => 1) (q := fun _ => 16)
    decode (fun _ => PMF.uniformOfFintype _) (fun _ _ _ => True)
    (LWEWithin := fun _ _ _ => True) (fun _ _ => 0)
    (fun _ _ A _ => by simp [LWE.realGame_uniform_error_eq_randomGame])
    (fun _ _ _ _ => ⟨trivial, trivial⟩)

example
    (decode : ∀ _ : ℕ, Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16) →
      (Fin 4 → ZMod 16) → ProbComp (Option (Fin (1 + 1) → ZMod 16))) :
    Game.IndistinguishableWithin
      (fun (adv : ∀ _ : ℕ, WeakReuseAdversary (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16)) 4 16
        (Fin 1 → ZMod 16) (Fin 4 → ZMod 16) Unit) n =>
        weakReuseRealGame (ProbComp.uniform (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16)))
          (commonMatrixFuzzyExtractor 4 1 1 16 (decode n))
          (PMF.uniformOfFintype (Fin 4 → ZMod 16)) 0 (adv n))
      (fun (adv : ∀ _ : ℕ, WeakReuseAdversary (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16)) 4 16
        (Fin 1 → ZMod 16) (Fin 4 → ZMod 16) Unit) n =>
        weakReuseIdealGame (ProbComp.uniform (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16)))
          (commonMatrixFuzzyExtractor 4 1 1 16 (decode n))
          (PMF.uniformOfFintype (Fin 4 → ZMod 16)) 0 (adv n))
      (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, WeakReuseAdversary
        (Matrix (Fin 4) (Fin (1 + 1)) (ZMod 16)) 4 16
        (Fin 1 → ZMod 16) (Fin 4 → ZMod 16) Unit) => True)
      (fun _ _ => 0) := by
  simpa using commonMatrixWeakReuse_indistinguishableWithin_of_reduction_le (Resource := Unit)
    (m := fun _ => 4) (k := fun _ => 1) (l := fun _ => 1) (q := fun _ => 16)
    (σ := fun _ => Unit) decode (fun _ => PMF.uniformOfFintype _) (fun _ => 0)
    (fun _ _ _ => True) (fun _ _ => 0)
    (fun _ _ _ _ => ⟨by simp [LWE.advantage, LWE.realGame_uniform_error_eq_randomGame],
      by simp [LWE.advantage, LWE.realGame_uniform_error_eq_randomGame]⟩)

example :
    Game.IndistinguishableWithin
      (fun (adv : ∀ _ : ℕ, StrongReuseAdversary (Matrix (Fin 4) (Fin 1) (ZMod 16)) 4 16
        (Fin 2 → Bool) (EncryptHelper 4 1 2 16) (List Bool)) κ =>
        strongReuseRealGame (ProbComp.uniform (Matrix (Fin 4) (Fin 1) (ZMod 16)))
          (lweEncryptFuzzyExtractor 4 1 2 16
            (ProbComp.uniform (Fin 2 → ZMod 16)) (fun _ _ => pure none))
          (PMF.uniformOfFintype (Fin 4 → ZMod 16)) 0 (adv κ))
      (fun (adv : ∀ _ : ℕ, StrongReuseAdversary (Matrix (Fin 4) (Fin 1) (ZMod 16)) 4 16
        (Fin 2 → Bool) (EncryptHelper 4 1 2 16) (List Bool)) κ =>
        strongReuseIdealGame (ProbComp.uniform (Matrix (Fin 4) (Fin 1) (ZMod 16)))
          (lweEncryptFuzzyExtractor 4 1 2 16
            (ProbComp.uniform (Fin 2 → ZMod 16)) (fun _ _ => pure none))
          (PMF.uniformOfFintype (Fin 4 → ZMod 16)) 0 (adv κ))
      (fun κ (q : ℕ) (adv : ∀ _ : ℕ, StrongReuseAdversary (Matrix (Fin 4) (Fin 1) (ZMod 16))
        4 16 (Fin 2 → Bool) (EncryptHelper 4 1 2 16) (List Bool)) =>
        ∀ A pStar, ProbOracleComp.IsQueryBounded ((adv κ).query A pStar) q)
      (fun _ _ => 0) := by
  have h0 := lweEncryptStrongReuse_indistinguishableWithin_of_reduction_le (Resource := ℕ)
    (m := fun _ => 4) (n := fun _ => 1) (l := fun _ => 2) (q := fun _ => 16)
    (St := fun _ => List Bool)
    (fun _ => ProbComp.uniform _) (fun _ _ _ => pure none)
    (fun _ => PMF.uniformOfFintype _) (fun _ => 0) (fun _ q => q)
    (fun κ q adv => ∀ A pStar, ProbOracleComp.IsQueryBounded ((adv κ).query A pStar) q)
    (fun _ _ _ h => h) (fun _ _ => 0)
    (fun _ q _ _ => by
      have hlaw : encryptLWEErrorLaw (PMF.uniformOfFintype (Fin 4 → ZMod 16))
          (PMF.uniformOfFintype (Fin 2 → ZMod 16)) q =
          PMF.uniformOfFintype (Fin (4 + (q + 1) * 2) → ZMod 16) := by
        simpa only [Probability.PMF.pi_uniformOfFintype] using
          encryptLWEErrorLaw_pi (m := 4) (l := 2) (PMF.uniformOfFintype (ZMod 16)) q
      simp [ProbComp.eval_uniform, hlaw, LWE.advantage_uniform_error_eq_zero])
  simpa only [mul_zero] using h0

example :
    ¬ Game.IndistinguishableWithin
      (fun adv n => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin 1) (Fin (1 + 0)) (ZMod 5)))
        (commonMatrixFuzzyExtractor 1 1 0 5 unitDecoder)
        (PMF.uniformOfFintype (Fin 1 → ZMod 5)) 0 (adv n))
      (fun adv n => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin 1) (Fin (1 + 0)) (ZMod 5)))
        (commonMatrixFuzzyExtractor 1 1 0 5 unitDecoder)
        (PMF.uniformOfFintype (Fin 1 → ZMod 5)) 0 (adv n))
      (fun (_ : ℕ) (_ : Unit) (_ : ∀ _ : ℕ, StrongReuseAdversary
        (Matrix (Fin 1) (Fin (1 + 0)) (ZMod 5)) 1 5
        (Fin 1 → ZMod 5) (Fin 1 → ZMod 5) (Fin 1 → ZMod 5)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_commonMatrixStrongReuse_indistinguishableWithin (Resource := Unit)
    (m := fun _ => 1) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 5)
    (fun _ => unitDecoder) (fun _ => PMF.uniformOfFintype _) (fun _ => 0)
    (fun _ _ _ => True) (n := 0) (r := ()) decoderCorrectWithError_unitDecoder trivial ?_
  norm_num

/-! ### 3. AnonymousToken CRT concrete attack and decoupling step -/

private def crtTestHsub : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  !![1, 1]

private def crtTestF : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![1, 1; 1, 1]

private theorem crtTest_mul_eq_zero :
    crtTestHsub * crtTestF.submatrix (Function.Embedding.refl (Fin 2)) id = 0 := by
  decide

private theorem crtTest_surj : Function.Surjective crtTestHsub.mulVecLin := by
  intro y
  refine ⟨![y 0, 0], ?_⟩
  ext i
  fin_cases i
  simp [crtTestHsub, Matrix.mulVec, dotProduct]

example :
    ¬ Game.IndistinguishableWithin
      (fun adv κ => CRTHazard.crtIssueSpendGame (Function.Embedding.refl (Fin 2)) () ()
        (fun _ => 0) (fun _ => 0) (fun _ => true) (fun _ => true) crtTestF
        (fun _ => 0) (fun _ => 0) ![0, 0] ![1, 0] (adv κ) false)
      (fun adv κ => CRTHazard.crtIssueSpendGame (Function.Embedding.refl (Fin 2)) () ()
        (fun _ => 0) (fun _ => 0) (fun _ => true) (fun _ => true) crtTestF
        (fun _ => 0) (fun _ => 0) ![0, 0] ![1, 0] (adv κ) true)
      (CRTIssueSpendWithinQueries (IV := fun _ => Unit)
        (nMult := fun _ => 2) (lam := fun _ => 2) (nMask := fun _ => 2) (kGates := fun _ => 2))
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine crtIssueSpend_not_indistinguishableWithin
    (IV := fun _ => Unit) (nMult := fun _ => 2) (lam := fun _ => 2) (nMask := fun _ => 2)
    (kGates := fun _ => 2) (rSub := fun _ => 1)
    (fun _ => Function.Embedding.refl (Fin 2)) (fun _ => crtTestHsub) (fun _ => ())
    (fun _ => ()) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => true) (fun _ _ => true)
    (fun _ => crtTestF) (fun _ _ => 0) (fun _ _ => 0) (fun _ => ![0, 0]) (fun _ => ![1, 0])
    (κ := 0) crtTest_mul_eq_zero crtTest_surj (by decide) ?_
  norm_num

example
    (setup : Unit → ∀ _ : ℕ, CRTDecoupling.G85Setup Unit Unit Bool Bool (Fin 4) 1 1 1 4)
    (εHide εBind εIv : ℕ → Unit → ℝ≥0)
    (hHide : ∀ κ, Experiment.advantage
      ((setup () κ).Com.toScheme.hidingExperiment
        (CRTDecoupling.badH5HidingReduction (setup () κ)) false)
      ((setup () κ).Com.toScheme.hidingExperiment
        (CRTDecoupling.badH5HidingReduction (setup () κ)) true) ≤ εHide κ ())
    (hBind : ∀ κ, Experiment.succProbability
      ((setup () κ).Com.toScheme.bindingExperiment
        (CRTDecoupling.badH5BindingReduction (setup () κ))) ≤ εBind κ ())
    (hIv : ∀ κ, CRTDecoupling.g85IvCollisionProb (setup () κ) ≤ εIv κ ()) :
    Game.IndistinguishableWithin
      (fun adv κ => CRTDecoupling.g8Game (setup adv κ))
      (fun adv κ => CRTDecoupling.g85Game (setup adv κ))
      (fun (_ : ℕ) (_ : Unit) (_ : Unit) => True)
      (fun κ r => (4 : ℝ≥0) * (εHide κ r + εBind κ r) + εIv κ r) :=
  crtDecouple_indistinguishableWithin_of_reduction_le
    (nMult := fun _ => 1) (lam := fun _ => 1) (nMask := fun _ => 1) (qTok := fun _ => 4)
    setup (fun _ _ _ => True) εHide εBind εIv
    (fun κ _ _ _ => hHide κ) (fun κ _ _ _ => hBind κ) (fun κ _ _ _ => hIv κ)

end CslibFrontierTests.Crypto.ConcreteFuzzyAkeCommit
