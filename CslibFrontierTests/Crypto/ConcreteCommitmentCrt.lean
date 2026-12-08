/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Commitment.Concrete
import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTConcrete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Concrete security and non-vacuity tests for Naor commitment and AnonymousToken CRT

Positive concrete instantiations and non-vacuity refutations for:

1. **Naor bit commitment (`Commitment/Concrete.lean`)**:
   * Statistical binding: single-instance `naorBinding_succWithin` and joint `Fin 2`-parallel
     `naorBindingParallel_succWithin` and `naorBindingParallel_threeMul_succWithin` for a
     length-`3 * n` generator; single-instance and joint-parallel zero-length non-vacuity checks
     (`length = 0`).
   * Computational hiding: unconditional and parametric instantiations of
     `naorHiding_indistinguishableWithin_of_reduction_within`, asymptotic recovery check via
     `generableStatefulHiding_naorCommit_of_prgWithin`, and concrete non-vacuity refutation on a
     constant-`false` generator.
2. **AnonymousToken CRT (`AnonymousToken/CRTConcrete.lean`)**:
   * Monotonicity check `CRTIssueSpendWithinQueries.mono` (`q = 2 ≤ 3`).
   * Unconditional Issue-to-Spend concrete attack `crtIssueSpend_not_indistinguishableWithin` at
     single parity matrix `crtTestHsub` (`rSub = 1`) and relaxed query budget `q = 3 ≥ kGates 0`
     over `ZMod 2` (`nMult = 2`, `lam = 2`, `nMask = 2`, `kGates = 2`), refuting `ε = 1 / 4` since
     `1 - (2⁻¹ ^ 2 + 2⁻¹ ^ 2) = 1 / 2 > 1 / 4`.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Tests.ConcreteCommitmentCrt

open Cslib Cslib.Crypto Cslib.Crypto.Commitment Cslib.Crypto.AnonymousToken Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Naor bit commitment concrete binding and hiding -/

private def pad3Generator (s : List Bool) : List Bool :=
  List.replicate (3 * s.length) false

private theorem length_pad3Generator (s : List Bool) :
    (pad3Generator s).length = 3 * s.length :=
  List.length_replicate

example :
    Game.SuccWithin
      (fun A n => ProbComp.eval (naorBindingExperiment pad3Generator (3 * n) n (A n)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, List Bool → ProbComp (List Bool × List Bool)) => True)
      (fun n _ => (2 ^ (2 * n) : ℝ≥0) / 2 ^ (3 * n)) :=
  naorBinding_succWithin (Resource := Unit) length_pad3Generator _

example :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment pad3Generator (3 * n) n 2 (A n)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, (Fin 2 → List Bool) → ProbComp (Fin 2 → List Bool × List Bool)) => True)
      (fun n _ => ((2 ^ (2 * n) : ℝ≥0) / 2 ^ (3 * n)) ^ 2) :=
  naorBindingParallel_succWithin (Resource := Unit) length_pad3Generator (fun _ => 2) _

example :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment pad3Generator (3 * n) n 2 (A n)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, (Fin 2 → List Bool) → ProbComp (Fin 2 → List Bool × List Bool)) => True)
      (fun n _ => (1 / 2 : ℝ≥0) ^ (n * 2)) :=
  naorBindingParallel_threeMul_succWithin (Resource := Unit) length_pad3Generator
    (fun _ => le_rfl) (fun _ => 2) _

example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (naorBindingExperiment (fun _ => []) 0 m (A m)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, List Bool → ProbComp (List Bool × List Bool)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 1 () (fun m _ => pure (List.replicate m false, List.replicate m true)) trivial
  have h1 : Game.succProbability (ProbComp.eval (naorBindingExperiment (fun _ => []) 0 1
      (fun _ => pure (List.replicate 1 false, List.replicate 1 true)))) = 1 := by
    simp [Game.succProbability, naorBindingExperiment, BitString.listXor]
  rw [h1] at hle
  exact absurd hle (by norm_num)

example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (naorBindingParallelExperiment (fun _ => []) 0 m 2 (A m)))
      (fun (_ : ℕ) (_ : Unit)
        (_ : ∀ _ : ℕ, (Fin 2 → List Bool) → ProbComp (Fin 2 → List Bool × List Bool)) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  let jointAdv : ∀ m : ℕ, (Fin 2 → List Bool) → ProbComp (Fin 2 → List Bool × List Bool) :=
    fun m _ => pure (fun _ => (List.replicate m false, List.replicate m true))
  have hle := h 1 () jointAdv trivial
  have h1 : Game.succProbability (ProbComp.eval
      (naorBindingParallelExperiment (fun _ => []) 0 1 2 (jointAdv 1))) = 1 := by
    simp [Game.succProbability, naorBindingParallelExperiment, OracleComp.replicateFin,
      OracleComp.pi, BitString.sampleList, naorCommit, BitString.listXor, jointAdv]
  rw [h1] at hle
  exact absurd hle (by norm_num)

private def constFalseGenerator (_ : List Bool) : List Bool :=
  [false]

private def constNaorReceiver : CommitmentReceiver where
  choose _ _ := pure (([true], (false, true)), [])
  guess _ _ c := pure (c.headD false)

example :
    Game.IndistinguishableWithin
      (naorHidingGame constFalseGenerator (fun _ => []) false)
      (naorHidingGame constFalseGenerator (fun _ => []) true)
      (fun (_ : ℕ) (_ : Unit) (_ : CommitmentReceiver) => True)
      (fun _ _ => (2 : ℝ≥0)) := by
  have hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble constFalseGenerator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList 1) (D n))
      (fun (_ : ℕ) (_ : Unit) (_ : ℕ → List Bool → ProbComp Bool) => True)
      (fun _ _ => (1 : ℝ≥0)) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  exact (naorHiding_indistinguishableWithin_of_reduction_within hPRG
    (length := fun _ => 1) (fun _ r => r) (fun _ r => r)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).mono fun _ _ => by norm_num

example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (aux : ℕ → List Bool) {ε : ℕ → ℕ → ℝ≥0}
    {PRGWithin : ℕ → ℕ → (ℕ → List Bool → ProbComp Bool) → Prop}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (length n)) (D n))
      PRGWithin ε)
    {Within : ℕ → ℕ → CommitmentReceiver → Prop}
    (hFalse : ∀ n r receiver, Within n r receiver →
      PRGWithin n r (fun k pad => naorReceiverDistinguisher receiver false ((k, aux k), pad)))
    (hTrue : ∀ n r receiver, Within n r receiver →
      PRGWithin n r (fun k pad => naorReceiverDistinguisher receiver true ((k, aux k), pad))) :
    Game.IndistinguishableWithin
      (naorHidingGame generator aux false)
      (naorHidingGame generator aux true)
      Within (fun n r => ε n r + ε n r) :=
  naorHiding_indistinguishableWithin_of_reduction_within hPRG (fun _ r => r) (fun _ r => r)
    hFalse hTrue

example {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {PRGRes : Type*}
    {PRGWithin : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0}
    (PolyPRGRes : (ℕ → PRGRes) → Prop)
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (length n)) (D n))
      PRGWithin εPRG)
    (hsched : ∀ D, Probability.IsPPT encBool D →
      ∃ r : ℕ → PRGRes, PolyPRGRes r ∧ ∀ᶠ n in Filter.atTop, PRGWithin n (r n) D)
    (hneg : ∀ r : ℕ → PRGRes, PolyPRGRes r → Negligible (fun n => εPRG n (r n))) :
    GenerableStatefulHiding (naorCommit generator) :=
  generableStatefulHiding_naorCommit_of_prgWithin PolyPRGRes hPRG hsched hneg

example :
    ¬ Game.IndistinguishableWithin
      (naorHidingGame constFalseGenerator (fun _ => []) false)
      (naorHidingGame constFalseGenerator (fun _ => []) true)
      (fun (_ : ℕ) (_ : Unit) (_ : CommitmentReceiver) => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro h
  have hle := h 1 () constNaorReceiver trivial
  have hadv : Game.advantage
      (naorHidingGame constFalseGenerator (fun _ => []) false constNaorReceiver 1)
      (naorHidingGame constFalseGenerator (fun _ => []) true constNaorReceiver 1) = 1 := by
    simp [naorHidingGame, commitmentHidingGame, constNaorReceiver, naorCommit,
      constFalseGenerator, BitString.listXor, Game.advantage, Game.succProbability]
  rw [hadv] at hle
  exact absurd hle (by norm_num)

/-! ### 2. AnonymousToken CRT concrete attack -/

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
    CRTIssueSpendWithinQueries (IV := fun _ => Unit)
      (nMult := fun _ => 2) (lam := fun _ => 2) (nMask := fun _ => 2)
      (kGates := fun _ => 2) 0 3
      (fun _ => CRTHazard.crtIssueSpendAdversary
        (Function.Embedding.refl (Fin 2)) crtTestHsub) :=
  CRTIssueSpendWithinQueries.mono (q := 2) (fun tbl₀ hAct₀ tbl₁ hAct₁ nf =>
    CRTHazard.crtIssueSpendAdversary_isQueryBounded
      (Function.Embedding.refl (Fin 2)) crtTestHsub tbl₀ hAct₀ tbl₁ hAct₁ nf)
    (by decide)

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
    (kGates := fun _ => 2)
    (fun _ => Function.Embedding.refl (Fin 2)) (fun _ => ()) (fun _ => ())
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => true) (fun _ _ => true)
    (fun _ => crtTestF) (fun _ _ => 0) (fun _ _ => 0) (fun _ => ![0, 0]) (fun _ => ![1, 0])
    (κ := 0) (rSub := 1) (q := 3) crtTestHsub
    crtTest_mul_eq_zero crtTest_surj (by decide) (by decide) ?_
  norm_num

end Cslib.Crypto.Tests.ConcreteCommitmentCrt
