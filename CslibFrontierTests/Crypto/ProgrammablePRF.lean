/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Checked tests for programmable PRF definitions

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic` and `KeySize` as a client: a
scheme that meets the efficiency, correctness, privacy and key-size notions together, so none of
them is vacuous, and the boundaries of the experiments.

The one-bit scheme `pointBit` has the one-point domain `{[]}`. Its master key is a uniform one-bit
word and is also its output; programming returns the target value as the programmed key, and
programmed evaluation returns the first bit of the key. It is strict PPT and perfectly correct.
For every δ′-random-to-random family it has functional programming privacy with error `δ′`
(`pointBit_functionalProgPrivate`): the programmed key is `f(U)` for the member `f` the adversary
chooses and a uniform bit `U`, so the privacy adversary is a random-to-random distinguisher that
chooses its member at run time. Hence it has `0`-XOR and `0`-general functional programming
privacy. It is the truth-table scheme of the `Basic` module docstring on a one-point domain, and
both of its keys have one bit.

Boundaries: both privacy experiments reject an invalid programming point. The scheme
`failAtFalse`, whose `Prog` fails (returns `⊥`) at the target value `[false]`, is not
programming-correct, although `PEval` returns `[false]` on the empty key. Its real privacy
experiment hands that `⊥` to the adversary, so an adversary that accepts exactly on `⊥` accepts
in the real experiment and rejects in the ideal one.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRF

open Cslib Cslib.Crypto Cslib.Crypto.ProgrammablePRF Probability Turing.MultiTapeTM
open scoped NNReal

/-- One-bit programmable PRF on the one-point domain `{[]}`: the master key is a uniform one-bit
word that evaluation returns; programming returns the target value, whose first bit programmed
evaluation returns. -/
private noncomputable def pointBit : ProgrammablePRF (List Bool) (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := BitString.sampleList 1
  eval _ msk _ := msk
  prog _ _ _ v := pure (some v)
  peval _ sk _ := [sk.headD false]
  eval_length _ _ hmsk _ _ := by
    simp only [BitString.eval_sampleList] at hmsk
    exact BitString.length_of_mem_support_uniformList hmsk
  peval_length _ _ _ _ := rfl

private theorem pointBit_isPPT : pointBit.IsPPT encBits encBits where
  valid := by
    change ComputableInPolyTime (fun input : ℕ × List Bool => input.2.isEmpty) _ _
    fun_prop
  gen := by
    change IsPPTOn encUnary encBits (fun _ => BitString.sampleList 1)
    ppt
  eval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) _ _
    fun_prop
  prog := by
    change IsPPTOn _ _ (fun p : ℕ × List Bool × List Bool × List Bool => pure (some p.2.2.2))
    ppt
  peval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => [p.2.1.headD false]) _ _
    fun_prop

private theorem pointBit_programmingCorrect : pointBit.ProgrammingCorrect := by
  refine ⟨0, negligible_zero, fun n x v hx hv => ?_⟩
  have hx' : x = [] := by simpa [pointBit] using hx
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hv
  subst hx'
  have h : ProbComp.eval (pointBit.correctnessGame n [] [b]) = PMF.pure true := by
    simp only [correctnessGame, pointBit, List.isEmpty_iff, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    simp
  simp [Game.failProbability, h]

/-- A privacy adversary against `pointBit` as a random-to-random distinguisher: it passes the
chosen member on, keeps the point, and at a valid point guesses on the word it receives. -/
private noncomputable def pointBitReduction {Index σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (List Bool)) Bool σ) :
    ℕ → TwoStage Unit Index (List Bool) Bool (σ × List Bool) := fun n =>
  { choose := fun _ => do
      let ((x, i), state) ← (adversary n).choose ()
      pure (i, (state, x))
    guess := fun s y => if s.2.isEmpty then (adversary n).guess s.1 (some y) else pure false }

/-- For every δ′-random-to-random family, `pointBit` has functional programming privacy with error
`δ′`, with the uniform one-bit word as simulator: both privacy experiments are random-to-random
experiments of `pointBitReduction`. -/
private theorem pointBit_functionalProgPrivate {Index : Type} (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (δ' : ℕ → ℝ≥0)
    (hrtr : F.RandomToRandom encIndex pointBit.outLen δ') :
    pointBit.FunctionalProgPrivate encBits encIndex F δ' := by
  refine ⟨fun _ => BitString.sampleList 1, by ppt, fun {σ} encσ adversary hA => ?_⟩
  have hB : TwoStage.IsPPT encUnit encIndex encBits encBool (encProd encσ encBits)
      (pointBitReduction adversary) := by
    refine ⟨?_, ?_⟩
    · ppt [pointBitReduction]
    · ppt [pointBitReduction]
  obtain ⟨ν, hν, h⟩ := hrtr (encProd encσ encBits) (pointBitReduction adversary) hB
  refine ⟨ν, hν, fun n => ?_⟩
  have hreal : ProbComp.eval (pointBit.progPrivRealGame F adversary n) =
      ProbComp.eval (F.randomToRandomRealGame pointBit.outLen (pointBitReduction adversary) n) := by
    simp only [progPrivRealGame, FunctionFamily.randomToRandomRealGame, pointBitReduction,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : x.isEmpty = true <;> simp [pointBit, hx]
  have hideal : ProbComp.eval (pointBit.progPrivIdealGame (fun _ => BitString.sampleList 1)
      adversary n) = ProbComp.eval (FunctionFamily.randomToRandomIdealGame pointBit.outLen
        (pointBitReduction adversary) n) := by
    simp only [progPrivIdealGame, FunctionFamily.randomToRandomIdealGame, pointBitReduction,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : x.isEmpty = true <;> simp [pointBit, hx]
  rw [hreal, hideal]
  exact h n

/-- `pointBit` has `0`-XOR functional programming privacy, since the XOR family is
`0`-random-to-random. -/
private theorem pointBit_xorPrivate : pointBit.XorFunctionalProgPrivate encBits 0 :=
  pointBit_functionalProgPrivate encBits _ 0 (xorFamily_randomToRandom _)

/-- `pointBit` has `0`-general functional programming privacy. -/
private theorem pointBit_generalPrivate : pointBit.GeneralFunctionalProgPrivate encBits 0 := by
  intro Index encIndex F δ' _ _ hrtr
  simpa only [zero_add] using pointBit_functionalProgPrivate encIndex F δ' hrtr

/-- The XOR family meets every condition that general privacy puts on a family (it is PPT, preserves
length and is `0`-random-to-random), so general privacy implies XOR privacy with the same error when
the output length is computable in polynomial time. -/
example {MasterKey ProgKey : Type} (P : ProgrammablePRF MasterKey ProgKey)
    {encProgKey : ProgKey ↪ List Bool} {δ : ℕ → ℝ≥0}
    (houtLen : ComputableInPolyTime P.outLen encUnary encUnary)
    (h : P.GeneralFunctionalProgPrivate encProgKey δ) :
    P.XorFunctionalProgPrivate encProgKey δ := by
  rw [← add_zero δ]
  exact h encBits _ 0 (xorFamily_isPPT houtLen) (xorFamily_preservesLength _)
    (xorFamily_randomToRandom _)

/-- Both keys of `pointBit` have one bit. -/
private theorem pointBit_keySizeBounded :
    pointBit.KeySizeBounded encBits encBits (fun _ => 1) (fun _ => 1) where
  master n msk hmsk := by
    simp only [pointBit, BitString.eval_sampleList] at hmsk
    simp [encBits_apply, BitString.length_of_mem_support_uniformList hmsk]
  programmed n msk _ x v _ hv sk hsk := by
    simp only [pointBit, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hsk
    subst hsk
    simpa [encBits_apply, pointBit] using hv.le

/-- An adversary that programs the invalid point `[true]` and always accepts. -/
private noncomputable def invalidPointAdversary :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option (List Bool)) Bool Unit := fun _ =>
  ⟨fun _ => pure (([true], []), ()), fun _ _ => pure true⟩

/-- At an invalid programming point both privacy experiments output `false`, although the
adversary's second stage always accepts. -/
example (sim : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ProbComp.eval (pointBit.progPrivRealGame (xorFamily pointBit.outLen) invalidPointAdversary n) =
        PMF.pure false ∧
      ProbComp.eval (pointBit.progPrivIdealGame sim invalidPointAdversary n) = PMF.pure false := by
  constructor <;> simp [progPrivRealGame, progPrivIdealGame, invalidPointAdversary, pointBit]

/-- The one-point scheme whose `Prog` fails (returns `⊥`) at the target value `[false]` and
otherwise returns the target, whose first bit `PEval` returns. -/
private noncomputable def failAtFalse : ProgrammablePRF Unit (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := pure ()
  eval _ _ _ := [false]
  prog _ _ _ v := pure (if v = [false] then none else some v)
  peval _ sk _ := [sk.headD false]
  eval_length _ _ _ _ _ := rfl
  peval_length _ _ _ _ := rfl

/-- A failure of `Prog` is a correctness error: programming `[]` to `[false]` always fails, so
`failAtFalse` is not programming-correct, although `PEval` returns `[false]` on the empty key. -/
example : ¬ failAtFalse.ProgrammingCorrect := by
  rintro ⟨ν, hν, h⟩
  refine not_negligible_const one_ne_zero (negligible_of_le hν fun n => ?_)
  have hfail :
      Game.failProbability (ProbComp.eval (failAtFalse.correctnessGame n [] [false])) = 1 := by
    simp [Game.failProbability, correctnessGame, failAtFalse]
  have h1 := h n [] [false] rfl rfl
  rw [hfail] at h1
  exact h1

/-- An adversary that programs the valid point `[]` with the identity member `f_[]` of the XOR
family and accepts exactly when it receives `⊥`. -/
private noncomputable def failureAdversary :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option (List Bool)) Bool Unit := fun _ =>
  ⟨fun _ => pure (([], []), ()), fun _ sk => pure sk.isNone⟩

/-- The real privacy experiment hands the adversary `Prog`'s failure `⊥`: on `failAtFalse`,
programming `[]` to `f_[](Eval(msk, [])) = [false]` fails, so `failureAdversary` accepts in the
real experiment and rejects in the ideal one, whatever the simulator. -/
example (sim : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ProbComp.eval (failAtFalse.progPrivRealGame (xorFamily failAtFalse.outLen) failureAdversary
        n) = PMF.pure true ∧
      ProbComp.eval (failAtFalse.progPrivIdealGame sim failureAdversary n) = PMF.pure false := by
  refine ⟨by simp [progPrivRealGame, failureAdversary, failAtFalse, xorFamily,
    BitString.listXor], ?_⟩
  simp only [progPrivIdealGame, failureAdversary, failAtFalse, List.isEmpty_nil, ↓reduceIte,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, Option.isNone_some]
  exact PMF.bind_const _ _

end CslibFrontierTests.Crypto.ProgrammablePRF
