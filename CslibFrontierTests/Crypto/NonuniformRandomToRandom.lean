/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.RealizePPT

set_option linter.privateModule false

/-!
# Checked tests for random-to-random families against distinguishers with advice

Exercises `CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom` as a client. The XOR
family `f_Δ(v) = v ⊕ Δ` of Definition 4.2 meets the per-member form with error `0`
(`xorFamily_nonuniformRandomToRandom`, public so that other test files can use it), because
`u ⊕ Δ` is uniform when `u` is, so the notion is not contradictory; through the bridge this gives
the chosen-member form, which `xorFamily` meets by `xorFamily_randomToRandom`. A family whose
every member returns the word `[false]` fails the notion on one-bit words at every constant error
below `1/2` (`not_nonuniformRandomToRandom_constFalseFamily`): the test that reads the first bit
of its sample has advantage `1/2`. At error `0` this also follows from
`nonuniformRandomToRandom_zero_iff`, since a fixed word is nonuniformly distinguishable from a
uniform one.
-/

namespace CslibFrontierTests.Crypto.NonuniformRandomToRandom

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-- **The XOR family is `0`-random-to-random against distinguishers with advice**: for every
member `Δ`, `u ⊕ Δ` is uniform when `u` is, so every test has advantage `0`. -/
public theorem xorFamily_nonuniformRandomToRandom (outLen : ℕ → ℕ) :
    (xorFamily outLen).NonuniformRandomToRandom encBits outLen 0 := by
  intro member _ advice _ test _
  refine ⟨0, negligible_zero, fun n => le_of_eq ?_⟩
  have h : ProbComp.eval (BitString.sampleList (outLen n) >>= (xorFamily outLen).apply n (member n))
      = BitString.uniformList (outLen n) := by
    simp only [xorFamily, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    exact (PMF.bind_pure_comp _ _).trans (BitString.uniformList_map_listXor (outLen n) (member n))
  rw [h, Game.advantage_self]
  simp

/-- The bridge applied to the XOR family gives the chosen-member form, which
`xorFamily_randomToRandom` proves directly. -/
example (outLen : ℕ → ℕ) : (xorFamily outLen).RandomToRandom encBits outLen 0 :=
  (xorFamily_nonuniformRandomToRandom outLen).randomToRandom

/-- A family with one member, which returns `[false]` on every word. -/
private def constFalseFamily : FunctionFamily Unit := ⟨fun _ _ _ => pure [false]⟩

/-- The member of `constFalseFamily` applied to a uniform bit is the fixed word `[false]`. -/
private theorem eval_constFalseFamily (n : ℕ) :
    ProbComp.eval (BitString.sampleList 1 >>= constFalseFamily.apply n ()) = PMF.pure [false] := by
  simp only [constFalseFamily, BitString.eval_sampleList, bind_pure_comp, ProbComp.eval_map]
  exact PMF.map_const _ _

/-- **`NonuniformRandomToRandom` fails for the constant family `constFalseFamily`** on one-bit
words at every constant error `c < 1/2`: its output is the fixed word `[false]`, and the test that
reads the first bit of its sample, without advice, has advantage `1/2` at every parameter. -/
theorem not_nonuniformRandomToRandom_constFalseFamily {c : ℝ≥0} (hc : c < 1 / 2) :
    ¬ constFalseFamily.NonuniformRandomToRandom encUnit (fun _ => 1) (fun _ => c) := by
  intro h
  obtain ⟨ν, hν, hle⟩ := h (fun _ => ()) (PolynomiallyBounded.const _) (fun _ => [])
    (PolynomiallyBounded.const _) (fun input => pure (input.2.headD false)) (by realize_ppt)
  have hreal (n : ℕ) : distinguishingGame
      (ProbComp.eval (BitString.sampleList 1 >>= constFalseFamily.apply n ()))
      (fun word => pure (word.headD false)) = PMF.pure false := by
    rw [eval_constFalseFamily]
    simp [distinguishingGame_eq_bind]
  have hideal : distinguishingGame (BitString.uniformList 1)
      (fun word => pure (word.headD false)) = PMF.uniformOfFintype Bool := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, BitString.uniformList_succ]
    simp [distinguishingGame_eq_bind]
  have hadv : Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) = 1 / 2 := by
    rw [← NNReal.coe_inj, Game.coe_advantage]
    norm_num [Game.succProbability, ENNReal.toNNReal_ofNat]
  refine not_negligible_const (tsub_pos_of_lt hc).ne' (negligible_of_le hν fun n => ?_)
  have hn := hle n
  dsimp only at hn
  rw [hreal, hideal, hadv] at hn
  exact tsub_le_iff_left.mpr hn

/-- At error `0`, the refutation also follows from `nonuniformRandomToRandom_zero_iff`: the
member's output `[false]` is a fixed word, which is nonuniformly distinguishable from a uniform
bit. -/
example : ¬ constFalseFamily.NonuniformRandomToRandom encUnit (fun _ => 1) 0 := by
  intro h
  have hind := FunctionFamily.nonuniformRandomToRandom_zero_iff.mp h (fun _ => ())
    (PolynomiallyBounded.const _)
  simp only [eval_constFalseFamily] at hind
  exact not_nonuniformlyIndistinguishable_pure_uniformList (fun _ => [false])
    (.of_forall fun _ => le_rfl) hind

end CslibFrontierTests.Crypto.NonuniformRandomToRandom
