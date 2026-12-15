/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Truncation
import CslibFrontier.Crypto.Protocols.MPC.ABY3.Concrete
import CslibFrontier.Crypto.Protocols.MPC.ABY3.Reshare
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked Non-Vacuity and Boundary Witnesses for ABY3

Evaluates the ABY3 dot-product sharing and fixed-point truncation (`Trunc1` and `Trunc2`) at
concrete parameters (`k = 8, d = 2, x = -20` over `ZMod 256`), and checks that each no-wrap
predicate is needed: when it fails, the truncation error exceeds `1`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.ABY3

open Cslib.Crypto.Protocols.MPC.Replicated3PC
open Cslib.Crypto.Protocols.MPC.ABY3

private def witnessDotX : Fin 4 → RSS3Share (ZMod (2 ^ 8))
  | 0 => ![10, 20, -29]
  | 1 => ![5, 7, -10]
  | 2 => ![30, 40, -75]
  | 3 => ![12, 13, -26]

private def witnessDotY : Fin 4 → RSS3Share (ZMod (2 ^ 8))
  | 0 => ![1, 1, 1]
  | 1 => ![2, 1, 1]
  | 2 => ![2, 2, 2]
  | 3 => ![5, 6, -10]

private def witnessZero256 : RSS3Share (ZMod (2 ^ 8)) := ![17, 29, -46]

private def witnessShareNeg20 : RSS3Share (ZMod (2 ^ 8)) := ![100, 50, 86]

/-- Concrete witness (`k = 8, d = 2, x = -20`): length-4 dot product equals `-20`, `trunc1` has
error `≤ 1`, and the exact wrap probabilities of `trunc1` and `trunc2` equal `20 / 256`. -/
private theorem witness_aby3_k8_d2_neg20 :
    reconstruct (dotProdShare witnessDotX witnessDotY witnessZero256) = (-20 : ZMod (2 ^ 8)) ∧
    |trunc1 8 2 (witnessShareNeg20 0) (witnessShareNeg20 1 + witnessShareNeg20 2) -
      (-20 : ℤ) / (2 ^ 2 : ℤ)| ≤ 1 ∧
    trunc1WrapProb 8 (-20) = (20 : ℝ) / 256 ∧
    trunc2WrapProb 8 (-20) = (20 : ℝ) / 256 := by
  have hzero : reconstruct witnessZero256 = 0 := by
    simp only [reconstruct, witnessZero256, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hshare : reconstruct witnessShareNeg20 = (-20 : ZMod (2 ^ 8)) := by decide
  have hsum : witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
      ((-20 : ℤ) : ZMod (2 ^ 8)) := by
    rw [show witnessShareNeg20 0 + (witnessShareNeg20 1 + witnessShareNeg20 2) =
        reconstruct witnessShareNeg20 by simp only [reconstruct]; ring, hshare]
    norm_num
  have hbound : |(-20 : ℤ)| ≤ (2 ^ 8 : ℤ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reconstruct_dotProdShare witnessDotX witnessDotY witnessZero256 hzero]
    simp only [Fin.sum_univ_four, reconstruct, witnessDotX, witnessDotY,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · exact trunc1_error_le_one_of_noWrap hsum (Or.inr ⟨by norm_num, by
      have hval : ((100 : ZMod (2 ^ 8)).val : ℤ) = 100 := by
        exact_mod_cast ZMod.val_natCast_of_lt (n := 2 ^ 8) (a := 100) (by norm_num)
      change ((100 : ZMod (2 ^ 8)).val : ℤ) < (2 ^ 8 : ℤ) - |(-20 : ℤ)|
      rw [hval]
      norm_num⟩)
  · rw [trunc1WrapProb_eq hbound]
    norm_num
  · rw [trunc2WrapProb_eq hbound]
    norm_num

/-- Negative boundary witness: when `Trunc1NoWrap` fails (`x = 20`, `u = 10 < 20`, `v = 10`),
`trunc1 8 2 u v` suffers a wrap-around error far exceeding `1` (proving `Trunc1NoWrap` is
essential). -/
theorem witness_trunc1_wrap_error :
    (10 : ZMod (2 ^ 8)) + (10 : ZMod (2 ^ 8)) = ((20 : ℤ) : ZMod (2 ^ 8)) ∧
    ¬ Trunc1NoWrap 8 20 (10 : ZMod (2 ^ 8)) ∧
    1 < |trunc1 8 2 (10 : ZMod (2 ^ 8)) (10 : ZMod (2 ^ 8)) - (20 : ℤ) / (2 ^ 2 : ℤ)| := by
  have h10 : (10 : ZMod (2 ^ 8)).val = 10 := ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    rcases h with ⟨_, hle⟩ | ⟨hneg, _⟩
    · rw [h10] at hle
      norm_num at hle
    · norm_num at hneg
  · simp only [trunc1, h10]
    norm_num

/-- Negative boundary witness: when `Trunc2NoWrap` fails (`x = 20`, `r = 250`,
`x + r.val = 270 ≥ 256`), `trunc2 8 2 (20 + r) r` suffers a wrap-around error far exceeding `1`. -/
theorem witness_trunc2_wrap_error :
    ¬ Trunc2NoWrap 8 20 (250 : ZMod (2 ^ 8)) ∧
    1 < |trunc2 8 2 ((20 : ZMod (2 ^ 8)) + 250) 250 - (20 : ℤ) / (2 ^ 2 : ℤ)| := by
  have h250 : (250 : ZMod (2 ^ 8)).val = 250 := ZMod.val_natCast_of_lt (by norm_num)
  have hsum : ((20 : ZMod (2 ^ 8)) + 250).val = 14 := by
    have heq : (20 : ZMod (2 ^ 8)) + 250 = (14 : ZMod (2 ^ 8)) := by decide
    rw [heq]
    exact ZMod.val_natCast_of_lt (by norm_num)
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := h.2
    rw [h250] at h2
    norm_num at h2
  · simp only [trunc2, h250, hsum]
    norm_num

/-! ### Checked Concrete-Security Regimes and Refutations (`ABY3.Concrete`) -/

section ConcreteExamples

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal NNReal

/-- Concrete `0`-error 1-privacy & real-vs-real input privacy witnesses for `dotProdProtocol`,
`b2aProtocol`, `b2yProtocol`, `a2bCarryViewRealGame`, and `trunc2ViewRealGame`. -/
example :
    let x0 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 2, 0]
    let y0 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 1, 2]
    let x1 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 2, 1]
    let y1 : Fin 1 → RSS3Share (ZMod 8) := fun _ => ![1, 1, 1]
    Game.IndistinguishableWithin
      (jointRealGame (dotProdProtocol 1 (ZMod 8)) noOracleWorld ({0} : Finset (Fin 3))
        (fun i => (fun j => partyHold (x0 j) i, fun j => partyHold (y0 j) i)))
      (jointRealGame (dotProdProtocol 1 (ZMod 8)) noOracleWorld ({0} : Finset (Fin 3))
        (fun i => (fun j => partyHold (x1 j) i, fun j => partyHold (y1 j) i)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  dotProdProtocol_inputIndistinguishableWithin ({0} : Finset (Fin 3)) (by decide) _ _ _ _
    (by
      funext i
      rcases i with ⟨i, hi⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      rfl)
    (by
      simp only [Fin.sum_univ_one, reconstruct]
      decide)
    (fun _ (_ : Unit) _ => True)

example :
    let b0 : RSS3Share (BitString 4) := ![0, fun _ => true, fun _ => true]
    let b1 : RSS3Share (BitString 4) := ![fun _ => true, fun _ => true, 0]
    Game.IndistinguishableWithin
      (jointRealGame (ABY3.b2aProtocol 4) noOracleWorld (∅ : Finset (Fin 3))
        (fun i => partyHold b0 i))
      (jointRealGame (ABY3.b2aProtocol 4) noOracleWorld (∅ : Finset (Fin 3))
        (fun i => partyHold b1 i))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  b2aProtocol_inputIndistinguishableWithin 4 _ _ ∅ (by decide)
    (by funext i; exact Finset.notMem_empty _ i.property |> False.elim)
    (by decide)
    _

example (x : RSS3Share (ZMod (2 ^ 8))) (i : Fin 3) :
    Game.IndistinguishableWithin (a2bCarryViewRealGame 8 x i) (a2bCarryViewIdealGame 8 x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  a2bCarryView_indistinguishableWithin 8 x i _

example (x0 x1 : RSS3Share (ZMod 16)) (i : Fin 3) :
    Game.IndistinguishableWithin (trunc2ViewRealGame x0 i) (trunc2ViewRealGame x1 i)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  trunc2View_inputIndistinguishableWithin x0 x1 i _

example (loc : (i : Fin 3) → ZMod 8 → ZMod 8) (x : Fin 3 → ZMod 8) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun y => loc 0 (y 0) + loc 1 (y 1) + loc 2 (y 2))
        ({0} : Finset (Fin 3)) (singlePartySim (fun _ => ZMod 8) (reshareSimView loc) {0}) x)
      (jointRealGame (reshareProtocol loc) noOracleWorld {0} x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  reshareProtocol_indistinguishableWithin loc {0} (by decide) x _

example (x : Fin 3 → (ZMod 8 × ZMod 8) × (ZMod 8 × ZMod 8)) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        rss3MulLocalOfHold (inp 0).fst (inp 0).snd 0 +
        rss3MulLocalOfHold (inp 1).fst (inp 1).snd 0 +
        rss3MulLocalOfHold (inp 2).fst (inp 2).snd 0)
        ({0} : Finset (Fin 3)) (singlePartySim (fun _ => ZMod 8)
          (reshareSimView fun _ p => rss3MulLocalOfHold p.fst p.snd 0) {0}) x)
      (jointRealGame (mulProtocol (ZMod 8)) noOracleWorld {0} x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  mulProtocol_indistinguishableWithin (ZMod 8) {0} (by decide) x _

example (lbl : Fin 4 → Bool → ZMod 8) (perm : BitString 4) :
    let b0 : RSS3Share (BitString 4) := ![0, fun _ => true, fun _ => true]
    let b1 : RSS3Share (BitString 4) := ![fun _ => true, fun _ => true, 0]
    let inp0 : (i : Fin 3) → B2YIn 4 (ZMod 8) i := fun i => match i with
      | 0 => (partyHold b0 0, (lbl, perm)) | 1 => partyHold b0 1 | 2 => partyHold b0 2
    let inp1 : (i : Fin 3) → B2YIn 4 (ZMod 8) i := fun i => match i with
      | 0 => (partyHold b1 0, (lbl, perm)) | 1 => partyHold b1 1 | 2 => partyHold b1 2
    Game.IndistinguishableWithin (jointRealGame (b2yProtocol 4 (ZMod 8)) noOracleWorld ∅ inp0)
      (jointRealGame (b2yProtocol 4 (ZMod 8)) noOracleWorld ∅ inp1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  b2yProtocol_inputIndistinguishableWithin _ _ lbl perm ∅ (by decide)
    (by funext i; exact Finset.notMem_empty _ i.property |> False.elim) (by decide) _

/-- Concrete `< 1` truncation slack regime (`b = 8, s = 8, k = 16`): `Trunc2` 1-bit precision
failure over inputs `|x| ≤ 256` has probability at most `(2 : ℝ≥0)⁻¹ ^ 8 < 1`. -/
example :
    (2 : ℝ≥0)⁻¹ ^ 8 < 1 ∧
    Game.SuccWithin (trunc1WrapGame fun _ => 8 + 8)
      (fun _ (_ : Unit) adv => ∀ x ∈ (adv ()).eval.support, |x| ≤ (2 ^ 8 : ℤ))
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 8) ∧
    Game.SuccWithin (trunc1ErrorGame (fun _ => 16) (fun _ => 2))
      (fun _ (_ : Unit) adv => ∀ x ∈ (adv ()).eval.support, |x| ≤ (2 ^ 8 : ℤ))
      (fun _ _ => ((2 ^ 8 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 16) ∧
    Game.SuccWithin (trunc2ErrorGame (fun _ => 8 + 8) (fun _ => 2))
      (fun _ (_ : Unit) adv => ∀ x ∈ (adv ()).eval.support, |x| ≤ (2 ^ 8 : ℤ))
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 8) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · exact trunc1Wrap_slack_succWithin (fun _ => 8) (fun _ => 8) (fun _ => 2 ^ 8) (fun _ => le_rfl)
      _ fun _ _ _ hw => hw
  · exact trunc1Error_succWithin (fun _ => 16) (fun _ => 2) (fun _ => 2 ^ 8) (fun _ => by norm_num)
      _ fun _ _ _ hw => hw
  · exact trunc2Error_slack_succWithin (fun _ => 8) (fun _ => 2) (fun _ => 8) (fun _ => 2 ^ 8)
      (fun _ => le_rfl) _ fun _ _ _ hw => hw

/-- Concrete `CloseTo` imperfect-randomness stability: when `dotProdProtocol` coins are perturbed
by `ε` per party, `1`-privacy holds within `ε 0 + ε 1 + ε 2`; noisy `Trunc2` wrap holds within
`B / 2 ^ k + δ`. -/
example (sampleCoins' : Fin 3 → ProbComp (ZMod 8)) (ε : Fin 3 → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval ((dotProdProtocol 1 (ZMod 8)).sampleCoins i)) (ε i : ℝ≥0∞))
    (x : Fin 3 → (Fin 1 → ZMod 8 × ZMod 8) × (Fin 1 → ZMod 8 × ZMod 8)) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        dotProdLocal (inp 0).fst (inp 0).snd +
        dotProdLocal (inp 1).fst (inp 1).snd +
        dotProdLocal (inp 2).fst (inp 2).snd)
        ({0} : Finset (Fin 3)) (singlePartySim (fun _ => ZMod 8)
          (reshareSimView fun _ p => dotProdLocal p.fst p.snd) ({0} : Finset (Fin 3))) x)
      (jointRealGame { dotProdProtocol 1 (ZMod 8) with sampleCoins := sampleCoins' }
        noOracleWorld ({0} : Finset (Fin 3)) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε 0 + ε 1 + ε 2) :=
  dotProdProtocol_perturbedCoins_indistinguishableWithin 1 (ZMod 8) ({0} : Finset (Fin 3))
    (by decide) x sampleCoins' ε hclose _

example (x : RSS3Share (ZMod 16)) (i : Fin 3)
    (μ : PMF (RSS3Share (ZMod 16))) {δ : ℝ≥0}
    (hclose : CloseTo μ (PMF.uniformOfFintype (RSS3Share (ZMod 16))) (δ : ℝ≥0∞)) :
    Game.IndistinguishableWithin (trunc2ViewNoisyRealGame x i μ) (trunc2ViewIdealGame (ZMod 16))
      (fun _ (_ : Unit) _ => True) (fun _ _ => δ) :=
  trunc2View_noisy_indistinguishableWithin x i μ hclose _

example (ν : ℕ → PMF (ZMod (2 ^ 16))) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (ν n) (PMF.uniformOfFintype (ZMod (2 ^ 16))) (δ n : ℝ≥0∞)) :
    Game.SuccWithin (trunc2WrapNoisyGame (fun _ => 16) ν)
      (fun _ (_ : Unit) adv => ∀ x ∈ (adv ()).eval.support, |x| ≤ (2 ^ 8 : ℤ))
      (fun n _ => ((2 ^ 8 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 16 + δ n) :=
  trunc2Wrap_noisy_succWithin (fun _ => 16) (fun _ => 2 ^ 8) (fun _ => by norm_num) ν δ hclose _
    fun _ _ _ hw => hw

/-- Concrete refutations: `2`-of-`3` `Trunc2` recovery, zero-mask `Trunc2`, zero-coin `B2A` (`P₂`
alone), and `|x| = 2 ^ 8` truncation wrap boundary all refute `< 1` security bounds. -/
example :
    let x0 : RSS3Share (ZMod 16) := 0
    let x1 : RSS3Share (ZMod 16) := ![1, 0, 0]
    ¬ Game.IndistinguishableWithin (trunc2TwoPartyRealGame x0 0 1)
        (trunc2TwoPartyRealGame x1 0 1)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_trunc2TwoParty_indistinguishableWithin (R := ZMod 16) (by decide) _ _
    (by simp only [reconstruct, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]; decide) _ _ 0 () trivial (by norm_num)

example :
    ¬ Game.IndistinguishableWithin
        (trunc2ViewNoisyRealGame (0 : RSS3Share (ZMod 16)) 0 (PMF.pure 0))
        (trunc2ViewNoisyRealGame (![1, 0, 0] : RSS3Share (ZMod 16)) 0 (PMF.pure 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_trunc2ZeroMask_indistinguishableWithin (R := ZMod 16) 0 ![1, 0, 0] 0
    (by simp only [reconstruct, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]; decide) _ _ 0 () trivial (by norm_num)

example :
    let zeroCoins : (i : Fin 3) → ProbComp (B2ACoins 4 i) := fun i => match i with
      | 0 => pure (0, 0) | 1 => pure 0 | 2 => pure 0
    let bZero : RSS3Share (BitString 4) := 0
    let bFlip : RSS3Share (BitString 4) := fun p j => if p = 1 ∧ j.val = 0 then true else false
    ¬ Game.IndistinguishableWithin
        (jointRealGame { ABY3.b2aProtocol 4 with sampleCoins := zeroCoins } noOracleWorld
          ({2} : Finset (Fin 3)) (fun p => partyHold bZero p))
        (jointRealGame { ABY3.b2aProtocol 4 with sampleCoins := zeroCoins } noOracleWorld
          ({2} : Finset (Fin 3)) (fun p => partyHold bFlip p))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_b2aZeroCoins_indistinguishableWithin 3 _ _ 0 () trivial (by norm_num)

example :
    let b0 : RSS3Share (BitString 4) := 0
    let b1 : RSS3Share (BitString 4) := ![fun _ => true, 0, 0]
    ¬ Game.IndistinguishableWithin
        (jointRealGame (ABY3.b2aProtocol 4) noOracleWorld ({0, 1} : Finset (Fin 3))
          (fun p => partyHold b0 p))
        (jointRealGame (ABY3.b2aProtocol 4) noOracleWorld ({0, 1} : Finset (Fin 3))
          (fun p => partyHold b1 p))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_b2a_indistinguishableWithin_of_two 4 (i := 0) (j := 1) (by decide) (by decide) (by decide)
    _ _ (by decide) _ _ 0 () trivial (by norm_num)

example :
    ¬ Game.SuccWithin (trunc1WrapGame (fun _ => 8)) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (trunc2WrapGame (fun _ => 8)) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_trunc1Wrap_succWithin_boundary (fun _ => 8) _ _ 0 () trivial (by norm_num),
   not_trunc2Wrap_succWithin_boundary (fun _ => 8) _ _ 0 () trivial (by norm_num)⟩

end ConcreteExamples

end CslibFrontierTests.Crypto.ABY3
