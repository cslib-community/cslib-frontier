/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CollisionResistant
import CslibFrontier.Crypto.Computational.MerkleDamgard
import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthPadding
import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened
import CslibFrontier.Crypto.Computational.MerkleDamgard.Multicollision
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Support

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Merkle–Damgård, Length Strengthening, and Joux Multicollisions

Consolidates concrete witnesses for `MerkleDamgard`, `LengthPadding`, `LengthStrengthened`, and
`Multicollision`:
1. `mdBlocks`, `merkleDamgard`, and `extractMerkleDamgardCollision` / `extractChainCollision` on a
   concrete `2n → n` XOR compression function, plus `not_collisionResistant_constHash`.
2. `mdLengthBlocks` padding and `2 ^ (n / 2)` overflow counterexamples (`n = 4`), known-answer
   digests, and the `n = 4` wrapper separation (`1` vs `0`) on `lengthStrengthenedMD`.
3. Joux collision-chain positive/negative boundary witnesses and a concrete `3 / 4` non-vacuity
   instantiation for `merkleDamgardBitJouxFinder`.
-/

namespace CslibFrontierTests.Crypto.MerkleDamgard

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Basic Merkle–Damgård collision extraction and non-vacuity -/

private def xorCompress (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

private theorem length_xorCompress (k x : List Bool) : (xorCompress k x).length = k.length := by
  simp [xorCompress]

example :
    mdBlocks 2 [] = [[false, false]] ∧
    mdBlocks 2 [false, true] = [[false, false], [true, false], [true, true]] ∧
    merkleDamgard xorCompress [false, false] [] = [false, false] ∧
    merkleDamgard xorCompress [false, false] [false, false] = [false, false] ∧
    extractMerkleDamgardCollision xorCompress [false, false] [] [false, false] =
      ([false, false, false, false], [true, false, true, false]) := by
  decide

example : isCollision xorCompress validCompressionInput 2 [false, false]
    (extractMerkleDamgardCollision xorCompress [false, false] [] [false, false]).1
    (extractMerkleDamgardCollision xorCompress [false, false] [] [false, false]).2 = true :=
  isCollision_extractMerkleDamgardCollision (fun x _ => length_xorCompress [false, false] x)
    (by decide) (by decide) rfl

-- Boneh–Shoup Theorem 8.3 Case 1 (final blocks differ) and Case 2 (equal block lengths).
example :
    isCollision xorCompress validCompressionInput 2 [false, false]
      (extractChainCollision xorCompress [false, false] [false, false]
        [[false, false]] [[true, false], [true, false]]).1
      (extractChainCollision xorCompress [false, false] [false, false]
        [[false, false]] [[true, false], [true, false]]).2 = true ∧
    isCollision xorCompress validCompressionInput 2 [false, false]
      (extractChainCollision xorCompress [false, false] [false, false]
        [[false, false], [false, false]] [[true, false], [true, false]]).1
      (extractChainCollision xorCompress [false, false] [false, false]
        [[false, false], [false, false]] [[true, false], [true, false]]).2 = true :=
  ⟨isCollision_extractChainCollision_of_getLast?_ne
      (fun x _ => length_xorCompress [false, false] x) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
   isCollision_extractChainCollision_of_length_eq
      (fun x _ => length_xorCompress [false, false] x) rfl
      (by decide) (by decide) rfl (by decide) rfl⟩

private def constHash (k _ : List Bool) : List Bool := k

/-- `constHash` is not collision-resistant: outputting `([false], [true])` succeeds with
probability `1` at every security parameter. -/
private theorem not_collisionResistant_constHash : ¬ CollisionResistant constHash := by
  let finder : CollisionFinder := fun _ _ => pure ([false], [true])
  have hPPT : IsPPT (encProd encBits encBits) finder := by
    change IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun _ => pure ([false], [true]))
    exact (ComputableInPolyTime.const ([false], [true])).isPPTOn
  refine not_collisionResistantOn_of_le_succProbability one_ne_zero finder hPPT fun n => ?_
  have heval : ProbComp.eval (collisionGame constHash (fun _ _ => true) finder n) =
      PMF.pure true := by
    have hbne : ([false] != [true]) = true := rfl
    simp only [collisionGame, finder, constHash, isCollision, hbne, Bool.and_self,
      beq_self_eq_true, pure_bind, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.bind_const]
  rw [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-! ### 2. Length-strengthened padding, overflow boundaries, and wrapper separation -/

example :
    mdLengthBlocks 4 [true] = [[true, true, false, true]] ∧
    mdLengthBlocks 4 [true, false] = [[true, false, true, false], [false, false, true, false]] ∧
    mdLengthBlockCount 4 (List.replicate 13 false) = 2 ^ (4 / 2) ∧
    mdLengthBlocks 4 (List.replicate 5 false) <:+ mdLengthBlocks 4 (List.replicate 13 false) ∧
    mdLengthBlockCount 4 (List.replicate 10 false) = 2 ^ (4 / 2) ∧
    (mdLengthPad 4 (List.replicate 10 false)).length ≠
      mdLengthBlockCount 4 (List.replicate 10 false) * 4 ∧
    (mdLengthBlocks 4 (List.replicate 10 false)).flatten ≠
      mdLengthPad 4 (List.replicate 10 false) ∧
    lengthStrengthenedMD xorCompress [false, false, false, false] [] =
      [true, false, false, true] ∧
    lengthStrengthenedMD xorCompress [false, false, false, false]
      [true, false, true, true, false] = [true, true, false, true] ∧
    mdLengthBlocks 4 [false, false] <:+ mdLengthBlocks 4 (List.replicate 26 false) := by
  decide

private def validFive (_ : ℕ) (m : List Bool) : Bool := decide (m.length = 5)

private noncomputable def fiveBitCollider : CollisionFinder :=
  fun _ _ => pure ([true, false, false, false, false], [false, false, false, false, true])

private theorem forall_length_eq_four {P : List Bool → Prop}
    (h : ∀ a b c d : Bool, P [a, b, c, d]) : ∀ k : List Bool, k.length = 4 → P k := by
  rintro (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩) hk <;>
    first
    | (simp only [List.length_nil, List.length_cons] at hk; omega)
    | exact h a b c d

private theorem eval_collisionGame_four_eq_pure
    (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    (m₁ m₂ : List Bool) (b : Bool)
    (hb : ∀ a c d e : Bool, isCollision H valid 4 [a, c, d, e] m₁ m₂ = b) :
    ProbComp.eval (collisionGame H valid (fun _ _ => pure (m₁, m₂)) 4) = PMF.pure b := by
  unfold collisionGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  rw [BitString.eval_sampleList] at hk
  have hklen : k.length = 4 := BitString.length_of_mem_support_uniformList hk
  refine congrArg PMF.pure ?_
  clear hk
  revert k hklen
  exact forall_length_eq_four hb

-- On valid 5-bit inputs at `n = 4`, the hash collision game equals the wrapper game (`= 1`).
example :
    Game.succProbability
        (ProbComp.eval
          (collisionGame (lengthStrengthenedMD xorCompress) validFive fiveBitCollider 4)) =
      Game.succProbability
        (ProbComp.eval
          (collisionGame xorCompress validCompressionInput
            (lengthStrengthenedWrapper xorCompress validFive fiveBitCollider) 4)) ∧
      Game.succProbability
          (ProbComp.eval
            (collisionGame (lengthStrengthenedMD xorCompress) validFive fiveBitCollider 4)) =
        1 := by
  have hlen : ∀ k x, k.length = 4 → x.length = 2 * 4 → (xorCompress k x).length = 4 :=
    fun k x hk _ => (length_xorCompress k x).trans hk
  have hbound : ∀ m, validFive 4 m = true → mdLengthBlockCount 4 m < 2 ^ (4 / 2) := by
    intro m hm
    unfold validFive at hm
    simp only [decide_eq_true_eq] at hm
    unfold mdLengthBlockCount
    omega
  refine ⟨succProbability_collisionGame_lengthStrengthenedMD_eq xorCompress validFive
    fiveBitCollider 4 hlen hbound, ?_⟩
  have htrue :
      ProbComp.eval
          (collisionGame (lengthStrengthenedMD xorCompress) validFive fiveBitCollider 4) =
        PMF.pure true :=
    eval_collisionGame_four_eq_pure (lengthStrengthenedMD xorCompress) validFive
      [true, false, false, false, false] [false, false, false, false, true] true
      fun a b c d => by cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [htrue, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private def zeroCompress (k _ : List Bool) : List Bool := List.replicate k.length false

private noncomputable def overflowAdversary : CollisionFinder :=
  fun _ _ => pure ([false, false], List.replicate 26 false)

-- Overflow separation at `n = 4`: `[false, false]` and `List.replicate 26 false` collide in
-- `lengthStrengthenedMD` (`1`), but `lengthStrengthenedWrapper` finds no collision (`0`).
example :
    Game.succProbability
        (ProbComp.eval
          (collisionGame (lengthStrengthenedMD zeroCompress) (fun _ _ => true)
            overflowAdversary 4)) = 1 ∧
      Game.succProbability
        (ProbComp.eval
          (collisionGame zeroCompress validCompressionInput
            (lengthStrengthenedWrapper zeroCompress (fun _ _ => true) overflowAdversary) 4)) =
        0 := by
  constructor
  · have htrue :
        ProbComp.eval
            (collisionGame (lengthStrengthenedMD zeroCompress) (fun _ _ => true)
              overflowAdversary 4) =
          PMF.pure true :=
      eval_collisionGame_four_eq_pure (lengthStrengthenedMD zeroCompress) (fun _ _ => true)
        [false, false] (List.replicate 26 false) true
        fun a b c d => by cases a <;> cases b <;> cases c <;> cases d <;> decide
    simp only [htrue, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  · have hfalse :
        ProbComp.eval
            (collisionGame zeroCompress validCompressionInput
              (lengthStrengthenedWrapper zeroCompress (fun _ _ => true) overflowAdversary) 4) =
          PMF.pure false := by
      unfold collisionGame lengthStrengthenedWrapper overflowAdversary
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
      rw [BitString.eval_sampleList] at hk
      have hklen : k.length = 4 := BitString.length_of_mem_support_uniformList hk
      refine congrArg PMF.pure ?_
      clear hk
      revert k hklen
      refine forall_length_eq_four ?_
      intro a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    simp only [hfalse, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero]

/-! ### 3. Joux multicollision chains, negative boundaries, and non-vacuity -/

example :
    IsCollisionChain (fun t m : ℕ => t + m % 2) 0 [(0, 2), (1, 3)] ∧
    jouxMessage [((0 : ℕ), 2), (1, 3)] ![true, false] = [2, 1] ∧
    ¬ IsCollisionChain (fun t m : ℕ => t * m) 1 [(2, 3)] ∧
    (Finset.univ.image (jouxMessage [((0 : ℕ), 0)])).card = 1 := by
  refine ⟨by simp [IsCollisionChain], by decide, by simp [IsCollisionChain], by decide⟩

example (t : ℕ) (p : ℕ × ℕ) : ¬ IsCollisionChain (fun _ m : ℕ => m) t [p] := by
  simp only [IsCollisionChain, and_true, not_and]
  exact fun hne h => hne h.symm

example : isCollision (merkleDamgard fun _ x => x.take 1) (fun _ _ => true) 0 [false] [false]
    [true] = true := by
  have hc : IsCollisionChain
      (fun t (m : BitString 1) => merkleDamgardChain (fun _ x => x.take 1) [false] t
        ((List.ofFn m).map (mdDataBlock [false].length)))
      ((fun _ x => x.take 1) [false] (List.replicate [false].length false ++
        mdEndBlock [false].length)) [(![false], ![true])] :=
    ⟨by decide, by decide, trivial⟩
  refine isCollision_of_isMulticollision (isMulticollision_merkleDamgard_of_chain hc) ?_ ?_
    (by decide) rfl rfl
  · exact Finset.mem_image.mpr ⟨![false], Finset.mem_univ _, by decide⟩
  · exact Finset.mem_image.mpr ⟨![true], Finset.mem_univ _, by decide⟩

private theorem test_attempt_failure_le :
    Real.exp (-(((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) / (2 * 2 ^ 1))) +
      (Nat.choose 5 2 : ℕ) * ((2 : ℝ) ^ 8)⁻¹ ≤ 9 / 128 := by
  have he : Real.exp (-(((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) / (2 * 2 ^ 1))) ≤ 1 / 32 :=
    (Real.exp_le_half_pow 5 (by norm_num)).trans_eq (by norm_num)
  have hc : ((Nat.choose 5 2 : ℕ) : ℝ) * ((2 : ℝ) ^ 8)⁻¹ = 10 / 256 := by
    norm_num [Nat.choose]
  rw [hc]
  linarith

-- Concrete non-vacuity: 361 evaluations give an 8-collision on `merkleDamgard` with prob ≥ 3/4.
example (h : List Bool → List Bool → List Bool)
    (hlen : ∀ x, x.length = 2 * [false].length → (h [false] x).length = [false].length) :
    (3 / 4 : ℝ) ≤
      ((ProbComp.eval ((merkleDamgardBitJouxFinder 1 8 5 9 3).run
        fun x => pure (h [false] x))).toOuterMeasure
          (bitMulticollisionOutputs h [false] 8 3)).toReal :=
  (by norm_num : (3 / 4 : ℝ) ≤ 1 - 2 ^ 3 * ((1 + 9 / 128) / 2) ^ 9 / 2).trans
    (merkleDamgardBitJouxFinder_success hlen 8 5 test_attempt_failure_le 9 3)

end CslibFrontierTests.Crypto.MerkleDamgard
