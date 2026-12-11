/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.HardCore
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Tactic.PPT

/-! Finite/list security agreement, honest sampling programs, and hard-core prediction tests. -/

namespace CslibFrontierTests.HardCore

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

-- The finite-test restriction is inhabited for every declared output length.
example (length : ℕ → ℕ) :
    IsPPTBitStringTest (fun n (_ : BitString (length n)) => PMF.pure true) :=
  ⟨fun _ _ => pure true, by ppt, fun _ _ => rfl⟩

-- Security without stretching is inhabited, and the bridge includes the empty seed.
example : (PRG.wordFamily id id).Secure IsPPTBitStringTest := by
  apply (PRG.wordFamily_secure_iff (fun _ => rfl)).mpr
  rw [show generatorEnsemble id = BitString.uniformList from funext fun _ => PMF.map_id _]
  exact ComputationallyIndistinguishable.refl BitString.uniformList

-- No security hypothesis is needed to compute the declared output length of a concrete generator.
example : ComputableInPolyTime (fun n => n + 1) encUnary encUnary :=
  PRG.polyTime_length (generator := fun word : List Bool => word ++ [false]) (by fun_prop) (by simp)

example (adversary : Distinguisher) (ha : IsPPT encBool adversary) :
    IsPPT encBool (fun n _ => prgIdealGame (fun k => k * k + 1) adversary n) := by ppt

section

attribute [local irreducible] hardCorePredictor prgRealGame prgIdealGame

-- Folded reduction programs compose with new parameters and auxiliary inputs.
example (adversary : Distinguisher) (ha : IsPPT encBool adversary) :
    IsPPT encBool (fun n word => hardCorePredictor adversary true (n + 1) (word ++ word)) := by
  ppt

end

-- A fresh fair trial predicts a perfectly distinguishing label exactly.
example (truth : Bool) :
    ProbComp.eval ((fun guess => guess == truth) <$>
      bitPredictor (fun trial => pure (trial == truth))) = PMF.pure true := by
  have h (trial : Bool) : ((if trial = truth then trial else !trial) == truth) = true := by
    cases trial <;> cases truth <;> decide
  simp [bitPredictor, trialPredictor, PMF.map, Function.comp_def, h]

-- A constant image hides the uniform seed's first bit perfectly for every nonempty length.
private theorem hidden_head (adversary : Distinguisher) (n : ℕ) :
    ProbComp.eval (predictionGame (fun _ => []) (fun word => word.headD false) adversary (n + 1)) =
      PMF.uniformOfFintype Bool := by
  simp only [predictionGame, predictionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList_succ, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.headD_cons,
    ProbComp.eval_pure, PMF.bind_const]
  rw [PMF.bind_comm]
  convert PMF.bind_const (ProbComp.eval (adversary (n + 1) [])) (PMF.uniformOfFintype Bool) using 1
  congr 1 with guess : 1
  ext bit
  cases guess <;> cases bit <;> simp [PMF.bind_apply]

-- The hard-core definition has a concrete instance; it does not assume one-wayness of f.
example : Cslib.Crypto.HardCore (fun _ => []) (fun word => word.headD false) := by
  refine ⟨by fun_prop, fun adversary _ => ?_⟩
  apply negligible_zero.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : n ≠ 0)
  simp only [hidden_head, Game.advantage_self]

-- A primitive's plain certificate composes directly in an ordinary client proof.
example {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (h : Cslib.Crypto.HardCore f predicate) :
    ComputableInPolyTime (fun word => !(predicate word)) encBits encBool := by
  have hp := h.polyTime
  fun_prop

end CslibFrontierTests.HardCore

/-! Complete hashed-parity observations, ordinary program clients and encoded tape budgets. -/

namespace CslibFrontierTests.HashedParity

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Cslib.Crypto.Pseudoentropy
open Cslib.Crypto.Pseudoentropy.HashPair Turing.MultiTapeTM
open Cslib.Probability.PMF

-- The sampler contract is inhabited even for a maximally noninjective function.
-- This supplies no one-wayness assumption and makes no security claim about that function.
private noncomputable def constantPair : SamplablePair :=
  pair (fun _ => []) (by fun_prop) (fun _ _ => ())
    (fun _ => ⟨fun _ => [], fun _ _ _ => Subsingleton.elim _ _⟩) (fun _ _ => rfl)

example : IsPPTOn encUnary (encProd encBits encBool) constantPair.sample := constantPair.efficient

-- Named programs compose with computed parameters under an alternative caller encoding.
example : IsPPTOn (encProd (encList encBool) encUnary) (encProd encBits encBool)
    (fun input : List Bool × ℕ => sample List.reverse (input.2 + input.1.length)) := by ppt

-- The five-sample inverter accepts a typed Boolean callback and an unbounded auxiliary word.
example : IsPPT encBits
    (wordInverter List.reverse (fun input coins => input.2 == coins) 2 3 3) := by ppt

-- No hidden parity remains in dimension zero, despite the nontrivial sampled hash length.
example : (ProbComp.eval (sample id 0)).map Prod.snd = PMF.pure false := by
  simp [sample, sampleList, ProbComp.eval_map, Function.comp_def, PMF.map,
    PMF.bind_const]

-- Distinguish retained fields, even when the function image and digest agree.
example : wordObservation [] 0 [true] [false] [false] ≠
    wordObservation [] 0 [true] [false] [true] := by decide

example : wordObservation [] 0 [false] [false] [true] ≠
    wordObservation [] 0 [true] [false] [true] := by decide

-- At dimension 8 the maximal index is 15. The old 2*n allowance misses four cells;
-- small dimensions could hide this error in the additive slack.
example : (encProd encUnary encBits (8,
    wordObservation [] 15 (List.replicate 128 false) (List.replicate 16 false)
      (List.replicate 8 false))).length + 1 = 348 := by
  simp only [wordObservation, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  norm_num

example : coinBudget 1 1 8 0 = 352 := by decide

example : ¬ (encProd encUnary encBits (8,
    wordObservation [] 15 (List.replicate 128 false) (List.replicate 16 false)
      (List.replicate 8 false))).length + 1 ≤
      2 * (hashCount 8 * 8) + 4 * hashCount 8 + 2 * 8 + 8 := by
  simp only [wordObservation, length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
    show hashCount 8 = 16 from by decide]
  norm_num

-- The actual bound also covers arbitrary images and every supported digest length.
example (c d n : ℕ) (image : List Bool) (index : Fin (hashCount n))
    (matrix : BitString (hashCount n * n)) (digest : BitString (index.val + 1))
    (query : BitString n) :
    c * ((encProd encUnary encBits (n, wordObservation image index.val (List.ofFn matrix)
      (List.ofFn digest) (List.ofFn query))).length + 1) ^ d ≤
        coinBudget c d n image.length :=
  observation_coinBudget_le c d n image index matrix digest query

-- Dot notation works outside the construction namespace, with an empty hash prefix.
example (precision : ℕ) (hp : 0 < precision) :
    (∑ x : BitString 1, (PMF.uniformOfFintype (BitString 1) x).toReal *
      (2 * GoldreichLevin.agreement (fun _ => false) x - 1)) ≤
      1 / (precision : ℝ) + 2 * Real.sqrt (1 * collisionProbability
        (PMF.uniformOfFintype (BitString 1))) +
      2 * (((guessInverter (fun _ : BitString 1 => ())
        (fun _ : Unit => fun _ : BitString 0 × Unit => fun _ => false)
        (PMF.pure ()) precision ()).map (fun _ => true)) true).toReal := by
  have hhash : IsTwoUniversal (PMF.pure ())
      (fun _ : Unit => fun _ : BitString 1 => (0 : BitString 0)) := by
    intro x y hxy
    simp
  simpa using hhash.correlation_le_guessInverter (hash := fun _ _ => (0, ()))
    (fun _ : BitString 1 => ()) ()
    (PMF.uniformOfFintype (BitString 1)) (by intros; rfl)
    (fun _ : Unit => fun _ : BitString 0 × Unit => fun _ => false) precision hp

end CslibFrontierTests.HashedParity
