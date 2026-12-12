/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.TargetCollisionResistant
import CslibFrontier.Tactic.PPT

/-!
# Tests for target collision resistance and `uowhfTreeHash`

Provides concrete nonvacuous instances of `KeyedCompressionFamily` and `KeyedHashFamily`, tests
level-keyed binary-tree hashing and `exists_uowhfCandidateInput_collision` on both distinct-length
and equal-length colliding message pairs, checks plain `ComputableInPolyTime` and `IsPPTOn`
certificates, and verifies that `TargetCollisionResistantOn` rejects insecure families via explicit
two-stage PPT adversaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.TargetCollisionResistant

open Cslib Cslib.Crypto Cslib.ProbComp Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete keyed `2(n + 1) → (n + 1)` compression function with `n`-bit keys
(`keyLen ≠ blockLen`): XOR the two `(n + 1)`-bit halves of `x` with `padOrTake (n + 1) k`. -/
def xorKeyedEval (n : ℕ) (k x : List Bool) : List Bool :=
  let M := n + 1
  let halvesXor := (padOrTake M (x.take M)).zipWith Bool.xor (padOrTake M (x.drop M))
  halvesXor.zipWith Bool.xor (padOrTake M k)

theorem length_xorKeyedEval (n : ℕ) (k x : List Bool) :
    (xorKeyedEval n k x).length = n + 1 := by
  simp [xorKeyedEval]

theorem computableInPolyTime_xorKeyedEval :
    ComputableInPolyTime (fun ⟨n, k, x⟩ => xorKeyedEval n k x)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  have hp := ComputableInPolyTime.id'
    (encIn := encProd encUnary (encProd encBits encBits))
  have hM := hp.fst'.unary_add' (ComputableInPolyTime.const 1)
  have hleft := computableInPolyTime_padOrTake.comp
    (hM.prod (hp.snd'.snd'.bitsTakeWithInput hM))
  have hright := computableInPolyTime_padOrTake.comp
    (hM.prod (hp.snd'.snd'.bitsDropWithInput hM))
  exact ComputableInPolyTime.bitsZipWithInput Bool.xor
    (ComputableInPolyTime.bitsZipWithInput Bool.xor hleft hright)
    (computableInPolyTime_padOrTake.comp (hM.prod hp.snd'.fst'))

/-- Concrete nonvacuous `KeyedCompressionFamily` (`keyLen n = n`, `blockLen n = n + 1`). -/
def xorKeyedCompression : KeyedCompressionFamily where
  keyLen := id
  blockLen := fun n => n + 1
  eval := xorKeyedEval
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := by polytime
  polyTime := computableInPolyTime_xorKeyedEval
  le_blockLen := fun n => Nat.le_succ n
  length_eq := fun n k x _ _ => length_xorKeyedEval n k x

/-- Concrete nonvacuous `KeyedHashFamily` obtained via `KeyedCompressionFamily.treeHash`. -/
def xorTreeHashFamily : KeyedHashFamily :=
  xorKeyedCompression.treeHash

example (n : ℕ) (K msg : List Bool) (hK : K.length = (n + 1) * n) :
    (xorTreeHashFamily.eval n K msg).length = n + 1 :=
  xorTreeHashFamily.length_eq n K msg hK

-- Leaf encoding examples at block width M = 3:
example : uowhfLeaves 3 [] = [[false, false, false]] := rfl

example : uowhfLeaves 3 [true, false] = [[true, false, false], [false, false, false]] := rfl

-- Equal-length tree collision at n = 2 (`M = 3`, `κ = 2`, `K = replicate 6 false`):
-- `m₀ = [false, false]` and `m₁ = [true, true]` collide already at level `i = 0`, pair `j = 0`.
example :
    uowhfTreeHash xorKeyedEval id (fun m => m + 1) 2 (List.replicate 6 false) [false, false] =
      [false, true, false] := rfl

example :
    uowhfTreeHash xorKeyedEval id (fun m => m + 1) 2 (List.replicate 6 false) [true, true] =
      [false, true, false] := rfl

example :
    ∃ i ≤ 2, ∃ j < 2,
      let x₀ := uowhfCandidateInput xorKeyedEval 2 2 3 i j (List.replicate 6 false) [false, false]
      let x₁ := uowhfCandidateInput xorKeyedEval 2 2 3 i j (List.replicate 6 false) [true, true]
      x₀ ≠ x₁ ∧
        xorKeyedEval 2 (BitString.listRow 2 i (List.replicate 6 false)) x₀ =
          xorKeyedEval 2 (BitString.listRow 2 i (List.replicate 6 false)) x₁ :=
  exists_uowhfCandidateInput_collision (h := xorKeyedEval) (keyLen := id)
    (blockLen := fun m => m + 1) (n := 2) (B := 2)
    (K := List.replicate 6 false) (m₀ := [false, false]) (m₁ := [true, true])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun k x _ _ => length_xorKeyedEval 2 k x) (by decide) rfl

-- Distinct-length tree collision at n = 2 (`M = 3`, `κ = 2`, `K = replicate 6 false`):
-- `m₀ = []` (root `[false, false, false]`, lowBits `[false, false, false]`) and
-- `m₁ = [true]` (root `[true, false, false]`, lowBits `[true, false, false]`) collide at the
-- final length-block compression `i = 2`.
example :
    uowhfTreeHash xorKeyedEval id (fun m => m + 1) 2 (List.replicate 6 false) [] =
      [false, false, false] := rfl

example :
    uowhfTreeHash xorKeyedEval id (fun m => m + 1) 2 (List.replicate 6 false) [true] =
      [false, false, false] := rfl

example :
    ∃ i ≤ 2, ∃ j < 1,
      let x₀ := uowhfCandidateInput xorKeyedEval 2 2 3 i j (List.replicate 6 false) []
      let x₁ := uowhfCandidateInput xorKeyedEval 2 2 3 i j (List.replicate 6 false) [true]
      x₀ ≠ x₁ ∧
        xorKeyedEval 2 (BitString.listRow 2 i (List.replicate 6 false)) x₀ =
          xorKeyedEval 2 (BitString.listRow 2 i (List.replicate 6 false)) x₁ :=
  exists_uowhfCandidateInput_collision (h := xorKeyedEval) (keyLen := id)
    (blockLen := fun m => m + 1) (n := 2) (B := 1)
    (K := List.replicate 6 false) (m₀ := []) (m₁ := [true])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun k x _ _ => length_xorKeyedEval 2 k x) (by decide) rfl

/-- Explicit two-stage PPT adversary breaking `xorKeyedCompression` with probability `1` at every
security parameter `n` by choosing `0^{2(n+1)}` before seeing the key and returning `1^{2(n+1)}`. -/
def xorBreakAdversary : TargetCollisionFinder where
  choose n := pure (List.replicate (2 * (n + 1)) false, [])
  find n _ _ := pure (List.replicate (2 * (n + 1)) true)

theorem isPPT_xorBreakAdversary : xorBreakAdversary.IsPPT where
  choose := by
    dsimp only [xorBreakAdversary]
    ppt
  find := by
    dsimp only [xorBreakAdversary]
    ppt

-- Plain `IsPPTOn` certificate for `targetCollisionGame` and `uowhfTreeAdversary`:
example :
    IsPPTOn encUnary encBool
      (targetCollisionGame xorKeyedCompression.keyLen xorKeyedCompression.eval
        xorKeyedCompression.validInput xorBreakAdversary) :=
  isPPTOn_targetCollisionGame xorKeyedCompression.keyLen_polyTime xorKeyedCompression.polyTime
    xorKeyedCompression.computableInPolyTime_validInput isPPT_xorBreakAdversary

example :
    (uowhfTreeAdversary xorKeyedCompression.eval xorKeyedCompression.keyLen
      xorKeyedCompression.blockLen (fun n => n + 1) xorBreakAdversary).IsPPT :=
  isPPT_uowhfTreeAdversary xorKeyedCompression.polyTime xorKeyedCompression.keyLen_polyTime
    xorKeyedCompression.blockLen_polyTime (by polytime) isPPT_xorBreakAdversary

private theorem zipWith_xor_self (bs : List Bool) :
    bs.zipWith Bool.xor bs = List.replicate bs.length false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.zipWith_cons_cons, Bool.xor_self, ih, List.length_cons, List.replicate_succ]

/-- `xorKeyedCompression` is not target collision-resistant: `xorBreakAdversary` succeeds with
probability `1` at every security parameter `n`. -/
theorem not_targetCollisionResistant_xorKeyedCompression :
    ¬ xorKeyedCompression.TargetCollisionResistant := by
  refine not_targetCollisionResistantOn_of_le_succProbability one_ne_zero
    xorBreakAdversary isPPT_xorBreakAdversary fun n => ?_
  have hm_ne :
      (List.replicate (2 * (n + 1)) false != List.replicate (2 * (n + 1)) true) = true := by
    rw [bne_iff_ne]
    intro heq
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, List.replicate_succ, List.replicate_succ] at heq
    injection heq with head_eq
    exact Bool.noConfusion head_eq
  have heval_eq : ∀ k : List Bool,
      xorKeyedEval n k (List.replicate (2 * (n + 1)) false) =
        xorKeyedEval n k (List.replicate (2 * (n + 1)) true) := by
    intro k
    have htake_f : (List.replicate (2 * (n + 1)) false).take (n + 1) =
        List.replicate (n + 1) false := by
      rw [List.take_replicate, Nat.min_eq_left (by omega)]
    have hdrop_f : (List.replicate (2 * (n + 1)) false).drop (n + 1) =
        List.replicate (n + 1) false := by
      rw [List.drop_replicate]
      congr 1
      omega
    have htake_t : (List.replicate (2 * (n + 1)) true).take (n + 1) =
        List.replicate (n + 1) true := by
      rw [List.take_replicate, Nat.min_eq_left (by omega)]
    have hdrop_t : (List.replicate (2 * (n + 1)) true).drop (n + 1) =
        List.replicate (n + 1) true := by
      rw [List.drop_replicate]
      congr 1
      omega
    simp only [xorKeyedEval, htake_f, hdrop_f, htake_t, hdrop_t,
      padOrTake_eq_self List.length_replicate, zipWith_xor_self, List.length_replicate]
  have heval :
      ProbComp.eval
        (targetCollisionGame xorKeyedCompression.keyLen xorKeyedCompression.eval
          xorKeyedCompression.validInput xorBreakAdversary n) = PMF.pure true := by
    simp only [targetCollisionGame, xorBreakAdversary, xorKeyedCompression,
      KeyedCompressionFamily.validInput, isCollision, List.length_replicate, beq_self_eq_true,
      hm_ne, heval_eq, Bool.and_self, pure_bind, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_const]
  rw [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]

-- Finite-parameter boundary check: at `n = 1` (`2^1 = 2`-bit tree capacity), 3-bit messages
-- sharing their first pair and length collide regardless of `h`, `keyLen`, `blockLen`, and `K`
-- because `top.headD []` discards the second root.
example (h : ℕ → List Bool → List Bool → List Bool) (keyLen blockLen : ℕ → ℕ) (K : List Bool) :
    uowhfTreeHash h keyLen blockLen 1 K [false, false, false] =
      uowhfTreeHash h keyLen blockLen 1 K [false, false, true] := by
  simp [uowhfTreeHash, uowhfTreeLevels, uowhfTreeStep, uowhfLeaves, uowhfPairInput,
    BitString.listRows, List.range_succ]

-- Bridges from `CompressionFamily` / `HashFamily` and `treeHash` security endpoint type-check:
example {h : List Bool → List Bool → List Bool} (hh : CompressionFamily h) :
    hh.toKeyedCompressionFamily.treeHash.TargetCollisionResistant :=
  KeyedCompressionFamily.targetCollisionResistant_treeHash
    hh.targetCollisionResistant_toKeyedCompressionFamily

/-! ### Module exposure (`TreeState`, `uowhfTreeAdversary`) and `n = 0` witnesses -/

-- `TreeState`, `encTreeState`, and `treeStateDecoder` reduce across `module` boundaries:
example :
    let st : TreeState := ⟨true, 2, 1, [true, false], [false]⟩
    treeStateDecoder.decode (encTreeState st) = st ∧
      treeStateDecoder.decode [] = ⟨false, 0, 0, [], []⟩ :=
  ⟨rfl, rfl⟩

-- `uowhfTreeAdversary` unfolds transparently across `module` boundaries (plain `import`):
example (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen maxBlocks : ℕ → ℕ) (adv : TargetCollisionFinder) (n : ℕ) :
    (uowhfTreeAdversary h keyLen blockLen maxBlocks adv).choose n = (do
      let slot ← sampleDyadicIndex ((n + 1) * maxBlocks n)
      let choice ← adv.choose n
      let active := decide (slot < (n + 1) * maxBlocks n)
      let i := if active then slot / maxBlocks n else 0
      let j := if active then slot % maxBlocks n else 0
      let front ← BitString.sampleList (i * keyLen n)
      let x₀ := uowhfCandidateInput h n (keyLen n) (blockLen n) i j front choice.1
      return (x₀, encTreeState ⟨active, i, j, front, choice.2⟩)) :=
  rfl

example (h : ℕ → List Bool → List Bool → List Bool)
    (keyLen blockLen maxBlocks : ℕ → ℕ) (adv : TargetCollisionFinder)
    (n : ℕ) (savedState kStar : List Bool) :
    (uowhfTreeAdversary h keyLen blockLen maxBlocks adv).find n savedState kStar = (do
      let s := treeStateDecoder.decode savedState
      let i := min n s.level
      let back ← BitString.sampleList ((n - i) * keyLen n)
      let m₁ ← adv.find n s.state (s.front ++ kStar ++ back)
      return if s.active then
        uowhfCandidateInput h n (keyLen n) (blockLen n) i s.block s.front m₁
      else []) :=
  rfl

-- `exists_uowhfCandidateInput_collision` applies directly at `n = 0` without `1 ≤ n`:
example (K m₀ m₁ : List Bool) (hm₀ : m₀.length < 2 ^ 0) (hm₁ : m₁.length < 2 ^ 0)
    (hne : m₀ ≠ m₁)
    (hcol : uowhfTreeHash xorKeyedEval id (fun m => m + 1) 0 K m₀ =
      uowhfTreeHash xorKeyedEval id (fun m => m + 1) 0 K m₁) :
    ∃ i ≤ 0, ∃ j < 1,
      let x₀ := uowhfCandidateInput xorKeyedEval 0 0 1 i j K m₀
      let x₁ := uowhfCandidateInput xorKeyedEval 0 0 1 i j K m₁
      x₀ ≠ x₁ ∧
        xorKeyedEval 0 (BitString.listRow 0 i K) x₀ =
          xorKeyedEval 0 (BitString.listRow 0 i K) x₁ :=
  exists_uowhfCandidateInput_collision (h := xorKeyedEval) (keyLen := id)
    (blockLen := fun m => m + 1) (n := 0) (B := 1) (K := K) (m₀ := m₀) (m₁ := m₁)
    (by decide) (by decide) (by omega) hm₀ hm₁
    (fun k x _ _ => length_xorKeyedEval 0 k x) hne hcol

-- `succProbability_targetCollisionGame_uowhfTreeHash_le` applies at `n = 0` without `1 ≤ n`:
example :
    let adv : TargetCollisionFinder := ⟨fun _ => pure ([], []), fun _ _ _ => pure []⟩
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (fun m => (m + 1) * m)
          (uowhfTreeHash xorKeyedEval id (fun m => m + 1)) (fun _ _ => true) adv 0)) ≤
      (dyadicSize ((0 + 1) * 1) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (targetCollisionGame id xorKeyedEval (fun m x => x.length == 2 * (m + 1))
              (uowhfTreeAdversary xorKeyedEval id (fun m => m + 1) (fun _ => 1) adv) 0)) := by
  refine succProbability_targetCollisionGame_uowhfTreeHash_le
    (h := xorKeyedEval) (keyLen := id) (blockLen := fun m => m + 1) (maxBlocks := fun _ => 1)
    ⟨fun _ => pure ([], []), fun _ _ _ => pure []⟩ 0 (by decide) (by decide)
    (fun k x _ _ => length_xorKeyedEval 0 k x) ?_ ?_
  · intro choice hc
    have hEq : choice = ([], []) := by simpa only [ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] using hc
    subst hEq
    exact ⟨by decide, by decide⟩
  · intro _ _ _ _ m₁ hm₁
    have hEq : m₁ = [] := by simpa only [ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] using hm₁
    subst hEq
    decide

end CslibFrontierTests.Crypto.TargetCollisionResistant
