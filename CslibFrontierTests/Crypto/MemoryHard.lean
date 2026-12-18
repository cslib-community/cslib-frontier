/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.MemoryHard.Pebbling
import CslibFrontier.Crypto.Primitives.MemoryHard.CMC
import CslibFrontier.Crypto.Primitives.MemoryHard.ParallelRO
import Mathlib.Tactic.NormNum

/-!
# Memory-hard functions and DAG parallel pebbling tests
-/

set_option linter.privateModule false

/-!
## Checked witnesses, negative instances, and parameter regimes

Concrete `decide`-checked parallel pebbling steps and sequences on small DAGs (4-vertex path,
4-vertex diamond, and complete DAG `K_4^→`), positive depth-robustness and quadratic CMC witnesses,
failing non-depth-robust instances (`⊥` and `starDigraph`) with linear CMC, honest evaluator
witnesses, and concrete parameter instantiations proving that the Alwen–Serbinenko `pROM` upper
bound is strictly below `1` in the intended regime.
-/

namespace CslibFrontierTests.Crypto.MemoryHard

open Cslib.Pebbling Cslib.Probability Cslib.Crypto Cslib.Crypto.MemoryHard

/-! ### Decidable small-DAG parallel pebbling checks -/

/-- Four-vertex directed path `0 → 1 → 2 → 3`. -/
private def path4 : Digraph (Fin 4) where
  Adj u v := u.val + 1 = v.val

private instance : DecidableRel path4.Adj :=
  fun u v => inferInstanceAs (Decidable (u.val + 1 = v.val))

/-- Four-vertex diamond DAG `0 → 1, 0 → 2, 1 → 3, 2 → 3`. -/
private def diamondDAG : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

private instance : DecidableRel diamondDAG.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)))

/-- Decidable instance for `ParallelPebbleStep` on finite decidable digraphs. -/
private instance instDecidableParallelPebbleStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (C D : Finset V) :
    Decidable (ParallelPebbleStep G C D) :=
  inferInstanceAs (Decidable (∀ v ∈ D, v ∈ C ∨ ∀ u, G.Adj u v → u ∈ C))

/-- Decidable instance for `IsValidParallelPebbling` on finite decidable digraphs. -/
private instance instDecidableIsValidParallelPebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (P : ParallelPebbleSeq V) :
    Decidable (IsValidParallelPebbling G P) :=
  decidable_of_iff
    (∀ t : Fin P.length, ParallelPebbleStep G (pebbleConfig P t.val) (pebbleConfig P (t.val + 1)))
    ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.val t.isLt⟩

/-- Decidable instance for `ValidParallelPebbling` on finite decidable digraphs. -/
private instance instDecidableValidParallelPebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (T : Finset V) (P : ParallelPebbleSeq V) :
    Decidable (ValidParallelPebbling G T P) :=
  inferInstanceAs (Decidable (IsValidParallelPebbling G P ∧ T ⊆ finalConfig P))

-- Path DAG: valid pebbling of `{3}` with CMC 4, and invalid step skipping vertex `1`.
private def path4Seq : ParallelPebbleSeq (Fin 4) :=
  [{0}, {1}, {2}, {3}]

example : ValidParallelPebbling path4 {3} path4Seq := by decide

example : pebblingCMC path4Seq = 4 := by decide

example : ¬ ParallelPebbleStep path4 {0} {2} := by decide

example : graphCMC pathDigraph {3} = 4 := graphCMC_pathDigraph 3

-- Diamond DAG: parallel step `{0} → {1, 2}` succeeds, skipping predecessors fails.
private def diamondSeq : ParallelPebbleSeq (Fin 4) :=
  [{0}, {1, 2}, {3}]

example : ParallelPebbleStep diamondDAG {0} {1, 2} := by decide

example : ¬ ParallelPebbleStep diamondDAG {0} {3} := by decide

example : ¬ ParallelPebbleStep diamondDAG {1} {3} := by decide

example : ValidParallelPebbling diamondDAG {3} diamondSeq := by decide

example : pebblingCMC diamondSeq = 4 := by decide

-- Complete DAG `K_4^→`: valid pebbling of `{3}` with CMC 7, dropping `0` early fails.
private def complete4Seq : ParallelPebbleSeq (Fin 4) :=
  [{0}, {0, 1}, {0, 1, 2}, {3}]

example : ValidParallelPebbling (completeDAG 4) {3} complete4Seq := by decide

example : pebblingCMC complete4Seq = 7 := by decide

example : ¬ ParallelPebbleStep (completeDAG 4) {1, 2} {3} := by decide

example : ¬ ParallelPebbleStep (completeDAG 4) ∅ {1} := by decide

/-! ### Depth-robustness positive witnesses and non-depth-robust failing instances -/

-- Positive witness: `K_4^→` is `(1, 3)`-depth-robust and has CMC between `6` and `7`.
example : IsDepthRobust (completeDAG 4) 1 3 :=
  isDepthRobust_completeDAG (by decide)

example : 6 ≤ graphCMC (completeDAG 4) {Fin.last 3} := by
  have hdr : IsDepthRobust (completeDAG 4) 1 3 := isDepthRobust_completeDAG (by decide)
  have h := graphCMC_ge_of_depthRobust (wellFounded_completeDAG 4) hdr
    (reachesTarget_completeDAG_last 3)
  simpa using h

example : graphCMC (completeDAG 4) {Fin.last 3} ≤ 7 := by
  have h := graphCMC_completeDAG_le 3
  simpa using h

-- Failing instance 1: empty edge set `⊥` fails depth-robustness and has linear CMC.
example : ¬ IsDepthRobust (⊥ : Digraph (Fin 4)) 0 2 :=
  not_isDepthRobust_bot (by decide)

example : graphCMC (⊥ : Digraph (Fin 4)) Finset.univ = 4 := by
  simpa using graphCMC_bot (Finset.univ : Finset (Fin 4))

-- Failing instance 2: `starDigraph 4` fails `(1, 2)`-depth-robustness and has linear CMC `5`.
example : ¬ IsDepthRobust (starDigraph 4) 1 2 :=
  not_isDepthRobust_starDigraph (by decide) (by decide)

example : graphCMC (starDigraph 4) (Finset.univ.erase 0) = 5 :=
  graphCMC_starDigraph (by decide)

/-! ### Honest `pROM` evaluator witness (matching upper bound and non-vacuity) -/

example :
    Pr[evalGame (completeOrderedDAG 4) {Fin.last 3} 32
      (honestEvaluator (completeOrderedDAG 4) {Fin.last 3} 32 (completeDAGPebbling 3)
        (by simpa using validParallelPebbling_completeDAGPebbling 3))] = 1 :=
  honestEvaluator_evalGame_prob _ _ _ _ _

example :
    (honestEvaluator (completeOrderedDAG 4) {Fin.last 3} 32 (completeDAGPebbling 3)
      (by simpa using validParallelPebbling_completeDAGPebbling 3)).cumulativeState = 224 := by
  rw [honestEvaluator_cumulativeState, pebblingCMC_completeDAGPebbling]

example :
    (honestEvaluator (completeOrderedDAG 4) {Fin.last 3} 32 (completeDAGPebbling 3)
      (by simpa using validParallelPebbling_completeDAGPebbling 3)).IsQueryBounded 7 := by
  have h := honestEvaluator_isQueryBounded (completeOrderedDAG 4) {Fin.last 3} 32
    (completeDAGPebbling 3) (by simpa using validParallelPebbling_completeDAGPebbling 3)
  simpa [pebblingCMC_completeDAGPebbling] using h

/-! ### Concrete `pROM` parameter regime with error bound strictly below `1` -/

/-- A concrete low-state `pROM` adversary on `completeOrderedDAG 4` with `0` bits of state and `0`
queries, used to verify joint satisfiability of the lower-bound hypotheses. -/
private def zeroStateAdversary :
    ParallelROAdversary (completeOrderedDAG 4) {Fin.last 3} 32 where
  rounds := 1
  stateBits := fun _ => 0
  queries := fun _ _ => []
  next := fun _ _ _ => Fin.elim0
  output := fun _ _ _ => false

/-- Joint satisfiability and nontrivial concrete regime on `K_4^→`: with `w = 32`, `q = 8`,
`b = 10`, `h = 11`, `r = 11`, any deterministic `pROM` adversary making at most `8` queries over
at most `4` rounds with cumulative state at most `33` succeeds with probability strictly less than
`1 / 500` (and in particular strictly less than `1`). -/
example (A : ParallelROAdversary (completeOrderedDAG 4) {Fin.last 3} 32)
    (hR : A.rounds ≤ 4) (hq : A.IsQueryBounded 8) (hst : A.cumulativeState ≤ 33) :
    Pr[evalGame (completeOrderedDAG 4) {Fin.last 3} 32 A] < 1 / 500 := by
  have hdr : IsDepthRobust (completeOrderedDAG 4).toDigraph 1 3 := by
    rw [completeOrderedDAG_toDigraph]
    exact isDepthRobust_completeDAG (by decide)
  have hreach : ReachesTarget (completeOrderedDAG 4).toDigraph {Fin.last 3} := by
    rw [completeOrderedDAG_toDigraph]
    exact reachesTarget_completeDAG_last 3
  have hb : Fintype.card (Fin 4) * (8 + 1) ^ 2 ≤ 2 ^ 10 := by decide
  have hw : 11 + 11 + 10 ≤ 32 := by decide
  have hst' : A.cumulativeState < 11 * ((1 + 1) * 3) := by omega
  have hle := prom_evalGame_prob_le_of_depthRobust A hdr hreach hq hb hw
    (by decide) (by decide) hst'
  have hnum : (2 * A.rounds * 11 : ℝ) ≤ (2 * 4 * 11 : ℝ) := by
    have hR' : (A.rounds : ℝ) ≤ 4 := by exact_mod_cast hR
    linarith
  have hden :
      ((11 * ((1 + 1) * 3) - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11 ≤
        ((11 * ((1 + 1) * 3) - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ 11 := by
    gcongr
  have hstep1 :
      (2 * A.rounds * 11 : ℝ) /
          (((11 * ((1 + 1) * 3) - A.cumulativeState : ℕ) : ℝ) * (2 : ℝ) ^ 11) ≤
        (2 * 4 * 11 : ℝ) /
          (((11 * ((1 + 1) * 3) - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) := by
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hbound :
      (2 * 4 * 11 : ℝ) / (((11 * ((1 + 1) * 3) - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) +
        ((4 * (8 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ 32 < 1 / 500 := by
    norm_num
  rw [hcard] at hle
  simp only [Nat.cast_ofNat] at hle
  linarith

-- Concrete witness: `zeroStateAdversary` satisfies all hypotheses with prob `< 1 / 500`.
example : Pr[evalGame (completeOrderedDAG 4) {Fin.last 3} 32 zeroStateAdversary] < 1 / 500 := by
  have hdr : IsDepthRobust (completeOrderedDAG 4).toDigraph 1 3 := by
    rw [completeOrderedDAG_toDigraph]
    exact isDepthRobust_completeDAG (by decide)
  have hreach : ReachesTarget (completeOrderedDAG 4).toDigraph {Fin.last 3} := by
    rw [completeOrderedDAG_toDigraph]
    exact reachesTarget_completeDAG_last 3
  have hq : zeroStateAdversary.IsQueryBounded 8 := by
    intro H
    simp [ParallelROAdversary.totalQueries, ParallelROAdversary.queryBatch, zeroStateAdversary]
  have hst : zeroStateAdversary.cumulativeState < 11 * ((1 + 1) * 3) := by
    simp [ParallelROAdversary.cumulativeState, zeroStateAdversary]
  have hle := prom_evalGame_prob_le_of_depthRobust zeroStateAdversary hdr hreach hq
    (by decide : Fintype.card (Fin 4) * (8 + 1) ^ 2 ≤ 2 ^ 10)
    (by decide : 11 + 11 + 10 ≤ 32) (by decide) (by decide) hst
  have hst0 : zeroStateAdversary.cumulativeState = 0 := by
    simp [ParallelROAdversary.cumulativeState, zeroStateAdversary]
  have hR1 : zeroStateAdversary.rounds = 1 := rfl
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  rw [hst0, hR1, hcard] at hle
  norm_num at hle ⊢
  linarith

-- Randomized adversary concrete regime bound with 4-bit private coins (`Fin 16`).
example (A : RandomizedParallelROAdversary (completeOrderedDAG 4) {Fin.last 3} 32 (Fin 16))
    (hR : ∀ c, (A.fix c).rounds ≤ 4)
    (hS : ∀ c, (A.fix c).cumulativeState ≤ 33)
    (hq : ∀ c, (A.fix c).IsQueryBounded 8) :
    Pr[randomizedEvalGame (completeOrderedDAG 4) {Fin.last 3} 32 A] < 1 / 500 := by
  have hcmc : 6 ≤ graphCMC (completeOrderedDAG 4).toDigraph {Fin.last 3} := by
    rw [completeOrderedDAG_toDigraph]
    have hdr : IsDepthRobust (completeDAG 4) 1 3 := isDepthRobust_completeDAG (by decide)
    simpa using graphCMC_ge_of_depthRobust (wellFounded_completeDAG 4) hdr
      (reachesTarget_completeDAG_last 3)
  have hst : 33 < 11 * graphCMC (completeOrderedDAG 4).toDigraph {Fin.last 3} := by omega
  have hle := randomized_prom_evalGame_prob_le A hR hS hq
    (by decide : Fintype.card (Fin 4) * (8 + 1) ^ 2 ≤ 2 ^ 10)
    (by decide : 11 + 11 + 10 ≤ 32) (by decide) (by decide) hst
  have hden :
      ((11 * 6 - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11 ≤
        ((11 * graphCMC (completeOrderedDAG 4).toDigraph {Fin.last 3} - 33 : ℕ) : ℝ) *
          (2 : ℝ) ^ 11 := by
    gcongr
  have hstep :
      (2 * 4 * 11 : ℝ) /
          (((11 * graphCMC (completeOrderedDAG 4).toDigraph {Fin.last 3} - 33 : ℕ) : ℝ) *
            (2 : ℝ) ^ 11) ≤
        (2 * 4 * 11 : ℝ) / (((11 * 6 - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hbound :
      (2 * 4 * 11 : ℝ) / (((11 * 6 - 33 : ℕ) : ℝ) * (2 : ℝ) ^ 11) +
        ((4 * (8 + 1) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ 32 < 1 / 500 := by
    norm_num
  rw [hcard] at hle
  simp only [Nat.cast_ofNat] at hle
  linarith

end CslibFrontierTests.Crypto.MemoryHard
