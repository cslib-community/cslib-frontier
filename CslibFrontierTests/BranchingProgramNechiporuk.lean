module

import CslibFrontier.Computability.BranchingProgram.Nechiporuk

namespace Cslib.BranchingPrograms.Tests

open Finset

-- A constant branching program has at most `(0 + 2) ^ (2 * 0 + 1) = 2` subfunctions on any block.
example (b : Bool) (Y : Finset (Fin 4)) :
    #(BitString.subfunctions (BranchingProgram.const (Fin 4) Bool b).eval Y) ≤ 2 := by
  have h := card_subfunctions_le_of_branchingProgram
    (BranchingProgram.const (Fin 4) Bool b) Y
  simpa [BranchingProgram.const, BranchingProgram.Nodes.queriesIn_node_sink] using h

-- Element distinctness on 16 blocks of 8 bits requires a branching program of size at least 72.
example (P : BranchingProgram (Fin (16 * (4 + 4))) Bool)
    (hP : P.eval = Circuits.Boolean.elementDistinctness 16 (4 + 4)) :
    72 ≤ P.size := by
  have h := mul_le_size_of_branchingProgram_elementDistinctness (by decide : 16 ≤ 2 ^ 4) hP
  have hclog : Nat.clog 2 (4 * (16 - 1) + 2) = 6 := by decide
  rw [hclog] at h
  change 960 ≤ (2 * P.size + 16) * 6 at h
  omega

-- Asymptotic `Ω(n² / log² n)` bound at block size `2 * ⌈log₂ m⌉`.
example (m : ℕ) (P : BranchingProgram (Fin (m * (Nat.clog 2 m + Nat.clog 2 m))) Bool)
    (hP : P.eval = Circuits.Boolean.elementDistinctness m (Nat.clog 2 m + Nat.clog 2 m)) :
    m * (Nat.clog 2 m * (m - 1)) ≤
      (2 * P.size + m) * Nat.clog 2 (Nat.clog 2 m * (m - 1) + 2) :=
  mul_clog_le_size_of_branchingProgram_elementDistinctness hP

-- General logarithmic-sum bound for disjoint blocks.
example {ι κ : Type*} [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι Bool)
    {s : Finset κ} {Y : κ → Finset ι} (hY : (s : Set κ).PairwiseDisjoint Y) :
    ∑ i ∈ s, (Nat.log 2 #(BitString.subfunctions P.eval (Y i)) /
      Nat.clog 2 (Nat.log 2 #(BitString.subfunctions P.eval (Y i)) + 2)) ≤ 2 * P.size + #s :=
  sum_log_div_le_two_mul_size_add P hY

end Cslib.BranchingPrograms.Tests
