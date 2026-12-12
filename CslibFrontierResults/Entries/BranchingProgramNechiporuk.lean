/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.Nechiporuk

/-!
# Nechiporuk's deterministic branching-program bounds
-/

register_result "nechiporuk-deterministic-branching-program" where
  title := "Nechiporuk's lower bound for deterministic branching programs"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Theorem 15.1",
      locator := "§15.1, printed pp. 430–431 (bool-V7.pdf, PDF pp. 437–438)" },
    { paper := Nechiporuk1966, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BranchingPrograms.sum_log_div_le_three_mul_size
  ]
  corollaries := [
    Cslib.BranchingPrograms.card_mul_le_two_mul_size_add_mul_clog
  ]
  scope := "Deterministic Boolean branching programs on a finite variable set. Size counts \
    all nodes, including sinks. For pairwise disjoint variable blocks, the sum of \
    integer-rounded log-over-log-log terms is at most three times the node count. \
    The numerator is floor log₂ of the subfunction count. The denominator is ceil log₂ \
    of that numerator plus two. Blocks with at most two subfunctions contribute zero. \
    Direct contraction also allows inessential variables. This covers the BP(f) component \
    of Theorem 15.1."

register_result "nechiporuk-branching-program-element-distinctness" where
  title := "Nechiporuk's deterministic branching-program bound for element distinctness"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Theorem 15.3",
      locator := "§15.1, printed p. 432 (bool-V7.pdf, PDF p. 439)" },
    { paper := Nechiporuk1966, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BranchingPrograms.mul_le_size_of_branchingProgram_elementDistinctness,
    Cslib.BranchingPrograms.mul_clog_le_size_of_branchingProgram_elementDistinctness
  ]
  scope := "The finite deterministic node-count inequality underlying the order \
    Ω(n² / log² n) bound on the element-distinctness family at n = 2m ceil(log₂ m) inputs. \
    More generally the theorem allows m blocks of width 2t whenever m ≤ 2^t, with \
    unrestricted binary blocks and node count including sinks."
