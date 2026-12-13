/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.SearchProblem

/-!
# The time bounds of the Egidy–Glaßer–Pleyer enumerations

The oracle construction of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] enumerates oracle
transducers `F_i` and nondeterministic oracle machines `N_i` so that machine `i` runs in time
`p_i(n) = n ^ i + i` [EgidyGlasserPleyer2026, Definition 2]. Claim 10 bounds this time on the
search length `d_i = s_i + 1` by a stage whose distance from `s_i` depends on the machine but not on
the input: `p_j(d_i) < s_{i + ⌈log₂ j⌉ + 2}`. The diagonalization against `F_j` therefore needs a
bounded number of stages.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.timeBound`: `p_i(n) = n ^ i + i`.

## Main results

* `Cslib.Complexity.EgidyGlasserPleyer.timeBound_mono`: `p_i` is monotone.
* `Cslib.Complexity.EgidyGlasserPleyer.timeBound_lt_stage`: Claim 10. The source's `⌈log j⌉` is
  `Nat.clog 2 j`.

Claim 9, `k ≤ 2 ^ k`, is core's `Nat.lt_two_pow_self`.
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

/-- The time bound `p_i(n) = n ^ i + i` of the `i`-th machine of the enumerations
[EgidyGlasserPleyer2026, Definition 2]. -/
@[expose] def timeBound (i n : ℕ) : ℕ := n ^ i + i

/-- `p_i` is monotone. -/
theorem timeBound_mono (i : ℕ) : Monotone (timeBound i) := fun _ _ h =>
  Nat.add_le_add_right (Nat.pow_le_pow_left h i) i

/-- **Claim 10** [EgidyGlasserPleyer2026]: `p_j(d_i) < s_{i + ⌈log₂ j⌉ + 2}`, so the number of
stages the diagonalization against machine `j` needs depends on `j` but not on the input. -/
theorem timeBound_lt_stage (j i : ℕ) :
    timeBound j (stage i + 1) < stage (i + Nat.clog 2 j + 2) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [timeBound, pow_zero, Nat.add_zero, stage]
    exact Nat.one_lt_two_pow (by positivity)
  have hs : 4 ≤ stage (i + 1) := by
    unfold stage
    calc 4 = 2 ^ 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- `s_{i + ⌈log j⌉ + 2} ≥ s_{i+1} ^ (2 j)`.
  have hbig : stage (i + 1) ^ (2 * j) ≤ stage (i + Nat.clog 2 j + 2) := by
    have hj : j ≤ 2 ^ Nat.clog 2 j := Nat.le_pow_clog (by norm_num) j
    unfold stage
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc 2 ^ (i + 1) * (2 * j) ≤ 2 ^ (i + 1) * (2 * 2 ^ Nat.clog 2 j) := by gcongr
      _ = 2 ^ (i + Nat.clog 2 j + 2) := by rw [pow_add, pow_add, pow_add]; ring
  -- `p_j(d_i) ≤ p_j(s_{i+1}) = s ^ j + j < s ^ (2 j)`.
  have hd : timeBound j (stage i + 1) ≤ timeBound j (stage (i + 1)) :=
    timeBound_mono j (stage_add_one_lt_stage_succ i).le
  refine lt_of_le_of_lt hd (lt_of_lt_of_le ?_ hbig)
  set s := stage (i + 1)
  have h1 : j < s ^ j :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) j)
  have h2 : s ^ j + s ^ j ≤ s ^ (2 * j) := by
    rw [two_mul, pow_add]; nlinarith [Nat.one_le_pow j s (by omega)]
  simp only [timeBound]; omega

end Cslib.Complexity.EgidyGlasserPleyer
