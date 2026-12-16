/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseReachability
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# IMM on a single tape of reverse reachable sets

In [TangShiXiao2015], Algorithms 1–3, pp. 1542–1545, each probe uses a prefix of
the same sequence. This module gives the random-tape semantics. A probe is indexed
by `i` starting at one. Both sampling loops continue at equality, hence the strict
rounding up even at integer targets. The last probe is retained in its entirety.

The public bounds below are deterministic. They do not assume independent samples.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Cslib.Algorithms.Lean.Submodular Finset

/-- Parameters of Algorithm 2 in units of the number of vertices. -/
structure Schedule where
  /-- Relative slack ε′ in the probe test. -/
  d : ℝ
  /-- λ′ divided by the number of vertices. -/
  pilot : ℝ
  /-- λ* divided by the number of vertices. -/
  target : ℝ

/-- Last possible iteration of the doubling loop. -/
@[expose] def rounds (n : ℕ) : ℕ := Nat.log 2 n - 1

variable (P : Schedule)

/-- Number of records at probe `i`. Index zero is reserved for the empty prefix. -/
@[expose] noncomputable def Schedule.probe (i : ℕ) : ℕ :=
  if i = 0 then 0 else ⌊P.pilot * 2 ^ i⌋₊ + 1

/-- Tape capacity, independent of the samples. The initial lower bound is one vertex. -/
@[expose] noncomputable def Schedule.horizon (n : ℕ) : ℕ :=
  max (P.probe (rounds n)) (⌊P.target / (1 / (n : ℝ))⌋₊ + 1)

variable {V : Type*} [DecidableEq V] {N : ℕ} (xs : List V) (k : ℕ)
  (ω : Fin N → Finset V)

/-- NodeSelection, including ties and zero residual degrees, as in RIS. -/
@[expose] noncomputable def select : Finset V :=
  submodularGreedy (rrCoverage ω) xs k

/-- The candidate lower bound divided by `n`. Out-of-tape probes are unreachable
on the prescribed tape. -/
@[expose] noncomputable def Schedule.estimate (i : ℕ) : ℝ :=
  if h : P.probe i ≤ N then
    let samples := Fin.take (P.probe i) h ω
    rrCoverage samples (select xs k samples) / ((1 + P.d) * P.probe i)
  else 0

variable [Fintype V]

/-- First successful probe, or the final iteration if none passes. The sentinel
also gives zero iterations on graphs with fewer than four vertices. -/
@[expose] noncomputable def Schedule.stop : ℕ :=
  let J := rounds (Fintype.card V)
  let tests := (Icc 1 J).filter fun i => 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i
  (insert J tests).min' (insert_nonempty _ _)

/-- Line 11 of Algorithm 2 uses the real-valued estimate. If no test passes,
the normalized lower bound stays at `1/n`. -/
@[expose] noncomputable def Schedule.lower : ℝ :=
  let i := P.stop xs k ω
  if 0 < i ∧ 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i then P.estimate xs k ω i
  else 1 / (Fintype.card V : ℝ)

/-- Sampling never truncates the current tape, even when the final target is smaller. -/
@[expose] noncomputable def Schedule.length : ℕ :=
  max (P.probe (P.stop xs k ω)) (⌊P.target / P.lower xs k ω⌋₊ + 1)

theorem Schedule.probe_mono (hb : 0 ≤ P.pilot) : Monotone P.probe := by
  intro i j hij
  simp only [probe]
  split_ifs with hi hj
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.add_le_add_right (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) hb)) _

theorem Schedule.stop_le : P.stop xs k ω ≤ rounds (Fintype.card V) :=
  min'_le _ _ (mem_insert_self _ _)

theorem Schedule.stop_le_of_pass {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ rounds (Fintype.card V))
    (h : 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i) : P.stop xs k ω ≤ i :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, hj⟩, h⟩))

theorem Schedule.stop_pass (h : P.stop xs k ω < rounds (Fintype.card V)) :
    0 < P.stop xs k ω ∧ 1 / (2 : ℝ) ^ P.stop xs k ω ≤ P.estimate xs k ω (P.stop xs k ω) := by
  have hm : P.stop xs k ω ∈ insert (rounds (Fintype.card V))
      ((Icc 1 (rounds (Fintype.card V))).filter fun i =>
        1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i) := min'_mem _ _
  obtain ⟨hi, hp⟩ := mem_filter.mp ((mem_insert.mp hm).resolve_left h.ne)
  exact ⟨(mem_Icc.mp hi).1, hp⟩

variable [Nonempty V]

theorem Schedule.lower_ge : 1 / (Fintype.card V : ℝ) ≤ P.lower xs k ω := by
  simp only [lower]
  split
  · rename_i h
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) h.2
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
      ((P.stop_le xs k ω).trans (Nat.sub_le _ _))).trans
        (Nat.pow_log_le_self 2 Fintype.card_ne_zero)
  · exact le_rfl

theorem Schedule.length_le (hb : 0 ≤ P.pilot) (hf : 0 ≤ P.target) :
    P.length xs k ω ≤ P.horizon (Fintype.card V) :=
  max_le_max (P.probe_mono hb (P.stop_le xs k ω))
    (Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_left hf (by positivity) (P.lower_ge xs k ω))) _)

/-- Seeds returned by Algorithm 3 on its input tape. -/
@[expose] noncomputable def Schedule.seeds : Finset V :=
  select xs k (Fin.take (min (P.length xs k ω) N) (min_le_right _ _) ω)

-- The only probe has integer target 4. Its loop takes five draws and the final
-- selection keeps them all, even though the final target alone needs just one.
private example (ω : Fin 5 → Finset (Fin 4)) :
    let P : Schedule := ⟨1, 2, 0⟩
    P.length [0, 1, 2, 3] 1 ω = 5 := by
  intro P
  have h : P.probe 1 = 5 := by norm_num [Schedule.probe, P]
  have hs : P.stop [0, 1, 2, 3] 1 ω = 1 :=
    le_antisymm (P.stop_le _ _ _) (le_of_not_gt fun h =>
      Nat.not_lt.mpr (P.stop_pass _ _ _ h).1 h)
  rw [Schedule.length, hs, h]
  norm_num [P]

end Cslib.GameTheory.Network.IMM
