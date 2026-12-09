/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Pebbling.HopcroftPaulValiant
import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `Cslib.Pebbling` Paul–Tarjan–Celoni pebbling lower bound

Non-vacuity, boundary, and tightness-sandwich checks for `ptcSize`, `ptcSinkDAG`, `ptcSink`,
`ptcSize_eq_one_of_lt`, `ptcSize_eight_eq`, `two_pow_add_eight_le_ptcSize`, `ptcSize_le`,
`ptcSize_lt`, `wellFounded_ptcSinkDAG`, `ncard_pred_ptcSinkDAG_le_two`,
`ptcSink_blackPebblingPrice_ge`, `ptcSink_blackPebblingPrice_gt`, and
`exists_ptcSink_blackPebblingPrice_gt`.
-/

set_option linter.privateModule false

open Cslib.Pebbling

/-! ## Boundary checks (`k < 8` and base `k = 8, 9, 10`) -/

example : ptcSize 0 = 1 ∧ ptcSize 7 = 1 :=
  ⟨ptcSize_eq_one_of_lt (by decide), ptcSize_eq_one_of_lt (by decide)⟩

example : WellFounded (ptcSinkDAG 0).Adj ∧
    {u | (ptcSinkDAG 0).Adj u (ptcSink 0)}.ncard ≤ 2 :=
  ⟨wellFounded_ptcSinkDAG 0, ncard_pred_ptcSinkDAG_le_two 0 (ptcSink 0)⟩

example : 65536 ≤ ptcSize 8 ∧ ptcSize 8 = 65791 ∧ ptcSize 8 < 999424 := by
  have h8 := ptcSize_eight_eq
  have hlo := two_pow_add_eight_le_ptcSize (k := 8) (by decide)
  have hlt := ptcSize_lt (k := 8) (by decide)
  norm_num at hlo hlt
  exact ⟨hlo, h8, hlt⟩

example : 2 ^ 17 ≤ ptcSize 9 ∧ ptcSize 9 ≤ 744 * 2 ^ 9 + (2 ^ 9 - 1) ∧
    ptcSize 9 < 488 * 9 * 2 ^ 9 := by
  have hlo := two_pow_add_eight_le_ptcSize (k := 9) (by decide)
  have hle := ptcSize_le (k := 9) (by decide)
  have hlt := ptcSize_lt (k := 9) (by decide)
  norm_num at hle
  exact ⟨hlo, hle, hlt⟩

example : 1 ≤ blackPebblingPrice (ptcSinkDAG 8) (ptcSink 8) ∧
    4 ≤ blackPebblingPrice (ptcSinkDAG 10) (ptcSink 10) := by
  have h8 := ptcSink_blackPebblingPrice_ge (k := 8) (by decide)
  have h10 := ptcSink_blackPebblingPrice_ge (k := 10) (by decide)
  norm_num at h8 h10
  exact ⟨h8, h10⟩

/-! ## Tight `Θ(N / log₂ N)` sandwich against `HopcroftPaulValiant` -/

example {k : ℕ} (hk : 8 ≤ k) :
    (ptcSize k : ℝ) / (124928 * Real.logb 2 (ptcSize k)) <
      (blackPebblingPrice (ptcSinkDAG k) (ptcSink k) : ℝ) ∧
    (blackPebblingPrice (ptcSinkDAG k) (ptcSink k) : ℝ) ≤
      28 * (ptcSize k : ℝ) / Real.logb 2 (ptcSize k) := by
  have hlo := ptcSink_blackPebblingPrice_gt hk
  have hpow := two_pow_add_eight_le_ptcSize hk
  have hcard : 2 ≤ Fintype.card (Fin (ptcSize k)) := by
    rw [Fintype.card_fin]
    have h2 : 2 ≤ 2 ^ (k + 8) := by
      calc 2 ≤ 2 ^ 16 := by decide
        _ ≤ 2 ^ (k + 8) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hhi := blackPebblingPrice_hopcroftPaulValiant_fanInTwo
    (wellFounded_ptcSinkDAG k) (ncard_pred_ptcSinkDAG_le_two k) hcard (ptcSink k)
  rw [Fintype.card_fin] at hhi
  exact ⟨hlo, hhi⟩

example : ∃ (N : ℕ) (G : Digraph (Fin N)) (w : Fin N),
    100000 ≤ N ∧ WellFounded G.Adj ∧ (∀ v, {u | G.Adj u v}.ncard ≤ 2) ∧
      (0 : ℝ) < blackPebblingPrice G w := by
  obtain ⟨N, G, w, hN, _, hwf, hindeg, hgt⟩ := exists_ptcSink_blackPebblingPrice_gt 100000
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : (0 : ℝ) < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) hN1
  have hpos : (0 : ℝ) < (N : ℝ) / (124928 * Real.logb 2 (N : ℝ)) := by positivity
  exact ⟨N, G, w, hN, hwf, hindeg, lt_trans hpos hgt⟩
