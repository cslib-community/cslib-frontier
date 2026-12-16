/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Work
import Mathlib.Tactic.Ring

/-!
# Chronological execution of IMM

The tape supplies the reverse reachable samples in order. Each tested prefix
incurs one scan in addition to `n * k` candidate slots. The final prefix incurs
a selection charge and the cost of generating all its samples exactly once.
These are abstract charges for scan volume and candidate visits.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Finset

/-- Observable output and resource counters for a run on a tape of RR sets. -/
structure Result (V : Type*) where
  /-- Selected vertices in Algorithm 3. -/
  seeds : Finset V
  /-- Final prefix length, including the complete last probe. -/
  samples : ℕ
  /-- Number of probe tests performed in Algorithm 2. -/
  probes : ℕ
  /-- Accumulated scan and candidate charges. -/
  cost : ℝ

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
  (P : Schedule) (cost : Finset V → ℕ) (xs : List V) (k : ℕ) (ω : Fin N → Finset V)

/-- Charge each sample once for generation, each prefix scan once for selection,
and one scan of the vertices per greedy round of each selection. -/
@[expose] noncomputable def Schedule.charges : ℝ :=
  scans cost ω (P.length xs k ω) + P.volume cost xs k ω +
    ((P.stop xs k ω : ℝ) + 1) * Fintype.card V * k

/-- Execute probes in increasing order, stopping immediately at the first success.
The final selection uses all samples seen, extending the tape prefix only if needed.
As for `Schedule.seeds`, on a shorter tape the final read is capped at the available length. -/
@[expose] noncomputable def Schedule.run : Result V :=
  loop (rounds (Fintype.card V)) 0 0
where
  /-- Select from the final prefix, charging generation and the last selection. -/
  finish (i : ℕ) (lower spent : ℝ) : Result V :=
    let t := max (P.probe i) (⌊P.target / lower⌋₊ + 1)
    let samples := Fin.take (min t N) (min_le_right _ _) ω
    ⟨select xs k samples, t, i, spent + 2 * scans cost ω t + (Fintype.card V : ℝ) * k⟩
  /-- Test the next prefix, given the remaining iterations, last index and prior scan cost. -/
  loop : ℕ → ℕ → ℝ → Result V
    | 0, i, spent => finish i (1 / (Fintype.card V : ℝ)) spent
    | left + 1, i, spent =>
      let value := P.estimate xs k ω (i + 1)
      let next := spent + scans cost ω (P.probe (i + 1)) + (Fintype.card V : ℝ) * k
      if 1 / (2 : ℝ) ^ (i + 1) ≤ value then finish (i + 1) value next
      else loop left (i + 1) next

/-- The chronological run returns exactly the selection on the stopped prefix.
Its accumulated cost is the sum of one generation pass, every probe selection
and the final selection, including the candidate visits of each greedy round. -/
theorem Schedule.run_eq :
    P.run cost xs k ω =
      ⟨P.seeds xs k ω, P.length xs k ω, P.stop xs k ω, P.charges cost xs k ω⟩ := by
  let bill (i : ℕ) := (∑ a ∈ range (i + 1), scans cost ω (P.probe a)) +
    (i : ℝ) * Fintype.card V * k
  have next (i : ℕ) : bill i + scans cost ω (P.probe (i + 1)) + (Fintype.card V : ℝ) * k =
      bill (i + 1) := by
    unfold bill
    rw [sum_range_succ _ (i + 1), Nat.cast_add_one]
    ring
  have run (left i : ℕ) (hleft : i + left = rounds (Fintype.card V))
      (hi : i ≤ P.stop xs k ω)
      (hf : ¬(0 < i ∧ 1 / (2 : ℝ) ^ i ≤ P.estimate xs k ω i)) :
      Schedule.run.loop P cost xs k ω left i (bill i) =
        Schedule.run.finish P cost xs k ω (P.stop xs k ω) (P.lower xs k ω)
          (bill (P.stop xs k ω)) := by
    induction left generalizing i with
    | zero =>
      have heq : P.stop xs k ω = i := le_antisymm
        ((P.stop_le xs k ω).trans_eq (by simpa using hleft.symm)) hi
      simp only [Schedule.run.loop, lower, heq, ite_eq_right hf]
    | succ left ih =>
      have hs : i < P.stop xs k ω := by
        refine lt_of_le_of_ne hi fun heq => hf ?_
        rw [heq]
        exact P.stop_pass xs k ω (by omega)
      rw [Schedule.run.loop]
      dsimp only
      rw [next]
      split
      · rename_i hp
        have heq := le_antisymm (P.stop_le_of_pass xs k ω (Nat.succ_pos i) (by omega) hp) hs
        simp only [lower, heq, ite_eq_left (And.intro (Nat.succ_pos i) hp)]
      · rename_i hf'
        exact ih (i + 1) (by omega) hs fun h => hf' h.2
  have hzero : bill 0 = 0 := by simp [bill, probe, scans]
  have hr := run (rounds (Fintype.card V)) 0 (zero_add _) (Nat.zero_le _) (by simp)
  rw [hzero] at hr
  refine hr.trans ?_
  change (⟨P.seeds xs k ω, P.length xs k ω, P.stop xs k ω, bill (P.stop xs k ω) +
    2 * scans cost ω (P.length xs k ω) + (Fintype.card V : ℝ) * k⟩ : Result V) = _
  simp only [Result.mk.injEq, true_and, charges, volume, work, bill]
  ring

end Cslib.GameTheory.Network.IMM
