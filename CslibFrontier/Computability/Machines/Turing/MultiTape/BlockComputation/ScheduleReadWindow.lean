/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Streamed schedule window membership

Window membership is computed from four streamed digit counts. The schedule, target interval,
port and candidate predecessor are binary runtime data. No interval list or runtime power is
allocated; tape number and digit offset are fixed machine parameters.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleRead

open MultiTapeTM MultiTapeTM.ComputableInSpace

/-- Schedule, target interval, target port and candidate preceding interval. -/
structure WindowArgs where
  /-- Binary schedule number. -/
  schedule : ℕ
  /-- Target interval index. -/
  target : ℕ
  /-- Target port index. -/
  port : ℕ
  /-- Candidate preceding interval index. -/
  candidate : ℕ
  deriving @[expose] DecidableEq

/-- Binary encoding of `(schedule, (target, (port, candidate)))` as framed binary naturals
(`encNat`). -/
enc_structure encWindowArgs : WindowArgs where
  schedule : encNat, target : encNat, port : encNat, candidate : encNat

/-- Compare the positive/negative counts defining two windows, using streamed readers. -/
@[expose] def inWindow (k c : ℕ) : WindowArgs → Bool := fun ⟨σ, i, δ, j⟩ =>
  let pi := read k c 2 (σ, i)
  let ni := read k c 0 (σ, i)
  let pj := read k c 2 (σ, j)
  let nj := read k c 0 (σ, j)
  decide (pj + ni + 1 ≤ nj + pi + δ + 1 ∧ nj + pi + δ ≤ pj + ni + 2)

/-- The streamed comparison has exactly the existing numeric schedule semantics. -/
theorem inWindow_eq (k c σ i δ j : ℕ) :
    inWindow k c ⟨σ, i, δ, j⟩ = inWindowNum k σ c i δ j := by
  simp only [inWindow, read_eq_digitCount, inWindowNum]

/-- Native window membership uses space linear in actual binary input storage. -/
theorem inWindow_inSpace (k c : ℕ) :
    ComputableInSpace (inWindow k c) encWindowArgs encBool
      (fun a => (encWindowArgs a).length) := by
  have hid := budget_id (enc := encWindowArgs) (.refl _)
  have hs := encWindowArgs_schedule_budget hid
  have hi := encWindowArgs_target_budget hid
  have hd := encWindowArgs_port_budget hid
  have hj := encWindowArgs_candidate_budget hid
  have hpi := budget_comp_linear (read_inSpace k c 2) (budget_prod hs hi)
  have hni := budget_comp_linear (read_inSpace k c 0) (budget_prod hs hi)
  have hpj := budget_comp_linear (read_inSpace k c 2) (budget_prod hs hj)
  have hnj := budget_comp_linear (read_inSpace k c 0) (budget_prod hs hj)
  have hone :=
    budget_const (encIn := encWindowArgs) (Bs := fun a => (encWindowArgs a).length) (encB := encNat)
      1
  have htwo :=
    budget_const (encIn := encWindowArgs) (Bs := fun a => (encWindowArgs a).length) (encB := encNat)
      2
  have ha := budget_natAdd hpj hni
  have hb := budget_natAdd (budget_natAdd hnj hpi) hd
  have hleft := budget_natLt (budget_natAdd hb hone) (budget_natAdd ha hone)
  have hright := budget_natLt (budget_natAdd ha htwo) hb
  have hfalse :=
    budget_const (encIn := encWindowArgs) (Bs := fun a => (encWindowArgs a).length)
      (encB := encBool) false
  have htrue :=
    budget_const (encIn := encWindowArgs) (Bs := fun a => (encWindowArgs a).length)
      (encB := encBool) true
  exact (budget_ite hleft hfalse (budget_ite hright hfalse htrue)).of_enc_eq
    fun ⟨σ, i, δ, j⟩ => by
      simp only [inWindow, decide_eq_true_eq]
      split_ifs <;> simp_all

end Turing.MultiTapePTM.BlockComputation.ScheduleRead
