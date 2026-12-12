/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting

/-!
# Acceptance after forgetting transition multiplicity

A sufficient counting-machine clock also bounds its nondeterministic interpretation.
Existence of a halted accepting path is equivalent to positivity of the count at that clock.
-/

public section

namespace Turing.MultiTapeCTM

variable {k t : ℕ} {State : Type} {input : List Bool} {M : MultiTapeCTM k Bool State}

/-- A counting clock is a time bound for the nondeterministic machine. -/
theorem HaltsWithin.runsInTime (h : M.HaltsWithin t (Cfg.init M.initial input)) :
    M.toNTM.RunsInTime input t :=
  fun p hp => h.paths_halted p.toRunPath p.head_eq hp

/-- At a sufficient clock, a counting machine has positive accepting count exactly when its
nondeterministic interpretation accepts. -/
theorem HaltsWithin.accepts_toNTM_iff (h : M.HaltsWithin t (Cfg.init M.initial input)) :
    M.toNTM.Accepts input ↔ 0 < M.acceptCount t (Cfg.init M.initial input) := by
  constructor
  · rintro ⟨p, hh, hout⟩
    exact (h.branchCount_pos_iff (· == [true])).mpr
      ⟨p.toRunPath, p.head_eq, hh, beq_iff_eq.mpr hout⟩
  · intro hp
    obtain ⟨p, hhead, hh, hout⟩ := (h.branchCount_pos_iff (· == [true])).mp hp
    exact ⟨⟨p, hhead⟩, hh, beq_iff_eq.mp hout⟩

end Turing.MultiTapeCTM
