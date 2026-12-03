/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning

/-!
# Conditioning on a deterministic observation

Observe `f ω` for an outcome drawn from a discrete law `ν`. For an observation of positive
probability, `mem_support_conditionalSnd_map_iff` identifies the surviving outcomes and
`conditionalSnd_map_prodMk_apply` gives their renormalized weights.
-/

public section

namespace Cslib.Probability.PMF

variable {Ω β : Type*}

theorem map_fst_map_prodMk (ν : PMF Ω) (f : Ω → β) :
    (ν.map fun ω => (f ω, ω)).map Prod.fst = ν.map f := by
  rw [PMF.map_comp]
  rfl

/-- At a possible observation, the conditional support is the corresponding fiber
of the original support. -/
theorem mem_support_conditionalSnd_map_iff (ν : PMF Ω) (f : Ω → β) {c : β}
    (hc : ν.map f c ≠ 0) (ω : Ω) :
    ω ∈ (conditionalSnd (ν.map fun ω => (f ω, ω)) c).support ↔ ω ∈ ν.support ∧ f ω = c := by
  rw [mem_support_conditionalSnd_iff _ _ (by rwa [map_fst_map_prodMk]), PMF.mem_support_map_iff]
  constructor
  · rintro ⟨_, hx, rfl, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hf⟩
    exact ⟨ω, hx, Prod.ext hf rfl⟩

/-- Conditioning on `f = c` keeps only outcomes with `f ω = c`. -/
theorem eq_of_mem_support_conditionalSnd_map (ν : PMF Ω) (f : Ω → β) {c : β}
    (hc : ν.map f c ≠ 0) {ω : Ω}
    (hω : ω ∈ (conditionalSnd (ν.map fun ω => (f ω, ω)) c).support) : f ω = c :=
  ((mem_support_conditionalSnd_map_iff ν f hc ω).mp hω).2

/-- Conditioning on `f = c` restricts to `f ω = c` and renormalizes. -/
theorem conditionalSnd_map_prodMk_apply [DecidableEq β] (ν : PMF Ω) (f : Ω → β) {c : β}
    (hc : ν.map f c ≠ 0) (ω : Ω) :
    conditionalSnd (ν.map fun ω => (f ω, ω)) c ω =
      (if f ω = c then ν ω else 0) / ν.map f c := by
  have hc' : c ∈ ((ν.map fun ω => (f ω, ω)).map Prod.fst).support := by rwa [map_fst_map_prodMk]
  rw [conditionalSnd_apply _ _ hc', map_fst_map_prodMk, PMF.map_apply]
  congr 1
  rw [tsum_eq_single ω fun ω' hω' => by simp [Ne.symm hω']]
  simp only [Prod.mk.injEq, eq_self, and_true, eq_comm (a := c) (b := f ω)]

end Cslib.Probability.PMF
