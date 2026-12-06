/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Computability/Circuit/Replication.lean`)

public import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.Circuit.Simps

/-!
# The depth of replicated circuits

`Circuit.replicate c k` and `Circuit.replicateScalar c k` run `k` copies of a circuit `c` side by
side, one on each block of the input. The copies share no gates, so the depth does not grow.

This is kept apart from the replication API so that adding it does not rebuild that module's
importers.

## Main results

* `Cslib.Circuits.Circuit.depth_replicate_le`, `depth_replicateScalar_le`: `k` copies are at most
  as deep as one.
-/

public section

namespace Cslib.Circuits.Circuit

variable {σ : Signature} {n m : ℕ}

/-- **Disjoint copies are no deeper than one copy.** -/
@[circuit_bound]
theorem depth_replicate_le (c : Circuit σ n m) (k : ℕ) : (c.replicate k).depth ≤ c.depth := by
  have hwiring {a b d : ℕ} (e : Circuit σ a b) (select : Fin a → Fin d) :
      (e.comp (wiring σ select)).depth ≤ e.depth :=
    (depth_comp_le _ _).trans (by rw [depth_wiring, add_zero])
  induction k with
  | zero => simp only [replicate, parallelFamily, depth_wiring, Nat.zero_le]
  | succ k ih =>
    rw [replicate, parallelFamily]
    refine (depth_comp_le _ _).trans ?_
    rw [depth_wiring, zero_add]
    refine (hwiring _ _).trans ?_
    rw [parallel]
    exact (depth_append_le _ _).trans (max_le ((hwiring _ _).trans ih) (hwiring _ _))

/-- **Copies side by side are no deeper than one copy.** -/
@[circuit_bound]
theorem depth_replicateScalar_le (c : Circuit σ n 1) (k : ℕ) :
    (c.replicateScalar k).depth ≤ c.depth :=
  depth_pi_le _ fun _ => (depth_comp_le _ _).trans (by rw [depth_wiring, add_zero])

end Cslib.Circuits.Circuit
