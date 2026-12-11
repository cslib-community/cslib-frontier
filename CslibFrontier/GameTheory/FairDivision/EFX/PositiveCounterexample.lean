/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.FairDivision.EFX
import CslibFrontier.Tactic.CheckNatIntervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A positive four-agent EFX counterexample

Theorem 1 of [MahabadiRamakrishnanTarnawski2026], submission PDF pp. 3 and 7,
gives eight goods with strictly positive additive valuations for which no complete allocation
is both EFX and Pareto optimal. The finite certificate checks every ownership assignment.
-/

public section

namespace Cslib.FairDivision

namespace PositiveCounterexample

/-- The four-agent, eight-good valuation table of Mahabadi, Ramakrishnan and Tarnawski,
Theorem 1, submission PDF p. 3. Goods are ordered `x,y,a,b,c,d,p,q`. -/
@[expose] def values : Fin 4 → Fin 8 → ℕ :=
  ![![7, 6, 3, 3, 1, 1, 2, 1], ![6, 7, 1, 3, 3, 1, 1, 2],
    ![7, 6, 1, 1, 3, 3, 2, 1], ![6, 7, 3, 1, 1, 3, 1, 2]]

/-- Every good has strictly positive value for every agent. -/
theorem values_pos (i : Fin 4) (g : Fin 8) : 0 < values i g := by
  fin_cases i <;> fin_cases g <;> decide

private abbrev Allocation := Fin 8 → Fin 4

private def allocation (n : ℕ) : Allocation :=
  fun g => ⟨n / 4 ^ (g : ℕ) % 4, Nat.mod_lt _ (by decide)⟩

private def witnesses : List Allocation :=
  [![0, 2, 3, 1, 1, 3, 2, 1],
    ![2, 0, 3, 1, 1, 3, 0, 3],
    ![1, 3, 0, 0, 2, 2, 0, 1],
    ![1, 3, 0, 0, 2, 2, 2, 1],
    ![0, 2, 3, 1, 1, 3, 2, 3],
    ![2, 0, 3, 1, 1, 3, 0, 1],
    ![3, 1, 0, 0, 2, 2, 0, 3],
    ![3, 1, 0, 0, 2, 2, 2, 3],
    ![0, 1, 3, 0, 2, 2, 2, 3],
    ![0, 1, 3, 0, 2, 2, 3, 3],
    ![0, 1, 3, 1, 2, 2, 3, 3],
    ![0, 1, 3, 1, 2, 3, 2, 3],
    ![0, 2, 3, 1, 1, 3, 0, 3],
    ![0, 3, 0, 1, 2, 2, 2, 1],
    ![0, 3, 3, 1, 1, 2, 2, 1],
    ![0, 3, 3, 1, 1, 2, 2, 2],
    ![1, 3, 0, 0, 2, 2, 2, 3],
    ![2, 0, 3, 1, 1, 3, 2, 1],
    ![2, 0, 3, 1, 1, 3, 2, 3],
    ![2, 1, 0, 0, 1, 3, 3, 3],
    ![2, 1, 0, 0, 2, 3, 0, 3],
    ![2, 1, 3, 0, 1, 3, 0, 3],
    ![2, 3, 0, 0, 1, 2, 0, 1],
    ![2, 3, 0, 1, 1, 3, 0, 1]]

private def verified (n : ℕ) : Prop :=
  let a := allocation n
  -- Inspect the owner of the good directly, so each relevant removal is tested once.
  (∀ i g, i ≠ a g → bundleValue values a i (a g) - values i g ≤ bundleValue values a i i) →
    witnesses.any (fun b => decide (ParetoDominates values b a)) = true

private instance (n : ℕ) : Decidable (verified n) := by
  unfold verified
  infer_instance

check_nat_intervals verified_all for verified with 256 blocks of depth 8

/-- Every EFX allocation of the positive instance has a strict Pareto improvement.
This is Theorem 1 of [MahabadiRamakrishnanTarnawski2026], submission PDF p. 3;
all complete allocations are covered by a kernel-checked finite certificate. -/
theorem efx_has_pareto_improvement (a : Fin 8 → Fin 4) (ha : EFX values a) :
    ∃ b, ParetoDominates values b a := by
  have hid : allocation (finFunctionFinEquiv a).val = a := by
    exact finFunctionFinEquiv.symm_apply_apply a
  have hc := verified_all (finFunctionFinEquiv a)
  unfold verified at hc
  rw [hid] at hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp (hc (fun i g h => ha i (a g) g h rfl))
  exact ⟨b, of_decide_eq_true hb⟩

/-- Positive additive valuations need not admit an allocation that is both EFX and Pareto
optimal. This theorem concerns EFX and efficiency together, not existence of EFX alone. -/
theorem not_efx_and_paretoOptimal (a : Fin 8 → Fin 4) :
    ¬ (EFX values a ∧ ParetoOptimal values a) := by
  rintro ⟨ha, hp⟩
  exact hp (efx_has_pareto_improvement a ha)

end PositiveCounterexample

end Cslib.FairDivision
