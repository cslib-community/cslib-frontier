/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.DHPSI.Concrete

/-!
# Tests of the DH-PSI correctness error

Exercises `DHPSI.correctnessGame_succWithin` and `DHPSI.succProbability_correctnessGame_singleton`
in the additive group of `ZMod p` for any prime `p`, input universe `ZMod p`, and blinding keys `1`:

* `psi_correct`: inputs with at most `n` cross pairs fail with probability at most `n / p`.
* `psi_tight`: ordinary-import singleton witness `{0}` and `{1}` showing no error below `1 / p`
  holds for every budget.
* `psi_empty_budget_zero`: with one empty input set (`∅`, `{0}`), budget `0` gives failure
  probability `0`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteDHPSI

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open scoped NNReal

/-! ### DH-PSI correctness -/

/-- Inputs in `ZMod p` with at most `n` cross pairs fail with probability at most `n / p`. -/
theorem psi_correct (p : ℕ) [Fact p.Prime] :
    Game.SuccWithin
      (fun A κ => DHPSI.correctnessGame (ZMod p) (1 : (ZMod p)ˣ) 1 (A κ))
      (fun κ n (A : ℕ → ProbComp (DHPSI.Inputs (ZMod p))) =>
        ∀ s ∈ (A κ).eval.support, s.client.card * s.server.card ≤ n)
      (fun _ n => (n : ℝ≥0) / p) :=
  (DHPSI.correctnessGame_succWithin (G := fun _ => ZMod p) (X := fun _ => ZMod p)
    (q := fun _ => p) (fun _ => 1) (fun _ => 1)).mono fun _ _ => by simp [ZMod.card]

/-- No error below `1 / p` holds for every budget: the singleton inputs `{0}` and `{1}` have one
cross pair and fail with probability `1 / p`. -/
theorem psi_tight (p : ℕ) [Fact p.Prime] {ε : ℝ≥0} (hε : ε < (p : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun A κ => DHPSI.correctnessGame (ZMod p) (1 : (ZMod p)ˣ) 1 (A κ))
      (fun κ n (A : ℕ → ProbComp (DHPSI.Inputs (ZMod p))) =>
        ∀ s ∈ (A κ).eval.support, s.client.card * s.server.card ≤ n)
      (fun _ _ => ε) := fun H => by
  have hadv := DHPSI.succProbability_correctnessGame_singleton (G := ZMod p) (X := ZMod p)
    (1 : (ZMod p)ˣ) 1 (x := 0) (y := 1) zero_ne_one
  rw [ZMod.card] at hadv
  refine not_le.mpr hε (hadv.ge.trans (H 0 1 (fun _ => pure ⟨{0}, {1}⟩) fun s hs => ?_))
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
  simp [hs]

/-- With one empty input set, the cross-pair count is `0` and the failure probability is `0`. -/
theorem psi_empty_budget_zero (p : ℕ) [Fact p.Prime] :
    Game.succProbability
      (DHPSI.correctnessGame (ZMod p) (1 : (ZMod p)ˣ) 1 (pure ⟨∅, ({0} : Finset (ZMod p))⟩)) =
      0 := by
  have hle := psi_correct p 0 0 (fun _ => pure ⟨∅, {0}⟩) fun s hs => by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
    simp [hs]
  simpa only [Nat.cast_zero, zero_div, nonpos_iff_eq_zero] using hle

end CslibFrontierTests.Crypto.ConcreteDHPSI
