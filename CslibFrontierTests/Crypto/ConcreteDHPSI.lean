/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.DHPSI.Concrete
public import Mathlib.NumberTheory.LucasLehmer

/-!
# Tests of the DH-PSI correctness error

The tests are proved in the additive group of `ZMod p` for any prime `p` and are then read at
`p = 7` and at the Mersenne prime `p = 2 ^ 127 - 1`. Every parameter is instantiated and no
security hypothesis is assumed: the group, its primality (by `decide` for `7`, by the Lucas–Lehmer
test for `2 ^ 127 - 1`), the input universe `ZMod p` and the blinding keys `1`.

With a uniform hash function `ZMod p → ZMod p`, inputs with at most `n` cross pairs fail with
probability at most `n / p` (`psi_correct`). No error below `1 / p` holds for all such inputs, by
the inputs `{0}` and `{1}` (`psi_tight`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteDHPSI

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open scoped NNReal

/-! ### Parameters -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ^ 127 - 1` is prime, by the Lucas–Lehmer test. -/
local instance : Fact (Nat.Prime (2 ^ 127 - 1)) :=
  ⟨lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)⟩

/-- The DH-PSI correctness game with inputs and hash values in `ZMod p` and both keys `1`. -/
noncomputable abbrev psiFamily (p : ℕ) [Fact p.Prime]
    (A : ℕ → ProbComp (DHPSI.Inputs (ZMod p))) (κ : ℕ) : Game :=
  DHPSI.correctnessGame (ZMod p) (1 : (ZMod p)ˣ) 1 (A κ)

/-- The adversaries whose inputs have at most `n` cross pairs. -/
abbrev PsiWithin (p : ℕ) (κ n : ℕ) (A : ℕ → ProbComp (DHPSI.Inputs (ZMod p))) : Prop :=
  ∀ s ∈ (A κ).eval.support, s.client.card * s.server.card ≤ n

/-! ### DH-PSI correctness -/

/-- Inputs with at most `n` cross pairs fail with probability at most `n / p`. -/
theorem psi_correct (p : ℕ) [Fact p.Prime] :
    Game.SuccWithin (psiFamily p) (PsiWithin p) (fun _ n => (n : ℝ≥0) / p) :=
  (DHPSI.correctnessGame_succWithin (G := fun _ => ZMod p) (X := fun _ => ZMod p)
    (q := fun _ => p) (fun _ => 1) (fun _ => 1)).mono fun _ _ => by simp [ZMod.card]

/-- No error below `1 / p` holds for every budget: the inputs `{0}` and `{1}` have one cross pair
and fail with probability `1 / p`. -/
theorem psi_tight (p : ℕ) [Fact p.Prime] {ε : ℝ≥0} (hε : ε < (p : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (psiFamily p) (PsiWithin p) (fun _ _ => ε) := fun H => by
  have hadv := DHPSI.succProbability_correctnessGame_singleton (G := ZMod p) (X := ZMod p)
    (1 : (ZMod p)ˣ) 1 (x := 0) (y := 1) zero_ne_one
  rw [ZMod.card] at hadv
  refine not_le.mpr hε (hadv.ge.trans (H 0 1 (fun _ => pure ⟨{0}, {1}⟩) fun s hs => ?_))
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
  simp [hs]

/-! ### The instances `p = 7` and `p = 2 ^ 127 - 1` -/

example : Game.SuccWithin (psiFamily 7) (PsiWithin 7) (fun _ n => (n : ℝ≥0) / 7) := by
  simpa using psi_correct 7

example : ¬ Game.SuccWithin (psiFamily 7) (PsiWithin 7) (fun _ _ => (8 : ℝ≥0)⁻¹) :=
  psi_tight 7 (by norm_num)

example :
    Game.SuccWithin (psiFamily (2 ^ 127 - 1)) (PsiWithin (2 ^ 127 - 1))
      (fun _ n => (n : ℝ≥0) / ((2 ^ 127 - 1 : ℕ) : ℝ≥0)) :=
  psi_correct _

example :
    ¬ Game.SuccWithin (psiFamily (2 ^ 127 - 1)) (PsiWithin (2 ^ 127 - 1)) (fun _ _ => 0) :=
  psi_tight _ (by norm_num)

end CslibFrontierTests.Crypto.ConcreteDHPSI
