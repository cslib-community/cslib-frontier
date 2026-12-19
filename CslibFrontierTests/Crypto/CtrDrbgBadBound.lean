/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.BadBound

/-!
# Tests for the CTR_DRBG next-output bound

`Run.setKey` replaces one key of a toy run and keeps its counter block. A blind observation
satisfies the leakage hypothesis of `Cslib.CtrDrbg.closeTo_nextOutput` with `ε = 0` and `δ = 0`,
so the hypotheses can hold together.
-/

public section

namespace CslibFrontierTests.CtrDrbgBadBound

open Cslib Cslib.CtrDrbg Cslib.Probability
open scoped ENNReal

/-- The counter `V ↦ V + i + 1` on `Fin 8`. -/
@[expose] def counter8 : Counter (Fin 8) where
  next v i := v + Fin.castLE (by omega) i + 1
  injective := by decide

/-- Under the identity cipher, the run from `V = 3` reaches the counter block `V+4 = 7` in state
`1`; replacing the key of state `1` keeps that counter block. -/
example : ((run counter8 (fun _ x => x) 2 ⟨(0, 0), 3⟩).setKey 1 (1, 1)).state 1 = ⟨(1, 1), 7⟩ :=
  rfl

/-- A blind observation leaks nothing about any key: only the query term with `exp 0 = 1` and the
collision terms remain. -/
example {Block α : Type} [Fintype Block] [DecidableEq Block] [Nonempty Block]
    (c : Counter Block) (T : ℕ)
    (A : View T Block Unit → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    {q : ℕ} (hA : ∀ v ch, (A v ch).IsQueryBounded q) :
    CloseTo (nextOutput c T (fun _ => PMF.pure ()) A true)
      (nextOutput c T (fun _ => PMF.pure ()) A false)
      (∑ _j : Fin (T + 1), (q * ENNReal.ofReal (Real.exp 0) / (Fintype.card Block : ℝ≥0∞) ^ 2 + 0)
        + (T + 1).choose 2 / (Fintype.card Block : ℝ≥0∞) ^ 2 + 6 * T / Fintype.card Block) :=
  closeTo_nextOutput c _ A hA (ε := fun _ => 0) (δ := fun _ => 0) fun _ _ _ _ _ _ => by simp

end CslibFrontierTests.CtrDrbgBadBound
