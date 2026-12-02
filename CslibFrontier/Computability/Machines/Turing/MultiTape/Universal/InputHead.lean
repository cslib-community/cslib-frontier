/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import Mathlib.Tactic.Linarith

/-!
# A universal interpreter step with an external input head

When the input head is kept on its read-only tape, a transition needs the scanned symbol and one
bit distinguishing the left endpoint from every other position. Store this bit in the existing
configuration field as `0` or `1`. After running Christian Reitwiessner's `stepWith`, the change
in this field gives the physical movement. The next state, work tapes and output symbol are exact.

`exists_stepWith_inputMarker` bounds the workspace of a fixed native machine executing this local
transition from its encoded request. Positioning a head on the framed request and reading the
next symbol belong to the surrounding interpreter.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- Replace the input coordinate by a left-end marker: zero at the left end and one elsewhere. -/
@[expose] def SCfg.withInputMarker (c : SCfg) : SCfg :=
  {c with inputPos := min c.inputPos 1}

/-- One local transition recovers the full transition, including its emitted symbol and the new
input position. The absolute coordinate occurs only in the reconstruction of the physical head. -/
theorem stepWith_withInputMarker (d : Desc) (c : SCfg) (a : Option ℕ) :
    let next := stepWith d c.withInputMarker a
    stepWith d c a =
      ({next.1 with inputPos := c.inputPos - 1 + next.1.inputPos}, next.2) := by
  obtain ⟨q, p, ts⟩ := c
  have hp : p - 1 + min p 1 = p := by omega
  have hm (m : SignType) : moveInput p a m = p - 1 + moveInput (min p 1) a m := by
    cases p <;> cases m <;> cases a <;> simp [moveInput]
  cases q with
  | none => simp [SCfg.withInputMarker, stepWith, hp]
  | some q =>
    dsimp only [SCfg.withInputMarker, stepWith]
    split
    · next h => rw [h, hp]
    · next e h => rw [h, ← hm]

/-- A single fixed machine executes the universal transition on a reachable configuration with
a local input marker and a supplied scanned symbol. Its work cells are linear in description
length times simulated space, plus the symbol in unary. The bound holds for every run prefix. -/
theorem exists_stepWith_inputMarker :
    ∃ (c k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeTM k Bool State),
      ∀ (d : Desc) (x : List ℕ) (j : ℕ) (a : Option ℕ),
        let localCfg := (run d x j).withInputMarker
        ∃ time, machine.ComputesInTimeAndSpace (eWCtx ((d, localCfg), a))
          (encProd eCfg eSym (stepWith d localCfg a)) time
          (c * ((descLen d + 1) * (simSpace d x j + 1) + a.getD 0 + 1)) := by
  obtain ⟨c, ⟨k, State, hfinite, machine, hmachine⟩, _⟩ := stepWith_inO
  refine ⟨c * 128, k, State, hfinite, machine, ?_⟩
  intro d x j a
  let ctx : WCtx := ((d, (run d x j).withInputMarker), a)
  have hcfg := length_eCfg_set_inputPos_le_space d x j (min (run d x j).inputPos 1) 0
    (Nat.min_le_right ..)
  change (eCfg (run d x j).withInputMarker).length ≤ _ at hcfg
  have hsym := length_eSym_le (o := a) (b := a.getD 0) le_rfl
  have hsize : (eWCtx ctx).length + 1 ≤
      128 * ((descLen d + 1) * (simSpace d x j + 1) + a.getD 0 + 1) := by
    simp only [cfgSpaceBound, show (encNat (0 + 1)).length = 1 from rfl] at hcfg
    simp only [ctx, eWCtx, length_encProd]
    nlinarith [tapes_le d]
  have hrun := hmachine ctx
  exact ⟨_, hrun.1, hrun.2.1, hrun.2.2.mono (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c hsize)⟩

end Turing.MultiTapeTM.Universal
