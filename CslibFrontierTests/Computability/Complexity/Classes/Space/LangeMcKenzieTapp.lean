/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp

/-!
# Client tests and non-vacuity witnesses for `LangeMcKenzieTapp`

Verifies via ordinary `import` (no `import all`):
1. Direct client invocations of `RevSPACE_subset_DSPACE`, `DSPACE_subset_RevSPACE`,
   `RevSPACE_eq_DSPACE`, `RevL_eq_L`, and `RevPSPACE_eq_PSPACE` on `encBits`, including the
   sub-logarithmic constant space bound `fun _ => 0` and higher-universe `ULift.{1}`.
2. Concrete non-vacuity witnesses that `Set.univ` belongs to `RevSPACE encBits (fun _ => 0)`,
   `RevL encBits`, and `RevPSPACE encBits`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.LangeMcKenzieTapp

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Encodings
open Cslib.Complexity

/-- Concrete 1-state, 0-work-tape machine halting in 1 step with `[true]` on every input. -/
private noncomputable def constTrueTM : MultiTapeTM 0 Bool Unit :=
  ofTr () fun _ _ _ =>
    { state := none
      output := some true
      inputTape := 0
      workTapes := fun i => Fin.elim0 i }

private theorem constTrueTM_computes (input : List Bool) :
    constTrueTM.ComputesInTimeAndSpace input [true] 1 0 := by
  have h1 : constTrueTM.runFrom (constTrueTM.initCfg input) 1 =
      Cfg.mk none (constTrueTM.initCfg input).inputPos
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) [true] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := ()) rfl, constTrueTM, tr_ofTr]
    refine Cfg.ext rfl (by simp [Action.apply_inputPos])
      (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i) rfl
  refine ⟨⟨1, by rw [h1], by rw [h1]⟩, runsInTime_of_halted (by rw [h1]), fun p => ?_⟩
  simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]

/-- Non-vacuity witness: `Set.univ ∈ RevSPACE encBits (fun _ => 0)` (sub-logarithmic bound). -/
theorem univ_mem_revSPACE_zero :
    (Set.univ : Set (List Bool)) ∈ RevSPACE encBits (fun _ => 0) := by
  rw [RevSPACE_eq_DSPACE]
  refine ⟨0, 0, fun _ => 1, 0, Unit, inferInstance, constTrueTM, fun a => ?_⟩
  simpa [indicator] using constTrueTM_computes (encBits a)

/-- Non-vacuity witnesses for `RevL` and `RevPSPACE`. -/
theorem univ_mem_revL_and_revPSPACE :
    (Set.univ : Set (List Bool)) ∈ RevL encBits ∧
      (Set.univ : Set (List Bool)) ∈ RevPSPACE encBits := by
  have h0 : (Set.univ : Set (List Bool)) ∈ DSPACE encBits (fun _ => 0) :=
    RevSPACE_subset_DSPACE univ_mem_revSPACE_zero
  refine ⟨?_, ?_⟩
  · rw [RevL_eq_L, mem_L_iff_mem_DSPACE]
    exact DSPACE_mono (fun _ => Nat.zero_le _) h0
  · rw [RevPSPACE_eq_PSPACE, mem_PSPACE_iff_exists_mem_DSPACE]
    exact ⟨0, DSPACE_mono (fun _ => Nat.zero_le _) h0⟩

/-- Direct client witness for `RevSPACE_subset_DSPACE`, `DSPACE_subset_RevSPACE`,
`RevSPACE_eq_DSPACE`, `RevL_eq_L`, `RevPSPACE_eq_PSPACE`, and universe polymorphism. -/
theorem lmt_client_witness (s : ℕ → ℕ)
    (encU : ULift.{1} (List Bool) ↪ List Bool) :
    RevSPACE encBits s ⊆ DSPACE encBits s ∧
      DSPACE encBits s ⊆ RevSPACE encBits s ∧
      RevSPACE encBits s = DSPACE encBits s ∧
      RevL encBits = L encBits ∧
      RevPSPACE encBits = PSPACE encBits ∧
      RevSPACE encU s = DSPACE encU s :=
  ⟨RevSPACE_subset_DSPACE, DSPACE_subset_RevSPACE, RevSPACE_eq_DSPACE encBits s,
    RevL_eq_L encBits, RevPSPACE_eq_PSPACE encBits, RevSPACE_eq_DSPACE encU s⟩

end CslibFrontierTests.Computability.Complexity.Classes.Space.LangeMcKenzieTapp
