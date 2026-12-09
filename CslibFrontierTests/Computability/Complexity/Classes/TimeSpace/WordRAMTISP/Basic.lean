/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests and non-vacuity witnesses for `WordRAMTISP.Basic`

Verifies:
1. Concrete finite witnesses for `RAMWriteEntry`, `RAMSparseSnapshot`, `palindromeLang`,
   `RAMTISP` structural closure properties, `FlatAddInstr`, `prefilterFrames`, and
   `decodeFlatSparseSnap`.
2. Concrete binder-free positive and negative witnesses for `RAMBlockLang` exercising
   `mem_RAMBlockLang_of_honest`, `runs_of_mem_RAMBlockLang`, and `ramBlockLang_compl_mem_RAMTISP`.
-/

namespace CslibFrontierTests.WordRAMTISP.Basic

open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Concrete finite non-vacuity checks on snapshots, `palindromeLang`, and `RAMTISP` -/

example : ([] : List Bool) ∈ palindromeLang := rfl
example : [true, false, true] ∈ palindromeLang := rfl
example : [true, false] ∉ palindromeLang := by
  intro h
  have : ([true, false] : List Bool).reverse = [true, false] := h
  revert this
  decide

example : RAMSparseSnapshot.writesStrictlySorted ([] : List RAMWriteEntry) = true := rfl
example : RAMSparseSnapshot.writesStrictlySorted [⟨1, 5⟩, ⟨4, 2⟩] = true := rfl
example : RAMSparseSnapshot.writesStrictlySorted [⟨4, 2⟩, ⟨4, 3⟩] = false := rfl

example :
    (RAMSparseSnapshot.init 2).toState [1, 0, 1] = State.init [1, 0, 1] := by
  ext i
  · rfl
  · rfl
  · cases i <;> rfl

example : palindromeLang ∈ RAMTISP .additive encBits id (fun _ => 1) :=
  palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLangᶜ ∈ RAMTISP .additive encBits id (fun _ => 1) :=
  compl_mem_RAMTISP palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLang ∈ RAMTIME .additive encBits id :=
  RAMTISP_subset_RAMTIME palindrome_mem_RAMTISP_additive_linear_const

example :
    RAMTISP .additive encBits (fun n => n + 1) (fun n => n + 1) =
      RAMTIME .additive encBits (fun n => n + 1) :=
  RAMTISP_self_eq_RAMTIME

example :
    palindromeLang ∈
      RAMTISP .additive encBits id (fun n => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊) :=
  RAMTISP_polylog_subset_rpow (by norm_num : (0 : ℝ) < 1 / 4) 0
    (RAMTISP_mono (fun _ => le_rfl) (fun _ => le_rfl)
      palindrome_mem_RAMTISP_additive_linear_const)

example :
    decodeFlatSparseSnap 4 1 4 (encFlatSparseSnap ⟨0, [1], [⟨2, 3⟩]⟩) =
      some ⟨0, [1], [⟨2, 3⟩]⟩ :=
  decodeFlatSparseSnap_enc ⟨0, [1], [⟨2, 3⟩]⟩ (by decide) rfl
    ⟨fun i => by
        cases i using Fin.cases with
        | zero => change Fits 4 1; decide
        | succ j => exact Fin.elim0 j,
      rfl, fun e he => by
        simp only [FlatSparseSnap.toRAMSparse, List.mem_singleton] at he
        subst he; exact ⟨by decide, by decide⟩⟩

/-! ### 2. Concrete positive and negative witnesses for `RAMBlockLang` -/

example :
    let incProg : Program .additive 1 := [.op (.const ⟨0, by decide⟩ 1)]
    let incQueryGood : RAMBlockQuery 1 :=
      ⟨4, 2, [1, 0], ⟨0, fun _ => 0, []⟩, ⟨1, fun _ => 1, []⟩, 1, []⟩
    Runs incQueryGood.w incProg
      (incQueryGood.startSnap.toStatePref incQueryGood.inputTotalLen incQueryGood.inputPrefix)
      (incQueryGood.endSnap.toStatePref incQueryGood.inputTotalLen incQueryGood.inputPrefix)
      incQueryGood.steps := by
  intro incProg incQueryGood
  have hmem : incQueryGood ∈ RAMBlockLang incProg 1 1 4 := by
    refine mem_RAMBlockLang_of_honest ?_ ?_ (by decide) (by decide) ?_ ?_ ?_
      (Finset.Subset.refl _) ?_
    · simp [incQueryGood]
    · simp only [incQueryGood]
      exact Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
    · intro v hv
      simp only [incQueryGood, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide
    · exact ⟨fun _ => by change Fits 4 0; decide, rfl, fun _ h => nomatch h⟩
    · exact ⟨fun _ => by change Fits 4 1; decide, rfl, fun _ h => nomatch h⟩
    · refine RunsInWriteSet.tail (.refl _) ?_ ?_
      · unfold Next Cslib.WordRAM.step
        simp only [incQueryGood, incProg, RAMSparseSnapshot.toStatePref, List.getElem?_cons_zero,
          Op.eval_const, Data.put, show Fits 4 1 by decide, ↓reduceIte, Outcome.next.injEq]
        ext i
        · rfl
        · cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
        · rfl
      · simp [probes, incQueryGood, incProg, RAMSparseSnapshot.toStatePref, Op.probes, Probe.writes]
  exact runs_of_mem_RAMBlockLang hmem

example :
    let incProg : Program .additive 1 := [.op (.const ⟨0, by decide⟩ 1)]
    let incQueryBad : RAMBlockQuery 1 :=
      ⟨4, 2, [1, 0], ⟨0, fun _ => 0, []⟩, ⟨1, fun _ => 0, []⟩, 1, []⟩
    incQueryBad ∈ (RAMBlockLang incProg 1 1 4)ᶜ := by
  intro incProg incQueryBad hmem
  have hrun := runs_of_mem_RAMBlockLang hmem
  cases hrun with
  | tail _ _ _ h0 hstep =>
    cases h0
    unfold Next Cslib.WordRAM.step at hstep
    simp only [incQueryBad, incProg, RAMSparseSnapshot.toStatePref, List.getElem?_cons_zero,
      Op.eval_const, Data.put, show Fits 4 1 by decide, ↓reduceIte, Outcome.next.injEq] at hstep
    have hreg := congrArg (fun s : State 1 => s.data.regs ⟨0, by decide⟩) hstep
    simp [Data.set] at hreg

example :
    let incProg : Program .additive 1 := [.op (.const ⟨0, by decide⟩ 1)]
    ∃ D : ℕ, (RAMBlockLang incProg 1 1 4)ᶜ ∈
      RAMTISP .additive (encRAMBlockQuery 1)
        (fun N => (N + 1) * (N.size + 1) ^ D * (Nat.nthRoot 1 ((N + 1) ^ 1) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ D) :=
  ramBlockLang_compl_mem_RAMTISP _ (A_pow := 1) (B_pow := 1) (K_w := 4) (by decide)


end CslibFrontierTests.WordRAMTISP.Basic
