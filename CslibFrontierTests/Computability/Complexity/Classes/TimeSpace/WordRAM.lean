/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.BasisSpace
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Trace
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Basic
import Mathlib.Tactic.NormNum

/-!
# WordRAM HPV and TISP Concrete Witnesses

Consolidated concrete witnesses for WordRAM basis ops, HPV potential/trace encoding, and WordRAM
TISP block queries.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.BasisSpace

open Cslib.WordRAM Cslib.WordRAM.HPV

example : interpChecked Basis.standard 8 (.bin BinOp.add) [5, 10] = some 15 := by
  rfl

example : interpChecked Basis.standard 8 StandardOp.width [] = some 8 := by
  rfl

end CslibFrontierTests.BasisSpace

namespace CslibFrontierTests.Potential

open Cslib.WordRAM.HPV

example : hpvGTilde (-8) ≤ hpvGTilde 10 :=
  hpvGTilde_mono (by norm_num)

example : hpvGTilde 256 ≤ 256 := by
  norm_num [hpvGTilde]

example : 100 + hpvPhi 500 + 2 ≤ hpvPhi 1000 ∨ hpvPhi 400 + hpvPhi 500 + 2 ≤ hpvPhi 1000 :=
  hpvPhi_split (E := 1000) (E₁ := 400) (E₂ := 500) (M := 100) (by decide) (by decide)

example : 400 + hpvPhi 500 + 2 ≤ hpvPhi 1000 ∨ hpvPhi 600 + hpvPhi 0 + 2 ≤ hpvPhi 1000 :=
  hpvPhi_split (E := 1000) (E₁ := 600) (E₂ := 0) (M := 400) (by decide) (by decide)

example : hpvPhi 1000 ≤ hpvBudgetMax 1000 :=
  hpvPhi_le_hpvBudgetMax le_rfl

end CslibFrontierTests.Potential

namespace Cslib.WordRAM.HPV.Tests

open Cslib.WordRAM

/-- Round-trip table encoding/decoding and strict-key lookup on a 2-entry table. -/
example :
    let tbl : List (ℕ × ℕ) := [(2, 5), (6, 3)]
    decodeTable 10 8 tbl.length (encodeTable 10 8 tbl) = tbl ∧
      codeStrictInc 10 8 tbl.length (encodeTable 10 8 tbl) 0 = true ∧
      codeLookup 10 8 tbl.length (encodeTable 10 8 tbl) 6 = some 3 := by
  intro tbl
  refine ⟨decodeTable_encodeTable tbl (by decide), ?_, ?_⟩
  · decide
  · decide

/-- Concrete non-vacuous `exists_finset_code` check on `{1, 4} ⊆ [0, 8)` with values `< 16`. -/
example :
    ∃ code < (8 * 16) ^ ({1, 4} : Finset ℕ).card,
      codeStrictInc 8 16 ({1, 4} : Finset ℕ).card code 0 = true ∧
      codeLookup 8 16 ({1, 4} : Finset ℕ).card code 4 = some 9 := by
  obtain ⟨code, hlt, hinc, hlook⟩ :=
    exists_finset_code (lo := 0) (hi := 8) (V := 16) ({1, 4} : Finset ℕ)
      (fun k => 2 * k + 1) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> omega)
  exact ⟨code, hlt, hinc, by simpa using hlook 4⟩

/-- Concrete non-vacuous `execTrace` and `exists_balanced_three_way_split` check on a 4-instruction
store-load-halt program: step `2` loads address `7` written at step `1`, so `[0, 4)` has at least
one internal RAW load. -/
example :
    let p : Program Basis.standard 2 :=
      [.op (.const 0 7), .op (.store 0 0), .op (.load 1 0), .halt 1]
    1 ≤ (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4).card ∧
      ∃ tMid, 0 ≤ tMid ∧ tMid < 4 ∧
        (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 tMid).card ≤
          (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4).card / 2 := by
  intro p
  have hmem :
      2 ∈ internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4 := by
    simp only [internalLoads, Finset.mem_filter, Finset.mem_Ico, hasInternalRaw]
    refine ⟨by omega, ?_⟩
    have hq : stepQuery p (execTrace p 4 (initCPU 2) (initMem []) 2).1 = some 7 := by
      decide
    rw [hq]
    refine ⟨1, by decide, ?_⟩
    decide
  have hpos : 1 ≤ (internalLoads p 4 (execTrace p 4 (initCPU 2) (initMem [])) 0 4).card :=
    Finset.one_le_card.mpr ⟨2, hmem⟩
  obtain ⟨tMid, h0, h4, hleft, _, _⟩ :=
    exists_balanced_three_way_split p 4 (execTrace p 4 (initCPU 2) (initMem [])) hpos
  exact ⟨hpos, tMid, h0, h4, hleft⟩

end Cslib.WordRAM.HPV.Tests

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
    { regs_fit := fun i => by
        cases i using Fin.cases with
        | zero => change Fits 4 1; decide
        | succ j => exact Fin.elim0 j
      writes_sorted := rfl
      addr_fit := fun e he => by
        simp only [FlatSparseSnap.toRAMSparse, List.mem_singleton] at he
        subst he
        decide
      val_fit := fun e he => by
        simp only [FlatSparseSnap.toRAMSparse, List.mem_singleton] at he
        subst he
        decide }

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
    · exact {
        regs_fit := fun _ => (by decide : Fits 4 0)
        writes_sorted := rfl
        addr_fit := by simp [incQueryGood]
        val_fit := by simp [incQueryGood]
      }
    · exact {
        regs_fit := fun _ => (by decide : Fits 4 1)
        writes_sorted := rfl
        addr_fit := by simp [incQueryGood]
        val_fit := by simp [incQueryGood]
      }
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
