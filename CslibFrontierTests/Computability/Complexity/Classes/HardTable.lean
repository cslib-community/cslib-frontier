/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.HardTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Tests for `HardTable`

Exercises `IsFirstHardTable`, `IsFirstHardTable.unique`, `exists_isFirstHardTable`,
`slice_firstHardTableLanguage`, `complexity_tableFunction_le_slice_firstHardTable`,
`exists_shannonHard_div_of_ge`, `qPadInEnc`, `certLength_budget_le_qPadLen`,
`paddedFirstHardLanguage_mem_PSPACE`, and `exists_decidableInTimeAndSpace_of_mem_PSPACE_pad` on a
concrete length-2 truth-table instance.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.HardTable

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Fixed-length tables with positive binary value; for `N = 2`, the least witness is
`[false, true]`. -/
@[expose] def sampleHard (_ N : ℕ) (T : List Bool) : Prop :=
  T.length = N ∧ 0 < BitString.binaryValue T

/-- Concrete refuter: accepts when `binaryValue T < s` and the certificate starts with `true`. -/
@[expose] def sampleVer (z : (List Bool × ℕ) × List Bool) : Bool :=
  decide (BitString.binaryValue z.1.1 < z.1.2) && MCSP.tableValue z.2 []

/-- Language evaluating the first length-2 hard table on the first bit of the input. -/
@[expose] def sampleLang : Language Bool :=
  {w | ∃ T, IsFirstHardTable (sampleHard w.length 2) T ∧ MCSP.tableValue T (w.take 1) = true}

private theorem isFirst_sampleHard : IsFirstHardTable (sampleHard 2 2) [false, true] :=
  ⟨⟨rfl, by decide⟩, fun _ h => by have := h.2; simpa [BitString.binaryValue]⟩

/-- Concrete uniqueness, existence, slice evaluation, and prefix circuit-complexity transfer. -/
theorem firstHardTable_concrete :
    (∀ T, IsFirstHardTable (sampleHard 2 2) T → T = [false, true]) ∧
    (∃ T, IsFirstHardTable (sampleHard 2 2) T) ∧
    sampleLang.slice 2 ![true, false] = true ∧
    sampleLang.slice 2 ![false, true] = false ∧
    complexity interpretation (single (MCSP.tableFunction 1 [false, true])) ≤
      complexity interpretation (single (sampleLang.slice 2)) + 2 := by
  refine ⟨fun T hT => hT.unique (fun _ h => h.1) isFirst_sampleHard,
    exists_isFirstHardTable ⟨[false, true], rfl, by decide⟩, ?_, ?_,
    complexity_tableFunction_le_slice_firstHardTable (m := fun _ => 1)
      (Hard := fun n => sampleHard n 2) (fun _ => Iff.rfl) (fun _ h => h.1) isFirst_sampleHard
      (by decide)⟩
  · rw [slice_firstHardTableLanguage (proj := fun w => w.take 1) (Hard := fun n => sampleHard n 2)
      (fun _ => Iff.rfl) (fun _ h => h.1) isFirst_sampleHard]; decide
  · rw [slice_firstHardTableLanguage (proj := fun w => w.take 1) (Hard := fun n => sampleHard n 2)
      (fun _ => Iff.rfl) (fun _ h => h.1) isFirst_sampleHard]; decide

/-- Concrete encoding length, certificate-budget bound, and Shannon witness instantiation. -/
theorem qPadInEnc_and_shannon_concrete :
    (qPadInEnc ([true], 2)).length = 5 ∧
    certLength 1 (MCSP.budget 1 (2 ^ 1 / (1 + 1))) ≤
      certLength (qPadInEnc ([true], 2 ^ 1)).length (qPadInEnc ([true], 2 ^ 1)).length ∧
    ∃ m T, T.length = 2 ^ m ∧
      2 ^ m / (2 * (m + 1)) < complexity interpretation (single (MCSP.tableFunction m T)) := by
  refine ⟨by decide, certLength_budget_le_qPadLen (fun _ => 1) [true], ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_shannonHard_div_of_ge (c := 2) (by decide)
  obtain ⟨T, hlen, hlt⟩ := hM₀ M₀ le_rfl
  exact ⟨M₀, T, hlen, hlt⟩

/-- `paddedFirstHardLanguage_mem_PSPACE` and `exists_decidableInTimeAndSpace_of_mem_PSPACE_pad`
on the concrete length-2 hard-table instance. -/
theorem paddedFirstHard_concrete_space :
    ∃ (K E : ℕ) (t : List Bool → ℕ),
      DecidableInTimeAndSpace
        {x : List Bool | ∃ T, IsFirstHardTable (sampleHard x.length (2 ^ 1)) T ∧
          MCSP.tableValue T (x.take 1) = true}
        encBits t (fun x => K * ((x.length + 1) ^ E * 2 ^ (E * 1))) := by
  have hver_pt : ComputableInPolyTime sampleVer (encProd (encProd encBits encNat) encBits)
      encBool := by
    open ComputableInPolyTime in
    have h1 := fst (encProd encBits encNat) encBits
    have hT := (fst encBits encNat).comp h1
    have hs := (snd encBits encNat).comp h1
    have hc := snd (encProd encBits encNat) encBits
    exact bool_and' (binary_lt' (bitsBinaryValue.comp' hT) hs)
      (MCSP.computableInPolyTime_tableValue.comp (hc.prod (const [])))
  have hPS := paddedFirstHardLanguage_mem_PSPACE
    (arity := fun _ => 1) (thresh := fun _ _ => 1) (Hard := sampleHard) (ver := sampleVer)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) hver_pt
    (fun _ _ _ h => h.1)
    (fun _ T w _ hr hH => by
      simp only [sampleVer, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact Nat.not_lt.mpr (Nat.le_of_lt_succ hr.1) hH.2)
    (fun x T hlen hnot => ⟨[true], by
      simp only [List.length_singleton, certLength, qPadInEnc, length_encProd, encBits_apply,
        encUnary_apply, List.length_replicate]
      omega, fun _ => by
      have h0 : BitString.binaryValue T = 0 := by
        have := mt (And.intro hlen) hnot; omega
      simp [sampleVer, h0, MCSP.tableValue, BitString.boundedBinaryValue]⟩)
  simpa using exists_decidableInTimeAndSpace_of_mem_PSPACE_pad (ComputableInPolyTime.const 1) hPS

end CslibFrontierTests.Computability.Complexity.Classes.HardTable
