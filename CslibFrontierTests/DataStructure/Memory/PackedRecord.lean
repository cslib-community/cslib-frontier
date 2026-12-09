/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Memory.PackedRecord

/-!
# Tests for `DataStructure.Memory.PackedRecord`

Concrete `w = 8` mixed `PackedRecord.Layout` combining a 2-word header (`bitOff = 0`, `width = 8`)
and a straddling `5`-bit packed array of `4` entries, exercising `abs_writeWord`, `abs_writePacked`,
readback equations, out-of-range zeroing, and `abs_eq_of_modifies`.
-/

namespace CslibFrontierTests.DataStructure.Memory.PackedRecord

open Cslib.DataStructure Cslib.DataStructure.PackedRecord
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-- Two-region cell index mixing full-word header slots and `5`-bit packed entries. -/
public inductive MixCell where | hdr (j : ℕ) | arr (idx : ℕ) deriving DecidableEq

/-- Cell admissibility for `mixLayout`. -/
@[expose] public def mixOk : MixCell → Prop | .hdr j => j < 2 | .arr idx => idx < 4

public instance : DecidablePred mixOk
  | .hdr _ | .arr _ => inferInstanceAs (Decidable (_ < _))

/-- Cell bit widths for `mixLayout`. -/
@[expose] public def mixWidth : MixCell → ℕ | .hdr _ => 8 | .arr _ => 5

/-- Concrete mixed `PackedRecord.Layout` with a 2-word header and a straddling `5`-bit array. -/
@[expose] public def mixLayout : PackedRecord.Layout mixOk mixWidth 8 where
  wordAddr | .hdr j => j | .arr idx => 2 + wordOffset 5 8 idx
  bitOff | .hdr _ => 0 | .arr idx => bitOffset 5 8 idx
  bitOff_lt | .hdr _, _ => Nat.zero_lt_succ 7 | .arr _, _ => bitOffset_lt (by decide)
  width_le | .hdr _, _ => le_rfl | .arr _, _ => Nat.le_add_right 5 3
  disjoint i j hi hj hne := by
    have hdisj : Disjoint (Set.Ico 0 2) (Set.Ico 2 (2 + packedWords 4 5 8)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => Nat.not_lt.mpr h2.1 h1.2
    have ha : ∀ {idx}, idx < 4 → 2 + wordOffset 5 8 idx ∈ Set.Ico 2 (2 + packedWords 4 5 8) ∧
        (8 < bitOffset 5 8 idx + 5 →
          2 + wordOffset 5 8 idx + 1 ∈ Set.Ico 2 (2 + packedWords 4 5 8)) := fun h => by
      have := wordOffset_add_one_lt_packedWords (N := 4) (k := 5) (w := 8) (by decide) h
      exact ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
    cases i <;> cases j <;> dsimp only [mixOk, mixWidth] at hi hj ⊢
    · exact disjoint_bits_of_word_disjoint (R₁ := {_}) (R₂ := {_})
        (Set.disjoint_singleton.mpr fun h => hne (congrArg MixCell.hdr h))
        (by decide) le_rfl (by decide) le_rfl rfl (by omega) rfl (by omega)
    · exact disjoint_bits_of_word_disjoint hdisj (by decide) le_rfl (bitOffset_lt (by decide))
        (by decide) ⟨Nat.zero_le _, hi⟩ (by omega) (ha hj).1 (ha hj).2
    · exact disjoint_bits_of_word_disjoint hdisj.symm (bitOffset_lt (by decide)) (by decide)
        (by decide) le_rfl (ha hi).1 (ha hi).2 ⟨Nat.zero_le _, hj⟩ (by omega)
    · exact disjoint_bits_of_packed_ne fun h => hne (congrArg MixCell.arr h)

/-- Entry `1` (`bitOff = 5`, `width = 5`) genuinely straddles words `2` and `3` (`5 + 5 > 8`). -/
public theorem mixLayout_straddling_witness :
    mixLayout.wordAddr (.arr 1) = 2 ∧ mixLayout.bitOff (.arr 1) = 5 ∧
    8 < mixLayout.bitOff (.arr 1) + mixWidth (.arr 1) := ⟨rfl, rfl, by decide⟩

/-- Sequential full-word and straddling packed writes act as independent `Function.update`s. -/
public theorem mixLayout_write_noninterference :
    let m₀ : ℕ → ℕ := fun _ => 0
    let m₁ := Function.update m₀ 1 173
    let m₂ := writePacked 2 5 8 m₁ 1 27
    let m₃ := writePacked 2 5 8 m₂ 3 19
    mixLayout.abs m₃ (.hdr 1) = 173 ∧ mixLayout.abs m₃ (.hdr 0) = 0 ∧
    mixLayout.abs m₃ (.arr 1) = 27 ∧ mixLayout.abs m₃ (.arr 3) = 19 ∧
    mixLayout.abs m₃ (.arr 2) = 0 ∧ mixLayout.abs m₃ (.arr 4) = 0 ∧
    m₃ 1 = 173 ∧ readPacked 2 5 8 m₃ 1 = 27 ∧ readPacked 2 5 8 m₃ 3 = 19 := by
  intro m₀ m₁ m₂ m₃
  have h0_hdr : mixLayout.abs m₀ (.hdr 0) = 0 :=
    (mixLayout.mem_eq_abs (i := .hdr 0) (by decide) rfl rfl (by decide)).symm
  have h0_arr : mixLayout.abs m₀ (.arr 2) = 0 :=
    (mixLayout.readPacked_eq_abs (i := .arr 2) (by decide) rfl rfl).symm.trans
      (readPacked_zero rfl rfl)
  have h1 : mixLayout.abs m₁ = Function.update (mixLayout.abs m₀) (.hdr 1) 173 :=
    mixLayout.abs_writeWord (i := .hdr 1) (by decide) rfl rfl (by decide)
  have h2 : mixLayout.abs m₂ = Function.update (mixLayout.abs m₁) (.arr 1) 27 :=
    mixLayout.abs_writePacked (i := .arr 1) (base := 2) (idx := 1) (by decide) rfl rfl (by decide)
  have h3 : mixLayout.abs m₃ = Function.update (mixLayout.abs m₂) (.arr 3) 19 :=
    mixLayout.abs_writePacked (i := .arr 3) (base := 2) (idx := 3) (by decide) rfl rfl (by decide)
  have hm3 : m₃ 1 < 2 ^ 8 := writePacked_lt_two_pow (by decide) (writePacked_lt_two_pow (by decide)
    (fun a => by by_cases ha : a = 1 <;> simp [m₁, m₀, ha]) 1 27) 3 19 1
  refine ⟨by simp [h3, h2, h1], by simp [h3, h2, h1, h0_hdr], by simp [h3, h2], by simp [h3],
    by simp [h3, h2, h1, h0_arr], mixLayout.abs_of_not_ok m₃ (by decide),
    (mixLayout.mem_eq_abs (i := .hdr 1) (by decide) rfl rfl hm3).trans (by simp [h3, h2, h1]),
    (mixLayout.readPacked_eq_abs (i := .arr 1) (by decide) rfl rfl).trans (by simp [h3, h2]),
    (mixLayout.readPacked_eq_abs (i := .arr 3) (by decide) rfl rfl).trans (by simp [h3])⟩

/-- `abs_eq_of_modifies` preserves `mixLayout.abs` outside `[0, 2 + packedWords 4 5 8)`. -/
public theorem mixLayout_modifies_frame (s t : Memory.State)
    (hfr : 2 + packedWords 4 5 8 ≤ s.frontier)
    (hm : Memory.Modifies {a | 2 + packedWords 4 5 8 ≤ a} s t) :
    mixLayout.abs t.mem = mixLayout.abs s.mem := by
  have hcell : ∀ i, mixOk i → ∀ a ∈ mixLayout.cellWords i, a < 2 + packedWords 4 5 8 := by
    rintro (j | idx) hi a ha
    · dsimp only [mixOk, Layout.cellWords, mixLayout, mixWidth] at hi ha
      rcases ha with rfl | ⟨_, _⟩ <;> omega
    · dsimp only [mixOk, Layout.cellWords, mixLayout, mixWidth] at hi ha
      have := wordOffset_add_one_lt_packedWords (N := 4) (k := 5) (w := 8) (by decide) hi
      rcases ha with rfl | ⟨_, rfl⟩ <;> omega
  exact mixLayout.abs_eq_of_modifies hm (fun i hi a ha => (hcell i hi a ha).trans_le hfr)
    fun i hi => Set.disjoint_left.mpr fun a haS haC => not_lt_of_ge haS (hcell i hi a haC)

end CslibFrontierTests.DataStructure.Memory.PackedRecord
