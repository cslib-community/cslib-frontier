/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.FrameproofCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for collusion-secure fingerprinting codes

Executable `decide` checks, Reed–Solomon instantiations, strict hierarchy separations
(`2-TA ⊊ 2-IPP ⊊ 2-FP`), `(c + 1)`-collusion framing tightness, and empty-word boundary tests for
`CslibFrontier.Crypto.Primitives.FrameproofCode`.
-/

public section

namespace CslibFrontierTests.Crypto.FrameproofCode

open Cslib.Crypto.Primitives.FrameproofCode

/-- Prime witness for `3`. -/
instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Prime witness for `5`. -/
instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Linear polynomial evaluation `j ↦ a + b * j` over `ZMod q` on `Fin ℓ`. -/
@[expose] def linearWord {q ℓ : ℕ} (coeff : Fin 2 → ZMod q) (j : Fin ℓ) : ZMod q :=
  coeff 0 + coeff 1 * (j.val : ZMod q)

/-- Full linear Reed–Solomon code (`k = 2`, `ℓ = 5`) over `ZMod 5` (`25` codewords). -/
@[expose] def rsCode5 : Finset (Fin 5 → ZMod 5) :=
  Finset.univ.image (linearWord (q := 5) (ℓ := 5))

/-- Full linear Reed–Solomon code (`k = 2`, `ℓ = 3`) over `ZMod 3` (`9` codewords). -/
@[expose] def rsCode3 : Finset (Fin 3 → ZMod 3) :=
  Finset.univ.image (linearWord (q := 3) (ℓ := 3))

/-- Codeword `x ↦ x` in `rsCode5`. -/
@[expose] def rs5WordA : Fin 5 → ZMod 5 := linearWord ![0, 1]

/-- Codeword `x ↦ 2 * x` in `rsCode5`. -/
@[expose] def rs5WordB : Fin 5 → ZMod 5 := linearWord ![0, 2]

/-- Pirate word built from `{rs5WordA, rs5WordB}` taking `rs5WordA` at `0, 1, 2, 3` and `rs5WordB`
at `4`. -/
@[expose] def rs5Pirate : Fin 5 → ZMod 5 := ![0, 1, 2, 3, 3]

/-- First parent coalition `{0, 2x}` in `rsCode3` producing `![0, 0, 1]`. -/
@[expose] def rs3PairA : Finset (Fin 3 → ZMod 3) :=
  {linearWord ![0, 0], linearWord ![0, 2]}

/-- Second parent coalition `{2 + x, x}` in `rsCode3` disjoint from `rs3PairA`, also producing
`![0, 0, 1]`. -/
@[expose] def rs3PairB : Finset (Fin 3 → ZMod 3) :=
  {linearWord ![2, 1], linearWord ![0, 1]}

/-- Ambiguous pirate word over `ZMod 3` with disjoint parent pairs `rs3PairA` and `rs3PairB`. -/
@[expose] def rs3Pirate : Fin 3 → ZMod 3 := ![0, 0, 1]

/-- Size-3 coalition `{x, 2 + x, 1 + x}` in `rsCode3` framing innocent codeword `0`. -/
@[expose] def rs3Framers : Finset (Fin 3 → ZMod 3) :=
  {linearWord ![0, 1], linearWord ![2, 1], linearWord ![1, 1]}

/-- Innocent zero codeword in `rsCode3`. -/
@[expose] def rs3Zero : Fin 3 → ZMod 3 := linearWord ![0, 0]

/-- First codeword of the 3-word `2`-IPP, non-`2`-TA separation code of length `6` over `Fin 3`. -/
@[expose] def ippWord0 : Fin 6 → Fin 3 := ![0, 0, 1, 1, 1, 0]

/-- Second codeword of the 3-word `2`-IPP, non-`2`-TA separation code. -/
@[expose] def ippWord1 : Fin 6 → Fin 3 := ![1, 1, 0, 0, 0, 1]

/-- Third codeword of the 3-word `2`-IPP, non-`2`-TA separation code; strictly closer to `0` than
both `ippWord0` and `ippWord1`. -/
@[expose] def ippWord2 : Fin 6 → Fin 3 := ![0, 2, 0, 2, 0, 0]

/-- Three-word code over `Fin 3` of length `6` that is `2`-IPP (hence `2`-frameproof) yet fails
`2`-traceability. -/
@[expose] def ippNotTACode : Finset (Fin 6 → Fin 3) :=
  {ippWord0, ippWord1, ippWord2}

/-- All-zero pirate word formed by `{ippWord0, ippWord1}` in `ippNotTACode`. -/
@[expose] def ippPirate : Fin 6 → Fin 3 := ![0, 0, 0, 0, 0, 0]

/-- Empty word on `Fin 0 → Fin 3` for the `ℓ = 0` boundary witness. -/
@[expose] def emptyWord : Fin 0 → Fin 3 := Fin.elim0

private theorem linearWord_mem_reedSolomon {q ℓ : ℕ} [Fact q.Prime] (coeff : Fin 2 → ZMod q) :
    linearWord (ℓ := ℓ) coeff ∈
      Cslib.Code.reedSolomon (fun j : Fin ℓ => (j.val : ZMod q)) 2 := by
  refine Cslib.Code.mem_reedSolomon.mpr
    ⟨Polynomial.C (coeff 0) + Polynomial.C (coeff 1) * Polynomial.X, ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X]
      exact lt_of_le_of_lt (add_le_add Polynomial.degree_C_le le_rfl) (by decide)
  · funext j
    simp only [linearWord, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]

private theorem natCast_fin_injective {q : ℕ} [Fact q.Prime] :
    Function.Injective (fun j : Fin q => (j.val : ZMod q)) := by
  intro a b h
  exact Fin.ext (by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
      congrArg ZMod.val h)

private theorem linearWord_injective {q ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Injective (linearWord (q := q) (ℓ := ℓ)) := by
  intro c₁ c₂ h
  have h0 : c₁ 0 = c₂ 0 := by
    simpa only [linearWord, Nat.cast_zero, mul_zero, add_zero] using congrFun h ⟨0, by omega⟩
  have h1 : c₁ 1 = c₂ 1 := by
    have hv := congrFun h ⟨1, by omega⟩
    simp only [linearWord, Nat.cast_one, mul_one, h0, add_right_inj] at hv
    exact hv
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Executable checks on `feasibleFinset`, exact cardinality `1 * 2^4 = 16`, nearest-codeword
tracing in `rsCode5`, disjoint parent pairs and 3-colluder framing in `rsCode3`, strict nearest
innocent distance `2 < 3` in `ippNotTACode`, and `ℓ = 0` empty-word boundary. -/
theorem frameproof_executable_witnesses :
    rsCode5.card = 25 ∧
    rs5Pirate ∈ feasibleFinset ({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5)) ∧
    (feasibleFinset ({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5))).card = 16 ∧
    hammingDist rs5WordA rs5Pirate = 1 ∧
    hammingDist rs5WordB rs5Pirate = 3 ∧
    (∀ u ∈ rsCode5, hammingDist rs5WordA rs5Pirate ≤ hammingDist u rs5Pirate) ∧
    rsCode3.card = 9 ∧
    rs3PairA ⊆ rsCode3 ∧ rs3PairB ⊆ rsCode3 ∧
    rs3PairA.card = 2 ∧ rs3PairB.card = 2 ∧
    Disjoint rs3PairA rs3PairB ∧
    rs3Pirate ∈ feasibleFinset rs3PairA ∧
    rs3Pirate ∈ feasibleFinset rs3PairB ∧
    rs3Framers ⊆ rsCode3 ∧ rs3Framers.card = 3 ∧
    rs3Zero ∈ rsCode3 ∧ rs3Zero ∉ rs3Framers ∧
    rs3Zero ∈ feasibleFinset rs3Framers ∧
    ippPirate ∈ feasibleFinset ({ippWord0, ippWord1} : Finset (Fin 6 → Fin 3)) ∧
    hammingDist ippWord2 ippPirate = 2 ∧
    hammingDist ippWord0 ippPirate = 3 ∧
    hammingDist ippWord1 ippPirate = 3 ∧
    (feasibleFinset (∅ : Finset (Fin 0 → Fin 3))).card = 1 := by
  have hrs5Card : rsCode5.card = 25 := by
    rw [rsCode5, Finset.card_image_of_injective _ (linearWord_injective (by decide))]
    decide
  have hrs5Min : ∀ u ∈ rsCode5, hammingDist rs5WordA rs5Pirate ≤ hammingDist u rs5Pirate := by
    intro u hu
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu
    have hfor : ∀ a b : ZMod 5,
        hammingDist rs5WordA rs5Pirate ≤ hammingDist (linearWord ![a, b]) rs5Pirate := by decide
    have hceq : c = ![c 0, c 1] := by funext i; fin_cases i <;> rfl
    rw [hceq]
    exact hfor (c 0) (c 1)
  have hrs3Card : rsCode3.card = 9 := by
    rw [rsCode3, Finset.card_image_of_injective _ (linearWord_injective (by decide))]
    decide
  have hcard16 :
      (feasibleFinset ({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5))).card = 16 := by
    rw [card_feasibleFinset]
    decide
  have hcard1 : (feasibleFinset (∅ : Finset (Fin 0 → Fin 3))).card = 1 := by
    rw [card_feasibleFinset]
    decide
  have hmem3 (c : Fin 2 → ZMod 3) : linearWord c ∈ rsCode3 :=
    Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
  have hsub3A : rs3PairA ⊆ rsCode3 := by
    intro u hu
    simp only [rs3PairA, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact hmem3 _
  have hsub3B : rs3PairB ⊆ rsCode3 := by
    intro u hu
    simp only [rs3PairB, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact hmem3 _
  have hsub3F : rs3Framers ⊆ rsCode3 := by
    intro u hu
    simp only [rs3Framers, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact hmem3 _
  refine ⟨hrs5Card, mem_feasibleFinset.mpr (by dsimp only [InFeasibleSet]; decide), hcard16,
    by decide, by decide, hrs5Min, hrs3Card, hsub3A, hsub3B, by decide, by decide, by decide,
    mem_feasibleFinset.mpr (by dsimp only [InFeasibleSet]; decide),
    mem_feasibleFinset.mpr (by dsimp only [InFeasibleSet]; decide), hsub3F, by decide, hmem3 _,
    by decide, mem_feasibleFinset.mpr (by dsimp only [InFeasibleSet]; decide),
    mem_feasibleFinset.mpr (by dsimp only [InFeasibleSet]; decide),
    by decide, by decide, by decide, hcard1⟩

/-- `rsCode5` (`k = 2, ℓ = 5` over `ZMod 5`) satisfies `2`-TA (`2^2 * 1 = 4 < 5`), hence `2`-IPP,
`2`-FP, `1`-TA, `1`-IPP, and `1`-FP; also checks `card_feasibleFinset`, `mem_feasibleFinset`,
`InFeasibleSet.mono`, `inFeasibleSet_singleton_iff`, `inFeasibleSet_empty_iff`, and
`isFrameproof_iff_exists_sep_coord`. -/
theorem rs5_traceable_hierarchy_and_marking :
    IsTraceable 2 rsCode5 ∧
    IsIPP 2 rsCode5 ∧
    IsFrameproof 2 rsCode5 ∧
    IsTraceable 1 rsCode5 ∧
    IsIPP 1 rsCode5 ∧
    IsFrameproof 1 rsCode5 ∧
    (feasibleFinset ({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5))).card =
      ∏ j : Fin 5, (({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5)).image fun u => u j).card ∧
    InFeasibleSet rsCode5 rs5Pirate ∧
    (InFeasibleSet {rs5WordA} rs5WordB ↔ rs5WordB = rs5WordA) ∧
    InFeasibleSet (∅ : Finset (Fin 0 → Fin 3)) emptyWord ∧
    (∀ u ∈ rsCode5, ∀ C ⊆ rsCode5.erase u, C.card ≤ 2 → ∃ j : Fin 5, ∀ v ∈ C, u j ≠ v j) := by
  have hmem5 : ∀ u ∈ rsCode5,
      u ∈ Cslib.Code.reedSolomon (fun j : Fin 5 => (j.val : ZMod 5)) 2 := by
    intro u hu
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu
    exact linearWord_mem_reedSolomon c
  have hta2 : IsTraceable 2 rsCode5 :=
    isTraceable_reedSolomon natCast_fin_injective hmem5 (by decide)
  have hipp2 : IsIPP 2 rsCode5 := hta2.isIPP
  have hfp2 : IsFrameproof 2 rsCode5 := hipp2.isFrameproof (by decide)
  have hpir : InFeasibleSet ({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5)) rs5Pirate := by
    dsimp only [InFeasibleSet]
    decide
  have hsub : ({rs5WordA, rs5WordB} : Finset (Fin 5 → ZMod 5)) ⊆ rsCode5 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_image.mpr ⟨![0, 1], Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨![0, 2], Finset.mem_univ _, rfl⟩
  exact ⟨hta2, hipp2, hfp2, hta2.anti_coalition (by decide), hipp2.anti_coalition (by decide),
    hfp2.anti_coalition (by decide), card_feasibleFinset _, hpir.mono hsub,
    inFeasibleSet_singleton_iff, inFeasibleSet_empty_iff.mpr inferInstance,
    isFrameproof_iff_exists_sep_coord.mp hfp2⟩

/-- Strict separation `2-IPP ⊊ 2-FP` and sharpness of `c * (ℓ - d) < ℓ`: `rsCode3` (`k = 2, ℓ = 3`
over `ZMod 3`) is `2`-frameproof (`2 * 1 = 2 < 3`), and its 4-word subcode `rs3PairA ∪ rs3PairB`
inherits `2`-frameproofness, yet `rsCode3` is neither `2`-IPP (disjoint parents `rs3PairA` and
`rs3PairB` for `rs3Pirate`) nor `3`-frameproof (`rs3Framers` frames innocent `rs3Zero`). -/
theorem rs3_frameproof_not_ipp_and_tight :
    IsFrameproof 2 rsCode3 ∧
    IsFrameproof 2 (rs3PairA ∪ rs3PairB) ∧
    ¬ IsIPP 2 rsCode3 ∧
    ¬ IsFrameproof 3 rsCode3 ∧
    ¬ IsIPP 2 (∅ : Finset (Fin 0 → Fin 3)) := by
  have hmem3 : ∀ u ∈ rsCode3,
      u ∈ Cslib.Code.reedSolomon (fun j : Fin 3 => (j.val : ZMod 3)) 2 := by
    intro u hu
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu
    exact linearWord_mem_reedSolomon c
  have hfp2 : IsFrameproof 2 rsCode3 :=
    isFrameproof_reedSolomon natCast_fin_injective hmem3 (by decide)
  have hmem3 (c : Fin 2 → ZMod 3) : linearWord c ∈ rsCode3 :=
    Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
  have hsub3A : rs3PairA ⊆ rsCode3 := by
    intro u hu
    simp only [rs3PairA, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact hmem3 _
  have hsub3B : rs3PairB ⊆ rsCode3 := by
    intro u hu
    simp only [rs3PairB, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact hmem3 _
  have hsub3F : rs3Framers ⊆ rsCode3 := by
    intro u hu
    simp only [rs3Framers, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact hmem3 _
  have hnotIpp : ¬ IsIPP 2 rsCode3 := by
    intro hipp
    have hA : InFeasibleSet rs3PairA rs3Pirate := by dsimp only [InFeasibleSet]; decide
    have hB : InFeasibleSet rs3PairB rs3Pirate := by dsimp only [InFeasibleSet]; decide
    obtain ⟨u, -, hu⟩ := hipp rs3Pirate ⟨rs3PairA, hsub3A, by decide, hA⟩
    have huA : u ∈ rs3PairA := hu rs3PairA hsub3A (by decide) hA
    have huB : u ∈ rs3PairB := hu rs3PairB hsub3B (by decide) hB
    exact Finset.disjoint_left.mp (by decide : Disjoint rs3PairA rs3PairB) huA huB
  have hnotFp3 : ¬ IsFrameproof 3 rsCode3 := by
    intro hfp3
    have hf : InFeasibleSet rs3Framers rs3Zero := by dsimp only [InFeasibleSet]; decide
    have hmem : rs3Zero ∈ rs3Framers :=
      hfp3 rs3Framers hsub3F (by decide) rs3Zero (hmem3 _) hf
    exact absurd hmem (by decide)
  have hnotIpp0 : ¬ IsIPP 2 (∅ : Finset (Fin 0 → Fin 3)) := by
    intro hipp0
    obtain ⟨u, hu, -⟩ := hipp0 emptyWord
      ⟨∅, Finset.Subset.refl _, by decide, inFeasibleSet_empty_iff.mpr inferInstance⟩
    exact Finset.notMem_empty u hu
  exact ⟨hfp2, hfp2.anti_code (Finset.union_subset hsub3A hsub3B), hnotIpp, hnotFp3, hnotIpp0⟩

private theorem mem_of_coord1_eq {C : Finset (Fin 6 → Fin 3)} {w : Fin 6 → Fin 3}
    (hC : C ⊆ ippNotTACode) (hw : InFeasibleSet C w) :
    (w 1 = 0 → ippWord0 ∈ C) ∧ (w 1 = 1 → ippWord1 ∈ C) ∧ (w 1 = 2 → ippWord2 ∈ C) := by
  obtain ⟨v, hvC, hwv⟩ := hw 1
  have hv := hC hvC
  simp only [ippNotTACode, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [h] at hwv <;>
    first | exact hvC | exact absurd hwv (by decide)

/-- Strict separation `2-TA ⊊ 2-IPP`: `ippNotTACode` is `2`-IPP (every coordinate-1 value uniquely
identifies one of the 3 codewords, forcing that codeword into every parent coalition), and its
subcode `{ippWord0, ippWord1}` inherits `2`-IPP, yet `ippNotTACode` fails `2`-traceability because
innocent `ippWord2` has strictly smaller Hamming distance (`2 < 3`) to `ippPirate` than both
colluders `ippWord0` and `ippWord1`. -/
theorem ipp_not_traceable_separation :
    IsIPP 2 ippNotTACode ∧
    IsIPP 2 ({ippWord0, ippWord1} : Finset (Fin 6 → Fin 3)) ∧
    ¬ IsTraceable 2 ippNotTACode := by
  have hipp : IsIPP 2 ippNotTACode := by
    intro w _
    match h1 : w 1 with
    | 0 => exact ⟨ippWord0, by decide, fun C hC _ hw => (mem_of_coord1_eq hC hw).left h1⟩
    | 1 => exact ⟨ippWord1, by decide, fun C hC _ hw => (mem_of_coord1_eq hC hw).right.left h1⟩
    | 2 => exact ⟨ippWord2, by decide, fun C hC _ hw => (mem_of_coord1_eq hC hw).right.right h1⟩
  have hnotTa : ¬ IsTraceable 2 ippNotTACode := by
    intro hta
    have hpir : InFeasibleSet ({ippWord0, ippWord1} : Finset (Fin 6 → Fin 3)) ippPirate := by
      dsimp only [InFeasibleSet]
      decide
    have hmin : ∀ v ∈ ippNotTACode, hammingDist ippWord2 ippPirate ≤ hammingDist v ippPirate := by
      intro v hv
      simp only [ippNotTACode, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
    have hmem : ippWord2 ∈ ({ippWord0, ippWord1} : Finset (Fin 6 → Fin 3)) :=
      hta {ippWord0, ippWord1} (by decide) (by decide) (by decide) ippPirate hpir ippWord2
        (by decide) hmin
    exact absurd hmem (by decide)
  exact ⟨hipp, hipp.anti_code (by decide), hnotTa⟩

end CslibFrontierTests.Crypto.FrameproofCode
