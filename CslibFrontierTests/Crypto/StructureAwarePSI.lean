/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.StructureAwarePSI
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Checked concrete witness for GRS '22 Structure-Aware PSI (`sa-PSI`)

Exercises ball disjointness (`IsSeparated`), fuzzy intersection `fuzzyInter`, spatial hashing
(`gridCell`, `cellCoverLinf`), `2δ`-separation sharpness, and concrete `sa-PSI` false-positive and
simulation bounds at `d = 2, δ = 1, w = 3, F = ZMod 17`.
-/

set_option linter.privateModule false

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI
open scoped Cslib.Probability.PMF

namespace CslibFrontierTests.Crypto.StructureAwarePSI

private theorem vandermonde_exists_rightInv_of_card_eq {F : Type*} [Field F] {n : ℕ}
    {s : Finset F} (hcard : s.card = n) :
    ∃ R : Matrix (Fin n) (Fin s.card) F,
      (vandermondeOKVS F n).rowMatrix (finsetKeys s) * R = 1 := by
  let e : Fin n ≃ Fin s.card := finCongr hcard.symm
  have hinj : Function.Injective (finsetKeys s ∘ e) := (finsetKeys_injective s).comp e.injective
  obtain ⟨R', hR'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (vandermondeOKVS_surjective hinj)
  refine ⟨R'.submatrix id e.symm, ?_⟩
  ext i j
  have h := congrFun (congrFun hR' (e.symm i)) (e.symm j)
  simpa [vandermondeOKVS, Matrix.mul_apply, Matrix.one_apply, LinearOKVS.rowMatrix_apply,
    Function.comp_apply] using h



private local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private def witnessX : Fin 2 → Fin 2 → ℤ := ![ ![(0 : ℤ), 0], ![4, 4] ]

private def witnessY : Fin 2 → Fin 2 → ℤ := ![ ![(1 : ℤ), 1], ![2, 2] ]

private def witnessTags : Fin 2 → ZMod 17 := ![3, 11]

private def witnessBox : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-1 : ℤ) 5

private theorem witnessX_separated : IsSeparated 1 witnessX := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem witnessBalls_subset_box :
    unionFinset (fun a ↦ ballLinf 1 (witnessX a)) ⊆ witnessBox := by
  intro x hx; obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hx
  rw [mem_ballLinf_iff, distLinf_le_iff] at ha; rw [witnessBox, Fintype.mem_piFinset]
  intro i; rw [Finset.mem_Icc]; have hi := ha i
  fin_cases a <;> fin_cases i <;> simp [witnessX] at hi ⊢ <;> omega

private theorem witnessFuzzyInter_eq : fuzzyInter 1 witnessX witnessY = { ![(1 : ℤ), 1] } := by
  ext y
  simp only [fuzzyInter, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨0, rfl⟩, 0, by decide⟩⟩
  rintro ⟨⟨b, rfl⟩, a, ha⟩
  fin_cases b
  · rfl
  · fin_cases a <;> simp [witnessX, witnessY, distLinf] at ha

private noncomputable def witnessEncoder :
    StructureAwareEncoder (Fin 2 → ℤ) (ZMod 17) witnessBox.card 2
      (fun a ↦ ballLinf 1 (witnessX a)) :=
  indicatorEncoder witnessBox (fun a ↦ ballLinf 1 (witnessX a)) witnessBalls_subset_box

private noncomputable def witnessStoreS : Fin witnessBox.card → ZMod 17 :=
  witnessEncoder.rightInv *ᵥ expandConst (fun a ↦ ballLinf 1 (witnessX a)) witnessTags

private theorem witnessStoreS_mem_support :
    witnessStoreS ∈ (witnessEncoder.encodeConst witnessTags).support := by
  rw [StructureAwareEncoder.encodeConst, mem_support_encodeDist_iff witnessEncoder.rightInv_spec]
  rw [witnessStoreS, Matrix.mulVec_mulVec, witnessEncoder.rightInv_spec, Matrix.one_mulVec]

private theorem witnessDecode_Y0 : witnessEncoder.okvs.decode witnessStoreS (witnessY 0) = 3 :=
  ballEncoder_encodeConst_correct witnessX_separated witnessEncoder witnessTags
    witnessStoreS_mem_support (i := 0) (by decide)

private theorem witnessDecode_Y1 : witnessEncoder.okvs.decode witnessStoreS (witnessY 1) = 0 := by
  refine indicatorEncoder_decode_zero_of_not_mem witnessBox _ witnessBalls_subset_box witnessTags ?_
  intro hmem
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hmem
  rw [mem_ballLinf_iff] at ha
  fin_cases a <;> simp [witnessX, witnessY, distLinf] at ha

private theorem witnessTagSet_eq :
    saPSITagSet witnessEncoder witnessStoreS witnessY = {(3 : ZMod 17), 0} := by
  ext z
  simp only [saPSITagSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩
    fin_cases b
    · exact Or.inl witnessDecode_Y0
    · exact Or.inr witnessDecode_Y1
  · rintro (rfl | rfl)
    · exact ⟨0, witnessDecode_Y0⟩
    · exact ⟨1, witnessDecode_Y1⟩

private theorem witnessStoreY_eq (P : Fin 2 → ZMod 17)
    (hP : ∀ j, (vandermondeOKVS (ZMod 17) 2).decode P
      (saPSITags witnessEncoder witnessStoreS witnessY j) =
      (saPSITags witnessEncoder witnessStoreS witnessY j) ^ 2) :
    P = ![0, 3] := by
  obtain ⟨j0, hj0⟩ := (mem_finsetKeys_iff (saPSITagSet witnessEncoder witnessStoreS witnessY)
    (0 : ZMod 17)).mpr (by rw [witnessTagSet_eq]; simp)
  obtain ⟨j3, hj3⟩ := (mem_finsetKeys_iff (saPSITagSet witnessEncoder witnessStoreS witnessY)
    (3 : ZMod 17)).mpr (by rw [witnessTagSet_eq]; simp)
  have eq0 : P 0 = 0 := by
    have := hP j0; rw [saPSITags, hj0] at this
    simpa [vandermondeOKVS, LinearOKVS.decode, Fin.sum_univ_two] using this
  have eq3 : P 0 + 3 * P 1 = 9 := by
    have := hP j3; rw [saPSITags, hj3] at this
    have hsq : (3 : ZMod 17) ^ 2 = 9 := by decide
    simpa [vandermondeOKVS, LinearOKVS.decode, Fin.sum_univ_two, hsq] using this
  have hP1 : P 1 = 3 := by
    rw [eq0, zero_add] at eq3
    have hinv : (3 : ZMod 17) * 6 = 1 := by decide
    calc P 1 = (3 * 6) * P 1 := by rw [hinv, one_mul]
      _ = 6 * (3 * P 1) := by ring
      _ = 6 * 9 := by rw [eq3]
      _ = 3 := by decide
  ext i; fin_cases i <;> assumption

private theorem witness_htag :
    ∀ b, (∀ a, 1 < distLinf (witnessX a) (witnessY b)) →
      ∀ a, (vandermondeOKVS (ZMod 17) 2).row (witnessTags a) ≠
        (vandermondeOKVS (ZMod 17) 2).row
          (witnessEncoder.okvs.decode witnessStoreS (witnessY b)) := by
  intro b hb a hrow
  have hval := congrFun hrow 1
  simp only [vandermondeOKVS, Fin.val_one, pow_one] at hval
  fin_cases b
  · have := hb 0; simp [witnessX, witnessY, distLinf] at this
  · have h1 : witnessEncoder.okvs.decode witnessStoreS (witnessY ⟨1, by omega⟩) = 0 :=
      witnessDecode_Y1
    dsimp only at hval
    rw [h1] at hval
    fin_cases a
    · exact absurd hval (by decide)
    · exact absurd hval (by decide)

/-- **Concrete non-vacuity witness (`d = 2, δ = 1, w = 3, F = ZMod 17`)**: jointly witnesses
1. strict `2δ`-separation of `X = [(0,0), (4,4)]` (`distLinf = 4 > 2`) and ball disjointness,
2. exact fuzzy intersection `fuzzyInter 1 X Y = {(1,1)}` (`(1,1)` matches `(0,0)`, `(2,2)` matches
   neither),
3. zero-overflow spatial hashing (`gridCell 3` injective on `X`) and `cellCoverLinf` cardinality
   `≤ 4 = 2 ^ 2`,
4. sharpness of `2δ`-separation (`exists_overlap_of_dist_eq_two_mul`),
5. non-vacuous `sa-PSI` execution over `ZMod 17` with false-positive bound `≤ 4 / 17 < 1` and
   semi-honest sender simulation distance `≤ 4 / 17 < 1`. -/
theorem witness_grs22_d2_delta1_F17 :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let X : Fin 2 → Fin 2 → ℤ := ![ ![(0 : ℤ), 0], ![4, 4] ]
    let Y : Fin 2 → Fin 2 → ℤ := ![ ![(1 : ℤ), 1], ![2, 2] ]
    IsSeparated 1 X ∧
      Pairwise (fun i j ↦ Disjoint (ballLinf 1 (X i)) (ballLinf 1 (X j))) ∧
      fuzzyInter 1 X Y = { ![(1 : ℤ), 1] } ∧
      Function.Injective (fun i ↦ gridCell 3 (X i)) ∧
      (cellCoverLinf 1 (Y 0)).card ≤ 4 ∧
      (cellCoverLinf 1 (Y 1)).card ≤ 4 ∧
      (∃ x y z : Fin 2 → ℤ, distLinf x y = 2 ∧ z ∈ ballLinf 1 x ∧ z ∈ ballLinf 1 y) ∧
      ∃ (mS : ℕ) (E : StructureAwareEncoder (Fin 2 → ℤ) (ZMod 17) mS 2 (fun i ↦ ballLinf 1 (X i)))
        (P_S : Fin mS → ZMod 17) (v : Fin 2 → ZMod 17)
        (R : Matrix (Fin 2) (Fin (saPSITagSet E P_S Y).card) (ZMod 17)),
        P_S ∈ (E.encodeConst v).support ∧
        ((saPSIExecDist (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
            (saPSITags E P_S Y) R 2).toOuterMeasure
          {p | saPSIOutput (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
            E P_S v p.2 p.1 Y ≠ fuzzyInter 1 X Y}).toReal ≤ 4 / 17 ∧
        dist ((voleBatchRealViewDist (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
              v (saPSITags E P_S Y) R).map fun view ↦
            let (_, shares, msgs) := view
            (view, fun b : Fin 2 ↦
              decide (Y b ∈ saPSIOutputOfMsg (vandermondeOKVS (ZMod 17) 2)
                E P_S (fun a ↦ (shares a).2) msgs Y)))
          ((voleBatchSimViewDist (vandermondeOKVS (ZMod 17) 2) (fun k ↦ k ^ 2)
              (saPSITags E P_S Y) R (matchOption (saPSITags E P_S Y) ∘ v)).map
            fun view ↦ (view, fun b : Fin 2 ↦ decide (Y b ∈ fuzzyInter 1 X Y))) ≤ 4 / 17 ∧
        (4 : ℝ) / 17 < 1 := by
  have hcard : (saPSITagSet witnessEncoder witnessStoreS witnessY).card = 2 := by
    rw [witnessTagSet_eq]; exact Finset.card_pair (by decide)
  obtain ⟨R, hR⟩ := vandermonde_exists_rightInv_of_card_eq hcard
  obtain ⟨x, y, z, hxy, hzx, hzy, -⟩ := exists_overlap_of_dist_eq_two_mul (d := 2) (by omega) 1
  have hsep : ∀ P ∈ (encodeDist ((vandermondeOKVS (ZMod 17) 2).rowMatrix
        (saPSITags witnessEncoder witnessStoreS witnessY)) R
        ((fun k : ZMod 17 ↦ k ^ 2) ∘ saPSITags witnessEncoder witnessStoreS witnessY)).support,
      ∀ a, witnessTags a ∉ Finset.univ.image (saPSITags witnessEncoder witnessStoreS witnessY) →
        (vandermondeOKVS (ZMod 17) 2).decode P (witnessTags a) ≠ (witnessTags a) ^ 2 := by
    intro P hP a hnot
    rw [witnessStoreY_eq P (encodeDist_correct (vandermondeOKVS (ZMod 17) 2) _ hR _ P hP)]
    fin_cases a
    · exfalso; apply hnot; rw [saPSITags, image_finsetKeys, witnessTagSet_eq]; simp [witnessTags]
    · decide
  have hfp := saPSI_falsePositive_le witnessX_separated (vandermondeOKVS (ZMod 17) 2)
    (fun k ↦ k ^ 2) witnessEncoder witnessStoreS_mem_support witnessY hR witness_htag
  have hsim := saPSI_sender_sim_le witnessX_separated (vandermondeOKVS (ZMod 17) 2)
    (fun k ↦ k ^ 2) witnessEncoder witnessStoreS_mem_support witnessY hR hsep witness_htag
  have h417 : ((2 : ℕ) * (2 : ℕ) : ℝ) / Fintype.card (ZMod 17) = 4 / 17 := by
    rw [ZMod.card]; norm_num
  exact ⟨witnessX_separated, disjoint_balls_of_separated witnessX_separated, witnessFuzzyInter_eq,
    gridCell_injective_of_separated witnessX_separated, card_cellCoverLinf_le 1 (witnessY 0),
    card_cellCoverLinf_le 1 (witnessY 1), ⟨x, y, z, hxy, hzx, hzy⟩,
    ⟨witnessBox.card, witnessEncoder, witnessStoreS, witnessTags, R, witnessStoreS_mem_support,
      h417 ▸ hfp, h417 ▸ hsim, by norm_num⟩⟩



end CslibFrontierTests.Crypto.StructureAwarePSI
