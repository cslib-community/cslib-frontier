/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.Massey
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Massey Linear-Code Secret Sharing and MSP Composition: Concrete Witnesses

Concrete checked instances and negative witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.Massey` and
`CslibFrontier.Computability.Circuit.SpanProgram.Composition`:

* `[4, 2]` MDS code over `ZMod 5` (`mds42 = !![1, 1, 1, 1; 0, 1, 2, 3]`):
  - Non-degeneracy witness `masseyTargetCol mds42 ≠ 0`, linear independence of rows
    (`mds42_linearIndependent`), and codeword reconstruction on `{0, 2}`.
  - Normalized dual codewords (`IsMasseyDualCodeword`: `![1, 3, 1, 0]`, `![1, 1, 0, 3]`,
    `![1, 0, 2, 2]`), singleton non-authorization, and exact equivalence
    `masseyAccessStructure mds42 = AccessStructure.threshold (Fin 3) 2`.
  - Distributional privacy on unauthorized `{0}` (`mds42_masseyViewDist_singleton_eq`), full-rank
    codeword uniformity (`mds42_masseyCodewordDist_uniform`), and negative/boundary witness showing
    authorized `{0, 2}` distinguishes secrets `0` and `1` (`mds42_masseyViewDist_authorized_ne`).
* Karchmer–Wigderson AND/OR formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` over `ZMod 5` on `Fin 4`
  (`formulaMSP`):
  - Exact row-count sum (`rowDim i = 1`, total `4` rows).
  - Exact access-structure characterization `(0 ∈ s ∧ 1 ∈ s) ∨ (2 ∈ s ∧ 3 ∈ s)` and negative
    witness `{0, 2}` non-acceptance.
-/

public section

open scoped Matrix

namespace CslibFrontierTests.Crypto.Massey

open Finset
open Cslib.Circuits
open Cslib.Circuits.MonotoneSpanProgram
open Cslib.Crypto.Protocols.SecretSharing

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### `[4, 2]` MDS code over `ZMod 5` -/

/-- Generator matrix of a `[4, 2]` MDS code over `ZMod 5`: column `0` is `(1, 0)` and party `i`
(`0, 1, 2`) receives column `(1, i + 1)`. -/
@[expose] def mds42 : Matrix (Fin 2) (Fin 4) (ZMod 5) :=
  !![1, 1, 1, 1; 0, 1, 2, 3]

theorem mds42_target_ne_zero : masseyTargetCol mds42 ≠ 0 := by
  intro h
  have h0 : masseyTargetCol mds42 0 = (0 : Fin 2 → ZMod 5) 0 := congrFun h 0
  revert h0
  decide

private theorem mds42_dual_01 :
    IsMasseyDualCodeword mds42 ![1, 3, 1, 0] ∧
      masseyDualSupport (![1, 3, 1, 0] : Fin 4 → ZMod 5) = {0, 1} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext r
    fin_cases r <;> decide
  · decide
  · decide

private theorem mds42_dual_02 :
    IsMasseyDualCodeword mds42 ![1, 1, 0, 3] ∧
      masseyDualSupport (![1, 1, 0, 3] : Fin 4 → ZMod 5) = {0, 2} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext r
    fin_cases r <;> decide
  · decide
  · decide

private theorem mds42_dual_12 :
    IsMasseyDualCodeword mds42 ![1, 0, 2, 2] ∧
      masseyDualSupport (![1, 0, 2, 2] : Fin 4 → ZMod 5) = {1, 2} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext r
    fin_cases r <;> decide
  · decide
  · decide

theorem mds42_codeword_reconstruct_02 (u : Fin 2 → ZMod 5) :
    (4 : ZMod 5) * (u ᵥ* mds42) 1 + (2 : ZMod 5) * (u ᵥ* mds42) 3 = (u ᵥ* mds42) 0 := by
  have h := massey_codeword_reconstruct mds42 (A := {0, 2})
    (fun i => if i.val = 0 then (4 : ZMod 5) else 2) (by
      ext r
      fin_cases r <;> decide) u
  have hsum :
      ∑ i : ({0, 2} : Finset (Fin 3)),
          (if i.val = 0 then (4 : ZMod 5) else 2) * (u ᵥ* mds42) i.val.succ =
        4 * (u ᵥ* mds42) 1 + 2 * (u ᵥ* mds42) 3 := by
    have huniv :
        (Finset.univ : Finset ({0, 2} : Finset (Fin 3))) =
          {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
    change (Finset.univ.sum fun i : ({0, 2} : Finset (Fin 3)) =>
        (if i.val = 0 then (4 : ZMod 5) else 2) * (u ᵥ* mds42) i.val.succ) = _
    rw [huniv, Finset.sum_pair (by decide)]
    simp
  rwa [hsum] at h

/-- Every singleton coalition is unauthorized in `mds42` (no dual codeword supported on `{p}`). -/
theorem mds42_not_authorized_singleton (p : Fin 3) :
    ¬ (masseyAccessStructure mds42).authorized {p} := by
  rw [massey_authorized_iff_exists_dualCodeword]
  rintro ⟨c, ⟨hc, hc0⟩, hsub⟩
  have h0 : (mds42 *ᵥ c) 0 = 0 := congrFun hc 0
  have h1 : (mds42 *ᵥ c) 1 = 0 := congrFun hc 1
  simp only [mds42, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    hc0] at h0 h1
  fin_cases p
  · have hc1 : c 2 = 0 := by
      by_contra hnz
      have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := hsub (mem_masseyDualSupport.mpr hnz)
      revert this; decide
    have hc2 : c 3 = 0 := by
      by_contra hnz
      have : (2 : Fin 3) ∈ ({0} : Finset (Fin 3)) := hsub (mem_masseyDualSupport.mpr hnz)
      revert this; decide
    rw [hc1, hc2] at h0 h1
    have hc1' : c 1 = 0 := by simpa using h1
    rw [hc1'] at h0
    revert h0; decide
  · have hc0' : c 1 = 0 := by
      by_contra hnz
      have : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := hsub (mem_masseyDualSupport.mpr hnz)
      revert this; decide
    have hc2 : c 3 = 0 := by
      by_contra hnz
      have : (2 : Fin 3) ∈ ({1} : Finset (Fin 3)) := hsub (mem_masseyDualSupport.mpr hnz)
      revert this; decide
    rw [hc0', hc2] at h0 h1
    have : 2 * c 2 = 0 := by simpa using h1
    have hc1' : c 2 = 0 := (mul_eq_zero.mp this).resolve_left (by decide)
    rw [hc1'] at h0
    revert h0; decide
  · have hc0' : c 1 = 0 := by
      by_contra hnz
      have : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hsub (mem_masseyDualSupport.mpr hnz)
      revert this; decide
    have hc1 : c 2 = 0 := by
      by_contra hnz
      have : (1 : Fin 3) ∈ ({2} : Finset (Fin 3)) := hsub (mem_masseyDualSupport.mpr hnz)
      revert this; decide
    rw [hc0', hc1] at h0 h1
    have hc2 : 1 + c 3 = 0 := by simpa using h0
    have hc3 : 3 * c 3 = 0 := by simpa using h1
    have hc3' : c 3 = 0 := (mul_eq_zero.mp hc3).resolve_left (by decide)
    rw [hc3'] at hc2
    revert hc2; decide

/-- `mds42` realizes the `(2, 3)` threshold access structure over `ZMod 5`. -/
theorem mds42_accessStructure_eq_threshold :
    masseyAccessStructure mds42 = AccessStructure.threshold (Fin 3) 2 := by
  ext A
  simp only [AccessStructure.threshold_authorized_iff]
  constructor
  · intro hA
    by_contra hlt
    have hle : A.card ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hA
      exact mds42_not_authorized_singleton 0 ((masseyAccessStructure mds42).mono (by simp) hA)
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      exact mds42_not_authorized_singleton p hA
  · intro hcard
    have hpair :
        ({0, 1} : Finset (Fin 3)) ⊆ A ∨ ({0, 2} : Finset (Fin 3)) ⊆ A ∨
          ({1, 2} : Finset (Fin 3)) ⊆ A := by
      by_contra hnone
      push Not at hnone
      have hsub : A.card ≤ 1 := by
        by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
          by_cases h2 : (2 : Fin 3) ∈ A
        · exact absurd
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩) hnone.left
        · exact absurd
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩) hnone.left
        · exact absurd (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h2⟩)
            hnone.right.left
        · have : A = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
          simp [this]
        · exact absurd (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
            hnone.right.right
        · have : A = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
          simp [this]
        · have : A = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
          simp [this]
        · have : A = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
          simp [this]
      omega
    rcases hpair with h01 | h02 | h12
    · exact (massey_authorized_iff_exists_dualCodeword mds42 A).mpr
        ⟨![1, 3, 1, 0], mds42_dual_01.left, mds42_dual_01.right ▸ h01⟩
    · exact (massey_authorized_iff_exists_dualCodeword mds42 A).mpr
        ⟨![1, 1, 0, 3], mds42_dual_02.left, mds42_dual_02.right ▸ h02⟩
    · exact (massey_authorized_iff_exists_dualCodeword mds42 A).mpr
        ⟨![1, 0, 2, 2], mds42_dual_12.left, mds42_dual_12.right ▸ h12⟩

/-- Rows of `mds42` are linearly independent over `ZMod 5` (full-rank `[4, 2]` generator). -/
theorem mds42_linearIndependent : LinearIndependent (ZMod 5) mds42 := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  have h0 : (∑ r : Fin 2, g r • mds42 r) 0 = 0 := congrFun hg 0
  have h1 : (∑ r : Fin 2, g r • mds42 r) 1 = 0 := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, mds42,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero] at h0 h1
  have hg1 : g 1 = 0 := by simpa [h0] using h1
  fin_cases i
  · exact h0
  · exact hg1

/-- Unauthorized singleton `{0}` has identical `masseyViewDist` for secrets `0` and `3`. -/
theorem mds42_masseyViewDist_singleton_eq :
    masseyViewDist mds42 mds42_target_ne_zero {0} 0 =
      masseyViewDist mds42 mds42_target_ne_zero {0} 3 :=
  masseyViewDist_eq_of_not_authorized mds42 mds42_target_ne_zero
    (mds42_not_authorized_singleton 0) 0 3

/-- Full-rank codeword uniformity for `mds42` on secret `2`. -/
theorem mds42_masseyCodewordDist_uniform :
    let _ : Nonempty (MasseyCodewordFiber mds42 2) :=
      nonempty_masseyCodewordFiber mds42 mds42_target_ne_zero 2
    (masseyShareDist mds42 mds42_target_ne_zero 2).map (Fin.cons (α := fun _ => ZMod 5) 2) =
      (Cslib.Probability.PMF.uniformOfFintype (MasseyCodewordFiber mds42 2)).map Subtype.val :=
  masseyCodewordDist_eq_uniform_of_linearIndependent mds42 mds42_target_ne_zero
    mds42_linearIndependent 2

/-- Boundary witness: authorized coalition `{0, 2}` distinguishes secrets `0` and `1` under
`masseyViewDist` because its explicit linear combiner `4 * sh 0 + 2 * sh 2` recovers the secret
deterministically. -/
theorem mds42_masseyViewDist_authorized_ne :
    masseyViewDist mds42 mds42_target_ne_zero {0, 2} 0 ≠
      masseyViewDist mds42 mds42_target_ne_zero {0, 2} 1 := by
  intro h
  let comb : (({0, 2} : Finset (Fin 3)) → ZMod 5) → ZMod 5 :=
    fun v => 4 * v ⟨0, by decide⟩ + 2 * v ⟨2, by decide⟩
  have hmap := congrArg (PMF.map comb) h
  have heval (m : ZMod 5) :
      (masseyViewDist mds42 mds42_target_ne_zero {0, 2} m).map comb = PMF.pure m := by
    let _ : Nonempty (MasseyMessageFiber mds42 m) :=
      nonempty_masseyMessageFiber mds42 mds42_target_ne_zero m
    rw [masseyViewDist, masseyShareDist, PMF.map_comp, PMF.map_comp]
    have hconst :
        ((comb ∘ fun sh (i : ({0, 2} : Finset (Fin 3))) => sh i.val) ∘
            fun (u : MasseyMessageFiber mds42 m) (i : Fin 3) => (u.val ᵥ* mds42) i.succ) =
          Function.const (MasseyMessageFiber mds42 m) m := by
      funext ⟨u, hu⟩
      simpa [comb, hu] using mds42_codeword_reconstruct_02 u
    rw [hconst, PMF.map_const]
  rw [heval 0, heval 1] at hmap
  have h01 := congrArg (fun p : PMF (ZMod 5) => p 0) hmap
  simp [PMF.pure_apply] at h01

/-! ### Karchmer–Wigderson AND/OR formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` -/

/-- Monotone span program computing `(P0 ∧ P1) ∨ (P2 ∧ P3)` on `Fin 4` over `ZMod 5`. -/
@[expose] def formulaMSP : MonotoneSpanProgram (ZMod 5) (Fin 4) :=
  ((singleton (ZMod 5) 0).and (singleton (ZMod 5) 1)).or
    ((singleton (ZMod 5) 2).and (singleton (ZMod 5) 3))

theorem formulaMSP_rowDim (i : Fin 4) : formulaMSP.rowDim i = 1 := by
  fin_cases i <;> decide

theorem formulaMSP_total_rows : ∑ i : Fin 4, formulaMSP.rowDim i = 4 := by
  simp [formulaMSP_rowDim]

theorem formulaMSP_authorized_iff (s : Finset (Fin 4)) :
    formulaMSP.accessStructure.authorized s ↔ (0 ∈ s ∧ 1 ∈ s) ∨ (2 ∈ s ∧ 3 ∈ s) := by
  simp only [formulaMSP, or_accessStructure, and_accessStructure,
    AccessStructure.union_authorized_iff, AccessStructure.inter_authorized_iff,
    MonotoneSpanProgram.accessStructure_authorized_iff,
    MonotoneSpanProgram.singleton_accepts_iff]

/-- Negative witness: cross-pair `{0, 2}` is unauthorized for `(P0 ∧ P1) ∨ (P2 ∧ P3)`. -/
theorem formulaMSP_not_accepts_02 : ¬ formulaMSP.Accepts {0, 2} := by
  change ¬ formulaMSP.accessStructure.authorized {0, 2}
  rw [formulaMSP_authorized_iff]
  decide

end CslibFrontierTests.Crypto.Massey
