/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.Massey
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Massey Linear-Code Secret Sharing and MSP Composition: Concrete Witnesses

Concrete checked instances and negative witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.Massey` and
`CslibFrontier.Computability.Circuit.SpanProgram.Composition`:

* `[4, 2]` MDS code over `ZMod 5` (`mds42 = !![1, 1, 1, 1; 0, 1, 2, 3]`):
  - Non-degeneracy witness `masseyTargetCol mds42 ≠ 0` and codeword reconstruction on `{0, 2}`.
  - Normalized dual codewords (`IsMasseyDualCodeword`: `![1, 3, 1, 0]`, `![1, 1, 0, 3]`,
    `![1, 0, 2, 2]`), singleton non-authorization, and exact equivalence
    `masseyAccessStructure mds42 = AccessStructure.threshold (Fin 3) 2`.
  - Distributional properties (`mds42_distributional_witness`): `MasseyNullKey` /
    `masseySecretVectorFinset` cardinality `5`, `PerfectlyPrivate`, `mutualInfo = 0` on
    unauthorized `{0}`, and `PMF` share/view equivalence with `masseyMSP` and `masseyCodewordDist`.
* Karchmer–Wigderson AND/OR formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` on `Fin 4`:
  - Over `ZMod 5` (`formulaMSP`): exact row-count sum (`rowDim i = 1`, total `4` rows),
    access-structure characterization `(0 ∈ s ∧ 1 ∈ s) ∨ (2 ∈ s ∧ 3 ∈ s)`, and negative `{0, 2}`.
  - Over `ZMod 2` (`formulaBin` via `posFormulaMSP`): `tailDim = 2`, total `4` rows,
    `PerfectlyPrivate`, `mutualInfo = 0` on `{0, 2}`, compositional `or`/`and` share/view-splitting
    laws, and exact `PMF` equivalence with `BenalohLeichter.uniformScheme`.
-/

public section

open scoped Matrix

namespace CslibFrontierTests.Crypto.Massey

open Finset
open Cslib.Circuits
open Cslib.Circuits.Boolean (PosFormula)
open Cslib.Circuits.MonotoneSpanProgram
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF (mutualInfo uniformOfFintype)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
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

/-! ### Native Massey & Karchmer–Wigderson Distributional Witnesses -/

/-- Distributional checks for `mds42` over `ZMod 5`: null-key and secret-vector counts (`5`),
threshold access structure, perfect privacy, vanishing mutual information on `{0}`, and exact `PMF`
share/view equivalence across native `masseyUniformAccessScheme`, `masseyMSP`, and
`masseyCodewordDist`. -/
theorem mds42_distributional_witness (secret : ZMod 5) (secretDist : PMF (ZMod 5)) :
    Fintype.card (MasseyNullKey mds42) = 5 ∧
    (masseySecretVectorFinset mds42 secret).card = 5 ∧
    (masseyUniformAccessScheme mds42 mds42_target_ne_zero).access =
      AccessStructure.threshold (Fin 3) 2 ∧
    (masseyUniformAccessScheme mds42 mds42_target_ne_zero).PerfectlyPrivate ∧
    mutualInfo
        (jointSecretView (uniformOfFintype (MasseyNullKey mds42))
          (masseyUniformAccessScheme mds42 mds42_target_ne_zero).share {0} secretDist) =
      0 ∧
    (masseyUniformAccessScheme mds42 mds42_target_ne_zero).shareDist
        (uniformOfFintype (MasseyNullKey mds42)) secret =
      masseyCodewordDist mds42 mds42_target_ne_zero secret ∧
    ((linearUniformAccessScheme (masseyMSP mds42 mds42_target_ne_zero)).shareDist
        (uniformOfFintype (LinearKey (masseyMSP mds42 mds42_target_ne_zero))) secret).map
        (fun sh i => sh i ⟨0, Nat.zero_lt_one⟩) =
      masseyCodewordDist mds42 mds42_target_ne_zero secret ∧
    ((linearUniformAccessScheme (masseyMSP mds42 mds42_target_ne_zero)).viewDist
        (uniformOfFintype (LinearKey (masseyMSP mds42 mds42_target_ne_zero)))
        {0} secret).map (fun v i => v i ⟨0, Nat.zero_lt_one⟩) =
      (masseyUniformAccessScheme mds42 mds42_target_ne_zero).viewDist
        (uniformOfFintype (MasseyNullKey mds42)) {0} secret := by
  refine ⟨?_, ?_, ?_, AccessScheme.perfectlyPrivate _, ?_, ?_, ?_, ?_⟩
  · rw [card_masseyNullKey mds42 mds42_target_ne_zero, ZMod.card, pow_one]
  · rw [card_masseySecretVectorFinset mds42 mds42_target_ne_zero secret, ZMod.card, pow_one]
  · exact mds42_accessStructure_eq_threshold
  · exact (masseyUniformAccessScheme mds42 mds42_target_ne_zero).mutualInfo_view_eq_zero
      rfl (mds42_not_authorized_singleton 0) secretDist
  · exact shareDist_masseyUniformAccessScheme_eq_masseyCodewordDist mds42 mds42_target_ne_zero
      secret
  · exact shareDist_masseyMSP_eq_masseyCodewordDist mds42 mds42_target_ne_zero secret
  · exact viewDist_masseyMSP_eq_viewDist_masseyUniform mds42 mds42_target_ne_zero {0} secret

/-- Positive Boolean formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` compiled over `ZMod 2`, where threshold
polynomial interpolation fails (`2 ≤ maxFanin`). -/
@[expose] def formulaBin : PosFormula 4 :=
  ((PosFormula.var 0).and (.var 1)).or ((PosFormula.var 2).and (.var 3))

/-- Karchmer–Wigderson compilation and `BenalohLeichter.uniformScheme` distributional equivalence
for `formulaBin` over `ZMod 2`: dimensions (`tailDim = 2`, total `4` rows), access structure,
perfect privacy, vanishing mutual information on `{0, 2}`, and exact `PMF` share equality. -/
theorem formulaBin_msp_distributional (secret : ZMod 2) (secretDist : PMF (ZMod 2)) :
    (posFormulaMSP (ZMod 2) formulaBin).tailDim = 2 ∧
    (∀ p : Fin 4, (posFormulaMSP (ZMod 2) formulaBin).rowDim p = 1) ∧
    ∑ p : Fin 4, (posFormulaMSP (ZMod 2) formulaBin).rowDim p = 4 ∧
    (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).access =
      formulaBin.accessStructure ∧
    (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).PerfectlyPrivate ∧
    mutualInfo
        (jointSecretView (uniformOfFintype (LinearKey (posFormulaMSP (ZMod 2) formulaBin)))
          (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).share
          {0, 2} secretDist) =
      0 ∧
    (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).shareDist
        (uniformOfFintype (LinearKey (posFormulaMSP (ZMod 2) formulaBin))) secret =
      ((BenalohLeichter.uniformScheme formulaBin (ZMod 2)).shareDist
          (uniformOfFintype (BenalohLeichter.Randomness (ZMod 2) formulaBin)) secret).map
        (posFormulaShareEquiv (ZMod 2) formulaBin) := by
  refine ⟨by rw [posFormulaMSP_tailDim]; rfl, ?_, ?_, ?_, AccessScheme.perfectlyPrivate _, ?_, ?_⟩
  · intro p
    rw [posFormulaMSP_rowDim]
    fin_cases p <;> rfl
  · rw [sum_posFormulaMSP_rowDim]
    rfl
  · rw [linearUniformAccessScheme_access, posFormulaMSP_accessStructure]
  · refine (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).mutualInfo_view_eq_zero
      rfl ?_ secretDist
    rw [linearUniformAccessScheme_access, posFormulaMSP_accessStructure,
      PosFormula.authorized_accessStructure_iff]
    decide
  · exact shareDist_linearUniformAccessScheme_posFormula (ZMod 2) formulaBin secret

/-- Explicit `PMF` share- and view-splitting identities for `.or` and `.and` composition over
`ZMod 2`. -/
theorem formulaBin_composition_distributional (secret : ZMod 2) :
    let p0 : MonotoneSpanProgram (ZMod 2) (Fin 4) := posFormulaMSP (ZMod 2) (.var 0)
    let p1 : MonotoneSpanProgram (ZMod 2) (Fin 4) := posFormulaMSP (ZMod 2) (.var 1)
    let pL : MonotoneSpanProgram (ZMod 2) (Fin 4) := p0.and p1
    let pR : MonotoneSpanProgram (ZMod 2) (Fin 4) :=
      (posFormulaMSP (ZMod 2) (.var 2)).and (posFormulaMSP (ZMod 2) (.var 3))
    ((linearUniformAccessScheme (pL.or pR)).shareDist
        (uniformOfFintype (LinearKey (pL.or pR))) secret =
      (((linearUniformAccessScheme pL).shareDist (uniformOfFintype (LinearKey pL)) secret).bind
        fun sh₁ =>
          ((linearUniformAccessScheme pR).shareDist (uniformOfFintype (LinearKey pR)) secret).map
            fun sh₂ =>
              (combineMSPShares pL pR sh₁ sh₂ : (i : Fin 4) → LinearShare (pL.or pR) i))) ∧
    ((linearUniformAccessScheme (pL.or pR)).viewDist
        (uniformOfFintype (LinearKey (pL.or pR))) {0, 2} secret =
      (((linearUniformAccessScheme pL).viewDist
          (uniformOfFintype (LinearKey pL)) {0, 2} secret).bind fun v₁ =>
        ((linearUniformAccessScheme pR).viewDist
            (uniformOfFintype (LinearKey pR)) {0, 2} secret).map
          fun v₂ =>
            (combineMSPView pL pR {0, 2} v₁ v₂ : (i : ({0, 2} : Finset (Fin 4))) →
              LinearShare (pL.or pR) i.val))) ∧
    ((linearUniformAccessScheme (p0.and p1)).shareDist
        (uniformOfFintype (LinearKey (p0.and p1))) secret =
      ((uniformOfFintype (ZMod 2)).bind fun rSplit =>
        ((linearUniformAccessScheme p0).shareDist
            (uniformOfFintype (LinearKey p0)) (secret - rSplit)).bind fun sh₁ =>
          ((linearUniformAccessScheme p1).shareDist
              (uniformOfFintype (LinearKey p1)) rSplit).map
            fun sh₂ =>
              (combineMSPShares p0 p1 sh₁ sh₂ : (i : Fin 4) → LinearShare (p0.and p1) i))) ∧
    ((linearUniformAccessScheme (p0.and p1)).viewDist
        (uniformOfFintype (LinearKey (p0.and p1))) {0, 2} secret =
      ((uniformOfFintype (ZMod 2)).bind fun rSplit =>
        ((linearUniformAccessScheme p0).viewDist
            (uniformOfFintype (LinearKey p0)) {0, 2} (secret - rSplit)).bind fun v₁ =>
          ((linearUniformAccessScheme p1).viewDist
              (uniformOfFintype (LinearKey p1)) {0, 2} rSplit).map
            fun v₂ =>
              (combineMSPView p0 p1 {0, 2} v₁ v₂ : (i : ({0, 2} : Finset (Fin 4))) →
                LinearShare (p0.and p1) i.val))) :=
  ⟨shareDist_linearUniformAccessScheme_or _ _ secret,
    viewDist_linearUniformAccessScheme_or _ _ {0, 2} secret,
    shareDist_linearUniformAccessScheme_and _ _ secret,
    viewDist_linearUniformAccessScheme_and _ _ {0, 2} secret⟩

end CslibFrontierTests.Crypto.Massey
