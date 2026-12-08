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
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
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
  - `mds42_distributional_witness`: `masseySecretVectorFinset` has `5` elements,
    `linearUniformAccessScheme (masseyMSP mds42 _)` has the threshold access structure, and the
    view of the unauthorized `{0}` has `mutualInfo = 0` with the secret.
* Karchmer–Wigderson AND/OR formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` on `Fin 4`:
  - Over `ZMod 5` (`formulaMSP`): exact row-count sum (`rowDim i = 1`, total `4` rows),
    access-structure characterization `(0 ∈ s ∧ 1 ∈ s) ∨ (2 ∈ s ∧ 3 ∈ s)`, and negative `{0, 2}`.
  - Over `ZMod 2` (`formulaBin` via `posFormulaMSP`): `tailDim = 2`, one row per party, the
    access structure of the formula, and `mutualInfo = 0` on `{0, 2}`.
* Distributional `masseyCodewordDist` boundary and rank-deficient witnesses:
  - Authorized `{0, 2}` distinguishes secrets `0` and `1` under `masseyCodewordDist mds42`.
  - Rank-deficient generator matrix `!![1, 1, 2; 0, 0, 0]` over `ZMod 5` has linearly dependent
    rows yet still satisfies `masseyCodewordDist_eq_uniform` and `joint_masseyShareDist_eq_uniform`
    (with exact joint probability `1 / 5` per codeword).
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

/-! ### Distributional witnesses for `mds42` and for a positive formula over `ZMod 2` -/

/-- Checks for `mds42` over `ZMod 5`: the encoding vectors of each secret number `5`,
`linearUniformAccessScheme (masseyMSP mds42 _)` has the threshold access structure, and the secret
has vanishing mutual information with the view of `{0}`. -/
theorem mds42_distributional_witness (secret : ZMod 5) (secretDist : PMF (ZMod 5)) :
    (masseySecretVectorFinset mds42 secret).card = 5 ∧
    (linearUniformAccessScheme (masseyMSP mds42 mds42_target_ne_zero)).access =
      AccessStructure.threshold (Fin 3) 2 ∧
    mutualInfo
        (jointSecretView (uniformOfFintype (LinearKey (masseyMSP mds42 mds42_target_ne_zero)))
          (linearUniformAccessScheme (masseyMSP mds42 mds42_target_ne_zero)).share
          {0} secretDist) =
      0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_masseySecretVectorFinset mds42 mds42_target_ne_zero secret, ZMod.card, pow_one]
  · rw [linearUniformAccessScheme_access, masseyMSP_accessStructure,
      mds42_accessStructure_eq_threshold]
  · refine (linearUniformAccessScheme
      (masseyMSP mds42 mds42_target_ne_zero)).mutualInfo_view_eq_zero rfl ?_ secretDist
    rw [linearUniformAccessScheme_access, masseyMSP_accessStructure]
    exact mds42_not_authorized_singleton 0

/-- Positive Boolean formula `(P0 ∧ P1) ∨ (P2 ∧ P3)` compiled over `ZMod 2`, where threshold
polynomial interpolation fails (`2 ≤ maxFanin`). -/
@[expose] def formulaBin : PosFormula 4 :=
  ((PosFormula.var 0).and (.var 1)).or ((PosFormula.var 2).and (.var 3))

/-- Checks for the span program of `formulaBin` over `ZMod 2`: `tailDim = 2`, one row per party,
the access structure of the formula, and vanishing mutual information on `{0, 2}`. -/
theorem formulaBin_msp_distributional (secretDist : PMF (ZMod 2)) :
    (posFormulaMSP (ZMod 2) formulaBin).tailDim = 2 ∧
    (∀ p : Fin 4, (posFormulaMSP (ZMod 2) formulaBin).rowDim p = 1) ∧
    (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).access =
      formulaBin.accessStructure ∧
    mutualInfo
        (jointSecretView (uniformOfFintype (LinearKey (posFormulaMSP (ZMod 2) formulaBin)))
          (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).share
          {0, 2} secretDist) =
      0 := by
  refine ⟨by rw [posFormulaMSP_tailDim]; rfl, ?_, ?_, ?_⟩
  · intro p
    rw [posFormulaMSP_rowDim]
    fin_cases p <;> rfl
  · rw [linearUniformAccessScheme_access, posFormulaMSP_accessStructure]
  · refine (linearUniformAccessScheme (posFormulaMSP (ZMod 2) formulaBin)).mutualInfo_view_eq_zero
      rfl ?_ secretDist
    rw [linearUniformAccessScheme_access, posFormulaMSP_accessStructure,
      PosFormula.authorized_accessStructure_iff]
    decide

/-! ### Private `masseyCodewordDist` boundary and rank-deficient witnesses -/

section RankDeficientAndBoundary

open scoped ENNReal
open Cslib.Probability.PMF

private theorem mds42_masseyCodewordDist_02_ne :
    (masseyCodewordDist mds42 mds42_target_ne_zero 0).map (fun sh => (sh 0, sh 2)) ≠
      (masseyCodewordDist mds42 mds42_target_ne_zero 1).map (fun sh => (sh 0, sh 2)) := by
  intro h
  let comb : ZMod 5 × ZMod 5 → ZMod 5 := fun p => 4 * p.1 + 2 * p.2
  have hmap := congrArg (PMF.map comb) h
  have heval (m : ZMod 5) :
      ((masseyCodewordDist mds42 mds42_target_ne_zero m).map (fun sh => (sh 0, sh 2))).map comb =
        PMF.pure m := by
    let _ := (masseySecretVectorFinset_nonempty mds42 mds42_target_ne_zero m).coe_sort
    rw [masseyCodewordDist, ← uniformOfFintype_finset_map_val, PMF.map_comp, PMF.map_comp,
      PMF.map_comp]
    have hconst : (((comb ∘ (fun sh : Fin 3 → ZMod 5 => (sh 0, sh 2))) ∘
        (fun (u : Fin 2 → ZMod 5) (i : Fin 3) => (u ᵥ* mds42) i.succ)) ∘ Subtype.val :
          masseySecretVectorFinset mds42 m → ZMod 5) = Function.const _ m := by
      funext ⟨u, hu⟩
      have hu0 : (u ᵥ* mds42) 0 = m := (mem_masseySecretVectorFinset mds42 u m).mp hu
      dsimp only [Function.comp_def, comb]
      have hrec := mds42_codeword_reconstruct_02 u
      rw [hu0] at hrec
      exact hrec
    rw [hconst, PMF.map_const]
  rw [heval 0, heval 1] at hmap
  have h01 := congrArg (fun p : PMF (ZMod 5) => p 0) hmap
  simp [PMF.pure_apply] at h01

private def rankDefG : Matrix (Fin 2) (Fin 3) (ZMod 5) :=
  !![1, 1, 2; 0, 0, 0]

private theorem rankDefG_target_ne_zero : masseyTargetCol rankDefG ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  revert h0
  decide

private theorem rankDefG_not_linearIndependent : ¬ LinearIndependent (ZMod 5) rankDefG := by
  intro hlin
  have hsum : ∑ r : Fin 2, (![0, 1] : Fin 2 → ZMod 5) r • rankDefG r = 0 := by
    ext j
    fin_cases j <;> decide
  have hzero := linearIndependent_iff'.mp hlin Finset.univ ![0, 1] hsum 1 (Finset.mem_univ 1)
  revert hzero
  decide

private theorem rankDefG_codeword_eq (u : Fin 2 → ZMod 5) (hu0 : (u ᵥ* rankDefG) 0 = 2) :
    u ᵥ* rankDefG = ![2, 2, 4] := by
  have hu : u 0 = 2 := by simpa [rankDefG, Matrix.vecMul, dotProduct] using hu0
  have h0 : (u ᵥ* rankDefG) 0 = 2 := hu0
  have h1 : (u ᵥ* rankDefG) 1 = 2 := by
    simpa [rankDefG, Matrix.vecMul, dotProduct] using hu0
  have h2 : (u ᵥ* rankDefG) 2 = 4 := by
    have hmul : (u ᵥ* rankDefG) 2 = u 0 * 2 := by
      simp [rankDefG, Matrix.vecMul, dotProduct]
    rw [hmul, hu]
    decide
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private theorem rankDefG_codeword_dist_and_joint :
    ¬ LinearIndependent (ZMod 5) rankDefG ∧
    (let inst : Nonempty (MasseyCodewordFiber rankDefG 2) :=
      nonempty_masseyCodewordFiber rankDefG rankDefG_target_ne_zero 2
    (masseyCodewordDist rankDefG rankDefG_target_ne_zero 2).map (Fin.cons 2) =
      (@uniformOfFintype (MasseyCodewordFiber rankDefG 2) _ inst).map Subtype.val) ∧
    (masseyCodewordDist rankDefG rankDefG_target_ne_zero 2).map (Fin.cons 2) ![2, 2, 4] = 1 ∧
    ((uniformOfFintype (ZMod 5)).bind fun secret =>
        (masseyCodewordDist rankDefG rankDefG_target_ne_zero secret).map fun sh => (secret, sh))
      (2, ![2, 4]) = (1 : ℝ≥0∞) / 5 := by
  let _ : Nonempty (MasseyCodewordFiber rankDefG 2) :=
    nonempty_masseyCodewordFiber rankDefG rankDefG_target_ne_zero 2
  have hunif := masseyCodewordDist_eq_uniform rankDefG rankDefG_target_ne_zero 2
  have hsub : Subsingleton (MasseyCodewordFiber rankDefG 2) := ⟨fun a b => by
    obtain ⟨ua, hua⟩ := a.property.1
    obtain ⟨ub, hub⟩ := b.property.1
    apply Subtype.ext
    rw [← hua, ← hub,
      rankDefG_codeword_eq ua (hua.symm ▸ a.property.2),
      rankDefG_codeword_eq ub (hub.symm ▸ b.property.2)]⟩
  let cw : MasseyCodewordFiber rankDefG 2 := ⟨![2, 2, 4], ⟨![2, 0], by decide⟩, by decide⟩
  let _ : Unique (MasseyCodewordFiber rankDefG 2) := uniqueOfSubsingleton cw
  have hcw : ((masseyCodewordDist rankDefG rankDefG_target_ne_zero 2).map (Fin.cons 2))
      ![2, 2, 4] = 1 := by
    rw [hunif]
    change ((uniformOfFintype (MasseyCodewordFiber rankDefG 2)).map Subtype.val) cw.val = 1
    rw [map_apply_of_injective _ Subtype.val_injective, uniformOfFintype_apply,
      Fintype.card_unique]
    simp
  have hsh : masseyCodewordDist rankDefG rankDefG_target_ne_zero 2 ![2, 4] = 1 := by
    have hinj : Function.Injective
        (Fin.cons (n := 2) (α := fun _ => ZMod 5) (2 : ZMod 5)) := by
      intro x y h
      ext i
      exact congrFun h i.succ
    have hcons : Fin.cons (2 : ZMod 5) ![2, 4] = ![2, 2, 4] := by
      ext j
      fin_cases j <;> rfl
    rw [← map_apply_of_injective (masseyCodewordDist rankDefG rankDefG_target_ne_zero 2) hinj
      ![2, 4], hcons]
    exact hcw
  have hjoint : ((uniformOfFintype (ZMod 5)).bind fun secret =>
        (masseyCodewordDist rankDefG rankDefG_target_ne_zero secret).map fun sh => (secret, sh))
      (2, ![2, 4]) = (1 : ℝ≥0∞) / 5 := by
    rw [bind_map_prodMk_apply, uniformOfFintype_apply, ZMod.card, hsh, mul_one, one_div]
    simp
  exact ⟨rankDefG_not_linearIndependent, hunif, hcw, hjoint⟩

private theorem rankDefG_joint_matches_uniform :
    ((uniformOfFintype (ZMod 5)).bind fun secret =>
        (masseyCodewordDist rankDefG rankDefG_target_ne_zero secret).map fun sh => (secret, sh)) =
      (uniformOfFintype (Fin 2 → ZMod 5)).map fun u =>
        ((u ᵥ* rankDefG) 0, fun i : Fin 2 => (u ᵥ* rankDefG) i.succ) :=
  joint_masseyShareDist_eq_uniform rankDefG rankDefG_target_ne_zero

end RankDeficientAndBoundary

end CslibFrontierTests.Crypto.Massey
