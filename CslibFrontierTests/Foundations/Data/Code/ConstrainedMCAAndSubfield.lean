/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP
import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.SubfieldObstruction
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Tests: Linearly Constrained Curve MCA and Subfield Obstruction Density

Exercises:
1. `Cslib.Code.LinearCodeIOPP.constrained_mca_curve_linear` on a concrete `[9, 2, 8]_{11}`
   Reed-Solomon code (`r = 1`, `e = 4`, `(1 - 4/9)^3 > 1 - 8/9`) with linear evaluation constraint
   `Φ c = c 0`, demonstrating true mutual correlated agreement when a valid constrained correlated
   tuple `v = ![0, 0]` exists alongside an unexplained close codeword `c₁(i) = i` at `β = 0`, plus
   a failing-constraint negative control (`c_bad = 1`).
2. `Cslib.Code.Capacity.subfieldRS_units_density_gt_const` and
   `Cslib.Code.Capacity.smallChar_multiplicity_density_gt_const` at `p = 2, d = 2, m = 5, a = 1`,
   showing strictly positive density and `0 < Nat.card S`, contrasted with the `m = 5, d = 3`
   vacuous additive-bound regime where `gaussianBinom 2 5 3 = 155 < 1023 = (2 ^ 5) ^ 2 - 1`.
-/

namespace CslibFrontierTests.Foundations.Data.Code.ConstrainedMCAAndSubfield

open Cslib.Code Cslib.Code.LinearCodeIOPP Cslib.Code.Capacity Finset Polynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### 1. Linearly constrained curve MCA positive witness and negative control -/

private def pts9 : Fin 9 → ZMod 11 := fun i => (i.val : ZMod 11)

private theorem pts9_inj : Function.Injective pts9 := by decide

private def phi0 : (Fin 9 → ZMod 11) →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.proj (0 : Fin 9)

private def uMca : Fin 2 → Fin 9 → ZMod 11 :=
  ![![0, 1, 2, 3, 4, 0, 0, 0, 0], ![0, 1, 1, 1, 1, 0, 0, 0, 0]]

private def c1Mca : Fin 9 → ZMod 11 := fun i => pts9 i

private theorem c1Mca_mem_rs : c1Mca ∈ reedSolomon pts9 2 := by
  have h := eval_mem_reedSolomon pts9 (p := (X : (ZMod 11)[X])) (k := 2)
    (degree_X.trans_lt (by decide))
  change (fun i => pts9 i) ∈ reedSolomon pts9 2
  simpa only [eval_X] using h

private theorem c1Mca_unexplained :
    ∀ v : Fin 2 → Fin 9 → ZMod 11,
      IsCorrAgree (reedSolomon pts9 2) 4 uMca v → (∀ j, phi0 (v j) = 0) →
        c1Mca ≠ curveEval v 0 := by
  intro v hv _ hce
  have hv0 : v 0 = c1Mca := funext fun i => by
    simpa [curveEval, Fin.sum_univ_two] using congrFun hce.symm i
  have hdis_sub : ({5, 6, 7, 8} : Finset (Fin 9)) ⊆
      univ.filter (fun i : Fin 9 => ∃ j : Fin 2, uMca j i ≠ v j i) := by
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, ⟨0, ?_⟩⟩
    rw [hv0]
    revert hi
    fin_cases i <;> decide
  have hcard4 : ({5, 6, 7, 8} : Finset (Fin 9)).card = 4 := by decide
  have hv2 : (univ.filter fun i : Fin 9 => ∃ j : Fin 2, uMca j i ≠ v j i).card ≤ 4 := by
    convert hv.2
  have hdis_eq : univ.filter (fun i : Fin 9 => ∃ j : Fin 2, uMca j i ≠ v j i) =
      ({5, 6, 7, 8} : Finset (Fin 9)) :=
    (Finset.eq_of_subset_of_card_le hdis_sub (hv2.trans hcard4.symm.le)).symm
  have hag : ∀ i ∈ ({0, 1, 2} : Finset (Fin 9)), uMca 1 i = v 1 i := by
    intro i hi
    by_contra hne
    have hmem : i ∈ ({5, 6, 7, 8} : Finset (Fin 9)) :=
      hdis_eq ▸ mem_filter.2 ⟨mem_univ _, ⟨1, hne⟩⟩
    revert hi hmem
    fin_cases i <;> decide
  obtain ⟨P, hPdeg, hPeq⟩ := mem_reedSolomon.1 (hv.1 1)
  have hP0 : P.eval (0 : ZMod 11) = 0 := by
    have := hag 0 (by decide)
    simpa [uMca, pts9] using (congrFun hPeq 0).trans this.symm
  have hP1 : P.eval (1 : ZMod 11) = 1 := by
    have := hag 1 (by decide)
    simpa [uMca, pts9] using (congrFun hPeq 1).trans this.symm
  have hP2 : P.eval (2 : ZMod 11) = 1 := by
    have := hag 2 (by decide)
    simpa [uMca, pts9] using (congrFun hPeq 2).trans this.symm
  have hP_lin : P = C (P.coeff 0) + C (P.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
      simp [coeff_eq_zero_of_degree_lt (hPdeg.trans_le (by exact_mod_cast (by omega : 2 ≤ k + 2)))]
  rw [hP_lin] at hP0 hP1 hP2
  have hc0 : P.coeff 0 = 0 := by simpa using hP0
  have hc1 : P.coeff 1 = 1 := by simpa [hc0] using hP1
  have h2eq : (2 : ZMod 11) = 1 := by simpa [hc0, hc1] using hP2
  exact absurd h2eq (by decide)

/-- True MCA positive witness: `v = ![0, 0]` is a valid constrained correlated tuple (`hno` fails),
yet `c1Mca` is a second close constrained codeword unexplained at `β = 0`, and
`constrained_mca_curve_linear` bounds `{0}` directly. -/
example :
    (∃ v : Fin 2 → Fin 9 → ZMod 11,
      IsCorrAgree (reedSolomon pts9 2) 4 uMca v ∧ ∀ j, phi0 (v j) = 0) ∧
    ((({0} : Finset (ZMod 11)).card : ℝ) ≤
      curveMcaBound (Fintype.card (Fin 9)) 8 1 1 (Fintype.card (Fin 9) - 4) +
        (1 : ℝ) * johnsonListBound (Fintype.card (Fin 9)) 8 4) := by
  have hcorr0 : IsCorrAgree (reedSolomon pts9 2) 4 uMca ![0, 0] := by
    refine ⟨fun j => by fin_cases j <;> exact Submodule.zero_mem _, ?_⟩
    have hcard : (univ.filter fun i : Fin 9 =>
        ∃ j : Fin 2, uMca j i ≠ (![0, 0] : Fin 2 → Fin 9 → ZMod 11) j i).card ≤ 4 := by
      decide
    convert hcard
  refine ⟨⟨![0, 0], hcorr0, fun j => by fin_cases j <;> rfl⟩, ?_⟩
  have hmin : ((8 : ℕ) : ℕ∞) ≤ minDist (reedSolomon pts9 2 : Set (Fin 9 → ZMod 11)) := by
    rw [minDist_reedSolomon pts9_inj (by decide) (by decide)]
    decide
  have hη : 0 < (1 - (4 : ℝ) / Fintype.card (Fin 9)) ^ (1 + 2) -
      (1 - (8 : ℝ) / Fintype.card (Fin 9)) := by
    rw [Fintype.card_fin]
    norm_num
  have hbound := constrained_mca_curve_linear (F := ZMod 11) (ι := Fin 9) (V := ZMod 11)
    (C := reedSolomon pts9 2) (d := 8) (e := 4) (r := 1)
    (by decide) (by decide) (by decide) le_rfl (by decide) hmin hη phi0 uMca (fun _ => 0) {0}
    (fun β hβ => by
      have hβ0 : β = 0 := Finset.mem_singleton.1 hβ
      subst hβ0
      refine ⟨c1Mca, c1Mca_mem_rs, ?_, by simp [phi0, c1Mca, pts9], c1Mca_unexplained⟩
      have hdist : hammingDist (curveEval uMca 0) c1Mca = 4 := by
        have heval : curveEval uMca 0 = uMca 0 := funext fun i => by
          simp [curveEval, Fin.sum_univ_two]
        rw [heval]
        decide
      omega)
  simpa only [Nat.cast_one] using hbound

/-- Failing-constraint negative control: `c_bad = 1` is an exact codeword of `reedSolomon pts9 2`
at distance `0` from `u_fail = ![1, 0]`, yet violates `phi0 c_bad = 0`, and no codeword satisfying
`phi0 c = 0` lies within distance `4` of `1`. -/
example :
    let cBad : Fin 9 → ZMod 11 := fun _ => 1
    cBad ∈ reedSolomon pts9 2 ∧
    phi0 cBad ≠ 0 ∧
    ∀ c ∈ reedSolomon pts9 2, phi0 c = 0 → 4 < hammingDist cBad c := by
  intro cBad
  have hmem : cBad ∈ reedSolomon pts9 2 := by
    have h := eval_mem_reedSolomon pts9 (p := (1 : (ZMod 11)[X])) (k := 2)
      (degree_one.trans_lt (by decide))
    simpa only [eval_one] using h
  refine ⟨hmem, by decide, fun c hc hphi => ?_⟩
  obtain ⟨P, hPdeg, rfl⟩ := mem_reedSolomon.1 hc
  have hP0 : P.eval (0 : ZMod 11) = 0 := by simpa [phi0, pts9] using hphi
  have hdiff_ne : P - 1 ≠ 0 := fun h0 => by
    have h1 := congrArg (eval (0 : ZMod 11)) h0
    simp [hP0] at h1
  have hdeg_le : (P - 1).natDegree ≤ 1 := by
    have hlt : (P - 1).degree < (2 : ℕ) :=
      (degree_sub_le P 1).trans_lt (max_lt hPdeg (degree_one.trans_lt (by decide)))
    exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hdiff_ne).2 hlt)
  have hagree_le : (univ.filter fun i : Fin 9 => P.eval (pts9 i) = 1).card ≤ 1 :=
    (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hdiff_ne pts9_inj.injOn fun i hi => by
      simp [(mem_filter.1 hi).2]).trans hdeg_le
  have hsum := card_filter_eq_add_hammingDist cBad (fun i => P.eval (pts9 i))
  have hfilt : (univ.filter fun i : Fin 9 => cBad i = P.eval (pts9 i)) =
      univ.filter fun i : Fin 9 => P.eval (pts9 i) = 1 := by
    ext i
    simp [cBad, eq_comm]
  rw [hfilt, Fintype.card_fin] at hsum
  omega

/-! ### 2. Positive-density corollaries and vacuous-regime contrast for `SubfieldObstruction` -/

private theorem nat_card_pos_of_pos_lt_div {α : Type*} [Fintype α] [Nonempty α] {p : α → Prop}
    {B : ℝ} (hB : 0 < B)
    (h : B < (Nat.card {x : α // p x} : ℝ) / (Fintype.card α : ℝ)) :
    0 < Nat.card {x : α // p x} := by
  have hpos : (0 : ℝ) < (Nat.card {x : α // p x} : ℝ) / (Fintype.card α : ℝ) := hB.trans h
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  exact Nat.cast_pos.1 (by rwa [lt_div_iff₀ hcard, zero_mul] at hpos)

/-- Concrete positive-density witness for both `subfieldRS_units_density_gt_const` and
`smallChar_multiplicity_density_gt_const` at `p = 2, d = 2, m = 5, a = 1` (`d ^ 2 + 1 = 5 ≤ m`,
`d + a + 1 = 4 ≤ m`), proving strictly positive density `> 1 / 32` and `0 < Nat.card S` for both
constructions. -/
example :
    ∃ (Fq FQ : Type) (_ : Field Fq) (_ : Field FQ) (_ : Fintype Fq) (_ : Fintype FQ)
      (_ : DecidableEq Fq) (_ : DecidableEq FQ) (_ : CharP Fq 2) (_ : CharP FQ 2)
      (_ : Algebra Fq FQ) (ω : FQ),
      let u₀p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (5 - 1 - j.val))
      let u₁p : FQ[X] := ∑ j : Fin 2, C (ω ^ j.val) * X ^ (2 ^ (5 - 2 - j.val))
      let αu : Fqˣ → FQ := fun x => algebraMap Fq FQ (x : Fq)
      let D : Finset FQ := univ.image (algebraMap Fq FQ)
      let u₀m : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₀p.eval (x.val ^ 2) else 0
      let u₁m : D → Fin 2 → FQ := fun x j => if j.val = 0 then u₁p.eval (x.val ^ 2) else 0
      0 < Nat.card {z : FQ // ∃ v ∈ reedSolomon αu 4,
        hammingDist (fun x => (u₀p + C z * u₁p).eval (αu x)) v ≤ 24} ∧
      0 < Nat.card {z : FQ // ∃ v ∈ multiplicityCode D 8 2,
        hammingDist (fun x j => u₀m x j + z * u₁m x j) v ≤ 24} := by
  classical
  obtain ⟨Fq, FQ, _, _, _, _, _, _, _, ω, b, hq, _, hb⟩ :=
    exists_finiteField_powerBasis 2 5 2 (by decide) (by decide)
  let _ : DecidableEq Fq := Classical.decEq Fq
  let _ : DecidableEq FQ := Classical.decEq FQ
  have hu := subfieldRS_units_density_gt_const (p := 2) (m := 5) (d := 2)
    (Fq := Fq) (FQ := FQ) (by decide) (by decide) hq ω b hb
  have hm := smallChar_multiplicity_density_gt_const (p := 2) (m := 5) (d := 2) (a := 1)
    (Fq := Fq) (FQ := FQ) (by decide) (by decide) (by decide) hq ω b hb
  have hpos : (0 : ℝ) < (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ^ (2 ^ 2 + 1) := by norm_num
  exact ⟨Fq, FQ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ω,
    nat_card_pos_of_pos_lt_div hpos hu,
    nat_card_pos_of_pos_lt_div hpos hm⟩

/-- Contrast with the vacuous additive-bound regime `p = 2, d = 3, m = 5, a = 1`: both
`d + 2 ≤ m` and `d + a + 1 ≤ m` hold, yet `m < d ^ 2 + 1` and
`gaussianBinom 2 5 3 = 155 < 1023 = (2 ^ 5) ^ (3 - 1) - 1`, so the additive inequality alone is
satisfied even when `Nat.card S = 0`. -/
example :
    3 + 2 ≤ 5 ∧ 3 + 1 + 1 ≤ 5 ∧ ¬ (3 ^ 2 + 1 ≤ 5) ∧
    gaussianBinom 2 5 3 < (2 ^ 5) ^ (3 - 1) - 1 ∧
    gaussianBinom 2 5 3 ≤ 0 + ((2 ^ 5) ^ (3 - 1) - 1) := by
  decide

end CslibFrontierTests.Foundations.Data.Code.ConstrainedMCAAndSubfield
