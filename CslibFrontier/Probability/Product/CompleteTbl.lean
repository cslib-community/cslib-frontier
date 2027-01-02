/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Resample

/-!
# Partial-Table Completion for Product Distributions

Completes a partial table `m : alpha -> Option CV` into a distribution over total tables
`alpha -> CV` by retaining populated entries and sampling missing entries uniformly at random.

## Main results

* `Cslib.Probability.PMF.completeTbl`: partial-table completion via `Probability.PMF.pi`.
* `Cslib.Probability.PMF.completeTbl_eq_pi`: explicit `Option`-match product form.
* `Cslib.Probability.PMF.completeTbl_none`: empty table completes to `PMF.uniformOfFintype`.
* `Cslib.Probability.PMF.completeTbl_support_of_some`: support agrees with populated entries.
* `Cslib.Probability.PMF.support_of_support_update`: updating a missing entry preserves support.
* `Cslib.Probability.PMF.completeTbl_bind_update_none`: lazy sampling matches eager completion.
-/

public section

namespace Cslib.Probability.PMF

variable {α CV : Type} [Fintype CV] [Nonempty CV]

private noncomputable def optDraw : Option CV → PMF CV
  | some v => PMF.pure v
  | none => PMF.uniformOfFintype CV

/-- Complete a partial table `m : alpha -> Option CV` by drawing missing entries uniformly. -/
noncomputable def completeTbl [Fintype α] (m : α → Option CV) : PMF (α → CV) :=
  pi fun x => optDraw (m x)

/-- Explicit product-distribution form of `completeTbl`. -/
theorem completeTbl_eq_pi [Fintype α] (m : α → Option CV) :
    completeTbl m = pi fun x =>
      match m x with
      | some v => PMF.pure v
      | none => PMF.uniformOfFintype CV := by
  unfold completeTbl
  congr 1

/-- Completing the empty table gives the uniform distribution on total tables. -/
theorem completeTbl_none [Fintype α] [DecidableEq α] :
    completeTbl (CV := CV) (fun _ : α => none) = PMF.uniformOfFintype (α → CV) :=
  pi_uniformOfFintype

/-- Support tables of `completeTbl m` agree with every populated entry of `m`. -/
theorem completeTbl_support_of_some [Fintype α] (m : α → Option CV) (x : α) (v : CV)
    (hm : m x = some v) {H : α → CV} (hH : H ∈ (completeTbl m).support) : H x = v := by
  simp only [completeTbl, PMF.mem_support_iff, pi_apply,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hH
  simpa [hm, optDraw, PMF.pure_apply] using hH x

/-- A support table of `completeTbl (Function.update m q (some v))` lies in the support of
`completeTbl m` and maps `q` to `v`. -/
theorem support_of_support_update [Fintype α] [DecidableEq α] (m : α → Option CV)
    {q : α} {v : CV} (hq : m q = none) {H : α → CV}
    (hH : H ∈ (completeTbl (Function.update m q (some v))).support) :
    H ∈ (completeTbl m).support ∧ H q = v := by
  refine ⟨?_, completeTbl_support_of_some _ q v (by simp) hH⟩
  simp only [completeTbl, PMF.mem_support_iff, pi_apply,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hH ⊢
  intro x
  by_cases hx : x = q
  · subst hx
    simp [hq, optDraw, PMF.uniformOfFintype_apply]
  · simpa [Function.update_of_ne hx] using hH x

/-- Sampling a missing table entry uniformly and completing matches completing directly. -/
theorem completeTbl_bind_update_none [Fintype α] [DecidableEq α]
    (m : α → Option CV) {x : α} (hx : m x = none) :
    ((PMF.uniformOfFintype CV).bind fun v => completeTbl (Function.update m x (some v))) =
      completeTbl m := by
  have h1 (v : CV) :
      completeTbl (Function.update m x (some v)) =
        pi (Function.update (fun q => optDraw (m q)) x (PMF.pure v)) := by
    unfold completeTbl
    congr 1
    funext q
    by_cases hq : q = x
    · simp [hq, optDraw]
    · simp [hq, optDraw]
  have h2 := bind_pi_function_update
    (fun q => optDraw (m q)) x (PMF.uniformOfFintype CV) PMF.pure
  rw [PMF.bind_pure] at h2
  calc ((PMF.uniformOfFintype CV).bind fun v => completeTbl (Function.update m x (some v)))
      = pi (Function.update (fun q => optDraw (m q)) x (PMF.uniformOfFintype CV)) := by
        rw [← h2]
        refine congrArg (PMF.bind _) (funext fun v => ?_)
        rw [h1 v, pi_update_pure]
        rfl
    _ = completeTbl m :=
        congrArg pi (Function.update_eq_self_iff.mpr (by simp [hx, optDraw]))

end Cslib.Probability.PMF
