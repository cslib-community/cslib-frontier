/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SiteApproximation
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierExpectation
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint laws for two supplier sites

A joint law represents the rank of a two-supplier list by the probability that
either coordinate exceeds its threshold. This gives both an expectation formula
for the biased maximum and, by recovering both marginals, a distance formula in the
metric completion of the flags.

## Main definitions

* `IsSitePairLaw` records all the two-supplier rank identities.

## Main results

* `IsSitePairLaw.val_eq_integral_max` recovers the value from the upper tails.
* `IsSitePairLaw.dist_siteLimit_sq` identifies squared distance with the second
  moment of the difference.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

open SupplierValue

universe u

variable {K : Type u} [Field K] {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue.{u, 0} K C)

/-- Two full lines in the one-dimensional target of the perfect pairing. -/
abbrev pairLines (K : Type*) [Field K] : Unit ⊕ Unit → Submodule K (Unit → K) :=
  Sum.elim (fun _ => ⊤) (fun _ => ⊤)

/-- The first and second labels in the two-supplier list. -/
abbrev pairLabels (j k : Y × ℝ) : Unit ⊕ Unit → Y × ℝ :=
  Sum.elim (fun _ => j) (fun _ => k)

/-- In a realization of the pair law, the mass where either coordinate exceeds its threshold
is the rank of the two corresponding suppliers. -/
@[expose] def IsSitePairLaw (y z : Y) (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ, V.rank (pairLines K) (pairLabels (y, -a) (z, -b)) =
    μ.real {x | a < x.1 ∨ b < x.2}

/-- The two lines span a one-dimensional space, so the mass of the joint law is one.
At large negative thresholds the right derivative is bounded by a secant slope
that tends to zero. -/
private theorem IsSitePairLaw.probability {y z : Y} {ν : Measure (ℝ × ℝ)}
    (hν : V.IsSitePairLaw y z ν) : IsProbabilityMeasure ν := by
  let A := pairLines K
  let lab := pairLabels (y, 0) (z, 0)
  let f := V.rootVal A lab
  let E (t : ℝ) := {p : ℝ × ℝ | -t < p.1 ∨ -t < p.2}
  have hA : ⨆ i, A i = ⊤ := eq_top_iff.mpr (le_iSup_of_le (Sum.inl ()) le_rfl)
  have hder : Tendsto (fun t : ℝ => derivWithin f (Ioi (-t)) (-t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => (f 0 - V.val A lab) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun t => V.rightDeriv_rootVal_nonneg A lab (-t)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine ((V.convexOn_rootVal A lab).rightDeriv_le_slope_of_mem_interior
      (by simp) (mem_univ _) (neg_neg_of_pos ht)).trans ?_
    rw [slope_def_field, zero_sub, neg_neg]
    have hle : V.val A lab ≤ f (-t) := V.val_le_add A lab _ _ hA
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle _) ht.le
  have hr : Tendsto (fun t => ν.real (E t)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hder
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    have hl : lower lab (-t) = pairLabels (y, - -t) (z, - -t) := by
      funext i
      cases i <;> simp [lower, lab, pairLabels]
    rw [show ν.real (E t) = V.rank A (lower lab (-t)) by rw [hl]; exact (hν _ _).symm,
      V.rank_lower, Module.finrank_pi_fintype]
    simp [f]
  have hm : Monotone E := by
    intro a b hab p hp
    exact hp.imp (lt_of_le_of_lt (neg_le_neg hab)) (lt_of_le_of_lt (neg_le_neg hab))
  have hu : ⋃ t, E t = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.mpr ⟨1 - p.1, Or.inl ?_⟩
    linarith
  have hmass : Tendsto (ν ∘ E) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_ofReal hr)
    rw [ENNReal.ofReal_one] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with t ht
    exact ENNReal.ofReal_toReal ((ENNReal.toReal_pos_iff.mp ht).2.ne)
  have h := tendsto_measure_iUnion_atTop (μ := ν) hm
  rw [hu] at h
  exact ⟨tendsto_nhds_unique h hmass⟩

/-- In the pair law, the value of the biased two-line list is the expectation of the maximum
of its biased coordinates. -/
theorem IsSitePairLaw.val_eq_integral_max {y z : Y} {ν : Measure (ℝ × ℝ)}
    (hν : V.IsSitePairLaw y z ν)
    (b : ℝ)
    (hhi : Tendsto (fun s => V.rootVal (pairLines K) (pairLabels (y, b) (z, 0)) s - s)
      atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal (pairLines K) (pairLabels (y, b) (z, 0))) atBot
      (𝓝 (V.val (pairLines K) (pairLabels (y, b) (z, 0))))) :
    V.val (pairLines K) (pairLabels (y, b) (z, 0)) = ∫ x, max (x.1 + b) x.2 ∂ν := by
  let := hν.probability V
  refine (V.integrable_and_val_eq_integral_of_rank_tail _ _
    (μ := ν) (f := fun x : ℝ × ℝ => max (x.1 + b) x.2) (by fun_prop) ?_ hhi hlo).2
  intro s
  have he : lower (pairLabels (y, b) (z, 0)) s = pairLabels (y, -(s - b)) (z, -s) := by
    funext i
    cases i <;> simp [pairLabels, lower, neg_sub]
  rw [he, hν (s - b) s]
  congr 1
  ext x
  simp [lt_max_iff, sub_lt_iff_lt_add]

open Finset UniformSpace Cslib.Order

variable {y z : Y} {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
variable (hν : V.IsSitePairLaw y z ν)

include hν in
private theorem IsSitePairLaw.marginals :
    (∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = (ν.map Prod.fst).real (Ioi t)) ∧
    (∀ t, V.toDimCalculus.dim (PPExpr.atom (z, -t)) = (ν.map Prod.snd).real (Ioi t)) := by
  let X (a : ℝ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi a
  let Z (b : ℝ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi b
  let d (u : Y) (a : ℝ) := V.toDimCalculus.dim (PPExpr.atom (u, -a))
  have bounds (a b : ℝ) :
      d y a ≤ ν.real (X a ∪ Z b) ∧ d z b ≤ ν.real (X a ∪ Z b) ∧
      ν.real (X a ∪ Z b) ≤ d y a + d z b := by
    change _ ≤ ν.real {p | a < p.1 ∨ b < p.2} ∧ _ ≤ ν.real {p | a < p.1 ∨ b < p.2} ∧
      ν.real {p | a < p.1 ∨ b < p.2} ≤ _
    rw [← hν, ← V.dim_add_atom_atom]
    refine ⟨V.toDimCalculus.dim_mono ?_, V.toDimCalculus.dim_mono ?_, ?_⟩
    · intro N _ _ S
      rw [PPExpr.eval_add]
      exact le_sup_left
    · intro N _ _ S
      rw [PPExpr.eval_add]
      exact le_sup_right
    · exact (le_add_of_nonneg_right (V.toDimCalculus.dim_nonneg _)).trans_eq
        (V.toDimCalculus.dim_add_add_dim_inf _ _)
  -- Either single tail is within the joint tail at (n,n) of its atom dimension.
  let tail (n : ℕ) := X n ∪ Z n
  have hlim : Tendsto (fun n => ν.real (tail n)) atTop (𝓝 0) := by
    have hempty : ⋂ n, tail n = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 p.2)
      exact (not_lt_of_ge hn.le) (lt_max_iff.mpr (mem_iInter.mp hp n))
    have ht := tendsto_measure_iInter_atTop (μ := ν) (s := tail)
      (fun n => ((measurable_fst measurableSet_Ioi).union
        (measurable_snd measurableSet_Ioi)).nullMeasurableSet)
      (fun _ _ h => union_subset_union (preimage_mono (Ioi_subset_Ioi (Nat.cast_le.mpr h)))
        (preimage_mono (Ioi_subset_Ioi (Nat.cast_le.mpr h)))) ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at ht
    exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr ht
  constructor
  · intro t
    rw [map_measureReal_apply measurable_fst measurableSet_Ioi, ← sub_eq_zero, ← abs_eq_zero]
    apply le_antisymm _ (abs_nonneg _)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
    change |d y t - ν.real (X t)| ≤ ν.real (X n ∪ Z n)
    have mx : ν.real (X t) ≤ ν.real (X t ∪ Z n) := measureReal_mono subset_union_left
    have mz : ν.real (Z n) ≤ ν.real (X n ∪ Z n) := measureReal_mono subset_union_right
    rw [abs_le]
    constructor <;> linarith [bounds t n, bounds n n, measureReal_union_le (μ := ν) (X t) (Z n)]
  · intro t
    rw [map_measureReal_apply measurable_snd measurableSet_Ioi, ← sub_eq_zero, ← abs_eq_zero]
    apply le_antisymm _ (abs_nonneg _)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
    change |d z t - ν.real (Z t)| ≤ ν.real (X n ∪ Z n)
    have mz : ν.real (Z t) ≤ ν.real (X n ∪ Z t) := measureReal_mono subset_union_right
    have mx : ν.real (X n) ≤ ν.real (X n ∪ Z n) := measureReal_mono subset_union_left
    rw [abs_le]
    constructor <;> linarith [bounds n t, bounds n n, measureReal_union_le (μ := ν) (X n) (Z t)]

section

variable (hx : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = (ν.map Prod.fst).real (Ioi t))
variable (hz : ∀ t, V.toDimCalculus.dim (PPExpr.atom (z, -t)) = (ν.map Prod.snd).real (Ioi t))

include hν hx hz

private theorem pairDim_eq_joint_mass {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    {k l m n : ℕ} (hk : k < m + 1) (hl : l < n + 1) :
    (siteFlag y a m ⟨a, ha⟩).pairDim (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus k l =
      ν.real (Prod.fst ⁻¹' gridCut a k ∩ Prod.snd ⁻¹' gridCut b l) := by
  cases k with
  | zero =>
    rw [Flag.pairDim_comm, Flag.pairDim_zero_right]
    cases l with
    | zero => simpa [Flag.thr, siteFlag, siteThreshold, gridCut] using V.dim_top
    | succ l =>
      rw [V.dim_siteFlag_thr z hb (by omega), hz,
        map_measureReal_apply measurable_snd measurableSet_Ioi]
      simp [gridCut]
  | succ k =>
    cases l with
    | zero =>
      rw [Flag.pairDim_zero_right, V.dim_siteFlag_thr y ha (by omega), hx,
        map_measureReal_apply measurable_fst measurableSet_Ioi]
      simp [gridCut]
    | succ l =>
      rw [V.pairDim_siteFlag_eq_dim_inf y z ha hb (by omega) (by omega), gridCut, gridCut]
      have h := V.toDimCalculus.dim_add_add_dim_inf
        (PPExpr.atom (y, -a (k + 1))) (PPExpr.atom (z, -b (l + 1)))
      rw [V.dim_add_atom_atom, hν (a (k + 1)) (b (l + 1)), hx, hz,
        map_measureReal_apply measurable_fst measurableSet_Ioi,
        map_measureReal_apply measurable_snd measurableSet_Ioi] at h
      have hu := measureReal_union_add_inter (μ := ν)
        (s := Prod.fst ⁻¹' Ioi (a (k + 1))) (measurable_snd measurableSet_Ioi :
          MeasurableSet (Prod.snd ⁻¹' Ioi (b (l + 1))))
      change ν.real {x | a (k + 1) < x.1 ∨ b (l + 1) < x.2} + _ = _ at hu
      linarith

/-- The pairing on two finite site grids is the mixed moment of their rounded coordinates. -/
private theorem IsSitePairLaw.pairing_eq_integral {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (m n : ℕ) :
    (siteFlag y a m ⟨a, ha⟩).pairing (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus =
      ∫ x, gridValue a m x.1 * gridValue b n x.2 ∂ν := by
  rw [Flag.pairing, integral_gridSample_mul ν Prod.fst Prod.snd measurable_fst measurable_snd
    a b a b m n]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  rw [delta_siteFlag y a hk' ⟨a, ha⟩, delta_siteFlag z b hl' ⟨b, hb⟩,
    pairDim_eq_joint_mass V hν hx hz ha hb hk' hl']
  rfl

/-- The squared distance on a finite pair of site grids is the second moment of the
difference between the rounded coordinates. -/
private theorem IsSitePairLaw.sqDist_eq_integral {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (m n : ℕ) :
    (siteFlag y a m ⟨a, ha⟩).sqDist (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus =
      ∫ x, (gridValue a m x.1 - gridValue b n x.2) ^ 2 ∂ν := by
  let f := gridValue a m
  let g := gridValue b n
  have hf : MemLp f 2 (ν.map Prod.fst) :=
    memLp_gridSample (ν.map Prod.fst) (p := 2) id measurable_id a a m
  have hg : MemLp g 2 (ν.map Prod.snd) :=
    memLp_gridSample (ν.map Prod.snd) (p := 2) id measurable_id b b n
  have hx' : MemLp (fun x : ℝ × ℝ => f x.1) 2 ν := hf.comp_of_map measurable_fst.aemeasurable
  have hz' : MemLp (fun x : ℝ × ℝ => g x.2) 2 ν := hg.comp_of_map measurable_snd.aemeasurable
  have hp (u v : ℝ × ℝ → ℝ) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
      Integrable (fun p => u p * v p) ν := hu.integrable_mul hv
  rw [Flag.sqDist, V.pairing_siteFlag_eq_integral y _ hx ha ha m m,
    V.pairing_siteFlag_eq_integral z _ hz hb hb n n, hν.pairing_eq_integral V hx hz ha hb]
  have hfm : AEStronglyMeasurable (fun x => f x * f x) (ν.map Prod.fst) :=
    hf.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun x => g x * g x) (ν.map Prod.snd) :=
    hg.aestronglyMeasurable.mul hg.aestronglyMeasurable
  change (∫ x, f x * f x ∂ν.map Prod.fst) + (∫ x, g x * g x ∂ν.map Prod.snd) -
    2 * (∫ p, f p.1 * g p.2 ∂ν) = _
  rw [integral_map measurable_fst.aemeasurable hfm, integral_map measurable_snd.aemeasurable hgm]
  change (∫ p, f p.1 * f p.1 ∂ν) + (∫ p, g p.2 * g p.2 ∂ν) -
    2 * (∫ p, f p.1 * g p.2 ∂ν) = _
  have hs : Integrable (fun p : ℝ × ℝ => f p.1 * f p.1 + g p.2 * g p.2) ν :=
    (hp _ _ hx' hx').add (hp _ _ hz' hz')
  rw [← integral_add (hp _ _ hx' hx') (hp _ _ hz' hz'), ← integral_const_mul,
    ← integral_sub hs ((hp _ _ hx' hz').const_mul 2)]
  exact integral_congr_ae (.of_forall fun p => by dsimp [f, g]; ring)

end

omit [IsProbabilityMeasure ν] in
include hν in
/-- In the metric completion the squared distance is the second moment of the unrounded
coordinate difference. Finite second moments of the two marginals suffice. -/
theorem IsSitePairLaw.dist_siteLimit_sq (hx₂ : MemLp Prod.fst 2 ν) (hz₂ : MemLp Prod.snd 2 ν) :
    dist (V.siteLimit y) (V.siteLimit z) ^ 2 = ∫ x, (x.1 - x.2) ^ 2 ∂ν := by
  let := hν.probability V
  obtain ⟨hx, hz⟩ := hν.marginals V
  let g := fun n => gridValue (siteMesh n) (2 * n * (n + 1))
  have hxlim : Tendsto (V.siteApprox y) atTop (𝓝 (V.siteLimit y)) := by
    apply tendsto_nhds_limUnder
    apply V.exists_siteFlag_limit y _ hx
    exact (memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).2 hx₂
  have hzlim : Tendsto (V.siteApprox z) atTop (𝓝 (V.siteLimit z)) := by
    apply tendsto_nhds_limUnder
    apply V.exists_siteFlag_limit z _ hz
    exact (memLp_map_measure_iff (by fun_prop) measurable_snd.aemeasurable).2 hz₂
  have hlim : Tendsto (fun n => ∫ x, (g n x.1 - g n x.2) ^ 2 ∂ν) atTop
      (𝓝 (∫ x, (x.1 - x.2) ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => 4 * (p.1 ^ 2 + p.2 ^ 2 + 2))
    · intro n
      have h₁ : MemLp (fun p : ℝ × ℝ => g n p.1) 2 ν :=
        memLp_gridSample ν Prod.fst measurable_fst (siteMesh n) (siteMesh n) _
      have h₂ : MemLp (fun p : ℝ × ℝ => g n p.2) 2 ν :=
        memLp_gridSample ν Prod.snd measurable_snd (siteMesh n) (siteMesh n) _
      exact (h₁.sub h₂).integrable_sq.aestronglyMeasurable
    · exact ((hx₂.integrable_sq.add hz₂.integrable_sq).add (integrable_const 2)).const_mul 4
    · intro n
      exact .of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb (x : ℝ) : g n x ^ 2 ≤ 2 * (x ^ 2 + 1) := by
          have hs := mul_self_le_mul_self (abs_nonneg _) (abs_gridValue_mesh n x)
          change |g n x| * |g n x| ≤ _ at hs
          nlinarith [sq_abs (g n x), sq_abs x, sq_nonneg (|x| - 1)]
        nlinarith [hb p.1, hb p.2, sq_nonneg (g n p.1 + g n p.2)]
    · exact .of_forall fun p =>
        ((tendsto_gridValue_mesh p.1).sub (tendsto_gridValue_mesh p.2)).pow 2
  apply tendsto_nhds_unique ((hxlim.dist hzlim).pow 2)
  refine hlim.congr fun n => ?_
  rw [siteApprox, siteApprox, Completion.dist_eq, FlagSpace.dist_def,
    Real.sq_sqrt (Flag.sqDist_nonneg _ _)]
  exact (hν.sqDist_eq_integral V hx hz (monotone_siteMesh n) (monotone_siteMesh n) _ _).symm

end Cslib.SubspaceExpr.AdditiveSupplierValue
