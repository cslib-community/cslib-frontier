/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Geometry.SegmentWidth
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Copying
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.DiagonalCopying
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.LabelCopying
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RelativePatch
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ValuedSync
import Mathlib.Algebra.Field.ZMod -- shake: keep (supplies the `Field (ZMod 2)` instance)

/-! Tests for a non-vacuous two-point `Cslib.PartyTensor.SpectralSpace` over `ℚ` obtained from
`PricedSpace.twoSite_hasExactWirePrices` and `SpectralSpace.nonempty_iff_isPrice`, exercising
positive rate `δ({0, 1}) = 1`, non-vacuous `point_unit`, nontrivial `price_push`, the single-site
zero-rate cover bound, empty placements, the unconditional lemmas of `SpectralDiagonal`, and
`ZMod 2` witnesses for all-field weight-sum slicing, diagonal submodularity (including a
disjoint-set counterexample), matched-label copying, and `diagonalAxioms_of_patch`. -/

set_option linter.privateModule false

open Cslib Cslib.PartyTensor

namespace CslibFrontierTests.SpectralSpace

local instance : MetricSpace (Fin 2) :=
  MetricSpace.induced (fun i : Fin 2 => (i.val : ℝ))
    (fun _ _ h => Fin.ext (Nat.cast_injective h)) inferInstance

private theorem dist_fin2_zero_one : dist (0 : Fin 2) 1 = 1 := by
  change dist ((0 : Fin 2).val : ℝ) ((1 : Fin 2).val : ℝ) = 1
  norm_num

private noncomputable def twoPointSpace : SpectralSpace ℚ (Fin 2) :=
  Classical.choice <|
    SpectralSpace.nonempty_iff_isPrice.mpr
      (PricedSpace.twoSite_hasExactWirePrices (K := ℚ) (Equiv.refl (Fin 2))).isPrice_dist

private theorem image_id_fin2 :
    (Finset.univ : Finset (Fin 2)).image id = {0, 1} := by
  ext i
  fin_cases i <;> simp

example :
    let S := twoPointSpace
    let z : Fin 2 → Fin 2 := id
    S.delta {0, 1} = 1 ∧
      0 < S.delta {0, 1} ∧
      S.point z (unit ℚ (Fin 2) 2) = 2 ∧
      S.toPricedSpace.price z (wire ℚ 2 0 1) = Real.log 2 ∧
      0 < S.toPricedSpace.price z (wire ℚ 2 0 1) := by
  let S := twoPointSpace
  let z : Fin 2 → Fin 2 := id
  have hdelta : S.delta {0, 1} = 1 := by
    rw [S.delta_pair, dist_fin2_zero_one]
  have hpos : 0 < S.delta (Finset.univ.image z) := by
    rw [image_id_fin2, hdelta]
    exact zero_lt_one
  have hunit : S.point z (unit ℚ (Fin 2) 2) = 2 := by
    simpa using S.point_unit z hpos 2 one_le_two
  have hwire : S.toPricedSpace.price z (wire ℚ 2 0 1) = Real.log 2 := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z 0 1 (by decide)]
    simp only [z, id, dist_fin2_zero_one, one_mul, Nat.cast_ofNat]
  exact ⟨hdelta, by linarith, hunit, hwire, hwire ▸ Real.log_pos one_lt_two⟩

example :
    let S := twoPointSpace
    let z : Fin 3 → Fin 2 := ![0, 1, 0]
    let π : Fin 2 → Fin 3 := ![0, 1]
    let t := unit ℚ (Fin 2) 2
    S.delta (Finset.univ.image z) * Real.log (S.point z (push π t)) =
        S.delta (Finset.univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) t) ∧
      S.delta (Finset.univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) t) = Real.log 2 ∧
      0 < S.delta (Finset.univ.image z) * Real.log (S.point z (push π t)) := by
  let S := twoPointSpace
  let z : Fin 3 → Fin 2 := ![0, 1, 0]
  let π : Fin 2 → Fin 3 := ![0, 1]
  let t := unit ℚ (Fin 2) 2
  have hcomp : z ∘ π = id := by
    funext i
    fin_cases i <;> rfl
  have hy : t.entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [t, unit_entry]
  have hpush := S.price_push z π t (fun _ => (0 : Fin 2)) hy
  have hrhs : S.delta (Finset.univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) t) = Real.log 2 := by
    rw [hcomp, image_id_fin2]
    have hdelta : S.delta {0, 1} = 1 := by rw [S.delta_pair, dist_fin2_zero_one]
    have hpos : 0 < S.delta (Finset.univ.image (id : Fin 2 → Fin 2)) := by
      rw [image_id_fin2, hdelta]
      exact zero_lt_one
    have hunit : S.point (id : Fin 2 → Fin 2) t = 2 := by
      simpa [t] using S.point_unit (id : Fin 2 → Fin 2) hpos 2 one_le_two
    rw [hdelta, hunit, one_mul]
  exact ⟨hpush, hrhs, by rw [hpush, hrhs]; exact Real.log_pos one_lt_two⟩

example :
    let S := twoPointSpace
    let z : Fin 2 → Fin 2 := fun _ => 0
    let t := wire ℚ 2 (0 : Fin 2) 1
    (∀ v : Fin 2, t.entry (fun _ _ => v) = 1) ∧
      S.toPricedSpace.scale z = 0 ∧ S.toPricedSpace.price z t ≤ 0 := by
  let S := twoPointSpace
  let z : Fin 2 → Fin 2 := fun _ => 0
  have hrate : S.toPricedSpace.scale z = 0 := by
    change S.delta (Finset.univ.image z) = 0
    have hsites : Finset.univ.image z = {(0 : Fin 2), 0} := by
      ext u
      simp [z, eq_comm]
    rw [hsites, S.delta_pair, dist_self]
  let t := wire ℚ 2 (0 : Fin 2) 1
  have hprice : S.toPricedSpace.price z t = 0 := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z 0 1 (by decide), dist_self, zero_mul]
  have hentry (v : Fin 2) : t.entry (fun _ _ => v) = 1 := by
    change (unit ℚ (Fin 2) 2).entry (fun _ => v) = 1
    exact unit_entry_of (fun _ _ => rfl)
  have hcover : t.CoveredBy (fun _ : Fin 1 => t) := by
    exact coveredBy_iff.2 ⟨fun _ => t.entry, fun x => by simp, fun _ => le_rfl⟩
  refine ⟨hentry, hrate, ?_⟩
  have hnonzero : t.entry (fun _ _ => (0 : Fin 2)) ≠ 0 := (hentry 0).trans_ne one_ne_zero
  simpa only [hrate, zero_mul, add_zero] using
    S.toPricedSpace.price_le_of_coveredBy z hcover hnonzero (fun _ => Or.inr hprice.le)

example (P : PricedSpace ℚ (Fin 2)) :
    let z : Empty → Fin 2 := Empty.elim
    let t : PartyTensor ℚ Empty := 1
    P.price z t ≤ P.price z t ∧ P.price z (t * t) = P.price z t + P.price z t := by
  dsimp only
  let z : Empty → Fin 2 := Empty.elim
  let t : PartyTensor ℚ Empty := 1
  have ht : t.entry (fun _ => ()) ≠ 0 := one_ne_zero
  exact ⟨P.price_le_of_le z le_rfl ht, P.price_mul z ht ht⟩

example : twoPointSpace.toPricedSpace.price (Empty.elim : Empty → Fin 2)
    (1 : PartyTensor ℚ Empty) = 0 :=
  twoPointSpace.price_isEmpty _ _

example :
    twoPointSpace.delta {0} = 0 ∧
      twoPointSpace.delta {0} ≤ twoPointSpace.delta {0, 1} ∧
      dist (SpectralSpace.zeroLift (0 : ℝ)) (SpectralSpace.zeroLift (2 : ℝ)) = 2 ∧
      CAT0.IsBarycenter (![1, 1] : Fin 2 → ℝ) (SpectralSpace.zeroLift ∘ (![0, 2] : Fin 2 → ℝ))
        (SpectralSpace.zeroLift (1 : ℝ)) := by
  have h0 : twoPointSpace.delta {(0 : Fin 2)} = 0 := by
    have hpair := twoPointSpace.delta_pair (0 : Fin 2) 0
    simpa [dist_self] using hpair
  have hmono : twoPointSpace.delta {(0 : Fin 2)} ≤ twoPointSpace.delta {0, 1} :=
    twoPointSpace.delta_mono (by simp)
  have hdist : dist (SpectralSpace.zeroLift (0 : ℝ)) (SpectralSpace.zeroLift (2 : ℝ)) = 2 := by
    rw [SpectralSpace.dist_zeroLift]
    norm_num [Real.dist_eq]
  have hbary : CAT0.IsBarycenter (![1, 1] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℝ) (1 : ℝ) := by
    intro y
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    linarith
  exact ⟨h0, hmono, hdist, SpectralSpace.isBarycenter_zeroLift hbary⟩

/-- Integral restriction over `ℤ ⊂ ℚ` strictly refines ordinary restriction: `scalar 2 ≤ 1` holds
integrally, `scalar (1 / 2) ≤ 1` holds over `ℚ`, yet `IntegralLe ℤ (scalar (1 / 2)) 1` fails. -/
example :
    let O : Subring ℚ := (Int.castRingHom ℚ).range
    IntegralLe O (scalar ℚ (Fin 2) 2) 1 ∧
      scalar ℚ (Fin 2) (1 / 2) ≤ (1 : PartyTensor ℚ (Fin 2)) ∧
      ¬ IntegralLe O (scalar ℚ (Fin 2) (1 / 2)) 1 := by
  let O : Subring ℚ := (Int.castRingHom ℚ).range
  refine ⟨integralLe_scalar_one ⟨2, by norm_num⟩, ?_, ?_⟩
  · exact le_of_map (fun p _ => if p = 0 then (1 / 2 : ℚ) else 1) (fun _ _ => ()) fun _ => by
      simp
  · rintro ⟨L, hI, hC⟩
    have hval := congrFun hC (fun _ => ())
    simp only [LocalMap.eval, Fin.prod_univ_two, one_entry, mul_one] at hval
    have hmem : (1 / 2 : ℚ) ∈ O := by
      change (scalar ℚ (Fin 2) (1 / 2)).entry (fun _ => ()) ∈ O
      rw [← hval]
      exact O.sum_mem fun x _ => O.mul_mem (hI 0 () (x 0)) (hI 1 () (x 1))
    rcases hmem with ⟨k, hk⟩
    have h2 : (2 : ℚ) * (k : ℚ) = 1 := by
      have : (k : ℚ) = 1 / 2 := hk
      linarith
    have h2z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
    omega

/-- Concrete valued spectral lift over `HahnSeries ℚ ℚ` extending the two-point additive spectral
point while matching exact exponential weights at positive and negative rational valuations. -/
example :
    ∃ G : IntegralSpectralPoint (HahnValRing ℚ) (Fin 2),
      G.comapBase constants_le_hahnValRing (unit ℚ (Fin 2) 2) = 2 ∧
      (G (scalar (HahnSeries ℚ ℚ) (Fin 2) (HahnSeries.single (3 / 2 : ℚ) 1)) : ℝ) =
        Real.exp (-(3 / 2 : ℝ)) ∧
      (G (scalar (HahnSeries ℚ ℚ) (Fin 2) (HahnSeries.single (-1 : ℚ) 1)) : ℝ) =
        Real.exp 1 := by
  have hpos : 0 < twoPointSpace.delta (Finset.univ.image (id : Fin 2 → Fin 2)) := by
    rw [image_id_fin2, twoPointSpace.delta_pair, dist_fin2_zero_one]
    exact zero_lt_one
  let F : AdditiveSpectralPoint ℚ (Fin 2) :=
    AdditiveSpectralPoint.ofIsAdditive _ (twoPointSpace.point_isAdditive id hpos)
  obtain ⟨G, hGF, hval⟩ := F.exists_valued_lift (HahnSeries.addVal ℚ ℚ) constants_le_hahnValRing
    one_pos
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [hGF, F.map_unit]
    rfl
  · simpa using hval (HahnSeries.single (3 / 2 : ℚ) 1) (3 / 2) (hahnAddVal_single_one _)
  · simpa using hval (HahnSeries.single (-1 : ℚ) 1) (-1) (hahnAddVal_single_one _)

/-- All-field weight-sum slicing over `ZMod 2` with `N = 5 > 2 = |ZMod 2|`, genuinely exercising
finite-extension descent (`Nat.log 2 5 + 1 = 3`). -/
example :
    let t : PartyTensor (ZMod 2) (Fin 2) := { Index := fun _ => Fin 3, entry := fun _ => 1 }
    let w : ∀ j : Fin 2, t.Index j → ℕ := fun _ a => a.val
    t.withEntry (fun x => if ∑ j : Fin 2, w j (x j) = 2 then t.entry x else 0) ≤
      t * push id (unit (ZMod 2) (Fin 2) (5 * (Nat.log 2 5 + 1) ^ 2)) := by
  intro t w
  have h := sumWeightSlice_le_mul_push_of_field t id w (N := 5) 2 fun x => by
    have h0 := (x 0).isLt
    have h1 := (x 1).isLt
    simp only [Fin.sum_univ_two, w]
    omega
  simpa only [Fintype.card_fin, id_eq] using h

/-- Concrete overlapping-set witnesses of `delta_submod`, `delta_insert_le`, and `delta_union_le`
over `ZMod 2` via the cut point `matrixRank (ZMod 2)` pulled back along `![0, 0, 1]`, plus the
disjoint boundary witness `δ({0, 2}) + δ(∅) > δ({0}) + δ({2})`. -/
example :
    let F : SpectralPoint (ZMod 2) (Fin 3) := (SpectralPoint.matrixRank (ZMod 2)).pull ![0, 0, 1]
    letI := F.wirePseudoMetricSpace
    ∃ S : SpectralSpace (ZMod 2) (Fin 3),
      S.delta ({0, 1} ∪ {1, 2}) + S.delta ({0, 1} ∩ {1, 2}) ≤
        S.delta {0, 1} + S.delta {1, 2} ∧
      S.delta (insert 2 {0, 1}) - S.delta {0, 1} ≤ S.delta (insert 2 {1}) - S.delta {1} ∧
      S.delta ({0, 1} ∪ {2}) - S.delta {0, 1} ≤ S.delta ({1} ∪ {2}) - S.delta {1} ∧
      S.delta {0} + S.delta {2} < S.delta ({0} ∪ {2}) + S.delta ({0} ∩ {2}) := by
  intro F
  let := F.wirePseudoMetricSpace
  obtain ⟨S, -⟩ := SpectralSpace.exists_of_wireExponent F
  refine ⟨S,
    S.delta_submod (A := {0, 1}) (B := {1, 2}) ⟨1, by decide⟩,
    S.delta_insert_le (R := {1}) (A := {0, 1}) (Finset.singleton_nonempty 1) (by decide) 2,
    S.delta_union_le (R := {1}) (A := {0, 1}) (Finset.singleton_nonempty 1) (by decide) {2},
    ?_⟩
  have hdisj : ({0} : Finset (Fin 3)) ∩ {2} = ∅ := by decide
  have hunion : ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} := by decide
  rw [hdisj, hunion, S.delta_singleton, S.delta_singleton, S.delta_empty, S.delta_pair, add_zero,
    add_zero]
  change (0 : ℝ) < F.wireExponent 0 2
  have hcomp : ((![0, 0, 1] : Fin 3 → Fin 2) ∘ (![0, 2] : Fin 2 → Fin 3)) = ![0, 1] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h01 : F.wireExponent 0 2 = (SpectralPoint.matrixRank (ZMod 2)).wireExponent 0 1 := by
    simp only [SpectralPoint.wireExponent, F, SpectralPoint.pull_apply, wire]
    congr 1
    exact ((SpectralPoint.matrixRank (ZMod 2)).congr (antisymmRel_push_push ..)).trans
      (by rw [hcomp])
  rw [h01, SpectralPoint.matrixRank_wireExponent]
  norm_num

/-- Matched-label copying over `ZMod 2` with alphabet size `q = 3 > |ZMod 2|`. -/
example :
    let F : SpectralPoint (ZMod 2) (Fin 3) := (SpectralPoint.matrixRank (ZMod 2)).pull ![0, 0, 1]
    letI := F.wirePseudoMetricSpace
    let t : PartyTensor (ZMod 2) (Fin 3) :=
      { Index := fun _ => Fin 3, entry := fun x => if x 0 = x 1 then 1 else 0 }
    ∃ S : SpectralSpace (ZMod 2) (Fin 3),
      S.toPricedSpace.price id (appendLabel t 2 3 fun x => x 0) ≤
        S.toPricedSpace.price id t + (S.delta {0, 1, 2} - dist (0 : Fin 3) 1) * Real.log 3 := by
  intro F
  let := F.wirePseudoMetricSpace
  intro t
  obtain ⟨S, -⟩ := SpectralSpace.exists_of_wireExponent F
  exact ⟨S, S.price_appendLabel_delta_le t ⟨fun _ => 0, by simp [t]⟩ id 0 1 2 id id
    fun x hx => by simpa [t] using hx⟩

/-- `diagonalAxioms_of_patch` and `delta_eq_meanWidth_of_affineConvexPrice` over `ZMod 2` on the
one-point spectral space (where every isometric Euclidean patch is at most a singleton). -/
example :
    let F : SpectralPoint (ZMod 2) PUnit := SpectralPoint.support (ZMod 2) PUnit
    letI := F.wirePseudoMetricSpace
    ∃ S : SpectralSpace (ZMod 2) PUnit,
      Nonempty (Cslib.DiagonalRate.Axioms S.delta) ∧
      S.delta (({0} : Finset (EuclideanSpace ℝ (Fin 1))).image fun _ => PUnit.unit) =
        Cslib.DiagonalRate.meanWidth ({0} : Finset (EuclideanSpace ℝ (Fin 1))) := by
  intro F
  let := F.wirePseudoMetricSpace
  obtain ⟨S, -⟩ := SpectralSpace.exists_of_wireExponent F
  have hzero (A : Finset PUnit) : S.delta A = 0 := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact S.delta_empty
    · have : A = {PUnit.unit} := by
        ext y
        simp [Subsingleton.elim y x, hx]
      rw [this, S.delta_singleton]
  have hax : Cslib.DiagonalRate.Axioms S.delta := by
    refine S.diagonalAxioms_of_patch fun k C _ e he V hV hVC => ?_
    obtain ⟨v, hv⟩ := hV
    have hVeq : V = {v} := by
      ext w
      refine ⟨fun hw => ?_, fun hw => Finset.mem_singleton.mp hw ▸ hv⟩
      have hd : dist w v = 0 := by
        rw [← he w (hVC hw) v (hVC hv), Subsingleton.elim (e w) (e v), dist_self]
      exact Finset.mem_singleton.mpr (dist_eq_zero.mp hd)
    rw [hVeq, Finset.image_singleton, S.delta_singleton, Cslib.DiagonalRate.meanWidth_singleton]
  have hconv : S.HasAffineConvexPriceOn
      (fun _ : EuclideanSpace ℝ (Fin 1) => PUnit.unit) {0} := by
    intro I _ _ z w _ _ T _ _ r _
    simp only [SpectralSpace.toPricedSpace, PricedSpace.price, hzero, zero_mul, mul_zero,
      add_zero, le_rfl]
  refine ⟨S, ⟨hax⟩, S.delta_eq_meanWidth_of_affineConvexPrice (convex_singleton 0) _
    (fun x hx y hy => by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self,
      dist_self]) hconv (by simp only [Finset.coe_singleton, Set.Subset.rfl])⟩

end CslibFrontierTests.SpectralSpace
