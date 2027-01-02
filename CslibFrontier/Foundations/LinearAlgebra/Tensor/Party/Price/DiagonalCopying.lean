/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.DiagonalRate
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.CommonLabel

/-!
# Submodularity of the spectral diagonal rate

In a spectral space the price of a diagonal of size `q` on a finite set `A` of sites is
`δ(A) log q`, where `δ` is the diagonal rate. As a step of
[OpenAI2026EuclideanSpectrum, Proposition 5.2], and not the proposition itself, we show over
every field `K` that `δ` is submodular on intersecting sets. Whereas the paper covers finite
fields by extending scalars on the spectrum (its Lemma 2.3), here `CommonLabel` obtains the
copying inequality over every field via finite-extension descent on the weight-sum slice, incurring
only a polylogarithmic factor `(Nat.log 2 N + 1) ^ (r + 2)` in the diagonal size. Proposition
5.2's copying inequality for a general tensor, weakening `HasAffineConvexPriceOn`, and Theorem 5.3
remain open under #8623 and #21915.

Let `R ⊆ A` with `R` nonempty, and add a site `j`. The diagonals on `insert j A` and on `R`
together are obtained from the diagonal on `A` by copying its common label to `j` and keeping an
independent common label on `R`. The common-label copying inequality
(`Cslib.PartyTensor.PricedSpace.price_copyCommonLabel_le`) bounds the price of this by the
diagonal on `A` times a diagonal on `insert j R` of size `N * (Nat.log 2 N + 1) ^ (r + 2)` with
`N` linear in `q`. The constant and polylogarithmic overhead vanish after dividing by `log q` as
`q → ∞`, so comparing all sizes `q` gives the incremental inequality
`δ(A ∪ {j}) - δ(A) ≤ δ(R ∪ {j}) - δ(R)`. It telescopes to finite sets and then to
submodularity. With monotonicity and a Euclidean patch formula, this gives the hypotheses
`Cslib.DiagonalRate.Axioms` of the diagonal-rate bound.

## Main results

* `Cslib.PartyTensor.SpectralSpace.delta_insert_le`,
  `Cslib.PartyTensor.SpectralSpace.delta_union_le`: adding a site, or a finite set of sites, to a
  set raises `δ` by at most as much as adding it to a nonempty subset.
* `Cslib.PartyTensor.SpectralSpace.delta_submod`:
  `δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)` over every field when `A ∩ B` is nonempty.
* `Cslib.PartyTensor.SpectralSpace.diagonalAxioms_of_patch`: over every field the patch
  formula supplies the remaining hypothesis of `Cslib.DiagonalRate.Axioms`.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, §5.1, Proposition 5.2
  ][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset

section

variable {K Y : Type*} [Field K] [PseudoMetricSpace Y] [DecidableEq Y]
  (S : SpectralSpace K Y) {I : Type}

private theorem price_push_unit [Fintype I] [DecidableEq I] {J : Type} [Fintype J]
    [DecidableEq J] (z : I → Y) (π : J → I) {n : ℕ} (hn : 0 < n) :
    S.toPricedSpace.price z (push π (unit K J n)) =
      S.delta ((univ.image π).image z) * Real.log n := by
  have hs := S.price_push z π (unit K J n) (fun _ => ⟨0, hn⟩) (by simp [unit_entry])
  change S.toPricedSpace.price z _ = _ at hs
  rw [hs, S.delta_mul_log_unit _ n hn, ← image_image]

/-- The labels agree on all legs in `A`. -/
private def agree (A : Finset I) {q : ℕ} (x : I → Fin q) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, x i = x j

open Classical in
/-- The diagonal of size `q` on the legs in `A`; legs outside `A` carry a free label. -/
private noncomputable def diagonal (A : Finset I) (q : ℕ) : PartyTensor K I where
  Index _ := Fin q
  entry x := if agree A x then 1 else 0

private theorem delta_diagonal [Fintype I] [DecidableEq I] (z : I → Y) (A : Finset I)
    {q : ℕ} (hq : 0 < q) :
    S.toPricedSpace.price z (diagonal (K := K) A q) = S.delta (A.image z) * Real.log q := by
  classical
  let ι : A → I := Subtype.val
  let p := push ι (unit K A q)
  have hrel : AntisymmRel (· ≤ ·) (diagonal A q) p := by
    constructor
    · apply le_of_entry_eq (s := diagonal A q) (t := p) (fun _ y _ => y)
      intro x
      simp only [diagonal, p]
      congr 1
      exact propext ⟨fun h i j => h _ i.property _ j.property,
        fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩
    · let g (i : I) (y : p.Index i) : Fin q := if hi : i ∈ A then y ⟨⟨i, hi⟩, rfl⟩ else ⟨0, hq⟩
      have hg (i : A) (y : p.Index (ι i)) : g (ι i) y = y ⟨i, rfl⟩ :=
        dite_eq_left (show ι i ∈ A from i.property)
      apply le_of_entry_eq (s := p) (t := diagonal A q) g
      intro x
      simp only [diagonal, p, push, unit]
      congr 1
      apply propext
      constructor
      · intro h i hi j hj
        exact (hg ⟨i, hi⟩ _).trans ((h ⟨i, hi⟩ ⟨j, hj⟩).trans (hg ⟨j, hj⟩ _).symm)
      · intro h i j
        exact (hg i _).symm.trans ((h _ i.property _ j.property).trans (hg j _))
  rw [S.toPricedSpace.price_congr z hrel, S.price_push_unit z ι hq, univ_eq_attach,
    attach_image_val]

private theorem agree_iff {A : Finset I} {i : I} (hi : i ∈ A) {q : ℕ} (x : I → Fin q) :
    agree A x ↔ ∀ k ∈ A, x k = x i :=
  ⟨fun h k hk => h k hk i hi, fun h j hj k hk => (h j hj).trans (h k hk).symm⟩

open Classical in
/-- The diagonal on `A` with a second, unconstrained label at every leg. -/
private noncomputable def doubled (A : Finset I) (q : ℕ) : PartyTensor K I where
  Index _ := Fin q × Fin q
  entry x := if agree A (fun i => (x i).1) then 1 else 0

/-- Copying the first label of `doubled A q` to `j` and making the second label common on `R`
contains the diagonals on `insert j A` and on `R`. -/
private theorem diagonal_mul_le_doubled [Fintype I] [DecidableEq I] {R A : Finset I}
    (hRA : R ⊆ A) {i₀ : I} (hi₀ : i₀ ∈ R) (j : I) (q : ℕ) :
    diagonal (K := K) (insert j A) q * diagonal R q ≤ (doubled A q).withEntry fun x =>
      if (x j).1 = (x i₀).1 ∧ ∀ k ∈ R, (x k).2 = (x i₀).2 then (doubled A q).entry x else 0 := by
  classical
  refine le_of_entry_eq (fun _ x => x) fun x => ?_
  change I → Fin q × Fin q at x
  change (if agree (insert j A) (fun i => (x i).1) then (1 : K) else 0) *
    (if agree R (fun i => (x i).2) then 1 else 0) =
    if (x j).1 = (x i₀).1 ∧ ∀ k ∈ R, (x k).2 = (x i₀).2 then
      (if agree A (fun i => (x i).1) then 1 else 0) else 0
  simp only [agree_iff (mem_insert_of_mem (b := j) (hRA hi₀)), agree_iff hi₀,
    agree_iff (hRA hi₀), forall_mem_insert, mul_ite, mul_one, mul_zero]
  by_cases h : (x j).1 = (x i₀).1 <;> simp [h]

/-- The legs `R.erase i₀`, `i₀` and `j` of the copying inequality cover `insert j R`. -/
private theorem image_copyLegs {R : Finset I} {i₀ : I} (hi₀ : i₀ ∈ R) (j : I) [DecidableEq I] :
    univ.image (Sum.elim Subtype.val (fun b => if b then j else i₀) :
      ↥(R.erase i₀) ⊕ Bool → I) = insert j R := by
  ext i
  by_cases he : i = i₀
  · simp [Sum.exists, Bool.exists_bool, he, hi₀]
  · simp [Sum.exists, Bool.exists_bool, he, Ne.symm he, or_comm, eq_comm]

private theorem price_increment_scaled [Finite I] [DecidableEq I] (z : I → Y)
    (R A : Finset I) (hRA : R ⊆ A) (i₀ : I) (hi₀ : i₀ ∈ R) (j : I) {q : ℕ} (hq : 0 < q) :
    (S.delta ((insert j A).image z) + S.delta (R.image z) - S.delta (A.image z)) * Real.log q ≤
      S.delta ((insert j R).image z) *
        Real.log (((2 * ((R.erase i₀).card + 1) * (q - 1) + 1) *
          (Nat.log 2 (2 * ((R.erase i₀).card + 1) * (q - 1) + 1) + 1) ^
            ((R.erase i₀).card + 2) : ℕ) : ℝ) := by
  classical
  let := Fintype.ofFinite I
  let J := ↥(R.erase i₀)
  let π : J ⊕ Bool → I := Sum.elim Subtype.val (fun b => if b then j else i₀)
  let t := doubled (K := K) A q
  let zero := (⟨0, hq⟩ : Fin q)
  have ht : t.entry (fun _ => (zero, zero)) ≠ 0 := by simp [t, doubled, agree]
  have hcommon (x : ∀ i, t.Index i) (hx : t.entry x ≠ 0) (l : J) : (x l).1 = (x i₀).1 := by
    have ha : agree A (fun i => (x i).1) := by simpa [t, doubled] using hx
    exact ha _ (hRA (mem_of_mem_erase l.property)) _ (hRA hi₀)
  have hkeep (x : ∀ i, t.Index i) : ((x j).1 = (x i₀).1 ∧ ∀ k ∈ R, (x k).2 = (x i₀).2) ↔
      (x j).1 = (x i₀).1 ∧ ∀ l : J, (x l).2 = (x i₀).2 := by
    refine and_congr Iff.rfl ⟨fun hall l => hall _ (mem_of_mem_erase l.property), ?_⟩
    intro hall l hl
    by_cases he : l = i₀
    · rw [he]
    · exact hall ⟨l, mem_erase.mpr ⟨he, hl⟩⟩
  have hprice := S.toPricedSpace.price_copyCommonLabel_le z t π
    (fun _ x => x.1) (fun _ x => x.2) Prod.fst Prod.snd Prod.fst hcommon
    (fun x => (x j).1 = (x i₀).1 ∧ ∀ k ∈ R, (x k).2 = (x i₀).2) hkeep
  have hn (B : Finset I) : (diagonal (K := K) B q).entry (fun _ => zero) ≠ 0 := by
    simp [diagonal, agree]
  let N := 2 * (Fintype.card J + 1) * (q - 1) + 1
  let M := N * (Nat.log 2 N + 1) ^ (Fintype.card J + 2)
  have hM : 0 < M := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pow_pos (Nat.succ_pos _))
  have hunit : (unit K (J ⊕ Bool) M).entry (fun _ => ⟨0, hM⟩) ≠ 0 := by simp [unit_entry]
  have hp := (S.toPricedSpace.price_le_of_le z (diagonal_mul_le_doubled hRA hi₀ j q)
    (y := fun _ => (zero, zero)) (mul_ne_zero (hn _) (hn _))).trans hprice
  rw [S.toPricedSpace.price_mul z (hn _) (hn _),
    S.toPricedSpace.price_mul z ht (push_entry_ne_zero π hunit), S.price_push_unit z π hM,
    image_copyLegs hi₀, S.delta_diagonal z _ hq,
    S.delta_diagonal z R hq] at hp
  have ht' := (S.toPricedSpace.price_le_of_le z
    (le_of_entry_eq (s := t) (t := diagonal A q) (fun _ x => x.1) (fun _ => rfl)) ht).trans_eq
    (S.delta_diagonal z A hq)
  simp only [M, N, J, Fintype.card_coe] at hp
  linarith

/-- The incremental diagonal rate of adding one site decreases as the original nonempty
family of sites grows. -/
private theorem delta_image_insert_le [Finite I] [DecidableEq I] (z : I → Y)
    (R A : Finset I) (hR : R.Nonempty) (hRA : R ⊆ A) (j : I) :
    S.delta ((insert j A).image z) - S.delta (A.image z) ≤
      S.delta ((insert j R).image z) - S.delta (R.image z) := by
  obtain ⟨i, hi⟩ := hR
  suffices S.delta ((insert j A).image z) + S.delta (R.image z) - S.delta (A.image z) ≤
      S.delta ((insert j R).image z) by linarith
  let C := 2 * ((R.erase i).card + 1)
  have hC : 1 ≤ C := by dsimp only [C]; omega
  refine Cslib.ForMathlib.Real.le_of_mul_log_le_mul_log_polylog hC ((R.erase i).card + 2)
    Filter.tendsto_id ((Filter.eventually_ge_atTop 1).mono fun q hq => ?_)
  have hle : C * (q - 1) + 1 ≤ C * q := by nlinarith [Nat.sub_add_cancel hq]
  exact (S.price_increment_scaled z R A hRA i hi j hq).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr
      (Nat.mul_le_mul hle (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_mono_right hle) 1) _)))) (S.delta_nonneg _))

/-- Adding a site costs at most its incremental diagonal price on any nonempty subset. -/
theorem delta_insert_le {R A : Finset Y} (hR : R.Nonempty) (hRA : R ⊆ A) (j : Y) :
    S.delta (insert j A) - S.delta A ≤ S.delta (insert j R) - S.delta R := by
  classical
  let U := insert j A
  let e : Fin U.card → Y := fun i => U.equivFin.symm i
  let pre (B : Finset Y) : Finset (Fin U.card) := univ.filter (e · ∈ B)
  have him (B : Finset Y) (hB : B ⊆ U) : (pre B).image e = B := by
    ext y
    simp only [pre, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hy => ⟨U.equivFin ⟨y, hB hy⟩, by simpa [e], by simp [e]⟩⟩
  have hAU : A ⊆ U := subset_insert ..
  have hRU := hRA.trans hAU
  have hr : (pre R).Nonempty := image_nonempty.mp ((him R hRU).symm ▸ hR)
  have hsub : pre R ⊆ pre A := fun _ hi => mem_filter.mpr ⟨mem_univ _, hRA (mem_filter.mp hi).2⟩
  have hh := S.delta_image_insert_le e _ _ hr hsub (U.equivFin ⟨j, mem_insert_self ..⟩)
  simpa only [image_insert, him A hAU, him R hRU, e, Equiv.symm_apply_apply] using hh

/-- Adding a whole finite set has diminishing cost, just as adding one site does. -/
theorem delta_union_le {R A : Finset Y} (hR : R.Nonempty) (hRA : R ⊆ A)
    (F : Finset Y) :
    S.delta (A ∪ F) - S.delta A ≤ S.delta (R ∪ F) - S.delta R := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F _ ih =>
    have hinc := S.delta_insert_le (hR.mono (subset_union_left (s₂ := F)))
      (union_subset_union hRA Subset.rfl) j
    rw [union_insert, union_insert]
    linarith only [hinc, ih]

end

/-- **A step of [OpenAI2026EuclideanSpectrum, Proposition 5.2]; not the proposition itself.** Over
every field `K`, the diagonal rate is submodular on intersecting sets:
`δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)` when `A ∩ B` is nonempty. Finite fields are handled via
finite-extension descent on the weight-sum slice rather than Lemma 2.3's spectrum scalar extension.
Proposition 5.2's copying inequality for a general tensor remains open under #8623 and #21915. -/
theorem delta_submod {K Y : Type*} [Field K] [PseudoMetricSpace Y] [DecidableEq Y]
    (S : SpectralSpace K Y) {A B : Finset Y} (h : (A ∩ B).Nonempty) :
    S.delta (A ∪ B) + S.delta (A ∩ B) ≤ S.delta A + S.delta B := by
  have hinc := S.delta_union_le h inter_subset_left B
  rw [union_eq_right.mpr inter_subset_right] at hinc
  linarith only [hinc]

/-- Over every field, the Euclidean patch formula supplies the remaining diagonal-rate condition
for a spectral space. The unconditional patch formula (without assuming affine-convex native
prices) remains open under #8623 and #21915. -/
theorem diagonalAxioms_of_patch {K Y : Type*} [Field K] [PseudoMetricSpace Y] [DecidableEq Y]
    (S : SpectralSpace K Y)
    (hpatch : ∀ (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k))), Convex ℝ C →
      ∀ e : EuclideanSpace ℝ (Fin k) → Y,
        (∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) →
        ∀ V : Finset (EuclideanSpace ℝ (Fin k)), V.Nonempty → ↑V ⊆ C →
          S.delta (V.image e) = Cslib.DiagonalRate.meanWidth V) :
    Cslib.DiagonalRate.Axioms S.delta :=
  ⟨fun _ _ _ hAB => S.delta_mono hAB, fun _ _ hAB => S.delta_submod hAB, hpatch⟩

end Cslib.PartyTensor.SpectralSpace
