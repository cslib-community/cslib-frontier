/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Planar and `d`-Dimensional Point–Line and Point–Hyperplane Incidence Geometry

Pure-mathematics incidence geometry underlying the Hopcroft, range-searching, and monotone-circuit
lower bounds in `CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound`:

1. **Field-polymorphic planar lines (`AffineLine2`) and Beck Two-Extremes Theorem
   (`beck_two_extremes_r2`, [Beck1983]):** quantitative threshold-free Beck dichotomy in `ℝ²`,
   derived directly from `Cslib.Incidence.richLines_card_le` via exact Abel summation and
   telescoping.
2. **Elekes rich-lattice tightness witnesses (`elekesRectPoints`, `elekesRectLines`,
   `elekesLatticePoints`, `elekesLatticeLines`, `elekesLattice_incidenceCount_eq`):** exact
   `Θ(|P|^(2/3) |L|^(2/3))` tightness for Szemerédi–Trotter on rectangular and square integer
   grids.
3. **All-field Reiman `K_{2,2}` bound ([Reiman1958]) and `AG(2, 47)` barrier
   (`reiman_pointLine_all_fields`, `ag2_reiman_eq`, `ag2_violates_real_szemerediTrotter_at_47`):**
   certifies that real Euclidean order/geometry is strictly necessary for exponent `4 / 3`.
4. **`d`-dimensional affine hyperplanes and `SatisfiesIncidenceBound`:** point–hyperplane incidence
   counts (`incidenceCountHd`, `incidenceIdxCount`), unconditional `ℝ²` discharge from
   `szemerediTrotter_incidences_le`, and the biclique size dichotomy
   `biclique_card_le_of_satisfiesIncidenceBound`.

## Main definitions

* `Cslib.Incidence.AffineLine2`, `Cslib.Incidence.AffineLine2.Contains`,
  `Cslib.Incidence.incidenceCount2`, `Cslib.Incidence.ag2Points`, `Cslib.Incidence.ag2Lines`:
  field-polymorphic affine lines and finite affine planes `AG(2, K)`.
* `Cslib.Incidence.lineThrough`, `Cslib.Incidence.connectingLines`,
  `Cslib.Incidence.maxCollinear`: connecting lines and maximum collinearity in `ℝ²`.
* `Cslib.Incidence.elekesRectPoints`, `Cslib.Incidence.elekesRectLines`,
  `Cslib.Incidence.elekesLatticePoints`, `Cslib.Incidence.elekesLatticeLines`: Elekes rich-lattice
  families.
* `Cslib.Incidence.AffineHyperplane`, `Cslib.Incidence.AffineHyperplane.Contains`,
  `Cslib.Incidence.toR2Vec`, `Cslib.Incidence.AffineLineR2.toHyperplane`,
  `Cslib.Incidence.incidenceCountHd`, `Cslib.Incidence.incidenceIdxCount`,
  `Cslib.Incidence.SatisfiesIncidenceBound`: `d`-dimensional affine hyperplanes and the pure-math
  incidence bound predicate.

## Main results

* `Cslib.Incidence.beck_two_extremes_r2`: quantitative threshold-free Beck Two-Extremes Theorem.
* `Cslib.Incidence.elekesLattice_incidenceCount_eq`: exact `Θ(|P|^(2/3) |L|^(2/3))` tightness.
* `Cslib.Incidence.reiman_pointLine_all_fields`, `Cslib.Incidence.ag2_reiman_eq`,
  `Cslib.Incidence.ag2_violates_real_szemerediTrotter_at_47`: all-field Reiman bound and `AG(2, 47)`
  real-vs-finite-field separation.
* `Cslib.Incidence.satisfiesIncidenceBound_r2_of_szemerediTrotter`: unconditional `d = 2` discharge
  of `SatisfiesIncidenceBound` from `szemerediTrotter_incidences_le`.
* `Cslib.Incidence.biclique_card_le_of_satisfiesIncidenceBound`: biclique size dichotomy for any
  hyperplane family satisfying `SatisfiesIncidenceBound`.

## Implementation notes

* `AffineLine2 K` mirrors `AffineLineR2` over an arbitrary field `K` and is bridged to
  `AffineLineR2` via `affineLineR2Equiv` and `affineLineR2Equiv_contains_iff`; planar two-point
  uniqueness `affineLineR2_eq_of_contains_two` is reused directly from
  `CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`.
* `satisfiesIncidenceBound_r2_of_szemerediTrotter` takes `[DecidableEq (AffineHyperplane 2)]` as
  an explicit typeclass parameter rather than embedding `letI` in the statement, keeping callers
  polymorphic over classical or constructive decidability.
* `card_offDiag_eq_mul_pred` factors out the repeated `S.offDiag.card = S.card * (S.card - 1)`
  identity shared between Beck's theorem and Reiman's bound.

## References

* [J. Beck, *On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in
  combinatorial geometry*][Beck1983].
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
-/

open scoped BigOperators

public section

namespace Cslib.Incidence

/-! ### Section 1: Field-polymorphic planar lines and Beck Two-Extremes in `ℝ²` -/

private theorem card_offDiag_eq_mul_pred {α : Type*} (S : Finset α) :
    S.offDiag.card = S.card * (S.card - 1) := by
  rw [Finset.offDiag_card]
  cases h : S.card with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]

/-- Affine line in `K × K` over any field `K`: non-vertical `y = slope * x + intercept` or
vertical `x = xCoord`. -/
inductive AffineLine2 (K : Type*) : Type _
  /-- Non-vertical line `y = slope * x + intercept`. -/
  | nonvert (slope intercept : K)
  /-- Vertical line `x = xCoord`. -/
  | vert (xCoord : K)
  deriving DecidableEq

section AffineLine2Basic

variable {K : Type*}

/-- Point–line incidence predicate over any field `K`. -/
@[expose] def AffineLine2.Contains [Ring K] (ℓ : AffineLine2 K) (p : K × K) : Prop :=
  match ℓ with
  | .nonvert m c => p.snd = m * p.fst + c
  | .vert x₀ => p.fst = x₀

/-- Decidability of `AffineLine2.Contains` when `K` has decidable equality. -/
instance AffineLine2.instDecidableContains [Ring K] [DecidableEq K]
    (ℓ : AffineLine2 K) (p : K × K) : Decidable (ℓ.Contains p) := by
  cases ℓ with
  | nonvert m c =>
    change Decidable (p.snd = m * p.fst + c)
    infer_instance
  | vert x₀ =>
    change Decidable (p.fst = x₀)
    infer_instance

/-- Over every field `K`, two distinct points determine at most one `AffineLine2 K`. -/
theorem affineLine2_eq_of_contains_two [Field K] {ℓ₁ ℓ₂ : AffineLine2 K}
    {p q : K × K} (hpq : p ≠ q)
    (h1p : ℓ₁.Contains p) (h1q : ℓ₁.Contains q)
    (h2p : ℓ₂.Contains p) (h2q : ℓ₂.Contains q) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | nonvert m₁ c₁ =>
    simp only [AffineLine2.Contains] at h1p h1q
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLine2.Contains] at h2p h2q
      have hne : p.fst ≠ q.fst := by
        intro hx
        apply hpq
        exact Prod.ext hx (by rw [h1p, h1q, hx])
      have hsub : (m₁ - m₂) * (p.fst - q.fst) = 0 := by
        calc (m₁ - m₂) * (p.fst - q.fst)
            = (m₁ * p.fst + c₁ - (m₂ * p.fst + c₂)) -
                (m₁ * q.fst + c₁ - (m₂ * q.fst + c₂)) := by ring
          _ = (p.snd - p.snd) - (q.snd - q.snd) := by rw [← h1p, ← h2p, ← h1q, ← h2q]
          _ = 0 := by ring
      have hm : m₁ = m₂ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne))
      have hc : c₁ = c₂ := by
        rw [hm] at h1p
        exact add_left_cancel (h1p.symm.trans h2p)
      rw [hm, hc]
    | vert x₂ =>
      simp only [AffineLine2.Contains] at h2p h2q
      exfalso
      apply hpq
      exact Prod.ext (h2p.trans h2q.symm) (by rw [h1p, h1q, h2p, h2q])
  | vert x₁ =>
    simp only [AffineLine2.Contains] at h1p h1q
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLine2.Contains] at h2p h2q
      exfalso
      apply hpq
      exact Prod.ext (h1p.trans h1q.symm) (by rw [h2p, h2q, h1p, h1q])
    | vert x₂ =>
      simp only [AffineLine2.Contains] at h2p
      rw [← h1p, h2p]

end AffineLine2Basic

/-- Equivalence between `AffineLineR2` and `AffineLine2 ℝ`. -/
@[expose] def affineLineR2Equiv : AffineLineR2 ≃ AffineLine2 ℝ where
  toFun
    | .nonvert m c => .nonvert m c
    | .vert x₀ => .vert x₀
  invFun
    | .nonvert m c => .nonvert m c
    | .vert x₀ => .vert x₀
  left_inv := by rintro (⟨m, c⟩ | x₀) <;> rfl
  right_inv := by rintro (⟨m, c⟩ | x₀) <;> rfl

/-- `affineLineR2Equiv` preserves point–line incidence. -/
theorem affineLineR2Equiv_contains_iff (ℓ : AffineLineR2) (p : ℝ × ℝ) :
    (affineLineR2Equiv ℓ).Contains p ↔ ℓ.Contains p := by
  cases ℓ with
  | nonvert m c =>
    simp [affineLineR2Equiv, AffineLine2.Contains, AffineLineR2.contains_nonvert_iff]
  | vert x₀ =>
    simp [affineLineR2Equiv, AffineLine2.Contains, AffineLineR2.contains_vert_iff]

/-- The affine line in `ℝ²` passing through points `p` and `q` (vertical when `p.fst = q.fst`). -/
@[expose] noncomputable def lineThrough (p q : ℝ × ℝ) : AffineLineR2 :=
  open scoped Classical in
  if p.fst = q.fst then AffineLineR2.vert p.fst
  else
    let m := (q.snd - p.snd) / (q.fst - p.fst)
    AffineLineR2.nonvert m (p.snd - m * p.fst)

/-- `lineThrough p q` contains `p`. -/
theorem lineThrough_contains_left (p q : ℝ × ℝ) : (lineThrough p q).Contains p := by
  classical
  unfold lineThrough
  split_ifs with hx
  · exact (AffineLineR2.contains_vert_iff p.fst p).mpr rfl
  · rw [AffineLineR2.contains_nonvert_iff]
    ring

/-- `lineThrough p q` contains `q`. -/
theorem lineThrough_contains_right (p q : ℝ × ℝ) : (lineThrough p q).Contains q := by
  classical
  unfold lineThrough
  split_ifs with hx
  · exact (AffineLineR2.contains_vert_iff p.fst q).mpr hx.symm
  · rw [AffineLineR2.contains_nonvert_iff]
    have hne : q.fst - p.fst ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    field_simp [hne]
    ring

/-- The finite set of affine lines determined by pairs of distinct points in `P`. -/
@[expose] noncomputable def connectingLines (P : Finset (ℝ × ℝ)) : Finset AffineLineR2 :=
  open scoped Classical in
  P.offDiag.image fun pq => lineThrough pq.fst pq.snd

/-- Membership characterization of `connectingLines`. -/
theorem mem_connectingLines_iff {P : Finset (ℝ × ℝ)} {ℓ : AffineLineR2} :
    ℓ ∈ connectingLines P ↔
      ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ℓ.Contains p ∧ ℓ.Contains q := by
  classical
  unfold connectingLines
  simp only [Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hne⟩, rfl⟩
    exact ⟨p, hp, q, hq, hne, lineThrough_contains_left p q, lineThrough_contains_right p q⟩
  · rintro ⟨p, hp, q, hq, hne, hlp, hlq⟩
    refine ⟨(p, q), ⟨hp, hq, hne⟩, ?_⟩
    exact affineLineR2_eq_of_contains_two hne
      (lineThrough_contains_left p q) (lineThrough_contains_right p q) hlp hlq

/-- Maximum number of points of `P` lying on any single line of `connectingLines P`. -/
@[expose] noncomputable def maxCollinear (P : Finset (ℝ × ℝ)) : ℕ :=
  open scoped Classical in
  (connectingLines P).sup fun ℓ => (P.filter fun p => ℓ.Contains p).card

/-- Every line in `connectingLines P` contains at most `maxCollinear P` points of `P`. -/
theorem card_filter_le_maxCollinear {P : Finset (ℝ × ℝ)} {ℓ : AffineLineR2}
    [DecidablePred ℓ.Contains] (hℓ : ℓ ∈ connectingLines P) :
    (P.filter fun p => ℓ.Contains p).card ≤ maxCollinear P := by
  classical
  unfold maxCollinear
  convert Finset.le_sup (f := fun ℓ' : AffineLineR2 => (P.filter fun p => ℓ'.Contains p).card) hℓ

/-- If `2 ≤ P.card`, then `connectingLines P` is nonempty and `2 ≤ maxCollinear P`. -/
theorem two_le_maxCollinear_of_two_le_card {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    2 ≤ maxCollinear P := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hℓ : lineThrough p q ∈ connectingLines P :=
    mem_connectingLines_iff.mpr
      ⟨p, hp, q, hq, hpq, lineThrough_contains_left p q, lineThrough_contains_right p q⟩
  have hsub : ({p, q} : Finset (ℝ × ℝ)) ⊆ P.filter fun r => (lineThrough p q).Contains r := by
    intro r hr
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hr with hrp | hr'
    · rw [hrp]
      exact ⟨hp, lineThrough_contains_left p q⟩
    · rw [Finset.mem_singleton.mp hr']
      exact ⟨hq, lineThrough_contains_right p q⟩
  have h2 : 2 ≤ (P.filter fun r => (lineThrough p q).Contains r).card := by
    calc 2 = ({p, q} : Finset (ℝ × ℝ)).card := (Finset.card_pair hpq).symm
      _ ≤ (P.filter fun r => (lineThrough p q).Contains r).card := Finset.card_le_card hsub
  exact h2.trans (card_filter_le_maxCollinear hℓ)

/-- Ordered-pair double counting over `connectingLines P`:
`|P| * (|P| - 1) = ∑ ℓ ∈ connectingLines P, r_ℓ * (r_ℓ - 1)`. -/
private theorem card_offDiag_eq_sum_connectingLines (P : Finset (ℝ × ℝ)) :
    P.card * (P.card - 1) =
      open scoped Classical in
      ∑ ℓ ∈ connectingLines P,
        (P.filter fun p => ℓ.Contains p).card *
          ((P.filter fun p => ℓ.Contains p).card - 1) := by
  classical
  have hfib : P.offDiag.card =
      ∑ ℓ ∈ connectingLines P,
        (P.offDiag.filter fun pq => lineThrough pq.fst pq.snd = ℓ).card :=
    Finset.card_eq_sum_card_fiberwise fun pq hpq => Finset.mem_image.mpr ⟨pq, hpq, rfl⟩
  rw [card_offDiag_eq_mul_pred P] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hset : (P.offDiag.filter fun pq => lineThrough pq.fst pq.snd = ℓ) =
      (P.filter fun p => ℓ.Contains p).offDiag := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hp, hq, hne⟩, rfl⟩
      exact ⟨⟨hp, lineThrough_contains_left p q⟩, ⟨hq, lineThrough_contains_right p q⟩, hne⟩
    · rintro ⟨⟨hp, hlp⟩, ⟨hq, hlq⟩, hne⟩
      refine ⟨⟨hp, hq, hne⟩, ?_⟩
      exact affineLineR2_eq_of_contains_two hne
        (lineThrough_contains_left p q) (lineThrough_contains_right p q) hlp hlq
  rw [hset, card_offDiag_eq_mul_pred]

/-- Exact Abel summation bound on `r * (r - 1)` above threshold `T` up to `K`. -/
private theorem mul_pred_le_abel_sum (T K r : ℕ) (hrK : r ≤ K) :
    r * (r - 1) ≤ T * (T - 1) +
      ∑ k ∈ Finset.Icc (T + 1) K, if k ≤ r then 2 * (k - 1) else 0 := by
  by_cases hrT : r ≤ T
  · have hle : r * (r - 1) ≤ T * (T - 1) :=
      Nat.mul_le_mul hrT (Nat.sub_le_sub_right hrT 1)
    omega
  · have hTr : T ≤ r := by omega
    have hind : ∀ m : ℕ, T ≤ m →
        m * (m - 1) = T * (T - 1) +
          ∑ k ∈ Finset.Icc (T + 1) m, 2 * (k - 1) := by
      intro m hTm
      induction m, hTm using Nat.le_induction with
      | base => simp
      | succ j hTj ih =>
        have hsplit : Finset.Icc (T + 1) (j + 1) = insert (j + 1) (Finset.Icc (T + 1) j) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : j + 1 ∉ Finset.Icc (T + 1) j := by simp
        rw [hsplit, Finset.sum_insert hnotmem, Nat.add_left_comm, ← ih]
        cases j with
        | zero => simp
        | succ t =>
          simp only [Nat.add_sub_cancel]
          ring
    have heq := hind r hTr
    have hsum_eq : ∑ k ∈ Finset.Icc (T + 1) K, (if k ≤ r then 2 * (k - 1) else 0) =
        ∑ k ∈ Finset.Icc (T + 1) r, 2 * (k - 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    omega

/-- Elementary telescoping sum bound:
`∑ k ∈ Icc (T + 1) K, 1 / (k - 1)^2 ≤ 1 / (T - 1)` for `2 ≤ T`. -/
private theorem sum_inv_sq_Icc_le (T K : ℕ) (hT : 2 ≤ T) :
    ∑ k ∈ Finset.Icc (T + 1) K, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((T : ℝ) - 1) := by
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  by_cases hTK : K < T + 1
  · have hempty : Finset.Icc (T + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · have htele : ∀ m : ℕ, T ≤ m →
        ∑ k ∈ Finset.Icc (T + 1) m,
          (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) =
            1 / ((T : ℝ) - 1) - 1 / ((m : ℝ) - 1) := by
      intro m hTm
      induction m, hTm using Nat.le_induction with
      | base => simp
      | succ j hTj ih =>
        have hsplit : Finset.Icc (T + 1) (j + 1) = insert (j + 1) (Finset.Icc (T + 1) j) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : j + 1 ∉ Finset.Icc (T + 1) j := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ih]
        push_cast
        ring
    have hstep : ∀ k ∈ Finset.Icc (T + 1) K,
        (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
      intro k hk
      have hk_lo : T + 1 ≤ k := (Finset.mem_Icc.mp hk).left
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have ha : (0 : ℝ) < (k : ℝ) - 2 := by linarith
      have hb : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hdiff : 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) =
          1 / (((k : ℝ) - 2) * ((k : ℝ) - 1)) := by
        field_simp [ha.ne', hb.ne']
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
      nlinarith
    have hsum_le := Finset.sum_le_sum hstep
    rw [htele K (by omega)] at hsum_le
    have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
      linarith
    have hinv_nn : (0 : ℝ) ≤ 1 / ((K : ℝ) - 1) := by positivity
    linarith

/-- **Quantitative Threshold-Free Beck Two-Extremes Theorem in `ℝ²`** ([Beck1983]):
for every finite point set `P : Finset (ℝ × ℝ)` with `2 ≤ P.card`, either at least `|P| / 48`
points are collinear, or `P` determines at least `|P|^2 / 9443328` distinct connecting lines.
Proved directly from `Cslib.Incidence.richLines_card_le` via exact Abel summation and
telescoping (zero dyadic rounding loss, no large-`n₀` threshold). -/
theorem beck_two_extremes_r2 (P : Finset (ℝ × ℝ)) (hP : 2 ≤ P.card) :
    P.card ≤ 48 * maxCollinear P ∨ P.card ^ 2 ≤ 9443328 * (connectingLines P).card := by
  classical
  by_cases hcol : P.card ≤ 48 * maxCollinear P
  · exact Or.inl hcol
  · right
    set L := connectingLines P
    set K := maxCollinear P
    set n := P.card
    let T : ℕ := 1537
    have hK_ge2 : 2 ≤ K := two_le_maxCollinear_of_two_le_card hP
    have h48K_lt : 48 * K < n := Nat.lt_of_not_ge hcol
    have hn12 : 12 ≤ n := by omega
    -- Phase 1: Abel summation on ordered pairs across `connectingLines P`
    have hpair_nat : n * (n - 1) ≤
        T * (T - 1) * L.card +
          ∑ k ∈ Finset.Icc (T + 1) K, 2 * (k - 1) * (richLines P L k).card := by
      rw [card_offDiag_eq_sum_connectingLines P]
      have hline_bound : ∀ ℓ ∈ L,
          (P.filter fun p => ℓ.Contains p).card *
            ((P.filter fun p => ℓ.Contains p).card - 1) ≤
          T * (T - 1) +
            ∑ k ∈ Finset.Icc (T + 1) K,
              if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0 :=
        fun ℓ hℓ => mul_pred_le_abel_sum T K _ (card_filter_le_maxCollinear hℓ)
      have hsum_step : ∑ ℓ ∈ L, (P.filter fun p => ℓ.Contains p).card *
            ((P.filter fun p => ℓ.Contains p).card - 1) ≤
          T * (T - 1) * L.card +
            ∑ k ∈ Finset.Icc (T + 1) K,
              ∑ ℓ ∈ L,
                if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0 := by
        calc
          ∑ ℓ ∈ L, (P.filter fun p => ℓ.Contains p).card *
              ((P.filter fun p => ℓ.Contains p).card - 1)
              ≤ ∑ ℓ ∈ L, (T * (T - 1) +
                  ∑ k ∈ Finset.Icc (T + 1) K,
                    if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0) :=
                Finset.sum_le_sum hline_bound
          _ = T * (T - 1) * L.card +
                ∑ k ∈ Finset.Icc (T + 1) K,
                  ∑ ℓ ∈ L,
                    if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm L.card,
                  Finset.sum_comm]
      refine hsum_step.trans_eq (congrArg (T * (T - 1) * L.card + ·) ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      refine congrArg (2 * (k - 1) * ·) (congrArg Finset.card ?_)
      ext ℓ
      rw [Finset.mem_filter, mem_richLines_iff]
    have hpair_real : (n : ℝ) * ((n : ℝ) - 1) ≤
        ((T * (T - 1) : ℕ) : ℝ) * (L.card : ℝ) +
          ∑ k ∈ Finset.Icc (T + 1) K,
            2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) := by
      have hcast : ((n * (n - 1) : ℕ) : ℝ) ≤
          ((T * (T - 1) * L.card +
            ∑ k ∈ Finset.Icc (T + 1) K, 2 * (k - 1) * (richLines P L k).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hpair_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hcast
      refine hcast.trans_eq (congrArg (((T * (T - 1) : ℕ) : ℝ) * (L.card : ℝ) + ·) ?_)
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := by
        have hlo := (Finset.mem_Icc.mp hk).left
        omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_ofNat, Nat.cast_one]
    -- Phase 2: Bound the high-richness tail via `richLines_card_le` and telescoping
    have hterm : ∀ k ∈ Finset.Icc (T + 1) K,
        2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          512 * (n : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) ^ 2) + 16 * (n : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by
        have hlo := (Finset.mem_Icc.mp hk).left
        omega
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hmul := mul_le_mul_of_nonneg_left (richLines_card_le P L hk2)
        (by linarith : (0 : ℝ) ≤ 2 * ((k : ℝ) - 1))
      refine hmul.trans_eq ?_
      field_simp [hk1_pos.ne']
      ring
    have hsum_rich : ∑ k ∈ Finset.Icc (T + 1) K,
        2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          512 * (n : ℝ) ^ 2 * (1 / ((T : ℝ) - 1)) + 16 * (n : ℝ) * (K : ℝ) := by
      have h1 := sum_inv_sq_Icc_le T K (by decide : 2 ≤ T)
      have hcard_le : (Finset.Icc (T + 1) K).card ≤ K := by
        rw [Nat.card_Icc]
        omega
      have hcard_r : ((Finset.Icc (T + 1) K).card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hcard_le
      have hsum_le : ∑ k ∈ Finset.Icc (T + 1) K,
            2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          512 * (n : ℝ) ^ 2 *
            (∑ k ∈ Finset.Icc (T + 1) K, (1 : ℝ) / ((k : ℝ) - 1) ^ 2) +
          ((Finset.Icc (T + 1) K).card : ℝ) * (16 * (n : ℝ)) := by
        calc
          ∑ k ∈ Finset.Icc (T + 1) K, 2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ)
              ≤ ∑ k ∈ Finset.Icc (T + 1) K,
                  (512 * (n : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) ^ 2) + 16 * (n : ℝ)) :=
                Finset.sum_le_sum hterm
          _ = 512 * (n : ℝ) ^ 2 *
                (∑ k ∈ Finset.Icc (T + 1) K, (1 : ℝ) / ((k : ℝ) - 1) ^ 2) +
              ((Finset.Icc (T + 1) K).card : ℝ) * (16 * (n : ℝ)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hpart1 : 512 * (n : ℝ) ^ 2 *
            (∑ k ∈ Finset.Icc (T + 1) K, (1 : ℝ) / ((k : ℝ) - 1) ^ 2) ≤
          512 * (n : ℝ) ^ 2 * (1 / ((T : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpart2 : ((Finset.Icc (T + 1) K).card : ℝ) * (16 * (n : ℝ)) ≤
          16 * (n : ℝ) * (K : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hcard_r (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ))
        linarith
      linarith
    -- Phase 3: Absorb the tail into `(2 / 3) * n^2` and solve for `|L|`
    have hK_real : (48 : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast h48K_lt.le
    have hn12_real : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    have hTmul_r : ((T * (T - 1) : ℕ) : ℝ) = 2360832 := by norm_num [T]
    have h1 : 512 * (n : ℝ) ^ 2 * (1 / ((T : ℝ) - 1)) = (1 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      norm_num [T]
      ring
    have h2 : 16 * (n : ℝ) * (K : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hK_real (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
    have hcomb : (n : ℝ) * ((n : ℝ) - 1) ≤
        (2360832 : ℝ) * (L.card : ℝ) + (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      rw [hTmul_r] at hpair_real
      linarith
    have hquad : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤
        (n : ℝ) * ((n : ℝ) - 1) - (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      have h12n : (12 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hn12_real (Nat.cast_nonneg n)
      linarith
    have hfinal_real : (n : ℝ) ^ 2 ≤ (9443328 : ℝ) * (L.card : ℝ) := by linarith
    have hfinal_cast : ((n ^ 2 : ℕ) : ℝ) ≤ ((9443328 * L.card : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hfinal_real
    exact Nat.cast_le.mp hfinal_cast

/-! ### Section 2: Elekes rich-lattice tightness witness and rectangular grids -/

/-- Rectangular integer lattice `[0, a) × [0, 2ab)` embedded in `ℝ²` (`2 * a ^ 2 * b` points). -/
@[expose] noncomputable def elekesRectPoints (a b : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range a ×ˢ Finset.range (2 * a * b)).image fun xy => ((xy.fst : ℝ), (xy.snd : ℝ))

/-- Rich integer lines `{y = u * x + v : 0 ≤ u < b, 0 ≤ v < a * b}` (`a * b ^ 2` lines). -/
@[expose] noncomputable def elekesRectLines (a b : ℕ) : Finset AffineLineR2 :=
  open scoped Classical in
  (Finset.range b ×ˢ Finset.range (a * b)).image fun uv =>
    AffineLineR2.nonvert (uv.fst : ℝ) (uv.snd : ℝ)

/-- Cardinality of `elekesRectPoints a b` is `2 * a ^ 2 * b`. -/
theorem card_elekesRectPoints (a b : ℕ) : (elekesRectPoints a b).card = 2 * a ^ 2 * b := by
  unfold elekesRectPoints
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
    ring
  · intro p q h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2)

/-- Cardinality of `elekesRectLines a b` is `a * b ^ 2`. -/
theorem card_elekesRectLines (a b : ℕ) : (elekesRectLines a b).card = a * b ^ 2 := by
  classical
  unfold elekesRectLines
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
    ring
  · intro p q h
    simp only [AffineLineR2.nonvert.injEq] at h
    exact Prod.ext (Nat.cast_injective h.left) (Nat.cast_injective h.right)

/-- Every line in `elekesRectLines a b` contains exactly `a` points of `elekesRectPoints a b`. -/
theorem elekesRect_line_card (a b : ℕ) {ℓ : AffineLineR2} (hℓ : ℓ ∈ elekesRectLines a b)
    [DecidablePred ℓ.Contains] :
    ((elekesRectPoints a b).filter fun p => ℓ.Contains p).card = a := by
  classical
  unfold elekesRectLines at hℓ
  rcases Finset.mem_image.mp hℓ with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  rw [Finset.mem_range] at hu hv
  have heq : (elekesRectPoints a b).filter
      (fun p => (AffineLineR2.nonvert (u : ℝ) (v : ℝ)).Contains p) =
      (Finset.range a).image fun x : ℕ => ((x : ℝ), ((u * x + v : ℕ) : ℝ)) := by
    ext ⟨px, py⟩
    rw [Finset.mem_filter, AffineLineR2.contains_nonvert_iff, elekesRectPoints]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨x, y⟩, ⟨hx, _⟩, hxy⟩, hline⟩
      rcases Prod.ext_iff.mp hxy with ⟨hpx, hpy⟩
      dsimp only at hpx hpy
      subst hpx hpy
      refine ⟨x, hx, Prod.ext rfl ?_⟩
      push_cast
      linarith
    · rintro ⟨x, hx, hxy⟩
      rcases Prod.ext_iff.mp hxy with ⟨hpx, hpy⟩
      dsimp only at hpx hpy
      subst hpx hpy
      refine ⟨⟨(x, u * x + v), ⟨hx, ?_⟩, rfl⟩, ?_⟩
      · have hux : u * x < b * a := Nat.mul_lt_mul'' hu hx
        nlinarith
      · push_cast
        ring
  rw [heq, Finset.card_image_of_injective, Finset.card_range]
  intro x₁ x₂ h
  exact Nat.cast_injective (Prod.ext_iff.mp h).left

/-- Total incidence count of the rectangular Elekes lattice is `a ^ 2 * b ^ 2`. -/
theorem elekesRect_incidenceCount (a b : ℕ) :
    incidenceCount (elekesRectPoints a b) (elekesRectLines a b) = a ^ 2 * b ^ 2 := by
  classical
  rw [incidenceCount_eq_sum_lines]
  have hsum : ∑ ℓ ∈ elekesRectLines a b,
      ((elekesRectPoints a b).filter fun p => ℓ.Contains p).card =
      ∑ _ℓ ∈ elekesRectLines a b, a :=
    Finset.sum_congr rfl fun ℓ hℓ => elekesRect_line_card a b hℓ
  rw [hsum, Finset.sum_const, smul_eq_mul, card_elekesRectLines]
  ring

/-- Square Elekes integer lattice points `[0, k) × [0, 2k²)` (`2 * k ^ 3` points). -/
@[expose] noncomputable def elekesLatticePoints (k : ℕ) : Finset (ℝ × ℝ) := elekesRectPoints k k

/-- Square Elekes rich lines `{y = a * x + b : 0 ≤ a < k, 0 ≤ b < k²}` (`k ^ 3` lines). -/
@[expose] noncomputable def elekesLatticeLines (k : ℕ) : Finset AffineLineR2 := elekesRectLines k k

/-- Cardinality of `elekesLatticePoints k` is `2 * k ^ 3`. -/
theorem card_elekesLatticePoints (k : ℕ) : (elekesLatticePoints k).card = 2 * k ^ 3 := by
  unfold elekesLatticePoints
  rw [card_elekesRectPoints]
  ring

/-- Cardinality of `elekesLatticeLines k` is `k ^ 3`. -/
theorem card_elekesLatticeLines (k : ℕ) : (elekesLatticeLines k).card = k ^ 3 := by
  unfold elekesLatticeLines
  rw [card_elekesRectLines]
  ring

/-- **Matching `Θ(|P|^(2/3) |L|^(2/3))` tightness of Szemerédi–Trotter** on `elekesLattice`
([SzemerediTrotter1983]; [Elekes1997]): `I(P_k, L_k) = k ^ 4` and
`4 * I(P_k, L_k) ^ 3 = |P_k| ^ 2 * |L_k| ^ 2` for every `k : ℕ`. -/
theorem elekesLattice_incidenceCount_eq (k : ℕ) :
    incidenceCount (elekesLatticePoints k) (elekesLatticeLines k) = k ^ 4 ∧
      4 * (incidenceCount (elekesLatticePoints k) (elekesLatticeLines k)) ^ 3 =
        (elekesLatticePoints k).card ^ 2 * (elekesLatticeLines k).card ^ 2 := by
  have hI : incidenceCount (elekesLatticePoints k) (elekesLatticeLines k) = k ^ 4 := by
    unfold elekesLatticePoints elekesLatticeLines
    rw [elekesRect_incidenceCount]
    ring
  refine ⟨hI, ?_⟩
  rw [hI, card_elekesLatticePoints, card_elekesLatticeLines]
  ring

/-! ### Section 3: All-field Reiman `K_{2,2}` bound and exact `AG(2, 47)` finite-field barrier -/

section ReimanAndAG2

variable {K : Type*}

/-- Point–line incidence count over an arbitrary field `K`. -/
@[expose] noncomputable def incidenceCount2 [Ring K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K)) : ℕ :=
  letI := Classical.propDecidable
  ((P ×ˢ L).filter fun pl => pl.snd.Contains pl.fst).card

/-- `incidenceCount2 P L` equals the sum of point counts per line `ℓ ∈ L`. -/
theorem incidenceCount2_eq_sum_lines [Ring K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K))
    [∀ (ℓ : AffineLine2 K) (p : K × K), Decidable (ℓ.Contains p)] :
    incidenceCount2 P L = ∑ ℓ ∈ L, (P.filter fun p => ℓ.Contains p).card := by
  classical
  unfold incidenceCount2
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl

/-- **All-field Reiman `K_{2,2}` incidence bound** ([Reiman1958]): over **every** field `K`,
every finite point set `P` and line set `L` satisfy
`I * (I - |L|) ≤ |L| * |P| * (|P| - 1)`. -/
theorem reiman_pointLine_all_fields [Field K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K)) :
    incidenceCount2 P L * (incidenceCount2 P L - L.card) ≤
      L.card * P.card * (P.card - 1) := by
  classical
  set I := incidenceCount2 P L
  set r : AffineLine2 K → ℕ := fun ℓ => (P.filter fun p => ℓ.Contains p).card
  have hI : I = ∑ ℓ ∈ L, r ℓ := incidenceCount2_eq_sum_lines P L
  -- Phase 1: Double-count ordered point pairs across `L`
  have hdisj : Set.PairwiseDisjoint (L : Set (AffineLine2 K))
      (fun ℓ => (P.filter fun p => ℓ.Contains p).offDiag) := by
    intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    exact hne (affineLine2_eq_of_contains_two h1.right.right h1.left.right h1.right.left.right
      h2.left.right h2.right.left.right)
  have hsub : L.biUnion (fun ℓ => (P.filter fun p => ℓ.Contains p).offDiag) ⊆ P.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨ℓ, _, h⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h ⊢
    exact ⟨h.left.left, h.right.left.left, h.right.right⟩
  have hpair : ∑ ℓ ∈ L, r ℓ * (r ℓ - 1) ≤ P.card * (P.card - 1) := by
    calc ∑ ℓ ∈ L, r ℓ * (r ℓ - 1)
        = ∑ ℓ ∈ L, ((P.filter fun p => ℓ.Contains p).offDiag).card :=
          Finset.sum_congr rfl fun ℓ _ => (card_offDiag_eq_mul_pred _).symm
      _ = (L.biUnion fun ℓ => (P.filter fun p => ℓ.Contains p).offDiag).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ P.offDiag.card := Finset.card_le_card hsub
      _ = P.card * (P.card - 1) := card_offDiag_eq_mul_pred P
  -- Phase 2: Cauchy–Schwarz on line degrees `r ℓ`
  have hsq_sum : ∑ ℓ ∈ L, r ℓ ^ 2 ≤ P.card * (P.card - 1) + I := by
    have hsplit : ∑ ℓ ∈ L, r ℓ ^ 2 = ∑ ℓ ∈ L, r ℓ * (r ℓ - 1) + ∑ ℓ ∈ L, r ℓ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      cases h : r ℓ with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [hsplit, ← hI]
    exact Nat.add_le_add_right hpair I
  have hcs : I ^ 2 ≤ L.card * ∑ ℓ ∈ L, r ℓ ^ 2 := by
    rw [hI]
    have hZ := sq_sum_le_card_mul_sum_sq (s := L) (f := fun ℓ => (r ℓ : ℤ))
    exact_mod_cast hZ
  have hI2 : I ^ 2 ≤ L.card * (P.card * (P.card - 1) + I) :=
    hcs.trans (Nat.mul_le_mul_left L.card hsq_sum)
  by_cases hle : I ≤ L.card
  · rw [Nat.sub_eq_zero_of_le hle, mul_zero]
    exact Nat.zero_le _
  · have hge : L.card ≤ I := Nat.le_of_not_ge hle
    have hmul_sub : I * (I - L.card) + I * L.card = I ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge, sq]
    nlinarith

end ReimanAndAG2

section FiniteAffinePlane

variable (K : Type*)

/-- All points of the affine plane `AG(2, K)` over a finite field `K`. -/
@[expose] def ag2Points [Fintype K] : Finset (K × K) := Finset.univ

/-- All affine lines of `AG(2, K)` over a finite field `K`. -/
@[expose] def ag2Lines [Fintype K] [DecidableEq K] : Finset (AffineLine2 K) :=
  (Finset.univ.image fun mc : K × K => AffineLine2.nonvert mc.fst mc.snd) ∪
    (Finset.univ.image AffineLine2.vert)

/-- Cardinality of `ag2Points K` is `(Fintype.card K) ^ 2`. -/
theorem card_ag2Points [Fintype K] :
    (ag2Points K).card = Fintype.card K ^ 2 := by
  simp [ag2Points, Fintype.card_prod, sq]

/-- Cardinality of `ag2Lines K` is `q ^ 2 + q`. -/
theorem card_ag2Lines [Fintype K] [DecidableEq K] :
    (ag2Lines K).card = Fintype.card K ^ 2 + Fintype.card K := by
  unfold ag2Lines
  have hdisj : Disjoint
      (Finset.univ.image fun mc : K × K => AffineLine2.nonvert mc.fst mc.snd)
      (Finset.univ.image AffineLine2.vert) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hnv_inj : Function.Injective (fun mc : K × K => AffineLine2.nonvert mc.fst mc.snd) := by
    intro a b h
    simp only [AffineLine2.nonvert.injEq] at h
    exact Prod.ext h.left h.right
  have hv_inj : Function.Injective (AffineLine2.vert (K := K)) := by
    intro a b h
    exact AffineLine2.vert.inj h
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hnv_inj,
    Finset.card_image_of_injective _ hv_inj]
  simp [Fintype.card_prod, sq]

/-- Incidence count of `AG(2, K)` is `q ^ 3 + q ^ 2`, attaining Reiman's bound with equality. -/
theorem ag2_reiman_eq [Field K] [Fintype K] [DecidableEq K] :
    incidenceCount2 (ag2Points K) (ag2Lines K) = Fintype.card K ^ 3 + Fintype.card K ^ 2 ∧
      incidenceCount2 (ag2Points K) (ag2Lines K) *
          (incidenceCount2 (ag2Points K) (ag2Lines K) - (ag2Lines K).card) =
        (ag2Lines K).card * (ag2Points K).card * ((ag2Points K).card - 1) := by
  have hline : ∀ ℓ ∈ ag2Lines K,
      ((ag2Points K).filter fun p => ℓ.Contains p).card = Fintype.card K := by
    intro ℓ _
    cases ℓ with
    | nonvert m c =>
      have heq : (ag2Points K).filter (fun p => (AffineLine2.nonvert m c).Contains p) =
          Finset.univ.image fun x : K => (x, m * x + c) := by
        ext ⟨x, y⟩
        rw [Finset.mem_filter, Finset.mem_image]
        simp [ag2Points, AffineLine2.Contains, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).left),
        Finset.card_univ]
    | vert x₀ =>
      have heq : (ag2Points K).filter (fun p => (AffineLine2.vert x₀).Contains p) =
          Finset.univ.image fun y : K => (x₀, y) := by
        ext ⟨x, y⟩
        rw [Finset.mem_filter, Finset.mem_image]
        simp [ag2Points, AffineLine2.Contains, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).right),
        Finset.card_univ]
  have hI : incidenceCount2 (ag2Points K) (ag2Lines K) =
      Fintype.card K ^ 3 + Fintype.card K ^ 2 := by
    rw [incidenceCount2_eq_sum_lines, Finset.sum_congr rfl hline, Finset.sum_const, smul_eq_mul,
      card_ag2Lines]
    ring
  refine ⟨hI, ?_⟩
  rw [hI, card_ag2Lines, card_ag2Points]
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq2 : 1 ≤ Fintype.card K ^ 2 := by nlinarith
  have hle : Fintype.card K ^ 2 + Fintype.card K ≤ Fintype.card K ^ 3 + Fintype.card K ^ 2 := by
    have : Fintype.card K ≤ Fintype.card K ^ 3 := by nlinarith
    omega
  zify [hq2, hle]
  ring

end FiniteAffinePlane

/-- **Exact `AG(2, 47)` finite-field barrier:** over `ZMod 47`, `AG(2, 47)` violates the real
Szemerédi–Trotter cube inequality `szemerediTrotter_incidences_le_cube`, proving that real
Euclidean order/geometry is strictly necessary for exponent `4 / 3`. -/
theorem ag2_violates_real_szemerediTrotter_at_47 :
    (32 : ℝ) * ((ag2Lines (ZMod 47)).card : ℝ) ^ 2 * ((ag2Points (ZMod 47)).card : ℝ) ^ 2 <
      ((incidenceCount2 (ag2Points (ZMod 47)) (ag2Lines (ZMod 47)) : ℝ) -
        (ag2Lines (ZMod 47)).card - 4 * (ag2Points (ZMod 47)).card) ^ 3 := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  have hP : (ag2Points (ZMod 47)).card = 47 ^ 2 := by
    rw [card_ag2Points, ZMod.card]
  have hL : (ag2Lines (ZMod 47)).card = 47 ^ 2 + 47 := by
    rw [card_ag2Lines, ZMod.card]
  have hI : incidenceCount2 (ag2Points (ZMod 47)) (ag2Lines (ZMod 47)) = 47 ^ 3 + 47 ^ 2 := by
    rw [(ag2_reiman_eq (ZMod 47)).left, ZMod.card]
  rw [hP, hL, hI]
  norm_num

/-! ### Section 4: `d`-dimensional affine hyperplanes and pure-math `SatisfiesIncidenceBound` -/

/-- Affine hyperplane `{x : Fin d → ℝ | ∑ c, normal c * x c = rhs}` in `ℝ^d`
(note: degenerate `normal = 0` tuples are permitted by this representation). -/
structure AffineHyperplane (d : ℕ) where
  /-- Normal vector in `ℝ^d`. -/
  normal : Fin d → ℝ
  /-- Right-hand-side scalar offset. -/
  rhs : ℝ

/-- Point–hyperplane incidence predicate in `ℝ^d`. -/
@[expose] def AffineHyperplane.Contains {d : ℕ} (h : AffineHyperplane d) (x : Fin d → ℝ) : Prop :=
  ∑ c : Fin d, h.normal c * x c = h.rhs

/-- Embed a point in `ℝ × ℝ` into `Fin 2 → ℝ`. -/
@[expose] def toR2Vec (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.fst, p.snd]

/-- Embed an `AffineLineR2` into `AffineHyperplane 2`:
`nonvert m c ↦ (-m) * x₀ + 1 * x₁ = c`, `vert x₀ ↦ 1 * x₀ + 0 * x₁ = x₀`. -/
@[expose] def AffineLineR2.toHyperplane : AffineLineR2 → AffineHyperplane 2
  | .nonvert m c => ⟨![-m, 1], c⟩
  | .vert x₀ => ⟨![1, 0], x₀⟩

/-- `toR2Vec` is injective. -/
theorem toR2Vec_injective : Function.Injective toR2Vec := by
  intro p q h
  have h0 : p.fst = q.fst := by simpa [toR2Vec] using congrFun h 0
  have h1 : p.snd = q.snd := by simpa [toR2Vec] using congrFun h 1
  exact Prod.ext h0 h1

/-- `AffineLineR2.toHyperplane` is injective. -/
theorem AffineLineR2.toHyperplane_injective : Function.Injective AffineLineR2.toHyperplane := by
  intro ℓ₁ ℓ₂ h
  cases ℓ₁ with
  | nonvert m₁ c₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      have hn : (![-m₁, 1] : Fin 2 → ℝ) = ![-m₂, 1] := congrArg AffineHyperplane.normal h
      have hr : c₁ = c₂ := congrArg AffineHyperplane.rhs h
      have hm : m₁ = m₂ := by
        have h0 := congrFun hn 0
        simp only [Matrix.cons_val_zero] at h0
        linarith
      rw [hm, hr]
    | vert x₂ =>
      have hn : (![-m₁, 1] : Fin 2 → ℝ) = ![1, 0] := congrArg AffineHyperplane.normal h
      have h1 := congrFun hn 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      norm_num at h1
  | vert x₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      have hn : (![1, 0] : Fin 2 → ℝ) = ![-m₂, 1] := congrArg AffineHyperplane.normal h
      have h1 := congrFun hn 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      norm_num at h1
    | vert x₂ =>
      have hr : x₁ = x₂ := congrArg AffineHyperplane.rhs h
      rw [hr]

/-- Hyperplane containment under `toHyperplane` and `toR2Vec` matches `AffineLineR2.Contains`. -/
theorem AffineLineR2.toHyperplane_contains_iff (ℓ : AffineLineR2) (p : ℝ × ℝ) :
    ℓ.toHyperplane.Contains (toR2Vec p) ↔ ℓ.Contains p := by
  cases ℓ with
  | nonvert m c =>
    rw [AffineHyperplane.Contains, AffineLineR2.toHyperplane, toR2Vec,
      AffineLineR2.contains_nonvert_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linarith
  | vert x₀ =>
    rw [AffineHyperplane.Contains, AffineLineR2.toHyperplane, toR2Vec,
      AffineLineR2.contains_vert_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]

section HyperplaneIncidences

variable {d n m : ℕ}

/-- Point–hyperplane incidence count on finite sets `P ⊆ ℝ^d` and `H ⊆ AffineHyperplane d`. -/
@[expose] noncomputable def incidenceCountHd
    (P : Finset (Fin d → ℝ)) (H : Finset (AffineHyperplane d)) : ℕ :=
  letI := Classical.propDecidable
  ((P ×ˢ H).filter fun ph => ph.snd.Contains ph.fst).card

/-- Indexed point–hyperplane incidence count on `P : Fin n → Fin d → ℝ` and
`H : Fin m → AffineHyperplane d`. -/
@[expose] noncomputable def incidenceIdxCount
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin m)).filter
    fun ij => (H ij.snd).Contains (P ij.fst)).card

/-- For injective `P` and `H`, `incidenceIdxCount P H` equals `incidenceCountHd` of their images. -/
theorem incidenceIdxCount_eq_incidenceCountHd
    (P : Fin n ↪ Fin d → ℝ) (H : Fin m ↪ AffineHyperplane d) :
    incidenceIdxCount P H = incidenceCountHd (Finset.univ.map P) (Finset.univ.map H) := by
  classical
  unfold incidenceIdxCount incidenceCountHd
  refine Finset.card_bij (fun (ij : Fin n × Fin m) _ => (P ij.fst, H ij.snd)) ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_filter] at hij ⊢
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨ij.fst, Finset.mem_univ _, rfl⟩,
      Finset.mem_map.mpr ⟨ij.snd, Finset.mem_univ _, rfl⟩⟩, hij.right⟩
  · intro ij₁ _ ij₂ _ heq
    rcases Prod.ext_iff.mp heq with ⟨hp, hh⟩
    exact Prod.ext (P.injective hp) (H.injective hh)
  · intro ph hph
    rw [Finset.mem_filter, Finset.mem_product] at hph
    rcases Finset.mem_map.mp hph.left.left with ⟨i, _, hi⟩
    rcases Finset.mem_map.mp hph.left.right with ⟨j, _, hj⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, ?_⟩, Prod.ext hi hj⟩
    rw [hi, hj]
    exact hph.right

/-- Pure-math `d`-dimensional point–hyperplane incidence bound (zero circuit, tree, or complexity
words): every sub-pair `U ⊆ P`, `V ⊆ H` has
`incidenceCountHd U V ≤ C₀ * (|U|^α * |V|^β + |U| + |V|)`. -/
@[expose] def SatisfiesIncidenceBound (P : Finset (Fin d → ℝ))
    (H : Finset (AffineHyperplane d)) (α β C₀ : ℝ) : Prop :=
  ∀ U ⊆ P, ∀ V ⊆ H,
    (incidenceCountHd U V : ℝ) ≤
      C₀ * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β + U.card + V.card)

/-- In `ℝ²`, `Cslib.Incidence.szemerediTrotter_incidences_le` unconditionally discharges
`SatisfiesIncidenceBound` with `α = 2 / 3`, `β = 2 / 3`, `C₀ = 4` for every finite point set `P`
and line set `L`. -/
theorem satisfiesIncidenceBound_r2_of_szemerediTrotter
    [DecidableEq (AffineHyperplane 2)]
    (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) :
    SatisfiesIncidenceBound (P.image toR2Vec) (L.image AffineLineR2.toHyperplane)
      (2 / 3 : ℝ) (2 / 3 : ℝ) 4 := by
  classical
  intro U hU V hV
  let P' : Finset (ℝ × ℝ) := P.filter fun p => toR2Vec p ∈ U
  let L' : Finset AffineLineR2 := L.filter fun ℓ => ℓ.toHyperplane ∈ V
  have hU_eq : U = P'.image toR2Vec := by
    ext x
    simp only [Finset.mem_image, P', Finset.mem_filter]
    constructor
    · intro hx
      rcases Finset.mem_image.mp (hU hx) with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp, hx⟩, rfl⟩
    · rintro ⟨p, ⟨_, hx⟩, rfl⟩
      exact hx
  have hV_eq : V = L'.image AffineLineR2.toHyperplane := by
    ext h
    simp only [Finset.mem_image, L', Finset.mem_filter]
    constructor
    · intro hh
      rcases Finset.mem_image.mp (hV hh) with ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, ⟨hℓ, hh⟩, rfl⟩
    · rintro ⟨ℓ, ⟨_, hh⟩, rfl⟩
      exact hh
  have hU_card : U.card = P'.card := by
    rw [hU_eq, Finset.card_image_of_injective _ toR2Vec_injective]
  have hV_card : V.card = L'.card := by
    rw [hV_eq, Finset.card_image_of_injective _ AffineLineR2.toHyperplane_injective]
  have hinc_eq : incidenceCountHd U V = incidenceCount P' L' := by
    rw [hU_eq, hV_eq, incidenceCount_eq_sum_lines]
    unfold incidenceCountHd
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm,
      Finset.sum_image (fun a _ b _ h => AffineLineR2.toHyperplane_injective h)]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.card_filter]
    symm
    refine Finset.card_bij (fun p _ => toR2Vec p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_image.mpr ⟨p, hp.left, rfl⟩,
        (AffineLineR2.toHyperplane_contains_iff ℓ p).mpr hp.right⟩
    · intro p₁ _ p₂ _ h
      exact toR2Vec_injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases Finset.mem_image.mp hx.left with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp,
        (AffineLineR2.toHyperplane_contains_iff ℓ p).mp hx.right⟩, rfl⟩
  rw [hinc_eq, hU_card, hV_card]
  have hst := szemerediTrotter_incidences_le P' L'
  have h32 : (32 : ℝ) ^ (1 / 3 : ℝ) ≤ 4 := by
    calc (32 : ℝ) ^ (1 / 3 : ℝ)
        ≤ ((4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((4 : ℝ) ^ (3 : ℕ)) ^ (((3 : ℕ) : ℝ)⁻¹) := by norm_num
      _ = 4 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  have hprod_nn : (0 : ℝ) ≤ (L'.card : ℝ) ^ (2 / 3 : ℝ) * (P'.card : ℝ) ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hL_nn : (0 : ℝ) ≤ L'.card := Nat.cast_nonneg _
  have hmul : (32 : ℝ) ^ (1 / 3 : ℝ) * (L'.card : ℝ) ^ (2 / 3 : ℝ) * (P'.card : ℝ) ^ (2 / 3 : ℝ) ≤
      4 * ((P'.card : ℝ) ^ (2 / 3 : ℝ) * (L'.card : ℝ) ^ (2 / 3 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right h32 hprod_nn
    linarith
  linarith

/-- Biclique size dichotomy from `SatisfiesIncidenceBound`: any complete bipartite subgraph
`U × V ⊆ I(P, H)` satisfies either `|U| ≤ max (4 * C₀) ((2 * C₀)^(1 / (1 - α)))` or
`|V| ≤ 4 * C₀`. -/
theorem biclique_card_le_of_satisfiesIncidenceBound
    {P : Finset (Fin d → ℝ)} {H : Finset (AffineHyperplane d)} {α β C₀ : ℝ}
    (hα : α < 1) (hβ : β < 1) (hC₀ : 0 < C₀)
    (hinc : SatisfiesIncidenceBound P H α β C₀)
    {U : Finset (Fin d → ℝ)} {V : Finset (AffineHyperplane d)}
    (hU : U ⊆ P) (hV : V ⊆ H)
    (hbic : ∀ p ∈ U, ∀ h ∈ V, h.Contains p) :
    (U.card : ℝ) ≤ max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α))) ∨ (V.card : ℝ) ≤ 4 * C₀ := by
  classical
  by_cases hu : (U.card : ℝ) ≤ 4 * C₀
  · exact Or.inl (hu.trans (le_max_left _ _))
  by_cases hv : (V.card : ℝ) ≤ 4 * C₀
  · exact Or.inr hv
  left
  have hu_gt : 4 * C₀ < (U.card : ℝ) := lt_of_not_ge hu
  have hv_gt : 4 * C₀ < (V.card : ℝ) := lt_of_not_ge hv
  have hu_pos : (0 : ℝ) < U.card := lt_trans (by positivity) hu_gt
  have hv_pos : (0 : ℝ) < V.card := lt_trans (by positivity) hv_gt
  have hv_ge1 : (1 : ℝ) ≤ V.card := by
    have hpos_nat : 0 < V.card := by exact_mod_cast hv_pos
    exact_mod_cast hpos_nat
  -- Phase 1: Absorb the linear `|U| + |V|` terms using `4 * C₀ < |U|, |V|`
  have hcount : incidenceCountHd U V = U.card * V.card := by
    unfold incidenceCountHd
    have hfilt : ((U ×ˢ V).filter fun ph => ph.snd.Contains ph.fst) = U ×ˢ V := by
      rw [Finset.filter_eq_self]
      intro ph hph
      rcases Finset.mem_product.mp hph with ⟨hp, hh⟩
      exact hbic ph.fst hp ph.snd hh
    rw [hfilt, Finset.card_product]
  have hbound := hinc U hU V hV
  rw [hcount, Nat.cast_mul] at hbound
  have hlin1 : C₀ * (U.card : ℝ) < (1 / 4 : ℝ) * (U.card : ℝ) * (V.card : ℝ) := by nlinarith
  have hlin2 : C₀ * (V.card : ℝ) < (1 / 4 : ℝ) * (U.card : ℝ) * (V.card : ℝ) := by nlinarith
  have hmid : (U.card : ℝ) * (V.card : ℝ) ≤
      (2 * C₀) * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) := by
    linarith
  -- Phase 2: Cancel `|U|^α * |V|^β` and invert the `1 - α` power
  have h1α_pos : 0 < 1 - α := by linarith
  have h1β_pos : 0 < 1 - β := by linarith
  have hu_split : (U.card : ℝ) = (U.card : ℝ) ^ (1 - α) * (U.card : ℝ) ^ α := by
    rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
  have hv_split : (V.card : ℝ) = (V.card : ℝ) ^ (1 - β) * (V.card : ℝ) ^ β := by
    rw [← Real.rpow_add hv_pos, sub_add_cancel, Real.rpow_one]
  have hfactor : ((U.card : ℝ) ^ (1 - α) * (V.card : ℝ) ^ (1 - β)) *
      ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) ≤
      (2 * C₀) * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) := by
    calc ((U.card : ℝ) ^ (1 - α) * (V.card : ℝ) ^ (1 - β)) *
            ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β)
        = ((U.card : ℝ) ^ (1 - α) * (U.card : ℝ) ^ α) *
            ((V.card : ℝ) ^ (1 - β) * (V.card : ℝ) ^ β) := by ring
      _ = (U.card : ℝ) * (V.card : ℝ) := by rw [← hu_split, ← hv_split]
      _ ≤ (2 * C₀) * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β) := hmid
  have hpow_pos : 0 < (U.card : ℝ) ^ α * (V.card : ℝ) ^ β :=
    mul_pos (Real.rpow_pos_of_pos hu_pos α) (Real.rpow_pos_of_pos hv_pos β)
  have hprod_le : (U.card : ℝ) ^ (1 - α) * (V.card : ℝ) ^ (1 - β) ≤ 2 * C₀ :=
    le_of_mul_le_mul_right hfactor hpow_pos
  have hv_rpow_ge1 : (1 : ℝ) ≤ (V.card : ℝ) ^ (1 - β) :=
    Real.one_le_rpow hv_ge1 h1β_pos.le
  have hu_rpow_le : (U.card : ℝ) ^ (1 - α) ≤ 2 * C₀ := by
    have hnn : 0 ≤ (U.card : ℝ) ^ (1 - α) := (Real.rpow_pos_of_pos hu_pos _).le
    nlinarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hu_pos _).le hu_rpow_le
    (by positivity : 0 ≤ 1 / (1 - α))
  rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel h1α_pos.ne', Real.rpow_one] at hrpow
  exact hrpow.trans (le_max_right _ _)

end HyperplaneIncidences

end Cslib.Incidence
