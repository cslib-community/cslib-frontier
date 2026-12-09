/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.OrderedTree
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.MatrixMult.Basic
public import CslibFrontier.Computability.Circuit.SumOfTerms.Basic
public import CslibFrontier.Computability.Circuit.SumOfTerms.Coverage
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point–Line and Point–Hyperplane Incidence Lower Bounds for Hopcroft's Problem and Range Searching

This module connects real planar and `d`-dimensional incidence geometry (built directly on
`Cslib.Incidence` from `CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`) to
canonical `Cslib.BSS.OrdAlgTree`, `Cslib.Circuits.SumOfTerms`, and `Cslib.Circuits.Monotone` lower
bounds:

1. **Threshold-free quantitative Beck Two-Extremes Theorem (`beck_two_extremes_r2`,
   [Beck1983]):** derived from `Cslib.Incidence.richLines_card_le` via exact Abel summation and
   algebraic telescoping (zero dyadic rounding loss, holding for all `P : Finset (ℝ × ℝ)` with
   `2 ≤ P.card`).
2. **Elekes rich-lattice tightness witness (`elekesLattice_incidenceCount_eq`):** matches the
   `Θ(|P|^(2/3) |L|^(2/3))` exponent of `szemerediTrotter_incidences_le` on `[0, k) × [0, 2k²)` and
   extends to rectangular grids `elekesRectPoints a b` / `elekesRectLines a b`.
3. **All-field Reiman `K_{2,2}` bound ([Reiman1958]) and `AG(2, 47)` barrier
   (`reiman_pointLine_all_fields`, `ag2_reiman_eq`, `ag2_violates_real_szemerediTrotter_at_47`):**
   over every field `K`, `I * (I - |L|) ≤ |L| * |P| * (|P| - 1)` with exact equality on `AG(2, K)`,
   while `AG(2, 47)` violates `szemerediTrotter_incidences_le_cube`, certifying necessity of real
   order/geometry.
4. **Erickson ([Erickson1996], §3) monochromatic sign-cover lower bound and leaf-cover-certified
   `Cslib.BSS.OrdAlgTree` wrapper (`hopcroft_signCover_work_ge_elekes`,
   `SignCoverCertifiedOrdAlgTree`, `signCoverCertifiedOrdAlgTree_leafWork_ge_elekes`,
   `nonempty_signCoverCertifiedOrdAlgTree`, `bicliqueCover_work_ge_of_incidenceBound`):**
   convex upper-envelope slope monotonicity yields `I_bdry(U, V) ≤ |U| + |V|` (constant `1`) on
   shifted Elekes lattices, proving the unconditional `k ^ 4 = Ω(n ^ (4 / 3))` Erickson §3
   combinatorial bound on `MonochromaticSignCover.work`. `SignCoverCertifiedOrdAlgTree` is a
   leaf-cover-certified `Cslib.BSS.OrdAlgTree` wrapper taking the monochromatic sign cover as a
   caller-supplied field (`leafRects`) independent of `tree.depth` and operational execution; it
   does not prove Erickson ([Erickson1996], §4, Theorem 4.2, Corollary 4.3) operational
   query-region partition-graph runtime extraction (`T_A = Ω(Φ)`), which remains an open
   formalization step. Paired with a general-`(d, n, m)` non-vacuity witness
   `nonempty_signCoverCertifiedOrdAlgTree` and an explicit `O(n log m)` fixed-line
   `OrdAlgTree.depth` upper bound separating monochromatic sign-cover work from fixed-line
   non-uniform `OrdAlgTree.depth`.
5. **Point-on-hyperplane and point-on-line incidence semigroup space–query tradeoffs on canonical
   `SumOfTerms` circuits (`hyperplaneSemigroupRange_tradeoff_of_incidenceBound`,
   `lineSemigroupRange_tradeoff_r2`):** transfers any pure-math `SatisfiesIncidenceBound` premise
   in `ℝ^d` to a space–query tradeoff for point-on-hyperplane incidence queries under
   `SumOfTerms.supportInterpretation` (distinct from orthogonal range searching), yielding
   unconditional `s * q ^ 3 = Ω(n ^ 2)` for point-on-line incidence queries in `ℝ²` (with `(P, H)`
   chosen after `(n, q)`).
6. **Unbounded-depth `Monotone` OR-circuit lower bound (`monotone_orCost_ge_of_k22Free`,
   `monotone_orCost_ge_incidence_sub_lines`, `monotone_orCost_ge_elekes`):** every unbounded-depth
   monotone circuit with `andCost = 0` computing the point–line incidence disjunctions requires at
   least `I(P, L) - m` OR gates (`k ^ 4 - k ^ 3 = Ω(n ^ (4 / 3))` on `elekesLattice`); the
   `andCost = 0` guard restricts to OR-only (rectifier) monotone circuits in the Nechiporuk–Jukna
   framework ([Nechiporuk1970]; [JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33; see also
   `CslibFrontier/Computability/Circuit/Rectifier/Basic.lean` for rectifier-circuit `OR(A)` lower
   bounds).

## Main definitions

* `Cslib.Incidence.lineThrough`, `Cslib.Incidence.connectingLines`,
  `Cslib.Incidence.maxCollinear`: connecting lines and maximum collinearity in `ℝ²`.
* `Cslib.Incidence.elekesRectPoints`, `Cslib.Incidence.elekesRectLines`,
  `Cslib.Incidence.elekesLatticePoints`, `Cslib.Incidence.elekesLatticeLines`: Elekes rich-lattice
  families.
* `Cslib.Incidence.AffineLine2`, `Cslib.Incidence.incidenceCount2`, `Cslib.Incidence.ag2Points`,
  `Cslib.Incidence.ag2Lines`: field-polymorphic affine lines and finite affine planes `AG(2, K)`.
* `Cslib.Incidence.AffineHyperplane`, `Cslib.Incidence.incidenceCountHd`,
  `Cslib.Incidence.incidenceIdxCount`, `Cslib.Incidence.SatisfiesIncidenceBound`: `d`-dimensional
  affine hyperplanes and the pure-math incidence bound predicate.
* `Cslib.Incidence.HopcroftCoord`, `Cslib.Incidence.hopcroftInput`,
  `Cslib.Incidence.HasIncidence`, `Cslib.Incidence.MonochromaticSignCover`,
  `Cslib.Incidence.SignCoverCertifiedOrdAlgTree`, `Cslib.Incidence.IncidenceBicliqueCover`:
  canonical `Cslib.BSS.OrdAlgTree` Hopcroft interface, Erickson §3 monochromatic sign-cover
  certificates, and leaf-cover-certified `OrdAlgTree` wrapper.

## Main results

* `Cslib.Incidence.beck_two_extremes_r2`: quantitative threshold-free Beck Two-Extremes Theorem.
* `Cslib.Incidence.elekesLattice_incidenceCount_eq`: exact `Θ(|P|^(2/3) |L|^(2/3))` tightness.
* `Cslib.Incidence.reiman_pointLine_all_fields`, `Cslib.Incidence.ag2_reiman_eq`,
  `Cslib.Incidence.ag2_violates_real_szemerediTrotter_at_47`: all-field Reiman bound and `AG(2, 47)`
  real-vs-finite-field separation.
* `Cslib.Incidence.satisfiesIncidenceBound_r2_of_szemerediTrotter`: unconditional `d = 2` discharge
  of `SatisfiesIncidenceBound` from `szemerediTrotter_incidences_le`.
* `Cslib.Incidence.hopcroft_signCover_work_ge_elekes`: unconditional `k ^ 4` (`Ω(n ^ (4 / 3))`)
  Erickson ([Erickson1996], §3) monochromatic sign-cover work lower bound.
* `Cslib.Incidence.signCoverCertifiedOrdAlgTree_leafWork_ge_elekes`,
  `Cslib.Incidence.nonempty_signCoverCertifiedOrdAlgTree`: leaf-cover-certified `OrdAlgTree`
  wrapper corollary (bounding caller-supplied `leafRects`, independent of `tree.depth`; Erickson §4
  Theorem 4.2 / Corollary 4.3 runtime extraction remains open) and general-`(d, n, m)`
  non-vacuity witness.
* `Cslib.Incidence.bicliqueCover_work_ge_of_incidenceBound`: `d`-dimensional pure-math premise
  transfer to incidence biclique / twin-slab cover work.
* `Cslib.Incidence.exists_fixedLines_ordAlgTree_depth_le`: `O(n * (Nat.log 2 (m ^ 2 + m) + 1))`
  fixed-line `OrdAlgTree.depth` upper bound separating monochromatic sign-cover work from
  fixed-line non-uniform `OrdAlgTree.depth`.
* `Cslib.Incidence.hyperplaneSemigroupRange_tradeoff_of_incidenceBound`,
  `Cslib.Incidence.lineSemigroupRange_tradeoff_r2`: canonical `SumOfTerms.supportInterpretation`
  point-on-hyperplane / point-on-line incidence semigroup space–query tradeoffs and unconditional
  `s * q ^ 3 = Ω(n ^ 2)` in `ℝ²` (with `(P, H)` chosen after `(n, q)`).
* `Cslib.Incidence.monotone_orCost_ge_of_k22Free`,
  `Cslib.Incidence.monotone_orCost_ge_incidence_sub_lines`,
  `Cslib.Incidence.monotone_orCost_ge_elekes`: unbounded-depth OR-gate lower bounds for
  `Cslib.Circuits.Monotone`.

## References

* [J. Beck, *On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in
  combinatorial geometry*][Beck1983].
* [B. Chazelle, *Lower bounds for orthogonal range searching: Part II. The arithmetic
  model*][Chazelle1990]; [B. Chazelle, *Lower bounds for off-line range searching*][Chazelle1997]
  (semigroup arithmetic-model background; Section 6 formalizes point-on-hyperplane / point-on-line
  incidence semigroup tradeoffs rather than orthogonal range searching).
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [J. Erickson, *New lower bounds for Hopcroft's problem*][Erickson1996], §3 (monochromatic
  sign-cover lower bound; §4 operational partitioning runtime extraction, Theorem 4.2 and
  Corollary 4.3, remains open under).
* [S. Jukna and I. Sergeev, *Complexity of Linear Boolean Operators*][JuknaSergeev2013], §3.3
  (Theorem 3.9, pp. 32–33).
* [E. I. Nechiporuk, *On the Topological Principles of Self-Correction*][Nechiporuk1970].
* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
* [L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*][Szekely1997].
* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
-/

open scoped BigOperators

public section

namespace Cslib.Incidence

/-! ### Section 1: Threshold-free quantitative Beck Two-Extremes Theorem in `ℝ²` -/

/-- Affine line in `K × K` over any field `K`: non-vertical `y = slope * x + intercept` or
vertical `x = xCoord`. -/
inductive AffineLine2 (K : Type*) : Type _
  /-- Non-vertical line `y = slope * x + intercept`. -/
  | nonvert (slope intercept : K)
  /-- Vertical line `x = xCoord`. -/
  | vert (xCoord : K)
  deriving DecidableEq

/-- Point–line incidence predicate over any field `K`. -/
@[expose] def AffineLine2.Contains {K : Type*} [Ring K] (ℓ : AffineLine2 K) (p : K × K) : Prop :=
  match ℓ with
  | .nonvert m c => p.snd = m * p.fst + c
  | .vert x₀ => p.fst = x₀

/-- Decidability of `AffineLine2.Contains` when `K` has decidable equality. -/
instance AffineLine2.instDecidableContains {K : Type*} [Ring K] [DecidableEq K]
    (ℓ : AffineLine2 K) (p : K × K) : Decidable (ℓ.Contains p) := by
  cases ℓ with
  | nonvert m c =>
    change Decidable (p.snd = m * p.fst + c)
    infer_instance
  | vert x₀ =>
    change Decidable (p.fst = x₀)
    infer_instance

/-- Over every field `K`, two distinct points determine at most one `AffineLine2 K`. -/
theorem affineLine2_eq_of_contains_two {K : Type*} [Field K] {ℓ₁ ℓ₂ : AffineLine2 K}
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

/-- Two distinct points in `ℝ²` determine a unique `AffineLineR2`. -/
theorem affineLineR2_eq_of_contains_two {ℓ₁ ℓ₂ : AffineLineR2} {p q : ℝ × ℝ} (hpq : p ≠ q)
    (h1p : ℓ₁.Contains p) (h1q : ℓ₁.Contains q)
    (h2p : ℓ₂.Contains p) (h2q : ℓ₂.Contains q) : ℓ₁ = ℓ₂ :=
  affineLineR2Equiv.injective <| affineLine2_eq_of_contains_two hpq
    ((affineLineR2Equiv_contains_iff ℓ₁ p).mpr h1p)
    ((affineLineR2Equiv_contains_iff ℓ₁ q).mpr h1q)
    ((affineLineR2Equiv_contains_iff ℓ₂ p).mpr h2p)
    ((affineLineR2Equiv_contains_iff ℓ₂ q).mpr h2q)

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
        (P.offDiag.filter fun pq => lineThrough pq.fst pq.snd = ℓ).card := by
    refine Finset.card_eq_sum_card_fiberwise fun pq hpq => ?_
    exact Finset.mem_image.mpr ⟨pq, hpq, rfl⟩
  rw [Finset.offDiag_card] at hfib
  have hmul : P.card * P.card - P.card = P.card * (P.card - 1) := by
    cases h : P.card with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  rw [hmul] at hfib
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
  rw [hset, Finset.offDiag_card]
  cases h : (P.filter fun p => ℓ.Contains p).card with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]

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
      | base =>
        simp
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
    have hsub : Finset.Icc (T + 1) r ⊆ Finset.Icc (T + 1) K :=
      Finset.Icc_subset_Icc_right hrK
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
      | base =>
        simp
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
    have hT_eq : T = 1537 := rfl
    have hK_ge2 : 2 ≤ K := two_le_maxCollinear_of_two_le_card hP
    have h48K_lt : 48 * K < n := Nat.lt_of_not_ge hcol
    have hn12 : 12 ≤ n := by omega
    -- Abel summation on each line `ℓ ∈ L`
    have hpair_nat : n * (n - 1) ≤
        T * (T - 1) * L.card +
          ∑ k ∈ Finset.Icc (T + 1) K, 2 * (k - 1) * (richLines P L k).card := by
      rw [card_offDiag_eq_sum_connectingLines P]
      have hline_bound : ∀ ℓ ∈ L,
          (P.filter fun p => ℓ.Contains p).card *
            ((P.filter fun p => ℓ.Contains p).card - 1) ≤
          T * (T - 1) +
            ∑ k ∈ Finset.Icc (T + 1) K,
              if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0 := by
        intro ℓ hℓ
        exact mul_pred_le_abel_sum T K _ (card_filter_le_maxCollinear hℓ)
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
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).left; omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_ofNat, Nat.cast_one]
    -- Apply `richLines_card_le` termwise
    have hterm : ∀ k ∈ Finset.Icc (T + 1) K,
        2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          512 * (n : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) ^ 2) + 16 * (n : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).left; omega
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hrich := richLines_card_le P L hk2
      have hmul := mul_le_mul_of_nonneg_left hrich (by linarith : (0 : ℝ) ≤ 2 * ((k : ℝ) - 1))
      refine hmul.trans_eq ?_
      field_simp [hk1_pos.ne']
      ring
    have hsum_rich : ∑ k ∈ Finset.Icc (T + 1) K,
        2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          512 * (n : ℝ) ^ 2 * (1 / ((T : ℝ) - 1)) + 16 * (n : ℝ) * (K : ℝ) := by
      have h1 := sum_inv_sq_Icc_le T K (by rw [hT_eq]; decide : 2 ≤ T)
      have hcard_le : (Finset.Icc (T + 1) K).card ≤ K := by
        rw [Nat.card_Icc]; omega
      have hcard_r : ((Finset.Icc (T + 1) K).card : ℝ) ≤ (K : ℝ) :=
        Nat.cast_le.mpr hcard_le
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
    have hK_real : (48 : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast h48K_lt.le
    have hn12_real : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    have hT_r : (T : ℝ) = 1537 := by rw [hT_eq]; norm_num
    have hTmul_nat : T * (T - 1) = 2360832 := by rw [hT_eq]
    have hTmul_r : ((T * (T - 1) : ℕ) : ℝ) = 2360832 := by rw [hTmul_nat]; norm_num
    have h1 : 512 * (n : ℝ) ^ 2 * (1 / ((T : ℝ) - 1)) = (1 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      rw [hT_r]; ring
    have h2 : 16 * (n : ℝ) * (K : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := mul_le_mul_of_nonneg_left hK_real hn_nn
      linarith
    have hcomb : (n : ℝ) * ((n : ℝ) - 1) ≤
        (2360832 : ℝ) * (L.card : ℝ) + (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      rw [hTmul_r] at hpair_real
      linarith
    have hquad : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤
        (n : ℝ) * ((n : ℝ) - 1) - (2 / 3 : ℝ) * (n : ℝ) ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h12n : (12 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hn12_real hn_nn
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
    simp only [Finset.mem_filter, elekesRectPoints, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, AffineLineR2.contains_nonvert_iff]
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
      · push_cast; ring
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

/-- Point–line incidence count over an arbitrary field `K`. -/
@[expose] noncomputable def incidenceCount2 {K : Type*} [Ring K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K)) : ℕ :=
  letI := Classical.propDecidable
  ((P ×ˢ L).filter fun pl => pl.snd.Contains pl.fst).card

/-- `incidenceCount2 P L` equals the sum of point counts per line `ℓ ∈ L`. -/
theorem incidenceCount2_eq_sum_lines {K : Type*} [Ring K]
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
theorem reiman_pointLine_all_fields {K : Type*} [Field K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K)) :
    incidenceCount2 P L * (incidenceCount2 P L - L.card) ≤
      L.card * P.card * (P.card - 1) := by
  classical
  set I := incidenceCount2 P L
  set r : AffineLine2 K → ℕ := fun ℓ => (P.filter fun p => ℓ.Contains p).card
  have hI : I = ∑ ℓ ∈ L, r ℓ := incidenceCount2_eq_sum_lines P L
  -- Pairwise disjointness of `(P.filter ℓ.Contains).offDiag` across `ℓ ∈ L`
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
  have hoff_card : ∀ S : Finset (K × K), S.offDiag.card = S.card * (S.card - 1) := by
    intro S
    rw [Finset.offDiag_card]
    cases h : S.card with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hpair : ∑ ℓ ∈ L, r ℓ * (r ℓ - 1) ≤ P.card * (P.card - 1) := by
    calc ∑ ℓ ∈ L, r ℓ * (r ℓ - 1)
        = ∑ ℓ ∈ L, ((P.filter fun p => ℓ.Contains p).offDiag).card :=
          Finset.sum_congr rfl fun ℓ _ => (hoff_card _).symm
      _ = (L.biUnion fun ℓ => (P.filter fun p => ℓ.Contains p).offDiag).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ P.offDiag.card := Finset.card_le_card hsub
      _ = P.card * (P.card - 1) := hoff_card P
  have hsq_sum : ∑ ℓ ∈ L, r ℓ ^ 2 ≤ P.card * (P.card - 1) + I := by
    have hsplit : ∑ ℓ ∈ L, r ℓ ^ 2 = ∑ ℓ ∈ L, r ℓ * (r ℓ - 1) + ∑ ℓ ∈ L, r ℓ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      cases h : r ℓ with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hsplit, ← hI]
    exact Nat.add_le_add_right hpair I
  -- Cauchy–Schwarz in `ℕ`: `I^2 ≤ |L| * ∑ r_ℓ^2`
  have hcs : I ^ 2 ≤ L.card * ∑ ℓ ∈ L, r ℓ ^ 2 := by
    rw [hI]
    simpa only [sq] using
      (sq_sum_le_card_mul_sum_sq (s := L) (f := fun ℓ => (r ℓ : ℤ)) |> fun h =>
        (by exact_mod_cast h : (∑ ℓ ∈ L, r ℓ) ^ 2 ≤ L.card * ∑ ℓ ∈ L, r ℓ ^ 2))
  have hI2 : I ^ 2 ≤ L.card * (P.card * (P.card - 1) + I) :=
    hcs.trans (Nat.mul_le_mul_left L.card hsq_sum)
  by_cases hle : I ≤ L.card
  · rw [Nat.sub_eq_zero_of_le hle, mul_zero]
    exact Nat.zero_le _
  · have hge : L.card ≤ I := Nat.le_of_not_ge hle
    have hmul_sub : I * (I - L.card) + I * L.card = I ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge, sq]
    nlinarith

/-- All points of the affine plane `AG(2, K)` over a finite field `K`. -/
@[expose] def ag2Points (K : Type*) [Fintype K] : Finset (K × K) := Finset.univ

/-- All affine lines of `AG(2, K)` over a finite field `K`. -/
@[expose] def ag2Lines (K : Type*) [Fintype K] [DecidableEq K] : Finset (AffineLine2 K) :=
  (Finset.univ.image fun mc : K × K => AffineLine2.nonvert mc.fst mc.snd) ∪
    (Finset.univ.image AffineLine2.vert)

/-- Cardinality of `ag2Points K` is `(Fintype.card K) ^ 2`. -/
theorem card_ag2Points (K : Type*) [Fintype K] :
    (ag2Points K).card = Fintype.card K ^ 2 := by
  simp [ag2Points, Fintype.card_prod, sq]

/-- Cardinality of `ag2Lines K` is `q ^ 2 + q`. -/
theorem card_ag2Lines (K : Type*) [Fintype K] [DecidableEq K] :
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
  rw [Finset.card_union_of_disjoint hdisj]
  rw [Finset.card_image_of_injective _ (fun a b h => by
    simp only [AffineLine2.nonvert.injEq] at h
    exact Prod.ext h.left h.right)]
  rw [Finset.card_image_of_injective _ (fun a b h => by
    simp only [AffineLine2.vert.injEq] at h; exact h)]
  simp [Fintype.card_prod, sq]

/-- Incidence count of `AG(2, K)` is `q ^ 3 + q ^ 2`, attaining Reiman's bound with equality. -/
theorem ag2_reiman_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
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
        simp only [ag2Points, Finset.mem_univ, true_and, AffineLine2.Contains,
          Prod.mk.injEq, exists_eq_left', eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).left),
        Finset.card_univ]
    | vert x₀ =>
      have heq : (ag2Points K).filter (fun p => (AffineLine2.vert x₀).Contains p) =
          Finset.univ.image fun y : K => (x₀, y) := by
        ext ⟨x, y⟩
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [ag2Points, Finset.mem_univ, true_and, AffineLine2.Contains,
          Prod.mk.injEq, exists_eq_right', eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).right),
        Finset.card_univ]
  have hI : incidenceCount2 (ag2Points K) (ag2Lines K) =
      Fintype.card K ^ 3 + Fintype.card K ^ 2 := by
    rw [incidenceCount2_eq_sum_lines]
    rw [Finset.sum_congr rfl hline, Finset.sum_const, smul_eq_mul, card_ag2Lines]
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

/-- Point–hyperplane incidence count on finite sets `P ⊆ ℝ^d` and `H ⊆ AffineHyperplane d`. -/
@[expose] noncomputable def incidenceCountHd {d : ℕ}
    (P : Finset (Fin d → ℝ)) (H : Finset (AffineHyperplane d)) : ℕ :=
  letI := Classical.propDecidable
  ((P ×ˢ H).filter fun ph => ph.snd.Contains ph.fst).card

/-- Indexed point–hyperplane incidence count on `P : Fin n → Fin d → ℝ` and
`H : Fin m → AffineHyperplane d`. -/
@[expose] noncomputable def incidenceIdxCount {d n m : ℕ}
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin m)).filter
    fun ij => (H ij.snd).Contains (P ij.fst)).card

/-- For injective `P` and `H`, `incidenceIdxCount P H` equals `incidenceCountHd` of their images. -/
theorem incidenceIdxCount_eq_incidenceCountHd {d n m : ℕ}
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
@[expose] def SatisfiesIncidenceBound {d : ℕ} (P : Finset (Fin d → ℝ))
    (H : Finset (AffineHyperplane d)) (α β C₀ : ℝ) : Prop :=
  ∀ U ⊆ P, ∀ V ⊆ H,
    (incidenceCountHd U V : ℝ) ≤
      C₀ * ((U.card : ℝ) ^ α * (V.card : ℝ) ^ β + U.card + V.card)

/-- In `ℝ²`, `Cslib.Incidence.szemerediTrotter_incidences_le` unconditionally discharges
`SatisfiesIncidenceBound` with `α = 2 / 3`, `β = 2 / 3`, `C₀ = 4` for every finite point set `P`
and line set `L`. -/
theorem satisfiesIncidenceBound_r2_of_szemerediTrotter
    (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) :
    letI := Classical.decEq (AffineHyperplane 2)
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
    have h1 : (32 : ℝ) ≤ (4 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 32) h1
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h3 : ((4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
    linarith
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
theorem biclique_card_le_of_satisfiesIncidenceBound {d : ℕ}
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
  have hcount : incidenceCountHd U V = U.card * V.card := by
    unfold incidenceCountHd
    have hfilt : (letI := Classical.propDecidable;
        (U ×ˢ V).filter fun ph => ph.snd.Contains ph.fst) = U ×ˢ V := by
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

/-! ### Section 5: Erickson §3 monochromatic sign-cover bounds and certified `OrdAlgTree` wrapper -/

/-- Input coordinate index for Hopcroft's problem on `n` points and `m` hyperplanes in `ℝ^d`. -/
inductive HopcroftCoord (d n m : ℕ) : Type
  /-- Coordinate `c` of point `i`. -/
  | pt (i : Fin n) (c : Fin d)
  /-- Coordinate `c` of the normal vector of hyperplane `j`. -/
  | normal (j : Fin m) (c : Fin d)
  /-- Right-hand-side offset of hyperplane `j`. -/
  | rhs (j : Fin m)
  deriving DecidableEq

/-- Canonical input vector `HopcroftCoord d n m → ℝ` for `Cslib.BSS.OrdAlgTree`. -/
@[expose] def hopcroftInput {d n m : ℕ} (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) : HopcroftCoord d n m → ℝ
  | .pt i c => P i c
  | .normal j c => (H j).normal c
  | .rhs j => (H j).rhs

/-- Hopcroft incidence decision predicate: some point `P i` lies on some hyperplane `H j`. -/
@[expose] def HasIncidence {d n m : ℕ} (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) : Prop :=
  ∃ (i : Fin n) (j : Fin m), (H j).Contains (P i)

/-- Execute a canonical `Cslib.BSS.OrdAlgTree` from computed values `vals`, returning both its
leaf output and the root-to-leaf branch path `List Bool` identifying the reached leaf. -/
@[expose] noncomputable def ordTreeLeafPath {σ α : Type*} (x : σ → ℝ) (vals : List ℝ) :
    Cslib.BSS.OrdAlgTree ℝ σ α → Option (α × List Bool)
  | .leaf out => some (out, [])
  | .comp .add a b next =>
      ordTreeLeafPath x (vals ++ [a.eval x vals + b.eval x vals]) next
  | .comp .sub a b next =>
      ordTreeLeafPath x (vals ++ [a.eval x vals - b.eval x vals]) next
  | .comp .mul a b next =>
      ordTreeLeafPath x (vals ++ [a.eval x vals * b.eval x vals]) next
  | .comp .div a b next =>
      open scoped Classical in
      let bv := b.eval x vals
      if bv = 0 then none
      else ordTreeLeafPath x (vals ++ [a.eval x vals / bv]) next
  | .branch k v yes no =>
      open scoped Classical in
      if Cslib.BSS.BranchSem.branchPred k (v.eval x vals) then
        (ordTreeLeafPath x vals yes).map fun p => (p.fst, true :: p.snd)
      else
        (ordTreeLeafPath x vals no).map fun p => (p.fst, false :: p.snd)

/-- The output projected from `ordTreeLeafPath` agrees with `Cslib.BSS.AlgTree.evalFrom`. -/
theorem ordTreeLeafPath_fst_eq_evalFrom {σ α : Type*} (T : Cslib.BSS.OrdAlgTree ℝ σ α)
    (x : σ → ℝ) (vals : List ℝ) :
    (ordTreeLeafPath x vals T).map Prod.fst = T.evalFrom x vals := by
  induction T generalizing vals with
  | leaf out =>
    rw [ordTreeLeafPath, Cslib.BSS.AlgTree.evalFrom_leaf]
    rfl
  | comp op a b next ih =>
    cases op with
    | add =>
      rw [ordTreeLeafPath, Cslib.BSS.AlgTree.evalFrom_comp_add]
      exact ih _
    | sub =>
      rw [ordTreeLeafPath, Cslib.BSS.AlgTree.evalFrom_comp_sub]
      exact ih _
    | mul =>
      rw [ordTreeLeafPath, Cslib.BSS.AlgTree.evalFrom_comp_mul]
      exact ih _
    | div =>
      classical
      rw [ordTreeLeafPath, Cslib.BSS.AlgTree.evalFrom_comp_div]
      dsimp only
      split_ifs with h0
      · rfl
      · exact ih _
  | branch k v yes no ihY ihN =>
    classical
    rw [ordTreeLeafPath, Cslib.BSS.AlgTree.evalFrom_branch]
    split_ifs with hb
    · rw [Option.map_map]
      exact ihY vals
    · rw [Option.map_map]
      exact ihN vals

/-- An index-space rectangle `pts × hyps ⊆ Fin n × Fin m`. -/
structure IndexRect (n m : ℕ) where
  /-- Point indices in the rectangle. -/
  pts : Finset (Fin n)
  /-- Hyperplane indices in the rectangle. -/
  hyps : Finset (Fin m)

/-- Strict-sign monochromatic rectangle cover certifying Hopcroft non-incidence on `(P, H)`
([Erickson1996], §3, combinatorial monochromatic-cover work `Φ(P, H)`). -/
structure MonochromaticSignCover {d n m : ℕ} (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) where
  /-- Number of monochromatic rectangles in the cover. -/
  numRects : ℕ
  /-- Point index subset of each rectangle. -/
  ptsRect : Fin numRects → Finset (Fin n)
  /-- Hyperplane index subset of each rectangle. -/
  hypRect : Fin numRects → Finset (Fin m)
  /-- Every point–hyperplane index pair `(i, j)` is covered by at least one rectangle. -/
  covers_all : ∀ i : Fin n, ∀ j : Fin m, ∃ t : Fin numRects, i ∈ ptsRect t ∧ j ∈ hypRect t
  /-- Every rectangle is strictly positive or strictly negative with respect to `(P, H)`. -/
  monochromatic : ∀ t : Fin numRects,
    (∀ i ∈ ptsRect t, ∀ j ∈ hypRect t, (H j).rhs < ∑ c, (H j).normal c * P i c) ∨
    (∀ i ∈ ptsRect t, ∀ j ∈ hypRect t, ∑ c, (H j).normal c * P i c < (H j).rhs)

/-- Total partition-cover work `∑ t, (|U_t| + |V_t|)` of a `MonochromaticSignCover`. -/
@[expose] def MonochromaticSignCover.work {d n m : ℕ} {P : Fin n → Fin d → ℝ}
    {H : Fin m → AffineHyperplane d} (C : MonochromaticSignCover P H) : ℕ :=
  ∑ t : Fin C.numRects, ((C.ptsRect t).card + (C.hypRect t).card)

/-- A leaf-cover-certified `Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool` wrapper for
Hopcroft's problem: it pairs a canonical decision tree deciding `HasIncidence` with a
caller-supplied monochromatic sign cover `leafRects π` at every rejecting leaf `π`, completely
independent of `tree.depth` and operational execution. This wrapper does not formalize an
operational Erickson ([Erickson1996], §4) query-region partitioning algorithm or prove
Theorem 4.2 / Corollary 4.3 runtime extraction (`T_A = Ω(Φ)`), which remains an open
formalization step. -/
structure SignCoverCertifiedOrdAlgTree (d n m : ℕ) where
  /-- Underlying canonical ordered algebraic decision tree. -/
  tree : Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool
  /-- `tree` decides Hopcroft's incidence problem on all `(P, H)`. -/
  decides : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d),
    tree.eval (hopcroftInput P H) =
      some (open scoped Classical in decide (HasIncidence P H))
  /-- Caller-supplied monochromatic cover rectangles associated to each leaf path `π`. -/
  leafRects : List Bool → List (IndexRect n m)
  /-- On every non-incident input reaching leaf path `π`, `leafRects π` covers `Fin n × Fin m`. -/
  leaf_covers : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) (π : List Bool),
    ordTreeLeafPath (hopcroftInput P H) [] tree = some (false, π) →
    ∀ i : Fin n, ∀ j : Fin m, ∃ r ∈ leafRects π, i ∈ r.pts ∧ j ∈ r.hyps
  /-- On every non-incident input reaching leaf path `π`, each rectangle in `leafRects π` is
  strictly sign-monochromatic. -/
  leaf_monochromatic : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) (π : List Bool),
    ordTreeLeafPath (hopcroftInput P H) [] tree = some (false, π) →
    ∀ r ∈ leafRects π,
      (∀ i ∈ r.pts, ∀ j ∈ r.hyps, (H j).rhs < ∑ c, (H j).normal c * P i c) ∨
      (∀ i ∈ r.pts, ∀ j ∈ r.hyps, ∑ c, (H j).normal c * P i c < (H j).rhs)

/-- Total monochromatic cover work of the caller-supplied rectangles `leafRects π` at leaf path
`π` of a `SignCoverCertifiedOrdAlgTree` (independent of `tree.depth`). -/
@[expose] def SignCoverCertifiedOrdAlgTree.leafWork {d n m : ℕ}
    (A : SignCoverCertifiedOrdAlgTree d n m) (π : List Bool) : ℕ :=
  ((A.leafRects π).map fun r => r.pts.card + r.hyps.card).sum

/-- Every non-incident input `(P, H)` reaches a unique rejecting leaf `π` of `A.tree` and unboxes
its caller-supplied `leafRects π` as a `MonochromaticSignCover P H` with work `A.leafWork π`. -/
theorem SignCoverCertifiedOrdAlgTree.extract_signCover {d n m : ℕ}
    (A : SignCoverCertifiedOrdAlgTree d n m)
    {P : Fin n → Fin d → ℝ} {H : Fin m → AffineHyperplane d}
    (hno : ¬ HasIncidence P H) :
    ∃ (π : List Bool) (C : MonochromaticSignCover P H),
      ordTreeLeafPath (hopcroftInput P H) [] A.tree = some (false, π) ∧
      C.work = A.leafWork π := by
  classical
  have heval := A.decides P H
  have hdec : (open scoped Classical in decide (HasIncidence P H)) = false := by
    simp [hno]
  rw [hdec] at heval
  have hfst := ordTreeLeafPath_fst_eq_evalFrom A.tree (hopcroftInput P H) []
  change (ordTreeLeafPath (hopcroftInput P H) [] A.tree).map Prod.fst =
    A.tree.eval (hopcroftInput P H) at hfst
  rw [heval] at hfst
  cases hpath : ordTreeLeafPath (hopcroftInput P H) [] A.tree with
  | none =>
    rw [hpath] at hfst
    cases hfst
  | some outπ =>
    rcases outπ with ⟨out, π⟩
    rw [hpath, Option.map_some] at hfst
    have hout : out = false := Option.some.inj hfst
    subst hout
    let L := A.leafRects π
    let C : MonochromaticSignCover P H :=
      { numRects := L.length
        ptsRect := fun t => (L.get t).pts
        hypRect := fun t => (L.get t).hyps
        covers_all := fun i j => by
          rcases A.leaf_covers P H π hpath i j with ⟨r, hr, hi, hj⟩
          rcases List.mem_iff_get.mp hr with ⟨t, rfl⟩
          exact ⟨t, hi, hj⟩
        monochromatic := fun t =>
          A.leaf_monochromatic P H π hpath (L.get t) (List.get_mem L t) }
    refine ⟨π, C, rfl, ?_⟩
    unfold MonochromaticSignCover.work SignCoverCertifiedOrdAlgTree.leafWork
    change ∑ t : Fin L.length, ((L.get t).pts.card + (L.get t).hyps.card) =
      (L.map fun r => r.pts.card + r.hyps.card).sum
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by intro i h1 h2; simp)

/-- Elementary monotone-grid-walk lemma: if `S ⊆ A ×ˢ B` is monotone with respect to `ℕ` orders
(`(a₁, b₁), (a₂, b₂) ∈ S ∧ a₁ < a₂ → b₁ ≤ b₂`), then `S.card ≤ A.card + B.card`. -/
private theorem card_le_add_of_monotone_pairs :
    ∀ (N : ℕ) (S : Finset (ℕ × ℕ)),
      (S.image Prod.fst).card + (S.image Prod.snd).card ≤ N →
      (∀ p ∈ S, ∀ q ∈ S, p.fst < q.fst → p.snd ≤ q.snd) →
      S.card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card := by
  intro N
  induction N with
  | zero =>
    intro S hN _
    have h0 : (S.image Prod.fst).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.image_eq_empty] at h0
    simp [h0]
  | succ N ih =>
    intro S hN hmono
    by_cases hS : S = ∅
    · simp [hS]
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
      set A := S.image Prod.fst
      set B := S.image Prod.snd
      have hAne : A.Nonempty := hSne.image Prod.fst
      have hBne : B.Nonempty := hSne.image Prod.snd
      let a₀ := A.min' hAne
      let b₀ := B.min' hBne
      have ha₀_mem : a₀ ∈ A := Finset.min'_mem A hAne
      have hb₀_mem : b₀ ∈ B := Finset.min'_mem B hBne
      have ha₀_le : ∀ p ∈ S, a₀ ≤ p.fst := fun p hp =>
        Finset.min'_le A p.fst (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hb₀_le : ∀ p ∈ S, b₀ ≤ p.snd := fun p hp =>
        Finset.min'_le B p.snd (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      -- Show `(a₀, b₀) ∈ S`
      have hab_mem : (a₀, b₀) ∈ S := by
        rcases Finset.mem_image.mp ha₀_mem with ⟨p, hpS, hpa⟩
        rcases Finset.mem_image.mp hb₀_mem with ⟨q, hqS, hqb⟩
        by_cases hpb : p.snd = b₀
        · have : p = (a₀, b₀) := Prod.ext hpa hpb
          exact this ▸ hpS
        · by_cases hqa : q.fst = a₀
          · have : q = (a₀, b₀) := Prod.ext hqa hqb
            exact this ▸ hqS
          · exfalso
            have ha_lt : p.fst < q.fst := by
              have hle := ha₀_le q hqS
              omega
            have hb_le := hmono p hpS q hqS ha_lt
            have hb_ge := hb₀_le p hpS
            omega
      let S' := S.erase (a₀, b₀)
      have hS'_sub : S' ⊆ S := Finset.erase_subset _ _
      have hS'_mono : ∀ p ∈ S', ∀ q ∈ S', p.fst < q.fst → p.snd ≤ q.snd :=
        fun p hp q hq => hmono p (hS'_sub hp) q (hS'_sub hq)
      have hA'_sub : S'.image Prod.fst ⊆ A := Finset.image_subset_image hS'_sub
      have hB'_sub : S'.image Prod.snd ⊆ B := Finset.image_subset_image hS'_sub
      -- Either `a₀ ∉ S'.image Prod.fst` or `b₀ ∉ S'.image Prod.snd`
      have hdrop : a₀ ∉ S'.image Prod.fst ∨ b₀ ∉ S'.image Prod.snd := by
        by_contra hboth
        push Not at hboth
        rcases Finset.mem_image.mp hboth.left with ⟨p, hpS', hpa⟩
        rcases Finset.mem_image.mp hboth.right with ⟨q, hqS', hqb⟩
        have hpS : p ∈ S := hS'_sub hpS'
        have hqS : q ∈ S := hS'_sub hqS'
        have hp_ne : p ≠ (a₀, b₀) := (Finset.mem_erase.mp hpS').left
        have hq_ne : q ≠ (a₀, b₀) := (Finset.mem_erase.mp hqS').left
        have hpb_gt : b₀ < p.snd := by
          have hge := hb₀_le p hpS
          have hne : p.snd ≠ b₀ := fun h => hp_ne (Prod.ext hpa h)
          omega
        have hqa_gt : a₀ < q.fst := by
          have hge := ha₀_le q hqS
          have hne : q.fst ≠ a₀ := fun h => hq_ne (Prod.ext h hqb)
          omega
        have hlt : p.fst < q.fst := by omega
        have hle := hmono p hpS q hqS hlt
        omega
      have hsum_lt : (S'.image Prod.fst).card + (S'.image Prod.snd).card + 1 ≤
          A.card + B.card := by
        rcases hdrop with ha_not | hb_not
        · have hA'_lt : (S'.image Prod.fst).card < A.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hA'_sub, fun heq => ha_not (heq ▸ ha₀_mem)⟩)
          have hB'_le : (S'.image Prod.snd).card ≤ B.card := Finset.card_le_card hB'_sub
          omega
        · have hA'_le : (S'.image Prod.fst).card ≤ A.card := Finset.card_le_card hA'_sub
          have hB'_lt : (S'.image Prod.snd).card < B.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hB'_sub, fun heq => hb_not (heq ▸ hb₀_mem)⟩)
          omega
      have hih := ih S' (by omega) hS'_mono
      have hcard_S : S.card = S'.card + 1 := (Finset.card_erase_add_one hab_mem).symm
      omega

/-- Shifted Elekes point family in `ℝ²` (`2 * k ^ 3` points, coordinates `(x, y)` for
`x < k, y < 2 * k ^ 2`). -/
@[expose] def shiftedElekesPts (k : ℕ) : Fin (2 * k ^ 3) → Fin 2 → ℝ := fun idx =>
  let xy := finProdFinEquiv.symm (idx.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
  ![(xy.fst.val : ℝ), (xy.snd.val : ℝ)]

/-- Shifted Elekes hyperplane family in `ℝ²` (`k ^ 3` lines `(-a) * x + y = b - 1 / 2` for
`a < k, b < k ^ 2`), having zero incidences with `shiftedElekesPts k` and `k ^ 4` strict-positive
boundary pairs `y = a * x + b`. -/
@[expose] noncomputable def shiftedElekesHyps (k : ℕ) :
    Fin (k ^ 3) → AffineHyperplane 2 := fun idx =>
  let ab := finProdFinEquiv.symm (idx.cast (by ring : k ^ 3 = k * k ^ 2))
  ⟨![-(ab.fst.val : ℝ), 1], (ab.snd.val : ℝ) - 1 / 2⟩

/-- The shifted Elekes instance has zero point–hyperplane incidences for every `k : ℕ`. -/
theorem shiftedElekes_not_hasIncidence (k : ℕ) :
    ¬ HasIncidence (shiftedElekesPts k) (shiftedElekesHyps k) := by
  rintro ⟨i, j, hinc⟩
  unfold AffineHyperplane.Contains shiftedElekesPts shiftedElekesHyps at hinc
  dsimp only at hinc
  set xy := finProdFinEquiv.symm (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
  set ab := finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))
  rw [Fin.sum_univ_two] at hinc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hinc
  let lhs : ℤ := (xy.snd.val : ℤ) - (ab.fst.val : ℤ) * (xy.fst.val : ℤ)
  have hint : (2 : ℤ) * lhs = (2 : ℤ) * (ab.snd.val : ℤ) - 1 := by
    have hr : (2 : ℝ) * ((xy.snd.val : ℝ) - (ab.fst.val : ℝ) * (xy.fst.val : ℝ)) =
        (2 : ℝ) * (ab.snd.val : ℝ) - 1 := by linarith
    have hr' : (((2 : ℤ) * lhs : ℤ) : ℝ) = (((2 : ℤ) * (ab.snd.val : ℤ) - 1 : ℤ) : ℝ) := by
      dsimp only [lhs]; push_cast; exact hr
    exact Int.cast_injective hr'
  omega

/-- **Unconditional `Ω(n^(4/3))` Hopcroft Monochromatic Sign-Cover Lower Bound**
([Erickson1996], §3): via convex upper-envelope slope monotonicity (`I_bdry(U, V) ≤ |U| + |V|`)
on the zero-incidence shifted Elekes lattice (`n = 2 * k ^ 3`, `m = k ^ 3`), every
`MonochromaticSignCover` has work at least `k ^ 4` (`Φ(P_k, H_k) ≥ k ^ 4 = Ω(n ^ (4 / 3))`). -/
theorem hopcroft_signCover_work_ge_elekes (k : ℕ)
    (C : MonochromaticSignCover (shiftedElekesPts k) (shiftedElekesHyps k)) :
    k ^ 4 ≤ C.work := by
  classical
  let ptCoord : Fin (2 * k ^ 3) → Fin k × Fin (2 * k ^ 2) := fun i =>
    finProdFinEquiv.symm (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
  let hypCoord : Fin (k ^ 3) → Fin k × Fin (k ^ 2) := fun j =>
    finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))
  let isBdry : Fin (2 * k ^ 3) × Fin (k ^ 3) → Prop := fun ij =>
    (ptCoord ij.fst).snd.val = (hypCoord ij.snd).fst.val * (ptCoord ij.fst).fst.val +
      (hypCoord ij.snd).snd.val
  let B : Finset (Fin (2 * k ^ 3) × Fin (k ^ 3)) :=
    (Finset.univ ×ˢ Finset.univ).filter isBdry
  -- Count `B.card = k ^ 4`
  have hB_card : B.card = k ^ 4 := by
    let Φ : (Fin k × Fin (k ^ 2)) × Fin k → Fin (2 * k ^ 3) × Fin (k ^ 3) := fun ⟨⟨a, b⟩, x⟩ =>
      have hy : a.val * x.val + b.val < 2 * k ^ 2 := by
        have hax : a.val * x.val < k * k := Nat.mul_lt_mul'' a.isLt x.isLt
        have hb : b.val < k ^ 2 := b.isLt
        nlinarith
      ((finProdFinEquiv (x, ⟨a.val * x.val + b.val, hy⟩)).cast
          (by ring : k * (2 * k ^ 2) = 2 * k ^ 3),
       (finProdFinEquiv (a, b)).cast (by ring : k * k ^ 2 = k ^ 3))
    have hcard : B.card = Fintype.card ((Fin k × Fin (k ^ 2)) × Fin k) := by
      symm
      refine Finset.card_bij (fun z _ => Φ z) ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x⟩ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        simp only [isBdry, ptCoord, hypCoord, Φ, Fin.cast_cast, Fin.cast_eq_self,
          Equiv.symm_apply_apply]
      · intro ⟨⟨a₁, b₁⟩, x₁⟩ _ ⟨⟨a₂, b₂⟩, x₂⟩ _ heq
        rcases Prod.ext_iff.mp heq with ⟨hp, hh⟩
        have hh' : (a₁, b₁) = (a₂, b₂) := by
          have := congrArg (fun j => finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))) hh
          simpa only [Φ, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] using this
        have hp' : x₁ = x₂ := by
          have := congrArg (fun i => (finProdFinEquiv.symm
            (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))).fst) hp
          simpa only [Φ, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] using this
        rcases Prod.ext_iff.mp hh' with ⟨rfl, rfl⟩
        rw [hp']
      · intro ij hij
        rw [Finset.mem_filter] at hij
        let x := (ptCoord ij.fst).fst
        let y := (ptCoord ij.fst).snd
        let a := (hypCoord ij.snd).fst
        let b := (hypCoord ij.snd).snd
        refine ⟨((a, b), x), Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · apply Fin.ext
          have hyeq : y.val = a.val * x.val + b.val := hij.right
          have hpair :
              (x, (⟨a.val * x.val + b.val, by rw [← hyeq]; exact y.isLt⟩ : Fin (2 * k ^ 2))) =
              ptCoord ij.fst := by
            exact Prod.ext rfl (Fin.ext hyeq.symm)
          have h1 := congrArg (fun p => (finProdFinEquiv p).val) hpair
          simp only [ptCoord, Equiv.apply_symm_apply, Fin.val_cast] at h1
          simpa only [Φ, Fin.val_cast] using h1
        · apply Fin.ext
          have h1 : (finProdFinEquiv (hypCoord ij.snd)).val = ij.snd.val := by
            simp only [hypCoord, Equiv.apply_symm_apply, Fin.val_cast]
          simpa only [Φ, Fin.val_cast] using h1
    rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  -- Characterization of strict signs on `(shiftedElekesPts k, shiftedElekesHyps k)`
  have hpos_iff : ∀ i j,
      (shiftedElekesHyps k j).rhs <
        ∑ c, (shiftedElekesHyps k j).normal c * shiftedElekesPts k i c ↔
      (hypCoord j).fst.val * (ptCoord i).fst.val + (hypCoord j).snd.val ≤ (ptCoord i).snd.val := by
    intro i j
    unfold shiftedElekesPts shiftedElekesHyps
    dsimp only
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    change (hypCoord j).snd.val - (1 / 2 : ℝ) <
        -((hypCoord j).fst.val : ℝ) * ((ptCoord i).fst.val : ℝ) + ((ptCoord i).snd.val : ℝ) ↔ _
    constructor
    · intro hlt
      have h2 : (2 : ℤ) * ((hypCoord j).snd.val : ℤ) - 1 <
          (2 : ℤ) * ((ptCoord i).snd.val : ℤ) -
            (2 : ℤ) * ((hypCoord j).fst.val : ℤ) * ((ptCoord i).fst.val : ℤ) := by
        have hr : (2 : ℝ) * ((hypCoord j).snd.val : ℝ) - 1 <
            (2 : ℝ) * ((ptCoord i).snd.val : ℝ) -
              (2 : ℝ) * ((hypCoord j).fst.val : ℝ) * ((ptCoord i).fst.val : ℝ) := by linarith
        exact_mod_cast hr
      zify
      nlinarith
    · intro hle
      have hr : ((hypCoord j).fst.val : ℝ) * ((ptCoord i).fst.val : ℝ) +
          ((hypCoord j).snd.val : ℝ) ≤ ((ptCoord i).snd.val : ℝ) := by
        exact_mod_cast hle
      linarith
  -- Every rectangle `t` covers at most `|U_t| + |V_t|` boundary pairs
  have hrect_bound : ∀ t : Fin C.numRects,
      (B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card ≤
        (C.ptsRect t).card + (C.hypRect t).card := by
    intro t
    rcases C.monochromatic t with hpos | hneg
    · -- `+1`-monochromatic rectangle: convex slope monotonicity
      let R := B ∩ (C.ptsRect t ×ˢ C.hypRect t)
      let xMap : Fin (2 * k ^ 3) → ℕ := fun i => (ptCoord i).fst.val
      let aMap : Fin (k ^ 3) → ℕ := fun j => (hypCoord j).fst.val
      let S : Finset (ℕ × ℕ) := R.image fun ij => (xMap ij.fst, aMap ij.snd)
      -- Every pair `(i, j) ∈ C.ptsRect t ×ˢ C.hypRect t` satisfies `a * x + b ≤ y`
      have hge : ∀ i ∈ C.ptsRect t, ∀ j ∈ C.hypRect t,
          (hypCoord j).fst.val * (ptCoord i).fst.val + (hypCoord j).snd.val ≤
            (ptCoord i).snd.val :=
        fun i hi j hj => (hpos_iff i j).mp (hpos i hi j hj)
      -- `(xMap, aMap)` is injective on `R`
      have hinj : Set.InjOn (fun ij : Fin (2 * k ^ 3) × Fin (k ^ 3) => (xMap ij.fst, aMap ij.snd))
          (R : Set (Fin (2 * k ^ 3) × Fin (k ^ 3))) := by
        intro ij₁ h1 ij₂ h2 heq
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_product] at h1 h2
        rcases Prod.ext_iff.mp heq with ⟨hx_eq, ha_eq⟩
        have hi₁ := (Finset.mem_product.mp h1.right).left
        have hj₁ := (Finset.mem_product.mp h1.right).right
        have hi₂ := (Finset.mem_product.mp h2.right).left
        have hj₂ := (Finset.mem_product.mp h2.right).right
        have hb₁ := h1.left.right
        have hb₂ := h2.left.right
        dsimp only [isBdry] at hb₁ hb₂
        have h12 := hge ij₁.fst hi₁ ij₂.snd hj₂
        have h21 := hge ij₂.fst hi₂ ij₁.snd hj₁
        -- `x₁ = x₂` and `a₁ = a₂` force `b₁ = b₂` and `y₁ = y₂`
        have hx_val : (ptCoord ij₁.fst).fst.val = (ptCoord ij₂.fst).fst.val := hx_eq
        have ha_val : (hypCoord ij₁.snd).fst.val = (hypCoord ij₂.snd).fst.val := ha_eq
        have hsum_le : (hypCoord ij₁.snd).snd.val = (hypCoord ij₂.snd).snd.val := by
          have : (hypCoord ij₂.snd).fst.val * (ptCoord ij₁.fst).fst.val =
              (hypCoord ij₁.snd).fst.val * (ptCoord ij₁.fst).fst.val := by rw [ha_val]
          have : (hypCoord ij₁.snd).fst.val * (ptCoord ij₂.fst).fst.val =
              (hypCoord ij₂.snd).fst.val * (ptCoord ij₂.fst).fst.val := by rw [ha_val]
          omega
        have hy_val : (ptCoord ij₁.fst).snd.val = (ptCoord ij₂.fst).snd.val := by
          rw [hb₁, hb₂, hx_val, ha_val, hsum_le]
        have hi_eq : ij₁.fst = ij₂.fst := by
          have hp : ptCoord ij₁.fst = ptCoord ij₂.fst :=
            Prod.ext (Fin.ext hx_val) (Fin.ext hy_val)
          have := congrArg finProdFinEquiv hp
          simp only [ptCoord, Equiv.apply_symm_apply] at this
          exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val this)
        have hj_eq : ij₁.snd = ij₂.snd := by
          have hh : hypCoord ij₁.snd = hypCoord ij₂.snd :=
            Prod.ext (Fin.ext ha_val) (Fin.ext hsum_le)
          have := congrArg finProdFinEquiv hh
          simp only [hypCoord, Equiv.apply_symm_apply] at this
          exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val this)
        exact Prod.ext hi_eq hj_eq
      -- Monotonicity of `S`: `x₁ < x₂ → a₁ ≤ a₂`
      have hmono : ∀ p ∈ S, ∀ q ∈ S, p.fst < q.fst → p.snd ≤ q.snd := by
        intro p hp q hq hlt
        rcases Finset.mem_image.mp hp with ⟨ij₁, h1, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨ij₂, h2, rfl⟩
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_product] at h1 h2
        have hi₁ := (Finset.mem_product.mp h1.right).left
        have hj₁ := (Finset.mem_product.mp h1.right).right
        have hi₂ := (Finset.mem_product.mp h2.right).left
        have hj₂ := (Finset.mem_product.mp h2.right).right
        have hb₁ := h1.left.right
        have hb₂ := h2.left.right
        dsimp only [isBdry] at hb₁ hb₂
        have h12 := hge ij₁.fst hi₁ ij₂.snd hj₂
        have h21 := hge ij₂.fst hi₂ ij₁.snd hj₁
        dsimp only [xMap, aMap] at hlt ⊢
        -- `a₂ * x₁ + b₂ ≤ a₁ * x₁ + b₁` and `a₁ * x₂ + b₁ ≤ a₂ * x₂ + b₂`
        have hcross : (hypCoord ij₁.snd).fst.val * (ptCoord ij₂.fst).fst.val +
            (hypCoord ij₂.snd).fst.val * (ptCoord ij₁.fst).fst.val ≤
            (hypCoord ij₁.snd).fst.val * (ptCoord ij₁.fst).fst.val +
            (hypCoord ij₂.snd).fst.val * (ptCoord ij₂.fst).fst.val := by omega
        by_contra hgt
        have ha_gt : (hypCoord ij₂.snd).fst.val < (hypCoord ij₁.snd).fst.val := by omega
        have hprod : ((hypCoord ij₁.snd).fst.val - (hypCoord ij₂.snd).fst.val) *
            ((ptCoord ij₂.fst).fst.val - (ptCoord ij₁.fst).fst.val) > 0 :=
          Nat.mul_pos (by omega) (by omega)
        zify at hcross hlt ha_gt
        nlinarith
      have hR_card : (B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card = S.card :=
        (Finset.card_image_of_injOn hinj).symm
      have hS_le := card_le_add_of_monotone_pairs _ S le_rfl hmono
      have hA_le : (S.image Prod.fst).card ≤ (C.ptsRect t).card := by
        have hsub : S.image Prod.fst ⊆ (C.ptsRect t).image xMap := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hpS, rfl⟩
          rcases Finset.mem_image.mp hpS with ⟨ij, hijR, rfl⟩
          exact Finset.mem_image.mpr ⟨ij.fst,
            (Finset.mem_product.mp (Finset.mem_inter.mp hijR).right).left, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hB_le : (S.image Prod.snd).card ≤ (C.hypRect t).card := by
        have hsub : S.image Prod.snd ⊆ (C.hypRect t).image aMap := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨p, hpS, rfl⟩
          rcases Finset.mem_image.mp hpS with ⟨ij, hijR, rfl⟩
          exact Finset.mem_image.mpr ⟨ij.snd,
            (Finset.mem_product.mp (Finset.mem_inter.mp hijR).right).right, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    · -- `-1`-monochromatic rectangle: covers `0` boundary pairs
      have hempty : B ∩ (C.ptsRect t ×ˢ C.hypRect t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ij hij
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_product] at hij
        have hi := (Finset.mem_product.mp hij.right).left
        have hj := (Finset.mem_product.mp hij.right).right
        have hstrict := hneg ij.fst hi ij.snd hj
        have hge_bdry : (hypCoord ij.snd).fst.val * (ptCoord ij.fst).fst.val +
            (hypCoord ij.snd).snd.val ≤ (ptCoord ij.fst).snd.val := by
          have := hij.left.right
          dsimp only [isBdry] at this
          omega
        have hpos_bdry := (hpos_iff ij.fst ij.snd).mpr hge_bdry
        linarith
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum over all rectangles in `C`
  have hcover : B ⊆ Finset.univ.biUnion fun t : Fin C.numRects =>
      B ∩ (C.ptsRect t ×ˢ C.hypRect t) := by
    intro ij hij
    rcases C.covers_all ij.fst ij.snd with ⟨t, hi, hj⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
      Finset.mem_inter.mpr ⟨hij, Finset.mem_product.mpr ⟨hi, hj⟩⟩⟩
  calc k ^ 4
      = B.card := hB_card.symm
    _ ≤ (Finset.univ.biUnion fun t : Fin C.numRects =>
          B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card := Finset.card_le_card hcover
    _ ≤ ∑ t : Fin C.numRects, (B ∩ (C.ptsRect t ×ˢ C.hypRect t)).card := Finset.card_biUnion_le
    _ ≤ ∑ t : Fin C.numRects, ((C.ptsRect t).card + (C.hypRect t).card) :=
          Finset.sum_le_sum fun t _ => hrect_bound t
    _ = C.work := rfl

/-- Leaf-cover-certified `Cslib.BSS.OrdAlgTree` wrapper corollary of
`hopcroft_signCover_work_ge_elekes`: for any `SignCoverCertifiedOrdAlgTree` deciding Hopcroft's
problem on `n = 2 * k ^ 3` points and `m = k ^ 3` lines in `ℝ²`, the rejecting leaf `π` reached on
the zero-incidence shifted Elekes instance has caller-supplied cover work `k ^ 4 ≤ A.leafWork π`.
This bounds only the caller-supplied `leafRects π` (independent of `A.tree.depth`) and does not
prove Erickson ([Erickson1996], §4, Theorem 4.2, Corollary 4.3) operational query-region
partition-graph runtime extraction (`T_A = Ω(Φ)`), which remains open. -/
theorem signCoverCertifiedOrdAlgTree_leafWork_ge_elekes (k : ℕ)
    (A : SignCoverCertifiedOrdAlgTree 2 (2 * k ^ 3) (k ^ 3)) :
    ∃ π : List Bool,
      ordTreeLeafPath (hopcroftInput (shiftedElekesPts k) (shiftedElekesHyps k)) [] A.tree =
        some (false, π) ∧
      k ^ 4 ≤ A.leafWork π := by
  obtain ⟨π, C, hpath, hwork⟩ :=
    A.extract_signCover (shiftedElekes_not_hasIncidence k)
  exact ⟨π, hpath, hwork ▸ hopcroft_signCover_work_ge_elekes k C⟩

/-- Helper tree accumulating `∑ c : Fin k, (H j).normal c * P i c` into an `AlgArg` and passing it
with the updated value-list length to `cont`. -/
private def dotPrefixTree {d n m : ℕ} (i : Fin n) (j : Fin m) :
    (k : ℕ) → k ≤ d → Cslib.BSS.AlgArg ℝ (HopcroftCoord d n m) → ℕ →
    (Cslib.BSS.AlgArg ℝ (HopcroftCoord d n m) → ℕ →
      Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool) →
    Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool
  | 0, _, acc, offset, cont => cont acc offset
  | k + 1, hk, acc, offset, cont =>
      .comp .mul (.input (.normal j ⟨k, hk⟩)) (.input (.pt i ⟨k, hk⟩))
        (.comp .add acc (.val offset)
          (dotPrefixTree i j k (Nat.le_of_succ_le hk) (.val (offset + 1)) (offset + 2) cont))

private theorem ordTreeLeafPath_dotPrefixTree {d n m : ℕ}
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d)
    (i : Fin n) (j : Fin m)
    (cont : Cslib.BSS.AlgArg ℝ (HopcroftCoord d n m) → ℕ →
      Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool) :
    ∀ (k : ℕ) (hk : k ≤ d) (acc : Cslib.BSS.AlgArg ℝ (HopcroftCoord d n m))
      (vals : List ℝ),
      (∀ extra : List ℝ, acc.eval (hopcroftInput P H) (vals ++ extra) =
        acc.eval (hopcroftInput P H) vals) →
      ∃ (acc' : Cslib.BSS.AlgArg ℝ (HopcroftCoord d n m)) (vals' : List ℝ),
        (∀ extra : List ℝ, acc'.eval (hopcroftInput P H) (vals' ++ extra) =
          acc'.eval (hopcroftInput P H) vals') ∧
        acc'.eval (hopcroftInput P H) vals' =
          acc.eval (hopcroftInput P H) vals +
            ∑ c : Fin k, (H j).normal ⟨c.val, lt_of_lt_of_le c.isLt hk⟩ *
              P i ⟨c.val, lt_of_lt_of_le c.isLt hk⟩ ∧
        ordTreeLeafPath (hopcroftInput P H) vals
            (dotPrefixTree i j k hk acc vals.length cont) =
          ordTreeLeafPath (hopcroftInput P H) vals' (cont acc' vals'.length) := by
  intro k
  induction k with
  | zero =>
    intro hk acc vals hacc
    exact ⟨acc, vals, hacc, by simp, rfl⟩
  | succ k ih =>
    intro hk acc vals hacc
    let x := hopcroftInput P H
    let prodVal : ℝ := (H j).normal ⟨k, hk⟩ * P i ⟨k, hk⟩
    let vals1 : List ℝ := vals ++ [prodVal]
    let sumVal : ℝ := acc.eval x vals + prodVal
    let vals2 : List ℝ := vals1 ++ [sumVal]
    have hacc1 : acc.eval x vals1 = acc.eval x vals := hacc [prodVal]
    have hget0 : vals1.getD vals.length 0 = prodVal := by
      simp [vals1]
    have hlen2 : vals2.length = vals.length + 2 := by
      simp [vals2, vals1]
    have hget1 : ∀ extra : List ℝ, (vals2 ++ extra).getD (vals.length + 1) 0 = sumVal := by
      intro extra
      have hsplit : vals2 ++ extra = (vals ++ [prodVal]) ++ (sumVal :: extra) := by
        simp [vals2, vals1, List.append_assoc]
      rw [hsplit]
      have hlen1 : (vals ++ [prodVal]).length = vals.length + 1 := by simp
      rw [← hlen1]
      simp
    have hacc2 : ∀ extra : List ℝ,
        (Cslib.BSS.AlgArg.val (vals.length + 1)).eval x (vals2 ++ extra) =
          (Cslib.BSS.AlgArg.val (vals.length + 1)).eval x vals2 := by
      intro extra
      simp only [Cslib.BSS.AlgArg.eval]
      rw [hget1 extra]
      simpa using (hget1 []).symm
    obtain ⟨acc', vals', hacc', heval', hpath⟩ :=
      ih (Nat.le_of_succ_le hk) (.val (vals.length + 1)) vals2 hacc2
    refine ⟨acc', vals', hacc', ?_, ?_⟩
    · have hv2 : (Cslib.BSS.AlgArg.val (vals.length + 1)).eval x vals2 = sumVal := by
        simpa [Cslib.BSS.AlgArg.eval] using hget1 []
      rw [heval', hv2, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      dsimp only [sumVal, prodVal, x]
      ring
    · rw [dotPrefixTree, ordTreeLeafPath, ordTreeLeafPath]
      simp only [Cslib.BSS.AlgArg.eval, hopcroftInput]
      change ordTreeLeafPath x (vals1 ++ [acc.eval x vals1 + vals1.getD vals.length 0])
          (dotPrefixTree i j k (Nat.le_of_succ_le hk) (.val (vals.length + 1)) (vals.length + 2)
            cont) = _
      rw [hacc1, hget0, ← hlen2]
      exact hpath

/-- Decision tree testing every `(i, j) ∈ pairs` for strict inequality (`>` vs `<` vs `=`). -/
private def pairwiseSignTree {d n m : ℕ} :
    List (Fin n × Fin m) → ℕ → Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool
  | [], _ => .leaf false
  | (i, j) :: rest, offset =>
      dotPrefixTree i j d le_rfl (.const 0) offset fun dotArg off' =>
        .comp .sub dotArg (.input (.rhs j))
          (.branch .pos (.val off')
            (pairwiseSignTree rest (off' + 1))
            (.comp .sub (.input (.rhs j)) dotArg
              (.branch .pos (.val (off' + 1))
                (pairwiseSignTree rest (off' + 2))
                (.leaf true))))

private theorem ordTreeLeafPath_pairwiseSignTree {d n m : ℕ}
    (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d) :
    ∀ (pairs : List (Fin n × Fin m)) (vals : List ℝ),
      ∃ π : List Bool,
        ordTreeLeafPath (hopcroftInput P H) vals (pairwiseSignTree pairs vals.length) =
          some (open scoped Classical in
            decide (∃ ij ∈ pairs, (H ij.snd).Contains (P ij.fst)), π) := by
  classical
  intro pairs
  induction pairs with
  | nil =>
    intro vals
    exact ⟨[], by simp [pairwiseSignTree, ordTreeLeafPath]⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro vals
    let x := hopcroftInput P H
    obtain ⟨dotArg, vals', hdot_ext, hdot_eval, hdot_path⟩ :=
      ordTreeLeafPath_dotPrefixTree P H i j
        (fun dotArg off' =>
          .comp .sub dotArg (.input (.rhs j))
            (.branch .pos (.val off')
              (pairwiseSignTree rest (off' + 1))
              (.comp .sub (.input (.rhs j)) dotArg
                (.branch .pos (.val (off' + 1))
                  (pairwiseSignTree rest (off' + 2))
                  (.leaf true)))))
        d le_rfl (.const 0) vals (fun _ => rfl)
    have hs : dotArg.eval x vals' = ∑ c : Fin d, (H j).normal c * P i c := by
      simpa [Cslib.BSS.AlgArg.eval] using hdot_eval
    let s := ∑ c : Fin d, (H j).normal c * P i c
    let r := (H j).rhs
    let vals1 := vals' ++ [s - r]
    let vals2 := vals1 ++ [r - s]
    have hlen1 : vals1.length = vals'.length + 1 := by simp [vals1]
    have hlen2 : vals2.length = vals'.length + 2 := by simp [vals2, vals1]
    have hget0 : vals1.getD vals'.length 0 = s - r := by simp [vals1]
    have hget1 : vals2.getD (vals'.length + 1) 0 = r - s := by
      have : vals2 = (vals' ++ [s - r]) ++ [r - s] := rfl
      rw [this, ← hlen1]
      simp [vals1]
    have hdot1 : dotArg.eval x vals1 = s := by
      rw [hdot_ext [s - r], hs]
    have hstep : ordTreeLeafPath x vals (pairwiseSignTree ((i, j) :: rest) vals.length) =
        if 0 < s - r then
          (ordTreeLeafPath x vals1 (pairwiseSignTree rest vals1.length)).map
            fun p => (p.fst, true :: p.snd)
        else if 0 < r - s then
          ((ordTreeLeafPath x vals2 (pairwiseSignTree rest vals2.length)).map
            fun p => (p.fst, true :: p.snd)).map fun p => (p.fst, false :: p.snd)
        else
          some (true, [false, false]) := by
      rw [pairwiseSignTree, hdot_path, ordTreeLeafPath, ordTreeLeafPath]
      have hrhs0 : (Cslib.BSS.AlgArg.input (HopcroftCoord.rhs j)).eval x vals' = r := rfl
      have hrhs1 : (Cslib.BSS.AlgArg.input (HopcroftCoord.rhs j)).eval x vals1 = r := rfl
      have hv0 : (Cslib.BSS.AlgArg.val vals'.length).eval x vals1 = s - r := hget0
      have hv1 : (Cslib.BSS.AlgArg.val (vals'.length + 1)).eval x vals2 = r - s := hget1
      change (if Cslib.BSS.BranchSem.branchPred Cslib.BSS.PosBranch.pos
          ((Cslib.BSS.AlgArg.val vals'.length).eval x
            (vals' ++ [dotArg.eval x vals' -
              (Cslib.BSS.AlgArg.input (HopcroftCoord.rhs j)).eval x vals'])) then
        (ordTreeLeafPath x
          (vals' ++ [dotArg.eval x vals' -
            (Cslib.BSS.AlgArg.input (HopcroftCoord.rhs j)).eval x vals'])
          (pairwiseSignTree rest (vals'.length + 1))).map fun p => (p.fst, true :: p.snd)
        else
        (ordTreeLeafPath x
          (vals' ++ [dotArg.eval x vals' -
            (Cslib.BSS.AlgArg.input (HopcroftCoord.rhs j)).eval x vals'])
          (.comp .sub (.input (.rhs j)) dotArg
            (.branch .pos (.val (vals'.length + 1))
              (pairwiseSignTree rest (vals'.length + 2))
              (.leaf true)))).map fun p => (p.fst, false :: p.snd)) = _
      rw [hs, hrhs0]
      change (if Cslib.BSS.BranchSem.branchPred Cslib.BSS.PosBranch.pos
          ((Cslib.BSS.AlgArg.val vals'.length).eval x vals1) then _ else _) = _
      rw [Cslib.BSS.branchPred_pos, hv0]
      have hneg : ordTreeLeafPath x vals1
          (.comp .sub (.input (.rhs j)) dotArg
            (.branch .pos (.val (vals'.length + 1))
              (pairwiseSignTree rest (vals'.length + 2))
              (.leaf true))) =
          if 0 < r - s then
            (ordTreeLeafPath x vals2 (pairwiseSignTree rest vals2.length)).map
              fun p => (p.fst, true :: p.snd)
          else
            some (true, [false]) := by
        rw [ordTreeLeafPath, ordTreeLeafPath, hrhs1, hdot1]
        change (if Cslib.BSS.BranchSem.branchPred Cslib.BSS.PosBranch.pos
            ((Cslib.BSS.AlgArg.val (vals'.length + 1)).eval x vals2) then
          (ordTreeLeafPath x vals2 (pairwiseSignTree rest (vals'.length + 2))).map
            fun p => (p.fst, true :: p.snd)
          else
          (ordTreeLeafPath x vals2 (.leaf true)).map fun p => (p.fst, false :: p.snd)) = _
        rw [Cslib.BSS.branchPred_pos, hv1]
        split_ifs
        · rw [hlen2]
        · rw [ordTreeLeafPath, Option.map_some]
      split_ifs with hgt hlt
      · rw [hlen1]
      · rw [hneg]
        simp only [hlt, ↓reduceIte]
      · rw [hneg]
        simp only [hlt, ↓reduceIte, Option.map_some]
    change ∃ π, ordTreeLeafPath x vals (pairwiseSignTree ((i, j) :: rest) vals.length) = _
    rw [hstep]
    split_ifs with hgt hlt
    · obtain ⟨π', hπ'⟩ := ih vals1
      refine ⟨true :: π', ?_⟩
      rw [hπ', Option.map_some]
      have hnot : ¬ (H j).Contains (P i) := by
        unfold AffineHyperplane.Contains; dsimp only [s, r] at hgt; linarith
      simp [hnot]
    · obtain ⟨π', hπ'⟩ := ih vals2
      refine ⟨false :: true :: π', ?_⟩
      rw [hπ', Option.map_some, Option.map_some]
      have hnot : ¬ (H j).Contains (P i) := by
        unfold AffineHyperplane.Contains; dsimp only [s, r] at hlt; linarith
      simp [hnot]
    · refine ⟨[false, false], ?_⟩
      have heq : (H j).Contains (P i) := by
        unfold AffineHyperplane.Contains; dsimp only [s, r] at hgt hlt; linarith
      simp [heq]

/-- **General Non-Vacuity Witness for `SignCoverCertifiedOrdAlgTree`:** for every `d, n, m : ℕ`,
there exists a `SignCoverCertifiedOrdAlgTree d n m` (testing all point–hyperplane pairs in turn
and supplying singleton rectangles `{i} × {j}` as `leafRects`). -/
theorem nonempty_signCoverCertifiedOrdAlgTree (d n m : ℕ) :
    Nonempty (SignCoverCertifiedOrdAlgTree d n m) := by
  classical
  let allPairs : List (Fin n × Fin m) :=
    (List.finRange n).flatMap fun i => (List.finRange m).map fun j => (i, j)
  have hall_mem : ∀ (i : Fin n) (j : Fin m), (i, j) ∈ allPairs := fun i j => by
    simp [allPairs, List.mem_finRange]
  let T : Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord d n m) Bool := pairwiseSignTree allPairs 0
  let rects : List (IndexRect n m) := allPairs.map fun ij => ⟨{ij.fst}, {ij.snd}⟩
  have hdec : ∀ (P : Fin n → Fin d → ℝ) (H : Fin m → AffineHyperplane d),
      ∃ π : List Bool,
        ordTreeLeafPath (hopcroftInput P H) [] T =
          some (open scoped Classical in decide (HasIncidence P H), π) := by
    intro P H
    obtain ⟨π, hπ⟩ := ordTreeLeafPath_pairwiseSignTree P H allPairs []
    have hiff : (∃ ij ∈ allPairs, (H ij.snd).Contains (P ij.fst)) ↔ HasIncidence P H := by
      constructor
      · rintro ⟨⟨i, j⟩, _, h⟩; exact ⟨i, j, h⟩
      · rintro ⟨i, j, h⟩; exact ⟨(i, j), hall_mem i j, h⟩
    refine ⟨π, ?_⟩
    simpa [T, hiff] using hπ
  refine ⟨{
    tree := T
    decides := fun P H => by
      obtain ⟨π, hπ⟩ := hdec P H
      have hfst := ordTreeLeafPath_fst_eq_evalFrom T (hopcroftInput P H) []
      change (ordTreeLeafPath (hopcroftInput P H) [] T).map Prod.fst =
        T.eval (hopcroftInput P H) at hfst
      rw [← hfst, hπ, Option.map_some]
    leafRects := fun _ => rects
    leaf_covers := fun _ _ _ _ i j =>
      ⟨⟨{i}, {j}⟩, List.mem_map.mpr ⟨(i, j), hall_mem i j, rfl⟩,
        Finset.mem_singleton_self i, Finset.mem_singleton_self j⟩
    leaf_monochromatic := fun P H π hpath r hr => by
      obtain ⟨π', hπ'⟩ := hdec P H
      rw [hπ'] at hpath
      have hout : (open scoped Classical in decide (HasIncidence P H)) = false :=
        (Prod.ext_iff.mp (Option.some.inj hpath)).left
      have hno : ¬ HasIncidence P H := decide_eq_false_iff_not.mp hout
      rcases List.mem_map.mp hr with ⟨⟨i, j⟩, _, rfl⟩
      have hne : ∑ c : Fin d, (H j).normal c * P i c ≠ (H j).rhs :=
        fun h => hno ⟨i, j, h⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        intro i' hi' j' hj'
        rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
        exact hlt
      · left
        intro i' hi' j' hj'
        rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
        exact hgt
  }⟩

/-- Incidence biclique cover (equivalently, twin-hyperplane slab cover `H^- < p < H^+`) covering
every incident pair `(i, j)` of `(P, H)` by rectangles `U_t × V_t ⊆ I(P, H)`. -/
structure IncidenceBicliqueCover {d n m : ℕ} (P : Fin n → Fin d → ℝ)
    (H : Fin m → AffineHyperplane d) where
  /-- Number of incidence bicliques in the cover. -/
  numRects : ℕ
  /-- Point index subset of each biclique. -/
  ptsRect : Fin numRects → Finset (Fin n)
  /-- Hyperplane index subset of each biclique. -/
  hypRect : Fin numRects → Finset (Fin m)
  /-- Every incident pair `(i, j)` is covered by at least one biclique. -/
  covers_inc : ∀ i : Fin n, ∀ j : Fin m, (H j).Contains (P i) →
    ∃ t : Fin numRects, i ∈ ptsRect t ∧ j ∈ hypRect t
  /-- Every biclique lies entirely inside the incidence graph `I(P, H)`. -/
  all_inc : ∀ t : Fin numRects, ∀ i ∈ ptsRect t, ∀ j ∈ hypRect t, (H j).Contains (P i)

/-- Total work `∑ t, (|U_t| + |V_t|)` of an `IncidenceBicliqueCover`. -/
@[expose] def IncidenceBicliqueCover.work {d n m : ℕ} {P : Fin n → Fin d → ℝ}
    {H : Fin m → AffineHyperplane d} (C : IncidenceBicliqueCover P H) : ℕ :=
  ∑ t : Fin C.numRects, ((C.ptsRect t).card + (C.hypRect t).card)

/-- **Higher-dimensional pure-math premise transfer (`SatisfiesIncidenceBound =>` Biclique /
Twin-Slab Cover Work Lower Bound):** in any dimension `d`, if injective `(P, H)` satisfies
`SatisfiesIncidenceBound` with `α < 1`, `β < 1`, `0 < C₀`, then every `IncidenceBicliqueCover`
satisfies `incidenceIdxCount P H ≤ max (4 * C₀) ((2 * C₀)^(1 / (1 - α))) * C.work`. -/
theorem bicliqueCover_work_ge_of_incidenceBound {d n m : ℕ}
    {P : Fin n ↪ Fin d → ℝ} {H : Fin m ↪ AffineHyperplane d} {α β C₀ : ℝ}
    (hα : α < 1) (hβ : β < 1) (hC₀ : 0 < C₀)
    (hinc : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H) α β C₀)
    (C : IncidenceBicliqueCover P H) :
    (incidenceIdxCount P H : ℝ) ≤
      max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α))) * (C.work : ℝ) := by
  classical
  set M := max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α)))
  have hM_ge : 4 * C₀ ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM_ge
  let Iset : Finset (Fin n × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun ij => (H ij.snd).Contains (P ij.fst)
  have hcov : Iset ⊆ Finset.univ.biUnion fun t : Fin C.numRects => C.ptsRect t ×ˢ C.hypRect t := by
    intro ij hij
    rw [Finset.mem_filter] at hij
    rcases C.covers_inc ij.fst ij.snd hij.right with ⟨t, hi, hj⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_product.mpr ⟨hi, hj⟩⟩
  have hnat : incidenceIdxCount P H ≤
      ∑ t : Fin C.numRects, (C.ptsRect t).card * (C.hypRect t).card := by
    calc incidenceIdxCount P H
        = Iset.card := rfl
      _ ≤ (Finset.univ.biUnion fun t : Fin C.numRects => C.ptsRect t ×ˢ C.hypRect t).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ t : Fin C.numRects, (C.ptsRect t ×ˢ C.hypRect t).card := Finset.card_biUnion_le
      _ = ∑ t : Fin C.numRects, (C.ptsRect t).card * (C.hypRect t).card :=
          Finset.sum_congr rfl fun t _ => Finset.card_product _ _
  have hreal : (incidenceIdxCount P H : ℝ) ≤
      ∑ t : Fin C.numRects, ((C.ptsRect t).card : ℝ) * ((C.hypRect t).card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hnat
    simpa only [Nat.cast_sum, Nat.cast_mul] using h
  have hterm : ∀ t : Fin C.numRects,
      ((C.ptsRect t).card : ℝ) * ((C.hypRect t).card : ℝ) ≤
        M * (((C.ptsRect t).card : ℝ) + ((C.hypRect t).card : ℝ)) := by
    intro t
    have hU : (C.ptsRect t).map P ⊆ Finset.univ.map P :=
      Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hV : (C.hypRect t).map H ⊆ Finset.univ.map H :=
      Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hbic : ∀ p ∈ (C.ptsRect t).map P, ∀ h ∈ (C.hypRect t).map H, h.Contains p := by
      intro p hp h hh
      rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hh with ⟨j, hj, rfl⟩
      exact C.all_inc t i hi j hj
    have htri := biclique_card_le_of_satisfiesIncidenceBound hα hβ hC₀ hinc hU hV hbic
    rw [Finset.card_map, Finset.card_map] at htri
    have hu_nn : (0 : ℝ) ≤ (C.ptsRect t).card := Nat.cast_nonneg _
    have hv_nn : (0 : ℝ) ≤ (C.hypRect t).card := Nat.cast_nonneg _
    rcases htri with hu | hv
    · nlinarith
    · nlinarith
  calc (incidenceIdxCount P H : ℝ)
      ≤ ∑ t : Fin C.numRects, ((C.ptsRect t).card : ℝ) * ((C.hypRect t).card : ℝ) := hreal
    _ ≤ ∑ t : Fin C.numRects, M * (((C.ptsRect t).card : ℝ) + ((C.hypRect t).card : ℝ)) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = M * ∑ t : Fin C.numRects, (((C.ptsRect t).card : ℝ) + ((C.hypRect t).card : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = M * (C.work : ℝ) := by
        unfold IncidenceBicliqueCover.work
        rw [Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by rw [Nat.cast_add]

/-! ### Section 5b: Fixed-line `O(n log m)` `OrdAlgTree.depth` upper bound -/

/-- Replace every `.leaf false` in `T` with `k offset`, tracking the number of appended `vals`
from starting length `offset`. -/
private def bindFalse {σ : Type*} (k : ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool) :
    ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool → Cslib.BSS.OrdAlgTree ℝ σ Bool
  | _, .leaf true => .leaf true
  | offset, .leaf false => k offset
  | offset, .comp op a b next => .comp op a b (bindFalse k (offset + 1) next)
  | offset, .branch kind v yes no =>
      .branch kind v (bindFalse k offset yes) (bindFalse k offset no)

private theorem depth_bindFalse_le {σ : Type*} (k : ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    {d : ℕ} (hk : ∀ offset, (k offset).depth ≤ d) :
    ∀ (offset : ℕ) (T : Cslib.BSS.OrdAlgTree ℝ σ Bool),
      (bindFalse k offset T).depth ≤ T.depth + d
  | _, .leaf true => by simp [bindFalse, Cslib.BSS.AlgTree.depth]
  | offset, .leaf false => by
      simpa [bindFalse, Cslib.BSS.AlgTree.depth] using hk offset
  | offset, .comp op a b next => by
      simp only [bindFalse, Cslib.BSS.AlgTree.depth]
      have ih := depth_bindFalse_le k hk (offset + 1) next
      omega
  | offset, .branch kind v yes no => by
      simp only [bindFalse, Cslib.BSS.AlgTree.depth]
      have ih1 := depth_bindFalse_le k hk offset yes
      have ih2 := depth_bindFalse_le k hk offset no
      omega

private theorem evalFrom_bindFalse {σ : Type*} (k : ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    (x : σ → ℝ) (b₂ : Bool)
    (hk : ∀ vals : List ℝ, (k vals.length).evalFrom x vals = some b₂) :
    ∀ (T : Cslib.BSS.OrdAlgTree ℝ σ Bool) (vals : List ℝ) (b₁ : Bool),
      T.evalFrom x vals = some b₁ →
      (bindFalse k vals.length T).evalFrom x vals = some (b₁ || b₂)
  | .leaf true, vals, b₁, h => by
      rw [Cslib.BSS.AlgTree.evalFrom_leaf] at h
      have hb : true = b₁ := Option.some.inj h
      subst hb
      rw [bindFalse, Cslib.BSS.AlgTree.evalFrom_leaf]
      rfl
  | .leaf false, vals, b₁, h => by
      rw [Cslib.BSS.AlgTree.evalFrom_leaf] at h
      have hb : false = b₁ := Option.some.inj h
      subst hb
      simpa only [bindFalse, Bool.false_or] using hk vals
  | .comp op a b next, vals, b₁, h => by
      cases op with
      | add =>
        rw [Cslib.BSS.AlgTree.evalFrom_comp_add] at h
        rw [bindFalse, Cslib.BSS.AlgTree.evalFrom_comp_add]
        have hlen : (vals ++ [a.eval x vals + b.eval x vals]).length = vals.length + 1 := by simp
        rw [← hlen]
        exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
      | sub =>
        rw [Cslib.BSS.AlgTree.evalFrom_comp_sub] at h
        rw [bindFalse, Cslib.BSS.AlgTree.evalFrom_comp_sub]
        have hlen : (vals ++ [a.eval x vals - b.eval x vals]).length = vals.length + 1 := by simp
        rw [← hlen]
        exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
      | mul =>
        rw [Cslib.BSS.AlgTree.evalFrom_comp_mul] at h
        rw [bindFalse, Cslib.BSS.AlgTree.evalFrom_comp_mul]
        have hlen : (vals ++ [a.eval x vals * b.eval x vals]).length = vals.length + 1 := by simp
        rw [← hlen]
        exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
      | div =>
        classical
        rw [Cslib.BSS.AlgTree.evalFrom_comp_div] at h
        rw [bindFalse, Cslib.BSS.AlgTree.evalFrom_comp_div]
        by_cases h0 : b.eval x vals = 0
        · simp only [h0, ↓reduceIte] at h
          cases h
        · simp only [h0, ↓reduceIte] at h ⊢
          have hlen : (vals ++ [a.eval x vals / b.eval x vals]).length = vals.length + 1 := by simp
          rw [← hlen]
          exact evalFrom_bindFalse k x b₂ hk next _ b₁ h
  | .branch kind v yes no, vals, b₁, h => by
      classical
      rw [Cslib.BSS.AlgTree.evalFrom_branch] at h
      rw [bindFalse, Cslib.BSS.AlgTree.evalFrom_branch]
      split_ifs at h ⊢ with hb
      · exact evalFrom_bindFalse k x b₂ hk yes vals b₁ h
      · exact evalFrom_bindFalse k x b₂ hk no vals b₁ h

/-- Binary search tree comparing `y` against a sorted list of lines `(slope, intercept)` at point
coordinates `(xArg, yArg)`, assuming the line values `m * x + c` are nondecreasing along `ls`. -/
private def binSearchLines {σ : Type*} (xArg yArg : Cslib.BSS.AlgArg ℝ σ) :
    List (ℝ × ℝ) → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool
  | [], _ => .leaf false
  | hd :: tl, offset =>
      let ls := hd :: tl
      let mid := ls.length / 2
      let piv := ls.getD mid (0, 0)
      let left := ls.take mid
      let right := ls.drop (mid + 1)
      -- vals[offset] = piv.fst * x
      -- vals[offset + 1] = piv.fst * x + piv.snd
      -- vals[offset + 2] = y - (piv.fst * x + piv.snd)
      -- vals[offset + 3] = (piv.fst * x + piv.snd) - y
      .comp .mul (.const piv.fst) xArg
        (.comp .add (.val offset) (.const piv.snd)
          (.comp .sub yArg (.val (offset + 1))
            (.branch .pos (.val (offset + 2))
              (binSearchLines xArg yArg right (offset + 3))
              (.comp .sub (.val (offset + 1)) yArg
                (.branch .pos (.val (offset + 3))
                  (binSearchLines xArg yArg left (offset + 4))
                  (.leaf true))))))
termination_by ls _ => ls.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]; omega
  · simp only [List.length_take, List.length_cons]; omega

private theorem depth_binSearchLines_le {σ : Type*} (xArg yArg : Cslib.BSS.AlgArg ℝ σ) :
    ∀ (ls : List (ℝ × ℝ)) (offset : ℕ),
      (binSearchLines xArg yArg ls offset).depth ≤ 6 * (Nat.log 2 ls.length + 1) := by
  intro ls
  induction hlen : ls.length using Nat.strong_induction_on generalizing ls with
  | ind len ih =>
    intro offset
    cases ls with
    | nil => simp [binSearchLines, Cslib.BSS.AlgTree.depth]
    | cons hd tl =>
      have hpos : 0 < (hd :: tl).length := List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
      rw [binSearchLines.eq_def]
      simp only [Cslib.BSS.AlgTree.depth]
      set mid := (hd :: tl).length / 2
      set left := (hd :: tl).take mid
      set right := (hd :: tl).drop (mid + 1)
      have hleft_len : left.length ≤ len / 2 := by
        simp only [left, List.length_take, mid, hlen]; omega
      have hright_len : right.length ≤ len / 2 := by
        simp only [right, List.length_drop, mid, hlen]; omega
      have hleft_lt : left.length < len := by omega
      have hright_lt : right.length < len := by omega
      have ihL := ih left.length hleft_lt left rfl (offset + 4)
      have ihR := ih right.length hright_lt right rfl (offset + 3)
      by_cases hlen1 : len = 1
      · have hL0 : left = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hR0 : right = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hL0, hR0, binSearchLines, Cslib.BSS.AlgTree.depth, hlen1]
      · have hlen2 : 2 ≤ len := by omega
        have hlog_pos : 1 ≤ Nat.log 2 len := Nat.log_pos (by decide) hlen2
        have hlog_half : Nat.log 2 (len / 2) + 1 = Nat.log 2 len := by
          have := Nat.log_div_base 2 len
          omega
        have hL_log : Nat.log 2 left.length ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hleft_len
        have hR_log : Nat.log 2 right.length ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hright_len
        omega

private theorem evalFrom_binSearchLines {σ : Type*} (xArg yArg : Cslib.BSS.AlgArg ℝ σ)
    (x : σ → ℝ) (hx : ∀ vals, xArg.eval x vals = xArg.eval x [])
    (hy : ∀ vals, yArg.eval x vals = yArg.eval x []) :
    ∀ (ls : List (ℝ × ℝ)) (vals : List ℝ),
      ls.Pairwise (fun a b => a.fst * xArg.eval x [] + a.snd ≤ b.fst * xArg.eval x [] + b.snd) →
      (binSearchLines xArg yArg ls vals.length).evalFrom x vals =
        some (open scoped Classical in
          decide (∃ ab ∈ ls, yArg.eval x [] = ab.fst * xArg.eval x [] + ab.snd)) := by
  intro ls
  induction hlen : ls.length using Nat.strong_induction_on generalizing ls with
  | ind len ih =>
    intro vals hpair
    classical
    cases ls with
    | nil =>
      rw [binSearchLines, Cslib.BSS.AlgTree.evalFrom_leaf]
      simp
    | cons hd tl =>
      set L := hd :: tl
      set mid := L.length / 2
      have hmid_lt : mid < L.length := Nat.div_lt_self (by simp [L]) (by decide)
      set piv := L.getD mid (0, 0)
      have hpiv_eq : piv = L[mid] := by
        simp only [piv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt,
          Option.getD_some]
      have hpiv_mem : piv ∈ L := hpiv_eq ▸ List.getElem_mem hmid_lt
      set left := L.take mid
      set right := L.drop (mid + 1)
      have hsplit : L = left ++ [piv] ++ right := by
        simp only [left, right, piv, hpiv_eq, List.append_assoc, List.singleton_append]
        exact (List.take_append_drop mid L).symm.trans (by
          congr 1
          exact (List.cons_getElem_drop_succ (h := hmid_lt)).symm)
      have hpair_split : (left ++ [piv] ++ right).Pairwise
          (fun a b => a.fst * xArg.eval x [] + a.snd ≤ b.fst * xArg.eval x [] + b.snd) := by
        rw [← hsplit]; exact hpair
      have hpair_left : left.Pairwise
          (fun a b => a.fst * xArg.eval x [] + a.snd ≤ b.fst * xArg.eval x [] + b.snd) :=
        hpair.take
      have hpair_right : right.Pairwise
          (fun a b => a.fst * xArg.eval x [] + a.snd ≤ b.fst * xArg.eval x [] + b.snd) :=
        hpair.drop
      have hleft_le : ∀ ab ∈ left,
          ab.fst * xArg.eval x [] + ab.snd ≤ piv.fst * xArg.eval x [] + piv.snd := by
        intro ab hab
        have h1 := List.pairwise_append.mp hpair_split
        have h2 := List.pairwise_append.mp h1.left
        exact h2.right.right ab hab piv (List.mem_singleton.mpr rfl)
      have hright_ge : ∀ ab ∈ right,
          piv.fst * xArg.eval x [] + piv.snd ≤ ab.fst * xArg.eval x [] + ab.snd := by
        intro ab hab
        have h1 := List.pairwise_append.mp hpair_split
        exact h1.right.right piv (List.mem_append_right _ (List.mem_singleton.mpr rfl)) ab hab
      set xv := xArg.eval x []
      set yv := yArg.eval x []
      set pv := piv.fst * xv + piv.snd
      rw [binSearchLines.eq_def]
      dsimp only
      rw [Cslib.BSS.AlgTree.evalFrom_comp_mul, Cslib.BSS.AlgTree.evalFrom_comp_add,
        Cslib.BSS.AlgTree.evalFrom_comp_sub, Cslib.BSS.AlgTree.evalFrom_branch]
      simp only [hx, hy]
      simp only [Cslib.BSS.AlgArg.eval, Cslib.BSS.branchPred_pos]
      have hget0 : (vals ++ [piv.fst * xv]).getD vals.length 0 = piv.fst * xv := by simp
      rw [hget0]
      have hget1 : (vals ++ [piv.fst * xv] ++ [piv.fst * xv + piv.snd]).getD (vals.length + 1) 0 =
          pv := by
        rw [List.append_assoc]; simp [pv]
      rw [hget1]
      have hget2 : (vals ++ [piv.fst * xv] ++ [piv.fst * xv + piv.snd] ++ [yv - pv]).getD
          (vals.length + 2) 0 = yv - pv := by
        rw [List.append_assoc, List.append_assoc]; simp
      rw [hget2]
      split_ifs with hgt
      · -- `yv > pv`: only `right` can contain a match
        have hlenR : (vals ++ [piv.fst * xv] ++ [piv.fst * xv + piv.snd] ++ [yv - pv]).length =
            vals.length + 3 := by simp
        rw [← hlenR]
        rw [ih right.length (by simp only [right, List.length_drop, mid, hlen]; omega)
          right rfl _ hpair_right]
        congr 1
        refine decide_eq_decide.mpr ?_
        constructor
        · rintro ⟨ab, hab, heq⟩
          exact ⟨ab, hsplit ▸ List.mem_append_right _ hab, heq⟩
        · rintro ⟨ab, hab, heq⟩
          rw [hsplit] at hab
          rcases List.mem_append.mp hab with hlp | hr
          · rcases List.mem_append.mp hlp with hl | hp
            · have := hleft_le ab hl; linarith
            · rw [List.mem_singleton.mp hp] at heq; linarith
          · exact ⟨ab, hr, heq⟩
      · rw [Cslib.BSS.AlgTree.evalFrom_comp_sub, Cslib.BSS.AlgTree.evalFrom_branch]
        simp only [hy]
        simp only [Cslib.BSS.AlgArg.eval, Cslib.BSS.branchPred_pos]
        have hget1' : (vals ++ [piv.fst * xv] ++ [piv.fst * xv + piv.snd] ++ [yv - pv]).getD
            (vals.length + 1) 0 = pv := by
          rw [List.append_assoc, List.append_assoc]; simp [pv]
        rw [hget1']
        have hget3 : (vals ++ [piv.fst * xv] ++ [piv.fst * xv + piv.snd] ++ [yv - pv] ++
            [pv - yv]).getD (vals.length + 3) 0 = pv - yv := by
          rw [List.append_assoc, List.append_assoc, List.append_assoc]; simp
        rw [hget3]
        split_ifs with hlt
        · -- `yv < pv`: only `left` can contain a match
          have hlenL : (vals ++ [piv.fst * xv] ++ [piv.fst * xv + piv.snd] ++ [yv - pv] ++
              [pv - yv]).length = vals.length + 4 := by simp
          rw [← hlenL]
          rw [ih left.length (by simp only [left, List.length_take, mid, hlen]; omega)
            left rfl _ hpair_left]
          congr 1
          refine decide_eq_decide.mpr ?_
          constructor
          · rintro ⟨ab, hab, heq⟩
            exact ⟨ab, hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hab), heq⟩
          · rintro ⟨ab, hab, heq⟩
            rw [hsplit] at hab
            rcases List.mem_append.mp hab with hlp | hr
            · rcases List.mem_append.mp hlp with hl | hp
              · exact ⟨ab, hl, heq⟩
              · rw [List.mem_singleton.mp hp] at heq; linarith
            · have := hright_ge ab hr; linarith
        · -- `yv = pv`: exact match at `piv`
          rw [Cslib.BSS.AlgTree.evalFrom_leaf]
          congr 1
          symm
          rw [decide_eq_true_iff]
          exact ⟨piv, hpiv_mem, by linarith⟩

/-- Binary search tree on sorted critical `x`-coordinates `xs`, invoking `onEq c offset` when
`x = c` and `onSlab lo hi offset` when `x` falls in the open interval `(lo, hi)`. -/
private def binSearchX {σ : Type*} (xArg : Cslib.BSS.AlgArg ℝ σ)
    (onEq : ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    (onSlab : Option ℝ → Option ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool) :
    List ℝ → Option ℝ → Option ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool
  | [], lo, hi, offset => onSlab lo hi offset
  | hd :: tl, lo, hi, offset =>
      let xs := hd :: tl
      let mid := xs.length / 2
      let piv := xs.getD mid 0
      let left := xs.take mid
      let right := xs.drop (mid + 1)
      .comp .sub xArg (.const piv)
        (.branch .pos (.val offset)
          (binSearchX xArg onEq onSlab right (some piv) hi (offset + 1))
          (.comp .sub (.const piv) xArg
            (.branch .pos (.val (offset + 1))
              (binSearchX xArg onEq onSlab left lo (some piv) (offset + 2))
              (onEq piv (offset + 2)))))
termination_by xs _ _ _ => xs.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]; omega
  · simp only [List.length_take, List.length_cons]; omega

private theorem depth_binSearchX_le {σ : Type*} (xArg : Cslib.BSS.AlgArg ℝ σ)
    (onEq : ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    (onSlab : Option ℝ → Option ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    {dLeaf : ℕ} (hEq : ∀ c o, (onEq c o).depth ≤ dLeaf)
    (hSlab : ∀ lo hi o, (onSlab lo hi o).depth ≤ dLeaf) :
    ∀ (xs : List ℝ) (lo hi : Option ℝ) (offset : ℕ),
      (binSearchX xArg onEq onSlab xs lo hi offset).depth ≤
        4 * (Nat.log 2 xs.length + 1) + dLeaf := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind len ih =>
    intro lo hi offset
    cases xs with
    | nil =>
      simp only [binSearchX]
      have := hSlab lo hi offset
      omega
    | cons hd tl =>
      have hpos : 0 < len := by rw [← hlen]; simp
      rw [binSearchX.eq_def]
      simp only [Cslib.BSS.AlgTree.depth]
      set mid := (hd :: tl).length / 2
      set left := (hd :: tl).take mid
      set right := (hd :: tl).drop (mid + 1)
      have hleft_len : left.length ≤ len / 2 := by
        simp only [left, List.length_take, mid, hlen]; omega
      have hright_len : right.length ≤ len / 2 := by
        simp only [right, List.length_drop, mid, hlen]; omega
      set piv := (hd :: tl).getD mid 0
      have ihL := ih left.length (by omega) left rfl lo (some piv) (offset + 2)
      have ihR := ih right.length (by omega) right rfl (some piv) hi (offset + 1)
      have hE := hEq piv (offset + 2)
      by_cases hlen1 : len = 1
      · have hL0 : left = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hR0 : right = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [hL0, hR0, binSearchX]
        have hSL := hSlab lo (some piv) (offset + 2)
        have hSR := hSlab (some piv) hi (offset + 1)
        omega
      · have hlen2 : 2 ≤ len := by omega
        have hlog_pos : 1 ≤ Nat.log 2 len := Nat.log_pos (by decide) hlen2
        have hlog_half : Nat.log 2 (len / 2) + 1 = Nat.log 2 len := by
          have := Nat.log_div_base 2 len
          omega
        have hL_log : Nat.log 2 left.length ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hleft_len
        have hR_log : Nat.log 2 right.length ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hright_len
        omega

private theorem evalFrom_binSearchX {σ : Type*} (xArg : Cslib.BSS.AlgArg ℝ σ)
    (onEq : ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    (onSlab : Option ℝ → Option ℝ → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool)
    (x : σ → ℝ) (hx : ∀ vals, xArg.eval x vals = xArg.eval x [])
    (ans : Bool) (allCrit : Finset ℝ)
    (hEq : ∀ c vals, xArg.eval x [] = c → (onEq c vals.length).evalFrom x vals = some ans)
    (hSlab : ∀ lo hi vals,
      (∀ a, lo = some a → a < xArg.eval x []) →
      (∀ b, hi = some b → xArg.eval x [] < b) →
      (∀ c ∈ allCrit, (∀ a, lo = some a → a < c) → (∀ b, hi = some b → c < b) → False) →
      (onSlab lo hi vals.length).evalFrom x vals = some ans) :
    ∀ (xs : List ℝ) (lo hi : Option ℝ) (vals : List ℝ),
      xs.Pairwise (· < ·) →
      (∀ a, lo = some a → a < xArg.eval x []) →
      (∀ b, hi = some b → xArg.eval x [] < b) →
      (∀ a, lo = some a → ∀ y ∈ xs, a < y) →
      (∀ b, hi = some b → ∀ y ∈ xs, y < b) →
      (∀ c ∈ allCrit, (∀ a, lo = some a → a < c) → (∀ b, hi = some b → c < b) → c ∈ xs) →
      (binSearchX xArg onEq onSlab xs lo hi vals.length).evalFrom x vals = some ans := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind len ih =>
    intro lo hi vals hpair hlo hhi hlo_xs hhi_xs hcov
    classical
    cases xs with
    | nil =>
      rw [binSearchX]
      exact hSlab lo hi vals hlo hhi (fun c hc ha hb => absurd (hcov c hc ha hb) List.not_mem_nil)
    | cons hd tl =>
      set L := hd :: tl
      set mid := L.length / 2
      have hmid_lt : mid < L.length := Nat.div_lt_self (by simp [L]) (by decide)
      set piv := L.getD mid 0
      have hpiv_eq : piv = L[mid] := by
        simp only [piv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt,
          Option.getD_some]
      have hpiv_mem : piv ∈ L := hpiv_eq ▸ List.getElem_mem hmid_lt
      set left := L.take mid
      set right := L.drop (mid + 1)
      have hsplit : L = left ++ [piv] ++ right := by
        simp only [left, right, piv, hpiv_eq, List.append_assoc, List.singleton_append]
        exact (List.take_append_drop mid L).symm.trans (by
          congr 1
          exact (List.cons_getElem_drop_succ (h := hmid_lt)).symm)
      have hpair_split : (left ++ [piv] ++ right).Pairwise (· < ·) := hsplit ▸ hpair
      have hleft_lt : ∀ c ∈ left, c < piv := by
        intro c hc
        have h1 := List.pairwise_append.mp hpair_split
        have h2 := List.pairwise_append.mp h1.left
        exact h2.right.right c hc piv (List.mem_singleton.mpr rfl)
      have hright_gt : ∀ c ∈ right, piv < c := by
        intro c hc
        have h1 := List.pairwise_append.mp hpair_split
        exact h1.right.right piv (List.mem_append_right _ (List.mem_singleton.mpr rfl)) c hc
      set xv := xArg.eval x []
      rw [binSearchX.eq_def]
      dsimp only
      rw [Cslib.BSS.AlgTree.evalFrom_comp_sub, Cslib.BSS.AlgTree.evalFrom_branch]
      simp only [hx]
      simp only [Cslib.BSS.AlgArg.eval, Cslib.BSS.branchPred_pos]
      have hget0 : (vals ++ [xv - piv]).getD vals.length 0 = xv - piv := by simp
      rw [hget0]
      split_ifs with hgt
      · have hlenR : (vals ++ [xv - piv]).length = vals.length + 1 := by simp
        rw [← hlenR]
        refine ih right.length (by simp only [right, List.length_drop, mid, hlen]; omega)
          right rfl (some piv) hi _ hpair.drop
          (fun a ha => by cases ha; linarith) hhi
          (fun a ha y hy => by cases ha; exact hright_gt y hy)
          (fun b hb y hy => hhi_xs b hb y (hsplit ▸ List.mem_append_right _ hy)) ?_
        intro c hc hcpiv hchi
        have hclo : ∀ a, lo = some a → a < c := fun a ha =>
          lt_trans (hlo_xs a ha piv hpiv_mem) (hcpiv piv rfl)
        have hcL : c ∈ left ++ [piv] ++ right := hsplit ▸ hcov c hc hclo hchi
        rcases List.mem_append.mp hcL with hlp | hr
        · exfalso
          have hc_le : c ≤ piv := by
            rcases List.mem_append.mp hlp with hl | hp
            · exact (hleft_lt c hl).le
            · rw [List.mem_singleton.mp hp]
          have := hcpiv piv rfl
          linarith
        · exact hr
      · rw [Cslib.BSS.AlgTree.evalFrom_comp_sub, Cslib.BSS.AlgTree.evalFrom_branch]
        simp only [hx]
        simp only [Cslib.BSS.AlgArg.eval, Cslib.BSS.branchPred_pos]
        have hget1 : (vals ++ [xv - piv] ++ [piv - xv]).getD (vals.length + 1) 0 = piv - xv := by
          rw [List.append_assoc]; simp
        rw [hget1]
        split_ifs with hlt
        · have hlenL : (vals ++ [xv - piv] ++ [piv - xv]).length = vals.length + 2 := by simp
          rw [← hlenL]
          refine ih left.length (by simp only [left, List.length_take, mid, hlen]; omega)
            left rfl lo (some piv) _ hpair.take
            hlo (fun b hb => by cases hb; linarith)
            (fun a ha y hy => hlo_xs a ha y
              (hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hy)))
            (fun b hb y hy => by cases hb; exact hleft_lt y hy) ?_
          intro c hc hclo hcpiv
          have hchi : ∀ b, hi = some b → c < b := fun b hb =>
            lt_trans (hcpiv piv rfl) (hhi_xs b hb piv hpiv_mem)
          have hcL : c ∈ left ++ [piv] ++ right := hsplit ▸ hcov c hc hclo hchi
          rcases List.mem_append.mp hcL with hlp | hr
          · rcases List.mem_append.mp hlp with hl | hp
            · exact hl
            · exfalso; have := hcpiv piv rfl; rw [List.mem_singleton.mp hp] at this; linarith
          · exfalso; have := hcpiv piv rfl; have := hright_gt c hr; linarith
        · have hlen2 : (vals ++ [xv - piv] ++ [piv - xv]).length = vals.length + 2 := by simp
          rw [← hlen2]
          exact hEq piv _ (by linarith)

/-- Representative point inside the open interval `(lo, hi)` (where `a < b` whenever both bounds
are present). -/
private noncomputable def slabMidpoint : Option ℝ → Option ℝ → ℝ
  | none, none => 0
  | some a, none => a + 1
  | none, some b => b - 1
  | some a, some b => (a + b) / 2

private theorem slabMidpoint_in_slab {lo hi : Option ℝ}
    (hlt : ∀ a b, lo = some a → hi = some b → a < b) :
    (∀ a, lo = some a → a < slabMidpoint lo hi) ∧
    (∀ b, hi = some b → slabMidpoint lo hi < b) := by
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some b =>
      refine ⟨(fun _ h => by cases h), fun b' hb => ?_⟩
      cases hb; simp [slabMidpoint]
  | some a =>
    cases hi with
    | none =>
      refine ⟨fun a' ha => ?_, (fun _ h => by cases h)⟩
      cases ha; simp [slabMidpoint]
    | some b =>
      have hab : a < b := hlt a b rfl rfl
      refine ⟨fun a' ha => ?_, fun b' hb => ?_⟩
      · cases ha; simp only [slabMidpoint]; linarith
      · cases hb; simp only [slabMidpoint]; linarith

/-- Sequentially combine `k ≤ n` single-point decision trees with `bindFalse`. -/
private def combinePointTrees {σ : Type*} {n : ℕ}
    (singleTree : Fin n → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool) :
    ∀ k : ℕ, k ≤ n → ℕ → Cslib.BSS.OrdAlgTree ℝ σ Bool
  | 0, _, _ => .leaf false
  | k + 1, hk, offset =>
      bindFalse (fun o => combinePointTrees singleTree k (Nat.le_of_succ_le hk) o) offset
        (singleTree ⟨k, hk⟩ offset)

/-- **Fixed-Line `O(n log m)` `OrdAlgTree.depth` Upper Bound:**
for any fixed family of `m` affine lines `L : Fin m → AffineLineR2` in `ℝ²` and any `n : ℕ`, there
exists a canonical `Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord 2 n m) Bool` that decides Hopcroft
incidence against `L` on every `P : Fin n → Fin 2 → ℝ` with depth at most
`n * (10 * (Nat.log 2 (m ^ 2 + m) + 1))`. Thus `Ω(n^(4/3))` governs monochromatic sign-cover work
(`MonochromaticSignCover.work` / `SignCoverCertifiedOrdAlgTree.leafWork`) rather than fixed-line
non-uniform `OrdAlgTree.depth`. -/
theorem exists_fixedLines_ordAlgTree_depth_le (n m : ℕ) (L : Fin m → AffineLineR2) :
    ∃ T : Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord 2 n m) Bool,
      T.depth ≤ n * (10 * (Nat.log 2 (m ^ 2 + m) + 1)) ∧
      ∀ P : Fin n → Fin 2 → ℝ,
        T.eval (hopcroftInput P (fun j => (L j).toHyperplane)) =
          some (open scoped Classical in
            decide (HasIncidence P (fun j => (L j).toHyperplane))) := by
  classical
  -- Collect non-vertical lines and vertical `x`-coordinates
  let nvSet : Finset (ℝ × ℝ) :=
    (Finset.univ.filter fun j : Fin m => ∃ a b, L j = AffineLineR2.nonvert a b).image fun j =>
      match L j with
      | .nonvert a b => (a, b)
      | .vert _ => (0, 0)
  have hnv_mem : ∀ a b : ℝ, (a, b) ∈ nvSet ↔ ∃ j : Fin m, L j = AffineLineR2.nonvert a b := by
    intro a b
    simp only [nvSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨a', b', hj⟩, hpair⟩
      rw [hj] at hpair
      rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, ⟨a, b, hj⟩, by rw [hj]⟩
  have hnv_card : nvSet.card ≤ m := by
    calc nvSet.card ≤ (Finset.univ.filter fun j : Fin m =>
            ∃ a b, L j = AffineLineR2.nonvert a b).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
  let vertXs : Finset ℝ :=
    (Finset.univ.filter fun j : Fin m => ∃ x₀, L j = AffineLineR2.vert x₀).image fun j =>
      match L j with
      | .vert x₀ => x₀
      | .nonvert _ _ => 0
  have hvert_mem : ∀ x₀ : ℝ, x₀ ∈ vertXs ↔ ∃ j : Fin m, L j = AffineLineR2.vert x₀ := by
    intro x₀
    simp only [vertXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨x₁, hj⟩, heq⟩
      rw [hj] at heq
      subst heq
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, ⟨x₀, hj⟩, by rw [hj]⟩
  have hvert_card : vertXs.card ≤ m := by
    calc vertXs.card ≤ (Finset.univ.filter fun j : Fin m =>
            ∃ x₀, L j = AffineLineR2.vert x₀).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
  let interXs : Finset ℝ :=
    ((nvSet ×ˢ nvSet).filter fun pq => pq.fst.fst ≠ pq.snd.fst).image fun pq =>
      (pq.snd.snd - pq.fst.snd) / (pq.fst.fst - pq.snd.fst)
  have hinter_card : interXs.card ≤ m ^ 2 := by
    calc interXs.card ≤ ((nvSet ×ˢ nvSet).filter fun pq => pq.fst.fst ≠ pq.snd.fst).card :=
          Finset.card_image_le
      _ ≤ (nvSet ×ˢ nvSet).card := Finset.card_filter_le _ _
      _ = nvSet.card * nvSet.card := Finset.card_product _ _
      _ ≤ m * m := Nat.mul_le_mul hnv_card hnv_card
      _ = m ^ 2 := (sq m).symm
  let critSet : Finset ℝ := interXs ∪ vertXs
  let xs : List ℝ := critSet.sort (· ≤ ·)
  have hxs_len : xs.length ≤ m ^ 2 + m := by
    rw [Finset.length_sort]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hinter_card hvert_card)
  have hxs_sorted : xs.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort critSet (· ≤ ·)
    have hnd := Finset.sort_nodup critSet (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  -- Helper: sort `nvSet` at any reference `x₀ : ℝ`
  let sortedAt (x₀ : ℝ) : List (ℝ × ℝ) :=
    nvSet.toList.mergeSort (fun a b => decide (a.fst * x₀ + a.snd ≤ b.fst * x₀ + b.snd))
  have hsortedAt_len : ∀ x₀, (sortedAt x₀).length ≤ m := fun x₀ => by
    simp only [sortedAt, List.length_mergeSort, Finset.length_toList]
    exact hnv_card
  have hsortedAt_mem : ∀ x₀ ab, ab ∈ sortedAt x₀ ↔ ab ∈ nvSet := fun x₀ ab => by
    dsimp only [sortedAt]
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  have hsortedAt_pair : ∀ x₀, (sortedAt x₀).Pairwise
      (fun a b => a.fst * x₀ + a.snd ≤ b.fst * x₀ + b.snd) := by
    intro x₀
    have hpw := List.pairwise_mergeSort (le := fun a b : ℝ × ℝ =>
      decide (a.fst * x₀ + a.snd ≤ b.fst * x₀ + b.snd))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      nvSet.toList
    exact hpw.imp fun h => decide_eq_true_eq.mp h
  -- Inside a critical-free open slab `(lo, hi)`, ordering at `xMid` transfers to any `x ∈ (lo, hi)`
  have horder_transfer : ∀ (lo hi : Option ℝ) (x : ℝ),
      (∀ a, lo = some a → a < x) → (∀ b, hi = some b → x < b) →
      (∀ c ∈ critSet, (∀ a, lo = some a → a < c) → (∀ b, hi = some b → c < b) → False) →
      (sortedAt (slabMidpoint lo hi)).Pairwise
        (fun a b => a.fst * x + a.snd ≤ b.fst * x + b.snd) := by
    intro lo hi x hlo hhi hnocrit
    have hlo_lt_hi : ∀ a b, lo = some a → hi = some b → a < b := by
      intro a b ha hb
      exact lt_trans (hlo a ha) (hhi b hb)
    have hmid := slabMidpoint_in_slab hlo_lt_hi
    set xm := slabMidpoint lo hi
    have hpw_m := hsortedAt_pair xm
    refine hpw_m.imp_of_mem fun ha hb hle => ?_
    rename_i p q
    by_contra hgt
    have hlt : q.fst * x + q.snd < p.fst * x + p.snd := lt_of_not_ge hgt
    have hne : p.fst ≠ q.fst := by
      intro heq
      rw [heq] at hle hlt
      linarith
    let xc := (q.snd - p.snd) / (p.fst - q.fst)
    have hxc_mem : xc ∈ critSet := by
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(hsortedAt_mem xm p).mp ha, (hsortedAt_mem xm q).mp hb⟩, hne⟩
    -- Show `xc` lies between `xm` and `x`, hence strictly inside `(lo, hi)`
    have hxc_between : (xm ≤ xc ∧ xc < x) ∨ (x < xc ∧ xc ≤ xm) := by
      have hsub_ne : p.fst - q.fst ≠ 0 := sub_ne_zero.mpr hne
      rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
      · right
        have h1 : (p.fst - q.fst) * x > q.snd - p.snd := by linarith
        have h2 : (p.fst - q.fst) * xm ≤ q.snd - p.snd := by linarith
        constructor
        · rw [lt_div_iff_of_neg hneg]; linarith
        · rw [div_le_iff_of_neg hneg]; linarith
      · left
        have h1 : (p.fst - q.fst) * xm ≤ q.snd - p.snd := by linarith
        have h2 : (p.fst - q.fst) * x > q.snd - p.snd := by linarith
        constructor
        · rw [le_div_iff₀ hpos]; linarith
        · rw [div_lt_iff₀ hpos]; linarith
    refine hnocrit xc hxc_mem ?_ ?_
    · intro a ha'
      have h1 := hmid.left a ha'
      have h2 := hlo a ha'
      rcases hxc_between with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    · intro b hb'
      have h1 := hmid.right b hb'
      have h2 := hhi b hb'
      rcases hxc_between with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  -- Single-point tree for point index `i : Fin n`
  let singleTree (i : Fin n) (offset : ℕ) : Cslib.BSS.OrdAlgTree ℝ (HopcroftCoord 2 n m) Bool :=
    binSearchX (.input (.pt i 0))
      (fun c o =>
        if c ∈ vertXs then .leaf true
        else binSearchLines (.input (.pt i 0)) (.input (.pt i 1)) (sortedAt c) o)
      (fun lo hi o =>
        binSearchLines (.input (.pt i 0)) (.input (.pt i 1)) (sortedAt (slabMidpoint lo hi)) o)
      xs none none offset
  have hsingle_depth : ∀ i offset,
      (singleTree i offset).depth ≤ 10 * (Nat.log 2 (m ^ 2 + m) + 1) := by
    intro i offset
    have hlog_m : Nat.log 2 m ≤ Nat.log 2 (m ^ 2 + m) := Nat.log_mono_right (by omega)
    have hlog_xs : Nat.log 2 xs.length ≤ Nat.log 2 (m ^ 2 + m) := Nat.log_mono_right hxs_len
    have hd := depth_binSearchX_le (.input (HopcroftCoord.pt i (0 : Fin 2) : HopcroftCoord 2 n m))
      (fun c o =>
        if c ∈ vertXs then .leaf true
        else binSearchLines (.input (HopcroftCoord.pt i (0 : Fin 2) : HopcroftCoord 2 n m))
          (.input (HopcroftCoord.pt i (1 : Fin 2) : HopcroftCoord 2 n m)) (sortedAt c) o)
      (fun lo hi o =>
        binSearchLines (.input (HopcroftCoord.pt i (0 : Fin 2) : HopcroftCoord 2 n m))
          (.input (HopcroftCoord.pt i (1 : Fin 2) : HopcroftCoord 2 n m))
          (sortedAt (slabMidpoint lo hi)) o)
      (dLeaf := 6 * (Nat.log 2 m + 1))
      (fun c o => by
        split_ifs
        · simp [Cslib.BSS.AlgTree.depth]
        · exact (depth_binSearchLines_le _ _ (sortedAt c) o).trans
            (by have := Nat.log_mono_right (b := 2) (hsortedAt_len c); omega))
      (fun lo hi o =>
        (depth_binSearchLines_le _ _ (sortedAt (slabMidpoint lo hi)) o).trans
          (by have := Nat.log_mono_right (b := 2) (hsortedAt_len (slabMidpoint lo hi)); omega))
      xs none none offset
    change (binSearchX _ _ _ _ _ _ _).depth ≤ _
    omega
  -- Point-incidence correctness of `singleTree`
  have hsingle_eval : ∀ (P : Fin n → Fin 2 → ℝ) (i : Fin n) (vals : List ℝ),
      (singleTree i vals.length).evalFrom (hopcroftInput P (fun j => (L j).toHyperplane)) vals =
        some (decide (∃ j : Fin m, (L j).toHyperplane.Contains (P i))) := by
    intro P i vals
    set x := hopcroftInput P (fun j => (L j).toHyperplane)
    have hinc_iff : (∃ j : Fin m, (L j).toHyperplane.Contains (P i)) ↔
        P i 0 ∈ vertXs ∨ ∃ ab ∈ nvSet, P i 1 = ab.fst * P i 0 + ab.snd := by
      constructor
      · rintro ⟨j, hj⟩
        have hcont : (L j).Contains (P i 0, P i 1) := by
          have hp : toR2Vec (P i 0, P i 1) = P i := by
            ext c; fin_cases c <;> simp [toR2Vec]
          rw [← hp] at hj
          exact (AffineLineR2.toHyperplane_contains_iff (L j) (P i 0, P i 1)).mp hj
        cases hLj : L j with
        | vert x₀ =>
          left
          rw [hLj, AffineLineR2.contains_vert_iff] at hcont
          have hx₀ : P i 0 = x₀ := hcont
          exact (hvert_mem (P i 0)).mpr ⟨j, hx₀ ▸ hLj⟩
        | nonvert a b =>
          right
          rw [hLj, AffineLineR2.contains_nonvert_iff] at hcont
          exact ⟨(a, b), (hnv_mem a b).mpr ⟨j, hLj⟩, hcont⟩
      · rintro (hv | ⟨⟨a, b⟩, hab, heq⟩)
        · rcases (hvert_mem (P i 0)).mp hv with ⟨j, hLj⟩
          refine ⟨j, ?_⟩
          have hp : toR2Vec (P i 0, P i 1) = P i := by
            ext c; fin_cases c <;> simp [toR2Vec]
          rw [← hp, AffineLineR2.toHyperplane_contains_iff, hLj, AffineLineR2.contains_vert_iff]
        · rcases (hnv_mem a b).mp hab with ⟨j, hLj⟩
          refine ⟨j, ?_⟩
          have hp : toR2Vec (P i 0, P i 1) = P i := by
            ext c; fin_cases c <;> simp [toR2Vec]
          rw [← hp, AffineLineR2.toHyperplane_contains_iff, hLj, AffineLineR2.contains_nonvert_iff]
          exact heq
    refine evalFrom_binSearchX (.input (.pt i 0)) _ _ x (fun _ => rfl)
      (decide (∃ j : Fin m, (L j).toHyperplane.Contains (P i))) critSet ?_ ?_
      xs none none vals hxs_sorted
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun c hc _ _ => (Finset.mem_sort (· ≤ ·)).mpr hc)
    · intro c v hx_eq
      change P i 0 = c at hx_eq
      split_ifs with hcv
      · rw [Cslib.BSS.AlgTree.evalFrom_leaf]
        congr 1
        symm
        rw [decide_eq_true_iff, hinc_iff]
        exact Or.inl (hx_eq ▸ hcv)
      · have hpw : (sortedAt c).Pairwise (fun a b =>
            a.fst * ((.input (.pt i 0) : Cslib.BSS.AlgArg ℝ _).eval x []) + a.snd ≤
            b.fst * ((.input (.pt i 0) : Cslib.BSS.AlgArg ℝ _).eval x []) + b.snd) := by
          simpa [Cslib.BSS.AlgArg.eval, x, hopcroftInput, hx_eq] using hsortedAt_pair c
        rw [evalFrom_binSearchLines (.input (.pt i 0)) (.input (.pt i 1)) x
          (fun _ => rfl) (fun _ => rfl) (sortedAt c) v hpw]
        congr 1
        refine decide_eq_decide.mpr ?_
        rw [hinc_iff]
        have hnotv : P i 0 ∉ vertXs := hx_eq ▸ hcv
        simp only [Cslib.BSS.AlgArg.eval, x, hopcroftInput, hnotv, false_or]
        constructor
        · rintro ⟨ab, hab, heq⟩; exact ⟨ab, (hsortedAt_mem c ab).mp hab, heq⟩
        · rintro ⟨ab, hab, heq⟩; exact ⟨ab, (hsortedAt_mem c ab).mpr hab, heq⟩
    · intro lo hi v hlo hhi hnocrit
      have hpw : (sortedAt (slabMidpoint lo hi)).Pairwise (fun a b =>
          a.fst * ((.input (.pt i 0) : Cslib.BSS.AlgArg ℝ _).eval x []) + a.snd ≤
          b.fst * ((.input (.pt i 0) : Cslib.BSS.AlgArg ℝ _).eval x []) + b.snd) :=
        horder_transfer lo hi (P i 0) hlo hhi hnocrit
      rw [evalFrom_binSearchLines (.input (.pt i 0)) (.input (.pt i 1)) x
        (fun _ => rfl) (fun _ => rfl) (sortedAt (slabMidpoint lo hi)) v hpw]
      congr 1
      refine decide_eq_decide.mpr ?_
      rw [hinc_iff]
      have hnotv : P i 0 ∉ vertXs := fun hv =>
        hnocrit (P i 0) (Finset.mem_union_right _ hv) hlo hhi
      simp only [Cslib.BSS.AlgArg.eval, x, hopcroftInput, hnotv, false_or]
      constructor
      · rintro ⟨ab, hab, heq⟩; exact ⟨ab, (hsortedAt_mem _ ab).mp hab, heq⟩
      · rintro ⟨ab, hab, heq⟩; exact ⟨ab, (hsortedAt_mem _ ab).mpr hab, heq⟩
  -- Combine all `n` points sequentially via `combinePointTrees`
  have hcomb_depth : ∀ (k : ℕ) (hk : k ≤ n) (offset : ℕ),
      (combinePointTrees singleTree k hk offset).depth ≤
        k * (10 * (Nat.log 2 (m ^ 2 + m) + 1)) := by
    intro k
    induction k with
    | zero => intro _ _; simp [combinePointTrees, Cslib.BSS.AlgTree.depth]
    | succ k ih =>
      intro hk offset
      simp only [combinePointTrees]
      have h1 := depth_bindFalse_le
        (fun o => combinePointTrees singleTree k (Nat.le_of_succ_le hk) o)
        (fun o => ih (Nat.le_of_succ_le hk) o) offset (singleTree ⟨k, hk⟩ offset)
      have h2 := hsingle_depth ⟨k, hk⟩ offset
      have hmul : (k + 1) * (10 * (Nat.log 2 (m ^ 2 + m) + 1)) =
          10 * (Nat.log 2 (m ^ 2 + m) + 1) + k * (10 * (Nat.log 2 (m ^ 2 + m) + 1)) := by ring
      omega
  have hcomb_eval : ∀ (P : Fin n → Fin 2 → ℝ) (k : ℕ) (hk : k ≤ n) (vals : List ℝ),
      (combinePointTrees singleTree k hk vals.length).evalFrom
          (hopcroftInput P (fun j => (L j).toHyperplane)) vals =
        some (decide
          (∃ i : Fin n, i.val < k ∧ ∃ j : Fin m, (L j).toHyperplane.Contains (P i))) := by
    intro P k
    induction k with
    | zero =>
      intro _ vals
      rw [combinePointTrees, Cslib.BSS.AlgTree.evalFrom_leaf]
      simp
    | succ k ih =>
      intro hk vals
      simp only [combinePointTrees]
      have h1 := evalFrom_bindFalse
        (fun o => combinePointTrees singleTree k (Nat.le_of_succ_le hk) o)
        (hopcroftInput P (fun j => (L j).toHyperplane))
        (decide (∃ i : Fin n, i.val < k ∧ ∃ j : Fin m, (L j).toHyperplane.Contains (P i)))
        (fun v => ih (Nat.le_of_succ_le hk) v)
        (singleTree ⟨k, hk⟩ vals.length) vals _ (hsingle_eval P ⟨k, hk⟩ vals)
      rw [h1]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj⟩ | ⟨i, hik, j, hj⟩)
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, j, hj⟩
        · exact ⟨i, Nat.lt_succ_of_lt hik, j, hj⟩
      · rintro ⟨i, hik, j, hj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
        · exact Or.inr ⟨i, hlt, j, hj⟩
        · left
          have hi : i = ⟨k, hk⟩ := Fin.ext heq
          exact ⟨j, hi ▸ hj⟩
  refine ⟨combinePointTrees singleTree n le_rfl 0, hcomb_depth n le_rfl 0, fun P => ?_⟩
  have he := hcomb_eval P n le_rfl []
  change (combinePointTrees singleTree n le_rfl 0).evalFrom
      (hopcroftInput P (fun j => (L j).toHyperplane)) [] = _ at he
  rw [Cslib.BSS.AlgTree.eval, he]
  congr 1
  refine decide_eq_decide.mpr ?_
  simp only [HasIncidence]
  constructor
  · rintro ⟨i, _, j, hj⟩; exact ⟨i, j, hj⟩
  · rintro ⟨i, j, hj⟩; exact ⟨i, i.isLt, j, hj⟩

/-! ### Section 6: Hyperplane and line incidence `SumOfTerms` semigroup tradeoffs -/

/-- The finite set of dictionary terms (`Fin s`) reachable from wire `w` in a `SumOfTerms`
program `p` with `0` inputs. -/
private def wireTerms {s g : ℕ} :
    Cslib.Circuits.Program (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 g →
      Cslib.Circuits.Wire 0 g → Finset (Fin s)
  | .empty, .input i => Fin.elim0 i
  | .empty, .gate k => Fin.elim0 k
  | .gate _ _, .input i => Fin.elim0 i
  | .gate p line, .gate k =>
      Fin.lastCases
        (match line.op, line.wires with
          | .term t, _ => {t}
          | .add, wires => wireTerms p (wires 0) ∪ wireTerms p (wires 1))
        (fun k' => wireTerms p (.gate k'))
        k

/-- All dictionary terms appearing as `.term t` gates in a `SumOfTerms` program `p`. -/
private def programTerms {s g : ℕ} :
    Cslib.Circuits.Program (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 g → Finset (Fin s)
  | .empty => ∅
  | .gate p line =>
      match line.op with
      | .term t => insert t (programTerms p)
      | .add => programTerms p

private theorem wireTerms_subset_programTerms {s g : ℕ}
    (p : Cslib.Circuits.Program (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 g)
    (w : Cslib.Circuits.Wire 0 g) : wireTerms p w ⊆ programTerms p := by
  induction p with
  | empty =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k => exact Fin.elim0 k
  | gate p line ih =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k =>
      cases k using Fin.lastCases with
      | last =>
        simp only [wireTerms, programTerms, Fin.lastCases_last]
        cases line with
        | mk op wires =>
          cases op with
          | term t =>
            intro x hx
            rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_insert_self t _
          | add =>
            exact Finset.union_subset (ih _) (ih _)
      | cast k' =>
        simp only [wireTerms, programTerms, Fin.lastCases_castSucc]
        have hsub := ih (.gate k')
        cases line.op with
        | term t => exact hsub.trans (Finset.subset_insert t _)
        | add => exact hsub

private theorem card_programTerms_le_termCost {s g : ℕ}
    (p : Cslib.Circuits.Program (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 g) :
    (programTerms p).card ≤ p.cost Cslib.Circuits.SumOfTerms.termCost := by
  induction p with
  | empty => simp [programTerms]
  | gate p line ih =>
    rw [Cslib.Circuits.Program.cost_gate]
    simp only [programTerms]
    cases line.op with
    | term t =>
      simp only [Cslib.Circuits.SumOfTerms.termCost, Cslib.Circuits.SumOfTerms.dictionaryCost_term]
      exact (Finset.card_insert_le t _).trans (Nat.add_le_add_right ih 1)
    | add =>
      simp only [Cslib.Circuits.SumOfTerms.termCost, Cslib.Circuits.SumOfTerms.dictionaryCost_add,
        add_zero]
      exact ih

private theorem trace_supportInterpretation_eq_biUnion_wireTerms {s n g : ℕ}
    (cells : Fin s → Finset (Fin n))
    (p : Cslib.Circuits.Program (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 g)
    (w : Cslib.Circuits.Wire 0 g) :
    p.trace (Cslib.Circuits.SumOfTerms.supportInterpretation cells) Fin.elim0 w =
      (wireTerms p w).biUnion cells := by
  induction p with
  | empty =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k => exact Fin.elim0 k
  | gate p line ih =>
    cases w with
    | input i => exact Fin.elim0 i
    | gate k =>
      cases k using Fin.lastCases with
      | last =>
        simp only [Cslib.Circuits.Program.trace, Cslib.Circuits.Wire.elim_gate,
          Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval,
          wireTerms, Fin.lastCases_last]
        cases line with
        | mk op wires =>
          cases op with
          | term t =>
            simp [Cslib.Circuits.SumOfTerms.supportInterpretation]
          | add =>
            simp only [Cslib.Circuits.SumOfTerms.supportInterpretation, Function.comp_apply]
            have h0 := ih (wires 0)
            have h1 := ih (wires 1)
            simp only [Cslib.Circuits.Program.trace] at h0 h1
            rw [h0, h1, Finset.union_biUnion]
      | cast k' =>
        simp only [wireTerms, Fin.lastCases_castSucc]
        have h0 := ih (.gate k')
        simpa [Cslib.Circuits.Program.trace] using h0

/-- **General `(α, β)` Pure-Math Incidence `=>` Point-on-Hyperplane Semigroup Space–Query
Tradeoff on Canonical `SumOfTerms` Circuits:**
if injective `(P, H)` in `ℝ^d` satisfies `SatisfiesIncidenceBound` (`α < 1`, `β < 1`, `0 < C₀`)
and every hyperplane contains at most `B` points of `P`, then for any `s` precomputed storage
cells `cells : Fin s → Finset (Fin n)` and canonical `SumOfTerms` query circuits
`queries : Fin m → Circuit (SumOfTerms.signature (Fin s)) 0 1` faithfully computing each
hyperplane's incident point set under `SumOfTerms.supportInterpretation cells` (point-on-hyperplane
incidence queries, distinct from orthogonal range searching):
`I(P, H) ≤ 4 * C₀ * B * s + max (4 * C₀) ((2 * C₀)^(1 / (1 - α))) * ∑ j, termCost (queries j)`. -/
theorem hyperplaneSemigroupRange_tradeoff_of_incidenceBound {d n m s B : ℕ}
    {P : Fin n ↪ Fin d → ℝ} {H : Fin m ↪ AffineHyperplane d} {α β C₀ : ℝ}
    (hα : α < 1) (hβ : β < 1) (hC₀ : 0 < C₀)
    (hinc : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H) α β C₀)
    (hB : ∀ j : Fin m, (letI := Classical.propDecidable;
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card) ≤ B)
    (cells : Fin s → Finset (Fin n))
    (queries : Fin m →
      Cslib.Circuits.Circuit (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 1)
    (hcomp : ∀ j : Fin m,
      (queries j).Computes (Cslib.Circuits.SumOfTerms.supportInterpretation cells)
        (fun _ _ => letI := Classical.propDecidable;
          Finset.univ.filter fun i : Fin n => (H j).Contains (P i))) :
    (incidenceIdxCount P H : ℝ) ≤
      4 * C₀ * (B : ℝ) * (s : ℝ) +
        max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α))) *
          ((∑ j : Fin m, (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost : ℕ) : ℝ) := by
  classical
  set M := max (4 * C₀) ((2 * C₀) ^ (1 / (1 - α)))
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let Q : Fin m → Finset (Fin s) := fun j => wireTerms (queries j).program ((queries j).outputs 0)
  let V : Fin s → Finset (Fin m) := fun k => Finset.univ.filter fun j : Fin m => k ∈ Q j
  have hQ_biUnion : ∀ j : Fin m,
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)) = (Q j).biUnion cells := by
    intro j
    have hev := congrFun (hcomp j Fin.elim0) 0
    rw [Cslib.Circuits.Circuit.eval, Function.comp_apply,
      trace_supportInterpretation_eq_biUnion_wireTerms] at hev
    exact hev.symm
  have hQ_card : ∀ j : Fin m,
      (Q j).card ≤ (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost := fun j =>
    (Finset.card_le_card (wireTerms_subset_programTerms _ _)).trans
      (card_programTerms_le_termCost _)
  -- Double-count incidences across cells
  have hinc_le_sum : incidenceIdxCount P H ≤ ∑ k : Fin s, (cells k).card * (V k).card := by
    have hsum_j : incidenceIdxCount P H =
        ∑ j : Fin m, (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card := by
      unfold incidenceIdxCount
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter]
    rw [hsum_j]
    have hstep1 : ∑ j : Fin m,
        (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card ≤
        ∑ j : Fin m, ∑ k ∈ Q j, (cells k).card := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hQ_biUnion j]
      exact Finset.card_biUnion_le
    refine hstep1.trans_eq ?_
    have hswap : ∑ j : Fin m, ∑ k ∈ Q j, (cells k).card =
        ∑ j : Fin m, ∑ k : Fin s, if k ∈ Q j then (cells k).card else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Bound each cell's contribution via `biclique_card_le_of_satisfiesIncidenceBound`
  have hcell_bound : ∀ k : Fin s,
      ((cells k).card : ℝ) * ((V k).card : ℝ) ≤ 4 * C₀ * (B : ℝ) + M * ((V k).card : ℝ) := by
    intro k
    have hbic : ∀ p ∈ (cells k).map P, ∀ h ∈ (V k).map H, h.Contains p := by
      intro p hp h hh
      rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hh with ⟨j, hj, rfl⟩
      have hkQ : k ∈ Q j := (Finset.mem_filter.mp hj).right
      have hi_mem : i ∈ (Q j).biUnion cells := Finset.mem_biUnion.mpr ⟨k, hkQ, hi⟩
      rw [← hQ_biUnion j] at hi_mem
      exact (Finset.mem_filter.mp hi_mem).right
    have htri := biclique_card_le_of_satisfiesIncidenceBound hα hβ hC₀ hinc
      (Finset.map_subset_map.mpr (Finset.subset_univ _))
      (Finset.map_subset_map.mpr (Finset.subset_univ _)) hbic
    rw [Finset.card_map, Finset.card_map] at htri
    rcases htri with hu | hv
    · have h1 : ((cells k).card : ℝ) * ((V k).card : ℝ) ≤ M * ((V k).card : ℝ) :=
        mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
      have h2 : (0 : ℝ) ≤ 4 * C₀ * (B : ℝ) := by positivity
      linarith
    · by_cases hV0 : V k = ∅
      · rw [hV0, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero, add_zero]
        positivity
      · obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hV0
        have hkQ : k ∈ Q j₀ := (Finset.mem_filter.mp hj₀).right
        have hsub : cells k ⊆ Finset.univ.filter fun i : Fin n => (H j₀).Contains (P i) := by
          rw [hQ_biUnion j₀]
          exact Finset.subset_biUnion_of_mem cells hkQ
        have hU_le_B : ((cells k).card : ℝ) ≤ (B : ℝ) :=
          Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (hB j₀))
        have h1 : ((cells k).card : ℝ) * ((V k).card : ℝ) ≤ (B : ℝ) * (4 * C₀) :=
          mul_le_mul hU_le_B hv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 : (0 : ℝ) ≤ M * ((V k).card : ℝ) := mul_nonneg hM_nn (Nat.cast_nonneg _)
        linarith
  have hsum_V : ∑ k : Fin s, (V k).card ≤
      ∑ j : Fin m, (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost := by
    have h1 : ∑ k : Fin s, (V k).card = ∑ j : Fin m, (Q j).card := by
      calc ∑ k : Fin s, (V k).card
          = ∑ k : Fin s, ∑ j : Fin m, if k ∈ Q j then 1 else 0 :=
            Finset.sum_congr rfl fun k _ => Finset.card_filter _ _
        _ = ∑ j : Fin m, ∑ k : Fin s, if k ∈ Q j then 1 else 0 := Finset.sum_comm
        _ = ∑ j : Fin m, (Q j).card := Finset.sum_congr rfl fun j _ => by
            rw [← Finset.card_filter]
            congr 1
            ext k
            simp
    rw [h1]
    exact Finset.sum_le_sum fun j _ => hQ_card j
  have hreal_inc : (incidenceIdxCount P H : ℝ) ≤
      ∑ k : Fin s, ((cells k).card : ℝ) * ((V k).card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hinc_le_sum
    simpa only [Nat.cast_sum, Nat.cast_mul] using h
  calc (incidenceIdxCount P H : ℝ)
      ≤ ∑ k : Fin s, ((cells k).card : ℝ) * ((V k).card : ℝ) := hreal_inc
    _ ≤ ∑ k : Fin s, (4 * C₀ * (B : ℝ) + M * ((V k).card : ℝ)) :=
        Finset.sum_le_sum fun k _ => hcell_bound k
    _ = 4 * C₀ * (B : ℝ) * (s : ℝ) + M * ((∑ k : Fin s, (V k).card : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]
        ring
    _ ≤ 4 * C₀ * (B : ℝ) * (s : ℝ) +
          M * ((∑ j : Fin m,
            (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost : ℕ) : ℝ) := by
        gcongr

/-- **Unconditional `s * q ^ 3 = Ω(n ^ 2)` Point-on-Line Incidence Semigroup Space–Query Tradeoff
in `ℝ²`:** for every `n, q : ℕ` with `1 ≤ q` and `2 * (1024 * q) ^ 2 ≤ n`, there exists an
explicit `n`-point configuration `P` and `m`-line family `H` in `ℝ²` (chosen after `(n, q)`) such
that every faithful `s`-cell, `q`-query `SumOfTerms.supportInterpretation` scheme computing each
line's incident point set (point-on-line incidence queries, not orthogonal range searching)
satisfies `n ^ 2 ≤ 512 * 1024 ^ 3 * s * q ^ 3`. -/
theorem lineSemigroupRange_tradeoff_r2 {n q : ℕ} (hq : 1 ≤ q) (hn : 2 * (1024 * q) ^ 2 ≤ n) :
    ∃ (P : Fin n ↪ Fin 2 → ℝ) (m : ℕ) (H : Fin m ↪ AffineHyperplane 2),
      ∀ (s : ℕ) (cells : Fin s → Finset (Fin n))
        (queries : Fin m →
          Cslib.Circuits.Circuit (Cslib.Circuits.SumOfTerms.signature (Fin s)) 0 1),
        (∀ j : Fin m, (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost ≤ q) →
        (∀ j : Fin m,
          (queries j).Computes (Cslib.Circuits.SumOfTerms.supportInterpretation cells)
            (fun _ _ => open scoped Classical in
              Finset.univ.filter fun i : Fin n => (H j).Contains (P i))) →
        n ^ 2 ≤ 512 * 1024 ^ 3 * s * q ^ 3 := by
  classical
  set a := 1024 * q
  set b := n / (2 * a ^ 2)
  have ha_pos : 1 ≤ a := by omega
  have ha2_pos : 0 < 2 * a ^ 2 := by positivity
  have hb_pos : 1 ≤ b := Nat.div_pos hn ha2_pos
  have hcore_le : 2 * a ^ 2 * b ≤ n := Nat.mul_div_le n (2 * a ^ 2)
  have hn_le : n ≤ 4 * a ^ 2 * b := by
    have hlt : n < 2 * a ^ 2 * (b + 1) := by
      have h1 := Nat.lt_mul_div_succ n ha2_pos
      simpa only [mul_comm (n / (2 * a ^ 2) + 1)] using h1
    have hb1 : b + 1 ≤ 2 * b := by omega
    nlinarith
  -- Construct `P : Fin n ↪ Fin 2 → ℝ`: first `2 * a ^ 2 * b` points are `elekesRectPoints a b`,
  -- remaining `n - 2 * a ^ 2 * b` points are `(-1, a * b + t)` (disjoint from all lines in `H`).
  let ptR2 : Fin n → ℝ × ℝ := fun i =>
    if hi : i.val < 2 * a ^ 2 * b then
      let xy := finProdFinEquiv.symm
        ((⟨i.val, hi⟩ : Fin (2 * a ^ 2 * b)).cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))
      ((xy.fst.val : ℝ), (xy.snd.val : ℝ))
    else
      ((-1 : ℝ), ((a * b + (i.val - 2 * a ^ 2 * b) : ℕ) : ℝ))
  have hptR2_inj : Function.Injective ptR2 := by
    intro i₁ i₂ heq
    dsimp only [ptR2] at heq
    split_ifs at heq with h1 h2 h2
    · rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩
      have hx' : (finProdFinEquiv.symm ((⟨i₁.val, h1⟩ : Fin _).cast _)).fst =
          (finProdFinEquiv.symm ((⟨i₂.val, h2⟩ : Fin _).cast _)).fst :=
        Fin.ext (Nat.cast_injective hx)
      have hy' : (finProdFinEquiv.symm ((⟨i₁.val, h1⟩ : Fin _).cast _)).snd =
          (finProdFinEquiv.symm ((⟨i₂.val, h2⟩ : Fin _).cast _)).snd :=
        Fin.ext (Nat.cast_injective hy)
      have hpair := Prod.ext hx' hy'
      have happ := congrArg (fun p => (finProdFinEquiv p).val) hpair
      simp only [Equiv.apply_symm_apply, Fin.val_cast] at happ
      exact Fin.ext happ
    · exfalso
      have hx := (Prod.ext_iff.mp heq).left
      have hnn : (0 : ℝ) ≤ ((finProdFinEquiv.symm
          ((⟨i₁.val, h1⟩ : Fin (2 * a ^ 2 * b)).cast
            (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))).fst.val : ℝ) := Nat.cast_nonneg _
      linarith
    · exfalso
      have hx := (Prod.ext_iff.mp heq).left
      have hnn : (0 : ℝ) ≤ ((finProdFinEquiv.symm
          ((⟨i₂.val, h2⟩ : Fin (2 * a ^ 2 * b)).cast
            (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))).fst.val : ℝ) := Nat.cast_nonneg _
      linarith
    · rcases Prod.ext_iff.mp heq with ⟨_, hy⟩
      have hy' := Nat.cast_injective hy
      exact Fin.ext (by omega)
  let P : Fin n ↪ Fin 2 → ℝ :=
    ⟨fun i => toR2Vec (ptR2 i), toR2Vec_injective.comp hptR2_inj⟩
  -- Construct `H : Fin (a * b ^ 2) ↪ AffineHyperplane 2` from `elekesRectLines a b`
  let lineR2 : Fin (a * b ^ 2) → AffineLineR2 := fun j =>
    let uv := finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))
    AffineLineR2.nonvert (uv.fst.val : ℝ) (uv.snd.val : ℝ)
  have hlineR2_inj : Function.Injective lineR2 := by
    intro j₁ j₂ heq
    dsimp only [lineR2] at heq
    simp only [AffineLineR2.nonvert.injEq] at heq
    have hpair : finProdFinEquiv.symm (j₁.cast (by ring : a * b ^ 2 = b * (a * b))) =
        finProdFinEquiv.symm (j₂.cast (by ring : a * b ^ 2 = b * (a * b))) :=
      Prod.ext (Fin.ext (Nat.cast_injective heq.left)) (Fin.ext (Nat.cast_injective heq.right))
    have happ := congrArg (fun p => (finProdFinEquiv p).val) hpair
    simp only [Equiv.apply_symm_apply, Fin.val_cast] at happ
    exact Fin.ext happ
  let H : Fin (a * b ^ 2) ↪ AffineHyperplane 2 :=
    ⟨fun j => (lineR2 j).toHyperplane, AffineLineR2.toHyperplane_injective.comp hlineR2_inj⟩
  refine ⟨P, a * b ^ 2, H, ?_⟩
  intro s cells queries hq_bound hcomp
  -- Discharge `SatisfiesIncidenceBound` from `szemerediTrotter_incidences_le`
  have hP_img : Finset.univ.map P = (Finset.univ.image ptR2).image toR2Vec := by
    ext x
    simp [P]
  have hH_img : Finset.univ.map H = (Finset.univ.image lineR2).image AffineLineR2.toHyperplane := by
    ext h
    simp [H]
  have hinc_bound : SatisfiesIncidenceBound (Finset.univ.map P) (Finset.univ.map H)
      (2 / 3 : ℝ) (2 / 3 : ℝ) 4 := by
    rw [hP_img, hH_img]
    exact satisfiesIncidenceBound_r2_of_szemerediTrotter _ _
  -- Padding points lie on zero lines of `lineR2`; core points match `elekesRectPoints a b`
  have hpad_miss : ∀ (i : Fin n) (j : Fin (a * b ^ 2)), ¬ (i.val < 2 * a ^ 2 * b) →
      ¬ (lineR2 j).Contains (ptR2 i) := by
    intro i j hi hcont
    dsimp only [ptR2, lineR2] at hcont
    rw [dite_eq_right_of_eq_false (eq_false hi), AffineLineR2.contains_nonvert_iff] at hcont
    set uv := finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))
    have hv_lt : uv.snd.val < a * b := uv.snd.isLt
    have hu_nn : (0 : ℝ) ≤ (uv.fst.val : ℝ) := Nat.cast_nonneg _
    have hv_r : (uv.snd.val : ℝ) < ((a * b : ℕ) : ℝ) := Nat.cast_lt.mpr hv_lt
    have hy_ge : ((a * b : ℕ) : ℝ) ≤ ((a * b + (i.val - 2 * a ^ 2 * b) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ _)
    linarith
  have hline_mem_rect : ∀ j : Fin (a * b ^ 2), lineR2 j ∈ elekesRectLines a b := by
    intro j
    dsimp only [lineR2, elekesRectLines]
    set uv := finProdFinEquiv.symm (j.cast (by ring : a * b ^ 2 = b * (a * b)))
    exact Finset.mem_image.mpr ⟨(uv.fst.val, uv.snd.val),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr uv.fst.isLt,
        Finset.mem_range.mpr uv.snd.isLt⟩, rfl⟩
  have hline_card_eq : ∀ j : Fin (a * b ^ 2),
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card = a := by
    intro j
    have hbij : (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card =
        ((elekesRectPoints a b).filter fun p => (lineR2 j).Contains p).card := by
      refine Finset.card_bij (fun i _ => ptR2 i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        have hcont : (lineR2 j).Contains (ptR2 i) :=
          (AffineLineR2.toHyperplane_contains_iff (lineR2 j) (ptR2 i)).mp hi.right
        have hlt : i.val < 2 * a ^ 2 * b := by
          by_contra hge
          exact hpad_miss i j hge hcont
        refine ⟨?_, hcont⟩
        dsimp only [ptR2, elekesRectPoints]
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        set xy := finProdFinEquiv.symm
          ((⟨i.val, hlt⟩ : Fin (2 * a ^ 2 * b)).cast (by ring : 2 * a ^ 2 * b = a * (2 * a * b)))
        exact Finset.mem_image.mpr ⟨(xy.fst.val, xy.snd.val),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr xy.fst.isLt,
            Finset.mem_range.mpr xy.snd.isLt⟩, rfl⟩
      · intro i₁ _ i₂ _ h
        exact hptR2_inj h
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases Finset.mem_image.mp hp.left with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        rw [Finset.mem_range] at hx hy
        let idx : Fin (2 * a ^ 2 * b) :=
          (finProdFinEquiv (⟨x, hx⟩, ⟨y, hy⟩)).cast (by ring : a * (2 * a * b) = 2 * a ^ 2 * b)
        let i : Fin n := ⟨idx.val, lt_of_lt_of_le idx.isLt hcore_le⟩
        have hpt : ptR2 i = ((x : ℝ), (y : ℝ)) := by
          dsimp only [ptR2, i]
          rw [dite_eq_left_of_eq_true (eq_true idx.isLt)]
          have hfin : ((⟨idx.val, idx.isLt⟩ : Fin (2 * a ^ 2 * b)).cast
              (by ring : 2 * a ^ 2 * b = a * (2 * a * b))) =
              finProdFinEquiv (⟨x, hx⟩, ⟨y, hy⟩) := by
            apply Fin.ext
            simp [idx]
          rw [hfin, Equiv.symm_apply_apply]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpt⟩
        change (lineR2 j).toHyperplane.Contains (toR2Vec (ptR2 i))
        rw [AffineLineR2.toHyperplane_contains_iff, hpt]
        exact hp.right
    rw [hbij, elekesRect_line_card a b (hline_mem_rect j)]
  have hB : ∀ j : Fin (a * b ^ 2),
      (Finset.univ.filter fun i : Fin n => (H j).Contains (P i)).card ≤ a :=
    fun j => (hline_card_eq j).le
  have hinc_eq : incidenceIdxCount P H = a ^ 2 * b ^ 2 := by
    unfold incidenceIdxCount
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    have h1 : ∑ j : Fin (a * b ^ 2), ∑ i : Fin n, (if (H j).Contains (P i) then 1 else 0) =
        ∑ j : Fin (a * b ^ 2), a := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter, hline_card_eq j]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have htrade := hyperplaneSemigroupRange_tradeoff_of_incidenceBound (B := a)
    (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num : (2 / 3 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 4) hinc_bound hB cells queries hcomp
  rw [hinc_eq] at htrade
  have hpow : ((2 * (4 : ℝ)) ^ (1 / (1 - (2 / 3 : ℝ)))) = 512 := by
    rw [show (1 / (1 - (2 / 3 : ℝ))) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hmax : max (4 * (4 : ℝ)) ((2 * (4 : ℝ)) ^ (1 / (1 - (2 / 3 : ℝ)))) = 512 := by
    rw [hpow]; norm_num
  rw [hmax] at htrade
  have hsum_q : ∑ j : Fin (a * b ^ 2),
      (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost ≤ a * b ^ 2 * q := by
    calc ∑ j : Fin (a * b ^ 2), (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost
        ≤ ∑ _j : Fin (a * b ^ 2), q := Finset.sum_le_sum fun j _ => hq_bound j
      _ = a * b ^ 2 * q := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_qr : ((∑ j : Fin (a * b ^ 2),
      (queries j).program.cost Cslib.Circuits.SumOfTerms.termCost : ℕ) : ℝ) ≤
      (a * b ^ 2 * q : ℕ) := Nat.cast_le.mpr hsum_q
  have hineq_r : ((a ^ 2 * b ^ 2 : ℕ) : ℝ) ≤
      16 * (a : ℝ) * (s : ℝ) + 512 * ((a * b ^ 2 * q : ℕ) : ℝ) := by
    linarith
  have hineq_nat : a ^ 2 * b ^ 2 ≤ 16 * a * s + 512 * (a * b ^ 2 * q) := by
    exact_mod_cast hineq_r
  have hhalf : 512 * (a * b ^ 2 * q) * 2 = a ^ 2 * b ^ 2 := by
    dsimp only [a]; ring
  have hab2_le : a * b ^ 2 ≤ 32 * s := by
    have h1 : a * (a * b ^ 2) ≤ a * (32 * s) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  calc n ^ 2
      ≤ (4 * a ^ 2 * b) ^ 2 := Nat.pow_le_pow_left hn_le 2
    _ = 16 * a ^ 3 * (a * b ^ 2) := by ring
    _ ≤ 16 * a ^ 3 * (32 * s) := Nat.mul_le_mul_left _ hab2_le
    _ = 512 * 1024 ^ 3 * s * q ^ 3 := by dsimp only [a]; ring

/-! ### Section 7: Unbounded-depth canonical `Monotone` OR-circuit lower bound (`andCost = 0`) -/

/-- Any connected edge set `E` on a finite set `V` satisfies `V.card - 1 ≤ E.card`, proved via
Mathlib's spanning-tree extraction (`SimpleGraph.Connected.exists_isTree_le` and
`SimpleGraph.IsTree.card_edgeFinset`). -/
private theorem card_sub_one_le_of_connected {α : Type*}
    (V : Finset α) (E : Finset (α × α))
    (hconn : ∀ x ∈ V, ∀ y ∈ V, Relation.EqvGen (fun a b => (a, b) ∈ E) x y) :
    V.card - 1 ≤ E.card := by
  classical
  by_cases hV : V = ∅
  · simp [hV]
  · obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hV
    let W : Finset α := V ∪ E.image Prod.fst ∪ E.image Prod.snd
    have hV_sub_W : V ⊆ W :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hfst_W : ∀ {a b : α}, (a, b) ∈ E → a ∈ W := fun {a b} h =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩))
    have hsnd_W : ∀ {a b : α}, (a, b) ∈ E → b ∈ W := fun {a b} h =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), h, rfl⟩)
    have hEqv_W : ∀ {a b : α}, Relation.EqvGen (fun u v => (u, v) ∈ E) a b →
        a = b ∨ (a ∈ W ∧ b ∈ W) := by
      intro a b h
      induction h with
      | rel u v huv => exact Or.inr ⟨hfst_W huv, hsnd_W huv⟩
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨ha, hb⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩
    let G : SimpleGraph ↥W := SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ E
    have hreach : ∀ {a b : α}, Relation.EqvGen (fun u v => (u, v) ∈ E) a b →
        ∀ (ha : a ∈ W) (hb : b ∈ W), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel u v huv =>
        intro hu hv
        by_cases heq : u = v
        · subst heq; exact SimpleGraph.Reachable.rfl
        · exact SimpleGraph.Adj.reachable ⟨fun hsub => heq (congrArg Subtype.val hsub), Or.inl huv⟩
      | refl _ => intro _ _; exact SimpleGraph.Reachable.rfl
      | symm _ _ _ ih => intro hu hv; exact (ih hv hu).symm
      | trans _ v _ h1 _ ih1 ih2 =>
        intro hu hw
        have hv : v ∈ W := by
          rcases hEqv_W h1 with rfl | ⟨_, hv⟩
          · exact hu
          · exact hv
        exact (ih1 hu hv).trans (ih2 hv hw)
    let comp := G.connectedComponentMk ⟨x₀, hV_sub_W hx₀⟩
    obtain ⟨T, hTG, hT⟩ := comp.connected_toSimpleGraph.exists_isTree_le
    have hV_le_comp : V.card ≤ Fintype.card ↥comp := by
      have hinj : Function.Injective (fun y : ↥V =>
          (⟨⟨y.val, hV_sub_W y.prop⟩, by
            exact SimpleGraph.ConnectedComponent.sound (hreach (hconn x₀ hx₀ y.val y.prop)
              (hV_sub_W hx₀) (hV_sub_W y.prop)).symm⟩ : ↥comp)) := by
        intro y₁ y₂ h
        exact Subtype.ext (congrArg (fun z : ↥comp => z.val.val) h)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
    have hT_le_E : T.edgeFinset.card ≤ E.card := by
      let f : Sym2 ↥comp → Sym2 α := Sym2.map fun u => u.val.val
      have hf_inj : Function.Injective f :=
        Sym2.map.injective (Subtype.val_injective.comp Subtype.val_injective)
      have hsub : T.edgeFinset.image f ⊆ E.image fun ab => s(ab.fst, ab.snd) := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, heT, rfl⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadjT : T.Adj u v := SimpleGraph.mem_edgeFinset.mp heT
          have hadjG : G.Adj u.val v.val := hTG hadjT
          rcases hadjG.right with huv | hvu
          · exact Finset.mem_image.mpr ⟨(u.val.val, v.val.val), huv, rfl⟩
          · exact Finset.mem_image.mpr ⟨(v.val.val, u.val.val), hvu, Sym2.eq_swap⟩
      calc T.edgeFinset.card
          = (T.edgeFinset.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (E.image fun ab => s(ab.fst, ab.snd)).card := Finset.card_le_card hsub
        _ ≤ E.card := Finset.card_image_le
    have htree_card := hT.card_edgeFinset
    omega

/-- Singleton support of wire `w` in a monotone program `p`: inputs `i` that make `w` true on
basis vector `e_i`. -/
private def wireSupport {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (w : Cslib.Circuits.Wire n g) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    p.trace Cslib.Circuits.Monotone.interpretation (fun i' => decide (i' = i)) w = true

/-- Set of `.or` gates of support size `≥ 2` reachable from wire `w` in an AND-free monotone
program `p`. -/
private def bigOrGates {n g : ℕ} :
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g) →
      Cslib.Circuits.Wire n g → Finset (Fin g)
  | .empty, .input _ => ∅
  | .empty, .gate k => Fin.elim0 k
  | .gate _ _, .input _ => ∅
  | .gate p line, .gate k =>
      Fin.lastCases
        (match line.op, line.wires with
          | .or, wires =>
              if 2 ≤ (wireSupport (p.gate line) (.gate (Fin.last _))).card then
                insert (Fin.last _)
                  ((bigOrGates p (wires 0)).image Fin.castSucc ∪
                    (bigOrGates p (wires 1)).image Fin.castSucc)
              else ∅
          | _, _ => ∅)
        (fun k' => (bigOrGates p (.gate k')).image Fin.castSucc)
        k

private theorem wireSupport_gate_castSucc {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (line : Cslib.Circuits.Line Cslib.Circuits.Monotone.signature n g)
    (w : Cslib.Circuits.Wire n g) :
    wireSupport (p.gate line) w.castSucc = wireSupport p w := by
  ext i
  simp [wireSupport, Cslib.Circuits.Program.trace_gate_castSucc]

private theorem wireSupport_gate_castSucc_idx {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (line : Cslib.Circuits.Line Cslib.Circuits.Monotone.signature n g)
    (k : Fin g) :
    wireSupport (p.gate line) (.gate k.castSucc) = wireSupport p (.gate k) :=
  wireSupport_gate_castSucc p line (.gate k)

private theorem trace_zero_false_and_support_or {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (line : Cslib.Circuits.Line Cslib.Circuits.Monotone.signature n g)
    (hop : line.op = .or)
    (hzero : (p.gate line).trace Cslib.Circuits.Monotone.interpretation (fun _ => false)
        (.gate (Fin.last g)) = false) :
    p.trace Cslib.Circuits.Monotone.interpretation (fun _ => false) (line.wires (hop ▸ 0)) = false ∧
    p.trace Cslib.Circuits.Monotone.interpretation (fun _ => false) (line.wires (hop ▸ 1)) = false ∧
    wireSupport (p.gate line) (.gate (Fin.last g)) =
      wireSupport p (line.wires (hop ▸ 0)) ∪ wireSupport p (line.wires (hop ▸ 1)) := by
  cases line with
  | mk op wires =>
    dsimp only at hop hzero ⊢
    subst hop
    simp only [Cslib.Circuits.Program.trace, Cslib.Circuits.Wire.elim_gate,
      Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval,
      Cslib.Circuits.Monotone.interpretation_or, Function.comp_apply, Bool.or_eq_false_iff] at hzero
    refine ⟨hzero.left, hzero.right, ?_⟩
    ext i
    rw [Finset.mem_union, wireSupport, wireSupport, wireSupport, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Cslib.Circuits.Program.trace,
      Cslib.Circuits.Wire.elim_gate, Cslib.Circuits.Program.eval_gate_last,
      Cslib.Circuits.Line.eval, Cslib.Circuits.Monotone.interpretation_or, Function.comp_apply,
      Bool.or_eq_true]

/-- Global edge assignment for each gate `k : Fin g` of a monotone program `p`: if gate `k` is an
`.or` gate whose two input wires both have nonempty singleton support, assign one connecting edge
between them; otherwise `∅`. -/
private noncomputable def gateEdge {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (k : Fin g) : Finset (Fin n × Fin n) :=
  open scoped Classical in
  match (p.lines k).op, (p.lines k).wires with
  | .or, wires =>
      if h0 : (wireSupport p (wires 0)).Nonempty then
        if h1 : (wireSupport p (wires 1)).Nonempty then
          {(h0.choose, h1.choose)}
        else ∅
      else ∅
  | _, _ => ∅

private theorem card_gateEdge_le_one {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g) (k : Fin g) :
    (gateEdge p k).card ≤ 1 := by
  classical
  unfold gateEdge
  cases hL : p.lines k with
  | mk op wires =>
    cases op with
    | const _ | and => exact Nat.zero_le _
    | or =>
      dsimp only
      split_ifs <;> simp

private theorem gateEdge_gate_last_or {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (wires : Fin 2 → Cslib.Circuits.Wire n g)
    (h0 : (wireSupport p (wires 0)).Nonempty)
    (h1 : (wireSupport p (wires 1)).Nonempty) :
    ∃ x ∈ wireSupport p (wires 0), ∃ y ∈ wireSupport p (wires 1),
      (x, y) ∈ gateEdge (p.gate ⟨.or, wires⟩) (Fin.last g) := by
  classical
  unfold gateEdge
  have hline : (p.gate ⟨.or, wires⟩).lines (Fin.last g) =
      (⟨Cslib.Circuits.Monotone.Op.or, wires⟩ :
        Cslib.Circuits.Line Cslib.Circuits.Monotone.signature n g).mapWires
        Cslib.Circuits.Wire.castSucc :=
    Cslib.Circuits.Program.lines_gate_last p ⟨.or, wires⟩
  rw [hline]
  dsimp only [Cslib.Circuits.Line.mapWires, Function.comp_apply]
  have h0' : (wireSupport (p.gate ⟨.or, wires⟩) (wires 0).castSucc).Nonempty := by
    rwa [wireSupport_gate_castSucc]
  have h1' : (wireSupport (p.gate ⟨.or, wires⟩) (wires 1).castSucc).Nonempty := by
    rwa [wireSupport_gate_castSucc]
  rw [dite_eq_left_of_eq_true (eq_true h0'), dite_eq_left_of_eq_true (eq_true h1')]
  refine ⟨h0'.choose, ?_, h1'.choose, ?_, Finset.mem_singleton_self _⟩
  · rw [← wireSupport_gate_castSucc p ⟨.or, wires⟩]; exact h0'.choose_spec
  · rw [← wireSupport_gate_castSucc p ⟨.or, wires⟩]; exact h1'.choose_spec

private theorem gateEdge_gate_castSucc {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (line : Cslib.Circuits.Line Cslib.Circuits.Monotone.signature n g)
    (k : Fin g) :
    gateEdge (p.gate line) k.castSucc = gateEdge p k := by
  classical
  unfold gateEdge
  have hline : ((p.gate line).lines k.castSucc) =
      (p.lines k).mapWires Cslib.Circuits.Wire.castSucc :=
    Cslib.Circuits.Program.lines_gate_castSucc p line k
  cases hL : p.lines k with
  | mk op wires =>
    rw [hline, hL]
    dsimp only [Cslib.Circuits.Line.mapWires]
    cases op with
    | const _ | and => rfl
    | or =>
      simp only [Function.comp_apply, wireSupport_gate_castSucc]

private theorem eqvGen_mono_finset {α : Type*} {E₁ E₂ : Finset (α × α)} (hsub : E₁ ⊆ E₂)
    {x y : α} (h : Relation.EqvGen (fun a b => (a, b) ∈ E₁) x y) :
    Relation.EqvGen (fun a b => (a, b) ∈ E₂) x y := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel a b (hsub hab)
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Key structural invariant of `bigOrGates` for any AND-free monotone program `p` and any wire
`w` evaluating to `false` on the all-`false` input:
1. Every gate `k ∈ bigOrGates p w` is an `.or` gate with `2 ≤ (wireSupport p (.gate k)).card`
   and `wireSupport p (.gate k) ⊆ wireSupport p w`.
2. `wireSupport p w` is connected under the global edge set `(bigOrGates p w).biUnion (gateEdge p)`
   (which has cardinality at most `(bigOrGates p w).card`). -/
private theorem bigOrGates_spec {n g : ℕ}
    (p : Cslib.Circuits.Program Cslib.Circuits.Monotone.signature n g)
    (hand : p.cost Cslib.Circuits.Monotone.andCost = 0) :
    ∀ (w : Cslib.Circuits.Wire n g),
      p.trace Cslib.Circuits.Monotone.interpretation (fun _ => false) w = false →
      (∀ k ∈ bigOrGates p w,
        (p.lines k).op = .or ∧
        2 ≤ (wireSupport p (.gate k)).card ∧
        wireSupport p (.gate k) ⊆ wireSupport p w) ∧
      ∀ x ∈ wireSupport p w, ∀ y ∈ wireSupport p w,
        Relation.EqvGen (fun a b => (a, b) ∈ (bigOrGates p w).biUnion (gateEdge p)) x y := by
  induction p with
  | empty =>
    intro w _
    cases w with
    | input i =>
      refine ⟨fun k hk => absurd hk (Finset.notMem_empty k), ?_⟩
      intro x hx y hy
      simp only [wireSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Cslib.Circuits.Program.trace_input, decide_eq_true_eq] at hx hy
      rw [← hx, ← hy]
      exact Relation.EqvGen.refl _
    | gate k => exact Fin.elim0 k
  | gate p line ih =>
    rw [Cslib.Circuits.Program.cost_gate] at hand
    have hand_p : p.cost Cslib.Circuits.Monotone.andCost = 0 := by omega
    have hand_line : Cslib.Circuits.Monotone.andCost line.op = 0 := by omega
    intro w hzero
    cases w with
    | input i =>
      refine ⟨fun k hk => absurd hk (Finset.notMem_empty k), ?_⟩
      intro x hx y hy
      simp only [wireSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Cslib.Circuits.Program.trace_input, decide_eq_true_eq] at hx hy
      rw [← hx, ← hy]
      exact Relation.EqvGen.refl _
    | gate k =>
      cases k using Fin.lastCases with
      | cast k' =>
        have hzero' : p.trace Cslib.Circuits.Monotone.interpretation (fun _ => false)
            (.gate k') = false := by
          simpa [Cslib.Circuits.Program.trace_gate_castSucc] using hzero
        obtain ⟨hspec, hconn⟩ := ih hand_p (.gate k') hzero'
        have hws : wireSupport (p.gate line) (.gate k'.castSucc) = wireSupport p (.gate k') :=
          wireSupport_gate_castSucc_idx p line k'
        have hbiU : (bigOrGates (p.gate line) (.gate k'.castSucc)).biUnion
              (gateEdge (p.gate line)) =
            (bigOrGates p (.gate k')).biUnion (gateEdge p) := by
          ext e
          simp only [bigOrGates, Fin.lastCases_castSucc, Finset.mem_biUnion, Finset.mem_image,
            exists_exists_and_eq_and, gateEdge_gate_castSucc]
        refine ⟨?_, ?_⟩
        · intro idx hidx
          simp only [bigOrGates, Fin.lastCases_castSucc, Finset.mem_image] at hidx
          rcases hidx with ⟨j, hj, rfl⟩
          obtain ⟨hop, h2, hsub⟩ := hspec j hj
          refine ⟨by simpa [Cslib.Circuits.Program.lines_gate_castSucc] using hop,
            by rwa [wireSupport_gate_castSucc_idx p line j], ?_⟩
          rw [hws, wireSupport_gate_castSucc_idx p line j]
          exact hsub
        · rw [hws, hbiU]
          exact hconn
      | last =>
        cases line with
        | mk op wires =>
          cases op with
          | and =>
            simp [Cslib.Circuits.Monotone.andCost_and] at hand_line
          | const b =>
            cases b with
            | true =>
              simp [Cslib.Circuits.Program.trace, Cslib.Circuits.Program.eval_gate_last,
                Cslib.Circuits.Line.eval] at hzero
            | false =>
              have hws0 : wireSupport (p.gate ⟨.const false, wires⟩) (.gate (Fin.last _)) = ∅ := by
                ext i
                simp [wireSupport, Cslib.Circuits.Program.trace,
                  Cslib.Circuits.Program.eval_gate_last, Cslib.Circuits.Line.eval]
              refine ⟨fun k hk => by simp [bigOrGates] at hk, ?_⟩
              intro x hx
              rw [hws0] at hx
              exact absurd hx (Finset.notMem_empty x)
          | or =>
            obtain ⟨hz0, hz1, hws_eq⟩ :=
              trace_zero_false_and_support_or p ⟨.or, wires⟩ rfl hzero
            by_cases hbig : 2 ≤ (wireSupport (p.gate ⟨.or, wires⟩) (.gate (Fin.last _))).card
            · obtain ⟨hspec0, hconn0⟩ := ih hand_p (wires 0) hz0
              obtain ⟨hspec1, hconn1⟩ := ih hand_p (wires 1) hz1
              have hbig_eq : bigOrGates (p.gate ⟨.or, wires⟩) (.gate (Fin.last _)) =
                  insert (Fin.last _)
                    ((bigOrGates p (wires 0)).image Fin.castSucc ∪
                      (bigOrGates p (wires 1)).image Fin.castSucc) := by
                simp [bigOrGates, hbig]
              refine ⟨?_, ?_⟩
              · intro idx hidx
                rw [hbig_eq, Finset.mem_insert] at hidx
                rcases hidx with rfl | hmem
                · refine ⟨by simp [Cslib.Circuits.Program.lines_gate_last], hbig, Finset.Subset.rfl⟩
                · rcases Finset.mem_union.mp hmem with h0 | h1
                  · rcases Finset.mem_image.mp h0 with ⟨j, hj, rfl⟩
                    obtain ⟨hop, h2, hsub⟩ := hspec0 j hj
                    refine ⟨by simpa [Cslib.Circuits.Program.lines_gate_castSucc] using hop,
                      by rwa [wireSupport_gate_castSucc_idx p _ j], ?_⟩
                    rw [wireSupport_gate_castSucc_idx p _ j, hws_eq]
                    exact hsub.trans Finset.subset_union_left
                  · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
                    obtain ⟨hop, h2, hsub⟩ := hspec1 j hj
                    refine ⟨by simpa [Cslib.Circuits.Program.lines_gate_castSucc] using hop,
                      by rwa [wireSupport_gate_castSucc_idx p _ j], ?_⟩
                    rw [wireSupport_gate_castSucc_idx p _ j, hws_eq]
                    exact hsub.trans Finset.subset_union_right
              · classical
                set E := (bigOrGates (p.gate ⟨.or, wires⟩) (.gate (Fin.last _))).biUnion
                  (gateEdge (p.gate ⟨.or, wires⟩))
                have hE0_sub : (bigOrGates p (wires 0)).biUnion (gateEdge p) ⊆ E := by
                  intro e he
                  rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
                  refine Finset.mem_biUnion.mpr ⟨j.castSucc, ?_, ?_⟩
                  · rw [hbig_eq]
                    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                      (Finset.mem_image_of_mem _ hj))
                  · rwa [gateEdge_gate_castSucc]
                have hE1_sub : (bigOrGates p (wires 1)).biUnion (gateEdge p) ⊆ E := by
                  intro e he
                  rcases Finset.mem_biUnion.mp he with ⟨j, hj, hej⟩
                  refine Finset.mem_biUnion.mpr ⟨j.castSucc, ?_, ?_⟩
                  · rw [hbig_eq]
                    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                      (Finset.mem_image_of_mem _ hj))
                  · rwa [gateEdge_gate_castSucc]
                have hElast_sub : gateEdge (p.gate ⟨.or, wires⟩) (Fin.last _) ⊆ E := by
                  intro e he
                  exact Finset.mem_biUnion.mpr
                    ⟨Fin.last _, hbig_eq ▸ Finset.mem_insert_self _ _, he⟩
                intro x hx y hy
                rw [hws_eq, Finset.mem_union] at hx hy
                rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
                · exact eqvGen_mono_finset hE0_sub (hconn0 x hx0 y hy0)
                · obtain ⟨c0, hc0, c1, hc1, hce⟩ :=
                    gateEdge_gate_last_or p wires ⟨x, hx0⟩ ⟨y, hy1⟩
                  exact Relation.EqvGen.trans _ _ _
                    (eqvGen_mono_finset hE0_sub (hconn0 x hx0 c0 hc0))
                    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (hElast_sub hce))
                      (eqvGen_mono_finset hE1_sub (hconn1 c1 hc1 y hy1)))
                · obtain ⟨c0, hc0, c1, hc1, hce⟩ :=
                    gateEdge_gate_last_or p wires ⟨y, hy0⟩ ⟨x, hx1⟩
                  exact Relation.EqvGen.trans _ _ _
                    (eqvGen_mono_finset hE1_sub (hconn1 x hx1 c1 hc1))
                    (Relation.EqvGen.trans _ _ _
                      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hElast_sub hce)))
                      (eqvGen_mono_finset hE0_sub (hconn0 c0 hc0 y hy0)))
                · exact eqvGen_mono_finset hE1_sub (hconn1 x hx1 y hy1)
            · have hle1 : (wireSupport (p.gate ⟨.or, wires⟩) (.gate (Fin.last _))).card ≤ 1 := by
                omega
              refine ⟨fun k hk => by simp [bigOrGates, hbig] at hk, ?_⟩
              intro x hx y hy
              have hxy : x = y := Finset.card_le_one.mp hle1 x hx y hy
              rw [hxy]
              exact Relation.EqvGen.refl _

/-- **Unbounded-Depth `Monotone` OR-Circuit Lower Bound for any `K_{2,2}`-Free Matrix**
(`andCost = 0`): for any `K_{2,2}`-free Boolean matrix `A : Fin n → Fin m → Prop` (no two distinct
outputs share two distinct inputs), every unbounded-depth canonical monotone circuit
`c : Circuit Monotone.signature n m` with `c.program.cost Monotone.andCost = 0` computing
`x ↦ (⋁_{i : A i j} x i)` satisfies
`(∑ j, |{i | A i j}|) - m ≤ c.program.cost Monotone.orCost`.
The `andCost = 0` hypothesis restricts to OR-only (rectifier) monotone circuits in the
Nechiporuk–Jukna framework ([Nechiporuk1970]; [JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33;
see also `CslibFrontier/Computability/Circuit/Rectifier/Basic.lean` for rectifier-circuit `OR(A)`
lower bounds). -/
theorem monotone_orCost_ge_of_k22Free {n m : ℕ} (A : Fin n → Fin m → Prop)
    (hK22 : ∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin m,
      i₁ ≠ i₂ → j₁ ≠ j₂ → A i₁ j₁ → A i₁ j₂ → A i₂ j₁ → ¬ A i₂ j₂)
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature n m)
    (hand : c.program.cost Cslib.Circuits.Monotone.andCost = 0)
    (hcomp : c.Computes Cslib.Circuits.Monotone.interpretation
      (fun x j => open scoped Classical in decide (∃ i : Fin n, A i j ∧ x i = true))) :
    (open scoped Classical in ∑ j : Fin m, (Finset.univ.filter fun i : Fin n => A i j).card) - m ≤
      c.program.cost Cslib.Circuits.Monotone.orCost := by
  classical
  let N : Fin m → Finset (Fin n) := fun j => Finset.univ.filter fun i : Fin n => A i j
  have hzero : ∀ j : Fin m,
      c.program.trace Cslib.Circuits.Monotone.interpretation (fun _ => false) (c.outputs j) =
        false := by
    intro j
    have hev := congrFun (hcomp (fun _ => false)) j
    simpa only [Cslib.Circuits.Circuit.eval, Function.comp_apply, Bool.false_eq_true, and_false,
      exists_false, decide_false] using hev
  have hsup : ∀ j : Fin m, wireSupport c.program (c.outputs j) = N j := by
    intro j
    ext i
    simp only [wireSupport, N, Finset.mem_filter, Finset.mem_univ, true_and]
    have hev := congrFun (hcomp (fun i' => decide (i' = i))) j
    simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply] at hev
    rw [hev, decide_eq_true_eq]
    constructor
    · rintro ⟨i', hA, hi'⟩
      rw [decide_eq_true_eq] at hi'
      subst hi'
      exact hA
    · intro hA
      exact ⟨i, hA, by simp⟩
  -- Each output `j` uses at least `|(N j)| - 1` big OR gates, and big OR gates are pairwise
  -- disjoint across distinct outputs `j₁ ≠ j₂` by `K_{2,2}`-freeness.
  have hcard_j : ∀ j : Fin m, (N j).card - 1 ≤ (bigOrGates c.program (c.outputs j)).card := by
    intro j
    obtain ⟨_, hEconn⟩ := bigOrGates_spec c.program hand (c.outputs j) (hzero j)
    rw [hsup j] at hEconn
    have hEcard : ((bigOrGates c.program (c.outputs j)).biUnion (gateEdge c.program)).card ≤
        (bigOrGates c.program (c.outputs j)).card := by
      calc ((bigOrGates c.program (c.outputs j)).biUnion (gateEdge c.program)).card
          ≤ ∑ k ∈ bigOrGates c.program (c.outputs j), (gateEdge c.program k).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ bigOrGates c.program (c.outputs j), 1 :=
            Finset.sum_le_sum fun k _ => card_gateEdge_le_one c.program k
        _ = (bigOrGates c.program (c.outputs j)).card := by simp
    exact (card_sub_one_le_of_connected (N j) _ hEconn).trans hEcard
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j => bigOrGates c.program (c.outputs j)) := by
    intro j₁ _ j₂ _ hjne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨_, h2, hsub1⟩ := (bigOrGates_spec c.program hand (c.outputs j₁) (hzero j₁)).left k hk1
    obtain ⟨_, _, hsub2⟩ := (bigOrGates_spec c.program hand (c.outputs j₂) (hzero j₂)).left k hk2
    rw [hsup j₁] at hsub1
    rw [hsup j₂] at hsub2
    obtain ⟨i₁, hi₁, i₂, hi₂, hine⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (wireSupport c.program (.gate k)).card)
    exact hK22 i₁ i₂ j₁ j₂ hine hjne
      (Finset.mem_filter.mp (hsub1 hi₁)).right
      (Finset.mem_filter.mp (hsub2 hi₁)).right
      (Finset.mem_filter.mp (hsub1 hi₂)).right
      (Finset.mem_filter.mp (hsub2 hi₂)).right
  have hsub_or : (Finset.univ.biUnion fun j : Fin m => bigOrGates c.program (c.outputs j)) ⊆
      Finset.univ.filter fun k : Fin c.size => (c.program.lines k).op = .or := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨j, _, hkj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      ((bigOrGates_spec c.program hand (c.outputs j) (hzero j)).left k hkj).left⟩
  have hor_eq : (Finset.univ.filter fun k : Fin c.size => (c.program.lines k).op = .or).card =
      c.program.cost Cslib.Circuits.Monotone.orCost := by
    rw [Cslib.Circuits.Program.cost_eq_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (c.program.lines k).op <;> simp
  have hsum_sub : (∑ j : Fin m, (N j).card) - m ≤ ∑ j : Fin m, ((N j).card - 1) := by
    rw [Nat.sub_le_iff_le_add]
    calc ∑ j : Fin m, (N j).card
        ≤ ∑ j : Fin m, (((N j).card - 1) + 1) := Finset.sum_le_sum fun j _ => by omega
      _ = (∑ j : Fin m, ((N j).card - 1)) + m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
  calc (∑ j : Fin m, (N j).card) - m
      ≤ ∑ j : Fin m, ((N j).card - 1) := hsum_sub
    _ ≤ ∑ j : Fin m, (bigOrGates c.program (c.outputs j)).card :=
        Finset.sum_le_sum fun j _ => hcard_j j
    _ = (Finset.univ.biUnion fun j : Fin m => bigOrGates c.program (c.outputs j)).card :=
        (Finset.card_biUnion (by simpa using hdisj)).symm
    _ ≤ (Finset.univ.filter fun k : Fin c.size => (c.program.lines k).op = .or).card :=
        Finset.card_le_card hsub_or
    _ = c.program.cost Cslib.Circuits.Monotone.orCost := hor_eq

/-- **Unbounded-Depth Canonical `Monotone` OR-Circuit Lower Bound for Point–Line Incidences**
(`andCost = 0`): for every injective point set `P : Fin n ↪ ℝ × ℝ` and line set
`L : Fin m ↪ AffineLineR2`, every AND-free monotone circuit computing the point–line incidence
disjunctions uses at least `incidenceCount (univ.map P) (univ.map L) - m` OR gates. -/
theorem monotone_orCost_ge_incidence_sub_lines {n m : ℕ}
    (P : Fin n ↪ ℝ × ℝ) (L : Fin m ↪ AffineLineR2)
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature n m)
    (hand : c.program.cost Cslib.Circuits.Monotone.andCost = 0)
    (hcomp : c.Computes Cslib.Circuits.Monotone.interpretation
      (fun x j => open scoped Classical in
        decide (∃ i : Fin n, (L j).Contains (P i) ∧ x i = true))) :
    incidenceCount (Finset.univ.map P) (Finset.univ.map L) - m ≤
      c.program.cost Cslib.Circuits.Monotone.orCost := by
  classical
  have hK22 : ∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin m,
      i₁ ≠ i₂ → j₁ ≠ j₂ → (L j₁).Contains (P i₁) → (L j₂).Contains (P i₁) →
      (L j₁).Contains (P i₂) → ¬ (L j₂).Contains (P i₂) := by
    intro i₁ i₂ j₁ j₂ hine hjne h11 h12 h21 h22
    have hpne : P i₁ ≠ P i₂ := fun h => hine (P.injective h)
    have hleq := affineLineR2_eq_of_contains_two hpne h11 h21 h12 h22
    exact hjne (L.injective hleq)
  have hlb := monotone_orCost_ge_of_k22Free (fun i j => (L j).Contains (P i)) hK22 c hand hcomp
  have hinc_eq : incidenceCount (Finset.univ.map P) (Finset.univ.map L) =
      ∑ j : Fin m, (Finset.univ.filter fun i : Fin n => (L j).Contains (P i)).card := by
    rw [incidenceCount_eq_sum_lines, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    refine Finset.card_bij (fun i _ => P i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi.right⟩
    · intro i₁ _ i₂ _ h
      exact P.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases Finset.mem_map.mp hp.left with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.right⟩, rfl⟩
  rwa [hinc_eq]

/-- **Unconditional `Ω(n^(4/3))` Unbounded-Depth `Monotone` OR-Circuit Lower Bound** on
`elekesLattice` (`n = 2 * k ^ 3`, `m = k ^ 3`, `k ^ 4 - k ^ 3 ≤ orCost`). -/
theorem monotone_orCost_ge_elekes (k : ℕ) :
    ∃ (P : Fin (2 * k ^ 3) ↪ ℝ × ℝ) (L : Fin (k ^ 3) ↪ AffineLineR2),
      Finset.univ.map P = elekesLatticePoints k ∧
      Finset.univ.map L = elekesLatticeLines k ∧
      ∀ (c : Cslib.Circuits.Circuit Cslib.Circuits.Monotone.signature (2 * k ^ 3) (k ^ 3)),
        c.program.cost Cslib.Circuits.Monotone.andCost = 0 →
        c.Computes Cslib.Circuits.Monotone.interpretation
          (fun x j => open scoped Classical in
            decide (∃ i : Fin (2 * k ^ 3), (L j).Contains (P i) ∧ x i = true)) →
        k ^ 4 - k ^ 3 ≤ c.program.cost Cslib.Circuits.Monotone.orCost := by
  let Pfun : Fin (2 * k ^ 3) → ℝ × ℝ := fun i =>
    let xy := finProdFinEquiv.symm (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
    ((xy.fst.val : ℝ), (xy.snd.val : ℝ))
  have hPinj : Function.Injective Pfun := by
    intro i₁ i₂ heq
    rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩
    have hpair : finProdFinEquiv.symm (i₁.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2))) =
        finProdFinEquiv.symm (i₂.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2))) :=
      Prod.ext (Fin.ext (Nat.cast_injective hx)) (Fin.ext (Nat.cast_injective hy))
    have happ := congrArg (fun p => (finProdFinEquiv p).val) hpair
    simp only [Equiv.apply_symm_apply, Fin.val_cast] at happ
    exact Fin.ext happ
  let Lfun : Fin (k ^ 3) → AffineLineR2 := fun j =>
    let ab := finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))
    AffineLineR2.nonvert (ab.fst.val : ℝ) (ab.snd.val : ℝ)
  have hLinj : Function.Injective Lfun := by
    intro j₁ j₂ heq
    simp only [Lfun, AffineLineR2.nonvert.injEq] at heq
    have hpair : finProdFinEquiv.symm (j₁.cast (by ring : k ^ 3 = k * k ^ 2)) =
        finProdFinEquiv.symm (j₂.cast (by ring : k ^ 3 = k * k ^ 2)) :=
      Prod.ext (Fin.ext (Nat.cast_injective heq.left)) (Fin.ext (Nat.cast_injective heq.right))
    have happ := congrArg (fun p => (finProdFinEquiv p).val) hpair
    simp only [Equiv.apply_symm_apply, Fin.val_cast] at happ
    exact Fin.ext happ
  let P : Fin (2 * k ^ 3) ↪ ℝ × ℝ := ⟨Pfun, hPinj⟩
  let L : Fin (k ^ 3) ↪ AffineLineR2 := ⟨Lfun, hLinj⟩
  have hPmap : Finset.univ.map P = elekesLatticePoints k := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, elekesLatticePoints, elekesRectPoints,
      Finset.mem_image, Finset.mem_product, Finset.mem_range, P, Pfun]
    constructor
    · rintro ⟨i, rfl⟩
      set xy := finProdFinEquiv.symm (i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)))
      refine ⟨(xy.fst.val, xy.snd.val), ⟨xy.fst.isLt, ?_⟩, rfl⟩
      have := xy.snd.isLt
      nlinarith
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hy' : y < 2 * k ^ 2 := by nlinarith
      let i : Fin (2 * k ^ 3) :=
        (finProdFinEquiv (⟨x, hx⟩, ⟨y, hy'⟩)).cast (by ring : k * (2 * k ^ 2) = 2 * k ^ 3)
      refine ⟨i, ?_⟩
      have hcast : i.cast (by ring : 2 * k ^ 3 = k * (2 * k ^ 2)) =
          finProdFinEquiv (⟨x, hx⟩, ⟨y, hy'⟩) := by
        apply Fin.ext; simp [i]
      change Pfun i = ((x : ℝ), (y : ℝ))
      dsimp only [Pfun]
      rw [hcast, Equiv.symm_apply_apply]
  have hLmap : Finset.univ.map L = elekesLatticeLines k := by
    ext ℓ
    simp only [Finset.mem_map, Finset.mem_univ, true_and, elekesLatticeLines, elekesRectLines,
      Finset.mem_image, Finset.mem_product, Finset.mem_range, L, Lfun]
    constructor
    · rintro ⟨j, rfl⟩
      set ab := finProdFinEquiv.symm (j.cast (by ring : k ^ 3 = k * k ^ 2))
      refine ⟨(ab.fst.val, ab.snd.val), ⟨ab.fst.isLt, ?_⟩, rfl⟩
      have := ab.snd.isLt
      nlinarith
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have hb' : b < k ^ 2 := by nlinarith
      let j : Fin (k ^ 3) :=
        (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb'⟩)).cast (by ring : k * k ^ 2 = k ^ 3)
      refine ⟨j, ?_⟩
      have hcast : j.cast (by ring : k ^ 3 = k * k ^ 2) =
          finProdFinEquiv (⟨a, ha⟩, ⟨b, hb'⟩) := by
        apply Fin.ext; simp [j]
      change Lfun j = AffineLineR2.nonvert (a : ℝ) (b : ℝ)
      dsimp only [Lfun]
      rw [hcast, Equiv.symm_apply_apply]
  refine ⟨P, L, hPmap, hLmap, fun c hand hcomp => ?_⟩
  have hlb := monotone_orCost_ge_incidence_sub_lines P L c hand hcomp
  rw [hPmap, hLmap, (elekesLattice_incidenceCount_eq k).left] at hlb
  exact hlb

end Cslib.Incidence
