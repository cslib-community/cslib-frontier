/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.RazSafra.Hyperplane
public import CslibFrontier.Foundations.Data.Code.RazSafra.ThreeDim
public import CslibFrontier.Foundations.Data.Code.RazSafra.PlaneIncidence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Foundations.Combinatorics.SetFamily.PairwiseIntersection
import CslibFrontier.Foundations.Data.Code.RazSafra.HyperplaneClique
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-dimension Raz–Safra point-vs-plane low-degree test

Formalizes intermediate arbitrary-dimension (`m ≥ 3`) point-vs-plane low-degree test
infrastructure: the plane consistency graphs, the shared `m → m + 1` orphan-hyperplane clique
lifting lemma, and the inductive subconstant-error list-decoding point-vs-plane low-degree test
(arguments adapted from R. Raz and S. Safra, Proc. 29th ACM STOC 1997, pp. 475–484,
DOI 10.1145/258533.258641; D. Moshkovitz and R. Raz, J. ACM 57(5), Art. 29, 2010,
DOI 10.1145/1754399.1754402; ECCC TR08-071, Section 3.3 p. 19, Section 10.1 Theorem 18 p. 72
noting Raz–Safra [30], and Appendix B Theorem 21 pp. 134–135).

While ECCC TR08-071 also discusses 3D-subspace variants in Section 3.3 and Appendix B, this module
formalizes the 2D affine-plane (`PlaneTable F m d`) point-vs-plane formulation following the
arguments in Section 10.1 Theorem 18 and Appendix B Theorem 21.

## Main definitions

* `Cslib.Code.RazSafra.planeConsGraph`, `Cslib.Code.RazSafra.lineConsGraph`: plane-agreement and
  line-intersecting consistency graphs of a `PlaneTable F m d`.
* `Cslib.Code.RazSafra.polyClique`: the clique of planes agreeing with a global function `g`.

## Main results

* `Cslib.Code.RazSafra.exists_global_of_dense_consistent_hyperplanes`: dense hyperplane consistency
  produces a global Reed–Muller codeword explaining a dense hyperplane subset.
* `Cslib.Code.RazSafra.exists_global_of_orphan_hyperplanes`: shared `m → m + 1` orphan-hyperplane
  lifting theorem.
* `Cslib.Code.RazSafra.card_reedMuller_heavy_points_mul_le`: sharp Johnson list-size bound
  `#L * (3 * θ) ≤ 4` for `θ`-heavy codewords in `reedMuller F (m + 1) d`.
* `Cslib.Code.RazSafra.razSafra_pointPlane_induction`: arbitrary-dimension inductive list-decoding
  error bound from `m = 3` to `m = k + 3`.
* `Cslib.Code.RazSafra.razSafra_low_degree_test`: arbitrary-dimension (`m ≥ 3`) point-vs-plane
  subconstant-error low-degree test (`#L * ε ≤ 2` and residual point-plane agreement at most `ε`,
  quantified universally over all `T : PlaneTable F m d` inside `∃ L`).

## References

* R. Raz and S. Safra, *A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
  Error-Probability PCP Characterization of NP*, Proc. 29th ACM STOC (1997), pp. 475–484,
  DOI 10.1145/258533.258641.
* D. Moshkovitz and R. Raz, *Two-Query PCP with Subconstant Error*, J. ACM 57(5), Art. 29 (2010),
  DOI 10.1145/1754399.1754402; ECCC Report TR08-071 (2008), Section 3.3 (p. 19), Section 10.1
  Theorem 18 (p. 72, noting Raz–Safra [30]), and Appendix B Theorem 21 (pp. 134–135).
* Directly imports `CslibFrontier/Foundations/Data/Code/RazSafra/Hyperplane.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/Code/RazSafra/HyperplaneClique.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/Code/RazSafra/ThreeDim.lean` (Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/Code/RazSafra/PlaneIncidence.lean` (Samuel Schlesinger),
  `CslibFrontier/Foundations/Combinatorics/SetFamily/PairwiseIntersection.lean` (Christian
  Reitwiessner, Samuel Schlesinger), `CslibFrontier/Foundations/Data/Finset/SumSubadd.lean` (Samuel
  Schlesinger, Phillipp Schoppmann), `CslibFrontier/Tactic/LinarithCast.lean` (Samuel Schlesinger),
  and `CslibFrontier/Init.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Code.RazSafra

open Finset Cslib.Code Cslib.LinearAlgebra
open scoped BigOperators Matrix

/-! ### Consistency graphs and shared `m → m + 1` orphan-hyperplane lifting -/

section ConsistencyGraphAndLifting

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m d : ℕ}

/-- The plane-agreement consistency graph on affine planes in `F ^ m`: two distinct planes are
adjacent when `T` assigns consistent degree-`≤ d` functions on their intersection. -/
def planeConsGraph (T : PlaneTable F m d) : SimpleGraph (AffinePlane F m) where
  Adj P₁ P₂ := P₁ ≠ P₂ ∧ T.Consistent P₁ P₂
  symm := ⟨fun P₁ P₂ h => ⟨h.1.symm, (PlaneTable.consistent_iff _ _ _).mpr fun x hx =>
    ((PlaneTable.consistent_iff _ _ _).mp h.2 x (inter_comm P₂.points P₁.points ▸ hx)).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Defining equivalence for adjacency in `planeConsGraph`. -/
@[simp, scoped grind =]
theorem planeConsGraph_adj (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) :
    (planeConsGraph T).Adj P₁ P₂ ↔ P₁ ≠ P₂ ∧ T.Consistent P₁ P₂ := by rfl

/-- The line-intersecting consistency graph: two planes intersecting in a line (`|F|` points)
whose assigned functions agree on their intersection line. -/
def lineConsGraph (T : PlaneTable F m d) : SimpleGraph (AffinePlane F m) where
  Adj P₁ P₂ := #(P₁.points ∩ P₂.points) = Fintype.card F ∧ T.Consistent P₁ P₂
  symm := ⟨fun P₁ P₂ h => ⟨inter_comm P₂.points P₁.points ▸ h.1,
    (PlaneTable.consistent_iff _ _ _).mpr fun x hx =>
      ((PlaneTable.consistent_iff _ _ _).mp h.2 x (inter_comm P₂.points P₁.points ▸ hx)).symm⟩⟩
  loopless := ⟨fun P h => by
    have hcard := h.1
    rw [inter_self, P.card_points] at hcard
    nlinarith [Fintype.one_lt_card (α := F)]⟩

/-- Defining equivalence for adjacency in `lineConsGraph`. -/
@[simp, scoped grind =]
theorem lineConsGraph_adj (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) :
    (lineConsGraph T).Adj P₁ P₂ ↔
      #(P₁.points ∩ P₂.points) = Fintype.card F ∧ T.Consistent P₁ P₂ := by rfl

instance (T : PlaneTable F m d) : DecidableRel (lineConsGraph T).Adj :=
  fun _ _ => decidable_of_iff _ (lineConsGraph_adj T _ _).symm

/-- `lineConsGraph T` is a spanning subgraph of `planeConsGraph T`. -/
theorem lineConsGraph_le_planeConsGraph (T : PlaneTable F m d) :
    lineConsGraph T ≤ planeConsGraph T := fun P₁ _ h =>
  ⟨fun heq => (lineConsGraph T).loopless.irrefl P₁ (heq ▸ h), h.2⟩

/-- The set of affine planes on which `T` agrees with a global function `g`. -/
noncomputable def polyClique (T : PlaneTable F m d) (g : (Fin m → F) → F) :
    Finset (AffinePlane F m) :=
  univ.filter fun P => T.AgreesWith P g

/-- Defining membership characterization for `polyClique`. -/
@[simp, scoped grind =]
theorem mem_polyClique {T : PlaneTable F m d} {g : (Fin m → F) → F} {P : AffinePlane F m} :
    P ∈ polyClique T g ↔ T.AgreesWith P g := by simp [polyClique]

/-- Every `polyClique T g` is a clique in `planeConsGraph T`. -/
theorem isClique_polyClique (T : PlaneTable F m d) (g : (Fin m → F) → F) :
    (planeConsGraph T).IsClique (polyClique T g : Set (AffinePlane F m)) :=
  fun P₁ h₁ P₂ h₂ hne => ⟨hne, (PlaneTable.consistent_iff _ _ _).mpr fun x hx => by
    have hm1 := (PlaneTable.agreesWith_iff _ _ _).mp (mem_polyClique.mp (mem_coe.mp h₁))
    have hm2 := (PlaneTable.agreesWith_iff _ _ _).mp (mem_polyClique.mp (mem_coe.mp h₂))
    exact (hm1 x (mem_inter.mp hx).1).trans (hm2 x (mem_inter.mp hx).2).symm⟩

/-- Pairwise overlap of `polyClique`s of two distinct global degree-`≤ d` polynomials. -/
theorem card_polyClique_inter_le (T : PlaneTable F (m + 2) d) {g₁ g₂ : (Fin (m + 2) → F) → F}
    (hg₁ : g₁ ∈ reedMuller F (m + 2) d) (hg₂ : g₂ ∈ reedMuller F (m + 2) d) (hne : g₁ ≠ g₂) :
    Fintype.card F * #(polyClique T g₁ ∩ polyClique T g₂) ≤
      d * Fintype.card (AffinePlane F (m + 2)) :=
  (Nat.mul_le_mul_left _ (card_le_card fun P hP => by
    rcases mem_inter.mp hP with ⟨h₁, h₂⟩
    exact mem_filter.mpr ⟨mem_univ _, fun x hx =>
      ((PlaneTable.agreesWith_iff _ _ _).mp (mem_polyClique.mp h₁) x hx).symm.trans
        ((PlaneTable.agreesWith_iff _ _ _).mp (mem_polyClique.mp h₂) x hx)⟩)).trans
    (card_planes_eqOn_le hg₁ hg₂ hne)

private theorem sum_consistent_of_orphan_planes_ge (T : PlaneTable F (k + 4) d)
    (U : Finset (AffinePlane F (k + 4))) (S_act : Finset (AffineHyperplane F (k + 4)))
    (h : AffineHyperplane F (k + 4) → (Fin (k + 4) → F) → F)
    (hdeg : ∀ H ∈ S_act, IsDegLeOnHyperplane H d (h H)) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q := Fintype.card F
    let N := Fintype.card (AffineHyperplane F (k + 4))
    let P3 := Fintype.card (AffinePlane F (k + 3))
    (d + 1 : ℝ) ≤ δ ^ 2 * q →
    δ * ((N : ℝ) * P3) ≤
      ((∑ H ∈ S_act, #{Q ∈ U | Q.points ⊆ H.points ∧ ∀ x ∈ Q.points, T.eval Q x = h H x} : ℕ) :
        ℝ) →
    (δ ^ 2 - (d + 1 : ℝ) / q) * (N : ℝ) ^ 2 ≤
      ((∑ H₁ ∈ S_act, #{H₂ ∈ S_act | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x} : ℕ) : ℝ) := by
  classical
  intro q N P3 hsign hmass
  set P2 := Fintype.card (AffinePlane F (k + 2))
  set P4 := Fintype.card (AffinePlane F (k + 4))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let A H := U.filter fun Q => Q.points ⊆ H.points ∧ ∀ x ∈ Q.points, T.eval Q x = h H x
  have hcs : ((∑ H ∈ S_act, #(A H)) ^ 2) * q ≤ P4 * (N * P3 * q +
      (∑ H₁ ∈ S_act, #{H₂ ∈ S_act | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x}) * (P2 * q) +
      d * P2 * N ^ 2) := by
    refine ((Nat.mul_le_mul_right q
      ((Cslib.ForMathlib.Finset.sq_sum_card_le_card_mul_sum_sum_card_inter S_act A
        fun _ _ => filter_subset _ U).trans (Nat.mul_le_mul_right _ (card_le_univ U)))).trans_eq
      (mul_assoc ..)).trans (Nat.mul_le_mul_left P4 ((sum_mul ..).trans_le <|
      (Finset.sum_le_sum fun H₁ h₁ => (sum_mul ..).trans_le <| Finset.sum_le_sum fun H₂ h₂ =>
        (Nat.mul_le_mul_right q (card_le_card fun Q hQ => by
          simp only [A, mem_inter, mem_filter, mem_univ, true_and] at hQ ⊢
          exact ⟨subset_inter hQ.1.2.1 hQ.2.2.1, fun x hx =>
            (hQ.1.2.2 x hx).symm.trans (hQ.2.2.2 x hx)⟩)).trans
          (card_planes_in_inter_agree_mul_le (hdeg H₁ h₁) (hdeg H₂ h₂))).trans ?_))
    simp only [sum_add_distrib, sum_ite_eq, sum_const, smul_eq_mul, card_filter, sum_mul, ite_mul,
      one_mul, zero_mul, sum_ite_mem, inter_self]
    nlinarith [Nat.mul_le_mul_left (P3 * q) (card_le_univ S_act),
      Nat.mul_le_mul_left (d * P2) (Nat.mul_le_mul (card_le_univ S_act) (card_le_univ S_act))]
  refine le_of_mul_le_mul_right ?_ (mul_pos hq_pos (mul_pos
    (Nat.cast_pos.mpr (card_planes_pos (F := F) k))
    (Nat.cast_pos.mpr (card_planes_pos (F := F) (k + 2)))))
  rw [show (δ ^ 2 - (d + 1 : ℝ) / q) * (N : ℝ) ^ 2 * ((q : ℝ) * ((P2 : ℝ) * P4)) =
      (δ ^ 2 * q - (d + 1 : ℝ)) * (N : ℝ) ^ 2 * ((P2 : ℝ) * P4) by field_simp [hq_pos.ne']]
  cast_nlinarith [hcs, mul_le_mul_of_nonneg_right
      ((by ring : δ ^ 2 * ((N : ℝ) ^ 2 * (P3 : ℝ) ^ 2) = (δ * ((N : ℝ) * P3)) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) hmass 2)) hq_pos.le,
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_mul_planes_le (F := F) k :
      (q : ℝ) * P4 ≤ (N : ℝ) * P3) (by positivity : (0 : ℝ) ≤ (N : ℝ) * P3),
    mul_le_mul_of_nonneg_left (by exact_mod_cast planeHyperplane_ratio_le (F := F) k :
      (P2 : ℝ) * P4 ≤ (P3 : ℝ) ^ 2) (show (0 : ℝ) ≤ (δ ^ 2 * q - 1) * (N : ℝ) ^ 2 by
        nlinarith [sq_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) d])]

/-- Dense hyperplane consistency in any dimension `k + 3` produces a global `G ∈ reedMuller`
agreeing with `h` on at least `(β / 2) * N` hyperplanes in `S_act`. -/
theorem exists_global_of_dense_consistent_hyperplanes
    (S_act : Finset (AffineHyperplane F (k + 3)))
    (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    (hdeg : ∀ H ∈ S_act, IsDegLeOnHyperplane H d (h H))
    {β : ℝ} (hβ : 0 < β) (hβ2_q : 72 * (d + 1 : ℝ) < β ^ 2 * (Fintype.card F : ℝ))
    (hdense : β * (Fintype.card (AffineHyperplane F (k + 3)) : ℝ) ^ 2 ≤
      ((∑ H₁ ∈ S_act, #{H₂ ∈ S_act | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x} : ℕ) : ℝ)) :
    ∃ G ∈ reedMuller F (k + 3) d, ∃ S' ⊆ S_act,
      (β / 2) * (Fintype.card (AffineHyperplane F (k + 3)) : ℝ) ≤ (#S' : ℝ) ∧
        ∀ H ∈ S', ∀ x ∈ H.points, h H x = G x := by
  classical
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F (k + 3))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (card_affineHyperplane_pos (k + 2))
  have hβ1 : β ≤ 1 := by
    have htop : (∑ H₁ ∈ S_act, #{H₂ ∈ S_act | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x}) ≤
        N ^ 2 :=
      (Finset.sum_le_sum fun _ _ => (card_filter_le _ _).trans (card_le_univ _)).trans <| by
        rw [sum_const, smul_eq_mul, sq]
        exact Nat.mul_le_mul_right _ (card_le_univ S_act)
    cast_nlinarith [htop, sq_pos_of_pos hN_pos]
  have hβ_q : 4 * (d + 1 : ℝ) ≤ β * q := by nlinarith [show (0 : ℝ) < d + 1 by positivity]
  let Cons (u v : AffineHyperplane F (k + 3)) : Prop := ∀ x ∈ u.points ∩ v.points, h u x = h v x
  let nb (H₀ : AffineHyperplane F (k + 3)) := S_act.filter fun H => Cons H₀ H
  let bad (H₀ : AffineHyperplane F (k + 3)) := ∑ u ∈ nb H₀, #{v ∈ nb H₀ | ¬ Cons u v}
  set τ : ℝ := β / 2
  have hex_good : ∃ H₀ ∈ S_act.filter fun H₀ => 4 * τ * N ≤ 3 * (#(nb H₀) : ℝ),
      16 * bad H₀ ≤ #(nb H₀) ^ 2 := by
    by_contra hno
    push Not at hno
    have hupper := sum_consistent_le_of_badPairs_gt h S_act hdeg (by positivity : 0 < τ)
      fun H₀ hH₀ h43 => by exact_mod_cast hno H₀ (mem_filter.mpr ⟨hH₀, h43⟩)
    have hlt_β : (4 / 3) * τ + (12 / τ) * ((d + 1 : ℝ) / q) < β := by
      have h1 : (12 / τ) * ((d + 1 : ℝ) / q) < β / 3 := by
        rw [← mul_lt_mul_iff_left₀ (show (0 : ℝ) < 3 * β * q by positivity),
          show (12 / τ) * ((d + 1 : ℝ) / q) * (3 * β * q) = 72 * (d + 1 : ℝ) by
            simp only [τ]
            field_simp [hβ.ne', hq_pos.ne']
            ring]
        linarith [show (β / 3) * (3 * β * q) = β ^ 2 * q by ring]
      simp only [τ] at h1 ⊢
      linarith
    nlinarith [mul_lt_mul_of_pos_right hlt_β (sq_pos_of_pos hN_pos)]
  obtain ⟨H₀, hH₀, hbad_le⟩ := hex_good
  have h43 : 4 * τ * N ≤ 3 * (#(nb H₀) : ℝ) := (mem_filter.mp hH₀).2
  have hsize : 2 * (d + 1) * N < q * #(nb H₀) := by
    exact_mod_cast (show (2 * (d + 1 : ℝ)) * N < (q : ℝ) * #(nb H₀) by
      simp only [τ] at h43
      nlinarith)
  obtain ⟨S', hS'_sub, hS'_card, hS'_cons⟩ := exists_clique_of_badPairs_le (nb H₀) h
    (fun H hH => hdeg H (filter_subset _ S_act hH)) hbad_le hsize
  have hS'_τ : τ * N ≤ (#S' : ℝ) := by cast_linarith [hS'_card]
  have hS'_clique : (2 * d + 2) * N ≤ q * #S' := by
    exact_mod_cast (show (2 * d + 2 : ℝ) * N ≤ (q : ℝ) * #S' by
      simp only [τ] at hS'_τ
      nlinarith)
  obtain ⟨G, hG_rm, hG_eq⟩ := exists_reedMuller_eq_on_hyperplane_clique S' h hS'_clique
    (fun H hH => hdeg H (filter_subset _ S_act (hS'_sub hH))) hS'_cons
  exact ⟨G, hG_rm, S', hS'_sub.trans (filter_subset _ S_act), hS'_τ, hG_eq⟩

private theorem exists_best_orphan_hyperplane_fn (T : PlaneTable F (k + 4) d)
    (U : Finset (AffinePlane F (k + 4)))
    (L_orph : AffineHyperplane F (k + 4) → Finset ((Fin (k + 3) → F) → F)) {K : ℕ}
    (hL_rm : ∀ H, ∀ g ∈ L_orph H, g ∈ reedMuller F (k + 3) d)
    (hL_card : ∀ H, #(L_orph H) ≤ K) :
    let S_act := univ.filter fun H : AffineHyperplane F (k + 4) => (L_orph H).Nonempty
    ∃ h : AffineHyperplane F (k + 4) → (Fin (k + 4) → F) → F,
      (∀ H ∈ S_act, IsDegLeOnHyperplane H d (h H)) ∧
      (∀ H ∈ S_act, (fun u => h H (H.embed u)) ∈ L_orph H) ∧
      (∑ H : AffineHyperplane F (k + 4),
          #{P : AffinePlane F (k + 3) | H.mapPlane P ∈ U ∧
            ∃ g ∈ L_orph H, (T.restrictHyperplane H).AgreesWith P g}) ≤
        K * ∑ H ∈ S_act, #{Q ∈ U | Q.points ⊆ H.points ∧ ∀ x ∈ Q.points, T.eval Q x = h H x} := by
  classical
  intro S_act
  let cell (H : AffineHyperplane F (k + 4)) (g : (Fin (k + 3) → F) → F) :=
    U.filter fun Q => Q.points ⊆ H.points ∧ ∀ x ∈ Q.points, T.eval Q x = g (H.projMap x)
  let gbest (H : AffineHyperplane F (k + 4)) := if hH : (L_orph H).Nonempty then
    (Finset.exists_max_image (L_orph H) (fun g => #(cell H g)) hH).choose else 0
  have hg (H : AffineHyperplane F (k + 4)) (hH : H ∈ S_act) : gbest H ∈ L_orph H ∧
      ∀ g' ∈ L_orph H, #(cell H g') ≤ #(cell H (gbest H)) := by
    simpa only [gbest, (mem_filter.mp hH).2, ↓reduceDIte] using
      (Finset.exists_max_image (L_orph H) (fun g => #(cell H g)) (mem_filter.mp hH).2).choose_spec
  refine ⟨fun H x => gbest H (H.projMap x), fun H hH => (isDegLeOnHyperplane_iff H d _).mpr
    (by simpa using hL_rm H _ (hg H hH).1), fun H hH => by simpa using (hg H hH).1, ?_⟩
  rw [mul_sum, ← Finset.sum_subset (subset_univ S_act) fun H _ hH => by
    simp [Finset.not_nonempty_iff_eq_empty.mp fun h => hH (mem_filter.mpr ⟨mem_univ _, h⟩)]]
  refine Finset.sum_le_sum fun H hH => (card_le_card_of_injOn H.mapPlane
    (fun P hP => let ⟨hU, g, hg, hag⟩ := (mem_filter.mp (mem_coe.mp hP)).2
      mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨hU, H.mapFlat_points_subset P,
        (PlaneTable.agreesWith_iff ..).mp ((PlaneTable.agreesWith_restrictHyperplane_iff ..).mp
          (by simpa using hag))⟩⟩)
    (fun _ _ _ _ heq => H.mapFlat_injective heq)).trans <|
    card_biUnion_le.trans ((Finset.sum_le_sum (hg H hH).2).trans <|
      (by rw [sum_const, smul_eq_mul] : _ = _).trans_le (Nat.mul_le_mul_right _ (hL_card H)))

/-- **Shared `m → m + 1` orphan-hyperplane lifting.** If orphan lists `L_orph H` of size `≤ K`
(`K ≥ 1`) cover at least `α ≥ 5 * K * ((d + 1) / |F|) ^ (1 / 4)` fraction of `(H, P)` pairs in `U`,
then there is a global `G ∈ reedMuller F (k + 4) d` whose restriction belongs to `L_orph H` for at
least `(25 / 4) * √((d + 1) / |F|) * N` hyperplanes `H`. -/
theorem exists_global_of_orphan_hyperplanes (T : PlaneTable F (k + 4) d)
    (U : Finset (AffinePlane F (k + 4)))
    (L_orph : AffineHyperplane F (k + 4) → Finset ((Fin (k + 3) → F) → F))
    {K : ℕ} (hK : 0 < K)
    (hL_rm : ∀ H, ∀ g ∈ L_orph H, g ∈ reedMuller F (k + 3) d)
    (hL_card : ∀ H, #(L_orph H) ≤ K)
    {α : ℝ} (hα : 5 * (K : ℝ) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) ≤ α)
    (hmass : α * ((Fintype.card (AffineHyperplane F (k + 4)) : ℝ) *
        (Fintype.card (AffinePlane F (k + 3)) : ℝ)) ≤
      ((∑ H : AffineHyperplane F (k + 4),
          #{P : AffinePlane F (k + 3) | H.mapPlane P ∈ U ∧
            ∃ g ∈ L_orph H, (T.restrictHyperplane H).AgreesWith P g} : ℕ) : ℝ)) :
    ∃ G ∈ reedMuller F (k + 4) d, ∃ S' : Finset (AffineHyperplane F (k + 4)),
      (25 / 4) * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)) *
          (Fintype.card (AffineHyperplane F (k + 4)) : ℝ) ≤ (#S' : ℝ) ∧
        ∀ H ∈ S', (fun u => G (H.embed u)) ∈ L_orph H := by
  classical
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F (k + 4))
  let S_act := univ.filter fun H : AffineHyperplane F (k + 4) => (L_orph H).Nonempty
  obtain ⟨h, hdeg, hh_mem, hsum_le⟩ := exists_best_orphan_hyperplane_fn T U L_orph hL_rm hL_card
  set δ : ℝ := 5 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q))
  have hδ_mass : δ * ((N : ℝ) * Fintype.card (AffinePlane F (k + 3))) ≤ ((∑ H ∈ S_act,
      #{Q ∈ U | Q.points ⊆ H.points ∧ ∀ x ∈ Q.points, T.eval Q x = h H x} : ℕ) : ℝ) := by
    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hK : (0 : ℝ) < K)]
    dsimp only [δ] at hα ⊢
    cast_nlinarith [hsum_le, show (0 : ℝ) ≤ (N : ℝ) * Fintype.card (AffinePlane F (k + 3)) by
      positivity]
  have hδ2 : δ ^ 2 = 25 * Real.sqrt ((d + 1 : ℝ) / q) := by
    rw [show δ = 5 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) from rfl, mul_pow,
      Real.sq_sqrt (Real.sqrt_nonneg _), show (5 : ℝ) ^ 2 = 25 by norm_num]
  have hdq_le : (d + 1 : ℝ) / q ≤ Real.sqrt ((d + 1 : ℝ) / q) := by
    have hα1 : α ≤ 1 := by
      cast_nlinarith [(Finset.sum_le_card_nsmul univ
          (fun H : AffineHyperplane F (k + 4) => #{P : AffinePlane F (k + 3) | H.mapPlane P ∈ U ∧
            ∃ g ∈ L_orph H, (T.restrictHyperplane H).AgreesWith P g}) _ fun _ _ =>
            card_le_univ _).trans_eq (by rw [card_univ, smul_eq_mul]),
        Nat.mul_pos (card_affineHyperplane_pos (F := F) (k + 3)) (card_planes_pos (F := F) (k + 1))]
    have hs1 : Real.sqrt ((d + 1 : ℝ) / q) ≤ 1 := by
      cast_nlinarith [hK, Real.sqrt_nonneg (Real.sqrt ((d + 1 : ℝ) / q)),
        Real.sq_sqrt (Real.sqrt_nonneg ((d + 1 : ℝ) / q))]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) / q),
      Real.sqrt_nonneg ((d + 1 : ℝ) / q)]
  have hβ2_q : 72 * (d + 1 : ℝ) < ((25 / 2) * Real.sqrt ((d + 1 : ℝ) / q)) ^ 2 * q := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
    linarith [show (0 : ℝ) < d + 1 by positivity]
  obtain ⟨G, hG_rm, S', hS'_sub, hS'_card, hG_eq⟩ := exists_global_of_dense_consistent_hyperplanes
    (k := k + 1) S_act h hdeg (by positivity) hβ2_q ((mul_le_mul_of_nonneg_right
      (by linarith [Real.sqrt_nonneg ((d + 1 : ℝ) / q)]) (sq_nonneg (N : ℝ))).trans
      (sum_consistent_of_orphan_planes_ge T U S_act h hdeg (by positivity)
        ((div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp
          (by linarith [Real.sqrt_nonneg ((d + 1 : ℝ) / q)])) hδ_mass))
  exact ⟨G, hG_rm, S', (by ring : _ = _).trans_le hS'_card, fun H hH =>
    (funext fun u => (hG_eq H hH (H.embed u) (H.embed_mem_points u)).symm :
      (fun u => G (H.embed u)) = _) ▸ hh_mem H (hS'_sub hH)⟩

end ConsistencyGraphAndLifting

/-! ### Raz–Safra list-decoding soundness -/

section RazSafraMain

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m d : ℕ}

/-- Sharp Johnson list-size bound on `Fin (m + 1) → F`: if `4 * d ≤ θ ^ 2 * |F|` and every
`g ∈ L ⊆ reedMuller F (m + 1) d` agrees with `f` on `≥ θ * |F| ^ (m + 1)` points, then
`#L * (3 * θ) ≤ 4`. -/
theorem card_reedMuller_heavy_points_mul_le (f : (Fin (m + 1) → F) → F)
    (L : Finset ((Fin (m + 1) → F) → F)) {θ : ℝ}
    (h4d : 4 * (d : ℝ) ≤ θ ^ 2 * (Fintype.card F : ℝ))
    (hL_rm : ∀ g ∈ L, g ∈ reedMuller F (m + 1) d)
    (hL_ge : ∀ g ∈ L, θ * (Fintype.card F : ℝ) ^ (m + 1) ≤
      (#{x : Fin (m + 1) → F | g x = f x} : ℝ)) :
    (#L : ℝ) * (3 * θ) ≤ 4 := by
  have h := card_heavy_mul_le_of_card_inter_le (ι := Fin (m + 1) → F) L
    (fun g => univ.filter fun x => g x = f x) (d := d) (q := Fintype.card F) (r := 4)
    Fintype.card_pos (by simpa using h4d)
    (fun g hg => by simpa [Fintype.card_fun, Fintype.card_fin] using hL_ge g hg)
    (fun g₁ h₁ g₂ h₂ hne => by
      have hsub : #((univ.filter fun x : Fin (m + 1) → F => g₁ x = f x) ∩
          (univ.filter fun x => g₂ x = f x)) ≤ #{x : Fin (m + 1) → F | g₁ x = g₂ x} :=
        card_le_card fun x hx => by
          rcases mem_inter.mp hx with ⟨h1, h2⟩
          exact mem_filter.mpr
            ⟨mem_univ _, (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm⟩
      have hle := hsub.trans (card_reedMuller_eq_le (hL_rm g₁ h₁) (hL_rm g₂ h₂) hne)
      simpa [Fintype.card_fun, Fintype.card_fin, pow_succ, mul_left_comm, mul_comm] using
        Nat.mul_le_mul_left (Fintype.card F) hle)
  simpa using h

/-- Shared trivial-fallback lower bound used in both the point-plane and line-consistency
inductions: if `0 < t`, `0 ≤ δ`, `2 ≤ c`, and either `1 < t + δ` or `(t + δ) ^ 2 * q < 4 * d`,
then `1 ≤ t + (k + 1) * δ + (c * (k + 1) / t) * ((d + 1) / q) ^ (1 / 4)`. -/
theorem one_le_add_mul_fourthRoot_of_not_cond {t δ c : ℝ} {q k : ℕ} (hq : 0 < q) (ht0 : 0 < t)
    (hδ : 0 ≤ δ) (hc : 2 ≤ c) (hfail : ¬ (t + δ ≤ 1 ∧ 4 * (d : ℝ) ≤ (t + δ) ^ 2 * (q : ℝ))) :
    1 ≤ t + ((k + 1 : ℕ) : ℝ) * δ +
      (c * ((k + 1 : ℕ) : ℝ) / t) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (q : ℝ))) := by
  by_cases ht1 : 1 < t + δ
  · cast_nlinarith [mul_nonneg (show (0 : ℝ) ≤ c * ((k + 1 : ℕ) : ℝ) / t by positivity)
      (Real.sqrt_nonneg (Real.sqrt ((d + 1 : ℝ) / (q : ℝ))))]
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have ht'1 : t + δ ≤ 1 := le_of_not_gt ht1
    have hlt : (t + δ) ^ 2 * (q : ℝ) < 4 * (d : ℝ) := lt_of_not_ge fun h4 => hfail ⟨ht'1, h4⟩
    have hfourth : t / 2 ≤ Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (q : ℝ))) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hq_pos]
      have h4 : ((t / 2) ^ 2) ^ 2 ≤ t ^ 2 / 4 := by
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : t ^ 2 ≤ 1) (sq_nonneg t)]
      nlinarith [mul_le_mul_of_nonneg_right h4 hq_pos.le,
        mul_le_mul_of_nonneg_right (by nlinarith : t ^ 2 ≤ (t + δ) ^ 2) hq_pos.le]
    have hm := (show (c / 2) * ((k + 1 : ℕ) : ℝ) = (c * ((k + 1 : ℕ) : ℝ) / t) * (t / 2) by
      field_simp [ht0.ne']).trans_le (mul_le_mul_of_nonneg_left hfourth (by positivity))
    cast_nlinarith [Nat.succ_pos k]

/-- Shared orphan-dichotomy step used in both the point-plane and line-consistency inductions:
any plane `P` in `H` whose image `H.mapPlane P` disagrees with every `G ∈ L` either disagrees with
every `g ∈ LH` on `T.restrictHyperplane H` or agrees with an orphan `g ∈ LH` not restricting from
`L`. -/
theorem restricted_plane_disagree_or_orphan (T : PlaneTable F (k + 4) d)
    (H : AffineHyperplane F (k + 4)) (P : AffinePlane F (k + 3))
    {L : Finset ((Fin (k + 4) → F) → F)} {LH : Finset ((Fin (k + 3) → F) → F)}
    (hU : ∀ G ∈ L, ¬ T.AgreesWith (H.mapPlane P) G) :
    (∀ g ∈ LH, ¬ (T.restrictHyperplane H).AgreesWith P g) ∨
      ∃ g ∈ LH.filter (fun g => ∀ G ∈ L, g ≠ fun u => G (H.embed u)),
        (T.restrictHyperplane H).AgreesWith P g := by
  classical
  by_cases hall : ∀ g ∈ LH, ¬ (T.restrictHyperplane H).AgreesWith P g
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨g, hg, hag⟩ := hall
    exact Or.inr ⟨g, mem_filter.mpr ⟨hg, fun G hGL heq => hU G hGL
      ((PlaneTable.agreesWith_restrictHyperplane_iff ..).mp (heq ▸ hag))⟩, hag⟩

/-- Shared floor-list-size bound used in both inductions: if `0 < t ≤ t'`, `t ≤ 2`, and
`(#S : ℝ) * t' ≤ 2`, then `K = ⌊2 / t⌋` satisfies `0 < K`, `K ≤ 2 / t`, and `#T ≤ K` for every
`T ⊆ S`. -/
theorem card_le_floor_two_div_of_mul_le_two {α : Type*} {t t' : ℝ} (ht0 : 0 < t)
    (htt' : t ≤ t') (ht2 : t ≤ 2) {S T : Finset α} (hsub : T ⊆ S) (hS : (#S : ℝ) * t' ≤ 2) :
    0 < Nat.floor (2 / t) ∧ (Nat.floor (2 / t) : ℝ) ≤ 2 / t ∧ #T ≤ Nat.floor (2 / t) :=
  ⟨Nat.floor_pos.mpr ((le_div_iff₀ ht0).mpr (by linarith)), Nat.floor_le (by positivity),
    Nat.le_floor ((le_div_iff₀ ht0).mpr (by cast_nlinarith [card_le_card hsub]))⟩

/-- Shared monotonicity step for the `c * k / t` error coefficient across one induction step with
`0 < t ≤ t'`, `0 ≤ c`, and `K ≤ 2 / t`: `c * k / t' + (c / 2) * K ≤ c * (k + 1) / t`. -/
theorem mul_div_add_le_succ_div {t t' c : ℝ} {k K : ℕ} (ht0 : 0 < t) (htt' : t ≤ t')
    (hc : 0 ≤ c) (hK : (K : ℝ) ≤ 2 / t) :
    c * (k : ℝ) / t' + (c / 2) * (K : ℝ) ≤ c * ((k + 1 : ℕ) : ℝ) / t := by
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ c * (k : ℝ)) ht0 htt'
  cast_nlinarith [show c * ((k : ℝ) + 1) / t = c * (k : ℝ) / t + (c / 2) * (2 / t) by ring]

private theorem pointPlane_orphan_mass_le (T : PlaneTable F (k + 4) d) (f : (Fin (k + 4) → F) → F)
    {θ : ℝ} {K : ℕ} (hK : 0 < K)
    (L_global : Finset ((Fin (k + 4) → F) → F))
    (hLg : ∀ G, G ∈ L_global ↔
      G ∈ reedMuller F (k + 4) d ∧ θ * (Fintype.card F : ℝ) ^ (k + 4) ≤
        (#{x : Fin (k + 4) → F | G x = f x} : ℝ))
    (L_orph : AffineHyperplane F (k + 4) → Finset ((Fin (k + 3) → F) → F))
    (hLo_rm : ∀ H, ∀ g ∈ L_orph H, g ∈ reedMuller F (k + 3) d)
    (hLo_ge : ∀ H, ∀ g ∈ L_orph H, (θ + 1 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ (k + 3) ≤
      (#{u : Fin (k + 3) → F | g u = f (H.embed u)} : ℝ))
    (hLo_not : ∀ H, ∀ g ∈ L_orph H, ∀ G ∈ L_global, g ≠ fun u => G (H.embed u))
    (hLo_card : ∀ H, #(L_orph H) ≤ K)
    (U : Finset (AffinePlane F (k + 4))) :
    let q := Fintype.card F
    ((∑ H : AffineHyperplane F (k + 4),
        #{P : AffinePlane F (k + 3) | H.mapPlane P ∈ U ∧
          ∃ g ∈ L_orph H, (T.restrictHyperplane H).AgreesWith P g} : ℕ) : ℝ) ≤
      (5 * (K : ℝ) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q))) *
        ((Fintype.card (AffineHyperplane F (k + 4)) : ℝ) *
          (Fintype.card (AffinePlane F (k + 3)) : ℝ)) := by
  classical
  intro q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  by_contra hgt
  obtain ⟨G, hG_rm, S', hS'_card, hS'_mem⟩ := exists_global_of_orphan_hyperplanes T U L_orph
    hK hLo_rm hLo_card (le_refl _) (le_of_not_ge hgt)
  obtain ⟨H₀, hH₀⟩ : S'.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos
    (by positivity) (Nat.cast_pos.mpr (card_affineHyperplane_pos (k + 3)))) hS'_card))
  have hS'_exc := card_hyperplanes_point_exceed_lt (univ.filter fun x => G x = f x) S'
    (show (0 : ℝ) ≤ 1 / q by positivity) (lt_of_not_ge fun hge => hLo_not H₀
      (fun u => G (H₀.embed u)) (hS'_mem H₀ hH₀) G ((hLg G).mpr ⟨hG_rm, hge⟩) rfl) fun H hH => by
    rw [show (univ.filter fun x => G x = f x) ∩ H.points = (univ.image H.embed).filter (fun x =>
        G x = f x) from Finset.ext fun _ => by simp [← H.points_eq_image_embed, and_comm],
      filter_image, card_image_of_injective _ H.embed_injective]
    exact hLo_ge H (fun u => G (H.embed u)) (hS'_mem H hH)
  have h1 : (1 : ℝ) ≤ Real.sqrt ((d + 1 : ℝ) / q) * q := le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show ((d + 1 : ℝ) / q) * (q : ℝ) ^ 2 = (d + 1 : ℝ) * q by field_simp [hq_pos.ne']]
    cast_nlinarith [Fintype.card_pos (α := F)]) (by positivity)
  nlinarith [mul_lt_mul_of_pos_right hS'_exc (sq_pos_of_pos hq_pos),
    show ((1 / (q : ℝ)) ^ 2 * (#S' : ℝ)) * (q : ℝ) ^ 2 = (#S' : ℝ) by field_simp [hq_pos.ne'],
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.pow_le_pow_right Fintype.card_pos
      (by omega : 4 ≤ k + 4)).trans (pow_le_card_affineHyperplane (F := F) (k + 3)) :
        (q : ℝ) ^ 4 ≤ Fintype.card (AffineHyperplane F (k + 4)))
      (by positivity : (0 : ℝ) ≤ (25 / 4) * Real.sqrt ((d + 1 : ℝ) / q)),
    mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_pos.le 3), pow_pos hq_pos 3]

private theorem pointPlane_step_sum_le (T : PlaneTable F (k + 4) d)
    (f : (Fin (k + 4) → F) → F) {θ : ℝ} (hθ0 : 0 < θ) {K : ℕ} (hK_le : (K : ℝ) ≤ 2 / θ)
    (L : Finset ((Fin (k + 4) → F) → F))
    (U : Finset (AffinePlane F (k + 4)))
    (hU_mem : ∀ Q, Q ∈ U ↔ ∀ G ∈ L, ¬ T.AgreesWith Q G)
    (LH L_orph : AffineHyperplane F (k + 4) → Finset ((Fin (k + 3) → F) → F))
    (hLo_mem : ∀ H g, g ∈ L_orph H ↔ g ∈ LH H ∧ ∀ G ∈ L, g ≠ fun u => G (H.embed u)) :
    let q := Fintype.card F
    let N := Fintype.card (AffineHyperplane F (k + 4))
    let P3 := Fintype.card (AffinePlane F (k + 3))
    let θ' : ℝ := θ + 1 / (q : ℝ)
    let r : ℝ := Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q))
    (∀ H : AffineHyperplane F (k + 4),
      ((∑ P ∈ univ.filter (fun P : AffinePlane F (k + 3) =>
            ∀ g ∈ LH H, ¬ (T.restrictHyperplane H).AgreesWith P g),
          #{u ∈ P.points | (T.restrictHyperplane H).eval P u = f (H.embed u)} : ℕ) : ℝ) ≤
        (θ' + (k : ℝ) / q + (4 + (10 * (k : ℝ)) / θ') * r) * (P3 : ℝ) * (q : ℝ) ^ 2) →
    ((∑ H : AffineHyperplane F (k + 4),
        #{P : AffinePlane F (k + 3) | H.mapPlane P ∈ U ∧
          ∃ g ∈ L_orph H, (T.restrictHyperplane H).AgreesWith P g} : ℕ) : ℝ) ≤
      (5 * (K : ℝ) * r) * ((N : ℝ) * (P3 : ℝ)) →
    ((∑ H : AffineHyperplane F (k + 4), ∑ P : AffinePlane F (k + 3),
        (if H.mapPlane P ∈ U then
          #{x ∈ (H.mapPlane P).points | T.eval (H.mapPlane P) x = f x} else 0) : ℕ) : ℝ) ≤
      (θ + ((k + 1 : ℕ) : ℝ) / q + (4 + (10 * ((k + 1 : ℕ) : ℝ)) / θ) * r) * (q : ℝ) ^ 2 *
        ((N : ℝ) * (P3 : ℝ)) := by
  classical
  intro q N P3 θ' r hLH_err horph
  have hperH (H : AffineHyperplane F (k + 4)) :=
    ((sum_filter (s := univ) (p := fun P : AffinePlane F (k + 3) => H.mapPlane P ∈ U)
      (f := fun P => #{x ∈ (H.mapPlane P).points | T.eval (H.mapPlane P) x = f x})).symm.trans
      (Finset.sum_congr (g := fun P => #{u ∈ P.points |
        (T.restrictHyperplane H).eval P u = f (H.embed u)}) rfl fun P _ => by
        simp only [AffineHyperplane.mapFlat_points, filter_image,
          card_image_of_injective _ H.embed_injective, PlaneTable.restrictHyperplane_eval]))
    |>.trans_le <| (Finset.sum_le_sum_of_subset (t := (univ.filter fun P => ∀ g ∈ LH H,
        ¬ (T.restrictHyperplane H).AgreesWith P g) ∪ (univ.filter fun P => H.mapPlane P ∈ U ∧
          ∃ g ∈ L_orph H, (T.restrictHyperplane H).AgreesWith P g)) fun P hP =>
      (restricted_plane_disagree_or_orphan T H P ((hU_mem _).mp (mem_filter.mp hP).2)).elim
        (fun h1 => mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
        (fun ⟨g, hg, hag⟩ => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hP).2, g,
          (hLo_mem H g).mpr (mem_filter.mp hg), hag⟩))).trans
      ((Finset.sum_union_le_of_nonneg fun _ _ => Nat.zero_le _).trans (Nat.add_le_add_left
        ((Finset.sum_le_sum fun P _ => (card_filter_le _ _).trans P.card_points.le).trans_eq
          (by rw [sum_const, smul_eq_mul])) _))
  have hih := (Nat.cast_sum ..).trans_le <| (Finset.sum_le_sum (s := univ) fun H _ =>
    hLH_err H).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_left_comm (N : ℝ), mul_assoc])
  have hcoef : (θ' + (k : ℝ) / q + (4 + (10 * (k : ℝ)) / θ') * r) + 5 * (K : ℝ) * r ≤
      θ + ((k + 1 : ℕ) : ℝ) / q + (4 + (10 * ((k + 1 : ℕ) : ℝ)) / θ) * r := by
    cast_nlinarith [mul_div_add_le_succ_div (k := k) (c := 10) (t' := θ') hθ0
        (le_add_of_nonneg_right (by positivity)) (by norm_num) hK_le,
      show θ' + (k : ℝ) / q = θ + ((k : ℝ) + 1) / q by ring,
      show 0 ≤ r by positivity]
  cast_nlinarith [(Finset.sum_le_sum (s := univ) fun H _ => hperH H).trans_eq
      (by rw [Finset.sum_add_distrib, ← sum_mul]), hih,
    mul_le_mul_of_nonneg_right horph (sq_nonneg (q : ℝ)),
    mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ ((N : ℝ) * P3) * (q : ℝ) ^ 2 by positivity)]

/-- **Raz–Safra point-vs-plane induction** from dimension `3` (`k = 0`) to arbitrary dimension
`k + 3`: for any `θ > 0`, the residual point-plane error outside `L_f(θ)` is at most
`(θ + k / |F| + (4 + 10 * k / θ) * ((d + 1) / |F|) ^ (1 / 4)) * P_{k + 3} * |F| ^ 2`. -/
theorem razSafra_pointPlane_induction (k : ℕ) (T : PlaneTable F (k + 3) d)
    (f : (Fin (k + 3) → F) → F) {θ : ℝ} (hθ0 : 0 < θ) :
    let q := Fintype.card F
    let P := Fintype.card (AffinePlane F (k + 3))
    ∃ L : Finset ((Fin (k + 3) → F) → F),
      (∀ g, g ∈ L ↔ g ∈ reedMuller F (k + 3) d ∧
        θ * (q : ℝ) ^ (k + 3) ≤ (#{x : Fin (k + 3) → F | g x = f x} : ℝ)) ∧
      ((∑ Q ∈ univ.filter (fun Q : AffinePlane F (k + 3) => ∀ g ∈ L, ¬ T.AgreesWith Q g),
          #{x ∈ Q.points | T.eval Q x = f x} : ℕ) : ℝ) ≤
        (θ + (k : ℝ) / q + (4 + (10 * (k : ℝ)) / θ) *
          Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q))) * (P : ℝ) * (q : ℝ) ^ 2 := by
  classical
  induction k generalizing θ with
  | zero =>
    obtain ⟨L, hL, hbound⟩ := threeDim_pointVsPlane_list_error T f hθ0.le
    exact ⟨L, hL, by simpa using hbound⟩
  | succ k ih =>
    intro q P
    let L := univ.filter fun G : (Fin (k + 4) → F) → F =>
      G ∈ reedMuller F (k + 4) d ∧ θ * (q : ℝ) ^ (k + 4) ≤ (#{x : Fin (k + 4) → F | G x = f x} : ℝ)
    let U := univ.filter fun Q : AffinePlane F (k + 4) => ∀ G ∈ L, ¬ T.AgreesWith Q G
    refine ⟨L, fun G => by simp [L], ?_⟩
    set θ' : ℝ := θ + 1 / (q : ℝ)
    by_cases hcond : θ' ≤ 1 ∧ 4 * (d : ℝ) ≤ θ' ^ 2 * q
    · choose LH hLH_mem hLH_err using fun H : AffineHyperplane F (k + 4) =>
        ih (T.restrictHyperplane H) (fun u => f (H.embed u)) (by positivity : 0 < θ')
      let L_orph H := (LH H).filter fun g => ∀ G ∈ L, g ≠ fun u => G (H.embed u)
      have hθ_le : θ ≤ θ' := le_add_of_nonneg_right (by positivity)
      have hK H := card_le_floor_two_div_of_mul_le_two hθ0 hθ_le
        (hθ_le.trans (hcond.1.trans (by norm_num))) (T := L_orph H) (filter_subset _ (LH H)) (by
          linarith [card_reedMuller_heavy_points_mul_le (fun u => f (H.embed u)) (LH H) hcond.2
            (fun g hg => ((hLH_mem H g).mp hg).1) (fun g hg => ((hLH_mem H g).mp hg).2),
            show (0 : ℝ) ≤ (#(LH H) : ℝ) * θ' by positivity])
      obtain ⟨H₀⟩ := Fintype.card_pos_iff.mp (card_affineHyperplane_pos (F := F) (k + 3))
      simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using
        (sum_planes_le_of_sum_hyperplanes_le
          (fun Q : AffinePlane F (k + 4) => if Q ∈ U then #{x ∈ Q.points | T.eval Q x = f x} else 0)
          (pointPlane_step_sum_le T f hθ0 (hK H₀).2.1 L U (fun Q => by simp [U]) LH L_orph
            (fun H g => by simp [L_orph]) hLH_err (pointPlane_orphan_mass_le T f (hK H₀).1 L
              (fun G => by simp [L, q]) L_orph
              (fun H g hg => ((hLH_mem H g).mp (mem_filter.mp hg).1).1)
              (fun H g hg => ((hLH_mem H g).mp (mem_filter.mp hg).1).2)
              (fun H g hg => (mem_filter.mp hg).2) (fun H => (hK H).2.2) U))).trans_eq
          (mul_right_comm _ _ _)
    · have h1 := one_le_add_mul_fourthRoot_of_not_cond (d := d) (k := k) (c := 10)
        Fintype.card_pos hθ0 (by positivity : (0 : ℝ) ≤ 1 / q) (by norm_num) hcond
      cast_nlinarith [mul_one_div ((k + 1 : ℕ) : ℝ) (q : ℝ) ▸ h1,
        ((sum_le_card_nsmul U (fun Q => #{x ∈ Q.points | T.eval Q x = f x}) (q ^ 2)
            fun Q _ => (card_filter_le _ _).trans Q.card_points.le).trans_eq
            (smul_eq_mul ..)).trans (Nat.mul_le_mul_right _ (card_le_univ U)),
        Real.sqrt_nonneg (Real.sqrt ((d + 1 : ℝ) / q)),
        show (0 : ℝ) ≤ (P : ℝ) * (q : ℝ) ^ 2 by positivity]

omit [DecidableEq F] in
private theorem razSafra_error_param_le {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfield : 10000000 * ((k + 3 : ℕ) : ℝ) ^ 4 * (d + 1 : ℝ) ≤ ε ^ 8 * (Fintype.card F : ℝ)) :
    (2 / 3) * ε + (k : ℝ) / Fintype.card F + (4 + (10 * (k : ℝ)) / ((2 / 3) * ε)) *
      Real.sqrt (Real.sqrt ((d + 1 : ℝ) / Fintype.card F)) ≤ ε := by
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hfourth : 54 * ((k + 3 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) ≤ ε ^ 2 := by
    have hsq2 : ((54 * ((k + 3 : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d + 1 : ℝ) / q)) ^ 2 ≤ (ε ^ 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul]
      have hdiv : ((54 : ℝ) ^ 4 * ((k + 3 : ℕ) : ℝ) ^ 4) * ((d + 1 : ℝ) / q) ≤ ε ^ 8 := by
        rw [mul_div_assoc', div_le_iff₀ hq_pos]
        nlinarith [show (54 : ℝ) ^ 4 ≤ 10000000 by norm_num,
          mul_nonneg (show (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 4 by positivity)
            (show (0 : ℝ) ≤ (d + 1 : ℝ) by positivity)]
      simpa [mul_pow, ← pow_mul] using hdiv
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    simpa [← pow_mul] using le_of_sq_le_sq hsq2 (by positivity)
  have h1 : (d + 1 : ℝ) / q ≤ 1 := by
    have hε8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hk4 : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ k + 3 by omega))
    rw [div_le_one hq_pos]
    nlinarith [show (0 : ℝ) < d + 1 by positivity]
  have hdq_le : (1 : ℝ) / q ≤ Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) := by
    have hle_s : (d + 1 : ℝ) / q ≤ Real.sqrt ((d + 1 : ℝ) / q) :=
      Real.le_sqrt_of_sq_le (by nlinarith [show (0 : ℝ) ≤ (d + 1 : ℝ) / q by positivity])
    have hle_ss : Real.sqrt ((d + 1 : ℝ) / q) ≤ Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) :=
      Real.le_sqrt_of_sq_le (by
        nlinarith [Real.sqrt_nonneg ((d + 1 : ℝ) / q), Real.sqrt_le_one.mpr h1])
    exact (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) hq_pos.le).trans
      (hle_s.trans hle_ss)
  have hk_q : (k : ℝ) / q ≤ (k : ℝ) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) :=
    (div_eq_mul_one_div _ _).trans_le (mul_le_mul_of_nonneg_left hdq_le (Nat.cast_nonneg _))
  have h18 : (k : ℝ) + 4 + (10 * (k : ℝ)) / ((2 / 3) * ε) ≤ 18 * ((k + 3 : ℕ) : ℝ) / ε := by
    rw [← mul_le_mul_iff_left₀ hε0]
    have hl : ((k : ℝ) + 4 + (10 * (k : ℝ)) / ((2 / 3) * ε)) * ε = ((k : ℝ) + 4) * ε + 15 * k := by
      field_simp [hε0.ne']
      ring
    have hr : 18 * ((k + 3 : ℕ) : ℝ) / ε * ε = 18 * ((k : ℝ) + 3) := by
      push_cast
      field_simp [hε0.ne']
    rw [hl, hr]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have herr_le : (18 * ((k + 3 : ℕ) : ℝ) / ε) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) ≤
      ε / 3 := by
    rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 3 * ε by positivity)]
    have hl : 18 * ((k + 3 : ℕ) : ℝ) / ε * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) * (3 * ε) =
        54 * ((k + 3 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) := by
      field_simp [hε0.ne']
      ring
    linarith [show ε / 3 * (3 * ε) = ε ^ 2 by ring]
  linarith [mul_le_mul_of_nonneg_right h18 (Real.sqrt_nonneg (Real.sqrt ((d + 1 : ℝ) / q)))]

/-- **Arbitrary-dimension point-vs-plane low-degree test** (intermediate infrastructure; argument
adapted from Raz–Safra 1997 and Moshkovitz–Raz 2010, ECCC TR08-071 Section 10.1 Theorem 18 and
Appendix B Theorem 21). For any dimension `m ≥ 3`, degree `d`, point function `f`, and `ε > 0`
with `10 ^ 7 * m ^ 4 * (d + 1) ≤ ε ^ 8 * |F|`, there exists a list `L ⊆ reedMuller F m d` of size
`#L ≤ 2 / ε` (`#L * ε ≤ 2`) such that for every plane table `T : PlaneTable F m d`, the residual
point-plane agreement outside `L` is at most `ε * |AffinePlane F m| * |F| ^ 2`. -/
theorem razSafra_low_degree_test (hm : 3 ≤ m) (f : (Fin m → F) → F)
    {ε : ℝ} (hε0 : 0 < ε)
    (hfield : 10000000 * (m : ℝ) ^ 4 * (d + 1 : ℝ) ≤ ε ^ 8 * (Fintype.card F : ℝ)) :
    ∃ L : Finset ((Fin m → F) → F), (∀ g ∈ L, g ∈ reedMuller F m d) ∧ (#L : ℝ) * ε ≤ 2 ∧
      ∀ T : PlaneTable F m d,
        ((∑ P ∈ univ.filter (fun P : AffinePlane F m => ∀ g ∈ L, ¬ T.AgreesWith P g),
            #{x ∈ P.points | T.eval P x = f x} : ℕ) : ℝ) ≤
          ε * (Fintype.card (AffinePlane F m) : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
  classical
  by_cases hε1 : ε ≤ 1
  swap
  · refine ⟨∅, by simp, by simp, fun T => ?_⟩
    have htriv : (∑ P ∈ univ.filter (fun P : AffinePlane F m => ∀ g ∈ (∅ : Finset _),
        ¬ T.AgreesWith P g), #{x ∈ P.points | T.eval P x = f x}) ≤
        Fintype.card (AffinePlane F m) * Fintype.card F ^ 2 :=
      (Finset.sum_le_sum fun P _ => (card_filter_le _ _).trans P.card_points.le).trans <| by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_univ _)
    cast_nlinarith [htriv, show (0 : ℝ) ≤ (Fintype.card (AffinePlane F m) : ℝ) *
      (Fintype.card F : ℝ) ^ 2 by positivity]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  set q := Fintype.card F
  set θ : ℝ := (2 / 3) * ε
  let L := univ.filter fun g : (Fin (k + 3) → F) → F =>
    g ∈ reedMuller F (k + 3) d ∧ θ * (q : ℝ) ^ (k + 3) ≤ (#{x : Fin (k + 3) → F | g x = f x} : ℝ)
  have h4d : 4 * (d : ℝ) ≤ θ ^ 2 * q := by
    have hm3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
    have hε8_le2 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
    have hm4 : (81 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 4 :=
      (show (81 : ℝ) = 3 ^ 4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hm3 4)
    have h1 : 9 * (d + 1 : ℝ) ≤ ε ^ 2 * q := by nlinarith [show (0 : ℝ) < d + 1 by positivity]
    have h2 : θ ^ 2 * q = (4 / 9) * (ε ^ 2 * q) := by
      simp only [θ]
      ring
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hL_card : (#L : ℝ) * ε ≤ 2 := by
    have h3 := card_reedMuller_heavy_points_mul_le f L h4d
      (fun g hg => (mem_filter.mp hg).2.1) (fun g hg => (mem_filter.mp hg).2.2)
    have h3θ : 3 * θ = 2 * ε := by
      simp only [θ]
      ring
    rw [h3θ] at h3
    linarith
  have hcoef := razSafra_error_param_le (F := F) (d := d) hε0 hε1 hfield
  refine ⟨L, fun g hg => (mem_filter.mp hg).2.1, hL_card, fun T => ?_⟩
  obtain ⟨L', hL'_mem, hL'_err⟩ := razSafra_pointPlane_induction k T f (by positivity : 0 < θ)
  have hEq : L' = L := Finset.ext fun g => by simp [L, q, hL'_mem]
  rw [hEq] at hL'_err
  exact hL'_err.trans (by
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (show (0 : ℝ) ≤ (Fintype.card (AffinePlane F (k + 3)) : ℝ) * (q : ℝ) ^ 2 by positivity)
    simp only [θ, q] at hmul ⊢
    linarith)

end RazSafraMain

private example : ∃ p : ℕ, ∃ _ : Fact p.Prime,
    ∃ L : Finset ((Fin 3 → ZMod p) → ZMod p),
      (∀ g ∈ L, g ∈ reedMuller (ZMod p) 3 1) ∧ (#L : ℝ) * (1 / 2) ≤ 2 ∧
      ∀ T : PlaneTable (ZMod p) 3 1,
        ((∑ P ∈ univ.filter (fun P : AffinePlane (ZMod p) 3 => ∀ g ∈ L, ¬ T.AgreesWith P g),
            #{x ∈ P.points | T.eval P x = 0} : ℕ) : ℝ) ≤
          (1 / 2) * (Fintype.card (AffinePlane (ZMod p) 3) : ℝ) *
            (Fintype.card (ZMod p) : ℝ) ^ 2 := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes 1000000000000
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, hrm, hcard, herr⟩ := razSafra_low_degree_test (F := ZMod p) (m := 3) (d := 1)
    (le_refl 3) (fun _ => 0) (ε := 1 / 2) (by norm_num) (by
      rw [ZMod.card p]
      have hp_r : (1000000000000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
      norm_num
      linarith)
  refine ⟨p, ⟨hp⟩, L, hrm, hcard, fun T => ?_⟩
  convert herr T

end Cslib.Code.RazSafra
