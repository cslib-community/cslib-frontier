/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.RazSafra.Hyperplane
public import CslibFrontier.Foundations.Data.MvPolynomial.InterpolateLast
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified hyperplane clique lifting in arbitrary dimension

Proves the arbitrary-dimension hyperplane clique lifting theorem for the Raz–Safra low-degree test
(R. Raz and S. Safra, Proc. 29th ACM STOC 1997, pp. 475–484, DOI 10.1145/258533.258641;
D. Moshkovitz and R. Raz, J. ACM 57(5), Art. 29, 2010, DOI 10.1145/1754399.1754402;
ECCC TR08-071, Section 3.3 p. 19, Section 10.1 Theorem 18 p. 72 noting Raz–Safra [30], and
Appendix B Theorem 21 pp. 134–135): any sufficiently dense pairwise-consistent clique of
hyperplanes in `F ^ (k + 3)` carrying degree-`≤ d` functions is explained by a single global
Reed–Muller codeword `g ∈ reedMuller F (k + 3) d`.

## Main results

* `Cslib.Code.RazSafra.totalDegree_le_of_line_degree_le`: global total-degree reduction from
  degree-`≤ d` affine-line restrictions via homogeneous top-component elimination and
  Schwartz–Zippel.
* `Cslib.Code.RazSafra.card_union_orth_linearHyperplanes_ge`: lower bound on the union of linear
  hyperplanes sharing a common line direction.
* `Cslib.Code.RazSafra.eqOn_hyperplane_of_card_agree_gt`: uniqueness of degree-`≤ d` hyperplane
  functions agreeing on more than `d * |F| ^ (k + 1)` points.
* `Cslib.Code.RazSafra.totalDegree_interpolateLast_le`: total-degree bound for multivariate
  Lagrange interpolation in the last coordinate.
* `Cslib.Code.RazSafra.exists_reedMuller_eq_on_hyperplane_clique`: unified hyperplane clique
  lifting in every dimension `k + 3`.

## References

* R. Raz and S. Safra, *A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
  Error-Probability PCP Characterization of NP*, Proc. 29th ACM STOC (1997), pp. 475–484,
  DOI 10.1145/258533.258641.
* D. Moshkovitz and R. Raz, *Two-Query PCP with Subconstant Error*, J. ACM 57(5), Art. 29 (2010),
  DOI 10.1145/1754399.1754402; ECCC Report TR08-071 (2008), Section 3.3 (p. 19), Section 10.1
  Theorem 18 (p. 72, noting Raz–Safra [30]), and Appendix B Theorem 21 (pp. 134–135).
* Directly imports `CslibFrontier/Foundations/Data/Code/RazSafra/Hyperplane.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/MvPolynomial/InterpolateLast.lean` (Christian
  Reitwiessner, Samuel Schlesinger), `CslibFrontier/Foundations/Data/MvPolynomial/AffineLine.lean`
  (Christian Reitwiessner, Erik Demaine, Vincent Liew, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/MvPolynomial/SchwartzZippel.lean` (Samuel Schlesinger,
  lean-canny contributors, Erik Demaine, Christian Reitwiessner, Phillipp Schoppmann),
  `CslibFrontier/Foundations/Data/Finset/SumAveraging.lean` (Samuel Schlesinger),
  `CslibFrontier/Tactic/FinsetCard.lean` (Samuel Schlesinger),
  `CslibFrontier/Tactic/TotalDegree.lean` (Samuel Schlesinger), and `CslibFrontier/Init.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Code.RazSafra

open Finset MvPolynomial Cslib.Code Cslib.LinearAlgebra Cslib.ForMathlib.MvPolynomial
open scoped BigOperators Matrix

/-! ### Unified hyperplane clique lifting (`exists_reedMuller_eq_on_hyperplane_clique`) -/

section HyperplaneClique

variable {F : Type*} [Field F] [DecidableEq F] {k d : ℕ}

/-- Linear equivalence aligning `H₀` and a transverse vector `e₀` (`H₀.normal ⬝ᵥ e₀ = 1`) with
`Fin.last (k + 2)`. -/
private noncomputable def alignedFrameEquiv (H₀ : AffineHyperplane F (k + 3))
    (e₀ : Fin (k + 3) → F) (he₀ : H₀.normal ⬝ᵥ e₀ = 1) :
    (Fin (k + 3) → F) ≃ₗ[F] (Fin (k + 3) → F) where
  toFun x := H₀.dirMap (Fin.init x) + x (Fin.last (k + 2)) • e₀
  invFun y := Fin.snoc (H₀.projMap (y - (H₀.normal ⬝ᵥ y) • e₀)) (H₀.normal ⬝ᵥ y)
  map_add' x y := by
    have hi : Fin.init (x + y) = Fin.init x + Fin.init y := rfl
    rw [hi, map_add, Pi.add_apply, add_smul]
    abel
  map_smul' c x := by
    have hi : Fin.init (c • x) = c • Fin.init x := rfl
    rw [hi, map_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
  left_inv x := by
    have hdot : H₀.normal ⬝ᵥ (H₀.dirMap (Fin.init x) + x (Fin.last (k + 2)) • e₀) =
        x (Fin.last (k + 2)) := by
      rw [dotProduct_add, H₀.dotProduct_dirMap, zero_add, dotProduct_smul, he₀, smul_eq_mul,
        mul_one]
    simp only [hdot, add_sub_cancel_right, H₀.projMap_dirMap, Fin.snoc_init_self]
  right_inv y := by
    have hdot : H₀.normal ⬝ᵥ (y - (H₀.normal ⬝ᵥ y) • e₀) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, he₀, smul_eq_mul, mul_one, sub_self]
    simp only [Fin.init_snoc, Fin.snoc_last, H₀.dirMap_projMap hdot, sub_add_cancel]

@[local simp]
private theorem alignedFrameEquiv_snoc (H₀ : AffineHyperplane F (k + 3))
    (e₀ : Fin (k + 3) → F) (he₀ : H₀.normal ⬝ᵥ e₀ = 1) (u : Fin (k + 2) → F) (z : F) :
    alignedFrameEquiv H₀ e₀ he₀ (Fin.snoc u z) = H₀.dirMap u + z • e₀ := by
  simp [alignedFrameEquiv]

omit [DecidableEq F] in
/-- If on every direction `w ∈ W` (`#W > G.totalDegree * |F| ^ m`) there is a base point `x₀` such
that `t ↦ eval (x₀ + t • w) G` agrees with a degree-`≤ d` univariate polynomial, then
`G.totalDegree ≤ d`. -/
theorem totalDegree_le_of_line_degree_le [Fintype F] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F}
    (W : Finset (Fin (m + 1) → F)) (hW : G.totalDegree * Fintype.card F ^ m < #W)
    (hlines : ∀ w ∈ W, ∃ x₀ : Fin (m + 1) → F, ∃ R : Polynomial F,
      R.natDegree ≤ d ∧ ∀ t : F, eval (x₀ + t • w) G = R.eval t) :
    G.totalDegree ≤ d := by
  classical
  have hGq : G.totalDegree < Fintype.card F := Nat.lt_of_mul_lt_mul_right (hW.trans_le
    ((card_le_univ W).trans_eq (by simp [Fintype.card_fin, pow_succ'])))
  by_contra hgt
  push Not at hgt
  set D := G.totalDegree
  let Q := homogeneousComponent D G
  have hQ_ne : Q ≠ 0 := by
    have hsupp_ne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr fun h0 => by
      simp [D, h0] at hgt
    obtain ⟨μ, hμ, hmax⟩ :=
      Finset.exists_mem_eq_sup' hsupp_ne (fun s : Fin (m + 1) →₀ ℕ => s.degree)
    have hμ_deg : μ.degree = D := hmax.symm.trans (Finset.sup'_eq_sup hsupp_ne _)
    intro h0
    have h1 : Q.coeff μ = G.coeff μ := by simp [Q, coeff_homogeneousComponent, hμ_deg]
    rw [h0, AddMonoidAlgebra.coeff_zero] at h1
    exact mem_support_iff.mp hμ h1.symm
  have hQ_deg : Q.totalDegree ≤ D := by
    rw [totalDegree, Finset.sup_le_iff]
    intro s hs
    rw [mem_support_iff, coeff_homogeneousComponent] at hs
    split_ifs at hs with h
    · exact h.le
    · exact absurd rfl hs
  have hQ_van (w : Fin (m + 1) → F) (hw : w ∈ W) : eval w Q = 0 := by
    obtain ⟨x₀, R, hR_deg, hR_ev⟩ := hlines w hw
    have hline_deg := (natDegree_restrictAffineLine_le G x₀ w).trans_lt hGq
    have heq : restrictAffineLine G x₀ w = R :=
      Polynomial.eq_of_natDegree_lt_card_of_eval_eq (ι := F) _ _ (f := id) Function.injective_id
        (fun t => (eval_restrictAffineLine G x₀ w t).trans (hR_ev t))
        (max_lt hline_deg (hR_deg.trans_lt (hgt.trans hGq)))
    have h0 := coeff_affineLineHom_of_totalDegree_le x₀ w G (le_refl D)
    rw [aeval_eq_eval] at h0
    change (restrictAffineLine G x₀ w).coeff D = eval w Q at h0
    rw [heq] at h0
    exact h0.symm.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (hR_deg.trans_lt hgt))
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hQ_ne hQ_deg
  have hsub : #W ≤ #{w : Fin (m + 1) → F | eval w Q = 0} :=
    card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, hQ_van w hw⟩
  have hmul : #W * Fintype.card F ≤ D * Fintype.card F ^ (m + 1) :=
    (Nat.mul_le_mul_right _ hsub).trans (by simpa [Fintype.card_fun, Fintype.card_fin] using hsz)
  exact (Nat.le_of_mul_le_mul_right (hmul.trans_eq (by ring))
    Fintype.card_pos).not_gt hW

variable [Fintype F]

private theorem exists_parallel_pencil_and_vertical (S : Finset (AffineHyperplane F (k + 3)))
    (hS : (2 * d + 2) * Fintype.card (AffineHyperplane F (k + 3)) ≤ Fintype.card F * #S) :
    ∃ a₀ : Fin (k + 3) → F, firstNonzero a₀ = 1 ∧ ∃ e₀ : Fin (k + 3) → F,
      a₀ ⬝ᵥ e₀ = 1 ∧ d + 1 ≤ #{H ∈ S | H.normal = a₀} ∧
      #S - Fintype.card F ≤
        Fintype.card F * #{H ∈ S | H.normal ≠ a₀ ∧ H.normal ⬝ᵥ e₀ = 0} := by
  let Norms := univ.filter fun a : Fin (k + 3) → F => firstNonzero a = 1
  have hN := card_affineHyperplane_eq_card_normNormals_mul (F := F) (k + 3)
  obtain ⟨a₀, ha₀_mem, ha₀_ge⟩ := Finset.exists_le_of_card_mul_le_sum
    (card_pos.mp (Nat.pos_of_mul_pos_right (hN ▸ card_affineHyperplane_pos (k + 2))))
    (show #Norms * (2 * d + 2) ≤ ∑ a ∈ Norms, #{H ∈ S | H.normal = a} by
      rw [← card_eq_sum_card_fiberwise fun H _ =>
        mem_filter.mpr ⟨mem_univ _, H.firstNonzero_normal⟩]
      exact Nat.le_of_mul_le_mul_left (by nlinarith) Fintype.card_pos)
  have ha₀ : firstNonzero a₀ = 1 := (mem_filter.mp ha₀_mem).2
  let E := (AffineHyperplane.mk a₀ 1 ha₀).points
  let S' := S.filter fun H => H.normal ≠ a₀
  have hS' : #S - Fintype.card F ≤ #S' := by
    have := card_filter_normal_eq_le S a₀
    dsimp only [S']
    finset_card
  have hdc : ∑ v ∈ E, #{H ∈ S' | H.normal ⬝ᵥ v = 0} = #S' * Fintype.card F ^ (k + 1) := by
    simp only [card_filter]
    rw [sum_comm, Finset.sum_congr rfl fun H hH => ?_, sum_const, smul_eq_mul]
    rw [← card_filter, show E.filter (fun v => H.normal ⬝ᵥ v = 0) =
        E ∩ (AffineHyperplane.mk H.normal 0 H.firstNonzero_normal).points from
      Finset.ext fun v => by simp [E]]
    exact (AffineHyperplane.mk a₀ 1 ha₀).card_inter_of_normal_ne (mem_filter.mp hH).2.symm
  obtain ⟨e₀, he₀_mem, he₀_ge⟩ := Finset.exists_le_of_card_mul_le_sum
    (card_pos.mp ((AffineHyperplane.mk a₀ 1 ha₀).card_points.symm ▸ pow_pos Fintype.card_pos _))
    (show #E * #S' ≤ ∑ v ∈ E, Fintype.card F * #{H ∈ S' | H.normal ⬝ᵥ v = 0} by
      rw [← mul_sum, hdc, AffineHyperplane.card_points, pow_succ]
      linarith)
  dsimp only [S'] at hS' he₀_ge
  rw [filter_filter] at he₀_ge
  exact ⟨a₀, ha₀, e₀, AffineHyperplane.mem_points.mp he₀_mem, by omega, by omega⟩

private theorem card_normNormals_in_cone_mul_le {n : ℕ} (B C : Finset (Fin n → F))
    (hB : ∀ b ∈ B, firstNonzero b = 1) (h0 : (0 : Fin n → F) ∈ C)
    (hC : ∀ b ∈ B, ∀ c : F, c ≠ 0 → c • b ∈ C) :
    #B * (Fintype.card F - 1) ≤ #C - 1 := by
  have hcard : #(B ×ˢ ((univ : Finset F).erase 0)) ≤ #(C.erase 0) :=
    card_le_card_of_injOn (fun p => p.2 • p.1)
      (fun ⟨b, c⟩ hbc => by
        simp only [mem_coe, mem_product, mem_erase, mem_univ, and_true] at hbc
        have hb0 : b ≠ 0 := fun h0 =>
          zero_ne_one (by rw [← hB b hbc.1, h0, firstNonzero_eq_zero_iff.mpr rfl])
        exact mem_coe.mpr (mem_erase.mpr ⟨smul_ne_zero hbc.2 hb0, hC b hbc.1 c hbc.2⟩))
      (fun ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ heq => by
        simp only [mem_coe, mem_product, mem_erase, mem_univ, and_true] at h₁ h₂
        have hc : c₁ = c₂ := by
          have := congrArg firstNonzero heq
          rwa [firstNonzero_smul, firstNonzero_smul, hB b₁ h₁.1, hB b₂ h₂.1, mul_one, mul_one]
            at this
        subst hc
        exact Prod.ext (smul_right_injective _ h₁.2 heq) rfl)
  rwa [card_product, card_erase_of_mem (mem_univ _), card_univ, card_erase_of_mem h0] at hcard

/-- The union of `r` distinct linear hyperplanes in `F ^ (k + 3)` all containing a nonzero vector
`e₀` has size at least `|F| + r * |F| * (|F| - 1)`. -/
theorem card_union_orth_linearHyperplanes_ge {e₀ : Fin (k + 3) → F} (he₀ : e₀ ≠ 0)
    (B : Finset (Fin (k + 3) → F)) (hB : ∀ b ∈ B, firstNonzero b = 1 ∧ b ⬝ᵥ e₀ = 0) :
    Fintype.card F + #B * Fintype.card F * (Fintype.card F - 1) ≤
      #{v : Fin (k + 3) → F | (∃ c : F, v = c • e₀) ∨ ∃ b ∈ B, b ⬝ᵥ v = 0} := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  let L₀ : Finset (Fin (k + 3) → F) := (univ : Finset F).image (· • e₀)
  let U := univ.filter fun v : Fin (k + 3) → F => (∃ c : F, v = c • e₀) ∨ ∃ b ∈ B, b ⬝ᵥ v = 0
  have hL₀_card : #L₀ = q := by
    rw [card_image_of_injective _ (smul_left_injective F he₀), card_univ]
  have hU_split : #U = q + #(U \ L₀) := by
    rw [← hL₀_card]
    refine (card_sdiff_add_card_eq_card fun v hv => ?_).symm.trans (Nat.add_comm _ _)
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _, Or.inl ⟨c, rfl⟩⟩
  have hsum : ∑ v ∈ U \ L₀, #{b ∈ B | b ⬝ᵥ v = 0} = #B * (q * (q ^ (k + 1) - 1)) := by
    rw [show ∑ v ∈ U \ L₀, #{b ∈ B | b ⬝ᵥ v = 0} = ∑ b ∈ B, #{v ∈ U \ L₀ | b ⬝ᵥ v = 0} from by
      simp only [card_filter]
      exact sum_comm]
    rw [Finset.sum_congr rfl fun b hb => show #{v ∈ U \ L₀ | b ⬝ᵥ v = 0} =
        q * (q ^ (k + 1) - 1) by
      let Hb := (AffineHyperplane.mk b 0 (hB b hb).1).points
      have hsub : L₀ ⊆ Hb := fun v hv => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hv
        simp [Hb, dotProduct_smul, (hB b hb).2]
      have heq : (U \ L₀).filter (fun v => b ⬝ᵥ v = 0) = Hb \ L₀ := by
        ext v
        simp only [U, Hb, mem_filter, mem_sdiff, mem_univ, true_and, AffineHyperplane.mem_points]
        exact ⟨fun ⟨⟨_, hvL⟩, hbv⟩ => ⟨hbv, hvL⟩,
          fun ⟨hbv, hvL⟩ => ⟨⟨Or.inr ⟨b, hb, hbv⟩, hvL⟩, hbv⟩⟩
      rw [heq, card_sdiff_of_subset hsub, AffineHyperplane.card_points, hL₀_card,
        Nat.mul_sub_left_distrib, ← pow_succ', mul_one],
      sum_const, smul_eq_mul]
  have hdeg (v : Fin (k + 3) → F) (hv : v ∈ U \ L₀) :
      #{b ∈ B | b ⬝ᵥ v = 0} * (q - 1) ≤ q ^ (k + 1) - 1 := by
    have hvL : v ∉ L₀ := (mem_sdiff.mp hv).2
    have hv0 : v ≠ 0 := fun h0 => hvL (mem_image.mpr ⟨0, mem_univ _, by simp [h0]⟩)
    let He := AffineHyperplane.ofEq he₀ 0
    let Hv := AffineHyperplane.ofEq hv0 0
    have hne : He.normal ≠ Hv.normal := fun heq => hvL <| mem_image.mpr
      ⟨firstNonzero v * (firstNonzero e₀)⁻¹, mem_univ _, by
        have hn : normalizeVec e₀ = normalizeVec v := by simpa [He, Hv] using heq
        rw [mul_smul, ← normalizeVec_apply, hn, normalizeVec_apply, firstNonzero_smul_inv_smul]⟩
    have hle := card_normNormals_in_cone_mul_le (B.filter fun b => b ⬝ᵥ v = 0)
      (He.points ∩ Hv.points) (fun b hb => (hB b (mem_filter.mp hb).1).1)
      (by simp [He, Hv])
      (fun b hb c _ => by
        simp only [mem_inter, He, Hv, AffineHyperplane.mem_points_ofEq, dotProduct_smul]
        rw [dotProduct_comm e₀, dotProduct_comm v, (hB b (mem_filter.mp hb).1).2,
          (mem_filter.mp hb).2]
        exact ⟨smul_zero _, smul_zero _⟩)
    rwa [He.card_inter_of_normal_ne hne] at hle
  have hmul : #B * (q * (q ^ (k + 1) - 1)) * (q - 1) ≤ #(U \ L₀) * (q ^ (k + 1) - 1) := by
    rw [← hsum, sum_mul]
    exact (Finset.sum_le_sum hdeg).trans (by rw [sum_const, smul_eq_mul])
  have hle : #B * q * (q - 1) ≤ #(U \ L₀) :=
    Nat.le_of_mul_le_mul_right (by linarith)
      (Nat.sub_pos_of_lt (one_lt_pow₀ hq1 (Nat.succ_ne_zero k)))
  change q + #B * q * (q - 1) ≤ #U
  omega

/-- Two degree-`≤ d` functions on `H` agreeing on `> d * |F| ^ (k + 1)` points agree on `H`. -/
theorem eqOn_hyperplane_of_card_agree_gt {H : AffineHyperplane F (k + 3)}
    {h₁ h₂ : (Fin (k + 3) → F) → F}
    (hd₁ : IsDegLeOnHyperplane H d h₁) (hd₂ : IsDegLeOnHyperplane H d h₂)
    (hgt : d * Fintype.card F ^ (k + 1) < #{x ∈ H.points | h₁ x = h₂ x}) :
    ∀ x ∈ H.points, h₁ x = h₂ x := by
  by_contra hne
  push Not at hne
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  let g₁ u := h₁ (H.embed u)
  let g₂ u := h₂ (H.embed u)
  have hne_g : g₁ ≠ g₂ := fun h => hx₀_ne (by
    have := congrFun h (H.projMap x₀)
    simpa [g₁, g₂, H.embed_projMap (AffineHyperplane.mem_points.mp hx₀)] using this)
  have hbij : #{x ∈ H.points | h₁ x = h₂ x} = #{u : Fin (k + 2) → F | g₁ u = g₂ u} :=
    (card_nbij' H.embed H.projMap
      (fun u hu => by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
        exact ⟨H.embed_mem_points u, hu⟩)
      (fun x hx => by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
        simpa [g₁, g₂, H.embed_projMap (AffineHyperplane.mem_points.mp hx.1)] using hx.2)
      (fun u _ => H.projMap_embed u)
      (fun x hx => H.embed_projMap
        (AffineHyperplane.mem_points.mp (mem_filter.mp (mem_coe.mp hx)).1))).symm
  exact (hbij ▸ card_reedMuller_eq_le ((isDegLeOnHyperplane_iff H d _).mp hd₁)
    ((isDegLeOnHyperplane_iff H d _).mp hd₂) hne_g).not_gt hgt

omit [DecidableEq F] [Fintype F] in
/-- Total-degree bound for `interpolateLast`: interpolating `#s ≤ d + 1` slices of degree `≤ d`
gives a polynomial of total degree `≤ 2 * d`. -/
theorem totalDegree_interpolateLast_le {ι : Type*} [DecidableEq ι] {n d : ℕ} (s : Finset ι)
    (x : ι → F) (P : ι → MvPolynomial (Fin n) F) (hinj : Set.InjOn x s) (hcard : #s ≤ d + 1)
    (hP : ∀ i ∈ s, (P i).totalDegree ≤ d) :
    (Cslib.ForMathlib.MvPolynomial.interpolateLast s x P).totalDegree ≤ 2 * d := by
  let G := interpolateLast s x P
  have hG_last : G.degreeOf (Fin.last n) ≤ d :=
    (degreeOf_last_interpolateLast_le hinj P).trans (by omega)
  have hcoeff (j : ℕ) : ((lastVariableEquiv F n G).coeff j).totalDegree ≤ d := by
    rw [show G = interpolateLast s x P from rfl, lastVariableEquiv_interpolateLast,
      Polynomial.finsetSum_coeff]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    total_degree [hP i hi]
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro μ hμ
  set r := μ (Fin.last n)
  have hr_le : r ≤ d := degreeOf_le_iff.mp hG_last μ hμ
  let ν : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.init μ)
  have hν_mem : ν ∈ ((lastVariableEquiv F n G).coeff r).support := by
    rw [mem_support_iff, coeff_coeff_lastVariableEquiv]
    have hsn : Finsupp.equivFunOnFinite.symm (Fin.snoc (ν : Fin n → ℕ) r) = μ := by
      ext i
      simp [ν, r, Fin.snoc_init_self]
    rw [hsn]
    exact mem_support_iff.mp hμ
  have hν_le : ν.degree ≤ d := (le_totalDegree hν_mem).trans (hcoeff r)
  have hdeg : (μ.sum fun _ e => e) = ν.degree + r := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
    have hνd : ν.degree = ∑ i : Fin n, μ i.castSucc := by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
      rfl
    rw [hνd]
  omega

private theorem exists_mvPolynomial_two_mul_on_vertical_hyperplanes
    (S : Finset (AffineHyperplane F (k + 3)))
    (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    {a₀ e₀ : Fin (k + 3) → F} (ha₀ : firstNonzero a₀ = 1) (he₀ : a₀ ⬝ᵥ e₀ = 1)
    (hpar : d + 1 ≤ #{H ∈ S | H.normal = a₀})
    (hdeg : ∀ H ∈ S, IsDegLeOnHyperplane H d (h H))
    (hcons : ∀ H₁ ∈ S, ∀ H₂ ∈ S, ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x) :
    ∃ G : MvPolynomial (Fin (k + 3)) F, G.totalDegree ≤ 2 * d ∧
      ∀ H ∈ S, H.normal ⬝ᵥ e₀ = 0 → ∀ x ∈ H.points,
        eval ((alignedFrameEquiv ⟨a₀, 0, ha₀⟩ e₀ he₀).symm x) G = h H x := by
  classical
  let H₀ : AffineHyperplane F (k + 3) := ⟨a₀, 0, ha₀⟩
  let Φ := alignedFrameEquiv H₀ e₀ he₀
  obtain ⟨SubPar, hSubPar_sub, hSubPar_card⟩ := exists_subset_card_eq hpar
  have hinj_sub : Set.InjOn (fun H : SubPar => H.val.offset) (univ : Finset SubPar) :=
    fun A _ B _ ho => Subtype.ext (AffineHyperplane.ext
      ((mem_filter.mp (hSubPar_sub A.property)).2.trans
        (mem_filter.mp (hSubPar_sub B.property)).2.symm) ho)
  have hslice (H : SubPar) : ∃ P : MvPolynomial (Fin (k + 2)) F, P.totalDegree ≤ d ∧
      ∀ u, eval u P = h H.val (Φ (Fin.snoc u H.val.offset)) := by
    have hH := mem_filter.mp (hSubPar_sub H.property)
    obtain ⟨P, hPd, hPe⟩ := mem_reedMuller.mp (reedMuller_comp_affine_of_isDegLeOnHyperplane
      (hdeg H.val hH.1) (H.val.offset • e₀) H₀.dirMap (by simp [hH.2, dotProduct_smul, he₀])
      (fun u => hH.2.symm ▸ H₀.dotProduct_dirMap u))
    exact ⟨P, hPd, fun u => by simpa [Φ, add_comm] using congrFun hPe u⟩
  choose Pslice hP_deg hP_ev using hslice
  let G := interpolateLast (univ : Finset SubPar) (fun H => H.val.offset) Pslice
  refine ⟨G, totalDegree_interpolateLast_le univ _ Pslice hinj_sub
    (by simp [hSubPar_card]) fun H _ => hP_deg H, fun H hH_S hH_e0 x hx => ?_⟩
  set y := Φ.symm x
  set u := Fin.init y
  have hx_eq : Φ (Fin.snoc u (y (Fin.last (k + 2)))) = x := by
    rw [Fin.snoc_init_self, Φ.apply_symm_apply]
  have hmem_all (t : F) : Φ (Fin.snoc u t) ∈ H.points := by
    have hxz : Φ (Fin.snoc u (y (Fin.last (k + 2)))) ∈ H.points := hx_eq.symm ▸ hx
    simpa [Φ, dotProduct_add, dotProduct_smul, hH_e0] using hxz
  obtain ⟨R, hR_deg, hR_ev⟩ := exists_poly_on_hyperplane_line (hdeg H hH_S)
    (by simpa [Φ] using AffineHyperplane.mem_points.mp (hmem_all 0)) hH_e0
  have hev := congrArg (Polynomial.eval (y (Fin.last (k + 2)))) <|
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq (ι := SubPar) (MvPolynomial.evalPrefix u G) R
      (f := fun K => K.val.offset) (fun A B ho => hinj_sub (mem_univ A) (mem_univ B) ho)
      (fun K => by
        have hK := mem_filter.mp (hSubPar_sub K.property)
        rw [MvPolynomial.eval_evalPrefix,
          specializeLast_interpolateLast hinj_sub Pslice (mem_univ K),
          hP_ev K, hcons K.val hK.1 H hH_S _ (mem_inter.mpr
            ⟨by simp [Φ, dotProduct_add, hK.2, show a₀ = H₀.normal from rfl, dotProduct_smul,
                show H₀.normal ⬝ᵥ e₀ = 1 from he₀], hmem_all _⟩), ← hR_ev, alignedFrameEquiv_snoc])
      (by rw [Fintype.card_coe, hSubPar_card]
          exact max_lt ((MvPolynomial.natDegree_evalPrefix_le _ G).trans_lt
            ((degreeOf_last_interpolateLast_le hinj_sub Pslice).trans_lt (by simp [hSubPar_card])))
            (hR_deg.trans_lt (by omega)))
  rwa [MvPolynomial.eval_evalPrefix, MvPolynomial.eval_specializeLast, ← hR_ev,
    ← alignedFrameEquiv_snoc H₀ e₀ he₀, hx_eq, Fin.snoc_init_self] at hev

private theorem clique_density_bounds {mS mVS mB : ℕ} (hq : 2 * d + 2 ≤ Fintype.card F)
    (hS : (2 * d + 2) * Fintype.card (AffineHyperplane F (k + 3)) ≤ Fintype.card F * mS)
    (hV : mS - Fintype.card F ≤ Fintype.card F * mVS) (hVB : mVS ≤ Fintype.card F * mB)
    (hB_le : mB * (Fintype.card F - 1) ≤ Fintype.card F ^ (k + 2) - 1) :
    2 * d * Fintype.card F ^ (k + 2) < Fintype.card F + mB * Fintype.card F * (Fintype.card F - 1) ∧
      d * mB < mVS := by
  set q := Fintype.card F
  have hq1 : 1 < q := by omega
  have hN : (2 * d + 2) * (q * (q ^ (k + 3) - 1)) ≤ q * mS * (q - 1) := by
    rw [← card_affineHyperplane_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right (q - 1) hS
  have hV' : mS ≤ q * mVS + q := Nat.sub_le_iff_le_add.mp hV
  have hq3 : q ^ 3 < q ^ (k + 4) := Nat.pow_lt_pow_right hq1 (by omega)
  have hB1 : mB * (q - 1) ≤ q ^ (k + 2) := hB_le.trans (Nat.sub_le _ _)
  have hp1 : q * q ^ (k + 3) = q ^ (k + 4) := by rw [← pow_succ']
  have hp2 : q ^ 2 * q ^ (k + 2) = q ^ (k + 4) := by ring
  zify [hq1.le, one_le_pow₀ hq1.le] at hN hV' hq3 hq hq1 hVB hB1 hp1 hp2 ⊢
  have hmain : (2 * (d : ℤ) + 1) * (q : ℤ) ^ (k + 4) < (q : ℤ) ^ 2 * mVS * (q - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hV' (show (0 : ℤ) ≤ q * (q - 1) by nlinarith)]
  exact ⟨by nlinarith [show (0 : ℤ) ≤ q ^ 2 * (q - 1) by nlinarith,
      pow_pos (by omega : (0 : ℤ) < q) 2],
    by nlinarith [show (0 : ℤ) ≤ q ^ 2 * (q - 1) by nlinarith,
      mul_le_mul_of_nonneg_left hB1 (show (0 : ℤ) ≤ d * q ^ 2 by positivity)]⟩

private theorem eqOn_of_consistent_with_vertical_hyperplanes
    {VS : Finset (AffineHyperplane F (k + 3))}
    {h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F}
    {g : (Fin (k + 3) → F) → F} {H : AffineHyperplane F (k + 3)}
    (hg : g ∈ reedMuller F (k + 3) d) (hdegH : IsDegLeOnHyperplane H d (h H))
    (hH_ne : ∀ H' ∈ VS, H.normal ≠ H'.normal)
    (hcons : ∀ H' ∈ VS, ∀ x ∈ H.points ∩ H'.points, h H x = h H' x)
    (hg_VS : ∀ H' ∈ VS, ∀ x ∈ H'.points, g x = h H' x)
    (hVS_gt : d * #(VS.image AffineHyperplane.normal) < #VS) :
    ∀ x ∈ H.points, h H x = g x := by
  classical
  let Ag := H.points.filter fun x => h H x = g x
  have hlhs : #VS * Fintype.card F ^ (k + 1) = ∑ H' ∈ VS, #(Ag ∩ H'.points) := by
    rw [← smul_eq_mul, ← sum_const]
    refine Finset.sum_congr rfl fun H' hH' => ?_
    rw [show Ag ∩ H'.points = H.points ∩ H'.points from Finset.ext fun x => by
      simp only [Ag, mem_inter, mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
        ⟨⟨h1, (hcons H' hH' x (by simp [h1, h2])).trans (hg_VS H' hH' x h2).symm⟩, h2⟩⟩,
      H.card_inter_of_normal_ne (hH_ne H' hH')]
  exact eqOn_hyperplane_of_card_agree_gt hdegH (isDegLeOnHyperplane_of_mem_reedMuller hg H)
    (Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.mul_right_comm]
      exact (Nat.mul_lt_mul_of_pos_right hVS_gt (pow_pos Fintype.card_pos _)).trans_le
        (hlhs ▸ sum_card_inter_hyperplane_le_mul_card_normals Ag VS)))

/-- **Unified hyperplane clique lifting.** In any dimension `k + 3`, if `S` is a pairwise
consistent clique of hyperplanes carrying degree-`≤ d` functions `h` with
`(2 * d + 2) * |AffineHyperplane F (k + 3)| ≤ |F| * #S`, then there exists
`g ∈ reedMuller F (k + 3) d` agreeing with `h H` on every `H ∈ S`. -/
theorem exists_reedMuller_eq_on_hyperplane_clique (S : Finset (AffineHyperplane F (k + 3)))
    (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    (hS : (2 * d + 2) * Fintype.card (AffineHyperplane F (k + 3)) ≤ Fintype.card F * #S)
    (hdeg : ∀ H ∈ S, IsDegLeOnHyperplane H d (h H))
    (hcons : ∀ H₁ ∈ S, ∀ H₂ ∈ S, ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x) :
    ∃ g ∈ reedMuller F (k + 3) d, ∀ H ∈ S, ∀ x ∈ H.points, h H x = g x := by
  classical
  have hdq : 2 * d + 2 ≤ Fintype.card F :=
    Nat.le_of_mul_le_mul_right (hS.trans (Nat.mul_le_mul_left _ (card_le_univ S)))
      (card_affineHyperplane_pos (k + 2))
  obtain ⟨a₀, ha₀, e₀, he₀, hpar_ge, hV_ge⟩ := exists_parallel_pencil_and_vertical S hS
  have he₀_ne : e₀ ≠ 0 := fun h0 => by simp [h0] at he₀
  let Φ := alignedFrameEquiv ⟨a₀, 0, ha₀⟩ e₀ he₀
  obtain ⟨G, hG_tot, hG_VS⟩ :=
    exists_mvPolynomial_two_mul_on_vertical_hyperplanes S h ha₀ he₀ hpar_ge hdeg hcons
  let VS := S.filter fun H => H.normal ≠ a₀ ∧ H.normal ⬝ᵥ e₀ = 0
  let NVS := VS.image AffineHyperplane.normal
  have hNVS (b) (hb : b ∈ NVS) : firstNonzero b = 1 ∧ b ⬝ᵥ e₀ = 0 := by
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hb
    exact ⟨H.firstNonzero_normal, (mem_filter.mp hH).2.2⟩
  have hVS_le : #VS ≤ Fintype.card F * #NVS :=
    Finset.card_le_mul_card_image _ _ fun b _ => card_filter_normal_eq_le VS b
  have hNVS_le : #NVS * (Fintype.card F - 1) ≤ Fintype.card F ^ (k + 2) - 1 := by
    simpa using card_normNormals_in_cone_mul_le NVS (AffineHyperplane.ofEq he₀_ne 0).points
      (fun b hb => (hNVS b hb).1) ((AffineHyperplane.mem_points_ofEq he₀_ne 0 _).mpr (by simp))
      (fun b hb c _ => (AffineHyperplane.mem_points_ofEq he₀_ne 0 _).mpr
        (by rw [dotProduct_smul, dotProduct_comm, (hNVS b hb).2, smul_zero]))
  obtain ⟨hU_gt, hVS_gt⟩ := clique_density_bounds hdq hS hV_ge hVS_le hNVS_le
  let U := univ.filter fun v : Fin (k + 3) → F => (∃ c : F, v = c • e₀) ∨ ∃ b ∈ NVS, b ⬝ᵥ v = 0
  have hG_deg : G.totalDegree ≤ d :=
    totalDegree_le_of_line_degree_le (U.image Φ.symm)
      ((Nat.mul_le_mul_right _ hG_tot).trans_lt (hU_gt.trans_le <|
        (card_union_orth_linearHyperplanes_ge he₀_ne NVS hNVS).trans_eq
          (card_image_of_injective _ Φ.symm.injective).symm)) fun w hw => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨H, hH, hdir0⟩ : ∃ H ∈ VS, H.normal ⬝ᵥ v = 0 := by
        rcases (mem_filter.mp hv).2 with ⟨c, rfl⟩ | ⟨b, hb, hbv⟩
        · obtain ⟨H, hH⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hVS_gt)
          exact ⟨H, hH, by rw [dotProduct_smul, (mem_filter.mp hH).2.2, smul_zero]⟩
        · obtain ⟨H, hH, rfl⟩ := mem_image.mp hb
          exact ⟨H, hH, hbv⟩
      obtain ⟨R, hR_deg, hR_ev⟩ := exists_poly_on_hyperplane_line (H := H)
        (hdeg H (mem_filter.mp hH).1) (H.dotProduct_embed 0) hdir0
      exact ⟨Φ.symm (H.embed 0), R, hR_deg, fun t => by
        rw [← map_smul, ← map_add]
        exact (hG_VS H (mem_filter.mp hH).1 (mem_filter.mp hH).2.2 _
          (by simp [dotProduct_add, dotProduct_smul, hdir0])).trans (hR_ev t)⟩
  have hg_rm : (fun y => eval (Φ.symm y) G) ∈ reedMuller F (k + 3) d := by
    simpa [zero_add] using
      reedMuller_comp_linearMap (eval_mem_reedMuller hG_deg) 0 Φ.symm.toLinearMap
  refine ⟨fun y => eval (Φ.symm y) G, hg_rm, fun H hH => ?_⟩
  by_cases hH_VS : H ∈ VS
  · exact fun x hx => (hG_VS H hH (mem_filter.mp hH_VS).2.2 x hx).symm
  · exact eqOn_of_consistent_with_vertical_hyperplanes hg_rm (hdeg H hH)
      (fun H' hH' heq => hH_VS (mem_filter.mpr ⟨hH, heq.symm ▸ (mem_filter.mp hH').2.1,
        heq.symm ▸ (mem_filter.mp hH').2.2⟩))
      (fun H' hH' => hcons H hH H' (mem_filter.mp hH').1)
      (fun H' hH' => hG_VS H' (mem_filter.mp hH').1 (mem_filter.mp hH').2.2) hVS_gt

end HyperplaneClique

end Cslib.Code.RazSafra
