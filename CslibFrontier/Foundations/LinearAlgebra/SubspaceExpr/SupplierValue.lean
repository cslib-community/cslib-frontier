/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.OneSidedDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Constructions

/-!
# Supplier values and threshold ranks

The threshold rank estimates below are conditional on the supplier laws of
[OpenAI2026HamiltonianPermanent, Section 9.1]. A supplier is a subspace of a
finite-dimensional space `E` with a site and a real bias. `SiteCone` records a tip,
dilations for all real scalars and interpolation with prescribed values on the
diagonal and along rays from the tip.

`SupplierValue.val` accepts any finite list. Isomorphism invariance and agreement under
equal labelwise sums (`labSum`) also apply to nonspanning lists. The remaining laws
describe continuity, scaling, convexity, changes in bias, additivity and diminishing
increments for spanning families. We record both presentations of additivity to let
clients work directly with binary products and dependent finite products.

Adjoining the *root supplier* `(E, 0, s)` gives the convex function `s ↦ λ_L(s)`
(`Cslib.SubspaceExpr.SupplierValue.rootVal`); the *threshold rank* of `L` is
`r_E(L) = dim E - λ'_{L,+}(0)` (`Cslib.SubspaceExpr.SupplierValue.rank`), [Equation (9.1)]. It lies
in `[0, dim E]` and is monotone under adding suppliers and enlarging their subspaces
(`Cslib.SubspaceExpr.SupplierValue.rank_mono`), parts of [OpenAI2026HamiltonianPermanent,
Lemma 9.1].

## Main definitions

* `Cslib.SubspaceExpr.SiteCone`, `Cslib.SubspaceExpr.labSum`,
  `Cslib.SubspaceExpr.SupplierValue`.
* `Cslib.SubspaceExpr.SupplierValue.rootVal`, `Cslib.SubspaceExpr.SupplierValue.rank`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 9.1 and
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module

namespace Cslib.SubspaceExpr

/-- Site data with real dilations and interpolation along rays from the tip. -/
structure SiteCone (Y : Type) [TopologicalSpace Y] where
  /-- The tip. -/
  tip : Y
  /-- Dilation `c • y`. -/
  dil : ℝ → Y → Y
  dil_tip : ∀ c, dil c tip = tip
  dil_one : ∀ y, dil 1 y = y
  dil_zero : ∀ y, dil 0 y = tip
  dil_mul : ∀ c c' y, dil c (dil c' y) = dil (c * c') y
  continuous_dil : ∀ y, Continuous fun c => dil c y
  /-- Interpolation, constrained on the diagonal and for the first site equal to the tip. -/
  geo : Y → Y → ℝ → Y
  geo_self : ∀ y t, geo y y t = y
  geo_tip : ∀ y t, geo tip y t = dil t y

variable {K : Type} [Field K]

/-- The subspace supplied at the label `ℓ`: the sum of the suppliers with that label. -/
@[expose] def labSum {E σ Λ : Type} [AddCommGroup E] [Module K E] (A : σ → Submodule K E)
    (lab : σ → Λ) (ℓ : Λ) : Submodule K E :=
  ⨆ (s) (_ : lab s = ℓ), A s

section labSum

variable {E σ τ Λ : Type} [AddCommGroup E] [Module K E]

theorem labSum_sumElim (A : σ → Submodule K E) (A' : τ → Submodule K E) (lab : σ → Λ)
    (lab' : τ → Λ) (ℓ : Λ) :
    labSum (Sum.elim A A') (Sum.elim lab lab') ℓ = labSum A lab ℓ ⊔ labSum A' lab' ℓ := by
  simp only [labSum, iSup_sum, Sum.elim_inl, Sum.elim_inr]

theorem labSum_unit_self (V : Submodule K E) (ℓ : Λ) :
    labSum (fun _ : Unit => V) (fun _ => ℓ) ℓ = V := by
  simp [labSum]

theorem labSum_unit_of_ne (V : Submodule K E) {ℓ₀ ℓ : Λ} (h : ℓ₀ ≠ ℓ) :
    labSum (fun _ : Unit => V) (fun _ => ℓ₀) ℓ = ⊥ := by
  simp [labSum, h]

theorem le_labSum (A : σ → Submodule K E) (lab : σ → Λ) (s : σ) : A s ≤ labSum A lab (lab s) :=
  le_iSup₂_of_le s rfl le_rfl

theorem iSup_labSum (A : σ → Submodule K E) (lab : σ → Λ) : ⨆ ℓ, labSum A lab ℓ = ⨆ s, A s :=
  le_antisymm (iSup_le fun _ => iSup₂_le fun s _ => le_iSup A s)
    (iSup_le fun s => le_iSup_of_le (lab s) (le_labSum A lab s))

end labSum

/-- A *supplier value* [OpenAI2026HamiltonianPermanent, Section 9.1, properties (1)–(3)]: a real
value of finite lists of labeled suppliers. The direct sum rule is stated for two spaces and, as
its iterate, for finitely many. -/
structure SupplierValue (K : Type) [Field K] {Y : Type} [TopologicalSpace Y] (C : SiteCone Y) where
  /-- The value of a list of suppliers `A` with labels `lab`. -/
  val : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type} [Fintype σ],
    (σ → Submodule K E) → (σ → Y × ℝ) → ℝ
  /-- Isomorphisms of `E` preserve value. -/
  val_map : ∀ {E E' : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] [AddCommGroup E']
    [Module K E'] [FiniteDimensional K E'] {σ : Type} [Fintype σ] (φ : E ≃ₗ[K] E')
    (A : σ → Submodule K E) (lab : σ → Y × ℝ),
      val (fun s => (A s).map φ.toLinearMap) lab = val A lab
  /-- Merging: the value depends only on the subspace supplied at each label. -/
  val_congr : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ σ' : Type}
    [Fintype σ] [Fintype σ'] (A : σ → Submodule K E) (lab : σ → Y × ℝ) (A' : σ' → Submodule K E)
    (lab' : σ' → Y × ℝ), (∀ ℓ, labSum A lab ℓ = labSum A' lab' ℓ) → val A lab = val A' lab'
  /-- Continuity in the labels. -/
  continuous_val : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type}
    [Fintype σ] (A : σ → Submodule K E), ⨆ s, A s = ⊤ → Continuous fun lab => val A lab
  /-- Positive homogeneity under common dilation of the labels. -/
  val_dilate : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type}
    [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ), ⨆ s, A s = ⊤ → ∀ c : ℝ, 0 < c →
      val A (fun s => (C.dil c (lab s).1, c * (lab s).2)) = c * val A lab
  /-- Convexity under simultaneous geodesic interpolation of sites and linear interpolation of
  biases. -/
  val_convex : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type}
    [Fintype σ] (A : σ → Submodule K E) (lab₀ lab₁ : σ → Y × ℝ), ⨆ s, A s = ⊤ → ∀ t : ℝ,
      0 ≤ t → t ≤ 1 →
      val A (fun s => (C.geo (lab₀ s).1 (lab₁ s).1 t, (1 - t) * (lab₀ s).2 + t * (lab₁ s).2)) ≤
        (1 - t) * val A lab₀ + t * val A lab₁
  /-- Increasing a bias can only increase value. -/
  val_mono_bias : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type}
    [Fintype σ] (A : σ → Submodule K E) (lab lab' : σ → Y × ℝ), ⨆ s, A s = ⊤ →
      (∀ s, (lab s).1 = (lab' s).1 ∧ (lab s).2 ≤ (lab' s).2) → val A lab ≤ val A lab'
  /-- Adding a supplier can only increase value. -/
  val_le_add : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ τ : Type}
    [Fintype σ] [Fintype τ] (A : σ → Submodule K E) (lab : σ → Y × ℝ) (A' : τ → Submodule K E)
    (lab' : τ → Y × ℝ), ⨆ s, A s = ⊤ → val A lab ≤ val (Sum.elim A A') (Sum.elim lab lab')
  /-- Shifting every bias by `t` adds `t dim E`. -/
  val_shift : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type}
    [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ), ⨆ s, A s = ⊤ → ∀ t : ℝ,
      val A (fun s => ((lab s).1, (lab s).2 + t)) = val A lab + t * finrank K E
  /-- Direct sums of two spaces with their suppliers add values. -/
  val_prod : ∀ {E₁ E₂ : Type} [AddCommGroup E₁] [Module K E₁] [FiniteDimensional K E₁]
    [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₂] {σ₁ σ₂ : Type} [Fintype σ₁]
    [Fintype σ₂] (A₁ : σ₁ → Submodule K E₁) (A₂ : σ₂ → Submodule K E₂) (lab₁ : σ₁ → Y × ℝ)
    (lab₂ : σ₂ → Y × ℝ), ⨆ s, A₁ s = ⊤ → ⨆ s, A₂ s = ⊤ →
      val (Sum.elim (fun s => (A₁ s).map (LinearMap.inl K E₁ E₂))
        (fun s => (A₂ s).map (LinearMap.inr K E₁ E₂))) (Sum.elim lab₁ lab₂) =
        val A₁ lab₁ + val A₂ lab₂
  /-- Finite direct sums of spaces with their suppliers add values. -/
  val_pi : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)] {σ : ι → Type} [∀ i, Fintype (σ i)]
    (A : ∀ i, σ i → Submodule K (E i)) (lab : ∀ i, σ i → Y × ℝ), (∀ i, ⨆ s, A i s = ⊤) →
      val (fun x : Σ i, σ i => (A x.1 x.2).map (LinearMap.single K E x.1))
        (fun x => lab x.1 x.2) = ∑ i, val (A i) (lab i)
  /-- **Diminishing increments**: adding suppliers gains less to a larger spanning base list. -/
  val_submod : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {σ σ' τ : Type} [Fintype σ] [Fintype σ'] [Fintype τ] (A : σ → Submodule K E)
    (lab : σ → Y × ℝ) (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ) (B : τ → Submodule K E)
    (labB : τ → Y × ℝ), ⨆ s, A s = ⊤ → (∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) →
      val (Sum.elim A' B) (Sum.elim lab' labB) - val A' lab' ≤
        val (Sum.elim A B) (Sum.elim lab labB) - val A lab

namespace SupplierValue

variable {Y : Type} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue K C)
variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ τ : Type} [Fintype σ] [Fintype τ]

/-- Enlarging the supplied subspaces can only increase value. -/
theorem val_mono {σ' : Type} [Fintype σ'] (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ) (hA : ⨆ s, A s = ⊤)
    (h : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) : V.val A lab ≤ V.val A' lab' := by
  refine (V.val_le_add A lab A' lab' hA).trans (le_of_eq (V.val_congr _ _ _ _ fun ℓ => ?_))
  rw [labSum_sumElim]
  exact sup_eq_right.mpr (h ℓ)

/-- **A redundant supplier** — one whose subspace is supplied at the same site with a higher or
equal bias — does not change the value. -/
theorem val_add_redundant (A : σ → Submodule K E) (lab : σ → Y × ℝ) (hA : ⨆ s, A s = ⊤)
    (W : Submodule K E) (y : Y) {θ θ' : ℝ} (hθ : θ ≤ θ') (hW : W ≤ labSum A lab (y, θ')) :
    V.val (Sum.elim A fun _ : Unit => W) (Sum.elim lab fun _ => (y, θ)) = V.val A lab := by
  have hspan : ⨆ x, Sum.elim A (fun _ : Unit => W) x = ⊤ :=
    eq_top_iff.mpr (hA ▸ iSup_le fun s => le_iSup_of_le (Sum.inl s) le_rfl)
  refine le_antisymm ?_ (V.val_le_add A lab _ _ hA)
  refine (V.val_mono_bias _ _ (Sum.elim lab fun _ => (y, θ')) hspan ?_).trans
    (le_of_eq (V.val_congr _ _ _ _ fun ℓ => ?_))
  · rintro (s | s)
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, hθ⟩
  · rw [labSum_sumElim]
    by_cases h : (y, θ') = ℓ
    · subst h
      rw [labSum_unit_self]
      exact sup_eq_left.mpr hW
    · rw [labSum_unit_of_ne _ h, sup_bot_eq]

/-! ### The root supplier -/

/-- The value `λ_L(s)` of the list with the root supplier `(E, 0, s)` adjoined. -/
@[expose] noncomputable def rootVal (A : σ → Submodule K E) (lab : σ → Y × ℝ) (s : ℝ) : ℝ :=
  V.val (Sum.elim A fun _ : Unit => (⊤ : Submodule K E)) (Sum.elim lab fun _ => (C.tip, s))

/-- **The threshold rank** `r_E(L) = dim E - λ'_{L,+}(0)` [OpenAI2026HamiltonianPermanent,
Equation (9.1)]. -/
@[expose] noncomputable def rank (A : σ → Submodule K E) (lab : σ → Y × ℝ) : ℝ :=
  finrank K E - derivWithin (V.rootVal A lab) (Ioi 0) 0

omit [FiniteDimensional K E] [Fintype σ] in
theorem iSup_root (A : σ → Submodule K E) :
    ⨆ x, Sum.elim A (fun _ : Unit => (⊤ : Submodule K E)) x = ⊤ :=
  eq_top_iff.mpr (le_iSup_of_le (Sum.inr ()) le_rfl)

variable (A : σ → Submodule K E) (lab : σ → Y × ℝ)

theorem convexOn_rootVal : ConvexOn ℝ univ (V.rootVal A lab) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := V.val_convex (Sum.elim A fun _ : Unit => (⊤ : Submodule K E))
    (Sum.elim lab fun _ => (C.tip, x)) (Sum.elim lab fun _ => (C.tip, y)) (iSup_root A) b hb
    (by linarith)
  have hlab : (fun s : σ ⊕ Unit => (C.geo ((Sum.elim lab fun _ => (C.tip, x)) s).1
      ((Sum.elim lab fun _ => (C.tip, y)) s).1 b,
        (1 - b) * ((Sum.elim lab fun _ => (C.tip, x)) s).2 +
        b * ((Sum.elim lab fun _ => (C.tip, y)) s).2)) =
      Sum.elim lab fun _ => (C.tip, a • x + b • y) := by
    funext s
    rcases s with s | s
    · simp only [Sum.elim_inl, C.geo_self]
      ext <;> simp only
      ring
    · simp only [Sum.elim_inr, C.geo_self, smul_eq_mul]
      ext <;> simp only
      rw [← hab]
      ring
  rw [hlab, show 1 - b = a by linarith] at h
  simpa [rootVal, smul_eq_mul] using h

theorem rootVal_mono : Monotone (V.rootVal A lab) := fun s s' hss' =>
  V.val_mono_bias _ _ _ (iSup_root A) fun x => by
    rcases x with x | x
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, hss'⟩

/-- Lowering every ordinary bias by `c`. -/
@[expose] def lower (lab : σ → Y × ℝ) (c : ℝ) : σ → Y × ℝ := fun s => ((lab s).1, (lab s).2 - c)

/-- **Bias translation**: `λ_L(s + c) = λ_{L - c}(s) + c dim E`. -/
theorem rootVal_add (s c : ℝ) :
    V.rootVal A lab (s + c) = V.rootVal A (lower lab c) s + c * finrank K E := by
  have h := V.val_shift (Sum.elim A fun _ : Unit => (⊤ : Submodule K E))
    (Sum.elim (lower lab c) fun _ => (C.tip, s)) (iSup_root A) c
  rw [rootVal, rootVal, ← h]
  congr 1
  funext x
  rcases x with x | x
  · simp [lower]
  · simp

theorem rootVal_lower_anti {c c' : ℝ} (hcc' : c ≤ c') (s : ℝ) :
    V.rootVal A (lower lab c') s ≤ V.rootVal A (lower lab c) s :=
  V.val_mono_bias _ _ _ (iSup_root A) fun x => by
    rcases x with x | x
    · exact ⟨rfl, by simp only [Sum.elim_inl, lower]; linarith⟩
    · exact ⟨rfl, le_rfl⟩

theorem rootVal_sub_le (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    V.rootVal A lab (s + h) - V.rootVal A lab s ≤ h * finrank K E := by
  have h1 := V.rootVal_add A lab s h
  have h2 := V.rootVal_lower_anti A lab hh s
  have h3 : V.rootVal A (lower lab 0) s = V.rootVal A lab s := by
    congr 1
    funext x
    simp [lower]
  linarith

theorem rightDeriv_rootVal_nonneg (x : ℝ) : 0 ≤ derivWithin (V.rootVal A lab) (Ioi x) x :=
  ((V.rootVal_mono A lab).monotoneOn _).derivWithin_nonneg

theorem rightDeriv_rootVal_le (x : ℝ) : derivWithin (V.rootVal A lab) (Ioi x) x ≤ finrank K E := by
  refine ((V.convexOn_rootVal A lab).rightDeriv_le_slope_of_mem_interior
    (by simp) (mem_univ _) (show x < x + 1 by linarith)).trans ?_
  rw [slope_def_field, show x + 1 - x = 1 by ring, div_one]
  have := V.rootVal_sub_le A lab x zero_le_one
  linarith

theorem rank_nonneg : 0 ≤ V.rank A lab :=
  sub_nonneg.mpr (V.rightDeriv_rootVal_le A lab 0)

theorem rank_le : V.rank A lab ≤ finrank K E := by
  have := V.rightDeriv_rootVal_nonneg A lab 0
  rw [rank]
  linarith

/-- Raising the root bias from `0` to `h ≥ 0` amounts to adding the root `(E, 0, h)`. -/
theorem val_root_root {h : ℝ} (hh : 0 ≤ h) :
    V.val (Sum.elim (Sum.elim A fun _ : Unit => (⊤ : Submodule K E)) fun _ : Unit => ⊤)
      (Sum.elim (Sum.elim lab fun _ => (C.tip, 0)) fun _ => (C.tip, h)) = V.rootVal A lab h := by
  rw [rootVal]
  have := V.val_add_redundant (Sum.elim A fun _ : Unit => (⊤ : Submodule K E))
    (Sum.elim lab fun _ => (C.tip, h)) (iSup_root A) ⊤ C.tip hh
    (le_iSup₂_of_le (Sum.inr ()) rfl le_rfl)
  rw [← this]
  refine V.val_congr _ _ _ _ fun ℓ => ?_
  simp only [labSum_sumElim]
  rw [sup_right_comm]

omit [Fintype σ] in
/-- Comparing right derivatives through slopes. -/
theorem rightDeriv_le_of_slope_le {f g : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (h : ∀ t > 0, f t - f 0 ≤ g t - g 0) :
    derivWithin f (Ioi 0) 0 ≤ derivWithin g (Ioi 0) 0 := by
  refine le_of_tendsto_of_tendsto (hf.tendsto_slope_right 0) (hg.tendsto_slope_right 0) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope_def_field, sub_zero]
  exact div_le_div_of_nonneg_right (h t ht) (le_of_lt ht)

/-- **The threshold rank is monotone** under adding suppliers and enlarging their subspaces
[OpenAI2026HamiltonianPermanent, Lemma 9.1]. -/
theorem rank_mono {σ' : Type} [Fintype σ'] (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ)
    (h : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) : V.rank A lab ≤ V.rank A' lab' := by
  rw [rank, rank, sub_le_sub_iff_left]
  refine rightDeriv_le_of_slope_le (V.convexOn_rootVal A' lab') (V.convexOn_rootVal A lab)
    fun t ht => ?_
  rw [← V.val_root_root A lab ht.le, ← V.val_root_root A' lab' ht.le]
  refine V.val_submod _ _ _ _ _ _ (iSup_root A) fun ℓ => ?_
  rw [labSum_sumElim, labSum_sumElim]
  exact sup_le_sup_right (h ℓ) _

/-- Changing coordinates by a linear isomorphism preserves the entire rooted value function. -/
theorem rootVal_map {E' : Type} [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']
    (φ : E ≃ₗ[K] E') :
    V.rootVal (fun s => (A s).map φ.toLinearMap) lab = V.rootVal A lab := by
  funext s
  have hA : (fun x => (Sum.elim A (fun _ : Unit => (⊤ : Submodule K E)) x).map φ.toLinearMap) =
      Sum.elim (fun s => (A s).map φ.toLinearMap) fun _ : Unit => ⊤ := by
    funext x
    rcases x with x | x
    · rfl
    · simp [Submodule.map_top, LinearEquiv.range]
  rw [rootVal, rootVal, ← hA, V.val_map φ]

/-- Isomorphisms of `E` preserve threshold rank. -/
theorem rank_map {E' : Type} [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']
    (φ : E ≃ₗ[K] E') : V.rank (fun s => (A s).map φ.toLinearMap) lab = V.rank A lab := by
  rw [rank, rank, V.rootVal_map A lab φ, φ.finrank_eq]

end SupplierValue

end Cslib.SubspaceExpr
