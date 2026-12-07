/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.AlmostEntropicCone
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subspace-Rank Cones, Group-Characterizable Entropy, and the $S_5$ Ingleton Obstruction

This module extends `CslibFrontier/Probability/NonShannon.lean` and
`CslibFrontier/Probability/AlmostEntropicCone.lean` in namespace `Cslib.Probability.PMF` with the
linear-algebraic and finite-group-theoretic entropy cones inside $\Gamma^*_n$ and
$\overline{\Gamma^*_n}$:

1. **Subspace-rank vectors and Ingleton's inequality** ([Ingleton1971], consulted via [Kinser2011],
   `arXiv:0905.1519v3`, §1.2, eq. (1), p. 2, and §2, Lemma 2, pp. 3–4):
   - `subspaceRankVec`: the rank function $S \mapsto \dim_F(\bigsqcup_{i \in S} W_i)$ of $n$
     subspaces of a vector space over a division ring $F$, proved to be a Shannon polymatroid
     (`subspaceRankVec_isPolymatroid`).
   - `ingleton_ineq_of_subspace_rank` and `ingleton_ineq_subspaceRankVec`: Ingleton's inequality
     for arbitrary arrangements of four subspaces over any division ring $F$.
   - `LinearEntropicRegion n` ($L_n^{\mathrm{lin}}$) and `SubspaceRankCone n` ($L_n$), with
     `ingleton_ineq_subspaceRankCone` and pullback closure (`subspaceRankCone_pullback`).

2. **Chan–Yeung group-characterizable entropy vectors** ([ChanYeung2002], paywalled; consulted via
   [MaoHassibi2009], `arXiv:0910.1335v1`, §I-A, pp. 2–3):
   - `groupEntVec G H` ($S \mapsto \log_2 [G : \bigcap_{i \in S} H_i]$) and
     `GroupCharacterizableRegion n` ($\Upsilon_n$).
   - `linearEntropic_subset_groupCharacterizable` ($L_n^{\mathrm{lin}} \subseteq \Upsilon_n$, via
     dual annihilator subgroups in the finite additive group of the dual space),
     `groupCharacterizable_subset_entropic` ($\Upsilon_n \subseteq \Gamma^*_n$, via uniform
     left-coset random variables on $G$), and `subspaceRankCone_subset_almostEntropic`
     ($L_n \subseteq \overline{\Gamma^*_n}$).

3. **$S_5$ subgroup-lattice Ingleton violation** ([MaoHassibi2009], `arXiv:0910.1335v1`, §I-B,
   eq. (3), p. 4, and §IV, p. 8):
   - Explicit four-subgroup witness `s5Subgroups` in `Equiv.Perm (Fin 5)` of orders $8, 8, 20, 6$
     with `ingletonExpr_s5GroupEntVec` ($\square(C, D; A, B) = \log_2(15 / 16) < 0$), yielding
     strict separations `linearEntropic_ssubset_groupCharacterizable`
     ($L_n^{\mathrm{lin}} \subsetneq \Upsilon_n$) and `subspaceRankCone_ssubset_almostEntropic`
     ($L_n \subsetneq \overline{\Gamma^*_n}$) for all $n \ge 4$.

## References

- [Ingleton1971] A. W. Ingleton, *Representation of matroids*, in *Combinatorial Mathematics and
  its Applications*, Academic Press, 1971, pp. 149–167 (not inspected directly; consulted via
  [Kinser2011], §1.2, eq. (1), p. 2).
- [ChanYeung2002] T. H. Chan and R. W. Yeung, *On a relation between information inequalities and
  group theory*, IEEE Trans. Inform. Theory 48(7):1992–1995, 2002 (paywalled; consulted via
  [MaoHassibi2009], §I-A, pp. 2–3).
- [MaoHassibi2009] W. Mao and B. Hassibi, *Violating the Ingleton inequality with finite groups*,
  `arXiv:0910.1335v1`, 2009.
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-! ### Section 1: Subspace-Rank Vectors and Ingleton's Inequality -/

section SubspaceRank

/-- Subspace-rank vector `S ↦ finrank_F(⨆ i ∈ S, W i)` induced by `n` subspaces
`W : Fin n → Submodule F V` of a vector space `V` over a division ring `F`. -/
@[expose] noncomputable def subspaceRankVec {n : ℕ} {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) : Finset (Fin n) → ℝ :=
  fun S => (Module.finrank F ↥(⨆ i ∈ S, W i) : ℝ)

/-- Union distributes over indexed subspace suprema `⨆ i ∈ S, W i`. -/
theorem iSup_union_submod {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (W : Fin n → Submodule F V) (S T : Finset (Fin n)) :
    (⨆ i ∈ S ∪ T, W i) = (⨆ i ∈ S, W i) ⊔ (⨆ i ∈ T, W i) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Finset.mem_union.mp hi with hS | hT
    · exact le_sup_of_le_left (le_biSup W hS)
    · exact le_sup_of_le_right (le_biSup W hT)
  · exact sup_le (iSup₂_le fun i hi => le_biSup W (Finset.mem_union_left T hi))
      (iSup₂_le fun i hi => le_biSup W (Finset.mem_union_right S hi))

/-- Every subspace-rank vector over a finite-dimensional vector space is a Shannon polymatroid. -/
theorem subspaceRankVec_isPolymatroid {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    IsPolymatroid (subspaceRankVec W) where
  empty_eq := by
    unfold subspaceRankVec
    have hbot : (⨆ i ∈ (∅ : Finset (Fin n)), W i) = ⊥ := by simp
    rw [hbot]
    simp
  mono hST := by
    unfold subspaceRankVec
    exact Nat.cast_le.mpr (Submodule.finrank_mono (iSup₂_le fun i hi => le_biSup W (hST hi)))
  submod S T := by
    unfold subspaceRankVec
    rw [iSup_union_submod]
    have hle : (⨆ i ∈ S ∩ T, W i) ≤ (⨆ i ∈ S, W i) ⊓ (⨆ i ∈ T, W i) :=
      iSup₂_le fun i hi =>
        le_inf (le_biSup W (Finset.mem_inter.mp hi).1) (le_biSup W (Finset.mem_inter.mp hi).2)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i ∈ S, W i) (⨆ i ∈ T, W i)
    have h2 := Submodule.finrank_mono hle
    have hnat : Module.finrank F ↥((⨆ i ∈ S, W i) ⊔ (⨆ i ∈ T, W i)) +
        Module.finrank F ↥(⨆ i ∈ S ∩ T, W i) ≤
        Module.finrank F ↥(⨆ i ∈ S, W i) + Module.finrank F ↥(⨆ i ∈ T, W i) := by
      omega
    exact_mod_cast hnat

/-- **Ingleton's inequality for four subspaces over any division ring** ([Ingleton1971]; consulted
via [Kinser2011], `arXiv:0905.1519v3`, §1.2, eq. (1), p. 2):
`dim(V₁) + dim(V₂) + dim(V₃ ⊔ V₄) + dim(V₁ ⊔ V₂ ⊔ V₃) + dim(V₁ ⊔ V₂ ⊔ V₄) ≤`
`dim(V₁ ⊔ V₂) + dim(V₁ ⊔ V₃) + dim(V₁ ⊔ V₄) + dim(V₂ ⊔ V₃) + dim(V₂ ⊔ V₄)`. -/
theorem ingleton_ineq_of_subspace_rank {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (V₁ V₂ V₃ V₄ : Submodule F V) :
    Module.finrank F V₁ + Module.finrank F V₂ + Module.finrank F ↥(V₃ ⊔ V₄) +
      Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) + Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) ≤
    Module.finrank F ↥(V₁ ⊔ V₂) + Module.finrank F ↥(V₁ ⊔ V₃) + Module.finrank F ↥(V₁ ⊔ V₄) +
      Module.finrank F ↥(V₂ ⊔ V₃) + Module.finrank F ↥(V₂ ⊔ V₄) := by
  let A : Submodule F V := (V₁ ⊔ V₃) ⊓ (V₂ ⊔ V₃)
  let B : Submodule F V := (V₁ ⊔ V₄) ⊓ (V₂ ⊔ V₄)
  have h3_le : V₃ ≤ A := le_inf le_sup_right le_sup_right
  have h4_le : V₄ ≤ B := le_inf le_sup_right le_sup_right
  have h12_le_A : V₁ ⊓ V₂ ≤ A :=
    le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
  have h12_le_B : V₁ ⊓ V₂ ≤ B :=
    le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
  have h34_le : Module.finrank F ↥(V₃ ⊔ V₄) ≤ Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_mono (sup_le (h3_le.trans le_sup_left) (h4_le.trans le_sup_right))
  have h12_le : Module.finrank F ↥(V₁ ⊓ V₂) ≤ Module.finrank F ↥(A ⊓ B) :=
    Submodule.finrank_mono (le_inf h12_le_A h12_le_B)
  have hAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hA := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₃) (V₂ ⊔ V₃)
  have hB := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊔ V₄) (V₂ ⊔ V₄)
  have h12 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have hsup3 : (V₁ ⊔ V₃) ⊔ (V₂ ⊔ V₃) = V₁ ⊔ V₂ ⊔ V₃ := by ac_nf
  have hsup4 : (V₁ ⊔ V₄) ⊔ (V₂ ⊔ V₄) = V₁ ⊔ V₂ ⊔ V₄ := by ac_nf
  rw [hsup3] at hA
  rw [hsup4] at hB
  change Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) + Module.finrank F ↥A =
    Module.finrank F ↥(V₁ ⊔ V₃) + Module.finrank F ↥(V₂ ⊔ V₃) at hA
  change Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) + Module.finrank F ↥B =
    Module.finrank F ↥(V₁ ⊔ V₄) + Module.finrank F ↥(V₂ ⊔ V₄) at hB
  omega

/-- Every `subspaceRankVec W` over a finite-dimensional vector space over a division ring `F`
satisfies Ingleton's inequality `0 ≤ ingletonExpr (subspaceRankVec W) C D A B` on arbitrary subsets
`A, B, C, D ⊆ Fin n`. -/
theorem ingleton_ineq_subspaceRankVec {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V)
    (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr (subspaceRankVec W) C D A B := by
  let V₁ : Submodule F V := ⨆ i ∈ C, W i
  let V₂ : Submodule F V := ⨆ i ∈ D, W i
  let V₃ : Submodule F V := ⨆ i ∈ A, W i
  let V₄ : Submodule F V := ⨆ i ∈ B, W i
  have hingR :
      (Module.finrank F ↥V₁ : ℝ) + (Module.finrank F ↥V₂ : ℝ) +
        (Module.finrank F ↥(V₃ ⊔ V₄) : ℝ) + (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) : ℝ) +
        (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) : ℝ) ≤
      (Module.finrank F ↥(V₁ ⊔ V₂) : ℝ) + (Module.finrank F ↥(V₁ ⊔ V₃) : ℝ) +
        (Module.finrank F ↥(V₁ ⊔ V₄) : ℝ) + (Module.finrank F ↥(V₂ ⊔ V₃) : ℝ) +
        (Module.finrank F ↥(V₂ ⊔ V₄) : ℝ) := by
    exact_mod_cast ingleton_ineq_of_subspace_rank V₁ V₂ V₃ V₄
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo subspaceRankVec
  rw [iSup_union_submod W C A, iSup_union_submod W D A, iSup_union_submod W (C ∪ D) A,
    iSup_union_submod W C B, iSup_union_submod W D B, iSup_union_submod W (C ∪ D) B,
    iSup_union_submod W A B, iSup_union_submod W C D]
  change 0 ≤
    ((Module.finrank F ↥(V₁ ⊔ V₃) : ℝ) + (Module.finrank F ↥(V₂ ⊔ V₃) : ℝ) -
      (Module.finrank F ↥V₃ : ℝ) - (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₃) : ℝ)) +
    ((Module.finrank F ↥(V₁ ⊔ V₄) : ℝ) + (Module.finrank F ↥(V₂ ⊔ V₄) : ℝ) -
      (Module.finrank F ↥V₄ : ℝ) - (Module.finrank F ↥(V₁ ⊔ V₂ ⊔ V₄) : ℝ)) +
    ((Module.finrank F ↥V₃ : ℝ) + (Module.finrank F ↥V₄ : ℝ) - (Module.finrank F ↥(V₃ ⊔ V₄) : ℝ)) -
    ((Module.finrank F ↥V₁ : ℝ) + (Module.finrank F ↥V₂ : ℝ) - (Module.finrank F ↥(V₁ ⊔ V₂) : ℝ))
  linarith

end SubspaceRank

/-! ### Section 2: Linear Entropic, Subspace-Rank, and Group-Characterizable Cones -/

section SubspaceAndGroupCones

/-- Finite-field linear entropic region `L_n^{lin}`: entropy vectors
`S ↦ log₂ |F| · finrank_F(⨆ i ∈ S, W i)` realized by subspaces of `Fin m → F` over a finite
field `F`. -/
@[expose] def LinearEntropicRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : ℕ)
      (W : Fin n → Submodule F (Fin m → F)),
      h = fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S}

/-- Finite-field subspace-rank generator predicate: `h = subspaceRankVec W` for subspaces
`W : Fin n → Submodule F (Fin m → F)` over some finite field `F`. -/
@[expose] def IsFiniteFieldSubspaceRank {n : ℕ} (h : Finset (Fin n) → ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (m : ℕ)
    (W : Fin n → Submodule F (Fin m → F)), h = subspaceRankVec W

/-- Inductive membership relation for the finite-field subspace-rank cone `L_n`, generated by `0`,
finite-field subspace-rank vectors, nonnegative scalar multiples, and finite sums. -/
inductive IsSubspaceRankCone (n : ℕ) : (Finset (Fin n) → ℝ) → Prop
  | zero : IsSubspaceRankCone n 0
  | of_subspace {h : Finset (Fin n) → ℝ} : IsFiniteFieldSubspaceRank h → IsSubspaceRankCone n h
  | smul {c : ℝ} {h : Finset (Fin n) → ℝ} : 0 ≤ c → IsSubspaceRankCone n h →
      IsSubspaceRankCone n (c • h)
  | add {h₁ h₂ : Finset (Fin n) → ℝ} : IsSubspaceRankCone n h₁ → IsSubspaceRankCone n h₂ →
      IsSubspaceRankCone n (h₁ + h₂)

/-- The finite-field subspace-rank cone `SubspaceRankCone n` (`L_n`), viewed as a subset of
`Finset (Fin n) → ℝ`. -/
@[expose] def SubspaceRankCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | IsSubspaceRankCone n h}

/-- Every vector in `LinearEntropicRegion n` lies in `SubspaceRankCone n`. -/
theorem linearEntropic_subset_subspaceRankCone {n : ℕ} :
    LinearEntropicRegion n ⊆ SubspaceRankCone n := by
  rintro h ⟨F, _, _, m, W, rfl⟩
  have h2le : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have hlt : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact_mod_cast hlt
  have hlog : 0 ≤ Real.logb 2 (Fintype.card F : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact IsSubspaceRankCone.smul hlog
    (IsSubspaceRankCone.of_subspace ⟨F, inferInstance, inferInstance, m, W, rfl⟩)

/-- Every vector in `SubspaceRankCone n` obeys Ingleton's inequality on all four subsets
`A, B, C, D ⊆ Fin n`. -/
theorem ingleton_ineq_subspaceRankCone {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ SubspaceRankCone n) (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr h C D A B := by
  induction hh with
  | zero =>
      unfold ingletonExpr vecCondMutualInfo vecMutualInfo
      simp
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      exact ingleton_ineq_subspaceRankVec W A B C D
  | @smul c' h' hc _ ih =>
      have hsc : ingletonExpr (c' • h') C D A B = c' * ingletonExpr h' C D A B := by
        unfold ingletonExpr vecCondMutualInfo vecMutualInfo
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsc]
      exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      have had : ingletonExpr (h₁ + h₂) C D A B =
          ingletonExpr h₁ C D A B + ingletonExpr h₂ C D A B := by
        unfold ingletonExpr vecCondMutualInfo vecMutualInfo
        simp only [Pi.add_apply]
        ring
      rw [had]
      linarith

/-- `SubspaceRankCone n` is closed under union-preserving subset-block pullbacks
`S ↦ h (S.biUnion f)` ([Kinser2011], `arXiv:0905.1519v3`, §2, Lemma 2, pp. 3–4). -/
theorem subspaceRankCone_pullback {n m : ℕ} (f : Fin m → Finset (Fin n))
    {h : Finset (Fin n) → ℝ} (hh : h ∈ SubspaceRankCone n) :
    (fun S : Finset (Fin m) => h (S.biUnion f)) ∈ SubspaceRankCone m := by
  induction hh with
  | zero => exact IsSubspaceRankCone.zero
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, d, W, rfl⟩
      refine IsSubspaceRankCone.of_subspace
        ⟨F, inferInstance, inferInstance, d, fun j => ⨆ i ∈ f j, W i, ?_⟩
      funext S
      unfold subspaceRankVec
      congr 1
      refine congrArg (fun U : Submodule F (Fin d → F) => Module.finrank F ↥U) (le_antisymm ?_ ?_)
      · exact iSup₂_le fun i hi => by
          rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
          exact (le_biSup W hij).trans (le_biSup (fun j => ⨆ i ∈ f j, W i) hj)
      · exact iSup₂_le fun j hj => iSup₂_le fun i hij =>
          le_biSup W (Finset.mem_biUnion.mpr ⟨j, hj, hij⟩)
  | smul hc _ ih => exact IsSubspaceRankCone.smul hc ih
  | add _ _ ih₁ ih₂ => exact IsSubspaceRankCone.add ih₁ ih₂

/-- `SubspaceRankCone n` is closed under coordinate-map pullbacks `S ↦ h (S.image f)`. -/
theorem subspaceRankCone_pullback_map {n m : ℕ} (f : Fin m → Fin n)
    {h : Finset (Fin n) → ℝ} (hh : h ∈ SubspaceRankCone n) :
    (fun S : Finset (Fin m) => h (S.image f)) ∈ SubspaceRankCone m := by
  have heq : (fun S : Finset (Fin m) => h (S.image f)) =
      fun S => h (S.biUnion fun j => {f j}) := by
    funext S
    congr 1
    ext i
    simp [eq_comm]
  rw [heq]
  exact subspaceRankCone_pullback (fun j => {f j}) hh

/-- Group-characterizable entropy vector `S ↦ log₂ [G : ⋂ i ∈ S, H i]` induced by a group `G`
and `n` subgroups `H : Fin n → Subgroup G` ([ChanYeung2002], consulted via [MaoHassibi2009],
`arXiv:0910.1335v1`, §I-A, p. 2). -/
@[expose] noncomputable def groupEntVec {n : ℕ} (G : Type*) [Group G]
    (H : Fin n → Subgroup G) : Finset (Fin n) → ℝ :=
  fun S => Real.logb 2 (((⨅ i ∈ S, H i : Subgroup G).index : ℕ) : ℝ)

/-- Equivalent cardinality-ratio formula `groupEntVec G H S = log₂ (|G| / |⋂ i ∈ S, H i|)`. -/
theorem groupEntVec_eq_logb_card_div {n : ℕ} (G : Type*) [Group G] [Fintype G]
    (H : Fin n → Subgroup G) (S : Finset (Fin n)) :
    groupEntVec G H S =
      Real.logb 2 ((Fintype.card G : ℝ) / (Nat.card ↥(⨅ i ∈ S, H i : Subgroup G) : ℝ)) := by
  unfold groupEntVec
  set K : Subgroup G := ⨅ i ∈ S, H i
  have hmul := Subgroup.card_mul_index K
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hKpos : 0 < Nat.card ↥K := by
    have : Nonempty ↥K := ⟨⟨1, K.one_mem⟩⟩
    exact Nat.card_pos
  have hKne : (Nat.card ↥K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  congr 1
  rw [← hG, ← hmul, Nat.cast_mul, mul_div_cancel_left₀ _ hKne]

/-- Group-characterizable region `Υ_n`: all entropy vectors `groupEntVec G H` realized by a finite
group `G` and `n` subgroups `H : Fin n → Subgroup G`. -/
@[expose] def GroupCharacterizableRegion (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Fin n → Subgroup G),
      h = groupEntVec G H}

private theorem dualAnnihilator_biSup {n : ℕ} {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (S : Finset (Fin n)) :
    (⨅ i ∈ S, (W i).dualAnnihilator) = (⨆ i ∈ S, W i).dualAnnihilator := by
  ext φ
  simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
  constructor
  · intro hS u hu
    let K : Submodule F V := LinearMap.ker φ
    have hUK : (⨆ i ∈ S, W i) ≤ K := iSup₂_le fun i hi v hv => hS i hi v hv
    exact hUK hu
  · intro hU i hi u hu
    exact hU u (le_biSup W hi hu)

/-- Every finite-field linear entropy vector is group-characterizable
(`LinearEntropicRegion n ⊆ GroupCharacterizableRegion n`), realized by the additive dual group
`Multiplicative (Module.Dual F (Fin m → F))` and dual annihilator subgroups `(W i).dualAnnihilator`.
-/
theorem linearEntropic_subset_groupCharacterizable {n : ℕ} :
    LinearEntropicRegion n ⊆ GroupCharacterizableRegion n := by
  classical
  rintro h ⟨F, _, _, m, W, rfl⟩
  have : Finite (Module.Dual F (Fin m → F)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual F (Fin m → F)) := Fintype.ofFinite _
  let G := Multiplicative (Module.Dual F (Fin m → F))
  let _ : Fintype G := Fintype.ofFinite _
  let toMulSub : Submodule F (Module.Dual F (Fin m → F)) → Subgroup G :=
    fun U => U.toAddSubgroup.toSubgroup
  refine ⟨G, inferInstance, inferInstance, fun i => toMulSub (W i).dualAnnihilator, ?_⟩
  funext S
  unfold groupEntVec
  let U : Submodule F (Fin m → F) := ⨆ i ∈ S, W i
  let _ : Fintype ↥U.dualAnnihilator := Fintype.ofFinite _
  have hinf : (⨅ i ∈ S, toMulSub (W i).dualAnnihilator) = toMulSub U.dualAnnihilator := by
    ext x
    simp only [Subgroup.mem_iInf]
    change (∀ i ∈ S, Multiplicative.toAdd x ∈ (W i).dualAnnihilator) ↔
      Multiplicative.toAdd x ∈ U.dualAnnihilator
    rw [← dualAnnihilator_biSup W S]
    simp only [Submodule.mem_iInf]
  rw [hinf]
  have hcard_mul := Subgroup.card_mul_index (toMulSub U.dualAnnihilator)
  have hG_card : Nat.card G = (Fintype.card F) ^ Module.finrank F (Module.Dual F (Fin m → F)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
      Module.card_eq_pow_finrank (K := F)]
  have hK_card : Nat.card ↥(toMulSub U.dualAnnihilator) =
      (Fintype.card F) ^ Module.finrank F ↥U.dualAnnihilator := by
    have heq_t : Nat.card ↥(toMulSub U.dualAnnihilator) = Nat.card ↥U.dualAnnihilator :=
      Nat.card_congr
        { toFun := fun x => ⟨Multiplicative.toAdd x.val, x.property⟩
          invFun := fun x => ⟨Multiplicative.ofAdd x.val, x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq_t, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  have hdual_dim : Module.finrank F (Module.Dual F (Fin m → F)) = Module.finrank F (Fin m → F) :=
    Subspace.dual_finrank_eq
  have hsum_rk : Module.finrank F ↥U + Module.finrank F ↥U.dualAnnihilator =
      Module.finrank F (Fin m → F) := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hindex_eq : (toMulSub U.dualAnnihilator).index = (Fintype.card F) ^ Module.finrank F ↥U := by
    rw [hK_card, hG_card, hdual_dim, ← hsum_rk, add_comm, pow_add] at hcard_mul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hcard_mul
  rw [hindex_eq, Nat.cast_pow, Real.logb_pow]
  unfold subspaceRankVec
  ring

private theorem uniform_map_quotient {G : Type*} [Group G] [Fintype G] (K : Subgroup G)
    [Fintype (G ⧸ K)] :
    (PMF.uniformOfFintype G).map (fun g : G => (g : G ⧸ K)) = PMF.uniformOfFintype (G ⧸ K) := by
  classical
  ext q
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  have hflt : (Finset.univ.filter fun g : G => (g₀ : G ⧸ K) = (g : G ⧸ K)) =
      (Finset.univ : Finset ↥K).map
        ⟨fun k => g₀ * k.val, fun _ _ hab => Subtype.ext (mul_left_cancel hab)⟩ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      eq_comm (a := (g₀ : G ⧸ K)), QuotientGroup.eq]
    constructor
    · intro hmem
      refine ⟨⟨g₀⁻¹ * g, ?_⟩, ?_⟩
      · have hinv : (g⁻¹ * g₀)⁻¹ = g₀⁻¹ * g := by group
        exact hinv ▸ K.inv_mem hmem
      · change g₀ * (g₀⁻¹ * g) = g
        group
    · rintro ⟨⟨k, hk⟩, hgk⟩
      have hgk' : g₀ * k = g := hgk
      rw [← hgk']
      have hinv : (g₀ * k)⁻¹ * g₀ = k⁻¹ := by group
      exact hinv ▸ K.inv_mem hk
  rw [← Finset.sum_filter, hflt, Finset.sum_const, Finset.card_map, Finset.card_univ,
    nsmul_eq_mul]
  have hmul : Fintype.card ↥K * Fintype.card (G ⧸ K) = Fintype.card G := by
    have h1 := Subgroup.card_mul_index K
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card] at h1
  have hKne : (Fintype.card ↥K : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [← hmul, Nat.cast_mul, ENNReal.mul_inv (Or.inl hKne) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel hKne (ENNReal.natCast_ne_top _), one_mul]

/-- Every group-characterizable entropy vector is entropic
(`GroupCharacterizableRegion n ⊆ EntropicRegion n`), realized by the uniform distribution on `G`
with left-coset random variables `X_i(g) = g H_i` ([ChanYeung2002], consulted via
[MaoHassibi2009], `arXiv:0910.1335v1`, §I-A, pp. 2–3). -/
theorem groupCharacterizable_subset_entropic {n : ℕ} :
    GroupCharacterizableRegion n ⊆ EntropicRegion n := by
  classical
  rintro h ⟨G, _, _, H, rfl⟩
  let cosetTuple : G → ∀ i : Fin n, G ⧸ H i := fun g i => (g : G ⧸ H i)
  let P : PMF (∀ i : Fin n, G ⧸ H i) := (PMF.uniformOfFintype G).map cosetTuple
  have hmem := entVec_mem_entropicRegion P
  have heq : entVec P = groupEntVec G H := by
    funext S
    let K : Subgroup G := ⨅ i ∈ S, H i
    let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
    let φ : G ⧸ K → ∀ i : ↥S, G ⧸ H i :=
      Quotient.lift (fun g i => (g : G ⧸ H i.val)) fun g₁ g₂ hrel => by
        funext ⟨i, hi⟩
        have hmemK : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
        exact QuotientGroup.eq.mpr ((Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hmemK i)) hi)
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      refine QuotientGroup.eq.mpr
        (Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mpr fun hi => ?_)
      exact QuotientGroup.eq.mp (congrFun hq ⟨i, hi⟩)
    have hcomp : P.map S.restrict =
        ((PMF.uniformOfFintype G).map (fun g : G => (g : G ⧸ K))).map φ := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    unfold entVec groupEntVec
    rw [hcomp, entropy_map_of_injective _ hφ_inj, uniform_map_quotient K, entropy_uniform]
    have hcard : Fintype.card (G ⧸ K) = K.index := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    rw [hcard]
  exact heq ▸ hmem

/-- Every vector in `SubspaceRankCone n` (`L_n`) lies in `AlmostEntropicCone n`
(`closure (Γ*_n)`). -/
theorem subspaceRankCone_subset_almostEntropic {n : ℕ} :
    SubspaceRankCone n ⊆ AlmostEntropicCone n := by
  intro h hh
  induction hh with
  | zero => exact almostEntropicCone_zero_mem n
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      have hlin : (fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S) ∈
          LinearEntropicRegion n := ⟨F, inferInstance, inferInstance, m, W, rfl⟩
      have halm : (fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S) ∈
          AlmostEntropicCone n :=
        subset_closure
          (groupCharacterizable_subset_entropic (linearEntropic_subset_groupCharacterizable hlin))
      have h2le : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
        have hlt : 2 ≤ Fintype.card F := Fintype.one_lt_card
        exact_mod_cast hlt
      have hlog_pos : 0 < Real.logb 2 (Fintype.card F : ℝ) :=
        Real.logb_pos (by norm_num) (by linarith)
      have hinv := almostEntropicCone_smul_mem (inv_nonneg.mpr hlog_pos.le) halm
      have heq : (Real.logb 2 (Fintype.card F : ℝ))⁻¹ •
          (fun S => Real.logb 2 (Fintype.card F : ℝ) * subspaceRankVec W S) =
          subspaceRankVec W := by
        funext S
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hlog_pos.ne']
      exact heq ▸ hinv
  | smul hc _ ih => exact almostEntropicCone_smul_mem hc ih
  | add _ _ ih₁ ih₂ => exact almostEntropicCone_add_mem ih₁ ih₂

end SubspaceAndGroupCones

/-! ### Section 3: $S_5$ Subgroup-Lattice Ingleton Violation -/

section S5IngletonViolation

private structure Perm5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
  deriving DecidableEq

private def Perm5.apply (p : Perm5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3
  | ⟨4, _⟩ => p.p4

private def Perm5.comp (p q : Perm5) : Perm5 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4⟩

private def Perm5.id : Perm5 := ⟨0, 1, 2, 3, 4⟩

private def Perm5.isEven (p : Perm5) : Bool :=
  let inv :=
    (if p.p0.val > p.p1.val then 1 else 0) + (if p.p0.val > p.p2.val then 1 else 0) +
    (if p.p0.val > p.p3.val then 1 else 0) + (if p.p0.val > p.p4.val then 1 else 0) +
    (if p.p1.val > p.p2.val then 1 else 0) + (if p.p1.val > p.p3.val then 1 else 0) +
    (if p.p1.val > p.p4.val then 1 else 0) + (if p.p2.val > p.p3.val then 1 else 0) +
    (if p.p2.val > p.p4.val then 1 else 0) + (if p.p3.val > p.p4.val then 1 else 0)
  inv % 2 == 0

private def perm5Insert (x : Fin 5) : List (List (Fin 5)) → List (List (Fin 5))
  | [] => []
  | l :: ls =>
      let rec ins : List (Fin 5) → List (List (Fin 5))
        | [] => [[x]]
        | y :: ys => (x :: y :: ys) :: (ins ys).map (y :: ·)
      ins l ++ perm5Insert x ls

private def s5AllPerms : List Perm5 :=
  (perm5Insert 0 (perm5Insert 1 (perm5Insert 2 (perm5Insert 3 [[4]])))).filterMap fun
    | [a, b, c, d, e] => some ⟨a, b, c, d, e⟩
    | _ => none

private def pairEq (a b c d : Fin 5) : Bool :=
  (a == c && b == d) || (a == d && b == c)

private def s5MemA (p : Perm5) : Bool :=
  p.p3 == 3 && (pairEq p.p0 p.p1 0 1 || pairEq p.p0 p.p1 2 4)

private def s5MemB (p : Perm5) : Bool :=
  p.p4 == 4 && (pairEq p.p0 p.p3 0 3 || pairEq p.p0 p.p3 1 2)

private def s5MemC (p : Perm5) : Bool :=
  let b := p.p0.val
  let a := (p.p1.val + 5 - b) % 5
  a != 0 && p.p2.val == (2 * a + b) % 5 &&
    p.p3.val == (3 * a + b) % 5 && p.p4.val == (4 * a + b) % 5

private def s5MemD (p : Perm5) : Bool :=
  p.isEven && pairEq p.p0 p.p2 0 2

private def s5SubgroupClosed (mem : Perm5 → Bool) : Bool :=
  let elems := s5AllPerms.filter mem
  mem Perm5.id && elems.all fun x => elems.all fun y => mem (x.comp y)

private def s5MaskPred (mask : ℕ) (p : Perm5) : Bool :=
  (if mask % 2 == 1 then s5MemA p else true) &&
  (if (mask / 2) % 2 == 1 then s5MemB p else true) &&
  (if (mask / 4) % 2 == 1 then s5MemC p else true) &&
  (if (mask / 8) % 2 == 1 then s5MemD p else true)

private def s5InterOrder (mask : ℕ) : ℕ :=
  (s5AllPerms.filter (s5MaskPred mask)).length

private theorem s5_card_nodup : s5AllPerms.length = 120 ∧ s5AllPerms.Nodup := by decide
private theorem s5_closedA : s5SubgroupClosed s5MemA = true := by decide
private theorem s5_closedB : s5SubgroupClosed s5MemB = true := by decide
private theorem s5_closedC : s5SubgroupClosed s5MemC = true := by decide
private theorem s5_closedD : s5SubgroupClosed s5MemD = true := by decide

private def toPerm5 (p : Equiv.Perm (Fin 5)) : Perm5 :=
  ⟨p 0, p 1, p 2, p 3, p 4⟩

private theorem toPerm5_apply (p : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (toPerm5 p).apply i = p i := by
  fin_cases i <;> rfl

private theorem toPerm5_comp (p q : Equiv.Perm (Fin 5)) :
    toPerm5 (p * q) = (toPerm5 p).comp (toPerm5 q) := by
  unfold toPerm5 Perm5.comp
  simp only [Equiv.Perm.mul_apply]
  congr 1 <;> exact (toPerm5_apply p _).symm

private theorem toPerm5_injective : Function.Injective toPerm5 := by
  intro p q h
  ext i
  have h1 := congrArg (fun r => r.apply i) h
  rw [toPerm5_apply p i, toPerm5_apply q i] at h1
  exact congrArg Fin.val h1

private theorem s5AllPerms_toFinset_eq :
    s5AllPerms.toFinset = Finset.univ.image toPerm5 := by
  have hbij : s5AllPerms.all (fun r =>
      decide (r.p0 ≠ r.p1 ∧ r.p0 ≠ r.p2 ∧ r.p0 ≠ r.p3 ∧ r.p0 ≠ r.p4 ∧
        r.p1 ≠ r.p2 ∧ r.p1 ≠ r.p3 ∧ r.p1 ≠ r.p4 ∧
        r.p2 ≠ r.p3 ∧ r.p2 ≠ r.p4 ∧ r.p3 ≠ r.p4)) = true := by decide
  have hcard_img : (Finset.univ.image toPerm5).card = 120 := by
    rw [Finset.card_image_of_injective _ toPerm5_injective, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hsub : s5AllPerms.toFinset ⊆ Finset.univ.image toPerm5 := by
    intro r hr
    rw [List.mem_toFinset] at hr
    rw [List.all_eq_true] at hbij
    rcases decide_eq_true_eq.mp (hbij r hr) with
      ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    have hinj : Function.Injective r.apply := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Perm5.apply] at hij <;>
        first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
    let e : Equiv.Perm (Fin 5) := Equiv.ofBijective r.apply (Finite.injective_iff_bijective.mp hinj)
    refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
    cases r
    rfl
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [List.toFinset_card_of_nodup s5_card_nodup.2, s5_card_nodup.1, hcard_img]

private theorem toPerm5_mem_s5AllPerms (p : Equiv.Perm (Fin 5)) : toPerm5 p ∈ s5AllPerms := by
  rw [← List.mem_toFinset, s5AllPerms_toFinset_eq]
  exact Finset.mem_image_of_mem toPerm5 (Finset.mem_univ p)

private theorem s5SubgroupClosed_one {mem : Perm5 → Bool} (hclosed : s5SubgroupClosed mem = true) :
    mem (toPerm5 (1 : Equiv.Perm (Fin 5))) = true := by
  unfold s5SubgroupClosed at hclosed
  exact (Bool.and_eq_true _ _ |>.mp hclosed).1

private theorem s5SubgroupClosed_mul {mem : Perm5 → Bool} (hclosed : s5SubgroupClosed mem = true)
    {p q : Equiv.Perm (Fin 5)} (hp : mem (toPerm5 p) = true) (hq : mem (toPerm5 q) = true) :
    mem (toPerm5 (p * q)) = true := by
  unfold s5SubgroupClosed at hclosed
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter] at hclosed
  rw [toPerm5_comp]
  exact hclosed.2 _ ⟨toPerm5_mem_s5AllPerms p, hp⟩ _ ⟨toPerm5_mem_s5AllPerms q, hq⟩

private theorem s5SubgroupClosed_inv {mem : Perm5 → Bool} (hclosed : s5SubgroupClosed mem = true)
    {p : Equiv.Perm (Fin 5)} (hp : mem (toPerm5 p) = true) :
    mem (toPerm5 p⁻¹) = true := by
  have hpow : ∀ k : ℕ, mem (toPerm5 (p ^ k)) = true := fun k => by
    induction k with
    | zero => exact s5SubgroupClosed_one hclosed
    | succ k ih => rw [pow_succ]; exact s5SubgroupClosed_mul hclosed ih hp
  have hpeq : p⁻¹ = p ^ (Fintype.card (Equiv.Perm (Fin 5)) - 1) := by
    apply mul_left_cancel (a := p)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
  rw [hpeq]
  exact hpow _

private def subgroupOfPerm5Pred (mem : Perm5 → Bool) (hclosed : s5SubgroupClosed mem = true) :
    Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {p | mem (toPerm5 p) = true}
  one_mem' := s5SubgroupClosed_one hclosed
  mul_mem' := s5SubgroupClosed_mul hclosed
  inv_mem' := s5SubgroupClosed_inv hclosed

/-- Explicit four-subgroup witness `(G_A, G_B, G_C, G_D)` in `Equiv.Perm (Fin 5)` of orders
`8, 8, 20, 6` violating Ingleton's inequality ([MaoHassibi2009], `arXiv:0910.1335v1`, §IV, p. 8).
-/
def s5Subgroups : Fin 4 → Subgroup (Equiv.Perm (Fin 5))
  | ⟨0, _⟩ => subgroupOfPerm5Pred s5MemA s5_closedA
  | ⟨1, _⟩ => subgroupOfPerm5Pred s5MemB s5_closedB
  | ⟨2, _⟩ => subgroupOfPerm5Pred s5MemC s5_closedC
  | ⟨3, _⟩ => subgroupOfPerm5Pred s5MemD s5_closedD

/-- Group-characterizable entropy vector of `s5Subgroups` in `S_5`. -/
@[expose] noncomputable def s5GroupEntVec : Finset (Fin 4) → ℝ :=
  groupEntVec (Equiv.Perm (Fin 5)) s5Subgroups

private def fin4Mask (S : Finset (Fin 4)) : ℕ :=
  (if (0 : Fin 4) ∈ S then 1 else 0) + (if (1 : Fin 4) ∈ S then 2 else 0) +
  (if (2 : Fin 4) ∈ S then 4 else 0) + (if (3 : Fin 4) ∈ S then 8 else 0)

private theorem s5_mem_inter_iff (S : Finset (Fin 4)) (p : Equiv.Perm (Fin 5)) :
    p ∈ (⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5))) ↔
      s5MaskPred (fin4Mask S) (toPerm5 p) = true := by
  simp only [Subgroup.mem_iInf, s5MaskPred, Bool.and_eq_true]
  have hbits : (fin4Mask S % 2 == 1) = decide ((0 : Fin 4) ∈ S) ∧
      ((fin4Mask S / 2) % 2 == 1) = decide ((1 : Fin 4) ∈ S) ∧
      ((fin4Mask S / 4) % 2 == 1) = decide ((2 : Fin 4) ∈ S) ∧
      ((fin4Mask S / 8) % 2 == 1) = decide ((3 : Fin 4) ∈ S) := by
    unfold fin4Mask
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]
  rw [hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2]
  constructor
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases h0 : (0 : Fin 4) ∈ S
      · simp only [h0, decide_true, ↓reduceIte]; exact h 0 h0
      · simp [h0]
    · by_cases h1 : (1 : Fin 4) ∈ S
      · simp only [h1, decide_true, ↓reduceIte]; exact h 1 h1
      · simp [h1]
    · by_cases h2 : (2 : Fin 4) ∈ S
      · simp only [h2, decide_true, ↓reduceIte]; exact h 2 h2
      · simp [h2]
    · by_cases h3 : (3 : Fin 4) ∈ S
      · simp only [h3, decide_true, ↓reduceIte]; exact h 3 h3
      · simp [h3]
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
    fin_cases i
    · change (0 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h0; exact h0
    · change (1 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h1; exact h1
    · change (2 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h2; exact h2
    · change (3 : Fin 4) ∈ S at hi; simp only [hi, decide_true, ↓reduceIte] at h3; exact h3

private theorem s5_inter_card_eq (S : Finset (Fin 4)) :
    Nat.card ↥(⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5))) =
      s5InterOrder (fin4Mask S) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hflt : (Finset.univ.filter fun p : Equiv.Perm (Fin 5) =>
      p ∈ (⨅ i ∈ S, s5Subgroups i : Subgroup (Equiv.Perm (Fin 5)))) =
      Finset.univ.filter fun p => s5MaskPred (fin4Mask S) (toPerm5 p) = true := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact s5_mem_inter_iff S p
  rw [hflt]
  have heq_set : (Finset.univ.filter fun p =>
      s5MaskPred (fin4Mask S) (toPerm5 p) = true).image toPerm5 =
      (s5AllPerms.filter (s5MaskPred (fin4Mask S))).toFinset := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨toPerm5_mem_s5AllPerms p, hp⟩
    · rintro ⟨hr, hpr⟩
      have hrm : r ∈ Finset.univ.image toPerm5 :=
        s5AllPerms_toFinset_eq ▸ List.mem_toFinset.mpr hr
      rcases Finset.mem_image.mp hrm with ⟨p, _, rfl⟩
      exact ⟨p, hpr, rfl⟩
  rw [← Finset.card_image_of_injective _ toPerm5_injective, heq_set,
    List.toFinset_card_of_nodup (s5_card_nodup.2.filter _)]
  rfl

/-- `s5GroupEntVec` lies in `GroupCharacterizableRegion 4`. -/
theorem s5GroupEntVec_mem_groupCharacterizable :
    s5GroupEntVec ∈ GroupCharacterizableRegion 4 :=
  ⟨Equiv.Perm (Fin 5), inferInstance, inferInstance, s5Subgroups, rfl⟩

/-- Exact Ingleton value of the `S_5` subgroup witness:
`□(C, D; A, B) = log₂(15 / 16)` ([MaoHassibi2009], `arXiv:0910.1335v1`, §I-B eq. (3), p. 4, and
§IV, p. 8, giving ratio `120 / 128 = 15 / 16`). -/
theorem ingletonExpr_s5GroupEntVec :
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} = Real.logb 2 (15 / 16) := by
  have hcardG : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hval : ∀ (S : Finset (Fin 4)) (k : ℕ), s5InterOrder (fin4Mask S) = k →
      s5GroupEntVec S = Real.logb 2 (120 / (k : ℝ)) := fun S k hk => by
    rw [s5GroupEntVec, groupEntVec_eq_logb_card_div, hcardG, s5_inter_card_eq S, hk]
  have hA := hval {0} 8 (by decide)
  have hB := hval {1} 8 (by decide)
  have hC := hval {2} 20 (by decide)
  have hD := hval {3} 6 (by decide)
  have hAB := hval ({0} ∪ {1}) 1 (by decide)
  have hCA := hval ({2} ∪ {0}) 4 (by decide)
  have hDA := hval ({3} ∪ {0}) 2 (by decide)
  have hCB := hval ({2} ∪ {1}) 4 (by decide)
  have hDB := hval ({3} ∪ {1}) 2 (by decide)
  have hCD := hval ({2} ∪ {3}) 2 (by decide)
  have hCDA := hval ({2} ∪ {3} ∪ {0}) 1 (by decide)
  have hCDB := hval ({2} ∪ {3} ∪ {1}) 1 (by decide)
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [hCA, hDA, hA, hCDA, hCB, hDB, hB, hCDB, hAB, hC, hD, hCD]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  norm_num only
  have hadd : Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 60 =
      Real.logb 2 (30 * 60 * 30 * 60 * 60) := by
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num)]
  have hsub : Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 6 +
      Real.logb 2 20 = Real.logb 2 (120 * 120 * 120 * 6 * 20) := by
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by norm_num)]
  have hlin :
      (Real.logb 2 30 + Real.logb 2 60 - Real.logb 2 15 - Real.logb 2 120) +
      (Real.logb 2 30 + Real.logb 2 60 - Real.logb 2 15 - Real.logb 2 120) +
      (Real.logb 2 15 + Real.logb 2 15 - Real.logb 2 120) -
      (Real.logb 2 6 + Real.logb 2 20 - Real.logb 2 60) =
      (Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 30 + Real.logb 2 60 + Real.logb 2 60) -
      (Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 120 + Real.logb 2 6 + Real.logb 2 20) := by
    ring
  rw [hlin, hadd, hsub, ← Real.logb_div (by norm_num) (by norm_num)]
  congr 1
  norm_num

/-- The `S_5` subgroup-lattice witness strictly violates Ingleton's inequality. -/
theorem s5GroupEntVec_violates_ingleton :
    ingletonExpr s5GroupEntVec {2} {3} {0} {1} < 0 := by
  rw [ingletonExpr_s5GroupEntVec]
  exact Real.logb_neg (by norm_num) (by norm_num) (by norm_num)

/-- The `S_5` subgroup-lattice witness lies outside `SubspaceRankCone 4`. -/
theorem s5GroupEntVec_not_mem_subspaceRankCone :
    s5GroupEntVec ∉ SubspaceRankCone 4 := fun hL =>
  not_lt_of_ge (ingleton_ineq_subspaceRankCone hL {0} {1} {2} {3}) s5GroupEntVec_violates_ingleton

private theorem exists_groupCharacterizable_not_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) :
    ∃ h ∈ GroupCharacterizableRegion n, h ∉ SubspaceRankCone n := by
  let H : Fin n → Subgroup (Equiv.Perm (Fin 5)) := fun i =>
    if h : i.val < 4 then s5Subgroups ⟨i.val, h⟩ else ⊤
  refine ⟨groupEntVec (Equiv.Perm (Fin 5)) H,
    ⟨Equiv.Perm (Fin 5), inferInstance, inferInstance, H, rfl⟩, fun hL => ?_⟩
  have hpull : (fun S : Finset (Fin 4) =>
      groupEntVec (Equiv.Perm (Fin 5)) H (S.image (Fin.castLE hn))) ∈ SubspaceRankCone 4 :=
    subspaceRankCone_pullback_map (Fin.castLE hn) hL
  have heq : (fun S : Finset (Fin 4) =>
      groupEntVec (Equiv.Perm (Fin 5)) H (S.image (Fin.castLE hn))) = s5GroupEntVec := by
    funext S
    unfold groupEntVec s5GroupEntVec
    apply congrArg (fun K : Subgroup (Equiv.Perm (Fin 5)) => Real.logb 2 (K.index : ℝ))
    ext p
    simp only [Subgroup.mem_iInf, Finset.mem_image]
    constructor
    · intro hp i hi
      simpa [H, i.isLt] using hp (Fin.castLE hn i) ⟨i, hi, rfl⟩
    · rintro hp _ ⟨i, hi, rfl⟩
      simpa [H, i.isLt] using hp i hi
  exact s5GroupEntVec_not_mem_subspaceRankCone (heq ▸ hpull)

/-- Strict separation `LinearEntropicRegion n ⊂ GroupCharacterizableRegion n` for all `n ≥ 4`. -/
theorem linearEntropic_ssubset_groupCharacterizable {n : ℕ} (hn : 4 ≤ n) :
    LinearEntropicRegion n ⊂ GroupCharacterizableRegion n :=
  Set.ssubset_iff_subset_ne.mpr ⟨linearEntropic_subset_groupCharacterizable, fun hEq => by
    obtain ⟨h, hG, hnotL⟩ := exists_groupCharacterizable_not_subspaceRankCone hn
    exact hnotL (linearEntropic_subset_subspaceRankCone (hEq.symm ▸ hG))⟩

/-- Strict separation `SubspaceRankCone n ⊂ AlmostEntropicCone n` for all `n ≥ 4`. -/
theorem subspaceRankCone_ssubset_almostEntropic {n : ℕ} (hn : 4 ≤ n) :
    SubspaceRankCone n ⊂ AlmostEntropicCone n :=
  Set.ssubset_iff_subset_ne.mpr ⟨subspaceRankCone_subset_almostEntropic, fun hEq => by
    obtain ⟨h, hG, hnotL⟩ := exists_groupCharacterizable_not_subspaceRankCone hn
    exact hnotL (hEq.symm ▸ subset_closure (groupCharacterizable_subset_entropic hG))⟩

end S5IngletonViolation

end Cslib.Probability.PMF
