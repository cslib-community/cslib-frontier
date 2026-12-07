/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kinser's Infinite Family of Subspace-Rank Inequalities

This module extends `CslibFrontier/Probability/SubspaceRankEntropy.lean` in namespace
`Cslib.Probability.PMF` with Kinser's infinite family of $n$-subspace rank inequalities $I_n$ for
all $n \ge 4$ and their independence from all inequalities on fewer than $n$ subspaces
([Kinser2011], `arXiv:0905.1519v3`):

1. **Kinser's $n$-subspace inequality $I_n$ over any division ring** ([Kinser2011], Theorem 1,
   eq. (2), p. 2, and §3.1, pp. 4–5):
   - `kinserExpr`: the linear functional $I_n(h)$ on `Finset (Fin n) → ℝ` for all $n \ge 4$,
     recovering Ingleton's inequality at $n = 4$ (`kinserExpr_four_eq_ingleton`).
   - `kinser_ineq_of_subspace_rank`: $0 \le I_n(\mathrm{subspaceRankVec}\, W)$ for every arrangement
     of $n \ge 4$ subspaces of a finite-dimensional vector space over any division ring $F$.
   - `kinser_ineq_subspaceRankCone`: $0 \le I_n(h)$ for all $h \in \mathrm{SubspaceRankCone}\, n$.

2. **Almost-realizable polymatroid $T_n$ and Ingleton cone separation** ([Kinser2011], §3.2,
   Proposition 3, pp. 5–6):
   - `IngletonCone n`: the cone of Shannon polymatroids on `Fin n` satisfying Ingleton's inequality
     on every four subsets `A, B, C, D : Finset (Fin n)`, with
     `subspaceRankCone_subset_ingletonCone`.
   - `kinserWitness n` ($T_n$): Kinser's polymatroid satisfying `kinserWitness_isPolymatroid`,
     `kinserExpr_kinserWitness` ($I_n(T_n) = -1$), and `kinserWitness_not_mem_subspaceRankCone`.
   - `ingleton_ineq_kinserWitness` and `subspaceRankCone_ssubset_ingletonCone`: for every $n \ge 5$,
     $T_n \in \mathrm{IngletonCone}\, n \setminus \mathrm{SubspaceRankCone}\, n$, proving strict
     inclusion $L_n \subsetneq \mathrm{IngletonCone}\, n$.

3. **Independence from all inequalities on fewer than $n$ subspaces** ([Kinser2011], §3.2,
   Proposition 3, pp. 5–6):
   - `kinserExpr_not_pullback_of_lt`: for every $n \ge 5$ and $k < n$, $I_n$ does not equal the
     pullback along any union-preserving map
     $f : \mathrm{Fin}\, k \to \mathrm{Finset}\,(\mathrm{Fin}\,n)$ of any linear inequality valid
     on `SubspaceRankCone k`, proved via Kinser's explicit subspace realization of the pullback of
     $T_n$ over $\mathbb{F}_2$.

## References

- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`, Theorem 1 eq. (2) p. 2, §3.1 pp. 4–5, and §3.2
  Proposition 3 pp. 5–6).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-! ### Section 1: Kinser's $n$-Subspace Inequality $I_n$ ($n \ge 4$) -/

section KinserValidity

/-- **Kinser's $n$-subspace inequality expression** ([Kinser2011], `arXiv:0905.1519v3`, Theorem 1,
eq. (2), p. 2, written as `RHS - LHS ≥ 0` on 0-indexed `Fin n` for `n ≥ 4`):
`h{0,2} + h{0,n-1} + h{1,2} + ∑_{j=0}^{n-4} (h{1,j+3} + h{j+2,j+3})`
`- (h{0,1} + h{0,2,n-1} + h{2} + ∑_{j=0}^{n-4} (h{j+3} + h{1,j+2,j+3}))`. -/
@[expose] def kinserExpr {n : ℕ} (hn : 4 ≤ n) (h : Finset (Fin n) → ℝ) : ℝ :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let rhs :=
    h {i0, i2} + h {i0, iLast} + h {i1, i2} +
      ∑ j : Fin (n - 3),
        (h {i1, ⟨j.val + 3, by omega⟩} + h {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})
  let lhs :=
    h {i0, i1} + h {i0, i2, iLast} + h {i2} +
      ∑ j : Fin (n - 3),
        (h {⟨j.val + 3, by omega⟩} + h {i1, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})
  rhs - lhs

/-- At `n = 4`, `kinserExpr` coincides with `ingletonExpr h {2} {3} {0} {1}` ([Kinser2011],
`arXiv:0905.1519v3`, §1.2, eqs. (1)–(2), p. 2). -/
theorem kinserExpr_four_eq_ingleton (h : Finset (Fin 4) → ℝ) :
    kinserExpr (le_refl 4) h = ingletonExpr h {2} {3} {0} {1} := by
  dsimp only [kinserExpr, ingletonExpr, vecCondMutualInfo, vecMutualInfo]
  simp only [Nat.reduceSub, Fin.sum_univ_one, Fin.val_zero, Nat.zero_add]
  have e023 : ({2} ∪ {3} ∪ {0} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have e123 : ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = {1, 2, 3} := by decide
  have e02 : ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} := by decide
  have e03 : ({3} ∪ {0} : Finset (Fin 4)) = {0, 3} := by decide
  have e12 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by decide
  have e13 : ({3} ∪ {1} : Finset (Fin 4)) = {1, 3} := by decide
  have e23 : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  have e01 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
  rw [e023, e123, e02, e03, e12, e13, e23, e01]
  change h {0, 2} + h {0, 3} + h {1, 2} + (h {1, 3} + h {2, 3}) -
      (h {0, 1} + h {0, 2, 3} + h {2} + (h {3} + h {1, 2, 3})) = _
  ring

private theorem finrank_le_of_le_inf {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {U A B : Submodule F V} (hU : U ≤ A ⊓ B) :
    Module.finrank F ↥U + Module.finrank F ↥(A ⊔ B) ≤
      Module.finrank F ↥A + Module.finrank F ↥B := by
  have h1 := Submodule.finrank_mono hU
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private theorem kinser_chain_step {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {V₁ A B C : Submodule F V} (hAV₁ : A ≤ V₁) (hAB : A ≤ B) :
    Module.finrank F ↥A + Module.finrank F ↥C + Module.finrank F ↥(V₁ ⊔ B ⊔ C) ≤
      Module.finrank F ↥(A ⊓ C) + Module.finrank F ↥(V₁ ⊔ C) + Module.finrank F ↥(B ⊔ C) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A C
  have hle : A ⊔ C ≤ (V₁ ⊔ C) ⊓ (B ⊔ C) :=
    le_inf (sup_le_sup_right hAV₁ C) (sup_le_sup_right hAB C)
  have h2 := finrank_le_of_le_inf hle
  have hsup : (V₁ ⊔ C) ⊔ (B ⊔ C) = V₁ ⊔ B ⊔ C := by ac_nf
  rw [hsup] at h2
  omega

private def kinserChain {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) : ℕ → Submodule F V
  | 0 => W ⟨1, by omega⟩
  | k + 1 =>
      if h : k + 2 < n then kinserChain hn W k ⊓ W ⟨k + 2, h⟩
      else kinserChain hn W k

private theorem kinserChain_le_one {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) (k : ℕ) :
    kinserChain hn W k ≤ W ⟨1, by omega⟩ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      unfold kinserChain
      split_ifs
      · exact inf_le_left.trans ih
      · exact ih

private theorem kinserChain_le_at {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) {k : ℕ} (hk : k + 2 < n) :
    kinserChain hn W (k + 1) ≤ W ⟨k + 2, hk⟩ := by
  simp only [kinserChain, hk, ↓reduceDIte, inf_le_right]

private theorem kinserChain_tail_eq {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (W : Fin n → Submodule F V) (k : ℕ) (hk : k + 1 < n) :
    kinserChain hn W k = W ⟨1, by omega⟩ ⊓ ⨅ (i : Fin n) (_ : 2 ≤ i.val ∧ i.val < k + 2), W i := by
  induction k with
  | zero =>
      simp only [kinserChain]
      have htop : (⨅ (i : Fin n) (_ : 2 ≤ i.val ∧ i.val < 2), W i) = ⊤ :=
        iInf_eq_top.mpr fun i => iInf_eq_top.mpr fun h => by omega
      rw [htop, inf_top_eq]
  | succ k ih =>
      have hk' : k + 1 < n := by omega
      simp only [kinserChain, hk, ↓reduceDIte]
      rw [ih hk', inf_assoc]
      congr 1
      apply le_antisymm
      · refine le_iInf fun i => le_iInf fun ⟨hi1, hi2⟩ => ?_
        by_cases hlt : i.val < k + 2
        · exact inf_le_left.trans (iInf₂_le i ⟨hi1, hlt⟩)
        · have heq : i = ⟨k + 2, hk⟩ := Fin.ext (by dsimp; omega)
          exact heq ▸ inf_le_right
      · refine le_inf ?_ (iInf₂_le (⟨k + 2, hk⟩ : Fin n) ⟨by dsimp; omega, by dsimp; omega⟩)
        exact le_iInf fun i => le_iInf fun ⟨hi1, hi2⟩ => iInf₂_le i ⟨hi1, by omega⟩

private theorem subspaceRankVec_singleton {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (a : Fin n) :
    subspaceRankVec W {a} = (Module.finrank F ↥(W a) : ℝ) := by
  unfold subspaceRankVec
  have h : (⨆ i ∈ ({a} : Finset (Fin n)), W i) = W a := by simp
  rw [h]

private theorem subspaceRankVec_pair {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (a b : Fin n) :
    subspaceRankVec W {a, b} = (Module.finrank F ↥(W a ⊔ W b) : ℝ) := by
  unfold subspaceRankVec
  have h : (⨆ i ∈ ({a, b} : Finset (Fin n)), W i) = W a ⊔ W b := by
    rw [Finset.iSup_insert, Finset.iSup_singleton]
  rw [h]

private theorem subspaceRankVec_triple {n : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (W : Fin n → Submodule F V) (a b c : Fin n) :
    subspaceRankVec W {a, b, c} = (Module.finrank F ↥(W a ⊔ W b ⊔ W c) : ℝ) := by
  unfold subspaceRankVec
  have h : (⨆ i ∈ ({a, b, c} : Finset (Fin n)), W i) = W a ⊔ W b ⊔ W c := by
    rw [Finset.iSup_insert, Finset.iSup_insert, Finset.iSup_singleton, sup_assoc]
  rw [h]

private theorem kinser_sum_telescope {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    (Module.finrank F ↥(kinserChain hn W 1) : ℝ) -
      (Module.finrank F ↥(kinserChain hn W (n - 2)) : ℝ) ≤
      ∑ j : Fin (n - 3),
        ((Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) +
          (Module.finrank F ↥(W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 2, by omega⟩ ⊔
            W ⟨j.val + 3, by omega⟩) : ℝ)) := by
  have hstep : ∀ j : Fin (n - 3),
      (Module.finrank F ↥(kinserChain hn W (j.val + 1)) : ℝ) -
        (Module.finrank F ↥(kinserChain hn W (j.val + 2)) : ℝ) ≤
        (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) +
          (Module.finrank F ↥(W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 2, by omega⟩ ⊔
            W ⟨j.val + 3, by omega⟩) : ℝ) := fun j => by
    have hj : j.val + 3 < n := by omega
    have hnat := kinser_chain_step (kinserChain_le_one hn W (j.val + 1))
      (kinserChain_le_at hn W (k := j.val) (by omega)) (C := W ⟨j.val + 3, hj⟩)
    have hnext : kinserChain hn W (j.val + 1) ⊓ W ⟨j.val + 3, hj⟩ =
        kinserChain hn W (j.val + 2) := by
      simp only [kinserChain, hj, ↓reduceDIte]
    rw [hnext] at hnat
    have hR : (Module.finrank F ↥(kinserChain hn W (j.val + 1)) : ℝ) +
        (Module.finrank F ↥(W ⟨j.val + 3, hj⟩) : ℝ) +
        (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, hj⟩) : ℝ) ≤
        (Module.finrank F ↥(kinserChain hn W (j.val + 2)) : ℝ) +
        (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 3, hj⟩) : ℝ) +
        (Module.finrank F ↥(W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, hj⟩) : ℝ) := by
      simpa only [Nat.cast_add] using Nat.cast_le (α := ℝ).mpr hnat
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  have htel :
      (∑ j : Fin (n - 3),
        ((Module.finrank F ↥(kinserChain hn W (j.val + 1)) : ℝ) -
          (Module.finrank F ↥(kinserChain hn W (j.val + 2)) : ℝ))) =
      (Module.finrank F ↥(kinserChain hn W 1) : ℝ) -
        (Module.finrank F ↥(kinserChain hn W (n - 2)) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Module.finrank F ↥(kinserChain hn W (k + 1)) : ℝ) -
        (Module.finrank F ↥(kinserChain hn W (k + 2)) : ℝ))]
    have h := Finset.sum_range_sub'
      (fun k => (Module.finrank F ↥(kinserChain hn W (k + 1)) : ℝ)) (n - 3)
    have heq : n - 3 + 1 = n - 2 := by omega
    rwa [heq] at h
  linarith

private theorem kinser_base_ineq {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    (Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨1, by omega⟩) : ℝ) +
      (Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨2, by omega⟩ ⊔ W ⟨n - 1, by omega⟩) : ℝ) +
      (Module.finrank F ↥(W ⟨2, by omega⟩) : ℝ) +
      (Module.finrank F ↥(kinserChain hn W (n - 2)) : ℝ) ≤
    (Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨2, by omega⟩) : ℝ) +
      (Module.finrank F ↥(W ⟨0, by omega⟩ ⊔ W ⟨n - 1, by omega⟩) : ℝ) +
      (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨2, by omega⟩) : ℝ) +
      (Module.finrank F ↥(kinserChain hn W 1) : ℝ) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let M : Submodule F V := ⨅ (i : Fin n) (_ : 2 ≤ i.val ∧ i.val < n), W i
  have hM_le2 : M ≤ W i2 := iInf₂_le i2 ⟨by dsimp [i2]; omega, by dsimp [i2]; omega⟩
  have hM_leLast : M ≤ W iLast :=
    iInf₂_le iLast ⟨by dsimp [iLast]; omega, by dsimp [iLast]; omega⟩
  have hsubmod : Module.finrank F ↥M + Module.finrank F ↥(M ⊔ W i0 ⊔ W i1) ≤
      Module.finrank F ↥(M ⊔ W i0) + Module.finrank F ↥(M ⊔ W i1) := by
    have h := finrank_le_of_le_inf
      (le_inf (le_sup_left : M ≤ M ⊔ W i0) (le_sup_left : M ≤ M ⊔ W i1))
    have hsup : (M ⊔ W i0) ⊔ (M ⊔ W i1) = M ⊔ W i0 ⊔ W i1 := by ac_nf
    rwa [hsup] at h
  have hMV1 : Module.finrank F ↥(M ⊔ W i1) + Module.finrank F ↥(W i1 ⊓ M) =
      Module.finrank F ↥M + Module.finrank F ↥(W i1) := by
    rw [inf_comm]; exact Submodule.finrank_sup_add_finrank_inf_eq M (W i1)
  have h01_le : Module.finrank F ↥(W i0 ⊔ W i1) ≤ Module.finrank F ↥(M ⊔ W i0 ⊔ W i1) :=
    Submodule.finrank_mono (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have hM0_ub : Module.finrank F ↥(M ⊔ W i0) + Module.finrank F ↥(W i0 ⊔ W i2 ⊔ W iLast) ≤
      Module.finrank F ↥(W i0 ⊔ W i2) + Module.finrank F ↥(W i0 ⊔ W iLast) := by
    have hle : M ⊔ W i0 ≤ (W i0 ⊔ W i2) ⊓ (W i0 ⊔ W iLast) :=
      le_inf (sup_le (hM_le2.trans le_sup_right) le_sup_left)
        (sup_le (hM_leLast.trans le_sup_right) le_sup_left)
    have h := finrank_le_of_le_inf hle
    have hsup : (W i0 ⊔ W i2) ⊔ (W i0 ⊔ W iLast) = W i0 ⊔ W i2 ⊔ W iLast := by ac_nf
    rwa [hsup] at h
  have hstep0 : Module.finrank F ↥(W i1 ⊔ W i2) + Module.finrank F ↥(kinserChain hn W 1) =
      Module.finrank F ↥(W i1) + Module.finrank F ↥(W i2) := by
    have hc1 : kinserChain hn W 1 = W i1 ⊓ W i2 := by
      simp only [kinserChain, show 0 + 2 < n by omega, ↓reduceDIte]; rfl
    rw [hc1]; exact Submodule.finrank_sup_add_finrank_inf_eq (W i1) (W i2)
  have htail : kinserChain hn W (n - 2) = W i1 ⊓ M := by
    have h := kinserChain_tail_eq hn W (n - 2) (by omega)
    have heq : n - 2 + 2 = n := by omega
    rwa [heq] at h
  rw [htail]
  exact_mod_cast (by omega :
    Module.finrank F ↥(W i0 ⊔ W i1) + Module.finrank F ↥(W i0 ⊔ W i2 ⊔ W iLast) +
      Module.finrank F ↥(W i2) + Module.finrank F ↥(W i1 ⊓ M) ≤
    Module.finrank F ↥(W i0 ⊔ W i2) + Module.finrank F ↥(W i0 ⊔ W iLast) +
      Module.finrank F ↥(W i1 ⊔ W i2) + Module.finrank F ↥(kinserChain hn W 1))

/-- **Kinser's $n$-subspace inequality over any division ring** ([Kinser2011], `arXiv:0905.1519v3`,
Theorem 1, eq. (2), p. 2, and §3.1, pp. 4–5): every `subspaceRankVec W` for `n ≥ 4` subspaces of a
finite-dimensional vector space over any division ring `F` satisfies `0 ≤ kinserExpr hn`. -/
theorem kinser_ineq_of_subspace_rank {n : ℕ} (hn : 4 ≤ n) {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (W : Fin n → Submodule F V) :
    0 ≤ kinserExpr hn (subspaceRankVec W) := by
  have hbaseR := kinser_base_ineq hn W
  have htel := kinser_sum_telescope hn W
  unfold kinserExpr
  simp only [subspaceRankVec_pair, subspaceRankVec_triple, subspaceRankVec_singleton]
  have hsum_sub :
      (∑ j : Fin (n - 3),
        ((Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) +
          (Module.finrank F ↥(W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ))) -
      (∑ j : Fin (n - 3),
        ((Module.finrank F ↥(W ⟨j.val + 3, by omega⟩) : ℝ) +
          (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 2, by omega⟩ ⊔
            W ⟨j.val + 3, by omega⟩) : ℝ))) =
      ∑ j : Fin (n - 3),
        ((Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) +
          (Module.finrank F ↥(W ⟨j.val + 2, by omega⟩ ⊔ W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨j.val + 3, by omega⟩) : ℝ) -
          (Module.finrank F ↥(W ⟨1, by omega⟩ ⊔ W ⟨j.val + 2, by omega⟩ ⊔
            W ⟨j.val + 3, by omega⟩) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Every vector in `SubspaceRankCone n` (`L_n`) satisfies Kinser's $n$-subspace inequality
`0 ≤ kinserExpr hn h` for all `n ≥ 4`. -/
theorem kinser_ineq_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) {h : Finset (Fin n) → ℝ}
    (hh : h ∈ SubspaceRankCone n) : 0 ≤ kinserExpr hn h := by
  induction hh with
  | zero =>
      unfold kinserExpr
      simp
  | of_subspace hsub =>
      rcases hsub with ⟨F, _, _, m, W, rfl⟩
      exact kinser_ineq_of_subspace_rank hn W
  | @smul c h' hc _ ih =>
      have hsc : kinserExpr hn (c • h') = c * kinserExpr hn h' := by
        unfold kinserExpr
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_add]
        ring
      rw [hsc]
      exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      have had : kinserExpr hn (h₁ + h₂) = kinserExpr hn h₁ + kinserExpr hn h₂ := by
        unfold kinserExpr
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      rw [had]
      linarith

end KinserValidity

/-! ### Section 2: `IngletonCone`, Kinser's Polymatroid $T_n$, and Ingleton Separation -/

section KinserPolymatroid

/-- The `n`-variable Ingleton cone: all Shannon polymatroids on `Fin n` satisfying Ingleton's
inequality on every four subsets `A, B, C, D : Finset (Fin n)`. -/
@[expose] def IngletonCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {h | IsPolymatroid h ∧ ∀ A B C D : Finset (Fin n), 0 ≤ ingletonExpr h C D A B}

/-- Every vector in `SubspaceRankCone n` lies in `IngletonCone n`. -/
theorem subspaceRankCone_subset_ingletonCone (n : ℕ) :
    SubspaceRankCone n ⊆ IngletonCone n := by
  intro h hh
  refine ⟨?_, fun A B C D => ingleton_ineq_subspaceRankCone hh A B C D⟩
  have hpm : ∀ {g : Finset (Fin n) → ℝ}, IsSubspaceRankCone n g → IsPolymatroid g := by
    intro g hg
    induction hg with
    | zero => exact ⟨rfl, fun _ => le_rfl, fun _ _ => by simp⟩
    | of_subspace hsub =>
        rcases hsub with ⟨F, _, _, m, W, rfl⟩
        exact subspaceRankVec_isPolymatroid W
    | @smul c g' hc _ ih =>
        exact
          { empty_eq := by simp [ih.empty_eq]
            mono := fun hST => mul_le_mul_of_nonneg_left (ih.mono hST) hc
            submod := fun S T => by
              simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
              exact mul_le_mul_of_nonneg_left (ih.submod S T) hc }
    | @add g₁ g₂ _ _ ih₁ ih₂ =>
        exact
          { empty_eq := by simp [ih₁.empty_eq, ih₂.empty_eq]
            mono := fun hST => add_le_add (ih₁.mono hST) (ih₂.mono hST)
            submod := fun S T => by
              have h1 := ih₁.submod S T
              have h2 := ih₂.submod S T
              simp only [Pi.add_apply]
              linarith }
  exact hpm hh

/-- Edge predicate for the special pairs where Kinser's polymatroid `T_n` takes value `n - 1`
([Kinser2011], `arXiv:0905.1519v3`, §3.2, Proposition 3, p. 5, on 0-indexed `Fin n`):
pairs `{1, i}` (`i ≥ 2`), `{i - 1, i}` (`i ≥ 3`), `{0, 2}`, and `{0, n - 1}`. -/
@[expose] def kinserSpecialPair {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∃ a b : Fin n, a.val < b.val ∧ S = {a, b} ∧
    ((a.val = 1 ∧ 2 ≤ b.val) ∨
     (2 ≤ a.val ∧ b.val = a.val + 1) ∨
     (a.val = 0 ∧ b.val = 2) ∨
     (a.val = 0 ∧ b.val = n - 1))

open Classical in
/-- Kinser's almost-realizable polymatroid `T_n : Finset (Fin n) → ℝ` ([Kinser2011],
`arXiv:0905.1519v3`, §3.2, Proposition 3, p. 5):
- `T_n(∅) = 0`,
- `T_n({1}) = 2`, `T_n({i}) = n - 2` for `i ≠ 1`,
- `T_n(S) = n - 1` for `kinserSpecialPair S`,
- `T_n(S) = n` otherwise. -/
@[expose] noncomputable def kinserWitness (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then 0
  else if ∃ h : 1 < n, S = {⟨1, h⟩} then 2
  else if S.card = 1 then (n - 2 : ℕ)
  else if kinserSpecialPair S then (n - 1 : ℕ)
  else (n : ℕ)

private lemma kinserWitness_empty (n : ℕ) : kinserWitness n ∅ = 0 := by
  simp [kinserWitness]

private lemma kinserWitness_singleton_one {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n {⟨1, by omega⟩} = 2 := by
  have hne : ({⟨1, by omega⟩} : Finset (Fin n)) ≠ ∅ := (Finset.singleton_nonempty _).ne_empty
  have hlt : 1 < n := by omega
  simp only [kinserWitness, hne, hlt, exists_const, ↓reduceIte]

private lemma kinserWitness_singleton_ne_one {n : ℕ} {a : Fin n} (ha : a.val ≠ 1) :
    kinserWitness n {a} = (n - 2 : ℕ) := by
  have hne : ({a} : Finset (Fin n)) ≠ ∅ := (Finset.singleton_nonempty _).ne_empty
  have hnot1 : ¬ ∃ h : 1 < n, ({a} : Finset (Fin n)) = {⟨1, h⟩} := by
    rintro ⟨h, heq⟩
    exact ha (congrArg Fin.val (Finset.singleton_injective heq))
  have hc : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
  simp only [kinserWitness, hne, hnot1, hc, ↓reduceIte]

private lemma kinserWitness_specialPair {n : ℕ} {S : Finset (Fin n)}
    (hsp : kinserSpecialPair S) : kinserWitness n S = (n - 1 : ℕ) := by
  rcases hsp with ⟨a, b, hab, rfl, hcond⟩
  have hne : ({a, b} : Finset (Fin n)) ≠ ∅ := by simp
  have hcard : ({a, b} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (fun heq => by omega)
  have hnot1 : ¬ ∃ h : 1 < n, ({a, b} : Finset (Fin n)) = {⟨1, h⟩} := by
    rintro ⟨h, heq⟩
    have := congrArg Finset.card heq
    simp [hcard] at this
  have hsp' : kinserSpecialPair ({a, b} : Finset (Fin n)) := ⟨a, b, hab, rfl, hcond⟩
  simp [kinserWitness, hne, hnot1, hcard, hsp']

private lemma kinserWitness_other {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ ∅) (hc : S.card ≠ 1)
    (hsp : ¬ kinserSpecialPair S) : kinserWitness n S = (n : ℕ) := by
  have hnot1 : ¬ ∃ h : 1 < n, S = {⟨1, h⟩} := by
    rintro ⟨h, rfl⟩
    exact hc (Finset.card_singleton _)
  simp [kinserWitness, hS, hnot1, hc, hsp]

private lemma pair_mem_zero_one {n : ℕ} (hn : 4 ≤ n) {a b : Fin n}
    (heq : ({a, b} : Finset (Fin n)) = {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) ∧ (b = ⟨0, by omega⟩ ∨ b = ⟨1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · have : a ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_self a {b}
    simpa using this
  · have : b ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa using this

private lemma kinserWitness_pair_zero_one {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n {⟨0, by omega⟩, ⟨1, by omega⟩} = (n : ℝ) := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine kinserWitness_other (by simp) (by rw [Finset.card_pair hne]; omega) ?_
  rintro ⟨a, b, hab, heq, hcond⟩
  obtain ⟨ha, hb⟩ := pair_mem_zero_one hn heq.symm
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab hcond <;>
    simp at hab hcond
  omega

private lemma kinserWitness_le_n {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) :
    kinserWitness n S ≤ (n : ℝ) := by
  unfold kinserWitness
  split_ifs <;> [exact Nat.cast_nonneg n; exact_mod_cast (by omega : 2 ≤ n);
    exact_mod_cast (by omega : n - 2 ≤ n); exact_mod_cast (by omega : n - 1 ≤ n); exact le_rfl]

private lemma kinserWitness_ge_n_sub_two {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hS : S ≠ ∅) (hnot1 : ¬ ∃ h : 1 < n, S = {⟨1, h⟩}) :
    ((n - 2 : ℕ) : ℝ) ≤ kinserWitness n S := by
  unfold kinserWitness
  simp only [hS, ↓reduceIte, hnot1]
  split_ifs <;> [exact le_rfl; exact_mod_cast (by omega : n - 2 ≤ n - 1);
    exact_mod_cast (by omega : n - 2 ≤ n)]

private lemma kinserWitness_ge_n_sub_one {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hcard : 2 ≤ S.card) : ((n - 1 : ℕ) : ℝ) ≤ kinserWitness n S := by
  have hS : S ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
  have hnot1 : ¬ ∃ h : 1 < n, S = {⟨1, h⟩} := by
    rintro ⟨h, rfl⟩; simp at hcard
  have hc1 : S.card ≠ 1 := by omega
  unfold kinserWitness
  simp only [hS, ↓reduceIte, hnot1, hc1]
  split_ifs <;> [exact le_rfl; exact_mod_cast (by omega : n - 1 ≤ n)]

private lemma kinserWitness_eq_n_of_card_ge_three {n : ℕ} {S : Finset (Fin n)}
    (hcard : 3 ≤ S.card) : kinserWitness n S = (n : ℝ) := by
  refine kinserWitness_other (Finset.card_pos.mp (by omega)).ne_empty (by omega) ?_
  rintro ⟨a, b, _, rfl, _⟩
  have := Finset.card_le_two (a := a) (b := b)
  omega

private lemma kinserWitness_ge_two {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    (2 : ℝ) ≤ kinserWitness n S := by
  by_cases h1 : ∃ h : 1 < n, S = {⟨1, h⟩}
  · rcases h1 with ⟨h, rfl⟩; rw [kinserWitness_singleton_one hn]
  · have := kinserWitness_ge_n_sub_two hn hS h1
    have h2 : (2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 2)
    linarith

private lemma kinserWitness_submod_disjoint {n : ℕ} (hn : 4 ≤ n) {S T : Finset (Fin n)}
    (hSne : S ≠ ∅) (hTne : T ≠ ∅) (hI : S ∩ T = ∅) :
    kinserWitness n (S ∪ T) + kinserWitness n (S ∩ T) ≤
      kinserWitness n S + kinserWitness n T := by
  rw [hI, kinserWitness_empty, add_zero]
  have hUle := kinserWitness_le_n hn (S ∪ T)
  have hS2 := kinserWitness_ge_two hn hSne
  have hT2 := kinserWitness_ge_two hn hTne
  by_cases hS1 : ∃ h : 1 < n, S = {⟨1, h⟩}
  · have hTnot1 : ¬ ∃ h : 1 < n, T = {⟨1, h⟩} := by
      rintro ⟨h', rfl⟩
      rcases hS1 with ⟨h, rfl⟩
      have hmem : (⟨1, h⟩ : Fin n) ∈ ({⟨1, h⟩} : Finset (Fin n)) ∩ {⟨1, h'⟩} := by simp
      rw [hI] at hmem; simp at hmem
    have hTg := kinserWitness_ge_n_sub_two hn hTne hTnot1
    have hn2 : (2 : ℝ) + ((n - 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : 2 + (n - 2) = n)
    linarith
  · have hSg := kinserWitness_ge_n_sub_two hn hSne hS1
    have hn2 : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by
      exact_mod_cast (by omega : (n - 2) + 2 = n)
    linarith

private lemma kinserWitness_submod_nonempty_inter {n : ℕ} (hn : 4 ≤ n) {S T : Finset (Fin n)}
    (hST : ¬ S ⊆ T) (hTS : ¬ T ⊆ S) (hInon : (S ∩ T).Nonempty) :
    kinserWitness n (S ∪ T) + kinserWitness n (S ∩ T) ≤
      kinserWitness n S + kinserWitness n T := by
  have hcard2 : ∀ {A B : Finset (Fin n)}, (A ∩ B).Nonempty → ¬ A ⊆ B → 2 ≤ A.card := by
    intro A B ⟨x, hx⟩ hAB
    obtain ⟨y, hyA, hyB⟩ := Finset.not_subset.mp hAB
    have hne : x ≠ y := fun h => hyB (h ▸ (Finset.mem_inter.mp hx).2)
    calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ A.card := Finset.card_le_card (Finset.insert_subset (Finset.mem_inter.mp hx).1
          (Finset.singleton_subset_iff.mpr hyA))
  have hSc := hcard2 hInon hST
  have hTc := hcard2 (Finset.inter_comm S T ▸ hInon) hTS
  have hUle := kinserWitness_le_n hn (S ∪ T)
  by_cases hI1 : (S ∩ T).card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hI1
    have hIle : kinserWitness n (S ∩ T) ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [ha]
      by_cases h1 : a.val = 1
      · rw [show a = ⟨1, by omega⟩ from Fin.ext h1, kinserWitness_singleton_one hn]
        exact_mod_cast (by omega : 2 ≤ n - 2)
      · rw [kinserWitness_singleton_ne_one h1]
    have hnar : (n : ℝ) + ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + (n - 2) = (n - 1) + (n - 1))
    linarith [kinserWitness_ge_n_sub_one hn hSc, kinserWitness_ge_n_sub_one hn hTc]
  · have hIc : 2 ≤ (S ∩ T).card := by
      have := Finset.one_le_card.mpr hInon; omega
    have hSc3 : 3 ≤ S.card := by
      have hlt : (S ∩ T).card < S.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun h => hST (h ▸ Finset.inter_subset_right)⟩)
      omega
    have hTc3 : 3 ≤ T.card := by
      have hlt : (S ∩ T).card < T.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_right, fun h => hTS (h ▸ Finset.inter_subset_left)⟩)
      omega
    rw [kinserWitness_eq_n_of_card_ge_three hSc3, kinserWitness_eq_n_of_card_ge_three hTc3]
    linarith [kinserWitness_le_n hn (S ∩ T)]

/-- `kinserWitness n` is a Shannon polymatroid for every `n ≥ 4` ([Kinser2011],
`arXiv:0905.1519v3`, §3.2, p. 5). -/
theorem kinserWitness_isPolymatroid {n : ℕ} (hn : 4 ≤ n) :
    IsPolymatroid (kinserWitness n) where
  empty_eq := kinserWitness_empty n
  mono {S T} hST := by
    by_cases hS : S = ∅
    · subst hS
      rw [kinserWitness_empty]
      unfold kinserWitness
      split_ifs <;> positivity
    · by_cases hEq : S = T
      · rw [hEq]
      · have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS)
        have hlt : S.card < T.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hEq⟩)
        by_cases hT3 : 3 ≤ T.card
        · rw [kinserWitness_eq_n_of_card_ge_three hT3]; exact kinserWitness_le_n hn S
        · have hS1 : S.card = 1 := by omega
          have hTge := kinserWitness_ge_n_sub_one hn (by omega : 2 ≤ T.card)
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS1
          by_cases ha : a.val = 1
          · rw [show a = ⟨1, by omega⟩ from Fin.ext ha, kinserWitness_singleton_one hn]
            have : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
            linarith
          · rw [kinserWitness_singleton_ne_one ha]
            have : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n - 2 ≤ n - 1)
            linarith
  submod S T := by
    by_cases hST : S ⊆ T
    · rw [Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST]; linarith
    · by_cases hTS : T ⊆ S
      · rw [Finset.union_eq_left.mpr hTS, Finset.inter_eq_right.mpr hTS]
      · have hSne : S ≠ ∅ := fun h => hST (h ▸ Finset.empty_subset T)
        have hTne : T ≠ ∅ := fun h => hTS (h ▸ Finset.empty_subset S)
        by_cases hI : S ∩ T = ∅
        · exact kinserWitness_submod_disjoint hn hSne hTne hI
        · exact kinserWitness_submod_nonempty_inter hn hST hTS
            (Finset.ne_empty_iff_nonempty.mp hI)

/-- Kinser's polymatroid `T_n` violates `kinserExpr hn` by exact `-1` for every `n ≥ 4`
([Kinser2011], `arXiv:0905.1519v3`, §3.2, p. 5). -/
theorem kinserExpr_kinserWitness {n : ℕ} (hn : 4 ≤ n) :
    kinserExpr hn (kinserWitness n) = -1 := by
  unfold kinserExpr
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have h02 : kinserWitness n {i0, i2} = (n - 1 : ℕ) :=
    kinserWitness_specialPair ⟨i0, i2, show (0 : ℕ) < 2 by omega, rfl,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have h0L : kinserWitness n {i0, iLast} = (n - 1 : ℕ) :=
    kinserWitness_specialPair ⟨i0, iLast, show (0 : ℕ) < n - 1 by omega, rfl,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have h12 : kinserWitness n {i1, i2} = (n - 1 : ℕ) :=
    kinserWitness_specialPair ⟨i1, i2, show (1 : ℕ) < 2 by omega, rfl, Or.inl ⟨rfl, le_rfl⟩⟩
  have h01 : kinserWitness n {i0, i1} = (n : ℕ) := kinserWitness_pair_zero_one hn
  have h02L : kinserWitness n {i0, i2, iLast} = (n : ℕ) := by
    apply kinserWitness_eq_n_of_card_ge_three
    have h1 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have h2 : i0 ≠ iLast := fun h => by have := congrArg Fin.val h; dsimp [i0, iLast] at this; omega
    have h3 : i2 ≠ iLast := fun h => by have := congrArg Fin.val h; dsimp [i2, iLast] at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  have h2s : kinserWitness n {i2} = (n - 2 : ℕ) :=
    kinserWitness_singleton_ne_one (by dsimp [i2]; omega)
  have hsum_rhs : ∀ j : Fin (n - 3),
      kinserWitness n {i1, ⟨j.val + 3, by omega⟩} +
        kinserWitness n {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩} =
      ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) := fun j => by
    rw [kinserWitness_specialPair ⟨i1, ⟨j.val + 3, by omega⟩, show 1 < j.val + 3 by omega, rfl,
        Or.inl ⟨rfl, by dsimp; omega⟩⟩,
      kinserWitness_specialPair ⟨⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩,
        show j.val + 2 < j.val + 3 by omega, rfl, Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩)⟩]
  have hsum_lhs : ∀ j : Fin (n - 3),
      kinserWitness n {⟨j.val + 3, by omega⟩} +
        kinserWitness n {i1, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩} =
      ((n - 2 : ℕ) : ℝ) + (n : ℝ) := fun j => by
    rw [kinserWitness_singleton_ne_one (show j.val + 3 ≠ 1 by omega),
      kinserWitness_eq_n_of_card_ge_three]
    have h1 : i1 ≠ ⟨j.val + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [i1] at this; omega
    have h2 : i1 ≠ ⟨j.val + 3, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [i1] at this; omega
    have h3 : (⟨j.val + 2, by omega⟩ : Fin n) ≠ ⟨j.val + 3, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  change kinserWitness n {i0, i2} + kinserWitness n {i0, iLast} + kinserWitness n {i1, i2} +
      (∑ j : Fin (n - 3), (kinserWitness n {i1, ⟨j.val + 3, by omega⟩} +
        kinserWitness n {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})) -
      (kinserWitness n {i0, i1} + kinserWitness n {i0, i2, iLast} + kinserWitness n {i2} +
        ∑ j : Fin (n - 3), (kinserWitness n {⟨j.val + 3, by omega⟩} +
          kinserWitness n {i1, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})) = -1
  rw [h02, h0L, h12, h01, h02L, h2s, Finset.sum_congr rfl fun j _ => hsum_rhs j,
    Finset.sum_congr rfl fun j _ => hsum_lhs j]
  have heq_step : ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + (n : ℝ) := by
    exact_mod_cast (by omega : (n - 1) + (n - 1) = (n - 2) + n)
  simp only [heq_step]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [h1, h2]; ring

/-- Kinser's polymatroid `T_n` does not lie in `SubspaceRankCone n` for any `n ≥ 4`. -/
theorem kinserWitness_not_mem_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n ∉ SubspaceRankCone n := fun hh => by
  have h1 := kinser_ineq_subspaceRankCone hn hh
  rw [kinserExpr_kinserWitness hn] at h1
  linarith

/-! #### Ingleton validity for `kinserWitness n` (`n ≥ 5`) via triangle-freeness of $C_{n-1}$ -/

private noncomputable def kinserDeficit (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  (n : ℝ) - kinserWitness n S

private lemma kinserDeficit_nonneg {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n)) :
    0 ≤ kinserDeficit n S := by
  unfold kinserDeficit; linarith [kinserWitness_le_n hn S]

private lemma kinserDeficit_anti {n : ℕ} (hn : 4 ≤ n) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    kinserDeficit n T ≤ kinserDeficit n S := by
  unfold kinserDeficit; linarith [(kinserWitness_isPolymatroid hn).mono hST]

private lemma kinserDeficit_le_one_of_card_ge_two {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hcard : 2 ≤ S.card) : kinserDeficit n S ≤ 1 := by
  unfold kinserDeficit
  have h1 := kinserWitness_ge_n_sub_one hn hcard
  have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  linarith

private lemma kinserDeficit_eq_zero_of_card_ge_three {n : ℕ} {S : Finset (Fin n)}
    (hcard : 3 ≤ S.card) : kinserDeficit n S = 0 := by
  unfold kinserDeficit; rw [kinserWitness_eq_n_of_card_ge_three hcard]; ring

private lemma kinserDeficit_ge_two_of_singleton {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hc : S.card = 1) : 2 ≤ kinserDeficit n S := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
  unfold kinserDeficit
  by_cases ha : a.val = 1
  · rw [show a = ⟨1, by omega⟩ from Fin.ext ha, kinserWitness_singleton_one hn]
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  · rw [kinserWitness_singleton_ne_one ha, Nat.cast_sub (by omega)]
    norm_num

private lemma ingletonExpr_swap_AB {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    ingletonExpr h C D B A = ingletonExpr h C D A B := by
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [Finset.union_comm B A]; ring

private lemma ingletonExpr_swap_CD {n : ℕ} (h : Finset (Fin n) → ℝ) (A B C D : Finset (Fin n)) :
    ingletonExpr h D C A B = ingletonExpr h C D A B := by
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [Finset.union_comm D C]; ring

private lemma ingletonExpr_eq_deficit {n : ℕ} (A B C D : Finset (Fin n)) :
    ingletonExpr (kinserWitness n) C D A B =
      kinserDeficit n (C ∪ D ∪ A) + kinserDeficit n (C ∪ D ∪ B) + kinserDeficit n (A ∪ B) +
        kinserDeficit n C + kinserDeficit n D -
      (kinserDeficit n (C ∪ A) + kinserDeficit n (D ∪ A) + kinserDeficit n (C ∪ B) +
        kinserDeficit n (D ∪ B) + kinserDeficit n (C ∪ D)) := by
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo kinserDeficit
  ring

private lemma kinserSpecialPair_no_triangle {n : ℕ} (hn : 5 ≤ n) {x y z : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hz : z.val ≠ 1)
    (hxy : kinserSpecialPair ({x, y} : Finset (Fin n)))
    (hyz : kinserSpecialPair ({y, z} : Finset (Fin n)))
    (hxz : kinserSpecialPair ({x, z} : Finset (Fin n))) : False := by
  have hpair : ∀ {u v : Fin n}, u.val ≠ 1 → v.val ≠ 1 →
      kinserSpecialPair ({u, v} : Finset (Fin n)) →
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = 2) ∨ (v.val = 0 ∧ u.val = 2) ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
    intro u v hu hv ⟨a, b, hab, heq, hcond⟩
    have huv : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      have hu' : u = a ∨ u = b := by
        have : u ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u {v}
        simpa using this
      have hv' : v = a ∨ v = b := by
        have : v ∈ ({a, b} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simpa using this
      have hne : u ≠ v := by
        intro h; subst h
        have := congrArg Finset.card heq
        simp [Finset.card_pair (show a ≠ b from fun h' => by omega)] at this
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;>
        [exact (hne rfl).elim; exact Or.inl ⟨rfl, rfl⟩;
         exact Or.inr ⟨rfl, rfl⟩; exact (hne rfl).elim]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have c1 := hpair hx hy hxy
  have c2 := hpair hy hz hyz
  have c3 := hpair hx hz hxz
  omega

private lemma ingletonExpr_nonneg_of_empty {n : ℕ} {h : Finset (Fin n) → ℝ} (hpm : IsPolymatroid h)
    {A B C D : Finset (Fin n)} (h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅) :
    0 ≤ ingletonExpr h C D A B := by
  have hsubA : ∀ X Y Z : Finset (Fin n),
      0 ≤ h (X ∪ Z) + h (Y ∪ Z) - h (X ∪ Y ∪ Z) - h Z := fun X Y Z => by
    have h1 := hpm.submod (X ∪ Z) (Y ∪ Z)
    have h2 : (X ∪ Z) ∪ (Y ∪ Z) = X ∪ Y ∪ Z := by ext x; simp
    have h3 := hpm.mono (Finset.subset_inter Finset.subset_union_right Finset.subset_union_right :
      Z ⊆ (X ∪ Z) ∩ (Y ∪ Z))
    rw [h2] at h1; linarith
  rcases h0 with rfl | rfl | rfl | rfl
  · unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_empty, Finset.empty_union, hpm.empty_eq]
    linarith [hsubA C D B]
  · rw [← ingletonExpr_swap_AB]
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.union_empty, Finset.empty_union, hpm.empty_eq]
    linarith [hsubA C D A]
  · unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.empty_union, hpm.empty_eq]
    have h1 := hpm.submod A B
    have h2 : 0 ≤ h (A ∩ B) := by rw [← hpm.empty_eq]; exact hpm.mono (Finset.empty_subset _)
    linarith
  · rw [← ingletonExpr_swap_CD]
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Finset.empty_union, hpm.empty_eq]
    have h1 := hpm.submod A B
    have h2 : 0 ≤ h (A ∩ B) := by rw [← hpm.empty_eq]; exact hpm.mono (Finset.empty_subset _)
    linarith

private lemma card_lt_card_union_of_not_subset {n : ℕ} {X Y : Finset (Fin n)} (hYX : ¬ Y ⊆ X) :
    X.card < (X ∪ Y).card :=
  Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun h => hYX (h ▸ Finset.subset_union_right)⟩)

private lemma deficit_sub_ge_zero {n : ℕ} (hn : 4 ≤ n) {X Y Z : Finset (Fin n)}
    (hX : X ≠ ∅) :
    kinserDeficit n (X ∪ Y) + kinserDeficit n (X ∪ Z) ≤
      kinserDeficit n X + kinserDeficit n (Y ∪ Z) := by
  by_cases hYsub : Y ⊆ X
  · rw [Finset.union_eq_left.mpr hYsub]
    linarith [kinserDeficit_anti hn (Finset.union_subset_union_left hYsub : Y ∪ Z ⊆ X ∪ Z)]
  · by_cases hZsub : Z ⊆ X
    · rw [Finset.union_eq_left.mpr hZsub]
      have hsub : Y ∪ Z ⊆ X ∪ Y := Finset.union_subset Finset.subset_union_right
        (hZsub.trans Finset.subset_union_left)
      linarith [kinserDeficit_anti hn hsub]
    · have hltY := card_lt_card_union_of_not_subset hYsub
      have hltZ := card_lt_card_union_of_not_subset hZsub
      have hXpos : 1 ≤ X.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hX)
      by_cases hX1 : X.card = 1
      · linarith [kinserDeficit_ge_two_of_singleton hn hX1,
          kinserDeficit_le_one_of_card_ge_two hn (by omega : 2 ≤ (X ∪ Y).card),
          kinserDeficit_le_one_of_card_ge_two hn (by omega : 2 ≤ (X ∪ Z).card),
          kinserDeficit_nonneg hn (Y ∪ Z)]
      · rw [kinserDeficit_eq_zero_of_card_ge_three (by omega),
          kinserDeficit_eq_zero_of_card_ge_three (by omega)]
        linarith [kinserDeficit_nonneg hn X, kinserDeficit_nonneg hn (Y ∪ Z)]

private lemma ingleton_nonneg_of_subset_pair {n : ℕ} (hn : 4 ≤ n) {A B C D : Finset (Fin n)}
    (hA : A ≠ ∅) (hC : C ≠ ∅) (hD : D ≠ ∅) (hAC : A ⊆ C) :
    0 ≤ ingletonExpr (kinserWitness n) C D A B := by
  have hpm := kinserWitness_isPolymatroid hn
  have hCA : C ∪ A = C := Finset.union_eq_left.mpr hAC
  have hCDA : C ∪ D ∪ A = C ∪ D := Finset.union_eq_left.mpr (hAC.trans Finset.subset_union_left)
  by_cases hBC : B ⊆ C
  · have hCB : C ∪ B = C := Finset.union_eq_left.mpr hBC
    have hCDB : C ∪ D ∪ B = C ∪ D := Finset.union_eq_left.mpr (hBC.trans Finset.subset_union_left)
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    rw [hCA, hCDA, hCB, hCDB]
    have h1 := hpm.submod (D ∪ A) (D ∪ B)
    have h1u : (D ∪ A) ∪ (D ∪ B) = D ∪ (A ∪ B) := by ext x; simp; tauto
    have h1i := hpm.mono (Finset.subset_inter Finset.subset_union_left Finset.subset_union_left :
      D ⊆ (D ∪ A) ∩ (D ∪ B))
    have h2 := hpm.submod C (D ∪ (A ∪ B))
    have h2u : C ∪ (D ∪ (A ∪ B)) = C ∪ D := by
      apply Finset.Subset.antisymm
      · exact Finset.union_subset Finset.subset_union_left
          (Finset.union_subset Finset.subset_union_right
            ((Finset.union_subset hAC hBC).trans Finset.subset_union_left))
      · exact Finset.union_subset Finset.subset_union_left
          (Finset.subset_union_left.trans Finset.subset_union_right)
    have h2i := hpm.mono (Finset.subset_inter (Finset.union_subset hAC hBC)
      Finset.subset_union_right : A ∪ B ⊆ C ∩ (D ∪ (A ∪ B)))
    rw [h1u] at h1; rw [h2u] at h2; linarith
  · have hlt := card_lt_card_union_of_not_subset hBC
    have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hC)
    by_cases hC1 : C.card = 1
    · have hAeq : A = C := Finset.eq_of_subset_of_card_le hAC
        (by have := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hA); omega)
      subst hAeq
      unfold ingletonExpr vecCondMutualInfo vecMutualInfo
      rw [Finset.union_self, hCDA]
      have h1 := hpm.submod (D ∪ A) (D ∪ B)
      have h1u : (D ∪ A) ∪ (D ∪ B) = A ∪ D ∪ B := by ext x; simp; tauto
      have h1i := hpm.mono (Finset.subset_inter Finset.subset_union_left Finset.subset_union_left :
        D ⊆ (D ∪ A) ∩ (D ∪ B))
      rw [h1u] at h1; linarith
    · rw [ingletonExpr_eq_deficit, hCA, hCDA,
        kinserDeficit_eq_zero_of_card_ge_three (by omega : 3 ≤ (C ∪ B).card)]
      linarith [deficit_sub_ge_zero hn hD (Y := A) (Z := B),
        kinserDeficit_nonneg hn (C ∪ D ∪ B)]

private lemma ingleton_nonneg_of_four_distinct_singletons {n : ℕ} (hn : 5 ≤ n)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    0 ≤ ingletonExpr (kinserWitness n) {c} {d} {a} {b} := by
  rw [ingletonExpr_eq_deficit]
  have hpair_eq : ∀ x y : Fin n, ({x} ∪ {y} : Finset (Fin n)) = {x, y} := fun x y => by ext z; simp
  have hpair_le : ∀ x y : Fin n, x ≠ y → kinserDeficit n ({x} ∪ {y}) ≤ 1 := fun x y hxy =>
    kinserDeficit_le_one_of_card_ge_two (by omega) (by rw [hpair_eq, Finset.card_pair hxy])
  have hc_ge := kinserDeficit_ge_two_of_singleton (by omega : 4 ≤ n) (Finset.card_singleton c)
  have hd_ge := kinserDeficit_ge_two_of_singleton (by omega : 4 ≤ n) (Finset.card_singleton d)
  have hnn1 := kinserDeficit_nonneg (by omega : 4 ≤ n) ({c} ∪ {d} ∪ {a})
  have hnn2 := kinserDeficit_nonneg (by omega : 4 ≤ n) ({c} ∪ {d} ∪ {b})
  have hnn3 := kinserDeficit_nonneg (by omega : 4 ≤ n) ({a} ∪ {b})
  have h1_ge3 : ∀ x : Fin n, x.val = 1 → 3 ≤ kinserDeficit n {x} := fun x hx => by
    unfold kinserDeficit
    rw [show x = ⟨1, by omega⟩ from Fin.ext hx, kinserWitness_singleton_one (by omega)]
    have : (5 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  by_cases hc1 : c.val = 1
  · linarith [h1_ge3 c hc1, hpair_le c a hac.symm, hpair_le d a had.symm, hpair_le c b hbc.symm,
      hpair_le d b hbd.symm, hpair_le c d hcd]
  · by_cases hd1 : d.val = 1
    · linarith [h1_ge3 d hd1, hpair_le c a hac.symm, hpair_le d a had.symm, hpair_le c b hbc.symm,
        hpair_le d b hbd.symm, hpair_le c d hcd]
    · have hnot_all : ¬ (kinserSpecialPair ({c, d} : Finset (Fin n)) ∧
          kinserSpecialPair ({c, a} : Finset (Fin n)) ∧
          kinserSpecialPair ({d, a} : Finset (Fin n)) ∧
          kinserSpecialPair ({c, b} : Finset (Fin n)) ∧
          kinserSpecialPair ({d, b} : Finset (Fin n))) := by
        rintro ⟨hcd_sp, hca_sp, hda_sp, hcb_sp, hdb_sp⟩
        by_cases ha1 : a.val = 1
        · have hb1 : b.val ≠ 1 := fun h => hab (Fin.ext (ha1.trans h.symm))
          exact kinserSpecialPair_no_triangle hn hb1 hc1 hd1
            (by rwa [Finset.pair_comm]) hcd_sp (by rwa [Finset.pair_comm])
        · exact kinserSpecialPair_no_triangle hn ha1 hc1 hd1
            (by rwa [Finset.pair_comm]) hcd_sp (by rwa [Finset.pair_comm])
      have hzero : ∀ x y : Fin n, x ≠ y → ¬ kinserSpecialPair ({x, y} : Finset (Fin n)) →
          kinserDeficit n ({x} ∪ {y}) = 0 := fun x y hxy hns => by
        rw [hpair_eq]
        unfold kinserDeficit
        rw [kinserWitness_other (by simp) (by rw [Finset.card_pair hxy]; omega) hns]; ring
      have hle1 := hpair_le c a hac.symm; have hle2 := hpair_le d a had.symm
      have hle3 := hpair_le c b hbc.symm; have hle4 := hpair_le d b hbd.symm
      have hle5 := hpair_le c d hcd
      by_cases h1 : kinserSpecialPair ({c, d} : Finset (Fin n))
      · by_cases h2 : kinserSpecialPair ({c, a} : Finset (Fin n))
        · by_cases h3 : kinserSpecialPair ({d, a} : Finset (Fin n))
          · by_cases h4 : kinserSpecialPair ({c, b} : Finset (Fin n))
            · linarith [hzero d b hbd.symm (fun h5 => hnot_all ⟨h1, h2, h3, h4, h5⟩)]
            · linarith [hzero c b hbc.symm h4]
          · linarith [hzero d a had.symm h3]
        · linarith [hzero c a hac.symm h2]
      · linarith [hzero c d hcd h1]

private lemma ingleton_nonneg_of_cardC_ge_two {n : ℕ} (hn : 4 ≤ n) {A B C D : Finset (Fin n)}
    (hA : A ≠ ∅) (hB : B ≠ ∅) (hC : C ≠ ∅) (hD : D ≠ ∅) (hDC : ¬ D ⊆ C) (hC2 : 2 ≤ C.card) :
    0 ≤ ingletonExpr (kinserWitness n) C D A B := by
  by_cases hAC : A ⊆ C
  · exact ingleton_nonneg_of_subset_pair hn hA hC hD hAC
  · by_cases hBC : B ⊆ C
    · rw [← ingletonExpr_swap_AB]; exact ingleton_nonneg_of_subset_pair hn hB hC hD hBC
    · rw [ingletonExpr_eq_deficit]
      have h3 : ∀ X : Finset (Fin n), ¬ X ⊆ C → kinserDeficit n (C ∪ X) = 0 := fun X hXC => by
        have hlt := card_lt_card_union_of_not_subset hXC
        exact kinserDeficit_eq_zero_of_card_ge_three (by omega)
      rw [h3 A hAC, h3 B hBC, h3 D hDC]
      linarith [deficit_sub_ge_zero hn hD (Y := A) (Z := B),
        kinserDeficit_nonneg hn (C ∪ D ∪ A), kinserDeficit_nonneg hn (C ∪ D ∪ B),
        kinserDeficit_nonneg hn C]

private lemma ingleton_nonneg_of_cardA_ge_two {n : ℕ} (hn : 4 ≤ n) {A B C D : Finset (Fin n)}
    (hC1 : C.card = 1) (hD1 : D.card = 1) (hCD : ¬ C ⊆ D) (hA2 : 2 ≤ A.card)
    (hBC : ¬ B ⊆ C) (hBD : ¬ B ⊆ D) :
    0 ≤ ingletonExpr (kinserWitness n) C D A B := by
  rw [ingletonExpr_eq_deficit]
  have hCg := kinserDeficit_ge_two_of_singleton hn hC1
  have hDg := kinserDeficit_ge_two_of_singleton hn hD1
  have hnn1 := kinserDeficit_nonneg hn (C ∪ D ∪ A)
  have hnn2 := kinserDeficit_nonneg hn (C ∪ D ∪ B)
  have hnn3 := kinserDeficit_nonneg hn (A ∪ B)
  have hle1 : ∀ X Y : Finset (Fin n), X.card = 1 → ¬ Y ⊆ X → kinserDeficit n (X ∪ Y) ≤ 1 :=
    fun X Y hX1 hYX => by
      have hlt := card_lt_card_union_of_not_subset hYX
      exact kinserDeficit_le_one_of_card_ge_two hn (by omega)
  have hCB1 := hle1 C B hC1 hBC
  have hDB1 := hle1 D B hD1 hBD
  have hCD1 := hle1 D C hD1 hCD
  rw [Finset.union_comm D C] at hCD1
  have hCA1 : kinserDeficit n (C ∪ A) ≤ 1 := kinserDeficit_le_one_of_card_ge_two hn
    (hA2.trans (Finset.card_le_card Finset.subset_union_right))
  have hDA1 : kinserDeficit n (D ∪ A) ≤ 1 := kinserDeficit_le_one_of_card_ge_two hn
    (hA2.trans (Finset.card_le_card Finset.subset_union_right))
  by_cases hCA_sub : C ⊆ A
  · by_cases hDA_sub : D ⊆ A
    · have hCDA : C ∪ D ∪ A = A :=
        Finset.union_eq_right.mpr (Finset.union_subset hCA_sub hDA_sub)
      rw [hCDA, Finset.union_eq_right.mpr hCA_sub, Finset.union_eq_right.mpr hDA_sub]
      linarith [kinserDeficit_le_one_of_card_ge_two hn hA2]
    · have hlt : A.card < (D ∪ A).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_right, fun h => hDA_sub (h ▸ Finset.subset_union_left)⟩)
      rw [kinserDeficit_eq_zero_of_card_ge_three (by omega : 3 ≤ (D ∪ A).card)]
      linarith
  · have hlt : A.card < (C ∪ A).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_right, fun h => hCA_sub (h ▸ Finset.subset_union_left)⟩)
    rw [kinserDeficit_eq_zero_of_card_ge_three (by omega : 3 ≤ (C ∪ A).card)]
    linarith

private lemma ingleton_nonneg_of_eq_AB {n : ℕ} {h : Finset (Fin n) → ℝ} (hpm : IsPolymatroid h)
    (A C D : Finset (Fin n)) : 0 ≤ ingletonExpr h C D A A := by
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  rw [Finset.union_self]
  have h1 := hpm.submod (C ∪ A) (D ∪ A)
  have h2 : (C ∪ A) ∪ (D ∪ A) = C ∪ D ∪ A := by ext x; simp
  have h3 := hpm.mono (Finset.subset_inter Finset.subset_union_right
    Finset.subset_union_right : A ⊆ (C ∪ A) ∩ (D ∪ A))
  have h4 := hpm.submod (C ∪ A) (C ∪ D)
  have h5 : (C ∪ A) ∪ (C ∪ D) = C ∪ D ∪ A := by ext x; simp; tauto
  have h6 := hpm.mono (Finset.subset_inter Finset.subset_union_left
    Finset.subset_union_left : C ⊆ (C ∪ A) ∩ (C ∪ D))
  have h7 := hpm.mono (Finset.subset_union_left : D ⊆ D ∪ A)
  rw [h2] at h1; rw [h5] at h4; linarith

/-- For every `n ≥ 5`, Kinser's polymatroid `kinserWitness n` satisfies Ingleton's inequality on
every four subsets `A, B, C, D : Finset (Fin n)`. -/
theorem ingleton_ineq_kinserWitness {n : ℕ} (hn : 5 ≤ n) (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr (kinserWitness n) C D A B := by
  have hn4 : 4 ≤ n := by omega
  by_cases h0 : A = ∅ ∨ B = ∅ ∨ C = ∅ ∨ D = ∅
  · exact ingletonExpr_nonneg_of_empty (kinserWitness_isPolymatroid hn4) h0
  · have hA : A ≠ ∅ := fun h => h0 (Or.inl h)
    have hB : B ≠ ∅ := fun h => h0 (Or.inr (Or.inl h))
    have hC : C ≠ ∅ := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
    have hD : D ≠ ∅ := fun h => h0 (Or.inr (Or.inr (Or.inr h)))
    by_cases hCD : C ⊆ D
    · rw [ingletonExpr_eq_deficit, Finset.union_eq_right.mpr hCD]
      linarith [deficit_sub_ge_zero hn4 hC (Y := A) (Z := B)]
    · by_cases hDC : D ⊆ C
      · rw [← ingletonExpr_swap_CD, ingletonExpr_eq_deficit, Finset.union_eq_right.mpr hDC]
        linarith [deficit_sub_ge_zero hn4 hD (Y := A) (Z := B)]
      · by_cases hAC : A ⊆ C
        · exact ingleton_nonneg_of_subset_pair hn4 hA hC hD hAC
        · by_cases hAD : A ⊆ D
          · rw [← ingletonExpr_swap_CD]; exact ingleton_nonneg_of_subset_pair hn4 hA hD hC hAD
          · by_cases hBC : B ⊆ C
            · rw [← ingletonExpr_swap_AB]; exact ingleton_nonneg_of_subset_pair hn4 hB hC hD hBC
            · by_cases hBD : B ⊆ D
              · rw [← ingletonExpr_swap_AB, ← ingletonExpr_swap_CD]
                exact ingleton_nonneg_of_subset_pair hn4 hB hD hC hBD
              · have hcard1 : ∀ {X : Finset (Fin n)}, X ≠ ∅ → ¬ 2 ≤ X.card → X.card = 1 :=
                  fun hX h2 => by
                    have := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hX); omega
                by_cases hC2 : 2 ≤ C.card
                · exact ingleton_nonneg_of_cardC_ge_two hn4 hA hB hC hD hDC hC2
                · by_cases hD2 : 2 ≤ D.card
                  · rw [← ingletonExpr_swap_CD]
                    exact ingleton_nonneg_of_cardC_ge_two hn4 hA hB hD hC hCD hD2
                  · have hC1 := hcard1 hC hC2
                    have hD1 := hcard1 hD hD2
                    by_cases hA2 : 2 ≤ A.card
                    · exact ingleton_nonneg_of_cardA_ge_two hn4 hC1 hD1 hCD hA2 hBC hBD
                    · by_cases hB2 : 2 ≤ B.card
                      · rw [← ingletonExpr_swap_AB]
                        exact ingleton_nonneg_of_cardA_ge_two hn4 hC1 hD1 hCD hB2 hAC hAD
                      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard1 hA hA2)
                        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hcard1 hB hB2)
                        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hC1
                        obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hD1
                        by_cases hab : a = b
                        · subst hab
                          exact ingleton_nonneg_of_eq_AB
                            (kinserWitness_isPolymatroid hn4) {a} {c} {d}
                        · exact ingleton_nonneg_of_four_distinct_singletons hn hab
                            (fun h => hAC (by rw [h])) (fun h => hAD (by rw [h]))
                            (fun h => hBC (by rw [h])) (fun h => hBD (by rw [h]))
                            (fun h => hCD (by rw [h]))

/-- For every `n ≥ 5`, `kinserWitness n` lies in `IngletonCone n`. -/
theorem kinserWitness_mem_ingletonCone {n : ℕ} (hn : 5 ≤ n) :
    kinserWitness n ∈ IngletonCone n :=
  ⟨kinserWitness_isPolymatroid (by omega), ingleton_ineq_kinserWitness hn⟩

/-- Strict inclusion `SubspaceRankCone n ⊂ IngletonCone n` for all `n ≥ 5` ([Kinser2011],
`arXiv:0905.1519v3`, Theorem 1 and §3.2, Proposition 3, pp. 2, 5–6). -/
theorem subspaceRankCone_ssubset_ingletonCone {n : ℕ} (hn : 5 ≤ n) :
    SubspaceRankCone n ⊂ IngletonCone n :=
  ⟨subspaceRankCone_subset_ingletonCone n, fun hsub =>
    kinserWitness_not_mem_subspaceRankCone (by omega) (hsub (kinserWitness_mem_ingletonCone hn))⟩

end KinserPolymatroid

/-! ### Section 3: Independence of $I_n$ from All $< n$-Subspace Inequalities (Proposition 3) -/

section KinserProp3

private def cycleCoord {n : ℕ} (hn : 5 ≤ n) (k : ℕ) : Fin n :=
  ⟨k % (n - 1), by have := Nat.mod_lt k (by omega : 0 < n - 1); omega⟩

private def kinserCycleIdx {n : ℕ} (x : Fin n) : ℕ :=
  if x.val = 0 then n - 2 else x.val - 2

private def kinserCycleSub {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | v (cycleCoord hn k) = 0 ∧ v (cycleCoord hn (k + 1)) = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

private def kinserConstVec {n : ℕ} : Fin n → ZMod 2 :=
  fun i => if i.val < n - 1 then 1 else 0

private def kinserDiagSub {n : ℕ} (hn : 5 ≤ n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {kinserConstVec, Pi.single ⟨n - 1, by omega⟩ (1 : ZMod 2)}

private def kinserElemSub {n : ℕ} (hn : 5 ≤ n) (x : Fin n) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  if x.val = 1 then kinserDiagSub hn else kinserCycleSub hn (kinserCycleIdx x)

private lemma cycleCoord_ne_add {n : ℕ} (hn : 5 ≤ n) (k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d < n - 1) :
    cycleCoord hn k ≠ cycleCoord hn (k + d) := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [cycleCoord] at hval
  have h1 : (k + d) % (n - 1) = (k % (n - 1) + d) % (n - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd2]
  rw [h1] at hval
  have hlt := Nat.mod_lt k (by omega : 0 < n - 1)
  by_cases htop : k % (n - 1) + d < n - 1
  · rw [Nat.mod_eq_of_lt htop] at hval; omega
  · have hsub : k % (n - 1) + d - (n - 1) < n - 1 := by omega
    have hmod : (k % (n - 1) + d) % (n - 1) = k % (n - 1) + d - (n - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
    rw [hmod] at hval; omega

private lemma cycleCoord_ne_succ {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    cycleCoord hn k ≠ cycleCoord hn (k + 1) :=
  cycleCoord_ne_add hn k 1 le_rfl (by omega)

private lemma finrank_kinserDiagSub {n : ℕ} (hn : 5 ≤ n) :
    Module.finrank (ZMod 2) ↥(kinserDiagSub hn) = 2 := by
  let v₁ : Fin n → ZMod 2 := kinserConstVec
  let v₂ : Fin n → ZMod 2 := Pi.single ⟨n - 1, by omega⟩ (1 : ZMod 2)
  have hli : LinearIndependent (ZMod 2) ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg ⟨0, by omega⟩
    have hL := congrFun hg ⟨n - 1, by omega⟩
    have h0L : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply, v₁, v₂, kinserConstVec,
      show 0 < n - 1 by omega, show ¬ (n - 1 < n - 1) by omega, ↓reduceIte,
      Pi.single_eq_same, Pi.single_eq_of_ne h0L, mul_one, mul_zero, add_zero, zero_add] at h0 hL
    fin_cases i
    · exact h0
    · exact hL
  have hspan : kinserDiagSub hn = Submodule.span (ZMod 2) (Set.range ![v₁, v₂]) := by
    unfold kinserDiagSub; congr 1; ext x; simp [v₁, v₂, or_comm]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_kinserCycleSub {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    Module.finrank (ZMod 2) ↥(kinserCycleSub hn k) = n - 2 := by
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  have hne : c₀ ≠ c₁ := cycleCoord_ne_succ hn k
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v => (v c₀, v c₁)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker f = kinserCycleSub hn k := by
    ext v; simp [LinearMap.mem_ker, f, kinserCycleSub, Prod.ext_iff, c₀, c₁]
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    refine ⟨a • Pi.single c₀ 1 + b • Pi.single c₁ 1, ?_⟩
    simp [f, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, hker, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hrn
  omega

private lemma kinserDiagSub_sup_cycleSub_eq_ker {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    kinserDiagSub hn ⊔ kinserCycleSub hn k =
      LinearMap.ker
        ({ toFun := fun v : Fin n → ZMod 2 => v (cycleCoord hn k) - v (cycleCoord hn (k + 1))
           map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
           map_smul' := fun c _ => by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
          (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  have hc0 : c₀.val < n - 1 := Nat.mod_lt k (by omega)
  have hc1 : c₁.val < n - 1 := Nat.mod_lt (k + 1) (by omega)
  apply le_antisymm
  · refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro v (rfl | rfl)
      · simp [LinearMap.mem_ker, kinserConstVec, c₀, c₁, hc0, hc1]
      · simp [LinearMap.mem_ker, c₀, c₁,
          Pi.single_eq_of_ne (show c₀ ≠ ⟨n - 1, by omega⟩ from fun h => by
            have := congrArg Fin.val h; dsimp at this; omega),
          Pi.single_eq_of_ne (show c₁ ≠ ⟨n - 1, by omega⟩ from fun h => by
            have := congrArg Fin.val h; dsimp at this; omega)]
    · intro v hv; simp [LinearMap.mem_ker, hv.1, hv.2]
  · intro v hv
    have heq : v c₀ = v c₁ := sub_eq_zero.mp hv
    have hv1 : v c₀ • kinserConstVec ∈ kinserDiagSub hn :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    have hv2 : v - v c₀ • kinserConstVec ∈ kinserCycleSub hn k :=
      ⟨by simp [kinserConstVec, c₀, hc0], by simp [kinserConstVec, c₁, hc1, heq]⟩
    have hsum : v = v c₀ • kinserConstVec + (v - v c₀ • kinserConstVec) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hv1 hv2

private lemma finrank_ker_coord_eq {n : ℕ} (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hsurj : ∃ v, f v = 1) :
    Module.finrank (ZMod 2) ↥(LinearMap.ker f) = n - 1 := by
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro a _
    rcases hsurj with ⟨v, hv⟩
    exact ⟨a • v, by simp [hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hrn
  omega

private lemma finrank_kinserDiagSub_sup_cycleSub {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    Module.finrank (ZMod 2) ↥(kinserDiagSub hn ⊔ kinserCycleSub hn k) = n - 1 := by
  rw [kinserDiagSub_sup_cycleSub_eq_ker hn k]
  refine finrank_ker_coord_eq _ ⟨Pi.single (cycleCoord hn k) 1, ?_⟩
  simp [Pi.single_eq_same, Pi.single_eq_of_ne (cycleCoord_ne_succ hn k).symm]

private lemma kinserCycleSub_sup_adj_eq_ker {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1) =
      LinearMap.ker
        ({ toFun := fun v : Fin n → ZMod 2 => v (cycleCoord hn (k + 1))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  let c₂ := cycleCoord hn (k + 2)
  have h01 : c₀ ≠ c₁ := cycleCoord_ne_succ hn k
  have h02 : c₀ ≠ c₂ := cycleCoord_ne_add hn k 2 (by omega) (by omega)
  apply le_antisymm
  · exact sup_le (fun _ hv => hv.2) (fun _ hv => hv.1)
  · intro v hv
    have hv0 : v c₁ = 0 := hv
    have hv1 : v c₀ • Pi.single c₀ 1 ∈ kinserCycleSub hn (k + 1) :=
      ⟨by simp [c₁, Pi.single_eq_of_ne h01.symm], by simp [c₂, Pi.single_eq_of_ne h02.symm]⟩
    have hv2 : v - v c₀ • Pi.single c₀ 1 ∈ kinserCycleSub hn k :=
      ⟨by simp [c₀, Pi.single_eq_same], by simp [c₁, hv0, Pi.single_eq_of_ne h01.symm]⟩
    have hsum : v = (v - v c₀ • Pi.single c₀ 1) + v c₀ • Pi.single c₀ 1 := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hv2 hv1

private lemma kinserCycleSub_sup_nonadj_eq_top {n : ℕ} (hn : 5 ≤ n) {k l : ℕ}
    (h0 : cycleCoord hn k ≠ cycleCoord hn l) (h1 : cycleCoord hn k ≠ cycleCoord hn (l + 1))
    (h2 : cycleCoord hn (k + 1) ≠ cycleCoord hn l)
    (h3 : cycleCoord hn (k + 1) ≠ cycleCoord hn (l + 1)) :
    kinserCycleSub hn k ⊔ kinserCycleSub hn l = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let c₀ := cycleCoord hn k
  let c₁ := cycleCoord hn (k + 1)
  have hne : c₀ ≠ c₁ := cycleCoord_ne_succ hn k
  let w : Fin n → ZMod 2 := v c₀ • Pi.single c₀ 1 + v c₁ • Pi.single c₁ 1
  have hw : w ∈ kinserCycleSub hn l :=
    ⟨by simp [w, c₀, c₁, Pi.single_eq_of_ne h0.symm, Pi.single_eq_of_ne h2.symm],
     by simp [w, c₀, c₁, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h3.symm]⟩
  have hvw : v - w ∈ kinserCycleSub hn k :=
    ⟨by simp [w, c₀, c₁, Pi.single_eq_same, Pi.single_eq_of_ne hne],
     by simp [w, c₀, c₁, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]⟩
  have hsum : v = (v - w) + w := by abel
  rw [hsum]
  exact Submodule.add_mem_sup hvw hw

private lemma kinserDiag_sup_cycleAdj_eq_top {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    kinserDiagSub hn ⊔ (kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1)) = ⊤ := by
  rw [kinserCycleSub_sup_adj_eq_ker hn k, eq_top_iff]
  intro v _
  let c₁ := cycleCoord hn (k + 1)
  have hc1 : c₁.val < n - 1 := Nat.mod_lt (k + 1) (by omega)
  have hv1 : v c₁ • kinserConstVec ∈ kinserDiagSub hn :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  let w : Fin n → ZMod 2 := v - v c₁ • kinserConstVec
  have hv2 : w c₁ = 0 := by simp [w, kinserConstVec, hc1]
  have hsum : v = v c₁ • kinserConstVec + w := by dsimp [w]; abel
  rw [hsum]
  exact Submodule.add_mem_sup hv1 hv2

private lemma kinserCycleSub_mod_eq {n : ℕ} (hn : 5 ≤ n) {k l : ℕ}
    (h : k % (n - 1) = l % (n - 1)) : kinserCycleSub hn k = kinserCycleSub hn l := by
  have hc0 : cycleCoord hn k = cycleCoord hn l := Fin.ext h
  have hc1 : cycleCoord hn (k + 1) = cycleCoord hn (l + 1) := by
    apply Fin.ext; dsimp only [cycleCoord]
    rw [Nat.add_mod k 1, Nat.add_mod l 1, h]
  ext v; simp [kinserCycleSub, hc0, hc1]

private lemma kinserSpecialPair_of_cycleAdj {n : ℕ} (hn : 5 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hlt : x.val < y.val)
    (hadj : (kinserCycleIdx x + 1) % (n - 1) = kinserCycleIdx y ∨
      (kinserCycleIdx y + 1) % (n - 1) = kinserCycleIdx x) :
    kinserSpecialPair ({x, y} : Finset (Fin n)) := by
  refine ⟨x, y, hlt, rfl, ?_⟩
  unfold kinserCycleIdx at hadj
  by_cases hx0 : x.val = 0
  · have hy0 : y.val ≠ 0 := by omega
    simp only [hx0, hy0, ↓reduceIte] at hadj
    rcases hadj with h1 | h2
    · rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self] at h1
      exact Or.inr (Or.inr (Or.inl ⟨hx0, by omega⟩))
    · rw [Nat.mod_eq_of_lt (by omega : y.val - 2 + 1 < n - 1)] at h2
      exact Or.inr (Or.inr (Or.inr ⟨hx0, by omega⟩))
  · have hy0 : y.val ≠ 0 := by omega
    simp only [hx0, hy0, ↓reduceIte] at hadj
    rcases hadj with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega : x.val - 2 + 1 < n - 1)] at h1
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have hlt2 : y.val - 2 + 1 < n - 1 ∨ y.val - 2 + 1 = n - 1 := by omega
      rcases hlt2 with h | h
      · rw [Nat.mod_eq_of_lt h] at h2; omega
      · rw [h, Nat.mod_self] at h2; omega

private lemma cycleAdj_of_kinserSpecialPair {n : ℕ} (hn : 5 ≤ n) {a b : Fin n}
    (ha : a.val ≠ 1) (_hb : b.val ≠ 1) (hab : a.val < b.val)
    (hcond : (a.val = 1 ∧ 2 ≤ b.val) ∨ (2 ≤ a.val ∧ b.val = a.val + 1) ∨
      (a.val = 0 ∧ b.val = 2) ∨ (a.val = 0 ∧ b.val = n - 1)) :
    (kinserCycleIdx a + 1) % (n - 1) = kinserCycleIdx b ∨
      (kinserCycleIdx b + 1) % (n - 1) = kinserCycleIdx a := by
  rcases hcond with ⟨h1, _⟩ | ⟨ha2, hba⟩ | ⟨ha0, hb2⟩ | ⟨ha0, hbL⟩
  · exact (ha h1).elim
  · left; unfold kinserCycleIdx
    simp only [show a.val ≠ 0 by omega, show b.val ≠ 0 by omega, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · left; unfold kinserCycleIdx
    simp only [ha0, show b.val ≠ 0 by omega, ↓reduceIte]
    rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self]; omega
  · right; unfold kinserCycleIdx
    simp only [ha0, show b.val ≠ 0 by omega, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma kinserElem_pair_eq_top_or_adj {n : ℕ} (hn : 5 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y) :
    (kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      ∃ k : ℕ, kinserElemSub hn x ⊔ kinserElemSub hn y =
        kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1)) ∨
    (¬ kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      kinserElemSub hn x ⊔ kinserElemSub hn y = ⊤) := by
  have hkx : kinserCycleIdx x < n - 1 := by unfold kinserCycleIdx; split_ifs <;> omega
  have hky : kinserCycleIdx y < n - 1 := by unfold kinserCycleIdx; split_ifs <;> omega
  have hkne : kinserCycleIdx x ≠ kinserCycleIdx y := by
    unfold kinserCycleIdx; split_ifs <;> intro h <;> exact hxy (Fin.ext (by omega))
  have heq_sub : kinserElemSub hn x ⊔ kinserElemSub hn y =
      kinserCycleSub hn (kinserCycleIdx x) ⊔ kinserCycleSub hn (kinserCycleIdx y) := by
    simp [kinserElemSub, hx, hy]
  by_cases hadj : (kinserCycleIdx x + 1) % (n - 1) = kinserCycleIdx y ∨
      (kinserCycleIdx y + 1) % (n - 1) = kinserCycleIdx x
  · left
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact kinserSpecialPair_of_cycleAdj hn hx hy hlt hadj
      · rw [Finset.pair_comm]
        exact kinserSpecialPair_of_cycleAdj hn hy hx hgt hadj.symm
    · rw [heq_sub]
      rcases hadj with h1 | h2
      · refine ⟨kinserCycleIdx x, ?_⟩
        rw [kinserCycleSub_mod_eq hn (k := kinserCycleIdx y) (l := kinserCycleIdx x + 1)
          (by rw [h1, Nat.mod_eq_of_lt hky])]
      · refine ⟨kinserCycleIdx y, ?_⟩
        rw [sup_comm, kinserCycleSub_mod_eq hn (k := kinserCycleIdx x) (l := kinserCycleIdx y + 1)
          (by rw [h2, Nat.mod_eq_of_lt hkx])]
  · right
    push Not at hadj
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, heq, hcond⟩
      have huv : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx' : x = a ∨ x = b := by
          have : x ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self x {y}
          simpa using this
        have hy' : y = a ∨ y = b := by
          have : y ∈ ({a, b} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          simpa using this
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
          [exact (hxy rfl).elim; exact Or.inl ⟨rfl, rfl⟩;
           exact Or.inr ⟨rfl, rfl⟩; exact (hxy rfl).elim]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases cycleAdj_of_kinserSpecialPair hn hx hy hab hcond with h | h
        · exact hadj.1 h
        · exact hadj.2 h
      · rcases cycleAdj_of_kinserSpecialPair hn hy hx hab hcond with h | h
        · exact hadj.2 h
        · exact hadj.1 h
    · rw [heq_sub]
      refine kinserCycleSub_sup_nonadj_eq_top hn ?_ ?_ ?_ ?_
      · intro h; exact hkne (by
          have := congrArg Fin.val h; dsimp only [cycleCoord] at this
          rwa [Nat.mod_eq_of_lt hkx, Nat.mod_eq_of_lt hky] at this)
      · intro h; exact hadj.2 (by
          have := congrArg Fin.val h; dsimp only [cycleCoord] at this
          rw [Nat.mod_eq_of_lt hkx] at this; exact this.symm)
      · intro h; exact hadj.1 (by
          have := congrArg Fin.val h; dsimp only [cycleCoord] at this
          rwa [Nat.mod_eq_of_lt hky] at this)
      · intro h; apply hkne
        have hval := congrArg Fin.val h; dsimp only [cycleCoord] at hval
        by_cases hx1 : kinserCycleIdx x + 1 < n - 1 <;>
          by_cases hy1 : kinserCycleIdx y + 1 < n - 1
        · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hval; omega
        · rw [Nat.mod_eq_of_lt hx1, show kinserCycleIdx y + 1 = n - 1 by omega,
            Nat.mod_self] at hval; omega
        · rw [show kinserCycleIdx x + 1 = n - 1 by omega, Nat.mod_self,
            Nat.mod_eq_of_lt hy1] at hval; omega
        · omega

private lemma biSup_kinserElemSub_eq_top_of_card_ge_three {n : ℕ} (hn : 5 ≤ n)
    {S : Finset (Fin n)} (hcard : 3 ≤ S.card) :
    (⨆ x ∈ S, kinserElemSub hn x) = ⊤ := by
  have hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x.val ≠ 1 ∧ y.val ≠ 1 := by
    have hsub : 2 ≤ (S.erase ⟨1, by omega⟩).card := by
      by_cases h1 : (⟨1, by omega⟩ : Fin n) ∈ S
      · rw [Finset.card_erase_of_mem h1]; omega
      · rw [Finset.erase_eq_of_notMem h1]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (S.erase ⟨1, by omega⟩).card)
    exact ⟨x, Finset.mem_of_mem_erase hx, y, Finset.mem_of_mem_erase hy, hxy,
      fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h),
      fun h => (Finset.ne_of_mem_erase hy) (Fin.ext h)⟩
  rcases hex with ⟨x, hxS, y, hyS, hxy, hx1, hy1⟩
  have hxy_le : kinserElemSub hn x ⊔ kinserElemSub hn y ≤ ⨆ z ∈ S, kinserElemSub hn z :=
    sup_le (le_biSup (kinserElemSub hn) hxS) (le_biSup (kinserElemSub hn) hyS)
  rcases kinserElem_pair_eq_top_or_adj hn hx1 hy1 hxy with ⟨hsp_xy, k, hk⟩ | ⟨_, htop⟩
  · have h3rd : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
      by_contra hno; push Not at hno
      have hsub : S ⊆ {x, y} := fun z hz => by
        by_cases hzx : z = x
        · simp [hzx]
        · simp [hno z hz hzx]
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := x) (b := y); omega
    rcases h3rd with ⟨z, hzS, hzx, hzy⟩
    by_cases hz1 : z.val = 1
    · rw [eq_top_iff, ← kinserDiag_sup_cycleAdj_eq_top hn k, ← hk]
      refine sup_le ?_ hxy_le
      have : kinserDiagSub hn = kinserElemSub hn z := by simp [kinserElemSub, hz1]
      rw [this]; exact le_biSup (kinserElemSub hn) hzS
    · rcases kinserElem_pair_eq_top_or_adj hn hx1 hz1 hzx.symm with ⟨hsp_xz, _, _⟩ | ⟨_, htop⟩
      · rcases kinserElem_pair_eq_top_or_adj hn hy1 hz1 hzy.symm with ⟨hsp_yz, _, _⟩ | ⟨_, htop⟩
        · exact (kinserSpecialPair_no_triangle hn hx1 hy1 hz1 hsp_xy hsp_yz hsp_xz).elim
        · rw [eq_top_iff, ← htop]
          exact sup_le (le_biSup (kinserElemSub hn) hyS) (le_biSup (kinserElemSub hn) hzS)
      · rw [eq_top_iff, ← htop]
        exact sup_le (le_biSup (kinserElemSub hn) hxS) (le_biSup (kinserElemSub hn) hzS)
  · exact eq_top_iff.mpr (htop ▸ hxy_le)

private lemma finrank_biSup_kinserElemSub {n : ℕ} (hn : 5 ≤ n) {S : Finset (Fin n)}
    (hne01 : S ≠ {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserElemSub hn x) : ℝ) = kinserWitness n S := by
  by_cases hS : S = ∅
  · subst hS; rw [kinserWitness_empty]
    have hbot : (⨆ x ∈ (∅ : Finset (Fin n)), kinserElemSub hn x) = ⊥ := by simp
    rw [hbot, finrank_bot, Nat.cast_zero]
  · by_cases hS1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      rw [Finset.iSup_singleton]
      by_cases hx1 : x.val = 1
      · have hsub : kinserElemSub hn x = kinserDiagSub hn := by simp [kinserElemSub, hx1]
        rw [hsub, finrank_kinserDiagSub hn,
          show x = ⟨1, by omega⟩ from Fin.ext hx1, kinserWitness_singleton_one (by omega)]
        norm_num
      · have hsub : kinserElemSub hn x = kinserCycleSub hn (kinserCycleIdx x) := by
          simp [kinserElemSub, hx1]
        rw [hsub, finrank_kinserCycleSub hn, kinserWitness_singleton_ne_one hx1]
    · by_cases hS3 : 3 ≤ S.card
      · rw [biSup_kinserElemSub_eq_top_of_card_ge_three hn hS3, finrank_top,
          Module.finrank_pi_fintype, kinserWitness_eq_n_of_card_ge_three hS3]
        simp
      · have hS2 : S.card = 2 := by
          have := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS); omega
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS2
        rw [Finset.iSup_insert, Finset.iSup_singleton]
        by_cases hx1 : x.val = 1
        · have hy1 : y.val ≠ 1 := fun h => hxy (Fin.ext (hx1.trans h.symm))
          have hy0 : y.val ≠ 0 := fun h => hne01 (by
            rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, show y = ⟨0, by omega⟩ from Fin.ext h,
              Finset.pair_comm])
          have hsp : kinserSpecialPair ({x, y} : Finset (Fin n)) :=
            ⟨x, y, by omega, rfl, Or.inl ⟨hx1, by omega⟩⟩
          have hsub : kinserElemSub hn x ⊔ kinserElemSub hn y =
              kinserDiagSub hn ⊔ kinserCycleSub hn (kinserCycleIdx y) := by
            simp [kinserElemSub, hx1, hy1]
          rw [hsub, finrank_kinserDiagSub_sup_cycleSub hn, kinserWitness_specialPair hsp]
        · by_cases hy1 : y.val = 1
          · have hx0 : x.val ≠ 0 := fun h => hne01 (by
              rw [show x = ⟨0, by omega⟩ from Fin.ext h, show y = ⟨1, by omega⟩ from Fin.ext hy1])
            have hsp : kinserSpecialPair ({x, y} : Finset (Fin n)) :=
              ⟨y, x, by omega, Finset.pair_comm x y, Or.inl ⟨hy1, by omega⟩⟩
            have hsub : kinserElemSub hn x ⊔ kinserElemSub hn y =
                kinserDiagSub hn ⊔ kinserCycleSub hn (kinserCycleIdx x) := by
              rw [sup_comm]; simp [kinserElemSub, hx1, hy1]
            rw [hsub, finrank_kinserDiagSub_sup_cycleSub hn, kinserWitness_specialPair hsp]
          · rcases kinserElem_pair_eq_top_or_adj hn hx1 hy1 hxy with ⟨hsp, k, hk⟩ | ⟨hnsp, htop⟩
            · rw [hk, kinserCycleSub_sup_adj_eq_ker hn k,
                finrank_ker_coord_eq _ ⟨Pi.single (cycleCoord hn (k + 1)) 1, by simp⟩,
                kinserWitness_specialPair hsp]
            · rw [htop, finrank_top, Module.finrank_pi_fintype,
                kinserWitness_other (by simp) (by rw [Finset.card_pair hxy]; omega) hnsp]
              simp

private lemma card_fin_ge_two {n : ℕ} (hn : 4 ≤ n) :
    (Finset.univ.filter fun i : Fin n => 2 ≤ i.val).card = n - 2 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have heq : (Finset.univ.filter fun i : Fin n => 2 ≤ i.val) =
      Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp [Fin.ext_iff]; omega
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair hne]

private lemma biUnion_ne_pair_zero_one {n : ℕ} (hn : 5 ≤ n)
    (f : Fin (n - 1) → Finset (Fin n))
    (hsurj : ∀ i : Fin n, 2 ≤ i.val → ∃ j : Fin (n - 1), f j = {i})
    (S : Finset (Fin (n - 1))) (htop : ∀ j ∈ S, kinserWitness n (f j) ≠ (n : ℝ)) :
    S.biUnion f ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  classical
  intro h01
  let T : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun j => ∃ i : Fin n, 2 ≤ i.val ∧ f j = {i}
  have hTcard : n - 2 ≤ T.card := by
    let g : {i : Fin n // 2 ≤ i.val} → Fin (n - 1) :=
      fun ⟨i, hi⟩ => Classical.choose (hsurj i hi)
    have hg_mem : ∀ x, g x ∈ T := fun ⟨i, hi⟩ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, Classical.choose_spec (hsurj i hi)⟩
    have hg_inj : Function.Injective g := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq => by
      have h1 := Classical.choose_spec (hsurj i₁ hi₁)
      have h2 := Classical.choose_spec (hsurj i₂ hi₂)
      change f (g ⟨i₁, hi₁⟩) = {i₁} at h1
      change f (g ⟨i₂, hi₂⟩) = {i₂} at h2
      rw [heq] at h1
      exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
    have hle := Fintype.card_le_of_injective (fun x => (⟨g x, hg_mem x⟩ : ↥T))
      (fun _ _ h => hg_inj (congrArg Subtype.val h))
    rw [Fintype.card_coe, Fintype.card_subtype, card_fin_ge_two (by omega)] at hle
    exact hle
  have hnotT : ∀ j ∈ S, f j ≠ ∅ → j ∉ T := by
    intro j hjS _ hmemT
    rcases (Finset.mem_filter.mp hmemT).2 with ⟨i, hi2, hfj⟩
    have hi_mem : i ∈ S.biUnion f :=
      Finset.mem_biUnion.mpr ⟨j, hjS, hfj ▸ Finset.mem_singleton_self i⟩
    rw [h01] at hi_mem; simp [Fin.ext_iff] at hi_mem; omega
  obtain ⟨j₀, hj₀S, h0f⟩ := Finset.mem_biUnion.mp (h01 ▸ Finset.mem_insert_self _ _)
  obtain ⟨j₁, hj₁S, h1f⟩ :=
    Finset.mem_biUnion.mp (h01 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hj0T : j₀ ∉ T := hnotT j₀ hj₀S (Finset.ne_empty_of_mem h0f)
  have hj1T : j₁ ∉ T := hnotT j₁ hj₁S (Finset.ne_empty_of_mem h1f)
  have hj01 : j₀ = j₁ := by finset_card
  subst hj01
  have hfj0 : f j₀ = {⟨0, by omega⟩, ⟨1, by omega⟩} := Finset.Subset.antisymm
    (h01 ▸ Finset.subset_biUnion_of_mem f hj₀S)
    (Finset.insert_subset h0f (Finset.singleton_subset_iff.mpr h1f))
  exact htop j₀ hj₀S (hfj0 ▸ kinserWitness_pair_zero_one (by omega))

private lemma kinserWitness_pullback_mem_subspaceRankCone {n : ℕ} (hn : 5 ≤ n)
    (f : Fin (n - 1) → Finset (Fin n))
    (hsurj : ∀ i : Fin n, 2 ≤ i.val → ∃ j : Fin (n - 1), f j = {i}) :
    (fun S : Finset (Fin (n - 1)) => kinserWitness n (S.biUnion f)) ∈ SubspaceRankCone (n - 1) := by
  classical
  let W : Fin (n - 1) → Submodule (ZMod 2) (Fin n → ZMod 2) := fun j =>
    if kinserWitness n (f j) = (n : ℝ) then ⊤ else ⨆ x ∈ f j, kinserElemSub hn x
  refine IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, n, W, ?_⟩
  funext S
  unfold subspaceRankVec
  by_cases htop : ∃ j ∈ S, kinserWitness n (f j) = (n : ℝ)
  · rcases htop with ⟨j, hjS, hfj⟩
    have hsup_top : (⨆ i ∈ S, W i) = ⊤ := eq_top_iff.mpr <| by
      have : W j = ⊤ := by simp [W, hfj]
      rw [← this]; exact le_biSup W hjS
    have hge : (n : ℝ) ≤ kinserWitness n (S.biUnion f) := by
      rw [← hfj]
      exact (kinserWitness_isPolymatroid (by omega)).mono (Finset.subset_biUnion_of_mem f hjS)
    have hT : kinserWitness n (S.biUnion f) = (n : ℝ) :=
      le_antisymm (kinserWitness_le_n (by omega) _) hge
    rw [hsup_top, finrank_top, Module.finrank_pi_fintype, hT]; simp
  · push Not at htop
    have hsup_eq : (⨆ i ∈ S, W i) = ⨆ x ∈ S.biUnion f, kinserElemSub hn x := by
      apply le_antisymm
      · refine iSup₂_le fun j hjS => ?_
        simp only [W, htop j hjS, ↓reduceIte]
        exact iSup₂_le fun x hxf =>
          le_biSup (kinserElemSub hn) (Finset.mem_biUnion.mpr ⟨j, hjS, hxf⟩)
      · refine iSup₂_le fun x hx => ?_
        rcases Finset.mem_biUnion.mp hx with ⟨j, hjS, hxf⟩
        have hle : kinserElemSub hn x ≤ W j := by
          simp only [W, htop j hjS, ↓reduceIte]; exact le_biSup (kinserElemSub hn) hxf
        exact hle.trans (le_biSup W hjS)
    rw [hsup_eq]
    exact (finrank_biSup_kinserElemSub hn (biUnion_ne_pair_zero_one hn f hsurj S htop)).symm

private lemma kinserExpr_indicator_singleton {n : ℕ} (hn : 4 ≤ n) {i : Fin n} (hi : 2 ≤ i.val) :
    kinserExpr hn (fun S => if S = {i} then (1 : ℝ) else 0) = -1 := by
  let e : Finset (Fin n) → ℝ := fun S => if S = {i} then 1 else 0
  have hpair : ∀ a b : Fin n, a.val ≠ b.val → e {a, b} = 0 := fun a b hab => by
    have hne : ({a, b} : Finset (Fin n)) ≠ {i} := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_pair (fun h' => hab (congrArg Fin.val h')), Finset.card_singleton] at this
      omega
    simp [e, hne]
  have htri : ∀ a b c : Fin n, a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      e {a, b, c} = 0 := fun a b c hab hac hbc => by
    have hne : ({a, b, c} : Finset (Fin n)) ≠ {i} := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hab, hac]),
        Finset.card_pair (fun h' => hbc (congrArg Fin.val h')), Finset.card_singleton] at this
      omega
    simp [e, hne]
  change kinserExpr hn e = -1
  dsimp only [kinserExpr]
  have hsum_rhs : (∑ j : Fin (n - 3),
      (e {⟨1, by omega⟩, ⟨j.val + 3, by omega⟩} +
       e {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [hpair _ _ (by dsimp; omega), hpair _ _ (by dsimp; omega), add_zero]
  have hsum_tri : ∀ j : Fin (n - 3),
      e {⟨1, by omega⟩, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩} = 0 := fun j =>
    htri _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rw [hpair _ _ (by dsimp; omega), hpair _ _ (by dsimp; omega), hpair _ _ (by dsimp; omega),
    hpair _ _ (by dsimp; omega), htri _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
    hsum_rhs]
  simp only [hsum_tri, add_zero, zero_add]
  by_cases hi2 : i.val = 2
  · have hi_eq : (⟨2, by omega⟩ : Fin n) = i := Fin.ext hi2.symm
    have hsum0 : (∑ j : Fin (n - 3), e {⟨j.val + 3, by omega⟩}) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : ({⟨j.val + 3, by omega⟩} : Finset (Fin n)) ≠ {i} := fun h => by
          have := congrArg Fin.val (Finset.singleton_injective h); dsimp at this; omega
        simp [e, hne]
    rw [hi_eq, hsum0]; simp [e]
  · have h2ne : e {⟨2, by omega⟩} = 0 := by
      have hne : ({⟨2, by omega⟩} : Finset (Fin n)) ≠ {i} := fun h =>
        hi2 (congrArg Fin.val (Finset.singleton_injective h)).symm
      simp [e, hne]
    let j₀ : Fin (n - 3) := ⟨i.val - 3, by omega⟩
    have hsum1 : (∑ j : Fin (n - 3), e {⟨j.val + 3, by omega⟩}) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · have heq : (⟨j₀.val + 3, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j₀]; omega)
        simp [e, heq]
      · intro j _ hne
        have hns : ({⟨j.val + 3, by omega⟩} : Finset (Fin n)) ≠ {i} := fun h =>
          hne (Fin.ext (by
            have := congrArg Fin.val (Finset.singleton_injective h); dsimp [j₀] at this ⊢; omega))
        simp [e, hns]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [h2ne, hsum1]; ring

private lemma kinserExpr_indicator_pair_zero_one {n : ℕ} (hn : 4 ≤ n) :
    kinserExpr hn (fun S => if S = {⟨0, by omega⟩, ⟨1, by omega⟩} then (1 : ℝ) else 0) = -1 := by
  let e01 : Finset (Fin n) → ℝ := fun S => if S = {⟨0, by omega⟩, ⟨1, by omega⟩} then 1 else 0
  have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hpair : ∀ a b : Fin n, (a.val ≠ 0 ∨ b.val ≠ 1) → (a.val ≠ 1 ∨ b.val ≠ 0) →
      e01 {a, b} = 0 := fun a b h1 h2 => by
    have hne : ({a, b} : Finset (Fin n)) ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := fun h => by
      obtain ⟨ha, hb⟩ := pair_mem_zero_one hn h
      have hc := congrArg Finset.card h
      rw [Finset.card_pair h01_ne] at hc
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at h1 h2 hc <;>
        simp at h1 h2 hc
    simp [e01, hne]
  have hsing : ∀ a : Fin n, e01 {a} = 0 := fun a => by
    have hne : ({a} : Finset (Fin n)) ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair h01_ne] at this; omega
    simp [e01, hne]
  have htri : ∀ a b c : Fin n, a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      e01 {a, b, c} = 0 := fun a b c hab hac hbc => by
    have hne : ({a, b, c} : Finset (Fin n)) ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hab, hac]),
        Finset.card_pair (fun h' => hbc (congrArg Fin.val h')), Finset.card_pair h01_ne] at this
      omega
    simp [e01, hne]
  change kinserExpr hn e01 = -1
  dsimp only [kinserExpr]
  have hsum_r : (∑ j : Fin (n - 3), (e01 {⟨1, by omega⟩, ⟨j.val + 3, by omega⟩} +
      e01 {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [hpair _ _ (Or.inl (by dsimp; omega)) (Or.inr (by dsimp; omega)),
        hpair _ _ (Or.inl (by dsimp; omega)) (Or.inl (by dsimp; omega)), add_zero]
  have hsum_l : (∑ j : Fin (n - 3), (e01 {⟨j.val + 3, by omega⟩} +
      e01 {⟨1, by omega⟩, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩})) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [hsing _, htri _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), add_zero]
  rw [hpair _ _ (Or.inr (by dsimp; omega)) (Or.inl (by dsimp; omega)),
    hpair _ _ (Or.inr (by dsimp; omega)) (Or.inl (by dsimp; omega)),
    hpair _ _ (Or.inl (by dsimp; omega)) (Or.inr (by dsimp; omega)),
    htri _ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hsing _, hsum_r, hsum_l]
  simp [e01]

/-- **Kinser's Independence Theorem** ([Kinser2011], `arXiv:0905.1519v3`, §3.2, Proposition 3,
pp. 5–6): for every `n ≥ 5` and `k < n`, Kinser's inequality `kinserExpr (by omega)` does not
follow from pulling back any linear inequality valid on `SubspaceRankCone k` along any
union-preserving map `S ↦ S.biUnion f`. -/
theorem kinserExpr_not_pullback_of_lt {n k : ℕ} (hn : 5 ≤ n) (hk : k < n)
    (f : Fin k → Finset (Fin n)) (w : Finset (Fin k) → ℝ)
    (hw : ∀ g ∈ SubspaceRankCone k, 0 ≤ ∑ S : Finset (Fin k), w S * g S) :
    ¬ (∀ h : Finset (Fin n) → ℝ, h ∅ = 0 →
        ∑ S : Finset (Fin k), w S * h (S.biUnion f) = kinserExpr (by omega : 4 ≤ n) h) := by
  intro heq
  have hsurj : ∀ i : Fin n, 2 ≤ i.val → ∃ j : Fin k, f j = {i} := by
    intro i hi
    let e : Finset (Fin n) → ℝ := fun S => if S = {i} then 1 else 0
    have he0 : e ∅ = 0 := by simp [e, (Finset.singleton_nonempty i).ne_empty.symm]
    have hval := heq e he0
    rw [kinserExpr_indicator_singleton (by omega) hi] at hval
    have hexS : ∃ S : Finset (Fin k), S.biUnion f = {i} := by
      by_contra hno; push Not at hno
      have h0 : (∑ S : Finset (Fin k), w S * e (S.biUnion f)) = 0 :=
        Finset.sum_eq_zero fun S _ => by simp [e, hno S]
      linarith
    rcases hexS with ⟨S, hS⟩
    obtain ⟨j, hjS, hji⟩ := Finset.mem_biUnion.mp (hS ▸ Finset.mem_singleton_self i)
    refine ⟨j, Finset.Subset.antisymm (hS ▸ Finset.subset_biUnion_of_mem f hjS)
      (Finset.singleton_subset_iff.mpr hji)⟩
  let emb : {i : Fin n // 2 ≤ i.val} → Fin k := fun ⟨i, hi⟩ => Classical.choose (hsurj i hi)
  have hemb_inj : Function.Injective emb := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h => by
    have h1 := Classical.choose_spec (hsurj i₁ hi₁)
    have h2 := Classical.choose_spec (hsurj i₂ hi₂)
    change f (emb ⟨i₁, hi₁⟩) = {i₁} at h1
    change f (emb ⟨i₂, hi₂⟩) = {i₂} at h2
    rw [h] at h1
    exact Subtype.ext (Finset.singleton_injective (h1.symm.trans h2))
  have hk_ge : n - 2 ≤ k := by
    have hle := Fintype.card_le_of_injective emb hemb_inj
    rw [Fintype.card_fin, Fintype.card_subtype, card_fin_ge_two (by omega)] at hle
    exact hle
  by_cases hkn : k = n - 1
  · subst hkn
    have hnonneg := hw _ (kinserWitness_pullback_mem_subspaceRankCone hn f hsurj)
    rw [heq (kinserWitness n) (kinserWitness_empty n), kinserExpr_kinserWitness (by omega)]
      at hnonneg
    linarith
  · have hkeq : k = n - 2 := by omega
    have hemb_surj : Function.Surjective emb := by
      have hcard_eq : Fintype.card {i : Fin n // 2 ≤ i.val} = Fintype.card (Fin k) := by
        rw [Fintype.card_fin, Fintype.card_subtype, card_fin_ge_two (by omega), hkeq]
      exact ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩).2
    let e01 : Finset (Fin n) → ℝ := fun S => if S = {⟨0, by omega⟩, ⟨1, by omega⟩} then 1 else 0
    have he01_0 : e01 ∅ = 0 := by simp [e01]
    have hsum0 : (∑ S : Finset (Fin k), w S * e01 (S.biUnion f)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      have hne : S.biUnion f ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        intro h
        obtain ⟨j, _, hj0⟩ := Finset.mem_biUnion.mp (h ▸ Finset.mem_insert_self _ _)
        obtain ⟨⟨i, hi2⟩, rfl⟩ := hemb_surj j
        have hfi : f (emb ⟨i, hi2⟩) = {i} := Classical.choose_spec (hsurj i hi2)
        rw [hfi, Finset.mem_singleton] at hj0
        have := congrArg Fin.val hj0; dsimp at this; omega
      simp [e01, hne]
    have hval := heq e01 he01_0
    rw [hsum0, kinserExpr_indicator_pair_zero_one (by omega)] at hval
    linarith

end KinserProp3

end Cslib.Probability.PMF
