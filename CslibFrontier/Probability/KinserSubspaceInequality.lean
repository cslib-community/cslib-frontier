/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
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
   - `kinserWitness n` ($T_n$): Kinser's polymatroid satisfying `kinserWitness_isPolymatroid`,
     `kinserExpr_kinserWitness` ($I_n(T_n) = -1$), and `kinserWitness_not_mem_subspaceRankCone`.
   - `ingleton_ineq_kinserWitness` and `subspaceRankCone_ssubset_ingletonCone`: for every $n \ge 5$,
     $T_n \in \mathrm{IngletonCone}\, n \setminus \mathrm{SubspaceRankCone}\, n$ (with
     `IngletonCone` and `subspaceRankCone_subset_ingletonCone` in `SubspaceRankEntropy.lean`),
     proving strict inclusion $L_n \subsetneq \mathrm{IngletonCone}\, n$.

3. **Independence from all inequalities on fewer than $n$ subspaces** ([Kinser2011], §3.2,
   Proposition 3, pp. 5–6):
   - `kinserWitness_pullback_mem_subspaceRankCone_of_lt`: for every $n \ge 5$, $k < n$, and
     arbitrary map $f : \mathrm{Fin}\, k \to \mathrm{Finset}\,(\mathrm{Fin}\, n)$, the pullback
     $S \mapsto T_n(S.\mathrm{biUnion}\, f)$ lies in `SubspaceRankCone k` (realized explicitly
     over $\mathbb{F}_2$).
   - `kinserExpr_not_conical_comb_of_lt`: for every $n \ge 5$, $I_n$ is not equal to (and cannot
     even be bounded below on `IsPolymatroid` by) any finite nonnegative combination of pullbacks
     of linear inequalities valid on `SubspaceRankCone k` for $k < n$.
   - `kinserExpr_not_pullback_of_lt`: single-pullback specialization of
     `kinserExpr_not_conical_comb_of_lt`.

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
    sum_ring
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
        sum_ring [kinserExpr, Pi.smul_apply, smul_eq_mul]
      rw [hsc]
      exact mul_nonneg hc ih
  | @add h₁ h₂ _ _ ih₁ ih₂ =>
      have had : kinserExpr hn (h₁ + h₂) = kinserExpr hn h₁ + kinserExpr hn h₂ := by
        sum_ring [kinserExpr, Pi.add_apply]
      rw [had]
      linarith

end KinserValidity

/-! ### Section 2: Kinser's Polymatroid $T_n$ and Ingleton Separation -/

section KinserPolymatroid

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

private lemma kinserWitness_triple_of_ne {n : ℕ} {a b c : Fin n}
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (hbc : b.val ≠ c.val) :
    kinserWitness n {a, b, c} = (n : ℝ) := by
  apply kinserWitness_eq_n_of_card_ge_three
  have h1 : a ≠ b := fun h => hab (congrArg Fin.val h)
  have h2 : a ≠ c := fun h => hac (congrArg Fin.val h)
  have h3 : b ≠ c := fun h => hbc (congrArg Fin.val h)
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

private lemma kinserWitness_step_rhs {n : ℕ} (hn : 4 ≤ n) (j : Fin (n - 3)) :
    kinserWitness n {⟨1, by omega⟩, ⟨j.val + 3, by omega⟩} +
      kinserWitness n {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩} =
    ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) := by
  have h1 : kinserWitness n {⟨1, by omega⟩, ⟨j.val + 3, by omega⟩} = ((n - 1 : ℕ) : ℝ) :=
    kinserWitness_specialPair ⟨⟨1, by omega⟩, ⟨j.val + 3, by omega⟩,
      show 1 < j.val + 3 by omega, rfl, Or.inl ⟨rfl, by dsimp; omega⟩⟩
  have h2 : kinserWitness n {⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩} = ((n - 1 : ℕ) : ℝ) :=
    kinserWitness_specialPair ⟨⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩,
      show j.val + 2 < j.val + 3 by omega, rfl, Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩)⟩
  rw [h1, h2]

private lemma kinserWitness_step_lhs {n : ℕ} (hn : 4 ≤ n) (j : Fin (n - 3)) :
    kinserWitness n {⟨j.val + 3, by omega⟩} +
      kinserWitness n {⟨1, by omega⟩, ⟨j.val + 2, by omega⟩, ⟨j.val + 3, by omega⟩} =
    ((n - 2 : ℕ) : ℝ) + (n : ℝ) := by
  rw [kinserWitness_singleton_ne_one (show j.val + 3 ≠ 1 by omega),
    kinserWitness_triple_of_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]

/-- Kinser's polymatroid `T_n` violates `kinserExpr hn` by exact `-1` for every `n ≥ 4`
([Kinser2011], `arXiv:0905.1519v3`, §3.2, p. 5). -/
theorem kinserExpr_kinserWitness {n : ℕ} (hn : 4 ≤ n) :
    kinserExpr hn (kinserWitness n) = -1 := by
  dsimp only [kinserExpr]
  have h02 : kinserWitness n {⟨0, by omega⟩, ⟨2, by omega⟩} = (n - 1 : ℕ) :=
    kinserWitness_specialPair ⟨⟨0, by omega⟩, ⟨2, by omega⟩,
      show (0 : ℕ) < 2 by omega, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have h0L : kinserWitness n {⟨0, by omega⟩, ⟨n - 1, by omega⟩} = (n - 1 : ℕ) :=
    kinserWitness_specialPair ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩,
      show (0 : ℕ) < n - 1 by omega, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have h12 : kinserWitness n {⟨1, by omega⟩, ⟨2, by omega⟩} = (n - 1 : ℕ) :=
    kinserWitness_specialPair ⟨⟨1, by omega⟩, ⟨2, by omega⟩,
      show (1 : ℕ) < 2 by omega, rfl, Or.inl ⟨rfl, le_rfl⟩⟩
  have h01 : kinserWitness n {⟨0, by omega⟩, ⟨1, by omega⟩} = (n : ℕ) :=
    kinserWitness_pair_zero_one hn
  have h02L : kinserWitness n {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨n - 1, by omega⟩} = (n : ℕ) :=
    kinserWitness_triple_of_ne (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have h2s : kinserWitness n {⟨2, by omega⟩} = (n - 2 : ℕ) :=
    kinserWitness_singleton_ne_one (by dsimp; omega)
  rw [h02, h0L, h12, h01, h02L, h2s,
    Finset.sum_congr rfl fun j _ => kinserWitness_step_rhs hn j,
    Finset.sum_congr rfl fun j _ => kinserWitness_step_lhs hn j]
  have heq_step : ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + (n : ℝ) := by
    exact_mod_cast (by omega : (n - 1) + (n - 1) = (n - 2) + n)
  simp only [heq_step]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [h1, h2]
  ring

/-- Kinser's polymatroid `T_n` does not lie in `SubspaceRankCone n` for any `n ≥ 4`. -/
theorem kinserWitness_not_mem_subspaceRankCone {n : ℕ} (hn : 4 ≤ n) :
    kinserWitness n ∉ SubspaceRankCone n := fun hh => by
  have h1 := kinser_ineq_subspaceRankCone hn hh
  rw [kinserExpr_kinserWitness hn] at h1
  linarith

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

end KinserPolymatroid

/-! ### Section 3: Full `< n`-Subspace Realizability and Conical Independence (Proposition 3) -/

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

private def kinserLeftVec {n : ℕ} (m : Fin n) : Fin n → ZMod 2 :=
  fun i => if i.val ≤ m.val - 2 then 1 else 0

private def kinserRightVec {n : ℕ} (m : Fin n) : Fin n → ZMod 2 :=
  fun i => if m.val - 1 ≤ i.val ∧ i.val < n - 1 then 1 else 0

private def kinserSplitDiagSub {n : ℕ} (m : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {kinserLeftVec m, kinserRightVec m}

private def kinserSub {n : ℕ} (hn : 5 ≤ n) (D : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  if x.val = 1 then D else kinserCycleSub hn (kinserCycleIdx x)

private lemma kinserConstVec_mem_kinserDiagSub {n : ℕ} (hn : 5 ≤ n) :
    kinserConstVec ∈ kinserDiagSub hn :=
  Submodule.subset_span (Set.mem_insert _ _)

private lemma kinserLeftVec_add_rightVec {n : ℕ} {m : Fin n} (hm : 2 ≤ m.val) :
    kinserLeftVec m + kinserRightVec m = kinserConstVec := by
  funext i
  simp only [Pi.add_apply, kinserLeftVec, kinserRightVec, kinserConstVec]
  split_ifs <;> first | omega | simp

private lemma kinserConstVec_mem_kinserSplitDiagSub {n : ℕ} {m : Fin n} (hm : 2 ≤ m.val) :
    kinserConstVec ∈ kinserSplitDiagSub m := by
  rw [← kinserLeftVec_add_rightVec hm]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma finrank_kinserSplitDiagSub {n : ℕ} (hn : 5 ≤ n) {m : Fin n} (hm : 2 ≤ m.val) :
    Module.finrank (ZMod 2) ↥(kinserSplitDiagSub m) = 2 := by
  let v₁ : Fin n → ZMod 2 := kinserLeftVec m
  let v₂ : Fin n → ZMod 2 := kinserRightVec m
  have hli : LinearIndependent (ZMod 2) ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg ⟨0, by omega⟩
    have hR := congrFun hg ⟨n - 2, by omega⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply, v₁, v₂, kinserLeftVec, kinserRightVec,
      show 0 ≤ m.val - 2 by omega, show ¬ (m.val - 1 ≤ 0 ∧ 0 < n - 1) by omega,
      show ¬ (n - 2 ≤ m.val - 2) by omega, show m.val - 1 ≤ n - 2 by omega,
      show n - 2 < n - 1 by omega, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      at h0 hR
    fin_cases i
    · exact h0
    · exact hR
  have hspan : kinserSplitDiagSub m = Submodule.span (ZMod 2) (Set.range ![v₁, v₂]) := by
    unfold kinserSplitDiagSub; congr 1; ext x; simp [v₁, v₂, or_comm]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma kinserSplitDiagSub_sup_cycleSub_zero_eq_top {n : ℕ} (hn : 5 ≤ n) {m : Fin n}
    (hm : 2 ≤ m.val) :
    kinserSplitDiagSub m ⊔ kinserCycleSub hn (n - 2) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hc0 : cycleCoord hn (n - 2) = ⟨n - 2, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hc1 : cycleCoord hn (n - 2 + 1) = ⟨0, by omega⟩ :=
    Fin.ext (by dsimp only [cycleCoord]; rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self])
  let w : Fin n → ZMod 2 :=
    v ⟨0, by omega⟩ • kinserLeftVec m + v ⟨n - 2, by omega⟩ • kinserRightVec m
  have hw : w ∈ kinserSplitDiagSub m :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hvw : v - w ∈ kinserCycleSub hn (n - 2) := by
    refine ⟨?_, ?_⟩
    · rw [hc0]
      simp [w, kinserLeftVec, kinserRightVec, show ¬ (n - 2 ≤ m.val - 2) by omega,
        show m.val - 1 ≤ n - 2 by omega, show n - 2 < n - 1 by omega]
    · rw [hc1]
      simp [w, kinserLeftVec, kinserRightVec, show ¬ (m.val - 1 ≤ 0) by omega]
  have hsum : v = w + (v - w) := by abel
  rw [hsum]
  exact Submodule.add_mem_sup hw hvw

private lemma kinserSplitDiagSub_sup_cycleSub_eq_ker {n : ℕ} (hn : 5 ≤ n) {m x : Fin n}
    (hm : 2 ≤ m.val) (hx : 2 ≤ x.val) (hxm : x ≠ m) :
    kinserSplitDiagSub m ⊔ kinserCycleSub hn (x.val - 2) =
      LinearMap.ker
        ({ toFun := fun v : Fin n → ZMod 2 =>
             v (cycleCoord hn (x.val - 2)) - v (cycleCoord hn (x.val - 2 + 1))
           map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
           map_smul' := fun c _ => by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
          (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
  let c₀ := cycleCoord hn (x.val - 2)
  let c₁ := cycleCoord hn (x.val - 2 + 1)
  have hc0_eq : c₀.val = x.val - 2 := Nat.mod_eq_of_lt (by omega)
  have hc1_eq : c₁.val = x.val - 1 := by
    dsimp only [c₁, cycleCoord]
    rw [show x.val - 2 + 1 = x.val - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hne_val : x.val ≠ m.val := fun h => hxm (Fin.ext h)
  apply le_antisymm
  · refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro v (rfl | rfl)
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
          kinserLeftVec, c₀, c₁, hc0_eq, hc1_eq]
        split_ifs <;> first | omega | simp
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
          kinserRightVec, c₀, c₁, hc0_eq, hc1_eq]
        split_ifs <;> first | omega | simp
    · intro v hv; simp [LinearMap.mem_ker, hv.1, hv.2]
  · intro v hv
    have heq : v c₀ = v c₁ := sub_eq_zero.mp hv
    have hv1 : v c₀ • kinserConstVec ∈ kinserSplitDiagSub m :=
      Submodule.smul_mem _ _ (kinserConstVec_mem_kinserSplitDiagSub hm)
    have hv2 : v - v c₀ • kinserConstVec ∈ kinserCycleSub hn (x.val - 2) :=
      ⟨by simp [kinserConstVec, c₀, hc0_eq, show x.val - 2 < n - 1 by omega],
       by simp [kinserConstVec, c₁, hc1_eq, heq, show x.val - 1 < n - 1 by omega]⟩
    have hsum : v = v c₀ • kinserConstVec + (v - v c₀ • kinserConstVec) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hv1 hv2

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

private lemma finrank_kinserDiagSub_sup_cycleSub {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    Module.finrank (ZMod 2) ↥(kinserDiagSub hn ⊔ kinserCycleSub hn k) = n - 1 := by
  rw [kinserDiagSub_sup_cycleSub_eq_ker hn k]
  refine Nat.eq_sub_of_add_eq ((Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 => ?_).trans
    (Module.finrank_fin_fun (ZMod 2)))
  have h1 := LinearMap.congr_fun h0 (Pi.single (cycleCoord hn k) 1)
  simp [Pi.single_eq_same, Pi.single_eq_of_ne (cycleCoord_ne_succ hn k).symm] at h1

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

private lemma kinserSub_sup_cycleAdj_eq_top {n : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hD : kinserConstVec ∈ D) (k : ℕ) :
    D ⊔ (kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1)) = ⊤ := by
  rw [kinserCycleSub_sup_adj_eq_ker hn k, eq_top_iff]
  intro v _
  let c₁ := cycleCoord hn (k + 1)
  have hc1 : c₁.val < n - 1 := Nat.mod_lt (k + 1) (by omega)
  have hv1 : v c₁ • kinserConstVec ∈ D := Submodule.smul_mem _ _ hD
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

private lemma kinserCycleIdx_lt {n : ℕ} (hn : 5 ≤ n) (x : Fin n) :
    kinserCycleIdx x < n - 1 := by
  unfold kinserCycleIdx
  split_ifs <;> omega

private lemma kinserCycleIdx_ne_of_ne {n : ℕ} (hn : 5 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y) :
    kinserCycleIdx x ≠ kinserCycleIdx y := by
  unfold kinserCycleIdx
  split_ifs <;> intro h <;> exact hxy (Fin.ext (by omega))

private lemma kinserElem_pair_of_cycleAdj {n : ℕ} (hn : 5 ≤ n)
    (D : Submodule (ZMod 2) (Fin n → ZMod 2)) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y)
    (hadj : (kinserCycleIdx x + 1) % (n - 1) = kinserCycleIdx y ∨
      (kinserCycleIdx y + 1) % (n - 1) = kinserCycleIdx x) :
    kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      ∃ k : ℕ, kinserSub hn D x ⊔ kinserSub hn D y =
        kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1) := by
  have heq_sub : kinserSub hn D x ⊔ kinserSub hn D y =
      kinserCycleSub hn (kinserCycleIdx x) ⊔ kinserCycleSub hn (kinserCycleIdx y) := by
    simp [kinserSub, hx, hy]
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact kinserSpecialPair_of_cycleAdj hn hx hy hlt hadj
    · rw [Finset.pair_comm]
      exact kinserSpecialPair_of_cycleAdj hn hy hx hgt hadj.symm
  · rw [heq_sub]
    rcases hadj with h1 | h2
    · refine ⟨kinserCycleIdx x, ?_⟩
      rw [kinserCycleSub_mod_eq hn (k := kinserCycleIdx y) (l := kinserCycleIdx x + 1)
        (by rw [h1, Nat.mod_eq_of_lt (kinserCycleIdx_lt hn y)])]
    · refine ⟨kinserCycleIdx y, ?_⟩
      rw [sup_comm, kinserCycleSub_mod_eq hn (k := kinserCycleIdx x) (l := kinserCycleIdx y + 1)
        (by rw [h2, Nat.mod_eq_of_lt (kinserCycleIdx_lt hn x)])]

private lemma kinserElem_pair_not_specialPair_of_not_adj {n : ℕ} (hn : 5 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y)
    (hnot1 : (kinserCycleIdx x + 1) % (n - 1) ≠ kinserCycleIdx y)
    (hnot2 : (kinserCycleIdx y + 1) % (n - 1) ≠ kinserCycleIdx x) :
    ¬ kinserSpecialPair ({x, y} : Finset (Fin n)) := by
  rintro ⟨a, b, hab, heq, hcond⟩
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
    · exact hnot1 h
    · exact hnot2 h
  · rcases cycleAdj_of_kinserSpecialPair hn hy hx hab hcond with h | h
    · exact hnot2 h
    · exact hnot1 h

private lemma kinserElem_pair_eq_top_of_not_adj {n : ℕ} (hn : 5 ≤ n)
    (D : Submodule (ZMod 2) (Fin n → ZMod 2)) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y)
    (hnot1 : (kinserCycleIdx x + 1) % (n - 1) ≠ kinserCycleIdx y)
    (hnot2 : (kinserCycleIdx y + 1) % (n - 1) ≠ kinserCycleIdx x) :
    kinserSub hn D x ⊔ kinserSub hn D y = ⊤ := by
  have hkx := kinserCycleIdx_lt hn x
  have hky := kinserCycleIdx_lt hn y
  have hkne := kinserCycleIdx_ne_of_ne hn hx hy hxy
  have heq_sub : kinserSub hn D x ⊔ kinserSub hn D y =
      kinserCycleSub hn (kinserCycleIdx x) ⊔ kinserCycleSub hn (kinserCycleIdx y) := by
    simp [kinserSub, hx, hy]
  rw [heq_sub]
  refine kinserCycleSub_sup_nonadj_eq_top hn ?_ ?_ ?_ ?_
  · intro h
    have hval := congrArg Fin.val h
    dsimp only [cycleCoord] at hval
    rw [Nat.mod_eq_of_lt hkx, Nat.mod_eq_of_lt hky] at hval
    exact hkne hval
  · intro h
    have hval := congrArg Fin.val h
    dsimp only [cycleCoord] at hval
    rw [Nat.mod_eq_of_lt hkx] at hval
    exact hnot2 hval.symm
  · intro h
    have hval := congrArg Fin.val h
    dsimp only [cycleCoord] at hval
    rw [Nat.mod_eq_of_lt hky] at hval
    exact hnot1 hval
  · intro h
    apply hkne
    have hval := congrArg Fin.val h
    dsimp only [cycleCoord] at hval
    by_cases hx1 : kinserCycleIdx x + 1 < n - 1 <;>
      by_cases hy1 : kinserCycleIdx y + 1 < n - 1
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hval
      omega
    · rw [Nat.mod_eq_of_lt hx1, show kinserCycleIdx y + 1 = n - 1 by omega, Nat.mod_self] at hval
      omega
    · rw [show kinserCycleIdx x + 1 = n - 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hval
      omega
    · omega

private lemma kinserElem_pair_eq_top_or_adj {n : ℕ} (hn : 5 ≤ n)
    (D : Submodule (ZMod 2) (Fin n → ZMod 2)) {x y : Fin n}
    (hx : x.val ≠ 1) (hy : y.val ≠ 1) (hxy : x ≠ y) :
    (kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      ∃ k : ℕ, kinserSub hn D x ⊔ kinserSub hn D y =
        kinserCycleSub hn k ⊔ kinserCycleSub hn (k + 1)) ∨
    (¬ kinserSpecialPair ({x, y} : Finset (Fin n)) ∧
      kinserSub hn D x ⊔ kinserSub hn D y = ⊤) := by
  by_cases hadj : (kinserCycleIdx x + 1) % (n - 1) = kinserCycleIdx y ∨
      (kinserCycleIdx y + 1) % (n - 1) = kinserCycleIdx x
  · exact Or.inl (kinserElem_pair_of_cycleAdj hn D hx hy hxy hadj)
  · push Not at hadj
    exact Or.inr
      ⟨kinserElem_pair_not_specialPair_of_not_adj hn hx hy hxy hadj.1 hadj.2,
       kinserElem_pair_eq_top_of_not_adj hn D hx hy hxy hadj.1 hadj.2⟩

private lemma biSup_kinserSub_eq_top_of_card_ge_three {n : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hD : kinserConstVec ∈ D)
    {S : Finset (Fin n)} (hcard : 3 ≤ S.card) :
    (⨆ x ∈ S, kinserSub hn D x) = ⊤ := by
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
  have hxy_le : kinserSub hn D x ⊔ kinserSub hn D y ≤ ⨆ z ∈ S, kinserSub hn D z :=
    sup_le (le_biSup (kinserSub hn D) hxS) (le_biSup (kinserSub hn D) hyS)
  rcases kinserElem_pair_eq_top_or_adj hn D hx1 hy1 hxy with ⟨hsp_xy, k, hk⟩ | ⟨_, htop⟩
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
    · rw [eq_top_iff, ← kinserSub_sup_cycleAdj_eq_top hn hD k, ← hk]
      refine sup_le ?_ hxy_le
      have hzD : D ≤ kinserSub hn D z := by simp [kinserSub, hz1]
      exact hzD.trans (le_biSup (kinserSub hn D) hzS)
    · rcases kinserElem_pair_eq_top_or_adj hn D hx1 hz1 hzx.symm with ⟨hsp_xz, _, _⟩ | ⟨_, htop⟩
      · rcases kinserElem_pair_eq_top_or_adj hn D hy1 hz1 hzy.symm with ⟨hsp_yz, _, _⟩ | ⟨_, htop⟩
        · exact (kinserSpecialPair_no_triangle hn hx1 hy1 hz1 hsp_xy hsp_yz hsp_xz).elim
        · rw [eq_top_iff, ← htop]
          exact sup_le (le_biSup (kinserSub hn D) hyS) (le_biSup (kinserSub hn D) hzS)
      · rw [eq_top_iff, ← htop]
        exact sup_le (le_biSup (kinserSub hn D) hxS) (le_biSup (kinserSub hn D) hzS)
  · exact eq_top_iff.mpr (htop ▸ hxy_le)

private lemma finrank_biSup_kinserSub {n : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} (hD_const : kinserConstVec ∈ D)
    (hD_rank : Module.finrank (ZMod 2) ↥D = 2) {badPair : Finset (Fin n)}
    (hD_pair : ∀ y : Fin n, y.val ≠ 1 → ({⟨1, by omega⟩, y} : Finset (Fin n)) ≠ badPair →
      (Module.finrank (ZMod 2) ↥(D ⊔ kinserCycleSub hn (kinserCycleIdx y)) : ℝ) =
        kinserWitness n {⟨1, by omega⟩, y})
    {S : Finset (Fin n)} (hne : S ≠ badPair) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn D x) : ℝ) = kinserWitness n S := by
  by_cases hS : S = ∅
  · subst hS; rw [kinserWitness_empty]
    have hbot : (⨆ x ∈ (∅ : Finset (Fin n)), kinserSub hn D x) = ⊥ := by simp
    rw [hbot, finrank_bot, Nat.cast_zero]
  · by_cases hS1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      rw [Finset.iSup_singleton]
      by_cases hx1 : x.val = 1
      · have hsub : kinserSub hn D x = D := by simp [kinserSub, hx1]
        rw [hsub, hD_rank, show x = ⟨1, by omega⟩ from Fin.ext hx1,
          kinserWitness_singleton_one (by omega)]
        norm_num
      · have hsub : kinserSub hn D x = kinserCycleSub hn (kinserCycleIdx x) := by
          simp [kinserSub, hx1]
        rw [hsub, finrank_kinserCycleSub hn, kinserWitness_singleton_ne_one hx1]
    · by_cases hS3 : 3 ≤ S.card
      · rw [biSup_kinserSub_eq_top_of_card_ge_three hn hD_const hS3, finrank_top,
          Module.finrank_pi_fintype, kinserWitness_eq_n_of_card_ge_three hS3]
        simp
      · have hS2 : S.card = 2 := by
          have := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS); omega
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS2
        rw [Finset.iSup_insert, Finset.iSup_singleton]
        by_cases hx1 : x.val = 1
        · have hy1 : y.val ≠ 1 := fun h => hxy (Fin.ext (hx1.trans h.symm))
          have hx_eq : x = ⟨1, by omega⟩ := Fin.ext hx1
          have hsub : kinserSub hn D x ⊔ kinserSub hn D y =
              D ⊔ kinserCycleSub hn (kinserCycleIdx y) := by
            simp [kinserSub, hx1, hy1]
          rw [hsub, hx_eq]
          exact hD_pair y hy1 (hx_eq ▸ hne)
        · by_cases hy1 : y.val = 1
          · have hy_eq : y = ⟨1, by omega⟩ := Fin.ext hy1
            have hsub : kinserSub hn D x ⊔ kinserSub hn D y =
                D ⊔ kinserCycleSub hn (kinserCycleIdx x) := by
              rw [sup_comm]; simp [kinserSub, hx1, hy1]
            rw [hsub, hy_eq, Finset.pair_comm]
            exact hD_pair x hx1 (by rw [Finset.pair_comm, ← hy_eq]; exact hne)
          · rcases kinserElem_pair_eq_top_or_adj hn D hx1 hy1 hxy with
              ⟨hsp, k, hk⟩ | ⟨hnsp, htop⟩
            · rw [hk, kinserCycleSub_sup_adj_eq_ker hn k, kinserWitness_specialPair hsp]
              refine congrArg Nat.cast (Nat.eq_sub_of_add_eq
                ((Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 => ?_).trans
                  (Module.finrank_fin_fun (ZMod 2))))
              have h1 := LinearMap.congr_fun h0 (Pi.single (cycleCoord hn (k + 1)) 1)
              simp at h1
            · rw [htop, finrank_top, Module.finrank_pi_fintype,
                kinserWitness_other (by simp) (by rw [Finset.card_pair hxy]; omega) hnsp]
              simp

private lemma finrank_biSup_kinserElemSub {n : ℕ} (hn : 5 ≤ n) {S : Finset (Fin n)}
    (hne01 : S ≠ {⟨0, by omega⟩, ⟨1, by omega⟩}) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn (kinserDiagSub hn) x) : ℝ) =
      kinserWitness n S := by
  refine finrank_biSup_kinserSub hn (kinserConstVec_mem_kinserDiagSub hn)
    (finrank_kinserDiagSub hn) (fun y hy1 hy_ne => ?_) hne01
  have hy0 : y.val ≠ 0 := fun h => hy_ne (by
    rw [show y = ⟨0, by omega⟩ from Fin.ext h, Finset.pair_comm])
  have hsp : kinserSpecialPair ({⟨1, by omega⟩, y} : Finset (Fin n)) :=
    ⟨⟨1, by omega⟩, y, by dsimp; omega, rfl, Or.inl ⟨rfl, by omega⟩⟩
  rw [finrank_kinserDiagSub_sup_cycleSub hn, kinserWitness_specialPair hsp]

private lemma finrank_kinserSplitDiagSub_sup_cycleSub {n : ℕ} (hn : 5 ≤ n) {m x : Fin n}
    (hm : 2 ≤ m.val) (hx : 2 ≤ x.val) (hxm : x ≠ m) :
    Module.finrank (ZMod 2) ↥(kinserSplitDiagSub m ⊔ kinserCycleSub hn (x.val - 2)) = n - 1 := by
  rw [kinserSplitDiagSub_sup_cycleSub_eq_ker hn hm hx hxm]
  refine Nat.eq_sub_of_add_eq ((Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 => ?_).trans
    (Module.finrank_fin_fun (ZMod 2)))
  have h1 := LinearMap.congr_fun h0 (Pi.single (cycleCoord hn (x.val - 2)) 1)
  simp [Pi.single_eq_same, Pi.single_eq_of_ne (cycleCoord_ne_succ hn (x.val - 2)).symm] at h1

private lemma finrank_biSup_kinserSplitElemSub {n : ℕ} (hn : 5 ≤ n) {m : Fin n} (hm : 2 ≤ m.val)
    {S : Finset (Fin n)} (hnem : S ≠ {⟨1, by omega⟩, m}) :
    (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn (kinserSplitDiagSub m) x) : ℝ) =
      kinserWitness n S := by
  refine finrank_biSup_kinserSub hn (kinserConstVec_mem_kinserSplitDiagSub hm)
    (finrank_kinserSplitDiagSub hn hm) (fun y hy1 hy_ne => ?_) hnem
  by_cases hy0 : y.val = 0
  · have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
    have hidx : kinserCycleIdx y = n - 2 := by simp [kinserCycleIdx, hy0]
    rw [hidx, kinserSplitDiagSub_sup_cycleSub_zero_eq_top hn hm, finrank_top,
      Module.finrank_pi_fintype, hy_eq, Finset.pair_comm, kinserWitness_pair_zero_one (by omega)]
    simp
  · have hy2 : 2 ≤ y.val := by omega
    have hym : y ≠ m := fun h => hy_ne (by rw [h])
    have hidx : kinserCycleIdx y = y.val - 2 := by simp [kinserCycleIdx, hy0]
    have hsp : kinserSpecialPair ({⟨1, by omega⟩, y} : Finset (Fin n)) :=
      ⟨⟨1, by omega⟩, y, by dsimp; omega, rfl, Or.inl ⟨rfl, hy2⟩⟩
    rw [hidx, finrank_kinserSplitDiagSub_sup_cycleSub hn hm hy2 hym, kinserWitness_specialPair hsp]

private lemma card_fin_ge_two {n : ℕ} (hn : 4 ≤ n) :
    (Finset.univ.filter fun i : Fin n => 2 ≤ i.val).card = n - 2 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have heq : (Finset.univ.filter fun i : Fin n => 2 ≤ i.val) =
      Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp [Fin.ext_iff]; omega
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair hne]

private lemma subspaceRankCone_of_finrank_eq_except {n k : ℕ} (hn : 5 ≤ n)
    {D : Submodule (ZMod 2) (Fin n → ZMod 2)} {badPair : Finset (Fin n)}
    (hfin : ∀ S : Finset (Fin n), S ≠ badPair →
      (Module.finrank (ZMod 2) ↥(⨆ x ∈ S, kinserSub hn D x) : ℝ) = kinserWitness n S)
    {f : Fin k → Finset (Fin n)}
    (havoid : ∀ S : Finset (Fin k),
      (∀ j ∈ S, kinserWitness n (f j) ≠ (n : ℝ)) → S.biUnion f ≠ badPair) :
    (fun S : Finset (Fin k) => kinserWitness n (S.biUnion f)) ∈ SubspaceRankCone k := by
  classical
  let W : Fin k → Submodule (ZMod 2) (Fin n → ZMod 2) := fun j =>
    if kinserWitness n (f j) = (n : ℝ) then ⊤ else ⨆ x ∈ f j, kinserSub hn D x
  refine IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, n, W, ?_⟩
  funext S
  unfold subspaceRankVec
  by_cases htop : ∃ j ∈ S, kinserWitness n (f j) = (n : ℝ)
  · rcases htop with ⟨j, hjS, hfj⟩
    have hsup_top : (⨆ i ∈ S, W i) = ⊤ :=
      eq_top_iff.mpr <| by simpa [W, hfj] using le_biSup W hjS
    have hge : (n : ℝ) ≤ kinserWitness n (S.biUnion f) :=
      hfj ▸ (kinserWitness_isPolymatroid (by omega)).mono (Finset.subset_biUnion_of_mem f hjS)
    have hT : kinserWitness n (S.biUnion f) = (n : ℝ) :=
      le_antisymm (kinserWitness_le_n (by omega) _) hge
    rw [hsup_top, finrank_top, Module.finrank_pi_fintype, hT]
    simp
  · push Not at htop
    have hsup_eq : (⨆ i ∈ S, W i) = ⨆ x ∈ S.biUnion f, kinserSub hn D x := by
      refine le_antisymm (iSup₂_le fun j hjS => ?_) (iSup₂_le fun x hx => ?_)
      · simp only [W, htop j hjS, ↓reduceIte]
        exact iSup₂_le fun x hxf =>
          le_biSup (kinserSub hn D) (Finset.mem_biUnion.mpr ⟨j, hjS, hxf⟩)
      · rcases Finset.mem_biUnion.mp hx with ⟨j, hjS, hxf⟩
        have hle : kinserSub hn D x ≤ W j := by
          simp only [W, htop j hjS, ↓reduceIte]
          exact le_biSup (kinserSub hn D) hxf
        exact hle.trans (le_biSup W hjS)
    rw [hsup_eq]
    exact (hfin (S.biUnion f) (havoid S htop)).symm

/-- **Full `< n`-subspace realizability of `kinserWitness n`** ([Kinser2011], `arXiv:0905.1519v3`,
§3.2, Proposition 3, pp. 5–6): for every `n ≥ 5`, `k < n`, and arbitrary map
`f : Fin k → Finset (Fin n)`, the pullback `S ↦ kinserWitness n (S.biUnion f)` lies in
`SubspaceRankCone k` (realized explicitly over `ZMod 2`). -/
theorem kinserWitness_pullback_mem_subspaceRankCone_of_lt {n k : ℕ} (hn : 5 ≤ n) (hk : k < n)
    (f : Fin k → Finset (Fin n)) :
    (fun S : Finset (Fin k) => kinserWitness n (S.biUnion f)) ∈ SubspaceRankCone k := by
  classical
  have hsub_pair : ∀ {A : Finset (Fin n)} {a b : Fin n},
      a ∈ A → A ⊆ {a, b} → A ≠ {a, b} → A = {a} := by
    intro A a b ha hsub hne
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ ha⟩
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hxb
    · rfl
    · rw [Finset.mem_singleton] at hxb
      exact (hne (Finset.Subset.antisymm hsub
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (hxb ▸ hx))))).elim
  by_cases h01 : (∃ j₀ : Fin k, f j₀ = {⟨0, by omega⟩}) ∧ (∃ j₁ : Fin k, f j₁ = {⟨1, by omega⟩})
  · rcases h01 with ⟨⟨j₀, hj₀⟩, ⟨j₁, hj₁⟩⟩
    have hj01 : j₀ ≠ j₁ := fun h => by
      have h01' : ({⟨0, by omega⟩} : Finset (Fin n)) = {⟨1, by omega⟩} := by
        rw [← hj₀, ← hj₁, h]
      exact absurd (congrArg Fin.val (Finset.singleton_injective h01')) (by simp)
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 2 ≤ i.val
    let s : Finset (Fin k) := (Finset.univ.erase j₀).erase j₁
    let tag : Fin k → Fin n := fun j =>
      if h : ∃ m : Fin n, 2 ≤ m.val ∧ (f j = {m} ∨ f j = {⟨1, by omega⟩, m})
      then h.choose else ⟨0, by omega⟩
    have hs_card : (s.image tag).card < T.card := by
      have hcard_s : s.card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hcard_T : T.card = n - 2 := card_fin_ge_two (by omega)
      exact Finset.card_image_le.trans_lt (by omega)
    obtain ⟨m, hmT, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hs_card
    have hm : 2 ≤ m.val := (Finset.mem_filter.mp hmT).2
    have hmiss : ∀ j : Fin k, f j ≠ {m} ∧ f j ≠ {⟨1, by omega⟩, m} := by
      intro j
      refine not_or.mp fun hfm => ?_
      have hmem_m : m ∈ f j := by rcases hfm with h | h <;> simp [h]
      have hj0 : j ≠ j₀ := fun h => by
        rw [h, hj₀, Finset.mem_singleton] at hmem_m
        exact absurd (congrArg Fin.val hmem_m) (by dsimp; omega)
      have hj1 : j ≠ j₁ := fun h => by
        rw [h, hj₁, Finset.mem_singleton] at hmem_m
        exact absurd (congrArg Fin.val hmem_m) (by dsimp; omega)
      have hex : ∃ m' : Fin n, 2 ≤ m'.val ∧ (f j = {m'} ∨ f j = {⟨1, by omega⟩, m'}) :=
        ⟨m, hm, hfm⟩
      have htag : tag j = m := by
        have hm_in : m ∈ ({⟨1, by omega⟩, hex.choose} : Finset (Fin n)) := by
          rcases hex.choose_spec.2 with h | h
          · exact Finset.mem_insert_of_mem (h ▸ hmem_m)
          · exact h ▸ hmem_m
        simp only [tag, hex, ↓reduceDIte]
        rcases Finset.mem_insert.mp hm_in with h1 | hEq
        · exact absurd (congrArg Fin.val h1) (by dsimp; omega)
        · exact (Finset.mem_singleton.mp hEq).symm
      exact hm_not (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr
        ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩⟩, htag⟩)
    refine subspaceRankCone_of_finrank_eq_except hn
      (fun S hS => finrank_biSup_kinserSplitElemSub hn hm hS) fun S _ heq => ?_
    obtain ⟨j, hjS, hmj⟩ := Finset.mem_biUnion.mp
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m))
    have hsub : f j ⊆ {m, ⟨1, by omega⟩} := by
      rw [Finset.pair_comm]
      exact heq ▸ Finset.subset_biUnion_of_mem f hjS
    exact (hmiss j).1 (hsub_pair hmj hsub (by rw [Finset.pair_comm]; exact (hmiss j).2))
  · refine subspaceRankCone_of_finrank_eq_except hn
      (fun S hS => finrank_biSup_kinserElemSub hn hS) fun S htop heq => ?_
    obtain ⟨j₀, hj₀S, h0f⟩ := Finset.mem_biUnion.mp (heq ▸ Finset.mem_insert_self _ _)
    obtain ⟨j₁, hj₁S, h1f⟩ := Finset.mem_biUnion.mp
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsub0 : f j₀ ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} :=
      heq ▸ Finset.subset_biUnion_of_mem f hj₀S
    have hsub1 : f j₁ ⊆ {⟨1, by omega⟩, ⟨0, by omega⟩} := by
      rw [Finset.pair_comm]
      exact heq ▸ Finset.subset_biUnion_of_mem f hj₁S
    have hne0 : f j₀ ≠ {⟨0, by omega⟩, ⟨1, by omega⟩} := fun h =>
      htop j₀ hj₀S (h ▸ kinserWitness_pair_zero_one (by omega))
    have hne1 : f j₁ ≠ {⟨1, by omega⟩, ⟨0, by omega⟩} := fun h =>
      htop j₁ hj₁S (by rw [h, Finset.pair_comm]; exact kinserWitness_pair_zero_one (by omega))
    exact h01 ⟨⟨j₀, hsub_pair h0f hsub0 hne0⟩, ⟨j₁, hsub_pair h1f hsub1 hne1⟩⟩

/-- For every `n ≥ 5`, Kinser's polymatroid `kinserWitness n` satisfies Ingleton's inequality on
every four subsets `A, B, C, D : Finset (Fin n)`. -/
theorem ingleton_ineq_kinserWitness {n : ℕ} (hn : 5 ≤ n) (A B C D : Finset (Fin n)) :
    0 ≤ ingletonExpr (kinserWitness n) C D A B := by
  let f : Fin 4 → Finset (Fin n) := ![C, D, A, B]
  have hmem := kinserWitness_pullback_mem_subspaceRankCone_of_lt hn (by omega : 4 < n) f
  have hing := ingleton_ineq_subspaceRankCone hmem {2} {3} {0} {1}
  have heq :
      ingletonExpr (fun S : Finset (Fin 4) => kinserWitness n (S.biUnion f)) {0} {1} {2} {3} =
        ingletonExpr (kinserWitness n) C D A B := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo
    have h0 : ({0} : Finset (Fin 4)).biUnion f = C := by simp [f]
    have h1 : ({1} : Finset (Fin 4)).biUnion f = D := by simp [f]
    have h2 : ({2} : Finset (Fin 4)).biUnion f = A := by simp [f]
    have h3 : ({3} : Finset (Fin 4)).biUnion f = B := by simp [f]
    simp only [Finset.union_biUnion, h0, h1, h2, h3]
  rwa [heq] at hing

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

/-- **Kinser's Conical Independence Theorem** ([Kinser2011], `arXiv:0905.1519v3`, §3.2,
Proposition 3, pp. 5–6): for every `n ≥ 5`, Kinser's inequality `kinserExpr (by omega)` does not
lie in the nonnegative cone generated by all pullbacks of linear inequalities valid on
`SubspaceRankCone k` for `k < n` — in fact, no finite nonnegative combination of such pullbacks
can even bound `kinserExpr (by omega)` from below on all Shannon polymatroids `IsPolymatroid`
(ruling out both exact conical combinations and combinations modulo arbitrary Shannon inequalities),
because `kinserWitness n` is a polymatroid whose pullback along every `f : Fin k → Finset (Fin n)`
with `k < n` lies in `SubspaceRankCone k`, yet `kinserExpr (by omega) (kinserWitness n) = -1`. -/
theorem kinserExpr_not_conical_comb_of_lt {n : ℕ} (hn : 5 ≤ n) {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) (hk : ∀ j ∈ s, k j < n)
    (f : ∀ j : ι, Fin (k j) → Finset (Fin n))
    (w : ∀ j : ι, Finset (Fin (k j)) → ℝ)
    (hw : ∀ j ∈ s, ∀ g ∈ SubspaceRankCone (k j),
      0 ≤ ∑ S : Finset (Fin (k j)), w j S * g S)
    (c : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j) :
    ¬ (∀ h : Finset (Fin n) → ℝ, IsPolymatroid h →
        ∑ j ∈ s, c j * ∑ S : Finset (Fin (k j)), w j S * h (S.biUnion (f j)) ≤
          kinserExpr (by omega : 4 ≤ n) h) := by
  intro hle
  have hnonneg : 0 ≤ ∑ j ∈ s, c j * ∑ S : Finset (Fin (k j)),
      w j S * kinserWitness n (S.biUnion (f j)) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hc j hj)
      (hw j hj _ (kinserWitness_pullback_mem_subspaceRankCone_of_lt hn (hk j hj) (f j)))
  have hbound := hle (kinserWitness n) (kinserWitness_isPolymatroid (by omega))
  rw [kinserExpr_kinserWitness (by omega)] at hbound
  linarith

/-- **Single-pullback specialization of `kinserExpr_not_conical_comb_of_lt`** ([Kinser2011],
`arXiv:0905.1519v3`, §3.2, Proposition 3, pp. 5–6): for every `n ≥ 5` and `k < n`, Kinser's
inequality `kinserExpr (by omega)` does not equal the pullback along any union-preserving map
`S ↦ S.biUnion f` of any linear inequality valid on `SubspaceRankCone k`. -/
theorem kinserExpr_not_pullback_of_lt {n k : ℕ} (hn : 5 ≤ n) (hk : k < n)
    (f : Fin k → Finset (Fin n)) (w : Finset (Fin k) → ℝ)
    (hw : ∀ g ∈ SubspaceRankCone k, 0 ≤ ∑ S : Finset (Fin k), w S * g S) :
    ¬ (∀ h : Finset (Fin n) → ℝ, h ∅ = 0 →
        ∑ S : Finset (Fin k), w S * h (S.biUnion f) = kinserExpr (by omega : 4 ≤ n) h) := by
  intro heq
  refine kinserExpr_not_conical_comb_of_lt hn ({()} : Finset Unit) (fun _ => k)
    (fun _ _ => hk) (fun _ => f) (fun _ => w) (fun _ _ => hw) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun h hp => ?_)
  simpa using (heq h hp.empty_eq).le

end KinserProp3

end Cslib.Probability.PMF
