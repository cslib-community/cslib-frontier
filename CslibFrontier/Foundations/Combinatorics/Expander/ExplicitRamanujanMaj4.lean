/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.CirculantRamanujan
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Sign

import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Bipartite Ramanujan `MAJ^4` Family, `2`-Lifts, `PG(2, q)`, and Discrepancy Witnesses

This module builds on `CirculantRamanujan` to deliver an explicit bipartite Ramanujan `MAJ^4`
family, its spectral discrepancy witnesses, and its certified adversary/obstruction theorems
for depth-`4` threshold-circuit wire-bound bootstrapping past `φ = (1 + √5) / 2`:

1. **General Bipartite Bilu–Linial `2`-Lift Spectral Decomposition:**
   For any signed `{±1, 0}` biadjacency matrix `W : Matrix L R ℝ` with unsigned support
   `A : Matrix L R ℝ` (`|W i j| = A i j`), `bipartiteTwoLiftMat W` on `(L × Fin 2) × (R × Fin 2)`
   satisfies the exact Hadamard block-diagonalization identity
   `2 ‖A_hat v‖₂² = ‖A v₊‖₂² + ‖W v₋‖₂²` (`bipartiteTwoLiftMat_sqNorm_eq`).
   Consequently:
   - Jointly strictly Ramanujan `(A, W)` lifts to a strictly Ramanujan `4n`-vertex bipartite
     simple graph (`bipartiteTwoLiftGraph_isStrictRamanujan`) preserving `C_4`-freeness
     (`bipartiteTwoLiftRel_c4Free`) and full rank (`bipartiteTwoLiftMat_mulVec_injective`).
   - Instantiated on `Circ(n; {0, 1, 4})` (`9 ≤ n ≤ 31`), `circ014TwoLiftGraph n` produces
     explicit connected `C_4`-free `3`-regular strictly Ramanujan bipartite simple graphs on
     `4n` vertices (`36 ≤ 4n ≤ 124`, e.g., `64` at `n = 16`, `108` at `n = 27`, `124` at `n = 31`).
2. **Family II — Planar Difference-Set Incidence Graphs `PG(2, q)`:**
   For any `(q² + q + 1, q + 1, 1)`-difference set `D ⊆ ZMod n` with `0 ∈ D`
   (`IsPlanarDifferenceSet`), the unsigned incidence matrix satisfies `A Aᵀ = q I + J`
   (`diffSetAdjMat_mul_transpose`), giving exact `C_4`-freeness, exact `σ₂(A) = √q < 2 √q`
   (`diffSetSimpleGraph_isStrictRamanujan`), and single-matching negation norm
   `‖A - 2 I‖_{ℓ²} ≤ max (q - 1) (√q + 2)` (`diffSetSignedMat_mulVec_sqNorm_le`). Concrete
   `decide`-verified witnesses cover `PG(2, 2)` (`n = 7, d = 3`), `PG(2, 4)` (`n = 21, d = 5`
   odd, jointly Ramanujan `‖W‖ ≤ 4 = 2 √4`), and `PG(2, 5)` (`n = 31, d = 6`, strictly jointly
   Ramanujan `‖W‖ ≤ √5 + 2 < 2 √5`).
3. **Explicit Signed `±1` Bipartite Ramanujan `MAJ^4` Family (`Circuit Threshold.signature`):**
   Column-permuted layers `permColsMat (signedCirc014 n) π` preserve `W Wᵀ`, `‖W‖_{ℓ²}`,
   `C_4`-freeness, and full rank identically. Using canonical `Threshold.signature` gates
   (`signedCubicMajGate`, `ramanujanMaj4Circuit`), we construct an explicit depth-`4`
   (`depthWith thresholdCost ≤ 4`), linear-wire (`totalFanIn = 13 * n`), tie-free odd fan-in-`3`
   `MAJ^4` circuit family for every `9 ≤ n ≤ 31`.
4. **Certified Adversary / Obstruction Theorems for Coupled `MAJ^4` Restrictions:**
   - **PairRestrict Coupling Floor (`pairRestrict_activeCount_ge_of_c4Free`):** on any `C_4`-free
     `d`-regular signed layer (`d ≥ 3`), flipping 1 variable activates `d` gates while any `±1`
     perturbation of 2 distinct variables activates `≥ 2 (d - 1)` gates (`4 > 3` for `d = 3`).
   - **Exact Martingale Energy Conservation (`sum_sqNorm_signed_subset_eq`):** uniform `±1` signs
     on any `k`-subset `S` have exact expected squared discrepancy `k * d`, while our Ramanujan
     layers simultaneously enforce the uniform worst-case spectral ceiling `(2179 / 275) * k`.
   - **Golden-Ratio Coupled-LP Gap (`goldenRatio_lt_threeNine_div_twenty`):**
     `(1 + √5) / 2 < 39 / 20` and `(39 / 20)² < (3 / 2)(39 / 20) + 37 / 40`.
   - **Matched Failing Controls:** disconnected double graphs
     (`disjointDoubleGraph_not_isRamanujan`) and complete bipartite graphs
     (`completeBipartite_not_c4Free`).
   - **Scope Honesty:** this module certifies an explicit Ramanujan `MAJ^4` adversary/discrepancy
     witness family relevant to Chen–Tell wire-bound bootstrapping; it does not claim a positive
     `TC⁰` circuit separation past `φ = (1 + √5) / 2`.

## Main definitions

* `Cslib.ExplicitRamanujanMaj4.bipartiteTwoLiftRel`, `bipartiteTwoLiftMat`,
  `bipartiteTwoLiftGraph`, `circ014TwoLiftGraph`: Bilu–Linial bipartite `2`-lift constructions.
* `Cslib.ExplicitRamanujanMaj4.IsPlanarDifferenceSet`, `diffSetAdjMat`, `diffSetSignedMat`,
  `diffSetSimpleGraph`, `singerPG22`, `singerPG24`, `singerPG25`: planar difference-set family.
* `Cslib.ExplicitRamanujanMaj4.permColsMat`, `signedCubicMajGate`, `ramanujanMaj4Layer`,
  `ramanujanMaj4Circuit`: explicit depth-`4` `MAJ^4` circuit family in `Threshold.signature`.

## Main results

* `Cslib.ExplicitRamanujanMaj4.bipartiteTwoLiftMat_sqNorm_eq`,
  `Cslib.ExplicitRamanujanMaj4.bipartiteTwoLiftGraph_isStrictRamanujan`,
  `Cslib.ExplicitRamanujanMaj4.circ014TwoLiftGraph_isStrictRamanujan`: Bilu–Linial `2`-lift
  spectral transfer and explicit `4n`-vertex strictly Ramanujan family (`9 ≤ n ≤ 31`).
* `Cslib.ExplicitRamanujanMaj4.diffSetAdjMat_mul_transpose`,
  `Cslib.ExplicitRamanujanMaj4.diffSetSimpleGraph_isStrictRamanujan`,
  `Cslib.ExplicitRamanujanMaj4.diffSetSignedMat_mulVec_sqNorm_le`: `PG(2, q)` spectral theory.
* `Cslib.ExplicitRamanujanMaj4.depthWith_thresholdCost_ramanujanMaj4Circuit_le`,
  `Cslib.ExplicitRamanujanMaj4.totalFanIn_ramanujanMaj4Circuit`,
  `Cslib.ExplicitRamanujanMaj4.eval_ramanujanMaj4Circuit`: `MAJ^4` depth, wire, and semantics.
* `Cslib.ExplicitRamanujanMaj4.pairRestrict_activeCount_ge_of_c4Free`,
  `Cslib.ExplicitRamanujanMaj4.sum_sqNorm_signed_subset_eq`,
  `Cslib.ExplicitRamanujanMaj4.explicit_ramanujan_maj4_family_witness`: obstruction bounds and
  unified flagship theorem.

## References

* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*]
  [HooryLinialWigderson2006]
* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

public section

namespace Cslib.ExplicitRamanujanMaj4

open Finset Matrix Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Section 1: General Bipartite Bilu–Linial `2`-Lift Spectral Decomposition -/

section TwoLift

variable {L R : Type*}

/-- A signed real matrix `W : Matrix L R ℝ` is a `±1` signing of a `{0, 1}` relation `Adj` when
`W i j ∈ {-1, 1}` if `Adj i j` and `W i j = 0` otherwise. -/
@[expose] def IsSignedSupport (Adj : L → R → Prop) (W : Matrix L R ℝ) : Prop :=
  ∀ i j, (Adj i j → W i j = 1 ∨ W i j = -1) ∧ (¬ Adj i j → W i j = 0)

/-- Bipartite Bilu–Linial `2`-lift incidence relation on `(L × Fin 2) × (R × Fin 2)`:
`+1` edges lift in parallel (`a = b`) and `-1` edges cross fibers (`a ≠ b`). -/
@[expose] def bipartiteTwoLiftRel (W : Matrix L R ℝ) (p : L × Fin 2) (q : R × Fin 2) : Prop :=
  (W p.1 q.1 = 1 ∧ p.2 = q.2) ∨ (W p.1 q.1 = -1 ∧ p.2 ≠ q.2)

/-- Bipartite Bilu–Linial `2`-lift `{0, 1}` biadjacency matrix. -/
@[expose] noncomputable def bipartiteTwoLiftMat (W : Matrix L R ℝ) :
    Matrix (L × Fin 2) (R × Fin 2) ℝ :=
  Matrix.of fun p q => by classical exact if bipartiteTwoLiftRel W p q then 1 else 0

/-- Bipartite Bilu–Linial `2`-lift `SimpleGraph` on `(L × Fin 2) ⊕ (R × Fin 2)`. -/
@[expose] def bipartiteTwoLiftGraph (W : Matrix L R ℝ) :
    SimpleGraph ((L × Fin 2) ⊕ (R × Fin 2)) where
  Adj x y := match x, y with
    | .inl p, .inr q => bipartiteTwoLiftRel W p q
    | .inr q, .inl p => bipartiteTwoLiftRel W p q
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

private theorem bipartiteTwoLiftMat_pair_sum_diff [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ} (hW : IsSignedSupport Adj W)
    (v : R × Fin 2 → ℝ) (i : L) :
    let A : Matrix L R ℝ := Matrix.of fun a b => if Adj a b then 1 else 0
    (bipartiteTwoLiftMat W *ᵥ v) (i, 0) + (bipartiteTwoLiftMat W *ᵥ v) (i, 1) =
      (A *ᵥ fun j => v (j, 0) + v (j, 1)) i ∧
    (bipartiteTwoLiftMat W *ᵥ v) (i, 0) - (bipartiteTwoLiftMat W *ᵥ v) (i, 1) =
      (W *ᵥ fun j => v (j, 0) - v (j, 1)) i := by
  classical
  intro A
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hrow : ∀ a : Fin 2, (bipartiteTwoLiftMat W *ᵥ v) (i, a) =
      ∑ j : R, ((if bipartiteTwoLiftRel W (i, a) (j, 0) then (1 : ℝ) else 0) * v (j, 0) +
        (if bipartiteTwoLiftRel W (i, a) (j, 1) then (1 : ℝ) else 0) * v (j, 1)) := fun a => by
    simp only [Matrix.mulVec, dotProduct, bipartiteTwoLiftMat, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hrow 0, hrow 1]
  constructor
  · rw [← Finset.sum_add_distrib]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : Adj i j
    · rcases (hW i j).1 hij with h1 | hm1
      · simp [hij, bipartiteTwoLiftRel, h1, h1ne]
      · simp [hij, bipartiteTwoLiftRel, hm1, h1ne.symm]; ring
    · simp [hij, bipartiteTwoLiftRel, (hW i j).2 hij]
  · rw [← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : Adj i j
    · rcases (hW i j).1 hij with h1 | hm1
      · simp [bipartiteTwoLiftRel, h1, h1ne]
      · simp [bipartiteTwoLiftRel, hm1, h1ne.symm]
    · simp [bipartiteTwoLiftRel, (hW i j).2 hij]

/-- **Exact Hadamard Block-Diagonalization of Bipartite Bilu–Linial `2`-Lifts:**
for every `v : R × Fin 2 → ℝ`, letting `v₊ j = v (j, 0) + v (j, 1)` and
`v₋ j = v (j, 0) - v (j, 1)`,
`2 ‖A_hat v‖₂² = ‖A v₊‖₂² + ‖W v₋‖₂²`. -/
theorem bipartiteTwoLiftMat_sqNorm_eq [Fintype L] [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ} (hW : IsSignedSupport Adj W)
    (v : R × Fin 2 → ℝ) :
    let A : Matrix L R ℝ := Matrix.of fun a b => if Adj a b then 1 else 0
    2 * ∑ p : L × Fin 2, (bipartiteTwoLiftMat W *ᵥ v) p ^ 2 =
      (∑ i : L, (A *ᵥ fun j => v (j, 0) + v (j, 1)) i ^ 2) +
      (∑ i : L, (W *ᵥ fun j => v (j, 0) - v (j, 1)) i ^ 2) := by
  intro A
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hadd, hsub⟩ := bipartiteTwoLiftMat_pair_sum_diff hW v i
  rw [← hadd, ← hsub]
  ring

/-- Mean-zero spectral transfer for bipartite `2`-lifts: if `‖A u‖₂² ≤ γ² ‖u‖₂²` on mean-zero
vectors and `‖W u‖₂² ≤ γ² ‖u‖₂²` on all vectors, then `‖A_hat v‖₂² ≤ γ² ‖v‖₂²` on all mean-zero
`v : R × Fin 2 → ℝ`. -/
theorem bipartiteTwoLiftMat_ramanujan_bound [Fintype L] [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ} (hW : IsSignedSupport Adj W)
    {γ : ℝ}
    (hA : ∀ u : R → ℝ, ∑ j : R, u j = 0 →
      ∑ i : L, (∑ j : R, (if Adj i j then (1 : ℝ) else 0) * u j) ^ 2 ≤ γ ^ 2 * ∑ j : R, u j ^ 2)
    (hWbd : ∀ u : R → ℝ, ∑ i : L, (W *ᵥ u) i ^ 2 ≤ γ ^ 2 * ∑ j : R, u j ^ 2)
    {v : R × Fin 2 → ℝ} (hv : ∑ q : R × Fin 2, v q = 0) :
    ∑ p : L × Fin 2, (bipartiteTwoLiftMat W *ᵥ v) p ^ 2 ≤
      γ ^ 2 * ∑ q : R × Fin 2, v q ^ 2 := by
  let vp : R → ℝ := fun j => v (j, 0) + v (j, 1)
  let vm : R → ℝ := fun j => v (j, 0) - v (j, 1)
  have hvp0 : ∑ j : R, vp j = 0 := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, vp] using hv
  have hvnorm : 2 * ∑ q : R × Fin 2, v q ^ 2 =
      (∑ j : R, vp j ^ 2) + (∑ j : R, vm j ^ 2) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib,
      vp, vm]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlift : 2 * ∑ p : L × Fin 2, (bipartiteTwoLiftMat W *ᵥ v) p ^ 2 =
      (∑ i : L, ((Matrix.of fun a b => if Adj a b then (1 : ℝ) else 0) *ᵥ vp) i ^ 2) +
      (∑ i : L, (W *ᵥ vm) i ^ 2) := bipartiteTwoLiftMat_sqNorm_eq hW v
  have h1 : ∑ i : L, ((Matrix.of fun a b => if Adj a b then (1 : ℝ) else 0) *ᵥ vp) i ^ 2 ≤
      γ ^ 2 * ∑ j : R, vp j ^ 2 := by
    simpa [Matrix.mulVec, dotProduct] using hA vp hvp0
  have h2 := hWbd vm
  nlinarith

/-- Bipartite `2`-lifts preserve `C_4`-freeness (girth `≥ 6`). -/
theorem bipartiteTwoLiftRel_c4Free {Adj : L → R → Prop} {W : Matrix L R ℝ}
    (hW : IsSignedSupport Adj W) (hc4 : IsBipartiteC4Free Adj) :
    IsBipartiteC4Free (bipartiteTwoLiftRel W) := by
  have toAdj : ∀ p q, bipartiteTwoLiftRel W p q → Adj p.1 q.1 := fun p q h => by
    by_contra hna
    have h0 := (hW p.1 q.1).2 hna
    rcases h with ⟨h1, _⟩ | ⟨hm1, _⟩ <;> linarith
  have hfiberL : ∀ i j a₁ a₂ b, bipartiteTwoLiftRel W (i, a₁) (j, b) →
      bipartiteTwoLiftRel W (i, a₂) (j, b) → a₁ = a₂ := fun i j a₁ a₂ b h1 h2 => by
    rcases h1 with ⟨he, hb1⟩ | ⟨he, hb1⟩ <;> rcases h2 with ⟨he', hb2⟩ | ⟨he', hb2⟩
    · exact hb1.trans hb2.symm
    · linarith
    · linarith
    · fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b <;> simp_all
  have hfiberR : ∀ i j a b₁ b₂, bipartiteTwoLiftRel W (i, a) (j, b₁) →
      bipartiteTwoLiftRel W (i, a) (j, b₂) → b₁ = b₂ := fun i j a b₁ b₂ h1 h2 => by
    rcases h1 with ⟨he, hb1⟩ | ⟨he, hb1⟩ <;> rcases h2 with ⟨he', hb2⟩ | ⟨he', hb2⟩
    · exact hb1.symm.trans hb2
    · linarith
    · linarith
    · fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> simp_all
  intro p₁ p₂ hp q₁ q₂ hq ⟨h11, h12, h21, h22⟩
  by_cases hi : p₁.1 = p₂.1
  · have ha : p₁.2 ≠ p₂.2 := fun h => hp (Prod.ext hi h)
    exact ha (hfiberL p₁.1 q₁.1 p₁.2 p₂.2 q₁.2 h11 (hi ▸ h21))
  · by_cases hj : q₁.1 = q₂.1
    · have hb : q₁.2 ≠ q₂.2 := fun h => hq (Prod.ext hj h)
      exact hb (hfiberR p₁.1 q₁.1 p₁.2 q₁.2 q₂.2 h11 (hj ▸ h12))
    · exact hc4 p₁.1 p₂.1 hi q₁.1 q₂.1 hj
        ⟨toAdj _ _ h11, toAdj _ _ h12, toAdj _ _ h21, toAdj _ _ h22⟩

/-- Bipartite `2`-lifts preserve full rank: if both `A.mulVec` and `W.mulVec` are injective, then
`(bipartiteTwoLiftMat W).mulVec` is injective. -/
theorem bipartiteTwoLiftMat_mulVec_injective [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ} (hW : IsSignedSupport Adj W)
    (hAinj : Function.Injective (Matrix.of fun a b => if Adj a b then (1 : ℝ) else 0).mulVec)
    (hWinj : Function.Injective W.mulVec) :
    Function.Injective (bipartiteTwoLiftMat W).mulVec := by
  intro u v huv
  have hsub : bipartiteTwoLiftMat W *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  let A : Matrix L R ℝ := Matrix.of fun a b => if Adj a b then 1 else 0
  have hvp : A *ᵥ (fun j => (u - v) (j, 0) + (u - v) (j, 1)) = 0 := by
    funext i
    have h1 := (bipartiteTwoLiftMat_pair_sum_diff hW (u - v) i).1
    rw [hsub] at h1
    simpa [A] using h1.symm
  have hvm : W *ᵥ (fun j => (u - v) (j, 0) - (u - v) (j, 1)) = 0 := by
    funext i
    have h2 := (bipartiteTwoLiftMat_pair_sum_diff hW (u - v) i).2
    rw [hsub] at h2
    simpa using h2.symm
  have hp0 : (fun j => (u - v) (j, 0) + (u - v) (j, 1)) = 0 := hAinj (by simpa [A] using hvp)
  have hm0 : (fun j => (u - v) (j, 0) - (u - v) (j, 1)) = 0 := hWinj (by simpa using hvm)
  funext ⟨j, a⟩
  have h1 : u (j, 0) - v (j, 0) + (u (j, 1) - v (j, 1)) = 0 := congrFun hp0 j
  have h2 : u (j, 0) - v (j, 0) - (u (j, 1) - v (j, 1)) = 0 := congrFun hm0 j
  fin_cases a
  · change u (j, 0) = v (j, 0); linarith
  · change u (j, 1) = v (j, 1); linarith

private theorem bipartiteTwoLiftGraph_deg_left [Fintype L] [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ}
    [DecidableRel (bipartiteTwoLiftGraph W).Adj] (hW : IsSignedSupport Adj W) {d : ℕ}
    (hL : ∀ i : L, (univ.filter fun j : R => Adj i j).card = d) (p : L × Fin 2) :
    (bipartiteTwoLiftGraph W).degree (.inl p) = d := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : R → (L × Fin 2) ⊕ (R × Fin 2) := fun j =>
    Sum.inr (j, if W p.1 j = 1 then p.2 else 1 - p.2)
  have hset : (bipartiteTwoLiftGraph W).neighborFinset (.inl p) =
      (univ.filter fun j : R => Adj p.1 j).image f := by
    ext y; cases y with
    | inl _ => rw [SimpleGraph.mem_neighborFinset]; simp [bipartiteTwoLiftGraph, f]
    | inr q =>
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      change bipartiteTwoLiftRel W p q ↔ ∃ j ∈ univ.filter (Adj p.1), f j = Sum.inr q
      constructor
      · intro hr
        have hadj : Adj p.1 q.1 := by
          by_contra hna; have h0 := (hW p.1 q.1).2 hna
          rcases hr with ⟨h1, _⟩ | ⟨hm1, _⟩ <;> linarith
        refine ⟨q.1, mem_filter.2 ⟨mem_univ _, hadj⟩, ?_⟩
        rcases hr with ⟨h1, heq⟩ | ⟨hm1, hne⟩
        · simp only [f, h1, ↓reduceIte, heq]
        · have hne1 : W p.1 q.1 ≠ 1 := by linarith
          have hflip : 1 - p.2 = q.2 := by
            obtain ⟨_, a⟩ := p; obtain ⟨_, b⟩ := q; fin_cases a <;> fin_cases b <;> simp_all
          simp only [f, hne1, ↓reduceIte, hflip]
      · rintro ⟨j, hj, hfj⟩
        have hadj : Adj p.1 j := (mem_filter.1 hj).2
        have hq := Sum.inr.inj hfj
        rcases (hW p.1 j).1 hadj with h1 | hm1
        · left
          exact ⟨(congrArg Prod.fst hq).symm ▸ h1, by simpa [f, h1] using congrArg Prod.snd hq⟩
        · right
          have hne1 : W p.1 j ≠ 1 := by linarith
          have hsnd : 1 - p.2 = q.2 := by simpa [f, hne1] using congrArg Prod.snd hq
          exact ⟨(congrArg Prod.fst hq).symm ▸ hm1, by
            obtain ⟨_, a⟩ := p; obtain ⟨_, b⟩ := q; fin_cases a <;> fin_cases b <;> simp_all⟩
  rw [hset, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst (Sum.inr.inj h), hL p.1]

private theorem bipartiteTwoLiftGraph_deg_right [Fintype L] [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ}
    [DecidableRel (bipartiteTwoLiftGraph W).Adj] (hW : IsSignedSupport Adj W) {d : ℕ}
    (hR : ∀ j : R, (univ.filter fun i : L => Adj i j).card = d) (q : R × Fin 2) :
    (bipartiteTwoLiftGraph W).degree (.inr q) = d := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let g : L → (L × Fin 2) ⊕ (R × Fin 2) := fun i =>
    Sum.inl (i, if W i q.1 = 1 then q.2 else 1 - q.2)
  have hset : (bipartiteTwoLiftGraph W).neighborFinset (.inr q) =
      (univ.filter fun i : L => Adj i q.1).image g := by
    ext y; cases y with
    | inr _ => rw [SimpleGraph.mem_neighborFinset]; simp [bipartiteTwoLiftGraph, g]
    | inl p =>
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      change bipartiteTwoLiftRel W p q ↔ ∃ i ∈ univ.filter (fun i => Adj i q.1), g i = Sum.inl p
      constructor
      · intro hr
        have hadj : Adj p.1 q.1 := by
          by_contra hna; have h0 := (hW p.1 q.1).2 hna
          rcases hr with ⟨h1, _⟩ | ⟨hm1, _⟩ <;> linarith
        refine ⟨p.1, mem_filter.2 ⟨mem_univ _, hadj⟩, ?_⟩
        rcases hr with ⟨h1, heq⟩ | ⟨hm1, hne⟩
        · simp only [g, h1, ↓reduceIte, ← heq]
        · have hne1 : W p.1 q.1 ≠ 1 := by linarith
          have hflip : 1 - q.2 = p.2 := by
            obtain ⟨_, a⟩ := p; obtain ⟨_, b⟩ := q; fin_cases a <;> fin_cases b <;> simp_all
          simp only [g, hne1, ↓reduceIte, hflip]
      · rintro ⟨i, hi, hgi⟩
        have hadj : Adj i q.1 := (mem_filter.1 hi).2
        have hp := Sum.inl.inj hgi
        rcases (hW i q.1).1 hadj with h1 | hm1
        · left
          exact ⟨(congrArg Prod.fst hp).symm ▸ h1,
            by simpa [g, h1] using (congrArg Prod.snd hp).symm⟩
        · right
          have hne1 : W i q.1 ≠ 1 := by linarith
          have hsnd : 1 - q.2 = p.2 := by simpa [g, hne1] using congrArg Prod.snd hp
          exact ⟨(congrArg Prod.fst hp).symm ▸ hm1, by
            obtain ⟨_, a⟩ := p; obtain ⟨_, b⟩ := q; fin_cases a <;> fin_cases b <;> simp_all⟩
  rw [hset, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst (Sum.inl.inj h), hR q.1]

/-- Degree preservation for bipartite `2`-lifts. -/
theorem bipartiteTwoLiftGraph_isRegularOfDegree [Fintype L] [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ}
    [DecidableRel (bipartiteTwoLiftGraph W).Adj] (hW : IsSignedSupport Adj W) {d : ℕ}
    (hL : ∀ i : L, (univ.filter fun j : R => Adj i j).card = d)
    (hR : ∀ j : R, (univ.filter fun i : L => Adj i j).card = d) :
    (bipartiteTwoLiftGraph W).IsRegularOfDegree d := fun x => by
  cases x with
  | inl p => exact bipartiteTwoLiftGraph_deg_left hW hL p
  | inr q => exact bipartiteTwoLiftGraph_deg_right hW hR q

/-- **Strict Ramanujan `2`-Lift Transfer:** if `A` and `W` both satisfy the strict spectral bound
`γ < 2 √(d - 1)`, then `bipartiteTwoLiftGraph W` satisfies `IsStrictRamanujanBipartite · d`. -/
theorem bipartiteTwoLiftGraph_isStrictRamanujan [Fintype L] [Fintype R]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ}
    [DecidableRel (bipartiteTwoLiftGraph W).Adj] (hW : IsSignedSupport Adj W) {d : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < 2 * Real.sqrt ((d : ℝ) - 1))
    (hL : ∀ i : L, (univ.filter fun j : R => Adj i j).card = d)
    (hR : ∀ j : R, (univ.filter fun i : L => Adj i j).card = d)
    (hA : ∀ u : R → ℝ, ∑ j : R, u j = 0 →
      ∑ i : L, (∑ j : R, (if Adj i j then (1 : ℝ) else 0) * u j) ^ 2 ≤ γ ^ 2 * ∑ j : R, u j ^ 2)
    (hWbd : ∀ u : R → ℝ, ∑ i : L, (W *ᵥ u) i ^ 2 ≤ γ ^ 2 * ∑ j : R, u j ^ 2) :
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (bipartiteTwoLiftGraph W) d := by
  classical
  refine isStrictRamanujanBipartite_of_biadj_bound (bipartiteTwoLiftRel W) hγ0 hγ_lt
    (bipartiteTwoLiftGraph W) (fun x y => by cases x <;> cases y <;> rfl)
    (bipartiteTwoLiftGraph_isRegularOfDegree hW hL hR) fun v hv => ?_
  simpa [bipartiteTwoLiftMat, Matrix.mulVec, dotProduct] using
    bipartiteTwoLiftMat_ramanujan_bound hW hA hWbd hv

/-- Explicit `4n`-vertex bipartite Bilu–Linial `2`-lift of `Circ(n; {0, 1, 4})`. -/
abbrev circ014TwoLiftGraph (n : ℕ) [NeZero n] :
    SimpleGraph ((ZMod n × Fin 2) ⊕ (ZMod n × Fin 2)) :=
  bipartiteTwoLiftGraph (signedCirc014 n)

theorem signedCirc014_isSignedSupport {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    IsSignedSupport (circ014Rel n) (signedCirc014 n) := by
  intro i j
  have habs := abs_signedCirc014_eq_unsignedCirc014 hn i j
  rw [unsignedCirc014_apply_of_five_le hn] at habs
  constructor
  · intro h; simp only [h, ↓reduceIte] at habs; exact (abs_eq (by norm_num)).1 habs
  · intro h; simp only [h, ↓reduceIte] at habs; exact abs_eq_zero.1 habs

private theorem circ014Rel_row_col_card {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    (∀ i : ZMod n, (univ.filter fun j : ZMod n => circ014Rel n i j).card = 3) ∧
    (∀ j : ZMod n, (univ.filter fun i : ZMod n => circ014Rel n i j).card = 3) := by
  have hreg := circ014SimpleGraph_isRegularOfDegree hn5
  constructor
  · intro i
    have h1 := hreg (.inl i)
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hcard : ((circ014SimpleGraph n).neighborFinset (.inl i)).card =
        (univ.filter fun j : ZMod n => circ014Rel n i j).card := by
      have himg : (circ014SimpleGraph n).neighborFinset (.inl i) =
          (univ.filter fun j : ZMod n => circ014Rel n i j).image Sum.inr := by
        ext y; cases y with
        | inl _ => rw [SimpleGraph.mem_neighborFinset]; simp [circ014SimpleGraph]
        | inr j => rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]; simp [circ014SimpleGraph]
      rw [himg, Finset.card_image_of_injective _ Sum.inr_injective]
    omega
  · intro j
    have h1 := hreg (.inr j)
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hcard : ((circ014SimpleGraph n).neighborFinset (.inr j)).card =
        (univ.filter fun i : ZMod n => circ014Rel n i j).card := by
      have himg : (circ014SimpleGraph n).neighborFinset (.inr j) =
          (univ.filter fun i : ZMod n => circ014Rel n i j).image Sum.inl := by
        ext y; cases y with
        | inr _ => rw [SimpleGraph.mem_neighborFinset]; simp [circ014SimpleGraph]
        | inl i => rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]; simp [circ014SimpleGraph]
      rw [himg, Finset.card_image_of_injective _ Sum.inl_injective]
    omega

/-- **Explicit `4n`-Vertex Strictly Ramanujan `2`-Lift Family (`9 ≤ n ≤ 31`):**
for all `5 ≤ n ≤ 31`, `circ014TwoLiftGraph n` on `4n` vertices is strictly Ramanujan, connected,
and (for `9 ≤ n`) `C_4`-free with full rank `2n`. -/
theorem circ014TwoLiftGraph_isStrictRamanujan {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn31 : n ≤ 31)
    [DecidableRel (circ014TwoLiftGraph n).Adj] :
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph n) 3 := by
  have hS := signedCirc014_isSignedSupport hn5
  obtain ⟨hL, hR⟩ := circ014Rel_row_col_card hn5
  refine bipartiteTwoLiftGraph_isStrictRamanujan hS (γ := Real.sqrt (8 - 106755 / 5764801))
    (by positivity)
    (by rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]; exact sqrt_eight_sub_gap_lt_two_mul_sqrt_two)
    hL hR (fun u hu => circ014Rel_biadj_sqNorm_le hn5 hn31 hu) fun u => ?_
  rw [Real.sq_sqrt (by norm_num)]
  have h1 := signedCirc014_mulVec_sqNorm_le u
  have hnn : 0 ≤ ∑ j : ZMod n, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem circ014TwoLiftGraph_connected {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hn31 : n ≤ 31) :
    (circ014TwoLiftGraph n).Connected := by
  classical
  exact Cslib.Ramanujan.connected_of_isRamanujanBipartite (circ014TwoLiftGraph n) (by omega)
    (isRamanujanBipartite_of_isStrictRamanujan (circ014TwoLiftGraph_isStrictRamanujan hn5 hn31))

end TwoLift

/-! ### Section 2: Family II — Planar Difference-Set Incidence Graphs `PG(2, q)` -/

section PlanarDifferenceSet

/-- A finite set `D ⊆ ZMod n` is a **planar `(q² + q + 1, q + 1, 1)`-difference set** (`PG(2, q)`)
containing `0` if `|D| = q + 1`, `0 ∈ D`, and every nonzero `r ∈ ZMod n` has a unique difference
representation `a - b = r` with `a, b ∈ D`. -/
@[expose] def IsPlanarDifferenceSet {n : ℕ} (D : Finset (ZMod n)) (q : ℕ) : Prop :=
  n = q ^ 2 + q + 1 ∧ D.card = q + 1 ∧ (0 : ZMod n) ∈ D ∧
    ∀ r : ZMod n, r ≠ 0 → (D.filter fun a => a - r ∈ D).card = 1

/-- Bipartite incidence relation `j - i ∈ D` of a cyclic difference set `D ⊆ ZMod n`. -/
@[expose] def diffSetRel {n : ℕ} (D : Finset (ZMod n)) (i j : ZMod n) : Prop :=
  j - i ∈ D

instance instDecidableRelDiffSetRel {n : ℕ} (D : Finset (ZMod n)) :
    DecidableRel (diffSetRel D) := fun i j => inferInstanceAs (Decidable (j - i ∈ D))

/-- Unsigned incidence matrix `A_D` of a difference set `D ⊆ ZMod n`. -/
@[expose] def diffSetAdjMat {n : ℕ} (D : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j => if j - i ∈ D then 1 else 0

/-- Single-matching signed incidence matrix `W_D = A_D - 2 I_n` (negating the diagonal matching
when `0 ∈ D`). -/
@[expose] def diffSetSignedMat {n : ℕ} (D : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) ℝ :=
  diffSetAdjMat D - (2 : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ)

/-- Bipartite simple graph on `ZMod n ⊕ ZMod n` associated to `D`. -/
@[expose] def diffSetSimpleGraph {n : ℕ} (D : Finset (ZMod n)) : SimpleGraph (ZMod n ⊕ ZMod n) where
  Adj x y := match x, y with
    | .inl i, .inr j => diffSetRel D i j
    | .inr j, .inl i => diffSetRel D i j
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance instDecidableRelDiffSetSimpleGraph {n : ℕ} (D : Finset (ZMod n)) :
    DecidableRel (diffSetSimpleGraph D).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [diffSetSimpleGraph] <;> infer_instance

/-- Exact Gram identity `A_D A_Dᵀ = q I_n + J_n` for any planar difference set `PG(2, q)`. -/
theorem diffSetAdjMat_mul_transpose {n q : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsPlanarDifferenceSet D q) :
    diffSetAdjMat D * (diffSetAdjMat D)ᵀ =
      (q : ℝ) • (1 : Matrix (ZMod n) (ZMod n) ℝ) + Matrix.of fun _ _ => (1 : ℝ) := by
  rcases hD with ⟨_, hcard, _, hdiff⟩
  ext i j
  simp only [Matrix.mul_apply, diffSetAdjMat, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]
  have hsum : (∑ k : ZMod n, if k - j ∈ D then if k - i ∈ D then (1 : ℝ) else 0 else 0) =
      ((univ.filter fun k : ZMod n => k - i ∈ D ∧ k - j ∈ D).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k - i ∈ D <;> by_cases h2 : k - j ∈ D <;> simp [h1, h2]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    have heq : (univ.filter fun k : ZMod n => k - i ∈ D ∧ k - i ∈ D).card = D.card := by
      have hbi : (univ.filter fun k : ZMod n => k - i ∈ D ∧ k - i ∈ D) =
          D.image (fun d => d + i) := by
        ext k; simp only [mem_filter, mem_univ, true_and, and_self, mem_image]
        exact ⟨fun hk => ⟨k - i, hk, sub_add_cancel k i⟩,
          fun ⟨d, hd, hdk⟩ => by rw [← hdk, add_sub_cancel_right]; exact hd⟩
      rw [hbi, Finset.card_image_of_injective _ (add_left_injective i)]
    rw [heq, hcard]; simp
  · have hne : j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hij)
    have heq : (univ.filter fun k : ZMod n => k - i ∈ D ∧ k - j ∈ D).card =
        (D.filter fun a => a - (j - i) ∈ D).card := by
      have hbi : (univ.filter fun k : ZMod n => k - i ∈ D ∧ k - j ∈ D) =
          (D.filter fun a => a - (j - i) ∈ D).image (fun a => a + i) := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨hki, hkj⟩
          refine ⟨k - i, ⟨hki, ?_⟩, sub_add_cancel k i⟩
          have : k - i - (j - i) = k - j := by ring
          rwa [this]
        · rintro ⟨a, ⟨ha, har⟩, rfl⟩
          refine ⟨by simpa using ha, ?_⟩
          have : a + i - j = a - (j - i) := by ring
          rwa [this]
      rw [hbi, Finset.card_image_of_injective _ (add_left_injective i)]
    rw [heq, hdiff (j - i) hne]; simp [hij]

/-- Every planar difference set incidence graph is `C_4`-free (girth `≥ 6`). -/
theorem diffSetRel_c4Free {n q : ℕ} {D : Finset (ZMod n)}
    (hD : IsPlanarDifferenceSet D q) :
    IsBipartiteC4Free (diffSetRel D) := by
  intro u₁ u₂ hu v₁ v₂ hv ⟨h11, h12, h21, h22⟩
  have hne : u₂ - u₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have hcard1 := hD.2.2.2 (u₂ - u₁) hne
  have hm1 : v₁ - u₁ ∈ D.filter (fun a => a - (u₂ - u₁) ∈ D) := by
    rw [mem_filter]
    refine ⟨h11, ?_⟩
    rw [show v₁ - u₁ - (u₂ - u₁) = v₁ - u₂ by ring]
    exact h21
  have hm2 : v₂ - u₁ ∈ D.filter (fun a => a - (u₂ - u₁) ∈ D) := by
    rw [mem_filter]
    refine ⟨h12, ?_⟩
    rw [show v₂ - u₁ - (u₂ - u₁) = v₂ - u₂ by ring]
    exact h22
  have heq := Finset.card_le_one.1 hcard1.le _ hm1 _ hm2
  exact hv (sub_left_inj.1 heq)

/-- Exact second singular value `‖A_D v‖₂² = q ‖v‖₂²` on mean-zero vectors for `PG(2, q)`. -/
theorem diffSetAdjMat_mulVec_sqNorm_of_sum_zero {n q : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsPlanarDifferenceSet D q) {v : ZMod n → ℝ} (hv : ∑ j : ZMod n, v j = 0) :
    ∑ i : ZMod n, (diffSetAdjMat D *ᵥ v) i ^ 2 = (q : ℝ) * ∑ j : ZMod n, v j ^ 2 := by
  have hcomm : (diffSetAdjMat D)ᵀ * diffSetAdjMat D = diffSetAdjMat D * (diffSetAdjMat D)ᵀ := by
    ext a b
    simp only [Matrix.mul_apply, diffSetAdjMat, Matrix.transpose_apply, Matrix.of_apply, mul_boole]
    let e : ZMod n ≃ ZMod n :=
      { toFun := fun k => a + b - k
        invFun := fun k => a + b - k
        left_inv := fun k => by ring
        right_inv := fun k => by ring }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k - b = a - k := by dsimp [e]; ring
    have h2 : e k - a = b - k := by dsimp [e]; ring
    by_cases ha : a - k ∈ D <;> by_cases hb : b - k ∈ D <;> simp [h1, h2, ha, hb]
  have hquad : ∑ i : ZMod n, (diffSetAdjMat D *ᵥ v) i ^ 2 =
      v ⬝ᵥ ((diffSetAdjMat D * (diffSetAdjMat D)ᵀ) *ᵥ v) := by
    rw [← hcomm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [hquad, diffSetAdjMat_mul_transpose hD, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hJ : v ⬝ᵥ ((Matrix.of fun _ _ : ZMod n => (1 : ℝ)) *ᵥ v) = 0 := by
    simp [dotProduct, Matrix.mulVec, hv]
  rw [hJ, add_zero]
  simp [dotProduct, sq]

/-- Every `PG(2, q)` (`q ≥ 1`) bipartite incidence graph is **strictly Ramanujan**
(`σ₂ = √q < 2 √q`). -/
theorem diffSetSimpleGraph_isStrictRamanujan {n q : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hq : 1 ≤ q) (hD : IsPlanarDifferenceSet D q) :
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (diffSetSimpleGraph D) (q + 1) := by
  have hreg : (diffSetSimpleGraph D).IsRegularOfDegree (q + 1) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases x with
    | inl i =>
      have himg : (diffSetSimpleGraph D).neighborFinset (.inl i) =
          D.image fun d => Sum.inr (d + i) := by
        ext y; cases y with
        | inl _ => rw [SimpleGraph.mem_neighborFinset]; simp [diffSetSimpleGraph]
        | inr j =>
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
          exact ⟨fun h => ⟨j - i, h, by congr 1; ring⟩, fun ⟨d, hd, hdj⟩ => by
            have h1 := Sum.inr.inj hdj
            change j - i ∈ D; rw [← h1, add_sub_cancel_right]; exact hd⟩
      rw [himg, Finset.card_image_of_injective _ fun _ _ h =>
        add_right_cancel (Sum.inr.inj h), hD.2.1]
    | inr j =>
      have himg : (diffSetSimpleGraph D).neighborFinset (.inr j) =
          D.image fun d => Sum.inl (j - d) := by
        ext y; cases y with
        | inr _ => rw [SimpleGraph.mem_neighborFinset]; simp [diffSetSimpleGraph]
        | inl i =>
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
          exact ⟨fun h => ⟨j - i, h, by congr 1; ring⟩, fun ⟨d, hd, hdi⟩ => by
            have h1 := Sum.inl.inj hdi
            change j - i ∈ D; rw [← h1, sub_sub_cancel]; exact hd⟩
      rw [himg, Finset.card_image_of_injective _ fun _ _ h =>
        sub_right_inj.1 (Sum.inl.inj h), hD.2.1]
  refine isStrictRamanujanBipartite_of_biadj_bound (diffSetRel D) (γ := Real.sqrt q)
    (Real.sqrt_nonneg _) ?_ (diffSetSimpleGraph D) (fun x y => by cases x <;> cases y <;> rfl)
    hreg fun v hv => ?_
  · have hqpos : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
    have hsub : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
    rw [hsub]; linarith
  · rw [Real.sq_sqrt (Nat.cast_nonneg q)]
    exact (diffSetAdjMat_mulVec_sqNorm_of_sum_zero hD hv).le

private theorem diffSetSignedMat_row_col_sums {n q : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsPlanarDifferenceSet D q) :
    (∀ i : ZMod n, (diffSetAdjMat D *ᵥ fun _ => (1 : ℝ)) i = (q : ℝ) + 1) ∧
    (∀ j : ZMod n, ∑ i : ZMod n, diffSetAdjMat D i j = (q : ℝ) + 1) := by
  constructor
  · intro i
    simp only [Matrix.mulVec, dotProduct, diffSetAdjMat, Matrix.of_apply, mul_one, Finset.sum_boole]
    have hbi : (univ.filter fun j : ZMod n => j - i ∈ D) = D.image (fun d => d + i) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hj => ⟨j - i, hj, sub_add_cancel j i⟩,
        fun ⟨d, hd, hdj⟩ => by rw [← hdj, add_sub_cancel_right]; exact hd⟩
    rw [hbi, Finset.card_image_of_injective _ (add_left_injective i), hD.2.1]; push_cast; ring
  · intro j
    simp only [diffSetAdjMat, Matrix.of_apply, Finset.sum_boole]
    have hbi : (univ.filter fun i : ZMod n => j - i ∈ D) = D.image (fun d => j - d) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hi => ⟨j - i, hi, sub_sub_cancel j i⟩,
        fun ⟨d, hd, hdi⟩ => by rw [← hdi, sub_sub_cancel]; exact hd⟩
    rw [hbi, Finset.card_image_of_injective _ sub_right_injective, hD.2.1]; push_cast; ring

private theorem diffSetSignedMat_meanZero_sqNorm_le {n q : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsPlanarDifferenceSet D q) {u : ZMod n → ℝ} (hu0 : ∑ j : ZMod n, u j = 0) :
    ∑ i : ZMod n, (diffSetSignedMat D *ᵥ u) i ^ 2 ≤
      (Real.sqrt q + 2) ^ 2 * ∑ j : ZMod n, u j ^ 2 := by
  have hAu := diffSetAdjMat_mulVec_sqNorm_of_sum_zero hD hu0
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => |((diffSetAdjMat D *ᵥ u) i)|) (fun i => |u i|)
  simp only [sq_abs] at hcs
  have hinner : ∑ i : ZMod n, (diffSetAdjMat D *ᵥ u) i * (-2 * u i) ≤
      2 * Real.sqrt q * ∑ j : ZMod n, u j ^ 2 := by
    calc ∑ i : ZMod n, (diffSetAdjMat D *ᵥ u) i * (-2 * u i)
        ≤ ∑ i : ZMod n, 2 * (|(diffSetAdjMat D *ᵥ u) i| * |u i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := neg_abs_le ((diffSetAdjMat D *ᵥ u) i * u i)
          rw [abs_mul] at h1; linarith
      _ = 2 * ∑ i : ZMod n, |(diffSetAdjMat D *ᵥ u) i| * |u i| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.sqrt (∑ i : ZMod n, (diffSetAdjMat D *ᵥ u) i ^ 2) *
            Real.sqrt (∑ i : ZMod n, u i ^ 2)) := by gcongr
      _ = 2 * Real.sqrt q * ∑ j : ZMod n, u j ^ 2 := by
          rw [hAu, Real.sqrt_mul (Nat.cast_nonneg q)]
          have hu_nn : 0 ≤ ∑ j : ZMod n, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [mul_assoc (Real.sqrt q), Real.mul_self_sqrt hu_nn]; ring
  have hexp : ∑ i : ZMod n, (diffSetSignedMat D *ᵥ u) i ^ 2 =
      (∑ i : ZMod n, (diffSetAdjMat D *ᵥ u) i ^ 2) +
      2 * (∑ i : ZMod n, (diffSetAdjMat D *ᵥ u) i * (-2 * u i)) +
      4 * ∑ j : ZMod n, u j ^ 2 := by
    have hpt : ∀ i : ZMod n, (diffSetSignedMat D *ᵥ u) i ^ 2 =
        (diffSetAdjMat D *ᵥ u) i ^ 2 + 2 * ((diffSetAdjMat D *ᵥ u) i * (-2 * u i)) +
        4 * u i ^ 2 := fun i => by
      simp only [diffSetSignedMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs : (Real.sqrt q + 2) ^ 2 = (q : ℝ) + 4 * Real.sqrt q + 4 := by
    have hq_sq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    linarith [show (Real.sqrt q + 2) ^ 2 = Real.sqrt q ^ 2 + 4 * Real.sqrt q + 4 by ring]
  rw [hexp, hAu, hrhs]
  linarith [show ((q : ℝ) + 4 * Real.sqrt q + 4) * ∑ j : ZMod n, u j ^ 2 =
    (q : ℝ) * ∑ j : ZMod n, u j ^ 2 + 2 * (2 * Real.sqrt q * ∑ j : ZMod n, u j ^ 2) +
    4 * ∑ j : ZMod n, u j ^ 2 by ring]

/-- **Signed Norm Bound for Single-Matching Negated `PG(2, q)` (`W = A_D - 2 I_n`):**
`‖W_D v‖₂² ≤ (max (q - 1) (√q + 2))² ‖v‖₂²` for all `v : ZMod n → ℝ`. -/
theorem diffSetSignedMat_mulVec_sqNorm_le {n q : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hq : 1 ≤ q) (hD : IsPlanarDifferenceSet D q) (v : ZMod n → ℝ) :
    ∑ i : ZMod n, (diffSetSignedMat D *ᵥ v) i ^ 2 ≤
      max ((q : ℝ) - 1) (Real.sqrt q + 2) ^ 2 * ∑ j : ZMod n, v j ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨hrowA, hcolA⟩ := diffSetSignedMat_row_col_sums hD
  let c : ℝ := (∑ j : ZMod n, v j) / (n : ℝ)
  let u : ZMod n → ℝ := fun j => v j - c
  have hu0 : ∑ j : ZMod n, u j = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, c, mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hW_const : ∀ i : ZMod n, (diffSetSignedMat D *ᵥ fun _ => c) i = ((q : ℝ) - 1) * c := by
    intro i
    have h1 : (diffSetAdjMat D *ᵥ fun _ => c) i = c * ((q : ℝ) + 1) := by
      rw [show (fun _ : ZMod n => c) = c • (fun _ : ZMod n => (1 : ℝ)) by ext; simp,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hrowA]
    simp only [diffSetSignedMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1]; ring
  have hWu0 : ∑ i : ZMod n, (diffSetSignedMat D *ᵥ u) i = 0 := by
    have hAu : ∑ i : ZMod n, (diffSetAdjMat D *ᵥ u) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      calc ∑ j : ZMod n, ∑ i : ZMod n, diffSetAdjMat D i j * u j
          = ∑ j : ZMod n, ((q : ℝ) + 1) * u j :=
            Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hcolA, mul_comm]
        _ = ((q : ℝ) + 1) * ∑ j : ZMod n, u j := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hu0, mul_zero]
    simp only [diffSetSignedMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hAu, hu0, mul_zero, sub_zero]
  have hsplit_v : ∑ j : ZMod n, v j ^ 2 = (n : ℝ) * c ^ 2 + ∑ j : ZMod n, u j ^ 2 := by
    have hv_eq : ∀ j : ZMod n, v j ^ 2 = c ^ 2 + 2 * c * u j + u j ^ 2 := fun j => by
      dsimp [u]; ring
    simp only [hv_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.mul_sum, hu0, mul_zero, add_zero]
  have hsplit_Wv : ∑ i : ZMod n, (diffSetSignedMat D *ᵥ v) i ^ 2 =
      ((q : ℝ) - 1) ^ 2 * ((n : ℝ) * c ^ 2) + ∑ i : ZMod n, (diffSetSignedMat D *ᵥ u) i ^ 2 := by
    have hWv : ∀ i : ZMod n, (diffSetSignedMat D *ᵥ v) i =
        ((q : ℝ) - 1) * c + (diffSetSignedMat D *ᵥ u) i := fun i => by
      have hv_add : v = (fun _ => c) + u := by funext j; simp [u]
      rw [hv_add, Matrix.mulVec_add, Pi.add_apply, hW_const]
    have hsq : ∀ i : ZMod n, (diffSetSignedMat D *ᵥ v) i ^ 2 =
        ((q : ℝ) - 1) ^ 2 * c ^ 2 + 2 * (((q : ℝ) - 1) * c) * (diffSetSignedMat D *ᵥ u) i +
        (diffSetSignedMat D *ᵥ u) i ^ 2 := fun i => by rw [hWv]; ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.mul_sum, hWu0, mul_zero, add_zero]; ring
  have hWu_bd := diffSetSignedMat_meanZero_sqNorm_le hD hu0
  set M : ℝ := max ((q : ℝ) - 1) (Real.sqrt q + 2)
  have hM1 : ((q : ℝ) - 1) ^ 2 ≤ M ^ 2 := by
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    exact pow_le_pow_left₀ hq1 (le_max_left _ _) 2
  have hM2 : (Real.sqrt q + 2) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  rw [hsplit_Wv, hsplit_v, mul_add]
  have hnc_nn : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
  have hu_nn : 0 ≤ ∑ j : ZMod n, u j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- Concrete Singer difference set `PG(2, 2)` (`n = 7, d = 3`, Heawood graph). -/
@[expose] def singerPG22 : Finset (ZMod 7) := {0, 1, 3}

/-- Concrete Singer difference set `PG(2, 4)` (`n = 21, d = 5` odd, jointly Ramanujan). -/
@[expose] def singerPG24 : Finset (ZMod 21) := {0, 1, 4, 14, 16}

/-- Concrete Singer difference set `PG(2, 5)` (`n = 31, d = 6`, strictly jointly Ramanujan). -/
@[expose] def singerPG25 : Finset (ZMod 31) := {0, 1, 3, 8, 12, 18}

theorem singerPG22_isPlanarDifferenceSet : IsPlanarDifferenceSet singerPG22 2 := by
  unfold IsPlanarDifferenceSet; decide

theorem singerPG24_isPlanarDifferenceSet : IsPlanarDifferenceSet singerPG24 4 := by
  unfold IsPlanarDifferenceSet; decide

theorem singerPG25_isPlanarDifferenceSet : IsPlanarDifferenceSet singerPG25 5 := by
  unfold IsPlanarDifferenceSet; decide

/-- `PG(2, 4)` (`n = 21, d = 5` odd) single-matching negation achieves
`‖W‖_{ℓ²} ≤ 4 = 2 √(5 - 1)`. -/
theorem singerPG24_signed_ramanujan (v : ZMod 21 → ℝ) :
    ∑ i : ZMod 21, (diffSetSignedMat singerPG24 *ᵥ v) i ^ 2 ≤
      16 * ∑ j : ZMod 21, v j ^ 2 := by
  have h := diffSetSignedMat_mulVec_sqNorm_le (by omega) singerPG24_isPlanarDifferenceSet v
  push_cast at h
  have hmax : max ((4 : ℝ) - 1) (Real.sqrt 4 + 2) = 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hmax] at h
  norm_num at h
  exact h

end PlanarDifferenceSet

/-! ### Section 3: Explicit Signed `±1` Bipartite Ramanujan `MAJ^4` Circuit Family -/

section ExplicitMaj4Circuit

/-- Column-permuted matrix `(permColsMat M π)_{i, j} = M_{i, π j}`. -/
@[expose] def permColsMat {L R : Type*} (M : Matrix L R ℝ) (π : Equiv.Perm R) : Matrix L R ℝ :=
  Matrix.of fun i j => M i (π j)

theorem permColsMat_mul_transpose {L R : Type*} [Fintype R] (M : Matrix L R ℝ)
    (π : Equiv.Perm R) :
    permColsMat M π * (permColsMat M π)ᵀ = M * Mᵀ := by
  ext i j
  simp only [Matrix.mul_apply, permColsMat, Matrix.transpose_apply, Matrix.of_apply]
  exact Fintype.sum_equiv π (fun k => M i (π k) * M j (π k)) (fun k => M i k * M j k) fun _ => rfl

/-- Column permutation preserves the `ℓ²` operator norm of `signedCirc014 n`. -/
theorem l2_opNorm_permCols_signedCirc014_le {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    ‖permColsMat (signedCirc014 n) π‖ ≤ Real.sqrt (2179 / 275) := by
  refine Matrix.l2_opNorm_le_of_bilinear _ (Real.sqrt_nonneg _) fun p q => ?_
  have h1 : ∑ i : ZMod n, ∑ j : ZMod n, p i * permColsMat (signedCirc014 n) π i j * q j =
      ∑ i : ZMod n, ∑ j : ZMod n, p i * signedCirc014 n i j * q (π.symm j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_equiv π _ _ fun j => by simp [permColsMat]
  have hq : ∑ j : ZMod n, q (π.symm j) ^ 2 = ∑ j : ZMod n, q j ^ 2 :=
    Fintype.sum_equiv π.symm (fun j => q (π.symm j) ^ 2) (fun j => q j ^ 2) fun _ => rfl
  rw [h1]
  calc |∑ i : ZMod n, ∑ j : ZMod n, p i * signedCirc014 n i j * q (π.symm j)|
      ≤ ‖signedCirc014 n‖ * Real.sqrt (∑ i : ZMod n, p i ^ 2) *
          Real.sqrt (∑ j : ZMod n, q (π.symm j) ^ 2) :=
        Matrix.abs_sum_mul_le_l2_opNorm (signedCirc014 n) p (fun j => q (π.symm j))
    _ ≤ Real.sqrt (2179 / 275) * Real.sqrt (∑ i : ZMod n, p i ^ 2) *
          Real.sqrt (∑ j : ZMod n, q j ^ 2) := by
        rw [hq]; gcongr; exact l2_opNorm_signedCirc014_le

/-- Column permutation preserves signed rectangle discrepancy `≤ √(2179 / 275) √|U| √|V|`. -/
theorem abs_sum_sum_permCols_signedCirc014_le {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n))
    (U V : Finset (ZMod n)) :
    |∑ i ∈ U, ∑ j ∈ V, permColsMat (signedCirc014 n) π i j| ≤
      Real.sqrt (2179 / 275) * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) := by
  calc |∑ i ∈ U, ∑ j ∈ V, permColsMat (signedCirc014 n) π i j|
      ≤ ‖permColsMat (signedCirc014 n) π‖ * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) :=
        Matrix.abs_sum_sum_le_l2_opNorm _ U V
    _ ≤ Real.sqrt (2179 / 275) * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ) := by
        gcongr; exact l2_opNorm_permCols_signedCirc014_le π

/-- Column permutation preserves `C_4`-freeness. -/
theorem permCols_c4Free {L R : Type*} {Adj : L → R → Prop} (π : Equiv.Perm R)
    (hc4 : IsBipartiteC4Free Adj) :
    IsBipartiteC4Free (fun i j => Adj i (π j)) := fun u₁ u₂ hu v₁ v₂ hv h =>
  hc4 u₁ u₂ hu (π v₁) (π v₂) (fun heq => hv (π.injective heq)) h

/-- Column permutation preserves injectivity of `mulVec`. -/
theorem permColsMat_mulVec_injective {L R : Type*} [Fintype R] {M : Matrix L R ℝ}
    (π : Equiv.Perm R) (hM : Function.Injective M.mulVec) :
    Function.Injective (permColsMat M π).mulVec := by
  intro u v huv
  have h1 : M *ᵥ (u ∘ π.symm) = M *ᵥ (v ∘ π.symm) := by
    funext i
    have hi := congrFun huv i
    have hEq : ∀ w : R → ℝ, (permColsMat M π *ᵥ w) i = (M *ᵥ (w ∘ π.symm)) i := fun w => by
      simp only [Matrix.mulVec, dotProduct, permColsMat, Matrix.of_apply, Function.comp_apply]
      exact Fintype.sum_equiv π _ _ fun j => by simp
    rwa [← hEq u, ← hEq v]
  have h2 := hM h1
  funext j
  simpa using congrFun h2 (π j)

/-- A single cubic signed-majority gate in `Circuit Threshold.signature n 1`:
computes `Cslib.majority 3 ![!(x j₀), x j₁, x j₂]` (one `.not` gate + one `.threshold 3 2` gate;
threshold depth `≤ 1`, total fan-in `4`, size `2`). -/
@[expose] def signedCubicMajGate (n : ℕ) (j₀ j₁ j₂ : Fin n) :
    Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (σ := Threshold.signature) (.threshold 3 2) id).comp
    (Circuit.pi ![Circuit.oneGate (σ := Threshold.signature) .not (fun _ => j₀),
      Circuit.wiring Threshold.signature (fun _ => j₁),
      Circuit.wiring Threshold.signature (fun _ => j₂)])

theorem eval_signedCubicMajGate {n : ℕ} (j₀ j₁ j₂ : Fin n) (x : BitString n) (o : Fin 1) :
    (signedCubicMajGate n j₀ j₁ j₂).eval Threshold.interpretation x o =
      Cslib.majority 3 ![!(x j₀), x j₁, x j₂] := by
  rw [Subsingleton.elim o 0, signedCubicMajGate, Circuit.eval_comp, Circuit.eval_oneGate]
  simp only [Threshold.interpretation_threshold, Cslib.majority, id_eq]
  congr 1
  funext k
  fin_cases k <;> simp

/-- Tie-free `±1` signed sum equivalence for `signedCubicMajGate`:
the output is `true` iff `-signVal (x j₀) + signVal (x j₁) + signVal (x j₂) < 0`,
and the signed sum is never zero. -/
theorem eval_signedCubicMajGate_iff_signSum_neg {n : ℕ} (j₀ j₁ j₂ : Fin n) (x : BitString n) :
    ((signedCubicMajGate n j₀ j₁ j₂).eval Threshold.interpretation x 0 = true ↔
      -signVal (x j₀) + signVal (x j₁) + signVal (x j₂) < 0) ∧
    (-signVal (x j₀) + signVal (x j₁) + signVal (x j₂) ≠ 0) := by
  rw [eval_signedCubicMajGate]
  cases h0 : x j₀ <;> cases h1 : x j₁ <;> cases h2 : x j₂ <;>
    simp [Cslib.majority, Cslib.threshold, Cslib.BitString.weight_eq_sum_toNat, Fin.sum_univ_three,
      signVal] <;> norm_num

theorem depthWith_thresholdCost_signedCubicMajGate_le {n : ℕ} (j₀ j₁ j₂ : Fin n) :
    (signedCubicMajGate n j₀ j₁ j₂).depthWith Threshold.thresholdCost ≤ 1 := by
  refine (Circuit.depthWith_comp_le _ _ _).trans ?_
  have h1 : (Circuit.oneGate (σ := Threshold.signature) (.threshold 3 2) id).depthWith
      Threshold.thresholdCost = 1 := by simp
  have h2 : (Circuit.pi ![Circuit.oneGate (σ := Threshold.signature) .not (fun _ => j₀),
      Circuit.wiring Threshold.signature (fun _ => j₁),
      Circuit.wiring Threshold.signature (fun _ => j₂)]).depthWith Threshold.thresholdCost ≤ 0 := by
    refine Circuit.depthWith_pi_le _ _ fun k => ?_
    fin_cases k <;> simp
  omega

theorem totalFanIn_signedCubicMajGate {n : ℕ} (j₀ j₁ j₂ : Fin n) :
    (signedCubicMajGate n j₀ j₁ j₂).totalFanIn = 4 := by
  simp only [signedCubicMajGate, Circuit.totalFanIn, Circuit.cost_program_comp,
    Circuit.cost_program_oneGate, Circuit.cost_program_pi, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Circuit.cost_program_wiring]
  rfl

theorem size_signedCubicMajGate {n : ℕ} (j₀ j₁ j₂ : Fin n) :
    (signedCubicMajGate n j₀ j₁ j₂).size = 2 := by
  simp [signedCubicMajGate, Fin.sum_univ_three]

/-- Equiv between `Fin n` and `ZMod n` for `[NeZero n]`. -/
@[expose] def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv

/-- Single explicit signed cubic Ramanujan hidden layer (`n` parallel gates) wired by
`permColsMat (signedCirc014 n) π`. Gate `i` computes the tie-free majority of the three signed
inputs with offsets `{0 (negated), 1 (+), 4 (+)}` under column permutation `π`. -/
@[expose] def ramanujanMaj4Layer (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) :
    Circuit Threshold.signature n n :=
  Circuit.pi fun i : Fin n =>
    let u : ZMod n := finEquivZMod n i
    signedCubicMajGate n
      ((finEquivZMod n).symm (π.symm u))
      ((finEquivZMod n).symm (π.symm (u + 1)))
      ((finEquivZMod n).symm (π.symm (u + 4)))

/-- Layer evaluation map on `BitString n`: exact tie-free signed `±1` majority of row `i` of
`permColsMat (signedCirc014 n) π`. -/
@[expose] def evalRamanujanLayer (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (x : BitString n) : BitString n :=
  fun i =>
    let u : ZMod n := finEquivZMod n i
    Cslib.majority 3
      ![!(x ((finEquivZMod n).symm (π.symm u))),
        x ((finEquivZMod n).symm (π.symm (u + 1))),
        x ((finEquivZMod n).symm (π.symm (u + 4)))]

theorem eval_ramanujanMaj4Layer {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) (x : BitString n) :
    (ramanujanMaj4Layer n π).eval Threshold.interpretation x = evalRamanujanLayer n π x := by
  funext i
  simp [ramanujanMaj4Layer, evalRamanujanLayer, eval_signedCubicMajGate]

theorem evalRamanujanLayer_iff_matrix_mulVec_neg {n : ℕ} [NeZero n]
    (π : Equiv.Perm (ZMod n)) (x : BitString n) (i : Fin n) :
    evalRamanujanLayer n π x i = true ↔
      (permColsMat (signedCirc014 n) π *ᵥ fun j => signVal (x ((finEquivZMod n).symm j)))
        (finEquivZMod n i) < 0 := by
  have heq : (permColsMat (signedCirc014 n) π *ᵥ
        fun j => signVal (x ((finEquivZMod n).symm j))) (finEquivZMod n i) =
      -signVal (x ((finEquivZMod n).symm (π.symm (finEquivZMod n i)))) +
      signVal (x ((finEquivZMod n).symm (π.symm (finEquivZMod n i + 1)))) +
      signVal (x ((finEquivZMod n).symm (π.symm (finEquivZMod n i + 4)))) := by
    have hshift : (permColsMat (signedCirc014 n) π *ᵥ
          fun j => signVal (x ((finEquivZMod n).symm j))) (finEquivZMod n i) =
        (signedCirc014 n *ᵥ fun j => signVal (x ((finEquivZMod n).symm (π.symm j))))
          (finEquivZMod n i) := by
      simp only [Matrix.mulVec, dotProduct, permColsMat, Matrix.of_apply]
      exact Fintype.sum_equiv π _ _ fun j => by simp
    rw [hshift, signedCirc014_mulVec_apply]
  rw [heq]
  dsimp only [evalRamanujanLayer]
  rw [← eval_signedCubicMajGate (j₀ := (finEquivZMod n).symm (π.symm (finEquivZMod n i)))
    (j₁ := (finEquivZMod n).symm (π.symm (finEquivZMod n i + 1)))
    (j₂ := (finEquivZMod n).symm (π.symm (finEquivZMod n i + 4))) x 0]
  exact (eval_signedCubicMajGate_iff_signSum_neg _ _ _ x).1

theorem depthWith_thresholdCost_ramanujanMaj4Layer_le {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    (ramanujanMaj4Layer n π).depthWith Threshold.thresholdCost ≤ 1 :=
  Circuit.depthWith_pi_le _ _ fun _ => depthWith_thresholdCost_signedCubicMajGate_le _ _ _

theorem totalFanIn_ramanujanMaj4Layer {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    (ramanujanMaj4Layer n π).totalFanIn = 4 * n := by
  simp only [ramanujanMaj4Layer, Circuit.totalFanIn, Circuit.cost_program_pi]
  have h1 : ∀ i : Fin n,
      (signedCubicMajGate n
        ((finEquivZMod n).symm (π.symm (finEquivZMod n i)))
        ((finEquivZMod n).symm (π.symm (finEquivZMod n i + 1)))
        ((finEquivZMod n).symm (π.symm (finEquivZMod n i + 4)))).program.cost
        Threshold.signature.Arity = 4 := fun _ => totalFanIn_signedCubicMajGate _ _ _
  simp [h1, mul_comm]

theorem size_ramanujanMaj4Layer {n : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    (ramanujanMaj4Layer n π).size = 2 * n := by
  simp only [ramanujanMaj4Layer, Circuit.size_pi, size_signedCubicMajGate, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Explicit Bipartite Ramanujan `MAJ^4` Circuit Family (`Circuit Threshold.signature n 1`):**
3 explicit column-permuted `Circ(n; {0, 1, 4})` signed cubic majority layers followed by a top
unweighted `Cslib.majority n` gate. Threshold depth `≤ 4`, wire count `= 13 * n`, size
`= 6 * n + 1`. -/
@[expose] def ramanujanMaj4Circuit (n : ℕ) [NeZero n]
    (π₀ π₁ π₂ : Equiv.Perm (ZMod n)) : Circuit Threshold.signature n 1 :=
  (Circuit.oneGate (σ := Threshold.signature) (.threshold n ((n + 1) / 2)) id).comp
    ((ramanujanMaj4Layer n π₂).comp ((ramanujanMaj4Layer n π₁).comp (ramanujanMaj4Layer n π₀)))

theorem depthWith_thresholdCost_ramanujanMaj4Circuit_le {n : ℕ} [NeZero n]
    (π₀ π₁ π₂ : Equiv.Perm (ZMod n)) :
    (ramanujanMaj4Circuit n π₀ π₁ π₂).depthWith Threshold.thresholdCost ≤ 4 := by
  have htop : (Circuit.oneGate (σ := Threshold.signature)
      (.threshold n ((n + 1) / 2)) id).depthWith Threshold.thresholdCost = 1 := by simp
  have h0 := depthWith_thresholdCost_ramanujanMaj4Layer_le (n := n) π₀
  have h1 := depthWith_thresholdCost_ramanujanMaj4Layer_le (n := n) π₁
  have h2 := depthWith_thresholdCost_ramanujanMaj4Layer_le (n := n) π₂
  have hc1 := Circuit.depthWith_comp_le Threshold.thresholdCost
    (ramanujanMaj4Layer n π₁) (ramanujanMaj4Layer n π₀)
  have hc2 := Circuit.depthWith_comp_le Threshold.thresholdCost
    (ramanujanMaj4Layer n π₂) ((ramanujanMaj4Layer n π₁).comp (ramanujanMaj4Layer n π₀))
  have hc3 := Circuit.depthWith_comp_le Threshold.thresholdCost
    (Circuit.oneGate (σ := Threshold.signature) (.threshold n ((n + 1) / 2)) id)
    ((ramanujanMaj4Layer n π₂).comp ((ramanujanMaj4Layer n π₁).comp (ramanujanMaj4Layer n π₀)))
  dsimp [ramanujanMaj4Circuit]
  omega

theorem totalFanIn_ramanujanMaj4Circuit {n : ℕ} [NeZero n]
    (π₀ π₁ π₂ : Equiv.Perm (ZMod n)) :
    (ramanujanMaj4Circuit n π₀ π₁ π₂).totalFanIn = 13 * n := by
  simp only [ramanujanMaj4Circuit, Circuit.totalFanIn, Circuit.cost_program_comp,
    Circuit.cost_program_oneGate]
  change (ramanujanMaj4Layer n π₀).totalFanIn + (ramanujanMaj4Layer n π₁).totalFanIn +
      (ramanujanMaj4Layer n π₂).totalFanIn + n = 13 * n
  rw [totalFanIn_ramanujanMaj4Layer, totalFanIn_ramanujanMaj4Layer,
    totalFanIn_ramanujanMaj4Layer]
  omega

theorem size_ramanujanMaj4Circuit {n : ℕ} [NeZero n]
    (π₀ π₁ π₂ : Equiv.Perm (ZMod n)) :
    (ramanujanMaj4Circuit n π₀ π₁ π₂).size = 6 * n + 1 := by
  simp only [ramanujanMaj4Circuit, Circuit.size_comp, Circuit.size_oneGate,
    size_ramanujanMaj4Layer]
  omega

theorem eval_ramanujanMaj4Circuit {n : ℕ} [NeZero n]
    (π₀ π₁ π₂ : Equiv.Perm (ZMod n)) (x : BitString n) :
    (ramanujanMaj4Circuit n π₀ π₁ π₂).eval Threshold.interpretation x 0 =
      Cslib.majority n (evalRamanujanLayer n π₂
        (evalRamanujanLayer n π₁ (evalRamanujanLayer n π₀ x))) := by
  simp [ramanujanMaj4Circuit, Circuit.eval_comp, eval_ramanujanMaj4Layer, Cslib.majority]

end ExplicitMaj4Circuit

/-! ### Section 4: `PairRestrict` Floor, Martingale Conservation, Controls, & Flagship Theorem -/

section ObstructionsAndControls

/-- **PairRestrict Coupling Floor (`C_4`-Free `d`-Regular Layers):**
for any `C_4`-free `d`-regular signed matrix `W` (`|W i j| = 1` iff `Adj i j`):
1. Flipping 1 variable (`j`) activates exactly `d` gates (`#{i | W i j ≠ 0} = d`).
2. Any nonzero perturbation `(s₁, s₂)` of 2 distinct variables (`j₁ ≠ j₂`) activates at least
   `2 * (d - 1)` gates (for `d = 3`, `4 > 3`). -/
theorem pairRestrict_activeCount_ge_of_c4Free {L R : Type*} [Fintype L]
    {Adj : L → R → Prop} [DecidableRel Adj] {W : Matrix L R ℝ}
    (hW : IsSignedSupport Adj W) (hc4 : IsBipartiteC4Free Adj) {d : ℕ}
    (hcol : ∀ j : R, (univ.filter fun i : L => Adj i j).card = d) :
    (∀ j : R, (univ.filter fun i : L => W i j ≠ 0).card = d) ∧
    (∀ j₁ j₂ : R, j₁ ≠ j₂ → ∀ s₁ s₂ : ℝ, s₁ ≠ 0 → s₂ ≠ 0 →
      2 * (d - 1) ≤ (univ.filter fun i : L => W i j₁ * s₁ + W i j₂ * s₂ ≠ 0).card) := by
  classical
  have hsupp : ∀ j : R,
      univ.filter (fun i : L => W i j ≠ 0) = univ.filter (fun i : L => Adj i j) := by
    intro j; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hne; by_contra hna; exact hne ((hW i j).2 hna)
    · intro hadj; rcases (hW i j).1 hadj with h1 | hm1 <;> linarith
  refine ⟨fun j => by rw [hsupp j, hcol j], fun j₁ j₂ hne s₁ s₂ hs₁ hs₂ => ?_⟩
  let S₁ : Finset L := univ.filter fun i : L => Adj i j₁
  let S₂ : Finset L := univ.filter fun i : L => Adj i j₂
  let A : Finset L := univ.filter fun i : L => W i j₁ * s₁ + W i j₂ * s₂ ≠ 0
  have hinter : (S₁ ∩ S₂).card ≤ 1 := Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ => by
    by_contra hi
    have h1 := mem_inter.1 hi₁; have h2 := mem_inter.1 hi₂
    exact hc4 i₁ i₂ hi j₁ j₂ hne
      ⟨(mem_filter.1 h1.1).2, (mem_filter.1 h1.2).2, (mem_filter.1 h2.1).2, (mem_filter.1 h2.2).2⟩
  have hsub : ∀ j₁' j₂' : R, ∀ s₁' s₂' : ℝ, s₁' ≠ 0 →
      (univ.filter fun i : L => Adj i j₁') \ (univ.filter fun i : L => Adj i j₂') ⊆
        univ.filter fun i : L => W i j₁' * s₁' + W i j₂' * s₂' ≠ 0 := by
    intro j₁' j₂' s₁' s₂' hs₁' i hi
    rw [mem_sdiff] at hi
    have ha1 : Adj i j₁' := (mem_filter.1 hi.1).2
    have ha2 : ¬ Adj i j₂' := fun h => hi.2 (mem_filter.2 ⟨mem_univ i, h⟩)
    have hnz1 : W i j₁' ≠ 0 := by rcases (hW i j₁').1 ha1 with h | h <;> linarith
    have hz2 : W i j₂' = 0 := (hW i j₂').2 ha2
    exact mem_filter.2 ⟨mem_univ i, by rw [hz2, zero_mul, add_zero]; exact mul_ne_zero hnz1 hs₁'⟩
  have hsub1 : S₁ \ S₂ ⊆ A := hsub j₁ j₂ s₁ s₂ hs₁
  have hsub2 : S₂ \ S₁ ⊆ A := (hsub j₂ j₁ s₂ s₁ hs₂).trans fun i hi => by
    simpa only [A, mem_filter, mem_univ, true_and, add_comm] using hi
  have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) := Finset.disjoint_left.2 fun i h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1
  have hcardU : (S₁ \ S₂ ∪ S₂ \ S₁).card ≤ A.card :=
    Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  rw [Finset.card_union_of_disjoint hdisj] at hcardU
  have hc1 : (S₁ \ S₂).card + (S₁ ∩ S₂).card = d := by
    rw [Finset.card_sdiff_add_card_inter, hcol j₁]
  have hc2 : (S₂ \ S₁).card + (S₁ ∩ S₂).card = d := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hcol j₂]
  change 2 * (d - 1) ≤ A.card
  omega

private theorem sum_bool_signVal_mul_signVal {R : Type*} [Fintype R] [DecidableEq R] (j₁ j₂ : R) :
    (∑ x : R → Bool, signVal (x j₁) * signVal (x j₂)) =
      if j₁ = j₂ then (2 ^ Fintype.card R : ℝ) else 0 := by
  by_cases h : j₁ = j₂
  · subst h
    simp [signVal_mul_self]
  · simp only [h, ↓reduceIte]
    let flip : (R → Bool) ≃ (R → Bool) :=
      { toFun := fun x r => if r = j₁ then !x r else x r
        invFun := fun x r => if r = j₁ then !x r else x r
        left_inv := fun x => by funext r; by_cases hr : r = j₁ <;> simp [hr]
        right_inv := fun x => by funext r; by_cases hr : r = j₁ <;> simp [hr] }
    have hneg : ∑ x : R → Bool, signVal (x j₁) * signVal (x j₂) =
        -(∑ x : R → Bool, signVal (x j₁) * signVal (x j₂)) := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv flip _ _ fun x => by
        have hne : j₂ ≠ j₁ := Ne.symm h
        simp [flip, hne]
    linarith

/-- **Exact Martingale Energy Conservation (`𝔼_x ‖W (1_S ⊙ signVal x)‖₂² = |S| * d`):**
for any `d`-regular signed matrix `W : Matrix L R ℝ` (`∀ j, ∑ i, (W i j)^2 = d`) and any
coordinate subset `S : Finset R`, the sum of squared discrepancies over all `x : R → Bool` equals
`2 ^ |R| * (|S| * d)`. -/
theorem sum_sqNorm_signed_subset_eq {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (W : Matrix L R ℝ) (d : ℝ) (hcol : ∀ j : R, ∑ i : L, W i j ^ 2 = d) (S : Finset R) :
    ∑ x : R → Bool, ∑ i : L, (∑ j ∈ S, W i j * signVal (x j)) ^ 2 =
      (2 ^ Fintype.card R : ℝ) * ((S.card : ℝ) * d) := by
  have hexp : ∀ (x : R → Bool) (i : L),
      (∑ j ∈ S, W i j * signVal (x j)) ^ 2 =
        ∑ j₁ ∈ S, ∑ j₂ ∈ S, (W i j₁ * W i j₂) * (signVal (x j₁) * signVal (x j₂)) := fun x i => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc ∑ i : L, ∑ x : R → Bool, ∑ j₁ ∈ S, ∑ j₂ ∈ S,
          (W i j₁ * W i j₂) * (signVal (x j₁) * signVal (x j₂))
      = ∑ i : L, ∑ j₁ ∈ S, ∑ j₂ ∈ S,
          (W i j₁ * W i j₂) * ∑ x : R → Bool, signVal (x j₁) * signVal (x j₂) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : L, ∑ j₁ ∈ S, (W i j₁ ^ 2) * (2 ^ Fintype.card R : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j₁ hj₁ => ?_
        simp_rw [sum_bool_signVal_mul_signVal, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp [hj₁, sq]
    _ = (2 ^ Fintype.card R : ℝ) * ∑ j₁ ∈ S, ∑ i : L, W i j₁ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← Finset.sum_mul, mul_comm]
    _ = (2 ^ Fintype.card R : ℝ) * ((S.card : ℝ) * d) := by
        simp [hcol]

/-- Worst-case Ramanujan spectral ceiling on any coordinate subset `S ⊆ ZMod n`:
for every assignment `x : ZMod n → Bool`,
`‖W^(n) (1_S ⊙ signVal x)‖₂² ≤ (2179 / 275) * |S|`. -/
theorem signedCirc014_subset_sqNorm_le {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (x : ZMod n → Bool) :
    ∑ i : ZMod n, (∑ j ∈ S, signedCirc014 n i j * signVal (x j)) ^ 2 ≤
      (2179 / 275 : ℝ) * (S.card : ℝ) := by
  let v : ZMod n → ℝ := fun j => if j ∈ S then signVal (x j) else 0
  have hv_norm : ∑ j : ZMod n, v j ^ 2 = (S.card : ℝ) := by
    have hpt : ∀ j : ZMod n, v j ^ 2 = if j ∈ S then (1 : ℝ) else 0 := fun j => by
      by_cases hj : j ∈ S
      · simp [v, hj, sq, signVal_mul_self]
      · simp [v, hj]
    simp [hpt]
  have hmv : ∀ i : ZMod n, (signedCirc014 n *ᵥ v) i =
      ∑ j ∈ S, signedCirc014 n i j * signVal (x j) := fun i => by
    simp only [Matrix.mulVec, dotProduct, v, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hbd := signedCirc014_mulVec_sqNorm_le v
  simpa only [hmv, hv_norm] using hbd

/-- Golden ratio bound `φ = (1 + √5) / 2 < 39 / 20 = 1.95` and coupled 2-layer LP inequality
`(39 / 20)² < (3 / 2)(39 / 20) + 37 / 40`, certifying that coupled PairRestrict survival on
isotropic sparse Ramanujan `MAJ^4` stays strictly past `φ`. -/
theorem goldenRatio_lt_threeNine_div_twenty :
    (1 + Real.sqrt 5) / 2 < (39 / 20 : ℝ) ∧
    (39 / 20 : ℝ) ^ 2 < (3 / 2 : ℝ) * (39 / 20 : ℝ) + (37 / 40 : ℝ) := by
  constructor
  · have h5 : Real.sqrt 5 < (29 / 10 : ℝ) := by
      have hsq : Real.sqrt 5 ^ 2 < (29 / 10 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith
  · norm_num

/-- Disjoint union of two identical copies of a simple graph `G`. -/
@[expose] def disjointDoubleGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) where
  Adj p q := p.2 = q.2 ∧ G.Adj p.1 q.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2⟩

instance instDecidableRelDisjointDoubleGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (disjointDoubleGraph G).Adj := fun p q =>
  inferInstanceAs (Decidable (p.2 = q.2 ∧ G.Adj p.1 q.1))

private theorem coloring_balanced_on_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (c : G.Coloring Bool) :
    ∑ v : V, (if c v then (1 : ℝ) else -1) = 0 := by
  have hsum_deg : ∑ v : V, (if c v then (1 : ℝ) else -1) * (d : ℝ) =
      -(∑ v : V, (if c v then (1 : ℝ) else -1) * (d : ℝ)) := by
    have h1 : ∀ v : V, (if c v then (1 : ℝ) else -1) * (d : ℝ) =
        ∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * (if c v then 1 else -1) := fun v => by
      rw [← Finset.sum_mul, Finset.sum_boole, mul_comm]
      have : (univ.filter fun w : V => G.Adj v w) = G.neighborFinset v := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [this, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    simp_rw [h1]
    have hswap : ∑ v : V, ∑ w : V,
        (if G.Adj v w then (1 : ℝ) else 0) * (if c v then (1 : ℝ) else -1) =
        ∑ w : V, ∑ v : V,
        (if G.Adj w v then (1 : ℝ) else 0) * (-(if c w then (1 : ℝ) else -1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj v w
      · have hadj' : G.Adj w v := G.adj_symm hadj
        have hne := c.valid hadj
        simp only [hadj, hadj', ↓reduceIte, one_mul]
        cases hc1 : c v <;> cases hc2 : c w <;> simp_all
      · have hadj' : ¬ G.Adj w v := fun h => hadj (G.adj_symm h)
        simp [hadj, hadj']
    conv_lhs => rw [hswap]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hmul0 : (∑ v : V, (if c v then (1 : ℝ) else -1)) * (d : ℝ) = 0 := by
    rw [Finset.sum_mul]; linarith
  exact (mul_eq_zero.1 hmul0).resolve_right hd0

/-- **Matched Failing Control 1 (Disconnected Double Cover):**
the disjoint union `disjointDoubleGraph G` of any nonempty `d`-regular (`d ≥ 3`) simple graph fails
`IsRamanujanBipartite` (the copy-sign vector has Rayleigh quotient `d > 2 √(d - 1)`). -/
theorem disjointDoubleGraph_not_isRamanujan {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    ¬ Cslib.Ramanujan.IsRamanujanBipartite (disjointDoubleGraph G) d := by
  intro ⟨_, c, hquad⟩
  let f : V × Fin 2 → ℝ := fun p => if p.2 = 0 then 1 else -1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hmul : ∀ p : V × Fin 2, ((disjointDoubleGraph G).adjMatrix ℝ *ᵥ f) p = (d : ℝ) * f p := by
    rintro ⟨v, b⟩
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single b]
    · have hflt : (univ.filter fun w : V => (disjointDoubleGraph G).Adj (v, b) (w, b)) =
          G.neighborFinset v := by
        ext w; simp [disjointDoubleGraph, SimpleGraph.mem_neighborFinset]
      have hfconst : ∀ w : V, f (w, b) = f (v, b) := fun _ => rfl
      simp_rw [hfconst]
      rw [← Finset.sum_mul, Finset.sum_boole, hflt, SimpleGraph.card_neighborFinset_eq_degree,
        hreg v]
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun _ _ => by simp [disjointDoubleGraph, hb'.symm]
    · intro h; exact absurd (mem_univ b) h
  have hs0 : ∀ b : Fin 2, ∑ v : V, (if c (v, b) then (1 : ℝ) else -1) = 0 := fun b =>
    coloring_balanced_on_regular G (by omega) hreg
      (SimpleGraph.Coloring.mk (fun v => c (v, b)) fun h => c.valid ⟨rfl, h⟩)
  have hf1 : ∑ p : V × Fin 2, f p = 0 := by
    simp [f, Fintype.sum_prod_type, Fin.sum_univ_two, h10]
  have hf2 : ∑ p : V × Fin 2, (if c p then (1 : ℝ) else -1) * f p = 0 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, f, h10, ↓reduceIte, mul_one,
      mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith [hs0 0, hs0 1]
  have hpos : 0 < f ⬝ᵥ f := by
    simp only [dotProduct, f, Fintype.sum_prod_type, Fin.sum_univ_two, h10, ↓reduceIte, mul_one,
      mul_neg, neg_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    linarith
  have hqf : f ⬝ᵥ ((disjointDoubleGraph G).adjMatrix ℝ *ᵥ f) = (d : ℝ) * (f ⬝ᵥ f) := by
    simp only [dotProduct, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hbd := hquad f hf1 hf2
  rw [hqf, abs_of_pos (mul_pos (by exact_mod_cast (show 0 < d by omega)) hpos)] at hbd
  have hd_le : (d : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := le_of_mul_le_mul_right hbd hpos
  have hsq := pow_le_pow_left₀ (by positivity) hd_le 2
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)] at hsq
  nlinarith

/-- **Matched Failing Control 2 (Complete Bipartite Graph `K_{n, n}`):**
for any `n ≥ 2`, the complete bipartite incidence relation fails `C_4`-freeness. -/
theorem completeBipartite_not_c4Free {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsBipartiteC4Free (fun _ _ : Fin n => True) := by
  intro hc4
  exact hc4 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    ⟨trivial, trivial, trivial, trivial⟩

/-- **Unified Flagship Theorem (`Circ(n; {0, 1, 4})` Explicit Ramanujan `MAJ^4` Family):**
for every `n` in the sharp girth-6 joint-Ramanujan window `9 ≤ n ≤ 31` and any three layer
permutations `π₀, π₁, π₂ : Equiv.Perm (ZMod n)`, the explicit zero-PRNG cubic circulant
`MAJ^4` family simultaneously delivers:
1. Depth-`≤ 4`, linear-wire (`13 * n`), linear-size (`6 * n + 1`) circuit in `Threshold.signature`;
2. Every layer `W_ℓ = permColsMat (signedCirc014 n) π_ℓ` has strict signed-Ramanujan norm
   `‖W_ℓ‖ ≤ √(2179 / 275) < 2 √2`, full rank (`injective mulVec`), `C_4`-free support (girth `≥ 6`),
   and signed rectangle discrepancy `≤ √(2179 / 275) √|U| √|V|`;
3. Base graph `circ014SimpleGraph n` (`2n` vertices) and Bilu–Linial `2`-lift
   `circ014TwoLiftGraph n` (`4n` vertices) are both strictly Ramanujan
   (`IsStrictRamanujanBipartite · 3`), `IsRamanujanBipartite · 3`, `Connected`, and `C_4`-free;
4. `circ014BipartiteRotation n` satisfies `nontrivialSingularValue < 2 √2 / 3` and bipartite EML;
5. PairRestrict coupling floor (`h = 1 ↦ 3`, `h = 2 ↦ ≥ 4 > 3`) and exact martingale energy
   conservation (`𝔼 ‖W ξ_S‖₂² = 3 |S|` vs. worst-case `(2179 / 275) |S|`);
6. Golden-ratio gap `φ = (1 + √5) / 2 < 39 / 20`. -/
theorem explicit_ramanujan_maj4_family_witness {n : ℕ} [NeZero n] (hn9 : 9 ≤ n) (hn31 : n ≤ 31)
    (π₀ π₁ π₂ : Equiv.Perm (ZMod n)) [DecidableRel (circ014TwoLiftGraph n).Adj] :
    (ramanujanMaj4Circuit n π₀ π₁ π₂).depthWith Threshold.thresholdCost ≤ 4 ∧
    (ramanujanMaj4Circuit n π₀ π₁ π₂).totalFanIn = 13 * n ∧
    (∀ π : Equiv.Perm (ZMod n),
      ‖permColsMat (signedCirc014 n) π‖ ≤ Real.sqrt (2179 / 275) ∧
      Function.Injective (permColsMat (signedCirc014 n) π).mulVec ∧
      IsBipartiteC4Free (fun i j => circ014Rel n i (π j)) ∧
      ∀ U V : Finset (ZMod n),
        |∑ i ∈ U, ∑ j ∈ V, permColsMat (signedCirc014 n) π i j| ≤
          Real.sqrt (2179 / 275) * Real.sqrt (U.card : ℝ) * Real.sqrt (V.card : ℝ)) ∧
    Real.sqrt (2179 / 275) < 2 * Real.sqrt 2 ∧
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014SimpleGraph n) 3 ∧
    (circ014SimpleGraph n).Connected ∧
    Cslib.InterlacingFamilies.IsStrictRamanujanBipartite (circ014TwoLiftGraph n) 3 ∧
    (circ014TwoLiftGraph n).Connected ∧
    IsBipartiteC4Free (bipartiteTwoLiftRel (signedCirc014 n)) ∧
    (circ014BipartiteRotation n).nontrivialSingularValue < 2 * Real.sqrt 2 / 3 ∧
    (∀ j₁ j₂ : ZMod n, j₁ ≠ j₂ → ∀ s₁ s₂ : ℝ, s₁ ≠ 0 → s₂ ≠ 0 →
      4 ≤ (univ.filter fun i : ZMod n =>
        signedCirc014 n i j₁ * s₁ + signedCirc014 n i j₂ * s₂ ≠ 0).card) ∧
    (∀ S : Finset (ZMod n),
      ∑ x : ZMod n → Bool, ∑ i : ZMod n, (∑ j ∈ S, signedCirc014 n i j * signVal (x j)) ^ 2 =
        (2 ^ n : ℝ) * ((S.card : ℝ) * 3)) ∧
    (1 + Real.sqrt 5) / 2 < (39 / 20 : ℝ) := by
  have hn5 : 5 ≤ n := by omega
  have hc4 : IsBipartiteC4Free (circ014Rel n) := (circ014_c4Free_iff hn5).2 hn9
  have hS := signedCirc014_isSignedSupport hn5
  obtain ⟨_, hcol⟩ := circ014Rel_row_col_card hn5
  have hpr := (pairRestrict_activeCount_ge_of_c4Free hS hc4 hcol).2
  have hcol_sq : ∀ j : ZMod n, ∑ i : ZMod n, signedCirc014 n i j ^ 2 = (3 : ℝ) := fun j => by
    have hpt : ∀ i : ZMod n, signedCirc014 n i j ^ 2 = if circ014Rel n i j then (1 : ℝ) else 0 := by
      intro i
      by_cases hij : circ014Rel n i j
      · rcases (hS i j).1 hij with h | h <;> simp [hij, h]
      · simp [hij, (hS i j).2 hij]
    simp [hpt, hcol j]
  refine ⟨depthWith_thresholdCost_ramanujanMaj4Circuit_le π₀ π₁ π₂,
    totalFanIn_ramanujanMaj4Circuit π₀ π₁ π₂,
    fun π => ⟨l2_opNorm_permCols_signedCirc014_le π,
      permColsMat_mulVec_injective π signedCirc014_mulVec_injective,
      permCols_c4Free π hc4,
      abs_sum_sum_permCols_signedCirc014_le π⟩,
    sqrt_2179_div_275_lt_two_mul_sqrt_two,
    circ014SimpleGraph_isStrictRamanujan hn5 hn31,
    circ014SimpleGraph_connected hn5 hn31,
    circ014TwoLiftGraph_isStrictRamanujan hn5 hn31,
    circ014TwoLiftGraph_connected hn5 hn31,
    bipartiteTwoLiftRel_c4Free hS hc4,
    circ014BipartiteRotation_nontrivialSingularValue_lt hn31,
    fun j₁ j₂ hne s₁ s₂ hs₁ hs₂ => by simpa using hpr j₁ j₂ hne s₁ s₂ hs₁ hs₂,
    fun S => by simpa [ZMod.card] using sum_sqNorm_signed_subset_eq (signedCirc014 n) 3 hcol_sq S,
    goldenRatio_lt_threeNine_div_twenty.1⟩

end ObstructionsAndControls

end Cslib.ExplicitRamanujanMaj4
