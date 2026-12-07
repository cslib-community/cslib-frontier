/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit imbalance, KKT active-set crossover, and Tardos rounding contraction

Pure linear-algebra and polyhedral linear-programming theory over arbitrary linearly ordered fields
`K` (with zero machine-model dependency), formalizing circuit imbalance, orthogonal-complement
duality, subdeterminant bounds, KKT variable-fixing certificates, and one round of Tardos's
ceiling-rounding contraction following [Tardos1986] and [Schrijver1986].

**Scope:** This module proves single-point KKT circuit and cocircuit variable-fixing certificates
and one round of Tardos ceiling-rounding contraction assuming an external LP solver supplies a
primal-dual optimal solution `(xTilde, yTilde, sTilde)` of the rounded integer objective. It does
not formalize layered least-squares (LLS) scaling ([VavasisYe1996], [DadushHuibertsNaturaVegh2024])
or an end-to-end strongly polynomial LP solver (see also [Megiddo1983], [GranotSkorinKapov1990]).
Paper-level citations are used; internal theorem and page locators were not locally verified.

## Main definitions

* `Cslib.LinearAlgebra.CircuitImbalance.IsSubspaceCircuit`,
  `Cslib.LinearAlgebra.CircuitImbalance.HasCircuitImbalanceLe`,
  `Cslib.LinearAlgebra.CircuitImbalance.dotOrthogonal`,
  `Cslib.LinearAlgebra.CircuitImbalance.HasMaxSubdetLe`: elementary subspace vectors (circuits),
  pairwise circuit-imbalance bounds, dot-product orthogonal complements, and integer
  square-subdeterminant bounds.
* `Cslib.LinearAlgebra.CircuitImbalance.tardosScale`,
  `Cslib.LinearAlgebra.CircuitImbalance.vecInfNorm`,
  `Cslib.LinearAlgebra.CircuitImbalance.tardosCeilObj`: Tardos objective-rounding scale
  `n ^ 2 * κBound + 2 * n`, computable `ℓ_∞` norm, and ceiling-rounded integer objective.

## Main results

* `Cslib.LinearAlgebra.CircuitImbalance.exists_conformal_circuit_sum`: over any linearly ordered
  field, every `z ∈ W` decomposes into at most `Fintype.card κ` sign-conformal circuits of `W`.
* `Cslib.LinearAlgebra.CircuitImbalance.hasCircuitImbalanceLe_dotOrthogonal_iff`,
  `Cslib.LinearAlgebra.CircuitImbalance.circuitImbalance_eq_dual`: circuit-imbalance bounds are
  invariant under `dotOrthogonal` (`κ(ker A) = κ(range Aᵀ)`).
* `Cslib.LinearAlgebra.CircuitImbalance.circuitImbalance_le_maxSubdet`: `κ(ker A) ≤ Δ(A)` for
  integer matrices via Cramer's rule.
* `Cslib.LinearAlgebra.CircuitImbalance.convexQP_kkt_cross_identity`,
  `Cslib.LinearAlgebra.CircuitImbalance.convexQP_kkt_coord_bounds`: exact KKT cross-product
  identity and coordinate/curvature bounds for positive semidefinite Hessians `Q` (including
  `Q = 0`).
* `Cslib.LinearAlgebra.CircuitImbalance.optimal_eq_zero_of_circuit_slack_gt`,
  `Cslib.LinearAlgebra.CircuitImbalance.optimal_slack_eq_zero_of_cocircuit_primal_gt`: primal
  (`xStar i = 0`) and dual (`sStar i = 0`) circuit-imbalance active-set certificates.
* `Cslib.LinearAlgebra.CircuitImbalance.tardos_ceil_round_fixes_variable`: one-step Tardos
  ceiling-rounding contraction fixing at least one primal variable `xStar i = 0` across all optima
  of the unrounded LP.

## References

Formalized sources:
* [É. Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*][Tardos1986]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]

Background literature (context and unformalized extensions):
* [N. Megiddo, *Towards a genuinely polynomial algorithm for linear programming*][Megiddo1983]
* [F. Granot and J. Skorin-Kapov, *Towards a strongly polynomial algorithm for strictly convex
  quadratic programs: An extension of Tardos' algorithm*][GranotSkorinKapov1990]
* [S. A. Vavasis and Y. Ye, *A primal-dual interior point method whose running time depends only on
  the constraint matrix*][VavasisYe1996]
* [D. Dadush, S. Huiberts, B. Natura, and L. A. Végh, *A scaling-invariant algorithm for linear
  programming whose running time depends only on the constraint
  matrix*][DadushHuibertsNaturaVegh2024]
-/

public section

namespace Cslib.LinearAlgebra.CircuitImbalance

open Matrix Finset Submodule
open scoped Matrix BigOperators

/-! ## Section 1: Circuits, Conformal Decomposition, Duality, and Subdeterminant Bounds -/

/-- An elementary vector (*circuit*) of a submodule `W ≤ (κ → K)`: nonzero and minimal with respect
to coordinate support inclusion among nonzero vectors of `W`. -/
structure IsSubspaceCircuit {κ K : Type*} [Field K]
    (W : Submodule K (κ → K)) (g : κ → K) : Prop where
  /-- Membership in the subspace `W`. -/
  mem : g ∈ W
  /-- Nonzero vector condition. -/
  ne_zero : g ≠ 0
  /-- Support minimality: any nonzero `h ∈ W` supported inside `supp(g)` has equal support. -/
  minimal_supp : ∀ h ∈ W, h ≠ 0 →
    (∀ j, h j ≠ 0 → g j ≠ 0) → (∀ j, g j ≠ 0 → h j ≠ 0)

/-- Scaling a circuit by a nonzero scalar preserves `IsSubspaceCircuit`. -/
theorem IsSubspaceCircuit.smul {κ K : Type*} [Field K]
    {W : Submodule K (κ → K)} {g : κ → K} (hg : IsSubspaceCircuit W g)
    {c : K} (hc : c ≠ 0) : IsSubspaceCircuit W (c • g) where
  mem := W.smul_mem c hg.mem
  ne_zero := smul_ne_zero hc hg.ne_zero
  minimal_supp h hh_mem hh_ne hsub j hcg := by
    have hgj : g j ≠ 0 := fun h0 => hcg (by simp [h0])
    exact hg.minimal_supp h hh_mem hh_ne
      (fun k hhk => fun hgk0 => hsub k hhk (by simp [hgk0])) j hgj

/-- Upper bound `κBound` on pairwise nonzero coordinate ratios of all circuits of `W`. -/
@[expose] def HasCircuitImbalanceLe {κ K : Type*} [Field K] [LinearOrder K]
    (W : Submodule K (κ → K)) (κBound : K) : Prop :=
  1 ≤ κBound ∧ ∀ g, IsSubspaceCircuit W g →
    ∀ i j, g j ≠ 0 → |g i| ≤ κBound * |g j|

theorem HasCircuitImbalanceLe.mono {κ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {κ₁ κ₂ : K}
    (h : HasCircuitImbalanceLe W κ₁) (hle : κ₁ ≤ κ₂) :
    HasCircuitImbalanceLe W κ₂ := by
  obtain ⟨h1, hcirc⟩ := h
  refine ⟨h1.trans hle, fun g hg i j hgj => (hcirc g hg i j hgj).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Dot-product orthogonal complement `{u | ∀ w ∈ W, u ⬝ᵥ w = 0}` of `W ≤ (κ → K)`. -/
@[expose] def dotOrthogonal {κ K : Type*} [Fintype κ] [Field K]
    (W : Submodule K (κ → K)) : Submodule K (κ → K) where
  carrier := {u | ∀ w ∈ W, u ⬝ᵥ w = 0}
  add_mem' {u v} hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' c {u} hu w hw := by rw [smul_dotProduct, hu w hw, smul_zero]

@[simp]
theorem mem_dotOrthogonal_iff {κ K : Type*} [Fintype κ] [Field K]
    {W : Submodule K (κ → K)} {u : κ → K} :
    u ∈ dotOrthogonal W ↔ ∀ w ∈ W, u ⬝ᵥ w = 0 :=
  Iff.rfl

private def suppCard {κ K : Type*} [Fintype κ] [Field K] [LinearOrder K] (z : κ → K) : ℕ :=
  #{j : κ | z j ≠ 0}

private theorem list_sum_apply {κ K : Type*} [AddCommMonoid K] (pcs : List (κ → K)) (i : κ) :
    pcs.sum i = (pcs.map (· i)).sum := by
  induction pcs with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- From any nonzero `z ∈ W` over a linearly ordered field, extract a single circuit `g` of `W`
that is strictly conformal with `z` on its support (`0 < g j * z j` whenever `g j ≠ 0`). -/
private theorem exists_conformal_circuit_of_ne_zero {κ K : Type*} [Finite κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) {z : κ → K} (hz_mem : z ∈ W) (hz_ne : z ≠ 0) :
    ∃ g : κ → K, IsSubspaceCircuit W g ∧ ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let Conformal (u : κ → K) : Prop :=
    u ∈ W ∧ u ≠ 0 ∧ ∀ j, u j ≠ 0 → z j ≠ 0 ∧ 0 < u j * z j
  have hz_conf : Conformal z := ⟨hz_mem, hz_ne, fun j hj => ⟨hj, mul_self_pos.mpr hj⟩⟩
  -- Strong induction on `suppCard u` among `Conformal u` finds one of minimal support.
  have hex_min : ∀ n, ∀ u, Conformal u → suppCard u ≤ n →
      ∃ g, Conformal g ∧ ∀ v, Conformal v → suppCard g ≤ suppCard v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu hle
      by_cases hmin : ∀ v, Conformal v → suppCard u ≤ suppCard v
      · exact ⟨u, hu, hmin⟩
      · push Not at hmin
        obtain ⟨v, hv, hlt⟩ := hmin
        exact ih (suppCard v) (hlt.trans_le hle) v hv le_rfl
  obtain ⟨g, ⟨hg_mem, hg_ne, hg_conf⟩, hg_min⟩ := hex_min (suppCard z) z hz_conf le_rfl
  refine ⟨g, ⟨hg_mem, hg_ne, fun h hh_mem hh_ne hsub => ?_⟩, hg_conf⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hh_ne
  have hj₀' : h j₀ ≠ 0 := by simpa using hj₀
  have hgj₀ : g j₀ ≠ 0 := hsub j₀ hj₀'
  -- Orient `h` to `h'` so that `0 < h' j₀ / g j₀`.
  obtain ⟨h', hh'_mem, hh'_sub, hh'_pos₀, hh'_supp⟩ :
      ∃ h' : κ → K, h' ∈ W ∧ (∀ j, h' j ≠ 0 → g j ≠ 0) ∧
        0 < h' j₀ / g j₀ ∧ (∀ j, h' j ≠ 0 ↔ h j ≠ 0) := by
    have hdiv_ne : h j₀ / g j₀ ≠ 0 := div_ne_zero hj₀' hgj₀
    rcases lt_or_gt_of_ne hdiv_ne with hneg | hpos
    · refine ⟨-h, W.neg_mem hh_mem, fun j hj => hsub j (neg_ne_zero.mp hj), ?_,
        fun j => neg_ne_zero⟩
      rw [Pi.neg_apply, neg_div]
      exact neg_pos.mpr hneg
    · exact ⟨h, hh_mem, hsub, hpos, fun _ => Iff.rfl⟩
  let S : Finset κ := {j | g j ≠ 0 ∧ 0 < h' j / g j}
  have hS_ne : S.Nonempty := ⟨j₀, by simp [S, hgj₀, hh'_pos₀]⟩
  obtain ⟨j₁, hj₁S, hj₁_max⟩ := Finset.exists_max_image S (fun j => h' j / g j) hS_ne
  have hj₁_prop : g j₁ ≠ 0 ∧ 0 < h' j₁ / g j₁ := by simpa [S] using hj₁S
  have hh'j₁ : h' j₁ ≠ 0 := fun h0 => by simp [h0] at hj₁_prop
  let t : K := g j₁ / h' j₁
  have ht_pos : 0 < t := by
    have hinv : t = (h' j₁ / g j₁)⁻¹ := (inv_div (h' j₁) (g j₁)).symm
    rw [hinv]
    exact inv_pos.mpr hj₁_prop.right
  let g' : κ → K := g - t • h'
  have hg'_j₁ : g' j₁ = 0 := by
    simp [g', t, div_mul_cancel₀ _ hh'j₁]
  have hg'_eq_zero : g' = 0 := by
    by_contra hg'_ne
    have hg'_sub : ∀ j, g' j ≠ 0 → g j ≠ 0 := fun j hj => by
      by_contra hgj0
      have hh'j0 : h' j = 0 := by_contra fun hnz => hh'_sub j hnz hgj0
      apply hj
      simp [g', hgj0, hh'j0]
    have hg'_lt : suppCard g' < suppCard g := Finset.card_lt_card
      ⟨fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hg'_sub j hj,
       fun hall => by
        have hmem : j₁ ∈ ({j : κ | g j ≠ 0} : Finset κ) := by simp [hj₁_prop.left]
        have hmem' := hall hmem
        simp [hg'_j₁] at hmem'⟩
    have hg'_conf : Conformal g' := by
      refine ⟨W.sub_mem hg_mem (W.smul_mem t hh'_mem), hg'_ne, fun j hgj' => ?_⟩
      have hgj : g j ≠ 0 := hg'_sub j hgj'
      obtain ⟨hzj, hgz_pos⟩ := hg_conf j hgj
      refine ⟨hzj, ?_⟩
      -- Show `0 < g' j / g j`, so `g' j` has the exact same sign as `g j`.
      have hratio_pos : 0 < g' j / g j := by
        have hdecomp : g' j / g j = 1 - t * (h' j / g j) := by
          simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hgj]
        have hne_zero : g' j / g j ≠ 0 := div_ne_zero hgj' hgj
        rw [hdecomp] at hne_zero ⊢
        rcases le_or_gt (h' j / g j) 0 with hle0 | hgt0
        · have hnonpos : t * (h' j / g j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle0
          linarith
        · have hjS : j ∈ S := by simp [S, hgj, hgt0]
          have hmax := hj₁_max j hjS
          have hprod_le : t * (h' j / g j) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_left hmax ht_pos.le
            have h1 : t * (h' j₁ / g j₁) = 1 := by
              dsimp only [t]
              field_simp [hj₁_prop.left, hh'j₁]
            linarith
          exact lt_of_le_of_ne (by linarith) hne_zero.symm
      have hsame : g' j * z j = (g' j / g j) * (g j * z j) := by field_simp [hgj]
      rw [hsame]
      exact mul_pos hratio_pos hgz_pos
    exact absurd (hg_min g' hg'_conf) (not_le.mpr hg'_lt)
  intro j hgj
  have hgj_eq : g j = t * h' j := by
    have h0 : g' j = 0 := congrFun hg'_eq_zero j
    simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  exact (hh'_supp j).mp fun hh'0 => hgj (by simp [hgj_eq, hh'0])

/-- **Conformal circuit decomposition:** over any linearly ordered field, every `z ∈ W` is a sum of
at most `Fintype.card κ` circuits of `W`, each supported inside `supp(z)` and strictly sign-aligned
with `z` on its own support. -/
theorem exists_conformal_circuit_sum {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) (z : κ → K) (hz : z ∈ W) :
    ∃ pcs : List (κ → K),
      pcs.length ≤ Fintype.card κ ∧
      pcs.sum = z ∧
      ∀ g ∈ pcs, IsSubspaceCircuit W g ∧
        ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j := by
  suffices haux : ∀ s, ∀ z : κ → K, z ∈ W → suppCard z = s →
      ∃ pcs : List (κ → K),
        pcs.length ≤ s ∧
        pcs.sum = z ∧
        ∀ g ∈ pcs, IsSubspaceCircuit W g ∧
          ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j by
    obtain ⟨pcs, hlen, hsum, hmem⟩ := haux (suppCard z) z hz rfl
    have hcard : suppCard z ≤ Fintype.card κ := Finset.card_filter_le _ _
    exact ⟨pcs, hlen.trans hcard, hsum, hmem⟩
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro z hz hs
    by_cases hz0 : z = 0
    · subst hz0
      exact ⟨[], Nat.zero_le _, List.sum_nil, fun _ h => nomatch h⟩
    · obtain ⟨g₀, hg₀_circ, hg₀_conf⟩ := exists_conformal_circuit_of_ne_zero W hz hz0
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hg₀_circ.ne_zero
      have hj₀' : g₀ j₀ ≠ 0 := by simpa using hj₀
      let S : Finset κ := {j | g₀ j ≠ 0}
      have hS_ne : S.Nonempty := ⟨j₀, by simp [S, hj₀']⟩
      obtain ⟨j₁, hj₁S, hj₁_min⟩ := Finset.exists_min_image S (fun j => z j / g₀ j) hS_ne
      have hgj₁ : g₀ j₁ ≠ 0 := by simpa [S] using hj₁S
      have hratio_pos : ∀ j, g₀ j ≠ 0 → 0 < z j / g₀ j := fun j hgj => by
        obtain ⟨_, hpos⟩ := hg₀_conf j hgj
        have heq : z j / g₀ j = (g₀ j * z j) / (g₀ j ^ 2) := by field_simp [hgj]
        rw [heq]
        exact div_pos hpos (sq_pos_of_ne_zero hgj)
      let α : K := z j₁ / g₀ j₁
      have hα_pos : 0 < α := hratio_pos j₁ hgj₁
      let g₁ : κ → K := α • g₀
      let z' : κ → K := z - g₁
      have hg₁_circ : IsSubspaceCircuit W g₁ := hg₀_circ.smul hα_pos.ne'
      have hg₁_conf : ∀ j, g₁ j ≠ 0 → z j ≠ 0 ∧ 0 < g₁ j * z j := fun j hgj₁' => by
        have hgj₀ : g₀ j ≠ 0 := fun h0 => hgj₁' (by simp [g₁, h0])
        obtain ⟨hzj, hpos⟩ := hg₀_conf j hgj₀
        refine ⟨hzj, ?_⟩
        simp only [g₁, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact mul_pos hα_pos hpos
      have hz'_j₁ : z' j₁ = 0 := by
        simp [z', g₁, α, div_mul_cancel₀ _ hgj₁]
      have hz'_align : ∀ j, z' j ≠ 0 → z j ≠ 0 ∧ 0 < z' j * z j := fun j hzj' => by
        by_cases hgj : g₀ j = 0
        · have heq : z' j = z j := by simp [z', g₁, hgj]
          rw [← heq] at *
          exact ⟨hzj', mul_self_pos.mpr hzj'⟩
        · obtain ⟨hzj, hgz_pos⟩ := hg₀_conf j hgj
          have hjS : j ∈ S := by simp [S, hgj]
          have hle : α ≤ z j / g₀ j := hj₁_min j hjS
          have hdiff_ne : z j / g₀ j - α ≠ 0 := by
            intro h0
            apply hzj'
            have h1 : z j = α * g₀ j := by
              have hdiv : z j / g₀ j = α := sub_eq_zero.mp h0
              rw [← hdiv, div_mul_cancel₀ _ hgj]
            simp [z', g₁, h1]
          have hdiff_pos : 0 < z j / g₀ j - α := lt_of_le_of_ne (sub_nonneg.mpr hle) hdiff_ne.symm
          have hprod : z' j * z j = (z j / g₀ j - α) * (g₀ j * z j) := by
            simp only [z', g₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hgj]
          exact ⟨hzj, hprod ▸ mul_pos hdiff_pos hgz_pos⟩
      have hz'_lt : suppCard z' < s := by
        rw [← hs]
        refine Finset.card_lt_card ⟨fun j hj => ?_, fun hall => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (hz'_align j hj).left
        · have hzj₁ : z j₁ ≠ 0 := (hg₀_conf j₁ hgj₁).left
          have hmem : j₁ ∈ ({j : κ | z j ≠ 0} : Finset κ) := by simp [hzj₁]
          have hmem' := hall hmem
          simp [hz'_j₁] at hmem'
      obtain ⟨pcs', hlen', hsum', hmem'⟩ :=
        ih (suppCard z') hz'_lt z' (W.sub_mem hz hg₁_circ.mem) rfl
      refine ⟨g₁ :: pcs', by simp; omega, ?_, ?_⟩
      · rw [List.sum_cons, hsum']
        simp [z']
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg_in
        · exact ⟨hg₁_circ, hg₁_conf⟩
        · obtain ⟨hg_c, hg_z'⟩ := hmem' g hg_in
          refine ⟨hg_c, fun j hgj => ?_⟩
          obtain ⟨hz'j, hpos'⟩ := hg_z' j hgj
          obtain ⟨hzj, halign⟩ := hz'_align j hz'j
          refine ⟨hzj, ?_⟩
          have hid : g j * z j = (g j * z' j) * (z' j * z j) / (z' j ^ 2) := by
            field_simp [hz'j]
          rw [hid]
          exact div_pos (mul_pos hpos' halign) (sq_pos_of_ne_zero hz'j)

/-! ### Orthogonal Complement Duality over Linearly Ordered Fields -/

private theorem disjoint_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) : Disjoint W (dotOrthogonal W) := by
  rw [Submodule.disjoint_def]
  intro x hx hx_orth
  exact dotProduct_self_eq_zero.mp (hx_orth x hx)

private theorem finrank_add_finrank_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) :
    Module.finrank K W + Module.finrank K (dotOrthogonal W) = Fintype.card κ := by
  -- Map `u : κ → K` to `(w : W ↦ u ⬝ᵥ w.val)`; its kernel is `dotOrthogonal W`.
  let phi : (κ → K) →ₗ[K] Module.Dual K W :=
    { toFun := fun u =>
        { toFun := fun w => u ⬝ᵥ w.val
          map_add' := fun a b => dotProduct_add u a.val b.val
          map_smul' := fun c a => by simp [dotProduct_smul] }
      map_add' := fun u v => by ext w; exact add_dotProduct u v w.val
      map_smul' := fun c u => by ext w; simp [smul_dotProduct] }
  have hker : LinearMap.ker phi = dotOrthogonal W := by
    ext u
    simp [phi, LinearMap.mem_ker, LinearMap.ext_iff]
  have hrn := phi.finrank_range_add_finrank_ker
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrn
  have hle_dual : Module.finrank K (LinearMap.range phi) ≤ Module.finrank K W :=
    (Submodule.finrank_le (LinearMap.range phi)).trans_eq
      (Subspace.dual_finrank_eq (K := K) (V := W))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (dotOrthogonal W)
  rw [(disjoint_dotOrthogonal W).eq_bot, finrank_bot, add_zero] at hsup
  have hle_top : Module.finrank K (W ⊔ dotOrthogonal W : Submodule K (κ → K)) ≤ Fintype.card κ :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)
  omega

/-- Double orthogonal complement identity `dotOrthogonal (dotOrthogonal W) = W` over any linearly
ordered field. -/
theorem dotOrthogonal_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) :
    dotOrthogonal (dotOrthogonal W) = W := by
  have hle : W ≤ dotOrthogonal (dotOrthogonal W) := fun w hw u hu => by
    rw [dotProduct_comm]
    exact hu w hw
  have hcard1 := finrank_add_finrank_dotOrthogonal W
  have hcard2 := finrank_add_finrank_dotOrthogonal (dotOrthogonal W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Over any linearly ordered field, `W ⊔ dotOrthogonal W = ⊤`. -/
theorem sup_dotOrthogonal_eq_top {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) :
    W ⊔ dotOrthogonal W = ⊤ := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (dotOrthogonal W)
  rw [(disjoint_dotOrthogonal W).eq_bot, finrank_bot, add_zero,
    finrank_add_finrank_dotOrthogonal W] at hsup
  exact Submodule.eq_top_of_finrank_eq (hsup.trans (Module.finrank_fintype_fun_eq_card K).symm)

/-- The dot-product orthogonal complement of `range Aᵀ` is `ker A`. -/
theorem dotOrthogonal_range_transpose {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (A : Matrix ι κ K) :
    dotOrthogonal (LinearMap.range Aᵀ.mulVecLin) = LinearMap.ker A.mulVecLin := by
  classical
  ext u
  simp only [mem_dotOrthogonal_iff, LinearMap.mem_range, mulVecLin_apply,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker]
  constructor
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    change u ⬝ᵥ (Aᵀ *ᵥ Pi.single i 1) = 0 at hi
    rw [dotProduct_mulVec, vecMul_transpose] at hi
    simpa [dotProduct, Pi.single_apply] using hi
  · intro hu y
    rw [dotProduct_mulVec, vecMul_transpose, hu, zero_dotProduct]

/-- Over a linearly ordered field, the dot-product orthogonal complement of `ker A` is
`range Aᵀ`. -/
theorem dotOrthogonal_ker_mulVecLin {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ K) :
    dotOrthogonal (LinearMap.ker A.mulVecLin) = LinearMap.range Aᵀ.mulVecLin := by
  rw [← dotOrthogonal_range_transpose A, dotOrthogonal_dotOrthogonal]

/-- From any `u ∈ W` with `u i ≠ 0`, conformal circuit decomposition yields a single circuit `g`
of `W` conformal with `u` and satisfying `g i ≠ 0`. -/
private theorem exists_conformal_circuit_ne_zero_at {κ K : Type*} [Finite κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) {u : κ → K} (hu : u ∈ W) {i : κ} (hui : u i ≠ 0) :
    ∃ g : κ → K, IsSubspaceCircuit W g ∧
      (∀ k, g k ≠ 0 → u k ≠ 0 ∧ 0 < g k * u k) ∧ g i ≠ 0 := by
  have := Fintype.ofFinite κ
  obtain ⟨pcs, -, hsum, hpcs⟩ := exists_conformal_circuit_sum W u hu
  have hex : ∃ g ∈ pcs, g i ≠ 0 := by
    by_contra! hall
    have h0 : pcs.sum i = 0 := by
      rw [list_sum_apply]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact hall g hg
    rw [hsum] at h0
    exact hui h0
  obtain ⟨g, hg_in, hgi⟩ := hex
  obtain ⟨hg_circ, hg_conf⟩ := hpcs g hg_in
  exact ⟨g, hg_circ, hg_conf, hgi⟩

/-- Given a circuit `g` of `W` and distinct `i ≠ j` in `supp(g)`, there exists `u ∈ dotOrthogonal W`
with `u i = 1` that vanishes on `supp(g) \ {i, j}`. -/
private theorem exists_dual_vector_isolating_pair {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {g : κ → K} (hg : IsSubspaceCircuit W g)
    {i j : κ} (hij : i ≠ j) (hgi : g i ≠ 0) (hgj : g j ≠ 0) :
    ∃ u ∈ dotOrthogonal W, u i = 1 ∧ ∀ k, g k ≠ 0 → k ≠ i → k ≠ j → u k = 0 := by
  classical
  let R : Finset κ := ((univ.filter fun k : κ => g k ≠ 0).erase i).erase j
  let spanBasis : Submodule K (κ → K) :=
    Submodule.span K (Set.image (fun k : κ => Pi.single k (1 : K)) (R : Set κ))
  have hs_supp : ∀ x ∈ spanBasis, ∀ k, k ∉ R → x k = 0 := fun x hx k hk => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      have hne : k ≠ r := fun h => hk (h ▸ hr)
      simp [Pi.single_eq_of_ne hne]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hnot_mem : Pi.single i (1 : K) ∉ W ⊔ spanBasis := by
    intro hmem
    rw [Submodule.mem_sup] at hmem
    obtain ⟨w, hwW, s, hsR, hws⟩ := hmem
    have hij_notR : i ∉ R := by simp [R]
    have hjj_notR : j ∉ R := Finset.notMem_erase j _
    have hwi : w i = 1 := by
      simpa [hs_supp s hsR i hij_notR] using congrFun hws i
    have hwj : w j = 0 := by
      simpa [hs_supp s hsR j hjj_notR, Pi.single_eq_of_ne (Ne.symm hij)] using congrFun hws j
    have hw_ne : w ≠ 0 := fun h0 => by simp [h0] at hwi
    have hw_sub : ∀ k, w k ≠ 0 → g k ≠ 0 := fun k hwk => by
      by_cases hki : k = i
      · exact hki ▸ hgi
      by_cases hkR : k ∈ R
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkR))).right
      · exfalso
        exact hwk (by simpa [hs_supp s hsR k hkR, Pi.single_eq_of_ne hki] using congrFun hws k)
    exact hg.minimal_supp w hwW hw_ne hw_sub j hgj hwj
  have hex_orth : ∃ u ∈ dotOrthogonal (W ⊔ spanBasis), u i ≠ 0 := by
    by_contra! hall0
    have hmem_dd : Pi.single i (1 : K) ∈ dotOrthogonal (dotOrthogonal (W ⊔ spanBasis)) := by
      intro u hu
      simpa [dotProduct, Pi.single_apply] using hall0 u hu
    rw [dotOrthogonal_dotOrthogonal] at hmem_dd
    exact hnot_mem hmem_dd
  obtain ⟨u₀, hu₀, hu₀i⟩ := hex_orth
  refine ⟨(u₀ i)⁻¹ • u₀, fun w hw => ?_, inv_mul_cancel₀ hu₀i, fun k hgk hki hkj => ?_⟩
  · simp only [smul_dotProduct, smul_eq_mul]
    rw [hu₀ w (Submodule.mem_sup_left hw), mul_zero]
  · have hkR : k ∈ R := Finset.mem_erase.mpr
      ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨mem_univ k, hgk⟩⟩⟩
    have h0 := hu₀ (Pi.single k 1) (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hkR, rfl⟩))
    have hu₀k : u₀ k = 0 := by simpa [dotProduct, Pi.single_apply] using h0
    simp [hu₀k]

/-- One-way circuit imbalance transfer from `dotOrthogonal W` to `W`. -/
private theorem hasCircuitImbalanceLe_of_dotOrthogonal {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {κBound : K}
    (hOrth : HasCircuitImbalanceLe (dotOrthogonal W) κBound) :
    HasCircuitImbalanceLe W κBound := by
  classical
  obtain ⟨h1, hbound⟩ := hOrth
  refine ⟨h1, fun g hg i j hgj => ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (g i))
  by_cases hgi : g i = 0
  · simp only [hgi, abs_zero]
    exact mul_nonneg (zero_le_one.trans h1) (abs_nonneg _)
  obtain ⟨u, hu_mem, hui, huR⟩ := exists_dual_vector_isolating_pair hg hij hgi hgj
  obtain ⟨h, hh_circ, hh_conf, hhi⟩ :=
    exists_conformal_circuit_ne_zero_at (dotOrthogonal W) hu_mem (hui ▸ one_ne_zero)
  have hhR : ∀ k, g k ≠ 0 → k ≠ i → k ≠ j → h k = 0 := fun k hgk hki hkj => by
    by_contra hhk
    exact (hh_conf k hhk).left (huR k hgk hki hkj)
  have hdot : g ⬝ᵥ h = 0 := by
    rw [dotProduct_comm]
    exact hh_circ.mem g hg.mem
  have htwo : g i * h i + g j * h j = 0 := by
    have hsplit : ∑ k : κ, g k * h k =
        g i * h i + (g j * h j + ∑ k ∈ (univ.erase i).erase j, g k * h k) := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (univ.erase i).erase j, g k * h k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
      by_cases hgk : g k = 0
      · simp [hgk]
      · simp [hhR k hgk hki hkj]
    change ∑ k : κ, g k * h k = 0 at hdot
    rw [hsplit, hrest, add_zero] at hdot
    exact hdot
  have habs_eq : |g i| * |h i| = |g j| * |h j| := by
    have hneg : g i * h i = -(g j * h j) := eq_neg_of_add_eq_zero_left htwo
    calc |g i| * |h i| = |g i * h i| := (abs_mul _ _).symm
      _ = |-(g j * h j)| := by rw [hneg]
      _ = |g j| * |h j| := by rw [abs_neg, abs_mul]
  have hhj_le : |h j| ≤ κBound * |h i| := hbound h hh_circ j i hhi
  have hmul : |g i| * |h i| ≤ (κBound * |g j|) * |h i| := by
    calc |g i| * |h i| = |g j| * |h j| := habs_eq
      _ ≤ |g j| * (κBound * |h i|) := mul_le_mul_of_nonneg_left hhj_le (abs_nonneg _)
      _ = (κBound * |g j|) * |h i| := by ring
  exact le_of_mul_le_mul_right hmul (abs_pos.mpr hhi)

/-- **Orthogonal circuit-imbalance duality:** a subspace and its dot-product orthogonal complement
have identical circuit imbalance bounds over any linearly ordered field. -/
theorem hasCircuitImbalanceLe_dotOrthogonal_iff {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) (κBound : K) :
    HasCircuitImbalanceLe (dotOrthogonal W) κBound ↔ HasCircuitImbalanceLe W κBound :=
  ⟨hasCircuitImbalanceLe_of_dotOrthogonal,
   fun h => hasCircuitImbalanceLe_of_dotOrthogonal (by rwa [dotOrthogonal_dotOrthogonal])⟩

/-- **Primal–dual circuit imbalance equality (`κ(ker A) = κ(range Aᵀ)`):** the kernel of `A` and
the column space of `Aᵀ` satisfy identical circuit imbalance bounds. -/
theorem circuitImbalance_eq_dual {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ K) (κBound : K) :
    HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound ↔
      HasCircuitImbalanceLe (LinearMap.range Aᵀ.mulVecLin) κBound := by
  rw [← dotOrthogonal_range_transpose A]
  exact hasCircuitImbalanceLe_dotOrthogonal_iff (LinearMap.range Aᵀ.mulVecLin) κBound

/-- Uniform bound `Δ` on the absolute value of every square subdeterminant of an integer matrix. -/
@[expose] def HasMaxSubdetLe {ι κ : Type*} (A : Matrix ι κ ℤ) (Δ : ℕ) : Prop :=
  1 ≤ Δ ∧ ∀ (k : ℕ) (rSub : Fin k → ι) (cSub : Fin k → κ),
    Function.Injective rSub → Function.Injective cSub →
      |(A.submatrix rSub cSub).det| ≤ (Δ : ℤ)

/-- Columns of `AK` indexed by a proper subset `cSub` of `supp(g)` omitting `j ∈ supp(g)` are
linearly independent whenever `g` is a circuit of `ker(AK)`. -/
private theorem circuit_support_erase_linearIndependent {ι κ K : Type*} [Fintype κ]
    [Field K] (AK : Matrix ι κ K) {g : κ → K}
    (hg : IsSubspaceCircuit (LinearMap.ker AK.mulVecLin) g)
    {j : κ} (hgj : g j ≠ 0) {k : ℕ} {cSub : Fin k → κ} (hcSub_inj : Function.Injective cSub)
    (hcSub_supp : ∀ a, g (cSub a) ≠ 0) (hj_not_cSub : ∀ a, cSub a ≠ j) :
    LinearIndependent K (fun a : Fin k => fun r : ι => AK r (cSub a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hcomb
  by_contra! hne
  obtain ⟨a₀, ha₀⟩ := hne
  let w : κ → K := Function.extend cSub coeff (0 : κ → K)
  have hw_cSub : ∀ a : Fin k, w (cSub a) = coeff a := hcSub_inj.extend_apply coeff (0 : κ → K)
  have hw_out : ∀ c, (¬∃ a : Fin k, cSub a = c) → w c = 0 := fun c hc =>
    Function.extend_apply' coeff (0 : κ → K) c hc
  have hw_ne : w ≠ 0 := fun h0 => ha₀ (by simpa [hw_cSub a₀] using congrFun h0 (cSub a₀))
  have hwj : w j = 0 := hw_out j fun ⟨a, ha⟩ => hj_not_cSub a ha
  have hw_sub : ∀ c, w c ≠ 0 → g c ≠ 0 := fun c hwc => by
    by_cases hc : ∃ a : Fin k, cSub a = c
    · obtain ⟨a, rfl⟩ := hc
      exact hcSub_supp a
    · exact False.elim (hwc (hw_out c hc))
  have hw_ker : w ∈ LinearMap.ker AK.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext r
    change ∑ c : κ, AK r c * w c = 0
    have hsum : ∑ c : κ, AK r c * w c = ∑ a : Fin k, coeff a * AK r (cSub a) := by
      rw [← Finset.sum_subset (Finset.subset_univ (univ.image cSub))]
      · rw [Finset.sum_image fun a _ b _ hab => hcSub_inj hab]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hw_cSub a, mul_comm]
      · intro c _ hc_not
        have hnc : ¬∃ a : Fin k, cSub a = c := by simpa using hc_not
        simp [hw_out c hnc]
    rw [hsum]
    simpa using congrFun hcomb r
  exact hg.minimal_supp w hw_ker hw_ne hw_sub j hgj hwj

/-- Any `k` linearly independent columns of `AK` contain a nonsingular `k × k` row submatrix. -/
private theorem exists_nonsing_rowSub_of_col_li {ι κ K : Type*} [Finite ι]
    [Field K] (AK : Matrix ι κ K) {k : ℕ} {cSub : Fin k → κ}
    (hcol_li : LinearIndependent K (fun a : Fin k => fun r : ι => AK r (cSub a))) :
    ∃ rSub : Fin k → ι, Function.Injective rSub ∧ (AK.submatrix rSub cSub).det ≠ 0 := by
  have := Fintype.ofFinite ι
  let M : Matrix ι (Fin k) K := AK.submatrix id cSub
  have hrank_M : M.rank = k := by
    rw [← finrank_span_range_col, show M.col = fun a r => AK r (cSub a) from rfl,
      finrank_span_eq_card hcol_li, Fintype.card_fin]
  obtain ⟨rRaw, cRaw, hrRaw_inj, -, hdetRaw_ne⟩ := Matrix.exists_submatrix_det_ne_zero M
  let eRk : Fin k ≃ Fin M.rank := finCongr hrank_M.symm
  refine ⟨rRaw ∘ eRk, hrRaw_inj.comp eRk.injective, fun hdet0 => ?_⟩
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  apply hdetRaw_ne (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v ∘ eRk.symm, ?_, ?_⟩)
  · intro h0
    exact hv_ne (funext fun t => by simpa using congrFun h0 (eRk t))
  · ext b
    change ∑ u : Fin M.rank, v (eRk.symm u) * AK (rRaw u) (cSub (cRaw b)) = 0
    rw [← eRk.sum_comp]
    simpa [vecMul, dotProduct] using congrFun hv0 (cRaw b)

/-- **Cramer–subdeterminant upper bound (`κ(ker A) ≤ Δ(A)`):** for any integer matrix `A` whose
square subdeterminants have magnitude at most `Δ ≥ 1`, the circuit imbalance of `ker(A)` over any
linearly ordered field `K` is bounded by `Δ`. -/
theorem circuitImbalance_le_maxSubdet {ι κ K : Type*} [Finite ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι κ ℤ) {Δ : ℕ} (hΔ : HasMaxSubdetLe A Δ) :
    HasCircuitImbalanceLe (LinearMap.ker (A.map (Int.cast : ℤ → K)).mulVecLin) (Δ : K) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hΔ1, hsubdet⟩ := hΔ
  set AK : Matrix ι κ K := A.map (Int.cast : ℤ → K)
  refine ⟨by exact_mod_cast hΔ1, fun g hg i j hgj => ?_⟩
  by_cases hij : i = j
  · subst hij
    have h1K : (1 : K) ≤ (Δ : K) := by exact_mod_cast hΔ1
    simpa using mul_le_mul_of_nonneg_right h1K (abs_nonneg (g i))
  by_cases hgi : g i = 0
  · simp only [hgi, abs_zero]
    positivity
  let S' : Finset κ := (univ.filter fun c : κ => g c ≠ 0).erase j
  let k : ℕ := S'.card
  let e : Fin k ≃ S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  let cSub : Fin k → κ := fun a => (e a).val
  have hcSub_inj : Function.Injective cSub := fun a b hab => e.injective (Subtype.ext hab)
  have hj_not_cSub : ∀ a : Fin k, cSub a ≠ j := fun a ha =>
    (Finset.mem_erase.mp (e a).property).left ha
  have hcol_li := circuit_support_erase_linearIndependent AK hg hgj hcSub_inj
    (fun a => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (e a).property)).right) hj_not_cSub
  obtain ⟨rSub, hrSub_inj, hBK_det_ne⟩ := exists_nonsing_rowSub_of_col_li AK hcol_li
  let B : Matrix (Fin k) (Fin k) ℤ := A.submatrix rSub cSub
  let BK : Matrix (Fin k) (Fin k) K := AK.submatrix rSub cSub
  have hdet_cast : ∀ f : Fin k → κ, (AK.submatrix rSub f).det =
      (((A.submatrix rSub f).det : ℤ) : K) := fun f => by
    have hmap : AK.submatrix rSub f = (A.submatrix rSub f).map (Int.castRingHom K) := by
      ext u v
      simp [AK]
    rw [hmap]
    exact ((Int.castRingHom K).map_det (A.submatrix rSub f)).symm
  have hB_abs_ge : (1 : K) ≤ |(B.det : K)| := by
    have hB_det_ne : B.det ≠ 0 := fun h0 => hBK_det_ne (by rw [hdet_cast cSub, h0, Int.cast_zero])
    exact_mod_cast Int.one_le_abs hB_det_ne
  have hi_mem : i ∈ S' :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩⟩
  let a₀ : Fin k := e.symm ⟨i, hi_mem⟩
  have hcSub_a₀ : cSub a₀ = i := by simp [cSub, a₀]
  let colJ : Fin k → K := fun t => -g j * AK (rSub t) j
  have hBg : BK *ᵥ (fun a : Fin k => g (cSub a)) = colJ := by
    have hker : AK *ᵥ g = 0 := by simpa using hg.mem
    ext t
    have hrow : ∑ c : κ, AK (rSub t) c * g c = 0 := congrFun hker (rSub t)
    have hsplit : ∑ c : κ, AK (rSub t) c * g c =
        AK (rSub t) j * g j + ∑ a : Fin k, AK (rSub t) (cSub a) * g (cSub a) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [← Finset.sum_subset (show S' ⊆ univ.erase j from fun c hc =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).left, Finset.mem_univ c⟩)]
      · rw [← Finset.sum_coe_sort S', ← Equiv.sum_comp e]
      · intro c hc_er hc_notS'
        have hgc0 : g c = 0 := by
          by_contra hnz
          exact hc_notS' (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hc_er).left, Finset.mem_filter.mpr ⟨mem_univ c, hnz⟩⟩)
        simp [hgc0]
    rw [hsplit] at hrow
    change ∑ a : Fin k, AK (rSub t) (cSub a) * g (cSub a) = -g j * AK (rSub t) j
    linarith
  have hcramer : BK.det * g (cSub a₀) = (BK.updateCol a₀ colJ).det := by
    have hinv : g (cSub a₀) = (BK⁻¹ *ᵥ colJ) a₀ := by
      have h1 : BK⁻¹ *ᵥ (BK *ᵥ fun a => g (cSub a)) = BK⁻¹ *ᵥ colJ := congrArg (BK⁻¹ *ᵥ ·) hBg
      rw [mulVec_mulVec, nonsing_inv_mul BK (isUnit_iff_ne_zero.mpr hBK_det_ne), one_mulVec] at h1
      exact congrFun h1 a₀
    rw [hinv, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer BK colJ
      (isUnit_iff_ne_zero.mpr hBK_det_ne)]
    rfl
  let cSub' : Fin k → κ := Function.update cSub a₀ j
  have hcSub'_inj : Function.Injective cSub' := fun u v huv => by
    by_cases hu : u = a₀ <;> by_cases hv : v = a₀
    · exact hu.trans hv.symm
    · exact False.elim (hj_not_cSub v (by simpa [cSub', hu, hv] using huv.symm))
    · exact False.elim (hj_not_cSub u (by simpa [cSub', hu, hv] using huv))
    · exact hcSub_inj (by simpa [cSub', hu, hv] using huv)
  have hupd_eq : (BK.updateCol a₀ colJ).det =
      (-g j) * (((A.submatrix rSub cSub').det : ℤ) : K) := by
    have hmat : BK.updateCol a₀ colJ =
        (AK.submatrix rSub cSub').updateCol a₀
          ((-g j) • fun t => (AK.submatrix rSub cSub') t a₀) := by
      ext t b
      by_cases hb : b = a₀
      · subst hb
        simp [colJ, cSub']
      · simp [BK, cSub', hb]
    rw [hmat, det_updateCol_smul, updateCol_eq_self, hdet_cast cSub']
  rw [hcSub_a₀, hupd_eq] at hcramer
  calc |g i| = 1 * |g i| := (one_mul _).symm
    _ ≤ |(B.det : K)| * |g i| := mul_le_mul_of_nonneg_right hB_abs_ge (abs_nonneg _)
    _ = |BK.det * g i| := by rw [← hdet_cast cSub, abs_mul]
    _ = |(-g j) * (((A.submatrix rSub cSub').det : ℤ) : K)| := by rw [hcramer]
    _ = |g j| * |(((A.submatrix rSub cSub').det : ℤ) : K)| := by rw [abs_mul, abs_neg]
    _ ≤ |g j| * (Δ : K) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hsubdet k rSub cSub' hrSub_inj hcSub'_inj)
          (abs_nonneg _)
    _ = (Δ : K) * |g j| := mul_comm _ _

/-! ## Section 2: Convex QP KKT Cross-Monotonicity & Circuit-Imbalance Active-Set Crossover -/

/-- **Convex QP KKT cross-monotonicity identity:** for any matrix `Q` (specializing at `Q = 0` to
linear programming), any primal-dual feasible point `(x, y, s)` and any primal-dual optimal point
`(xStar, yStar, sStar)` satisfying complementary slackness `xStar ⬝ᵥ sStar = 0`, we have
`xStar ⬝ᵥ s + sStar ⬝ᵥ x + (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) = x ⬝ᵥ s`. -/
theorem convexQP_kkt_cross_identity {ι κ K : Type*} [Fintype ι] [Fintype κ] [CommRing K]
    (Q : Matrix κ κ K) (A : Matrix ι κ K) (b : ι → K) (c : κ → K)
    (x xStar s sStar : κ → K) (y yStar : ι → K)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : Q *ᵥ x - Aᵀ *ᵥ y - s = -c)
    (hDualStar : Q *ᵥ xStar - Aᵀ *ᵥ yStar - sStar = -c)
    (hComp : xStar ⬝ᵥ sStar = 0) :
    xStar ⬝ᵥ s + sStar ⬝ᵥ x + (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) = x ⬝ᵥ s := by
  have hQdiff : Q *ᵥ (x - xStar) = Aᵀ *ᵥ (y - yStar) + (s - sStar) := by
    have hsub := congrArg₂ (· - ·) hDual hDualStar
    simp only [sub_neg_eq_add, neg_add_cancel] at hsub
    rw [mulVec_sub, mulVec_sub]
    ext j
    have hj := congrFun hsub j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢
    calc (Q *ᵥ x) j - (Q *ᵥ xStar) j
        = ((Q *ᵥ x) j - (Aᵀ *ᵥ y) j - s j - ((Q *ᵥ xStar) j - (Aᵀ *ᵥ yStar) j - sStar j)) +
            ((Aᵀ *ᵥ y) j - (Aᵀ *ᵥ yStar) j + (s j - sStar j)) := by ring
      _ = (Aᵀ *ᵥ y) j - (Aᵀ *ᵥ yStar) j + (s j - sStar j) := by rw [hj, zero_add]
  have horth : (x - xStar) ⬝ᵥ (Aᵀ *ᵥ (y - yStar)) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_sub, hAx, hAxStar, sub_self, zero_dotProduct]
  rw [hQdiff, dotProduct_add, horth, zero_add, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hComp, sub_zero, dotProduct_comm x sStar]
  ring

private theorem single_le_dotProduct_of_nonneg {κ K : Type*} [Fintype κ]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : κ → K} (hu : 0 ≤ u) (hv : 0 ≤ v) (j : κ) :
    u j * v j ≤ u ⬝ᵥ v := by
  classical
  change u j * v j ≤ ∑ k : κ, u k * v k
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hu k) (hv k)) (Finset.mem_univ j)

/-- **PSD convex QP coordinate and curvature bounds:** for any positive semidefinite `Q` (including
rank-deficient `Q` and `Q = 0`), any nonnegative KKT-feasible `(x, y, s)` bounds the curvature gap
`(x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) ≤ x ⬝ᵥ s` and every coordinate of `xStar` and `sStar`. -/
theorem convexQP_kkt_coord_bounds {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : Matrix κ κ K} {A : Matrix ι κ K} {b : ι → K} {c : κ → K}
    {x xStar s sStar : κ → K} {y yStar : ι → K}
    (hPSD : ∀ d : κ → K, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hxStar : 0 ≤ xStar) (hsStar : 0 ≤ sStar)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : Q *ᵥ x - Aᵀ *ᵥ y - s = -c)
    (hDualStar : Q *ᵥ xStar - Aᵀ *ᵥ yStar - sStar = -c)
    (hComp : xStar ⬝ᵥ sStar = 0) :
    (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) ≤ x ⬝ᵥ s ∧
      (∀ j, 0 < s j → xStar j ≤ (x ⬝ᵥ s) / s j) ∧
      (∀ j, 0 < x j → sStar j ≤ (x ⬝ᵥ s) / x j) := by
  have hid := convexQP_kkt_cross_identity Q A b c x xStar s sStar y yStar
    hAx hAxStar hDual hDualStar hComp
  have hxs_nonneg : 0 ≤ xStar ⬝ᵥ s :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hxStar k) (hs k)
  have hsx_nonneg : 0 ≤ sStar ⬝ᵥ x :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hsStar k) (hx k)
  have hq_nonneg : 0 ≤ (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) := hPSD (x - xStar)
  refine ⟨by linarith, fun j hsj => ?_, fun j hxj => ?_⟩
  · rw [le_div_iff₀ hsj]
    have hterm := single_le_dotProduct_of_nonneg hxStar hs j
    linarith
  · rw [le_div_iff₀ hxj]
    have hterm := single_le_dotProduct_of_nonneg hsStar hx j
    linarith

private theorem eq_zero_of_dotProduct_eq_zero_of_pos {κ K : Type*} [Fintype κ]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {u v : κ → K} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdot : u ⬝ᵥ v = 0) {i : κ} (hvi : 0 < v i) :
    u i = 0 := by
  have hle := single_le_dotProduct_of_nonneg hu hv i
  rw [hdot] at hle
  have hge : 0 ≤ u i * v i := mul_nonneg (hu i) (hv i)
  have heq : u i * v i = 0 := le_antisymm hle hge
  exact (mul_eq_zero.mp heq).resolve_right hvi.ne'

/-- Subspace-level active-set lemma shared by primal circuit and dual cocircuit crossover: given a
circuit `g` of `W` normalized with `g i = 1` that is orthogonal to `u - uStar`, cross-orthogonality
`(v - vStar) ⬝ᵥ (u - uStar) = 0`, and complementary slackness `uStar ⬝ᵥ vStar = 0`, a strict gap at
coordinate `i` forces `0 < uStar i`, hence `vStar i = 0`. -/
private theorem active_set_zero_of_subspace_circuit {κ K : Type*} [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W : Submodule K (κ → K)} {u uStar v vStar g : κ → K} {κBound : K} {i : κ}
    (hκ : HasCircuitImbalanceLe W κBound)
    (hg : IsSubspaceCircuit W g) (hgi : g i = 1)
    (hu_nonneg : 0 ≤ u) (hv_pos : ∀ j, 0 < v j)
    (huStar_nonneg : 0 ≤ uStar) (hvStar_nonneg : 0 ≤ vStar)
    (horth_vu : (v - vStar) ⬝ᵥ (u - uStar) = 0)
    (hg_orth : g ⬝ᵥ (u - uStar) = 0)
    (hComp : vStar ⬝ᵥ uStar = 0)
    (hCert : κBound * ∑ j ∈ univ.erase i, (u j + (v ⬝ᵥ u) / v j) < u i) :
    vStar i = 0 := by
  have hid_vu : vStar ⬝ᵥ u + uStar ⬝ᵥ v = v ⬝ᵥ u := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hComp, sub_zero,
      dotProduct_comm v uStar] at horth_vu
    linarith
  have hv_nonneg : 0 ≤ v := fun j => (hv_pos j).le
  have hvu_nonneg : 0 ≤ vStar ⬝ᵥ u :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hvStar_nonneg j) (hu_nonneg j)
  have huStar_le : ∀ j, uStar j ≤ (v ⬝ᵥ u) / v j := fun j => by
    rw [le_div_iff₀ (hv_pos j)]
    have hterm := single_le_dotProduct_of_nonneg huStar_nonneg hv_nonneg j
    linarith
  have hsplit : (u i - uStar i) + ∑ j ∈ univ.erase i, g j * (u j - uStar j) = 0 := by
    have hsum := Finset.add_sum_erase univ (fun j => g j * (u j - uStar j)) (Finset.mem_univ i)
    change ∑ j : κ, g j * (u j - uStar j) = 0 at hg_orth
    rw [← hsum, hgi, one_mul] at hg_orth
    exact hg_orth
  have hdiff_le : u i - uStar i ≤ κBound * ∑ j ∈ univ.erase i, (u j + (v ⬝ᵥ u) / v j) := by
    have heq : u i - uStar i = ∑ j ∈ univ.erase i, (-g j) * (u j - uStar j) := by
      have hneg : u i - uStar i = -(∑ j ∈ univ.erase i, g j * (u j - uStar j)) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [hneg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hgj_le : |g j| ≤ κBound := by
      have h1 := hκ.right g hg j i (by rw [hgi]; exact one_ne_zero)
      simpa [hgi] using h1
    have h_udiff : |u j - uStar j| ≤ u j + (v ⬝ᵥ u) / v j := by
      have htri : |u j - uStar j| ≤ |u j| + |uStar j| := abs_sub _ _
      rw [abs_of_nonneg (hu_nonneg j), abs_of_nonneg (huStar_nonneg j)] at htri
      linarith [huStar_le j]
    have hprod_le : (-g j) * (u j - uStar j) ≤ |g j| * |u j - uStar j| := by
      calc (-g j) * (u j - uStar j) ≤ |(-g j) * (u j - uStar j)| := le_abs_self _
        _ = |g j| * |u j - uStar j| := by rw [abs_mul, abs_neg]
    exact hprod_le.trans (mul_le_mul hgj_le h_udiff (abs_nonneg _)
      (zero_le_one.trans hκ.left))
  have huStar_pos : 0 < uStar i := by linarith
  exact eq_zero_of_dotProduct_eq_zero_of_pos hvStar_nonneg huStar_nonneg hComp huStar_pos

/-- **Exact circuit-imbalance primal active-set crossover:** if `g` is a circuit of `ker(A)`
normalized with `g i = 1` and `s i` exceeds `κBound * ∑_{j ≠ i} (s j + (x ⬝ᵥ s) / x j)` at an
interior primal-dual point `(x, s)`, then `xStar i = 0` in *every* optimal primal solution. -/
theorem optimal_eq_zero_of_circuit_slack_gt {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix ι κ K} {b : ι → K} {x xStar s sStar : κ → K}
    {g : κ → K} {κBound : K} {i : κ}
    (hκ : HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound)
    (hg : IsSubspaceCircuit (LinearMap.ker A.mulVecLin) g) (hgi : g i = 1)
    (hx_pos : ∀ j, 0 < x j) (hs_nonneg : 0 ≤ s)
    (hxStar_nonneg : 0 ≤ xStar) (hsStar_nonneg : 0 ≤ sStar)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : s - sStar ∈ LinearMap.range Aᵀ.mulVecLin)
    (hComp : xStar ⬝ᵥ sStar = 0)
    (hCert : κBound * ∑ j ∈ univ.erase i, (s j + (x ⬝ᵥ s) / x j) < s i) :
    xStar i = 0 := by
  obtain ⟨yDiff, hyDiff⟩ := hDual
  have horth_xs : (x - xStar) ⬝ᵥ (s - sStar) = 0 := by
    rw [← hyDiff, mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, mulVec_sub, hAx, hAxStar,
      sub_self, zero_dotProduct]
  have hg_orth : g ⬝ᵥ (s - sStar) = 0 := by
    have hAg : A *ᵥ g = 0 := by simpa using hg.mem
    rw [← hyDiff, mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, hAg, zero_dotProduct]
  exact active_set_zero_of_subspace_circuit hκ hg hgi hs_nonneg hx_pos hsStar_nonneg
    hxStar_nonneg horth_xs hg_orth hComp hCert

/-- **Dual cocircuit active-set crossover:** using `circuitImbalance_eq_dual`, if `h` is a circuit
of `range Aᵀ` normalized with `h i = 1` and `x i` exceeds
`κBound * ∑_{j ≠ i} (x j + (x ⬝ᵥ s) / s j)`, then `sStar i = 0` in *every* optimal dual slack. -/
theorem optimal_slack_eq_zero_of_cocircuit_primal_gt {ι κ K : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix ι κ K} {b : ι → K} {x xStar s sStar : κ → K}
    {h : κ → K} {κBound : K} {i : κ}
    (hκ : HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound)
    (hh : IsSubspaceCircuit (LinearMap.range Aᵀ.mulVecLin) h) (hhi : h i = 1)
    (hx_nonneg : 0 ≤ x) (hs_pos : ∀ j, 0 < s j)
    (hxStar_nonneg : 0 ≤ xStar) (hsStar_nonneg : 0 ≤ sStar)
    (hAx : A *ᵥ x = b) (hAxStar : A *ᵥ xStar = b)
    (hDual : s - sStar ∈ LinearMap.range Aᵀ.mulVecLin)
    (hComp : xStar ⬝ᵥ sStar = 0)
    (hCert : κBound * ∑ j ∈ univ.erase i, (x j + (x ⬝ᵥ s) / s j) < x i) :
    sStar i = 0 := by
  obtain ⟨yDiff, hyDiff⟩ := hDual
  obtain ⟨yH, hyH⟩ := hh.mem
  have horth_sx : (s - sStar) ⬝ᵥ (x - xStar) = 0 := by
    rw [dotProduct_comm, ← hyDiff, mulVecLin_apply, dotProduct_mulVec, vecMul_transpose,
      mulVec_sub, hAx, hAxStar, sub_self, zero_dotProduct]
  have hh_orth : h ⬝ᵥ (x - xStar) = 0 := by
    change Aᵀ *ᵥ yH = h at hyH
    rw [← hyH, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, mulVec_sub, hAx, hAxStar,
      sub_self, zero_dotProduct]
  exact active_set_zero_of_subspace_circuit ((circuitImbalance_eq_dual A κBound).mp hκ) hh hhi
    hx_nonneg hs_pos hxStar_nonneg hsStar_nonneg horth_sx hh_orth
    (by rwa [dotProduct_comm]) (by simpa only [dotProduct_comm s x] using hCert)

/-! ## Section 3: Self-Contained Tardos Ceiling-Rounding Contraction -/

/-- Tardos objective-rounding scale `n ^ 2 * κBound + 2 * n`. -/
@[expose] def tardosScale {K : Type*} [Semiring K] (n : ℕ) (κBound : K) : K :=
  (n : K) ^ 2 * κBound + 2 * (n : K)

/-- Computable `ℓ_∞` norm `max_{j} |p j|` (returning `0` on empty index types). -/
@[expose] def vecInfNorm {κ K : Type*} [Fintype κ] [AddCommGroup K] [LinearOrder K]
    (p : κ → K) : K :=
  (insert (0 : K) (univ.image fun j => |p j|)).max' (insert_nonempty _ _)

theorem abs_le_vecInfNorm {κ K : Type*} [Fintype κ] [AddCommGroup K] [LinearOrder K]
    (p : κ → K) (j : κ) : |p j| ≤ vecInfNorm p :=
  Finset.le_max' _ |p j|
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun k : κ => |p k|) (Finset.mem_univ j)))

theorem vecInfNorm_nonneg {κ K : Type*} [Fintype κ] [AddCommGroup K] [LinearOrder K]
    (p : κ → K) : 0 ≤ vecInfNorm p :=
  Finset.le_max' _ _ (Finset.mem_insert_self 0 _)

theorem exists_abs_eq_vecInfNorm_of_ne_zero {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : κ → K} (hp : p ≠ 0) :
    0 < vecInfNorm p ∧ ∃ j₀ : κ, |p j₀| = vecInfNorm p := by
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hp
  have hpos : 0 < vecInfNorm p := (abs_pos.mpr hj₁).trans_le (abs_le_vecInfNorm p j₁)
  have hmem := Finset.max'_mem (insert (0 : K) (univ.image fun j => |p j|)) (insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · exact absurd h0 hpos.ne'
  · obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp himg
    exact ⟨hpos, j₀, hj₀⟩

/-- Tardos ceiling-rounded integer objective `⌈tardosScale (card κ) κBound * p j / ‖p‖_∞⌉`. -/
@[expose] def tardosCeilObj {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [FloorRing K]
    (κBound : K) (p : κ → K) (j : κ) : ℤ :=
  ⌈tardosScale (Fintype.card κ) κBound * p j / vecInfNorm p⌉

/-- Rounding residual `⌈M · p j / ‖p‖_∞⌉ - (M / ‖p‖_∞) · p j` lies in `[0, 1)`. -/
private theorem tardosCeilObj_rem_bounds {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    (κBound : K) (p : κ → K) (j : κ) :
    let r := (tardosCeilObj κBound p j : K) -
      (tardosScale (Fintype.card κ) κBound / vecInfNorm p) * p j
    0 ≤ r ∧ r < 1 := by
  intro r
  dsimp only [r, tardosCeilObj]
  rw [div_mul_eq_mul_div, sub_nonneg, sub_lt_iff_lt_add']
  exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

/-- Coordinate magnitude bound for Tardos's ceiling-rounded objective:
`|(tardosCeilObj κBound p j : K)| ≤ tardosScale (Fintype.card κ) κBound + 1`. -/
private theorem tardosCeilObj_abs_le {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {κBound : K} (hκ_pos : 0 < κBound) {p : κ → K} (hp_ne : p ≠ 0) (j : κ) :
    |(tardosCeilObj κBound p j : K)| ≤ tardosScale (Fintype.card κ) κBound + 1 := by
  obtain ⟨hpMax_pos, j₀, -⟩ := exists_abs_eq_vecInfNorm_of_ne_zero hp_ne
  have hn_pos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨j₀⟩
  set M : K := tardosScale (Fintype.card κ) κBound
  have hM_pos : 0 < M := by
    dsimp only [M, tardosScale]
    positivity
  obtain ⟨hr_nonneg, hr_lt_one⟩ := tardosCeilObj_rem_bounds κBound p j
  set r : K := (tardosCeilObj κBound p j : K) - (M / vecInfNorm p) * p j
  have hscaled : |(M / vecInfNorm p) * p j| ≤ M := by
    rw [abs_mul, abs_of_pos (div_pos hM_pos hpMax_pos), div_mul_eq_mul_div, div_le_iff₀ hpMax_pos]
    exact mul_le_mul_of_nonneg_left (abs_le_vecInfNorm p j) hM_pos.le
  have habs_r : |r| ≤ 1 := by
    rw [abs_of_nonneg hr_nonneg]
    exact hr_lt_one.le
  have heq : (tardosCeilObj κBound p j : K) = (M / vecInfNorm p) * p j + r := by simp [r]
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hscaled habs_r)

/-- Every dual feasible slack `sTilde ≥ 0` of the Tardos ceiling-rounded LP has at least one
coordinate satisfying `(Fintype.card κ : K) * κBound + 1 ≤ sTilde i`. -/
private theorem exists_tardos_dual_slack_ge {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {A : Matrix ι κ K} {p sTilde : κ → K} {yTilde : ι → K} {κBound : K}
    (hκ_pos : 0 < κBound) (hp_ker : A *ᵥ p = 0) (hp_ne : p ≠ 0)
    (hsTilde_nonneg : 0 ≤ sTilde)
    (hDualTilde : Aᵀ *ᵥ yTilde + sTilde = fun j => (tardosCeilObj κBound p j : K)) :
    ∃ i : κ, (Fintype.card κ : K) * κBound + 1 ≤ sTilde i := by
  set n : ℕ := Fintype.card κ
  obtain ⟨hpMax_pos, j₀, hj₀_max⟩ := exists_abs_eq_vecInfNorm_of_ne_zero hp_ne
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨j₀⟩
  set M : K := tardosScale n κBound
  have hM_pos : 0 < M := by
    dsimp only [M, tardosScale]
    positivity
  set cT : κ → K := fun j => (tardosCeilObj κBound p j : K)
  let r : κ → K := fun j => cT j - (M / vecInfNorm p) * p j
  have hr_bd : ∀ j, 0 ≤ r j ∧ r j < 1 := tardosCeilObj_rem_bounds κBound p
  have hp_sTilde : p ⬝ᵥ sTilde = p ⬝ᵥ cT := by
    have hs_eq : sTilde = cT - Aᵀ *ᵥ yTilde := eq_sub_of_add_eq' hDualTilde
    rw [hs_eq, dotProduct_sub, dotProduct_mulVec, vecMul_transpose, hp_ker, zero_dotProduct,
      sub_zero]
  have hp_self_ge : vecInfNorm p ^ 2 ≤ p ⬝ᵥ p := by
    rw [← hj₀_max, sq_abs, sq]
    change p j₀ * p j₀ ≤ ∑ k : κ, p k * p k
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (p k)) (Finset.mem_univ j₀)
  have hp_r_ge : -((n : K) * vecInfNorm p) ≤ p ⬝ᵥ r := by
    have hsum : ∑ _k : κ, -vecInfNorm p ≤ ∑ k : κ, p k * r k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hpk : -vecInfNorm p ≤ p k := neg_le_of_abs_le (abs_le_vecInfNorm p k)
      rcases le_or_gt 0 (p k) with hp0 | hp0
      · exact (neg_nonpos.mpr (vecInfNorm_nonneg p)).trans (mul_nonneg hp0 (hr_bd k).1)
      · have h1 : p k * 1 ≤ p k * r k := mul_le_mul_of_nonpos_left (hr_bd k).2.le hp0.le
        linarith
    change -((n : K) * vecInfNorm p) ≤ ∑ k : κ, p k * r k
    simpa [n, Finset.sum_const, nsmul_eq_mul] using hsum
  have hp_cT_ge : ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) ≤ p ⬝ᵥ cT := by
    have hcT_split : p ⬝ᵥ cT = (M / vecInfNorm p) * (p ⬝ᵥ p) + p ⬝ᵥ r := by
      have heq : cT = (M / vecInfNorm p) • p + r := by ext k; simp [r]
      rw [heq, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : M * vecInfNorm p ≤ (M / vecInfNorm p) * (p ⬝ᵥ p) := by
      have hmul := mul_le_mul_of_nonneg_left hp_self_ge (div_pos hM_pos hpMax_pos).le
      have hsimp : (M / vecInfNorm p) * vecInfNorm p ^ 2 = M * vecInfNorm p := by
        field_simp [hpMax_pos.ne']
      linarith
    have hident : M * vecInfNorm p - (n : K) * vecInfNorm p =
        ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) := by
      dsimp only [M, tardosScale]
      ring
    linarith
  by_contra! hall_lt
  have hle1 : p ⬝ᵥ sTilde ≤ ∑ k : κ, vecInfNorm p * sTilde k := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc p k * sTilde k ≤ |p k| * sTilde k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hsTilde_nonneg k)
      _ ≤ vecInfNorm p * sTilde k :=
          mul_le_mul_of_nonneg_right (abs_le_vecInfNorm p k) (hsTilde_nonneg k)
  have hlt2 : ∑ k : κ, vecInfNorm p * sTilde k <
      ∑ _k : κ, vecInfNorm p * ((n : K) * κBound + 1) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨j₀⟩) fun k _ =>
      mul_lt_mul_of_pos_left (hall_lt k) hpMax_pos
  have heq3 : (∑ _k : κ, vecInfNorm p * ((n : K) * κBound + 1)) =
      ((n : K) * κBound + 1) * ((n : K) * vecInfNorm p) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    ring
  linarith [hp_sTilde]

/-- **Tardos ceiling-rounding contraction theorem:** projecting `c` onto `0 ≠ p ∈ ker(A)`
(`c - p ∈ range Aᵀ`) and solving the rounded integer-objective LP with
`cTilde j = tardosCeilObj κBound p j` guarantees:
1. `|(cTilde j : K)| ≤ tardosScale n κBound + 1` (completely independent of `b` and `c`),
2. `∃ i, n * κBound + 1 ≤ sTilde i` at any rounded dual feasible `sTilde`, and
3. for every optimal primal-dual pair `(xStar, yStar, sStar)` of the *unrounded* LP `(A, b, c)`,
   every coordinate `i` with `n * κBound < sTilde i` satisfies `xStar i = 0`. -/
theorem tardos_ceil_round_fixes_variable {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {A : Matrix ι κ K} {b : ι → K} {c p : κ → K} {κBound : K}
    {xTilde sTilde xStar sStar : κ → K} {yTilde yStar : ι → K}
    (hκ : HasCircuitImbalanceLe (LinearMap.ker A.mulVecLin) κBound)
    (hp_ker : A *ᵥ p = 0) (hp_ne : p ≠ 0)
    (hcp_range : c - p ∈ LinearMap.range Aᵀ.mulVecLin)
    (hxTilde_nonneg : 0 ≤ xTilde) (hsTilde_nonneg : 0 ≤ sTilde)
    (hAxTilde : A *ᵥ xTilde = b)
    (hDualTilde : Aᵀ *ᵥ yTilde + sTilde = fun j => (tardosCeilObj κBound p j : K))
    (hCompTilde : xTilde ⬝ᵥ sTilde = 0)
    (hxStar_nonneg : 0 ≤ xStar) (hsStar_nonneg : 0 ≤ sStar)
    (hAxStar : A *ᵥ xStar = b)
    (hDualStar : Aᵀ *ᵥ yStar + sStar = c)
    (hCompStar : xStar ⬝ᵥ sStar = 0) :
    let n : ℕ := Fintype.card κ
    (∀ j : κ, |(tardosCeilObj κBound p j : K)| ≤ tardosScale n κBound + 1) ∧
      (∃ i : κ, (n : K) * κBound + 1 ≤ sTilde i) ∧
      (∀ i : κ, (n : K) * κBound < sTilde i → xStar i = 0) := by
  intro n
  have hκ_pos : 0 < κBound := zero_lt_one.trans_le hκ.left
  refine ⟨tardosCeilObj_abs_le hκ_pos hp_ne,
    exists_tardos_dual_slack_ge hκ_pos hp_ker hp_ne hsTilde_nonneg hDualTilde, fun i hsi => ?_⟩
  obtain ⟨hpMax_pos, j₀, -⟩ := exists_abs_eq_vecInfNorm_of_ne_zero hp_ne
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨j₀⟩
  set M : K := tardosScale n κBound
  have hM_pos : 0 < M := by
    dsimp only [M, tardosScale]
    positivity
  set cT : κ → K := fun j => (tardosCeilObj κBound p j : K)
  let r : κ → K := fun j => cT j - (M / vecInfNorm p) * p j
  by_contra hxStar_ne
  have hxStar_i_pos : 0 < xStar i := lt_of_le_of_ne (hxStar_nonneg i) (Ne.symm hxStar_ne)
  have hsTilde_i_pos : 0 < sTilde i := (mul_pos (Nat.cast_pos.mpr hn_pos) hκ_pos).trans hsi
  have hxTilde_i_zero : xTilde i = 0 :=
    eq_zero_of_dotProduct_eq_zero_of_pos hxTilde_nonneg hsTilde_nonneg hCompTilde hsTilde_i_pos
  let z : κ → K := xStar - xTilde
  have hz_ker : z ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hAxStar, hAxTilde, sub_self]
  have hzi_pos : 0 < z i := by simp [z, hxTilde_i_zero, hxStar_i_pos]
  obtain ⟨g, hg_circ, hg_conf, hgi_ne⟩ :=
    exists_conformal_circuit_ne_zero_at (LinearMap.ker A.mulVecLin) hz_ker hzi_pos.ne'
  have hAg : A *ᵥ g = 0 := by simpa using hg_circ.mem
  have hgi_pos : 0 < g i := pos_of_mul_pos_left (hg_conf i hgi_ne).right hzi_pos.le
  have hsTilde_zero_of_neg : ∀ k, g k < 0 → sTilde k = 0 := fun k hgk => by
    have hzk_neg : xStar k - xTilde k < 0 := neg_of_mul_pos_right (hg_conf k hgk.ne).right hgk.le
    have hxSk0 : (0 : K) ≤ xStar k := hxStar_nonneg k
    have hxTk_pos : 0 < xTilde k := by linarith
    exact eq_zero_of_dotProduct_eq_zero_of_pos hsTilde_nonneg hxTilde_nonneg
      (by rwa [dotProduct_comm]) hxTk_pos
  have hsStar_zero_of_pos : ∀ k, 0 < g k → sStar k = 0 := fun k hgk => by
    have hzk_pos : 0 < xStar k - xTilde k := pos_of_mul_pos_right (hg_conf k hgk.ne').right hgk.le
    have hxTk0 : (0 : K) ≤ xTilde k := hxTilde_nonneg k
    have hxSk_pos : 0 < xStar k := by linarith
    exact eq_zero_of_dotProduct_eq_zero_of_pos hsStar_nonneg hxStar_nonneg
      (by rwa [dotProduct_comm]) hxSk_pos
  have hcT_g_gt : (n : K) * κBound * g i < cT ⬝ᵥ g := by
    have hcT_eq : cT ⬝ᵥ g = sTilde ⬝ᵥ g := by
      rw [← hDualTilde, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ yTilde) g, dotProduct_mulVec,
        vecMul_transpose, hAg, zero_dotProduct, zero_add]
    have hle_sum : sTilde i * g i ≤ sTilde ⬝ᵥ g :=
      Finset.single_le_sum (f := fun k => sTilde k * g k) (fun k _ => by
        rcases lt_trichotomy (g k) 0 with hneg | hzero | hpos
        · rw [hsTilde_zero_of_neg k hneg, zero_mul]
        · rw [hzero, mul_zero]
        · exact mul_nonneg (hsTilde_nonneg k) hpos.le) (Finset.mem_univ i)
    have hstrict : (n : K) * κBound * g i < sTilde i * g i :=
      mul_lt_mul_of_pos_right hsi hgi_pos
    linarith
  have hp_g_nonpos : p ⬝ᵥ g ≤ 0 := by
    obtain ⟨y₀, hy₀⟩ := hcp_range
    have hp_eq : p = c - Aᵀ *ᵥ y₀ := by
      ext k
      have hk := congrFun hy₀ k
      simp only [mulVecLin_apply, Pi.sub_apply] at hk ⊢
      linarith
    have hpc : p ⬝ᵥ g = sStar ⬝ᵥ g := by
      rw [hp_eq, sub_dotProduct, dotProduct_comm (Aᵀ *ᵥ y₀) g, dotProduct_mulVec,
        vecMul_transpose, hAg, zero_dotProduct, sub_zero, ← hDualStar, add_dotProduct,
        dotProduct_comm (Aᵀ *ᵥ yStar) g, dotProduct_mulVec, vecMul_transpose, hAg,
        zero_dotProduct, zero_add]
    rw [hpc]
    refine Finset.sum_nonpos fun k _ => ?_
    rcases lt_trichotomy (g k) 0 with hneg | hzero | hpos
    · exact mul_nonpos_of_nonneg_of_nonpos (hsStar_nonneg k) hneg.le
    · simp [hzero]
    · simp [hsStar_zero_of_pos k hpos]
  have hr_g_le : r ⬝ᵥ g ≤ (n : K) * κBound * g i := by
    have hle : ∑ k : κ, r k * g k ≤ ∑ _k : κ, κBound * g i := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hgk_abs : |g k| ≤ κBound * g i := by
        simpa [abs_of_pos hgi_pos] using hκ.right g hg_circ k i hgi_ne
      obtain ⟨hr0, hr1⟩ := tardosCeilObj_rem_bounds κBound p k
      calc r k * g k ≤ r k * |g k| := mul_le_mul_of_nonneg_left (le_abs_self _) hr0
        _ ≤ 1 * |g k| := mul_le_mul_of_nonneg_right hr1.le (abs_nonneg _)
        _ ≤ κBound * g i := by simpa using hgk_abs
    simpa [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, mul_assoc] using hle
  have hrel : cT ⬝ᵥ g = (M / vecInfNorm p) * (p ⬝ᵥ g) + r ⬝ᵥ g := by
    have heq : cT = (M / vecInfNorm p) • p + r := by ext k; simp [r]
    rw [heq, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hscaled_nonpos : (M / vecInfNorm p) * (p ⬝ᵥ g) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_pos hM_pos hpMax_pos).le hp_g_nonpos
  linarith


end Cslib.LinearAlgebra.CircuitImbalance
