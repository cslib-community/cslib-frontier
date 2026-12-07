/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit imbalance, Tardos active-set crossover, and WordRAM Bareiss kernel projection

This module formalizes algebraic, polyhedral, and `Cslib.WordRAM` infrastructure for
circuit-imbalance variable fixing in linear and convex quadratic programming and Tardos's (1986)
unweighted orthogonal kernel projection.

**Model and scope boundary:** Zero **layered least-squares (LLS)** scaling layers or weighted
least-squares steps (in the sense of Vavasis–Ye 1996 or Dadush–Huiberts–Natura–Végh 2024) are
formalized in this module. Specifically:
* Section 4 (`bareissKernelProjectCode`) implements Tardos's (1986) **unweighted** orthogonal
  kernel projection `(A * Aᵀ) y = A c`, `p = c - Aᵀ y` via fraction-free Sylvester–Bareiss
  elimination in the super-logarithmic single-word regime
  `w ≥ bareissGramWidth (m + n) L = Θ((m + n) · (L + log(m + n)))`, where `L` bounds the binary
  bit-length of *both* `A` and `c` (`|entry| < 2 ^ L`) so that `m × m` Gram–Bareiss
  subdeterminants execute in unit-cost `Basis.standard` instructions (not transdichotomous
  `O(log N)` words or `L_c`-free word width).
* Section 2 proves single-point KKT circuit and cocircuit variable-fixing certificates.
* Section 3 proves one round of Tardos ceiling-rounding contraction assuming an external LP solver
  supplies a primal-dual optimal solution `(xTilde, yTilde, sTilde)` of the rounded integer
  objective.

## Main definitions

* `IsSubspaceCircuit`, `HasCircuitImbalanceLe`, `dotOrthogonal`, `HasMaxSubdetLe`: elementary
  subspace vectors (circuits), pairwise circuit-imbalance bounds, dot-product orthogonal
  complements, and integer square-subdeterminant bounds.
* `tardosScale`, `vecInfNorm`, `tardosCeilObj`: Tardos objective-rounding scale
  `n ^ 2 * κBound + 2 * n`, computable `ℓ_∞` norm, and ceiling-rounded integer objective.
* `ProjectionInstance`, `bareissGramWidth`, `workspaceLen`, `workspaceFootprint`,
  `ValidProjectionInput`, `ProjectionRegs`, `EncodesKernelProjection`,
  `bareissKernelProjectCode`: input/output specifications and structured `Code .standard 32`
  routine for fraction-free Gram–Bareiss kernel projection on `Cslib.WordRAM`.

## Main results

* `exists_conformal_circuit_sum`: over any linearly ordered field, every `z ∈ W` decomposes into
  at most `Fintype.card κ` sign-conformal circuits of `W`.
* `hasCircuitImbalanceLe_dotOrthogonal_iff`, `circuitImbalance_eq_dual`: circuit-imbalance bounds
  are invariant under `dotOrthogonal` (`κ(ker A) = κ(range Aᵀ)`).
* `circuitImbalance_le_maxSubdet`: `κ(ker A) ≤ Δ(A)` for integer matrices via Cramer's rule.
* `convexQP_kkt_cross_identity`, `convexQP_kkt_coord_bounds`: exact KKT cross-product identity and
  coordinate/curvature bounds for positive semidefinite Hessians `Q` (including `Q = 0`).
* `optimal_eq_zero_of_circuit_slack_gt`, `optimal_slack_eq_zero_of_cocircuit_primal_gt`: primal
  (`xStar i = 0`) and dual (`sStar i = 0`) circuit-imbalance active-set certificates.
* `tardos_ceil_round_fixes_variable`: one-step Tardos ceiling-rounding contraction fixing at least
  one primal variable `xStar i = 0` across all optima of the unrounded LP.
* `bareissKernelProjectCode_not_readsWidth`, `bareissKernelProjectCode_isRandFree`,
  `bareissKernelProjectCode_execWithin`: deterministic, width-oblivious execution of unweighted
  Gram–Bareiss kernel projection within `184 * (m + n + 1) ^ 3` `Basis.standard` instructions at
  word width `w ≥ bareissGramWidth (m + n) L`, preserving caller registers, framing memory writes
  to `workspaceFootprint`, and certifying `Signed.Fits (w - 2)` on output numerators/denominator.

## References

Formalized sources:
* Éva Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*, Oper. Res.
  34(2):250–256 (1986), DOI `10.1287/opre.34.2.250`.
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]

Background literature (context and unformalized extensions):
* Nimrod Megiddo, *Towards a genuinely polynomial algorithm for linear programming*, SIAM J. Comput.
  12(2):347–353 (1983), DOI `10.1137/0212022`.
* Frieda Granot and Jadranka Skorin-Kapov, *Towards a strongly polynomial algorithm for strictly
  convex quadratic programs: An extension of Tardos' algorithm*, Math. Program. 46:225–236 (1990),
  DOI `10.1007/BF01585740`.
* Stephen A. Vavasis and Yinyu Ye, *A primal-dual interior point method whose running time depends
  only on the constraint matrix*, Math. Program. 74(1):79–120 (1996), DOI `10.1007/BF02592148`.
* Daniel Dadush, Sophie Huiberts, Bento Natura, and László A. Végh, *A scaling-invariant algorithm
  for linear programming whose running time depends only on the constraint matrix*, Math. Program.
  204:135–206 (2024), DOI `10.1007/s10107-023-01956-2`.
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming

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
private theorem exists_conformal_circuit_ne_zero_at {κ K : Type*} [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Submodule K (κ → K)) {u : κ → K} (hu : u ∈ W) {i : κ} (hui : u i ≠ 0) :
    ∃ g : κ → K, IsSubspaceCircuit W g ∧
      (∀ k, g k ≠ 0 → u k ≠ 0 ∧ 0 < g k * u k) ∧ g i ≠ 0 := by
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
private theorem circuit_support_erase_linearIndependent {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] (AK : Matrix ι κ K) {g : κ → K} (hg : IsSubspaceCircuit (LinearMap.ker AK.mulVecLin) g)
    {j : κ} (hgj : g j ≠ 0) {k : ℕ} {cSub : Fin k → κ} (hcSub_inj : Function.Injective cSub)
    (hcSub_supp : ∀ a, g (cSub a) ≠ 0) (hj_not_cSub : ∀ a, cSub a ≠ j) :
    LinearIndependent K (fun a : Fin k => fun r : ι => AK r (cSub a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hcomb
  by_contra! hne
  obtain ⟨a₀, ha₀⟩ := hne
  let w : κ → K := Function.extend cSub coeff 0
  have hw_cSub : ∀ a : Fin k, w (cSub a) = coeff a := hcSub_inj.extend_apply coeff 0
  have hw_ne : w ≠ 0 := fun h0 => ha₀ (by simpa [hw_cSub a₀] using congrFun h0 (cSub a₀))
  have hwj : w j = 0 := Function.extend_apply' coeff 0 j fun ⟨a, ha⟩ => hj_not_cSub a ha
  have hw_sub : ∀ c, w c ≠ 0 → g c ≠ 0 := fun c hwc => by
    by_cases hc : ∃ a : Fin k, cSub a = c
    · obtain ⟨a, rfl⟩ := hc
      exact hcSub_supp a
    · exact False.elim (hwc (Function.extend_apply' coeff 0 c hc))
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
        simp [w, Function.extend_apply' coeff 0 c hnc]
    rw [hsum]
    simpa using congrFun hcomb r
  exact hg.minimal_supp w hw_ker hw_ne hw_sub j hgj hwj

/-- Any `k` linearly independent columns of `AK` contain a nonsingular `k × k` row submatrix. -/
private theorem exists_nonsing_rowSub_of_col_li {ι κ K : Type*} [Fintype ι] [Fintype κ]
    [Field K] (AK : Matrix ι κ K) {k : ℕ} {cSub : Fin k → κ}
    (hcol_li : LinearIndependent K (fun a : Fin k => fun r : ι => AK r (cSub a))) :
    ∃ rSub : Fin k → ι, Function.Injective rSub ∧ (AK.submatrix rSub cSub).det ≠ 0 := by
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
    have hxTk_pos : 0 < xTilde k := by linarith [hxStar_nonneg k]
    exact eq_zero_of_dotProduct_eq_zero_of_pos hsTilde_nonneg hxTilde_nonneg
      (by rwa [dotProduct_comm]) hxTk_pos
  have hsStar_zero_of_pos : ∀ k, 0 < g k → sStar k = 0 := fun k hgk => by
    have hzk_pos : 0 < xStar k - xTilde k := pos_of_mul_pos_right (hg_conf k hgk.ne').right hgk.le
    have hxSk_pos : 0 < xStar k := by linarith [hxTilde_nonneg k]
    exact eq_zero_of_dotProduct_eq_zero_of_pos hsStar_nonneg hxStar_nonneg
      (by rwa [dotProduct_comm]) hxSk_pos
  have hcT_g_gt : (n : K) * κBound * g i < cT ⬝ᵥ g := by
    have hcT_eq : cT ⬝ᵥ g = sTilde ⬝ᵥ g := by
      rw [← hDualTilde, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ yTilde) g, dotProduct_mulVec,
        vecMul_transpose, hAg, zero_dotProduct, zero_add]
    have hle_sum : sTilde i * g i ≤ sTilde ⬝ᵥ g :=
      Finset.single_le_sum (fun k _ => by
        rcases lt_trichotomy (g k) 0 with hneg | hzero | hpos
        · simp [hsTilde_zero_of_neg k hneg]
        · simp [hzero]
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

/-! ## Section 4: WordRAM Fraction-Free Gram–Bareiss Kernel Projection Specification -/

/-- Packed WordRAM problem record for an `m × n` integer matrix `A` (`matEntries` in row-major
order) and `n`-vector objective `c` (`objEntries`); indices past the end of either list default to
`0` via `List.getD`. -/
structure ProjectionInstance where
  /-- Number of constraint rows `m`. -/
  rows : ℕ
  /-- Number of variables / columns `n`. -/
  cols : ℕ
  /-- Row-major integer entries of `A` (entries beyond `matEntries.length` default to `0`). -/
  matEntries : List ℤ
  /-- Integer entries of objective `c` (entries beyond `objEntries.length` default to `0`). -/
  objEntries : List ℤ

/-- Matrix `A : Matrix (Fin inst.rows) (Fin inst.cols) ℤ` decoded from `inst`. -/
@[expose] def ProjectionInstance.toMatrix (inst : ProjectionInstance) :
    Matrix (Fin inst.rows) (Fin inst.cols) ℤ :=
  Matrix.of fun i j => inst.matEntries.getD (i.val * inst.cols + j.val) 0

/-- Objective vector `c : Fin inst.cols → ℤ` decoded from `inst`. -/
@[expose] def ProjectionInstance.objVec (inst : ProjectionInstance) : Fin inst.cols → ℤ :=
  fun j => inst.objEntries.getD j.val 0

/-- Super-logarithmic single-word width certificate
`4 * (d + 2) * (2 * max L 1 + ⌈log₂(d + 3)⌉ + 2) = Θ(d · (L + log d))` for unweighted Gram–Bareiss
kernel projection at dimension budget `d = m + n` and entry bit-length `L` (bounding both `A` and
`c`) so that `m × m` Bareiss subdeterminants fit in single unit-cost `Basis.standard` machine
words. -/
@[expose] def bareissGramWidth (d L : ℕ) : ℕ :=
  4 * (d + 2) * (2 * max L 1 + Nat.clog 2 (d + 3) + 2)

/-! ### Register bank layout for `bareissKernelProjectCode` (`Code .standard 32`) -/

namespace ProjReg

/-- Row count `m = inst.rows` (caller input). -/
abbrev rows : Fin 32 := 9
/-- Column count `n = inst.cols` (caller input). -/
abbrev cols : Fin 32 := 10
/-- Base address of `m * n` encoded entries of `A` (caller input). -/
abbrev matBase : Fin 32 := 11
/-- Base address of `n` encoded entries of `c` (caller input). -/
abbrev objBase : Fin 32 := 12
/-- Base address of contiguous workspace block (caller input; holds `m × (m + 1)` table). -/
abbrev wsBase : Fin 32 := 13
/-- Sub-array of length `m` mapping each column `col < m` to its pivot row `< m` (or `m`). -/
private abbrev pivColBase : Fin 32 := 14
/-- Sub-array of length `m` marking used pivot rows (`0` or `1`). -/
private abbrev rowUsedBase : Fin 32 := 15
/-- Output sub-array of length `n + 1` storing `p_num[0..n-1]` and `p_den` at `outBase + n`. -/
abbrev outBase : Fin 32 := 16
/-- Table row stride `m + 1`. -/
private abbrev stride : Fin 32 := 17
/-- Constant `1`. -/
private abbrev one : Fin 32 := 18
/-- Constant `0` (`= Signed.encode 0`). -/
private abbrev zero : Fin 32 := 19
/-- Current Bareiss pivot determinant (`Signed.encode st.pivotDet`). -/
private abbrev prevDet : Fin 32 := 20
/-- Loop index `i`. -/
private abbrev idxI : Fin 32 := 21
/-- Loop index `j`. -/
private abbrev idxJ : Fin 32 := 22
/-- Loop index `k` / column index. -/
private abbrev idxK : Fin 32 := 23
/-- Selected pivot row for the active column (`rows` if none). -/
private abbrev pivRow : Fin 32 := 24
/-- Encoded pivot entry `T[pivRow, col]`. -/
private abbrev pivVal : Fin 32 := 25
/-- Saved encoded entry `T[i, col]` prior to updating row `i`. -/
private abbrev rowIC : Fin 32 := 26
/-- Signed accumulator register. -/
private abbrev acc : Fin 32 := 27
/-- Address temporary 1. -/
private abbrev addr1 : Fin 32 := 28
/-- Address temporary 2. -/
private abbrev addr2 : Fin 32 := 29
/-- Arithmetic temporary 1. -/
private abbrev tmp1 : Fin 32 := 30
/-- Arithmetic temporary 2. -/
private abbrev tmp2 : Fin 32 := 31

end ProjReg

/-- Number of workspace words `m * (m + 1) + 2 * m + (n + 1)` used by `bareissKernelProjectCode`. -/
@[expose] def workspaceLen (inst : ProjectionInstance) : ℕ :=
  inst.rows * (inst.rows + 1) + 2 * inst.rows + (inst.cols + 1)

/-- Finite memory footprint owned by the workspace of `bareissKernelProjectCode`. -/
@[expose] def workspaceFootprint (inst : ProjectionInstance) (x : Cslib.WordRAM.Data 32) :
    Finset ℕ :=
  (Cslib.WordRAM.Block.mk (x.regs ProjReg.wsBase) (workspaceLen inst)).footprint

/-- Calling-convention precondition for `bareissKernelProjectCode`: registers hold `(m, n)` and
disjoint input/workspace pointers whose address ranges fit in word size `w`, and input memory holds
the `Signed.encode`d entries of `A` and `c`. -/
@[expose] def ValidProjectionInput (w : ℕ) (inst : ProjectionInstance)
    (x : Cslib.WordRAM.Data 32) : Prop :=
  x.regs ProjReg.rows = inst.rows ∧
    x.regs ProjReg.cols = inst.cols ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.matBase + inst.rows * inst.cols) ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.objBase + inst.cols) ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.wsBase + workspaceLen inst) ∧
    Disjoint
      (Cslib.WordRAM.Block.mk (x.regs ProjReg.matBase) (inst.rows * inst.cols)).footprint
      (workspaceFootprint inst x) ∧
    Disjoint
      (Cslib.WordRAM.Block.mk (x.regs ProjReg.objBase) inst.cols).footprint
      (workspaceFootprint inst x) ∧
    (∀ k < inst.rows * inst.cols,
      x.mem (x.regs ProjReg.matBase + k) =
        Cslib.WordRAM.Signed.encode (inst.matEntries.getD k 0)) ∧
    (∀ j < inst.cols,
      x.mem (x.regs ProjReg.objBase + j) =
        Cslib.WordRAM.Signed.encode (inst.objEntries.getD j 0))

/-- Post-execution caller-register specification for `bareissKernelProjectCode`: input registers
`rows`, `cols`, `matBase`, `objBase`, and `wsBase` are preserved, and `outBase` addresses the
trailing `(cols + 1)`-word output slice inside `workspaceFootprint inst x`. (Registers `0 .. 8` are
scratch for `Cslib.WordRAM.Signed` subroutines, and registers `14, 15, 17 .. 31` are internal
scratch.) -/
structure ProjectionRegs (inst : ProjectionInstance)
    (x y : Cslib.WordRAM.Data 32) : Prop where
  /-- Row count register `ProjReg.rows` holds `inst.rows`. -/
  rows : y.regs ProjReg.rows = inst.rows
  /-- Column count register `ProjReg.cols` holds `inst.cols`. -/
  cols : y.regs ProjReg.cols = inst.cols
  /-- Matrix base pointer `ProjReg.matBase` is preserved. -/
  matBase : y.regs ProjReg.matBase = x.regs ProjReg.matBase
  /-- Objective base pointer `ProjReg.objBase` is preserved. -/
  objBase : y.regs ProjReg.objBase = x.regs ProjReg.objBase
  /-- Workspace base pointer `ProjReg.wsBase` is preserved. -/
  wsBase : y.regs ProjReg.wsBase = x.regs ProjReg.wsBase
  /-- Output pointer `ProjReg.outBase` addresses the trailing `cols + 1` words of workspace. -/
  outBase : y.regs ProjReg.outBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows

/-- Postcondition certifying that `y` stores at `y.regs ProjReg.outBase` (within unsigned word
width `w`) an exact integer representation `(p_num, p_den)` (`p_den ≠ 0`) of the unweighted
orthogonal projection of `c` onto `ker(A)` over `ℚ`, with every output integer fitting in signed
range `w - 2` for downstream `Cslib.WordRAM.Signed` arithmetic. -/
@[expose] def EncodesKernelProjection (w : ℕ) (y : Cslib.WordRAM.Data 32)
    (inst : ProjectionInstance) : Prop :=
  Cslib.WordRAM.Fits w (y.regs ProjReg.outBase + (inst.cols + 1)) ∧
    ∃ (pNum : Fin inst.cols → ℤ) (pDen : ℤ),
      pDen ≠ 0 ∧
        (∀ j : Fin inst.cols, Cslib.GenericRAM.Signed.Fits (w - 2) (pNum j)) ∧
        Cslib.GenericRAM.Signed.Fits (w - 2) pDen ∧
        (∀ j : Fin inst.cols,
          y.mem (y.regs ProjReg.outBase + j.val) = Cslib.WordRAM.Signed.encode (pNum j)) ∧
        y.mem (y.regs ProjReg.outBase + inst.cols) = Cslib.WordRAM.Signed.encode pDen ∧
        let p : Fin inst.cols → ℚ := fun j => (pNum j : ℚ) / (pDen : ℚ)
        let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ :=
          inst.toMatrix.map (Int.cast : ℤ → ℚ)
        let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
        AQ *ᵥ p = 0 ∧ cQ - p ∈ LinearMap.range AQᵀ.mulVecLin

section WordRAMCode

open Cslib.WordRAM

namespace BareissCode

/-- Initialize scalar constants, workspace sub-array bases, and `idxI = 0`. -/
private def initWorkspaceSetup : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.one ← #1;
  ProjReg.zero ← #0;
  ProjReg.prevDet ← #2;
  ProjReg.stride ← ProjReg.rows + ProjReg.one;
  ProjReg.tmp1 ← ProjReg.rows * ProjReg.stride;
  ProjReg.pivColBase ← ProjReg.wsBase + ProjReg.tmp1;
  ProjReg.rowUsedBase ← ProjReg.pivColBase + ProjReg.rows;
  ProjReg.outBase ← ProjReg.rowUsedBase + ProjReg.rows;
  ProjReg.idxI ← #0 ]

/-- Clear `pivColBase[i] ← rows` and `rowUsedBase[i] ← 0` for one row `i`. -/
private def initWorkspaceBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxI;
  *ProjReg.addr1 ← ProjReg.rows;
  ProjReg.addr2 ← ProjReg.rowUsedBase + ProjReg.idxI;
  *ProjReg.addr2 ← ProjReg.zero;
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Complete workspace initialization phase. -/
private def initWorkspaceCode : Cslib.WordRAM.Code .standard 32 :=
  .seq initWorkspaceSetup (.loop (.lt ProjReg.idxI ProjReg.rows) initWorkspaceBody)

/-- Accumulate `A[i, k] * c[k]` into `acc`. -/
private def gramRhsInnerBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.cols;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
  ProjReg.addr1 ← ProjReg.matBase + ProjReg.tmp1;
  Cslib.WordRAM.Signed.left ← *ProjReg.addr1;
  ProjReg.addr2 ← ProjReg.objBase + ProjReg.idxK;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← ProjReg.acc;
  Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
  ⟪Cslib.WordRAM.Signed.add (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]

/-- Accumulate `A[i, k] * A[j, k]` into `acc`. -/
private def gramMatInnerBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.cols;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
  ProjReg.addr1 ← ProjReg.matBase + ProjReg.tmp1;
  Cslib.WordRAM.Signed.left ← *ProjReg.addr1;
  ProjReg.tmp2 ← ProjReg.idxJ * ProjReg.cols;
  ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.idxK;
  ProjReg.addr2 ← ProjReg.matBase + ProjReg.tmp2;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← ProjReg.acc;
  Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
  ⟪Cslib.WordRAM.Signed.add (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]

/-- Compute entry `(i, j)` of `A * Aᵀ` and write to `wsBase + i * stride + j`. -/
private def gramMatColBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.acc ← #0;
  ProjReg.idxK ← #0;
  while ProjReg.idxK < ProjReg.cols do [ ⟪gramMatInnerBody⟫ ];
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  *ProjReg.addr1 ← ProjReg.acc;
  ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]

/-- Compute row `i` of the augmented Gram matrix `[A * Aᵀ | A *ᵥ c]`. -/
private def gramRowBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.acc ← #0;
  ProjReg.idxK ← #0;
  while ProjReg.idxK < ProjReg.cols do [ ⟪gramRhsInnerBody⟫ ];
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.rows;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  *ProjReg.addr1 ← ProjReg.acc;
  ProjReg.idxJ ← #0;
  while ProjReg.idxJ < ProjReg.rows do [ ⟪gramMatColBody⟫ ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Build the full `m × (m + 1)` augmented Gram matrix in `wsBase`. -/
private def buildGramCode : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.idxI ← #0;
  while ProjReg.idxI < ProjReg.rows do [ ⟪gramRowBody⟫ ] ]

/-- Scan row `idxI` to record the first unpivoted row with nonzero entry in column `idxK`. -/
private def findPivotBody : Cslib.WordRAM.Code .standard 32 := ram[
  if ProjReg.pivRow = ProjReg.rows then [
    ProjReg.addr1 ← ProjReg.rowUsedBase + ProjReg.idxI;
    ProjReg.tmp1 ← *ProjReg.addr1;
    if ProjReg.tmp1 = ProjReg.zero then [
      ProjReg.tmp2 ← ProjReg.idxI * ProjReg.stride;
      ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.idxK;
      ProjReg.addr2 ← ProjReg.wsBase + ProjReg.tmp2;
      ProjReg.tmp2 ← *ProjReg.addr2;
      if ProjReg.zero < ProjReg.tmp2 then [ ProjReg.pivRow ← ProjReg.idxI ]
      else [ ProjReg.pivRow ← ProjReg.pivRow ] ]
    else [ ProjReg.pivRow ← ProjReg.pivRow ] ]
  else [ ProjReg.pivRow ← ProjReg.pivRow ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Execute one Sylvester–Bareiss exact division update on cell `(idxI, idxJ)`. -/
private def bareissCellBody : Cslib.WordRAM.Code .standard 32 := ram[
  Cslib.WordRAM.Signed.left ← ProjReg.pivVal;
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr1;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  Cslib.WordRAM.Signed.left ← ProjReg.rowIC;
  ProjReg.tmp2 ← ProjReg.pivRow * ProjReg.stride;
  ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.idxJ;
  ProjReg.addr2 ← ProjReg.wsBase + ProjReg.tmp2;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← ProjReg.acc;
  Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
  ⟪Cslib.WordRAM.Signed.subtract (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← Cslib.WordRAM.Signed.result;
  Cslib.WordRAM.Signed.right ← ProjReg.prevDet;
  ⟪Cslib.WordRAM.Signed.divide (r := 23)⟫;
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  *ProjReg.addr1 ← Cslib.WordRAM.Signed.result;
  ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]

/-- Update row `idxI` during Bareiss elimination of column `idxK`. -/
private def bareissRowBody : Cslib.WordRAM.Code .standard 32 := ram[
  if ProjReg.idxI = ProjReg.pivRow then [ ProjReg.pivRow ← ProjReg.pivRow ]
  else [
    ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
    ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
    ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
    ProjReg.rowIC ← *ProjReg.addr1;
    ProjReg.idxJ ← #0;
    while ProjReg.idxJ < ProjReg.stride do [ ⟪bareissCellBody⟫ ] ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Eliminate column `idxK` of the `m × (m + 1)` augmented Gram table. -/
private def bareissColBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.pivRow ← ProjReg.rows;
  ProjReg.idxI ← #0;
  while ProjReg.idxI < ProjReg.rows do [ ⟪findPivotBody⟫ ];
  if ProjReg.pivRow < ProjReg.rows then [
    ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
    *ProjReg.addr1 ← ProjReg.pivRow;
    ProjReg.addr2 ← ProjReg.rowUsedBase + ProjReg.pivRow;
    *ProjReg.addr2 ← ProjReg.one;
    ProjReg.tmp1 ← ProjReg.pivRow * ProjReg.stride;
    ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
    ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
    ProjReg.pivVal ← *ProjReg.addr1;
    ProjReg.idxI ← #0;
    while ProjReg.idxI < ProjReg.rows do [ ⟪bareissRowBody⟫ ];
    ProjReg.prevDet ← ProjReg.pivVal ]
  else [
    ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
    *ProjReg.addr1 ← ProjReg.rows ];
  ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]

/-- Complete fraction-free Bareiss–Jordan elimination across columns `0 .. rows - 1`. -/
private def bareissElimCode : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.idxK ← #0;
  while ProjReg.idxK < ProjReg.rows do [ ⟪bareissColBody⟫ ] ]

/-- Subtract `A[col, j] * y_num[col]` for one pivot column `col = idxI`. -/
private def extractInnerBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxI;
  ProjReg.pivRow ← *ProjReg.addr1;
  if ProjReg.pivRow < ProjReg.rows then [
    ProjReg.tmp1 ← ProjReg.idxI * ProjReg.cols;
    ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
    ProjReg.addr1 ← ProjReg.matBase + ProjReg.tmp1;
    Cslib.WordRAM.Signed.left ← *ProjReg.addr1;
    ProjReg.tmp2 ← ProjReg.pivRow * ProjReg.stride;
    ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.rows;
    ProjReg.addr2 ← ProjReg.wsBase + ProjReg.tmp2;
    Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
    ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
    Cslib.WordRAM.Signed.left ← ProjReg.acc;
    Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
    ⟪Cslib.WordRAM.Signed.subtract (r := 23)⟫;
    ProjReg.acc ← Cslib.WordRAM.Signed.result ]
  else [ ProjReg.acc ← ProjReg.acc ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Compute `p_num[j] = prevDet * c[j] - ∑_{col} A[col, j] * y_num[col]` into `outBase + j`. -/
private def extractColBody : Cslib.WordRAM.Code .standard 32 := ram[
  Cslib.WordRAM.Signed.left ← ProjReg.prevDet;
  ProjReg.addr1 ← ProjReg.objBase + ProjReg.idxJ;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr1;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  ProjReg.idxI ← #0;
  while ProjReg.idxI < ProjReg.rows do [ ⟪extractInnerBody⟫ ];
  ProjReg.addr1 ← ProjReg.outBase + ProjReg.idxJ;
  *ProjReg.addr1 ← ProjReg.acc;
  ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]

/-- Emit `p_num[0 .. cols - 1]` and `p_den` (`= prevDet`) to `outBase`. -/
private def extractProjCode : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.idxJ ← #0;
  while ProjReg.idxJ < ProjReg.cols do [ ⟪extractColBody⟫ ];
  ProjReg.addr1 ← ProjReg.outBase + ProjReg.cols;
  *ProjReg.addr1 ← ProjReg.prevDet ]

end BareissCode

/-- Structured `Basis.standard` WordRAM routine (`¬ReadsWidth`, `IsRandFree`, zero GCD calls)
computing Tardos's (1986) unweighted minor-scaled orthogonal projection `(p_num, p_den)` of `c`
onto `ker(A)` via fraction-free Sylvester–Bareiss elimination of the normal Gram system
`[A * Aᵀ | A *ᵥ c]`. -/
def bareissKernelProjectCode : Cslib.WordRAM.Code .standard 32 :=
  .seq BareissCode.initWorkspaceCode
    (.seq BareissCode.buildGramCode
      (.seq BareissCode.bareissElimCode BareissCode.extractProjCode))

/-- `bareissKernelProjectCode` never queries the ambient word width `w`. -/
theorem bareissKernelProjectCode_not_readsWidth :
    ¬bareissKernelProjectCode.ReadsWidth := by
  decide

/-- `bareissKernelProjectCode` is purely deterministic (`IsRandFree`). -/
theorem bareissKernelProjectCode_isRandFree :
    bareissKernelProjectCode.IsRandFree := by
  decide

end WordRAMCode

/-! ### Algebraic Gram–Bareiss Bridge and Polynomial Word-Width Envelope -/

private def matGet (inst : ProjectionInstance) (i k : ℕ) : ℤ :=
  inst.matEntries.getD (i * inst.cols + k) 0

private def objGet (inst : ProjectionInstance) (k : ℕ) : ℤ :=
  inst.objEntries.getD k 0

private def gramRhsSum (inst : ProjectionInstance) (i len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, matGet inst i k * objGet inst k

private def gramMatSum (inst : ProjectionInstance) (i j len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, matGet inst i k * matGet inst j k

private def augGramTable (inst : ProjectionInstance) : Cslib.LinearAlgebra.IntTable :=
  Cslib.RowTable.tabulate inst.rows (inst.rows + 1) fun i j =>
    if j < inst.rows then gramMatSum inst i j inst.cols
    else gramRhsSum inst i inst.cols

private theorem augGramTable_wellFormed (inst : ProjectionInstance) :
    (augGramTable inst).WellFormed :=
  Cslib.RowTable.wellFormed_tabulate _ _ _

private theorem augGramTable_dims (inst : ProjectionInstance) :
    (augGramTable inst).numRows = inst.rows ∧ (augGramTable inst).numCols = inst.rows + 1 :=
  ⟨rfl, rfl⟩

private theorem augGramTable_entry (inst : ProjectionInstance) {i j : ℕ}
    (hi : i < inst.rows) (hj : j < inst.rows + 1) :
    (augGramTable inst).entry i j =
      if j < inst.rows then gramMatSum inst i j inst.cols
      else gramRhsSum inst i inst.cols :=
  Cslib.RowTable.entry_tabulate_of_lt _ hi hj

private def pivOfCol (st : Cslib.LinearAlgebra.BareissState) (m col : ℕ) : ℕ :=
  match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) with
  | some (p, _) => p
  | none => m

private def gramBareissFinal (inst : ProjectionInstance) : Cslib.LinearAlgebra.BareissState :=
  Cslib.LinearAlgebra.bareissElimCols (augGramTable inst) inst.rows

private def gramYNum (inst : ProjectionInstance) (col : ℕ) : ℤ :=
  let st := gramBareissFinal inst
  let p := pivOfCol st inst.rows col
  if p < inst.rows then st.table.entry p inst.rows else 0

private def projExtractSum (inst : ProjectionInstance) (j len : ℕ) : ℤ :=
  (gramBareissFinal inst).pivotDet * objGet inst j -
    ∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col

private def projNumVec (inst : ProjectionInstance) (j : Fin inst.cols) : ℤ :=
  projExtractSum inst j.val inst.rows

private def projDenVal (inst : ProjectionInstance) : ℤ :=
  (gramBareissFinal inst).pivotDet

private theorem clearDenoms_intCast_eq (T : Cslib.LinearAlgebra.IntTable)
    (hT : T.WellFormed) :
    Cslib.LinearAlgebra.clearDenoms
        ⟨T.numRows, T.numCols, T.rows.map (List.map (Int.cast : ℤ → ℚ))⟩ = T := by
  let M : Cslib.LinearAlgebra.RatTable :=
    ⟨T.numRows, T.numCols, T.rows.map (List.map (Int.cast : ℤ → ℚ))⟩
  have hnorm : ∀ (i : ℕ) (hi : i < T.numRows),
      Cslib.LinearAlgebra.normalizedRatRow M i = (T.rows[i]'(hT.left ▸ hi)).map
        (Int.cast : ℤ → ℚ) := fun i hi => by
    have hi_len : i < T.rows.length := hT.left ▸ hi
    have hrow_len : (T.rows[i]'hi_len).length = T.numCols := hT.right _ (List.getElem_mem hi_len)
    refine List.ext_getElem (by simp [Cslib.LinearAlgebra.normalizedRatRow, M, hrow_len])
      fun j hj1 hj2 => ?_
    simp only [Cslib.LinearAlgebra.normalizedRatRow, List.getElem_map, List.getElem_range,
      Cslib.RowTable.entry, M, List.getD_eq_getElem?_getD]
    have hj_cols : j < T.numCols := by simpa [Cslib.LinearAlgebra.normalizedRatRow, M] using hj1
    have hj_rlen : j < (T.rows[i]'hi_len).length := hrow_len ▸ hj_cols
    simp [hi_len, hj_rlen]
  have hden1 : ∀ r : List ℤ,
      Cslib.LinearAlgebra.rowDenomProd (r.map (Int.cast : ℤ → ℚ)) = 1 := fun r => by
    unfold Cslib.LinearAlgebra.rowDenomProd
    induction r with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.map_cons, List.foldl_cons]
      simpa using ih
  have hclear : ∀ r : List ℤ,
      Cslib.LinearAlgebra.clearRow (r.map (Int.cast : ℤ → ℚ)) = r := fun r => by
    simp [Cslib.LinearAlgebra.clearRow, hden1 r, Function.comp_def]
  cases T with
  | mk nr nc rows =>
    dsimp only [Cslib.LinearAlgebra.clearDenoms, M] at hnorm ⊢
    congr 1
    refine List.ext_getElem (by simp [hT.left]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi_nr : i < nr := by simpa using hi1
    rw [hnorm i hi_nr, hclear]

/-- Rational normal-equation system `(A * Aᵀ) y = A c` paired with `augGramTable inst`. -/
private def gramRatSys (inst : ProjectionInstance) : Cslib.LinearAlgebra.LinearSystemInput :=
  let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
  let G : Matrix (Fin inst.rows) (Fin inst.rows) ℚ := AQ * AQᵀ
  let GTable : Cslib.LinearAlgebra.RatTable :=
    Cslib.RowTable.tabulate inst.rows inst.rows fun i j =>
      if h : i < inst.rows ∧ j < inst.rows then G ⟨i, h.left⟩ ⟨j, h.right⟩ else 0
  let rhsList : List ℚ :=
    (List.range inst.rows).map fun i => (gramRhsSum inst i inst.cols : ℚ)
  ⟨GTable, rhsList⟩

/-- Clearing denominators on the rational Gram normal system recovers `augGramTable inst`, and
the system is always consistent over `ℚ` via `ker A ⊔ range Aᵀ = ⊤`. -/
private theorem clearDenoms_gramRatSys_and_consistent (inst : ProjectionInstance) :
    let sys := gramRatSys inst
    let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
    let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
    sys.coeff.toMatrix = AQ * AQᵀ ∧
      (fun i : Fin inst.rows => sys.rhs.getD i.val 0) = AQ *ᵥ cQ ∧
      Cslib.LinearAlgebra.clearDenoms (Cslib.LinearAlgebra.augmentRatTable sys.coeff sys.rhs) =
        augGramTable inst ∧
      ∃ y : Fin inst.rows → ℚ, sys.coeff.toMatrix *ᵥ y =
        fun i : Fin inst.rows => sys.rhs.getD i.val 0 := by
  intro sys AQ cQ
  have hGTable_mat : sys.coeff.toMatrix = AQ * AQᵀ := by
    ext (i : Fin inst.rows) (j : Fin inst.rows)
    change sys.coeff.entry i.val j.val = (AQ * AQᵀ) i j
    dsimp only [sys, gramRatSys]
    rw [Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, dite_eq_left ⟨i.isLt, j.isLt⟩]
  have hrhs_vec : (fun i : Fin inst.rows => sys.rhs.getD i.val 0) = AQ *ᵥ cQ := by
    ext i
    dsimp only [sys, gramRatSys]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    simp only [Option.map_some, Option.getD_some, mulVec, dotProduct, AQ, cQ,
      ProjectionInstance.toMatrix, ProjectionInstance.objVec, gramRhsSum, matGet, objGet,
      of_apply, map_apply, Int.cast_sum, Int.cast_mul]
    rw [← Fin.sum_univ_eq_sum_range]
  have haug_rat_eq : Cslib.LinearAlgebra.augmentRatTable sys.coeff sys.rhs =
      ⟨(augGramTable inst).numRows, (augGramTable inst).numCols,
        (augGramTable inst).rows.map (List.map (Int.cast : ℤ → ℚ))⟩ := by
    have hwf := augGramTable_wellFormed inst
    refine Cslib.RowTable.ext rfl rfl ?_
    dsimp only [Cslib.LinearAlgebra.augmentRatTable, sys, gramRatSys]
    refine List.ext_getElem (by simp [hwf.left, augGramTable_dims]) fun i hi1 hi2 => ?_
    have hi : i < inst.rows := by simpa using hi1
    have hi_rows : i < (augGramTable inst).rows.length :=
      hwf.left ▸ ((augGramTable_dims inst).left.symm ▸ hi)
    have hrow_len : ((augGramTable inst).rows[i]'hi_rows).length = inst.rows + 1 := by
      simpa [augGramTable_dims] using hwf.right _ (List.getElem_mem hi_rows)
    simp only [List.getElem_map, List.getElem_range]
    refine List.ext_getElem (by simp [Cslib.LinearAlgebra.normalizedRatRow, hrow_len])
      fun j hj1 hj2 => ?_
    have hj : j < inst.rows + 1 := by simpa [Cslib.LinearAlgebra.normalizedRatRow] using hj1
    have hget_rhs : ((augGramTable inst).rows[i]'hi_rows)[j]'(hrow_len ▸ hj) =
        (augGramTable inst).entry i j := by
      simp [Cslib.RowTable.entry, List.getD_eq_getElem?_getD, hi_rows, hrow_len ▸ hj]
    rw [List.getElem_map, hget_rhs, augGramTable_entry inst hi hj]
    by_cases hj_lt : j < inst.rows
    · rw [List.getElem_append_left (by simpa [Cslib.LinearAlgebra.normalizedRatRow] using hj_lt)]
      simp only [Cslib.LinearAlgebra.normalizedRatRow, List.getElem_map, List.getElem_range,
        Cslib.RowTable.entry_tabulate_of_lt _ hi hj_lt, dite_eq_left ⟨hi, hj_lt⟩,
        ite_eq_left hj_lt, Matrix.mul_apply, transpose_apply, AQ,
        ProjectionInstance.toMatrix, gramMatSum, matGet, of_apply, map_apply, Int.cast_sum,
        Int.cast_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    · have hj_eq : j = inst.rows := by omega
      subst hj_eq
      rw [List.getElem_append_right (by simp [Cslib.LinearAlgebra.normalizedRatRow])]
      simp [Cslib.LinearAlgebra.normalizedRatRow, List.getD_eq_getElem?_getD,
        List.getElem?_range hi]
  have hclear : Cslib.LinearAlgebra.clearDenoms
      (Cslib.LinearAlgebra.augmentRatTable sys.coeff sys.rhs) = augGramTable inst := by
    rw [haug_rat_eq]
    exact clearDenoms_intCast_eq (augGramTable inst) (augGramTable_wellFormed inst)
  refine ⟨hGTable_mat, hrhs_vec, hclear, ?_⟩
  rw [hGTable_mat, hrhs_vec]
  have htop : LinearMap.ker AQ.mulVecLin ⊔ LinearMap.range AQᵀ.mulVecLin = ⊤ := by
    rw [← dotOrthogonal_ker_mulVecLin AQ]
    exact sup_dotOrthogonal_eq_top (LinearMap.ker AQ.mulVecLin)
  have hmem : cQ ∈ (⊤ : Submodule ℚ (Fin inst.cols → ℚ)) := Submodule.mem_top
  rw [← htop, Submodule.mem_sup] at hmem
  obtain ⟨p₀, hp₀_ker, -, ⟨y₀, hy₀⟩, hsum⟩ := hmem
  refine ⟨y₀, ?_⟩
  have hAp₀ : AQ *ᵥ p₀ = 0 := by simpa using hp₀_ker
  have hcQ_eq : cQ = p₀ + AQᵀ *ᵥ y₀ := by
    rw [← hsum, ← hy₀]
    rfl
  rw [hcQ_eq, mulVec_add, hAp₀, zero_add, mulVec_mulVec]

/-- Over `ℚ`, the normal system `(A * Aᵀ) *ᵥ y = A *ᵥ c` is unconditionally consistent for every
matrix `A` (including rank-deficient `A`), and `projNumVec` / `projDenVal` yield the exact
orthogonal projection of `c` onto `ker(A)`. -/
private theorem gramBareiss_projection_correct (inst : ProjectionInstance) :
    projDenVal inst ≠ 0 ∧
      let p : Fin inst.cols → ℚ := fun j => (projNumVec inst j : ℚ) / (projDenVal inst : ℚ)
      let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
      let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
      AQ *ᵥ p = 0 ∧ cQ - p ∈ LinearMap.range AQᵀ.mulVecLin := by
  set st := gramBareissFinal inst
  have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  refine ⟨hinv.pivotDet_ne_zero, ?_⟩
  intro p AQ cQ
  set sys := gramRatSys inst
  obtain ⟨hGTable_mat, hrhs_vec, hclear_aug, hex_gram⟩ :=
    clearDenoms_gramRatSys_and_consistent inst
  obtain ⟨hsol_ok, hsol_none⟩ := Cslib.LinearAlgebra.ratSolve_spec sys
  cases hsol : (Cslib.LinearAlgebra.ratSolve sys).solution with
  | none => exact False.elim ((hsol_none.mp hsol) hex_gram)
  | some xList =>
    obtain ⟨-, hx_mulVec⟩ := hsol_ok xList hsol
    rw [hGTable_mat, hrhs_vec] at hx_mulVec
    let ySol : Fin inst.rows → ℚ := fun col => xList.getD col.val 0
    have hxList_eq : xList = (List.range inst.rows).map fun col =>
        match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) with
        | some (p, _) => Rat.divInt (st.table.entry p inst.rows) st.pivotDet
        | none => 0 := by
      have hG_cols : sys.coeff.numCols = inst.rows := rfl
      have hG_rows : sys.coeff.numRows = inst.rows := rfl
      dsimp only [Cslib.LinearAlgebra.ratSolve] at hsol
      rw [hG_cols, hG_rows, hclear_aug,
        show Cslib.LinearAlgebra.bareissElimCols (augGramTable inst) inst.rows = st from rfl]
        at hsol
      by_cases hcons : ((List.range inst.rows).all fun r =>
          st.pivotRows.contains r || decide (st.table.entry r inst.rows = 0)) = true
      · rw [ite_eq_left hcons] at hsol
        exact (Option.some.inj hsol).symm
      · rw [ite_eq_right hcons] at hsol
        cases hsol
    have hySol_val : ∀ col : Fin inst.rows,
        ySol col = (gramYNum inst col.val : ℚ) / (st.pivotDet : ℚ) := fun col => by
      dsimp only [ySol]
      rw [hxList_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range col.isLt, Option.map_some, Option.getD_some]
      cases hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col.val) with
      | none =>
        have hpiv_eq : pivOfCol st inst.rows col.val = inst.rows := by
          dsimp only [pivOfCol]
          rw [hfind]
        have hgy : gramYNum inst col.val = 0 := by
          dsimp only [gramYNum]
          rw [hpiv_eq, ite_eq_right (lt_irrefl _)]
        simp [hgy]
      | some pc =>
        obtain ⟨piv, cFound⟩ := pc
        have hpiv_lt : piv < inst.rows :=
          hinv.row_lt piv (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).left
        have hpiv_eq : pivOfCol st inst.rows col.val = piv := by
          dsimp only [pivOfCol]
          rw [hfind]
        have hgy : gramYNum inst col.val = st.table.entry piv inst.rows := by
          dsimp only [gramYNum]
          rw [hpiv_eq, ite_eq_left hpiv_lt]
        dsimp only
        rw [hgy, Rat.divInt_eq_div]
    have hp_eq : p = cQ - AQᵀ *ᵥ ySol := by
      have hdenQ_ne : (st.pivotDet : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hinv.pivotDet_ne_zero
      ext j
      simp only [p, projNumVec, projExtractSum, projDenVal, Pi.sub_apply, mulVec, dotProduct,
        transpose_apply, AQ, cQ, ProjectionInstance.toMatrix, ProjectionInstance.objVec, matGet,
        objGet, of_apply, map_apply, hySol_val,
        show gramBareissFinal inst = st from rfl]
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      rw [sub_div, mul_div_cancel_left₀ _ hdenQ_ne, div_eq_mul_inv,
        mul_comm _ (st.pivotDet : ℚ)⁻¹, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun col _ => ?_
      ring
    refine ⟨?_, ⟨ySol, by rw [mulVecLin_apply, hp_eq, sub_sub_cancel]⟩⟩
    rw [hp_eq, mulVec_sub, mulVec_mulVec]
    have hx_eq : (AQ * AQᵀ) *ᵥ ySol = AQ *ᵥ cQ := hx_mulVec
    rw [hx_eq]
    exact sub_self (AQ *ᵥ cQ)

/-! ### Polynomial Signed Word-Width Bounds -/

private def gramBound (d L : ℕ) : ℕ :=
  (d + 1) * 2 ^ (2 * max L 1)

private def minorBound (m d L : ℕ) : ℕ :=
  Cslib.LinearAlgebra.stageEntryBound m (m + 1) (gramBound d L)

private def arithEnvelope (m d L : ℕ) : ℕ :=
  2 * minorBound m d L ^ 2

private theorem bareissGramWidth_ge_32 (d L : ℕ) : 32 ≤ bareissGramWidth d L := by
  unfold bareissGramWidth
  have h1 : 8 ≤ 4 * (d + 2) := by omega
  have h2 : 4 ≤ 2 * max L 1 + Nat.clog 2 (d + 3) + 2 := by
    have := le_max_right L 1
    omega
  exact (show 32 = 8 * 4 from rfl) ▸ Nat.mul_le_mul h1 h2

private theorem minorBound_pos (m d L : ℕ) : 1 ≤ minorBound m d L :=
  Cslib.LinearAlgebra.one_le_stageEntryBound m (m + 1) (gramBound d L)

private theorem gramBound_le_minorBound (m d L : ℕ) : gramBound d L ≤ minorBound m d L := by
  unfold minorBound Cslib.LinearAlgebra.stageEntryBound
  have hmin : min m (m + 1) = m := Nat.min_eq_left (Nat.le_succ m)
  rw [hmin]
  calc gramBound d L ≤ (gramBound d L + 1) ^ 1 := by simp
    _ ≤ (gramBound d L + 1) ^ (m + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos m)
    _ ≤ (m + 1).factorial * (gramBound d L + 1) ^ (m + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

private theorem two_pow_le_gramBound (d L : ℕ) : 2 ^ L ≤ gramBound d L := by
  unfold gramBound
  calc 2 ^ L ≤ 2 ^ (2 * max L 1) :=
        Nat.pow_le_pow_right (by decide) (by have := le_max_left L 1; omega)
    _ ≤ (d + 1) * 2 ^ (2 * max L 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem two_pow_mul_le_gramBound (d L : ℕ) : 2 ^ L * 2 ^ L ≤ gramBound d L := by
  unfold gramBound
  calc 2 ^ L * 2 ^ L ≤ 2 ^ (2 * max L 1) := by
        rw [← Nat.pow_add, ← two_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (le_max_left L 1))
    _ ≤ (d + 1) * 2 ^ (2 * max L 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem minorBound_mul_le_arithEnvelope (m d L : ℕ) :
    minorBound m d L * minorBound m d L ≤ arithEnvelope m d L := by
  unfold arithEnvelope
  rw [← sq]
  exact Nat.le_mul_of_pos_left _ (by decide)

private theorem minorBound_le_arithEnvelope (m d L : ℕ) :
    minorBound m d L ≤ arithEnvelope m d L := by
  calc minorBound m d L = minorBound m d L * 1 := (Nat.mul_one _).symm
    _ ≤ minorBound m d L * minorBound m d L := Nat.mul_le_mul_left _ (minorBound_pos m d L)
    _ ≤ arithEnvelope m d L := minorBound_mul_le_arithEnvelope m d L

private theorem gramBound_le_arithEnvelope (m d L : ℕ) :
    gramBound d L ≤ arithEnvelope m d L :=
  (gramBound_le_minorBound m d L).trans (minorBound_le_arithEnvelope m d L)

private theorem two_pow_le_minorBound (m d L : ℕ) : 2 ^ L ≤ minorBound m d L :=
  (two_pow_le_gramBound d L).trans (gramBound_le_minorBound m d L)

private theorem arithEnvelope_fits {m n L w : ℕ}
    (hw : bareissGramWidth (m + n) L ≤ w) :
    Cslib.GenericRAM.Signed.Fits (w - 2) (arithEnvelope m (m + n) L : ℤ) := by
  set d := m + n
  set L' := max L 1
  set c := Nat.clog 2 (d + 3)
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 d L).trans hw
  have hL'1 : 1 ≤ L' := le_max_right L 1
  have hclog : d + 3 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (d + 3)
  have hm_le_d2 : m + 1 ≤ d + 2 := by omega
  have hm_le_pow : m + 1 ≤ 2 ^ c := (by omega : m + 1 ≤ d + 3).trans hclog
  have hfact : (m + 1).factorial ≤ 2 ^ (c * (d + 2)) := by
    calc (m + 1).factorial ≤ (m + 1) ^ (m + 1) := Nat.factorial_le_pow (m + 1)
      _ ≤ (2 ^ c) ^ (m + 1) := Nat.pow_le_pow_left hm_le_pow (m + 1)
      _ ≤ (2 ^ c) ^ (d + 2) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos c) hm_le_d2
      _ = 2 ^ (c * (d + 2)) := (Nat.pow_mul 2 c (d + 2)).symm
  have hgb_le : gramBound d L + 1 ≤ 2 ^ (2 * L' + c) := by
    have h1 : gramBound d L + 1 ≤ (d + 3) * 2 ^ (2 * L') := by
      unfold gramBound
      have hp : 1 ≤ 2 ^ (2 * L') := Nat.two_pow_pos _
      calc (d + 1) * 2 ^ (2 * L') + 1 ≤ (d + 1) * 2 ^ (2 * L') + 2 * 2 ^ (2 * L') := by omega
        _ = (d + 3) * 2 ^ (2 * L') := by ring
    calc gramBound d L + 1 ≤ (d + 3) * 2 ^ (2 * L') := h1
      _ ≤ 2 ^ c * 2 ^ (2 * L') := Nat.mul_le_mul_right _ hclog
      _ = 2 ^ (2 * L' + c) := by rw [← Nat.pow_add, Nat.add_comm]
  have hpow_gb : (gramBound d L + 1) ^ (m + 1) ≤ 2 ^ ((2 * L' + c) * (d + 2)) := by
    calc (gramBound d L + 1) ^ (m + 1) ≤ (2 ^ (2 * L' + c)) ^ (m + 1) :=
          Nat.pow_le_pow_left hgb_le (m + 1)
      _ ≤ (2 ^ (2 * L' + c)) ^ (d + 2) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) hm_le_d2
      _ = 2 ^ ((2 * L' + c) * (d + 2)) := (Nat.pow_mul 2 _ (d + 2)).symm
  have hminor : minorBound m d L ≤ 2 ^ ((2 * L' + 2 * c) * (d + 2)) := by
    unfold minorBound Cslib.LinearAlgebra.stageEntryBound
    rw [Nat.min_eq_left (Nat.le_succ m)]
    calc (m + 1).factorial * (gramBound d L + 1) ^ (m + 1)
        ≤ 2 ^ (c * (d + 2)) * 2 ^ ((2 * L' + c) * (d + 2)) := Nat.mul_le_mul hfact hpow_gb
      _ = 2 ^ (c * (d + 2) + (2 * L' + c) * (d + 2)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((2 * L' + 2 * c) * (d + 2)) := by
          congr 1
          ring
  have henv : arithEnvelope m d L ≤ 2 ^ (4 * (d + 2) * L' + 4 * (d + 2) * c + 1) := by
    unfold arithEnvelope
    calc 2 * minorBound m d L ^ 2
        ≤ 2 ^ 1 * (2 ^ ((2 * L' + 2 * c) * (d + 2))) ^ 2 := by
          rw [pow_one]
          exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hminor 2)
      _ = 2 ^ (1 + ((2 * L' + 2 * c) * (d + 2)) * 2) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (4 * (d + 2) * L' + 4 * (d + 2) * c + 1) := by
          congr 1
          ring
  have hexp_lt : 4 * (d + 2) * L' + 4 * (d + 2) * c + 1 < w - 3 := by
    have hbg : 4 * (d + 2) * (2 * L' + c + 2) ≤ w := hw
    set A1 := 4 * (d + 2) * L'
    set A2 := 4 * (d + 2) * c
    have hexp2 : 4 * (d + 2) * (2 * L' + c + 2) = 2 * A1 + A2 + 8 * (d + 2) := by
      dsimp only [A1, A2]
      ring
    have hA1_pos : 8 ≤ A1 := by
      dsimp only [A1]
      exact (show 8 = 8 * 1 from rfl) ▸ Nat.mul_le_mul (by omega) hL'1
    omega
  have hstrict : arithEnvelope m d L < 2 ^ (w - 3) :=
    lt_of_le_of_lt henv (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt)
  have hwsub : (w - 2) - 1 = w - 3 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have hpos : (0 : ℤ) ≤ (2 ^ ((w - 2) - 1) : ℤ) := by positivity
    have hann : (0 : ℤ) ≤ (arithEnvelope m d L : ℤ) := Nat.cast_nonneg _
    linarith
  · rw [hwsub]
    exact_mod_cast hstrict

private theorem matGet_natAbs_lt {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L) (i k : ℕ) :
    (matGet inst i k).natAbs < 2 ^ L := by
  unfold matGet
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i * inst.cols + k < inst.matEntries.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hMagA _ (List.getElem_mem hlt)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact Nat.two_pow_pos L

private theorem objGet_natAbs_lt {inst : ProjectionInstance} {L : ℕ}
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) (k : ℕ) :
    (objGet inst k).natAbs < 2 ^ L := by
  unfold objGet
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : k < inst.objEntries.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hMagC _ (List.getElem_mem hlt)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact Nat.two_pow_pos L

private theorem sum_range_natAbs_le (t B : ℕ) (f : ℕ → ℤ)
    (hf : ∀ k < t, (f k).natAbs ≤ B) :
    (∑ k ∈ Finset.range t, f k).natAbs ≤ t * B := by
  induction t with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih fun k hk => hf k (Nat.lt_succ_of_lt hk)) (hf u (Nat.lt_succ_self u)))

private theorem gramPartial_natAbs_le {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    {len : ℕ} (hlen : len ≤ inst.cols) (i j : ℕ) :
    (gramRhsSum inst i len).natAbs ≤ gramBound (inst.rows + inst.cols) L ∧
      (gramMatSum inst i j len).natAbs ≤ gramBound (inst.rows + inst.cols) L := by
  have h2L : 2 ^ L * 2 ^ L ≤ 2 ^ (2 * max L 1) := by
    rw [← Nat.pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (le_max_left L 1))
  have hcap : len * 2 ^ (2 * max L 1) ≤ gramBound (inst.rows + inst.cols) L := by
    unfold gramBound
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨(sum_range_natAbs_le len _ _ fun k _ => ?_).trans hcap,
    (sum_range_natAbs_le len _ _ fun k _ => ?_).trans hcap⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le (objGet_natAbs_lt hMagC k).le).trans h2L
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le (matGet_natAbs_lt hMagA j k).le).trans h2L

private theorem augGramTable_abs_le {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (i : Fin (augGramTable inst).numRows) (j : Fin (augGramTable inst).numCols) :
    |(augGramTable inst).toMatrix i j| ≤ (gramBound (inst.rows + inst.cols) L : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le, Cslib.RowTable.toMatrix_apply,
    augGramTable_entry inst i.isLt j.isLt]
  obtain ⟨hRhs, hMat⟩ := gramPartial_natAbs_le hMagA hMagC le_rfl i.val j.val
  split_ifs
  exacts [hMat, hRhs]

private theorem bareissStage_natAbs_le {inst : ProjectionInstance} {L col : ℕ}
    {st : Cslib.LinearAlgebra.BareissState}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    (∀ i < inst.rows, ∀ j < inst.rows + 1,
      (st.table.entry i j).natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L) ∧
      st.pivotDet.natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L := by
  obtain ⟨htbl, hdet⟩ :=
    Cslib.LinearAlgebra.bareissInv_entry_bound hinv (augGramTable_abs_le hMagA hMagC)
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · have h := htbl ⟨i, hi⟩ ⟨j, hj⟩
    rw [← Int.natCast_natAbs] at h
    exact Int.ofNat_le.mp h
  · rw [← Int.natCast_natAbs] at hdet
    exact Int.ofNat_le.mp hdet

private theorem projExtractPartial_natAbs_le {inst : ProjectionInstance} {L len : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hlen : len ≤ inst.rows) (j : ℕ) :
    (projExtractSum inst j len).natAbs ≤
      arithEnvelope inst.rows (inst.rows + inst.cols) L := by
  set M := minorBound inst.rows (inst.rows + inst.cols) L
  have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  obtain ⟨htbl, hdet⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hy_le : ∀ col, (gramYNum inst col).natAbs ≤ M := fun col => by
    dsimp only [gramYNum]
    split_ifs with hp
    · exact htbl _ hp inst.rows (Nat.lt_succ_self _)
    · simp
  have h2L_le_gb : 2 ^ L ≤ gramBound (inst.rows + inst.cols) L :=
    two_pow_le_gramBound (inst.rows + inst.cols) L
  have hm1_2L_le_2M : (inst.rows + 1) * 2 ^ L ≤ 2 * M := by
    unfold M minorBound Cslib.LinearAlgebra.stageEntryBound
    rw [Nat.min_eq_left (Nat.le_succ inst.rows)]
    have hpow : gramBound (inst.rows + inst.cols) L ≤
        (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1) := by
      calc gramBound (inst.rows + inst.cols) L
          ≤ (gramBound (inst.rows + inst.cols) L + 1) ^ 1 := by simp
        _ ≤ (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _)
    have hfact_ge : inst.rows + 1 ≤ 2 * (inst.rows + 1).factorial := by
      rcases inst.rows with _ | r
      · decide
      · change r + 2 ≤ 2 * (r + 2).factorial
        have hle : r + 2 ≤ (r + 2).factorial := Nat.self_le_factorial (r + 2)
        omega
    calc (inst.rows + 1) * 2 ^ L
        ≤ (2 * (inst.rows + 1).factorial) *
            (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1) :=
          Nat.mul_le_mul hfact_ge (h2L_le_gb.trans hpow)
      _ = 2 * ((inst.rows + 1).factorial *
            (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1)) := by ring
  have hsum_le : (∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col).natAbs ≤
      len * (2 ^ L * M) :=
    sum_range_natAbs_le len (2 ^ L * M) _ fun col _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (matGet_natAbs_lt hMagA col j).le (hy_le col)
  unfold projExtractSum arithEnvelope
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul]
  have hhead : (gramBareissFinal inst).pivotDet.natAbs * (objGet inst j).natAbs ≤ 2 ^ L * M := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (objGet_natAbs_lt hMagC j).le hdet
  calc (gramBareissFinal inst).pivotDet.natAbs * (objGet inst j).natAbs +
        (∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col).natAbs
      ≤ 2 ^ L * M + inst.rows * (2 ^ L * M) :=
        Nat.add_le_add hhead (hsum_le.trans (Nat.mul_le_mul_right _ hlen))
    _ = ((inst.rows + 1) * 2 ^ L) * M := by ring
    _ ≤ (2 * M) * M := Nat.mul_le_mul_right M hm1_2L_le_2M
    _ = 2 * M ^ 2 := by ring

/-! ### Checked `Cslib.WordRAM` Execution Proof for `bareissKernelProjectCode` -/

section WordRAMProof

open Cslib.WordRAM Cslib.WordRAM.Signed

variable {inst : ProjectionInstance} {x : Data 32}

private theorem execWithin_zero_reg (w : ℕ) (r : Fin 32) (y : Data 32) :
    ExecWithin (B := .standard) w (ram[ r ← #0 ]) y (y.set r 0) 1 :=
  (Exec.const (B := .standard) (Cslib.WordRAM.fits_zero w)).within

private theorem encode_eq_zero_iff {z : ℤ} : encode z = 0 ↔ z = 0 :=
  ⟨fun h => encode_injective h, fun h => h ▸ rfl⟩

private theorem zero_lt_encode_iff {z : ℤ} : 0 < encode z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, encode_eq_zero_iff]

/-- Persistent scalar and pointer registers `9 .. 19` invariant across Phases 0–3. -/
private structure BaseRegs (inst : ProjectionInstance) (x y : Data 32) : Prop where
  rows : y.regs ProjReg.rows = inst.rows
  cols : y.regs ProjReg.cols = inst.cols
  matBase : y.regs ProjReg.matBase = x.regs ProjReg.matBase
  objBase : y.regs ProjReg.objBase = x.regs ProjReg.objBase
  wsBase : y.regs ProjReg.wsBase = x.regs ProjReg.wsBase
  pivColBase : y.regs ProjReg.pivColBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1)
  rowUsedBase : y.regs ProjReg.rowUsedBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows
  outBase : y.regs ProjReg.outBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
  stride : y.regs ProjReg.stride = inst.rows + 1
  one : y.regs ProjReg.one = 1
  zero : y.regs ProjReg.zero = 0

private abbrev PreservesBaseRegs (c : Code .standard 32) : Prop :=
  c.Preserves ProjReg.rows ∧ c.Preserves ProjReg.cols ∧
    c.Preserves ProjReg.matBase ∧ c.Preserves ProjReg.objBase ∧
    c.Preserves ProjReg.wsBase ∧ c.Preserves ProjReg.pivColBase ∧
    c.Preserves ProjReg.rowUsedBase ∧ c.Preserves ProjReg.outBase ∧
    c.Preserves ProjReg.stride ∧ c.Preserves ProjReg.one ∧
    c.Preserves ProjReg.zero

private theorem BaseRegs.of_execWithin {w T : ℕ} {c : Code .standard 32}
    {inst : ProjectionInstance} {x y z : Data 32}
    (hb : BaseRegs inst x y) (he : ExecWithin w c y z T) (hp : PreservesBaseRegs c) :
    BaseRegs inst x z := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hp
  exact
    { rows := (he.regs_eq p1).trans hb.rows
      cols := (he.regs_eq p2).trans hb.cols
      matBase := (he.regs_eq p3).trans hb.matBase
      objBase := (he.regs_eq p4).trans hb.objBase
      wsBase := (he.regs_eq p5).trans hb.wsBase
      pivColBase := (he.regs_eq p6).trans hb.pivColBase
      rowUsedBase := (he.regs_eq p7).trans hb.rowUsedBase
      outBase := (he.regs_eq p8).trans hb.outBase
      stride := (he.regs_eq p9).trans hb.stride
      one := (he.regs_eq p10).trans hb.one
      zero := (he.regs_eq p11).trans hb.zero }

private theorem modifies_workspace_write {inst : ProjectionInstance} {x : Data 32}
    {m : ℕ → ℕ} (hm : Modifies (workspaceFootprint inst x) x.mem m)
    {a : ℕ} (ha_lo : x.regs ProjReg.wsBase ≤ a)
    (ha_hi : a < x.regs ProjReg.wsBase + workspaceLen inst) (v : ℕ) :
    Modifies (workspaceFootprint inst x) x.mem (Function.update m a v) := by
  intro b hb
  have hba : b ≠ a := fun h => by
    subst h
    exact hb (Block.mem_footprint.mpr ⟨ha_lo, ha_hi⟩)
  rw [Function.update_of_ne hba]
  exact hm b hb

private theorem read_mat_of_modifies {w : ℕ} {inst : ProjectionInstance} {x y : Data 32}
    (hLayout : ValidProjectionInput w inst x)
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem)
    {i k : ℕ} (hi : i < inst.rows) (hk : k < inst.cols) :
    y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) = encode (matGet inst i k) := by
  have hlt : i * inst.cols + k < inst.rows * inst.cols := by
    calc i * inst.cols + k < i * inst.cols + inst.cols := Nat.add_lt_add_left hk _
      _ = (i + 1) * inst.cols := (Nat.succ_mul i inst.cols).symm
      _ ≤ inst.rows * inst.cols := Nat.mul_le_mul_right _ hi
  obtain ⟨-, -, -, -, -, hDisjMat, -, hMemMat, -⟩ := hLayout
  have hin_mat : x.regs ProjReg.matBase + (i * inst.cols + k) ∈
      (Block.mk (x.regs ProjReg.matBase) (inst.rows * inst.cols)).footprint :=
    Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩
  have hnot_ws : x.regs ProjReg.matBase + (i * inst.cols + k) ∉ workspaceFootprint inst x :=
    Finset.disjoint_left.mp hDisjMat hin_mat
  rw [hm _ hnot_ws, hMemMat _ hlt]
  rfl

private theorem read_obj_of_modifies {w : ℕ} {inst : ProjectionInstance} {x y : Data 32}
    (hLayout : ValidProjectionInput w inst x)
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem)
    {k : ℕ} (hk : k < inst.cols) :
    y.mem (x.regs ProjReg.objBase + k) = encode (objGet inst k) := by
  obtain ⟨-, -, -, -, -, -, hDisjObj, -, hMemObj⟩ := hLayout
  have hin_obj : x.regs ProjReg.objBase + k ∈
      (Block.mk (x.regs ProjReg.objBase) inst.cols).footprint :=
    Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
  have hnot_ws : x.regs ProjReg.objBase + k ∉ workspaceFootprint inst x :=
    Finset.disjoint_left.mp hDisjObj hin_obj
  rw [hm _ hnot_ws, hMemObj _ hk]
  rfl

private theorem tbl_offset_lt {m i j : ℕ} (hi : i < m) (hj : j < m + 1) :
    i * (m + 1) + j < m * (m + 1) := by
  calc i * (m + 1) + j < i * (m + 1) + (m + 1) := Nat.add_lt_add_left hj _
    _ = (i + 1) * (m + 1) := (Nat.succ_mul i (m + 1)).symm
    _ ≤ m * (m + 1) := Nat.mul_le_mul_right _ hi

private def seqAppend : Code .standard 32 → Code .standard 32 → Code .standard 32
  | .seq c₁ c₂, rest => .seq c₁ (seqAppend c₂ rest)
  | c₁, rest => .seq c₁ rest

private theorem execWithin_seqAppend {w t₁ t₂ : ℕ} {c₁ c₂ : Code .standard 32}
    {x y z : Data 32} (h₁ : ExecWithin w c₁ x y t₁) (h₂ : ExecWithin w c₂ y z t₂) :
    ExecWithin w (seqAppend c₁ c₂) x z (t₁ + t₂) := by
  induction c₁ generalizing x y t₁ with
  | seq a b _ ihb =>
    obtain ⟨_, _, _, ha, hb, ht⟩ := ExecWithin.seq_iff.mp h₁
    exact (ha.seq (ihb hb h₂)).mono (by omega)
  | _ => exact h₁.seq h₂

/-- Row-major offset bound `i * cols + k < rows * cols`. -/
private theorem mat_offset_lt {rows cols i k : ℕ} (hi : i < rows) (hk : k < cols) :
    i * cols + k < rows * cols :=
  calc i * cols + k < i * cols + cols := Nat.add_lt_add_left hk _
    _ = (i + 1) * cols := (Nat.succ_mul i cols).symm
    _ ≤ rows * cols := Nat.mul_le_mul_right _ hi

/-- Strict row-major monotonicity `u * stride + v < i * stride` whenever `u < i` and `v < stride`. -/
private theorem tbl_row_lt {stride u i v : ℕ} (hu : u < i) (hv : v < stride) :
    u * stride + v < i * stride :=
  calc u * stride + v < u * stride + stride := Nat.add_lt_add_left hv _
    _ = (u + 1) * stride := (Nat.succ_mul u stride).symm
    _ ≤ i * stride := Nat.mul_le_mul_right _ hu

/-- Word-width fit bundle for the address computation `wsBase + (r * (m + 1) + c)` of a table cell. -/
private theorem fits_tbl_entry {w : ℕ} (hLayout : ValidProjectionInput w inst x)
    {r c : ℕ} (hr : r < inst.rows) (hc : c < inst.rows + 1) :
    Fits w (r * (inst.rows + 1)) ∧ Fits w (r * (inst.rows + 1) + c) ∧
      Fits w (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + c)) := by
  have hFitWs := hLayout.2.2.2.2.1
  have hoff := tbl_offset_lt hr hc
  exact ⟨hFitWs.of_le (by dsimp only [workspaceLen]; omega),
    hFitWs.of_le (by dsimp only [workspaceLen]; omega),
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)⟩

/-- Incrementing `idxK` by `one` takes 1 instruction and preserves memory. -/
private theorem exec_inc_idxK_one {w col : ℕ} {z : Data 32}
    (hz_k : z.regs ProjReg.idxK = col) (hz_one : z.regs ProjReg.one = 1)
    (hfit : Fits w (col + 1)) :
    ∃ z', ExecWithin w (ram[ ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]) z z' 1 ∧
      z'.regs ProjReg.idxK = col + 1 ∧ z'.mem = z.mem := by
  wram_exec [hz_k, hz_one]
  wram_simp

/-- Signed width fit bundle for the final Bareiss state `gramBareissFinal inst` and all matrix,
objective, and extraction products. -/
private theorem gramBareissFinal_signedFits {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    let stFinal := gramBareissFinal inst
    (w - 2) + 2 = w ∧
    Cslib.GenericRAM.Signed.Fits (w - 2) stFinal.pivotDet ∧
    (∀ p < inst.rows, Cslib.GenericRAM.Signed.Fits (w - 2) (stFinal.table.entry p inst.rows)) ∧
    (∀ r j, Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst r j)) ∧
    (∀ j, Cslib.GenericRAM.Signed.Fits (w - 2) (objGet inst j)) ∧
    (∀ j, Cslib.GenericRAM.Signed.Fits (w - 2) (stFinal.pivotDet * objGet inst j)) ∧
    (∀ col j p, p < inst.rows →
      Cslib.GenericRAM.Signed.Fits (w - 2)
        (matGet inst col j * stFinal.table.entry p inst.rows)) := by
  intro stFinal
  have hw_eq : (w - 2) + 2 = w := by
    have := (bareissGramWidth_ge_32 (inst.rows + inst.cols) L).trans hw
    omega
  have hEnv := arithEnvelope_fits hw
  have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  obtain ⟨htbl_bd, hdet_bd⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hM_le_env := minorBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  have h2L_le_M := two_pow_le_minorBound inst.rows (inst.rows + inst.cols) L
  have hM2_le_env := minorBound_mul_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  refine ⟨hw_eq, hEnv.of_natAbs_le (hdet_bd.trans hM_le_env),
    fun p hp => hEnv.of_natAbs_le ((htbl_bd p hp inst.rows (Nat.lt_succ_self _)).trans hM_le_env),
    fun r j => hEnv.of_natAbs_le (((matGet_natAbs_lt hMagA r j).le.trans h2L_le_M).trans hM_le_env),
    fun j => hEnv.of_natAbs_le (((objGet_natAbs_lt hMagC j).le.trans h2L_le_M).trans hM_le_env),
    fun j => hEnv.of_natAbs_le (by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul hdet_bd ((objGet_natAbs_lt hMagC j).le.trans h2L_le_M)).trans hM2_le_env),
    fun col j p hp => hEnv.of_natAbs_le (by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul ((matGet_natAbs_lt hMagA col j).le.trans h2L_le_M)
        (htbl_bd p hp inst.rows (Nat.lt_succ_self _))).trans hM2_le_env)⟩

/-- Phase 0: Initialize workspace pointers, `pivColBase[0..m-1] ← m`, and
`rowUsedBase[0..m-1] ← 0`. -/
private theorem exec_initWorkspaceCode {w : ℕ} (hw32 : 32 ≤ w)
    (inst : ProjectionInstance) (x : Data 32) (hLayout : ValidProjectionInput w inst x) :
    ∃ y, ExecWithin w BareissCode.initWorkspaceCode x y (7 * inst.rows + 11) ∧
      BaseRegs inst x y ∧
      y.regs ProjReg.prevDet = encode 1 ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + i) = inst.rows) ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) := by
  have ⟨hRows, hCols, _, _, hFitWs, _, _, _, _⟩ := hLayout
  have hFit2 : Fits w 2 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hw32)
  have hSetup : ∃ s, ExecWithin w BareissCode.initWorkspaceSetup x s 9 ∧
      BaseRegs inst x s ∧ s.regs ProjReg.prevDet = encode 1 ∧
      s.regs ProjReg.idxI = 0 ∧ s.mem = x.mem := by
    have hws_expand : workspaceLen inst =
        inst.rows * (inst.rows + 1) + inst.rows + inst.rows + (inst.cols + 1) := by
      dsimp only [workspaceLen]; ring
    have hFitWs' : Fits w (x.regs ProjReg.wsBase +
        (inst.rows * (inst.rows + 1) + inst.rows + inst.rows + (inst.cols + 1))) :=
      hws_expand ▸ hFitWs
    wram_exec [BareissCode.initWorkspaceSetup, hRows]
    refine ⟨?_, ?_, ?_, rfl⟩
    · refine ⟨by wram_simp [hRows], by wram_simp [hCols], by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, ?_,
        by wram_simp, by wram_simp, by wram_simp⟩
      wram_simp
      omega
    · wram_simp
      decide
    · wram_simp
  obtain ⟨s, hs_exec, hs_base, hs_det, hs_i, hs_mem⟩ := hSetup
  let P (idx : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧
    y.regs ProjReg.prevDet = encode 1 ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ k < idx,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + k) = inst.rows) ∧
    (∀ k < idx,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + k) = 0)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxI) (limit := ProjReg.rows)
    (body := BareissCode.initWorkspaceBody) (N := inst.rows) (T := 5) (x := s) P
    (fun y hy => hy.left.rows)
    (fun y ⟨hy_base, hy_det, hy_mod, hy_piv, hy_used⟩ hlt => by
      have hws_lt1 : inst.rows * (inst.rows + 1) + y.regs ProjReg.idxI < workspaceLen inst := by
        dsimp only [workspaceLen]; omega
      have hws_lt2 : inst.rows * (inst.rows + 1) + inst.rows + y.regs ProjReg.idxI <
          workspaceLen inst := by
        dsimp only [workspaceLen]; omega
      have hfit1 : Fits w (y.regs ProjReg.pivColBase + y.regs ProjReg.idxI) :=
        hy_base.pivColBase.symm ▸ hFitWs.of_le (by omega)
      have hfit2 : Fits w (y.regs ProjReg.rowUsedBase + y.regs ProjReg.idxI) :=
        hy_base.rowUsedBase.symm ▸ hFitWs.of_le (by omega)
      have hfit3 : Fits w (y.regs ProjReg.idxI + 1) :=
        hFitWs.of_le (by dsimp only [workspaceLen]; omega)
      have hStep : ∃ z, ExecWithin w BareissCode.initWorkspaceBody y z 5 ∧
          z.regs ProjReg.idxI = y.regs ProjReg.idxI + 1 ∧
          z.mem = Function.update
            (Function.update y.mem (y.regs ProjReg.pivColBase + y.regs ProjReg.idxI) inst.rows)
            (y.regs ProjReg.rowUsedBase + y.regs ProjReg.idxI) 0 := by
        wram_exec [BareissCode.initWorkspaceBody, hy_base.rows, hy_base.zero, hy_base.one]
        wram_simp
      obtain ⟨z, hz_exec, hz_i, hz_mem⟩ := hStep
      refine ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide),
        (hz_exec.regs_eq (by decide)).trans hy_det, ?_, ?_, ?_⟩, hz_i⟩
      · rw [hz_mem, hy_base.pivColBase, hy_base.rowUsedBase]
        refine modifies_workspace_write (modifies_workspace_write hy_mod (by omega) (by omega) _)
          (by omega) (by omega) _
      · intro k hk
        rw [hz_mem, hy_base.pivColBase, hy_base.rowUsedBase, Function.update_of_ne (by omega)]
        by_cases hki : k = y.regs ProjReg.idxI
        · exact hki ▸ Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]
          exact hy_piv k (by omega)
      · intro k hk
        rw [hz_mem, hy_base.pivColBase, hy_base.rowUsedBase]
        by_cases hki : k = y.regs ProjReg.idxI
        · exact hki ▸ Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hy_used k (by omega))
    (by omega)
    (hs_i.symm ▸ ⟨hs_base, hs_det, hs_mem.symm ▸ Modifies.refl _ x.mem,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_det, hy_mod, hy_piv, hy_used⟩, -⟩ := hLoop
  exact ⟨y, (hs_exec.seq hy_exec).mono (by rw [hs_i]; omega),
    hy_base, hy_det, hy_mod, hy_piv, hy_used⟩

/-- Inner loop of Phase 1A: computes `gramRhsSum inst i cols` in `ProjReg.acc`. -/
private theorem exec_gramRhsLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase : BaseRegs inst x y₀)
    (hmod : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    {i : ℕ} (hi : i < inst.rows)
    (hI : y₀.regs ProjReg.idxI = i) (hK : y₀.regs ProjReg.idxK = 0)
    (hAcc : y₀.regs ProjReg.acc = encode 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxK ProjReg.cols) BareissCode.gramRhsInnerBody)
        y₀ y (41 * inst.cols + 2) ∧
      BaseRegs inst x y ∧
      y.mem = y₀.mem ∧
      y.regs ProjReg.idxI = i ∧
      y.regs ProjReg.acc = encode (gramRhsSum inst i inst.cols) := by
  have hw_eq : (w - 2) + 2 = w := by
    have := (bareissGramWidth_ge_32 (inst.rows + inst.cols) L).trans hw
    omega
  have hEnv := arithEnvelope_fits hw
  have hFitMat := hLayout.2.2.1
  have hFitObj := hLayout.2.2.2.1
  let P (k : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.mem = y₀.mem ∧ y.regs ProjReg.idxI = i ∧
    y.regs ProjReg.acc = encode (gramRhsSum inst i k)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxK) (limit := ProjReg.cols)
    (body := BareissCode.gramRhsInnerBody) (N := inst.cols) (T := 39) (x := y₀) P
    (fun y hy => hy.left.cols)
    (fun y ⟨hy_base, hy_mem, hy_i, hy_acc⟩ hk => by
      set k := y.regs ProjReg.idxK
      have hoff_lt : i * inst.cols + k < inst.rows * inst.cols := mat_offset_lt hi hk
      have hfit_mul : Fits w (i * inst.cols) := hFitMat.of_le (by omega)
      have hfit_off : Fits w (i * inst.cols + k) := hFitMat.of_le (by omega)
      have hfit_a1 : Fits w (x.regs ProjReg.matBase + (i * inst.cols + k)) :=
        hFitMat.of_le (by omega)
      have hfit_a2 : Fits w (x.regs ProjReg.objBase + k) := hFitObj.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hFitObj.of_le (by omega)
      have hReadA : y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) =
          encode (matGet inst i k) :=
        hy_mem ▸ read_mat_of_modifies hLayout hmod hi hk
      have hReadC : y.mem (x.regs ProjReg.objBase + k) = encode (objGet inst k) :=
        hy_mem ▸ read_obj_of_modifies hLayout hmod hk
      have h2L_gb := two_pow_mul_le_gramBound (inst.rows + inst.cols) L
      have hgb_env := gramBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
      have hfA : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k) :=
        hEnv.of_natAbs_le ((matGet_natAbs_lt hMagA i k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfC : Cslib.GenericRAM.Signed.Fits (w - 2) (objGet inst k) :=
        hEnv.of_natAbs_le ((objGet_natAbs_lt hMagC k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfProd : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k * objGet inst k) := by
        refine hEnv.of_natAbs_le ?_
        rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le
          (objGet_natAbs_lt hMagC k).le).trans (h2L_gb.trans hgb_env)
      have hfAcc : Cslib.GenericRAM.Signed.Fits (w - 2) (gramRhsSum inst i k) :=
        hEnv.of_natAbs_le (((gramPartial_natAbs_le hMagA hMagC hk.le i 0).left).trans hgb_env)
      have hBody : ∃ z, ExecWithin ((w - 2) + 2) BareissCode.gramRhsInnerBody y z 39 ∧
          z.mem = y.mem ∧ z.regs ProjReg.idxK = k + 1 ∧
          z.regs ProjReg.acc = encode (gramRhsSum inst i (k + 1)) := by
        unfold BareissCode.gramRhsInnerBody
        refine WP.exists_execWithin ?_
        wram_exec [hy_i, hy_base.cols, hy_base.matBase, hy_base.objBase, hy_base.one,
          hw_eq, hReadA, hReadC, k]
        wram_call (Signed.exec_multiply (r := 23) hfA hfC hfProd _
          (by wram_simp [hReadA, k]) (by wram_simp [hReadC, k])) with
          z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
        have hz₁_acc : z₁.regs ProjReg.acc = encode (gramRhsSum inst i k) :=
          (hz₁_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [hy_acc])
        have hz₁_k : z₁.regs ProjReg.idxK = k :=
          (hz₁_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [k])
        have hz₁_one : z₁.regs ProjReg.one = 1 :=
          (hz₁_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hy_base.one])
        wram_exec [hz₁_acc, hz₁_res]
        wram_call (Signed.exec_add (r := 23) hfAcc hfProd _) with
          z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
        have hz₂_k : z₂.regs ProjReg.idxK = k :=
          (hz₂_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [hz₁_k])
        have hz₂_one : z₂.regs ProjReg.one = 1 :=
          (hz₂_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hz₁_one])
        wram_exec [hz₂_res, hz₂_k, hz₂_one, hw_eq]
        wram_simp [gramRhsSum, Finset.sum_range_succ, GenericRAM.Signed.Arithmetic.eval,
          hz₂_mem, hz₁_mem, k]
      rw [hw_eq] at hBody
      obtain ⟨z, hz_exec, hz_mem, hz_k, hz_acc⟩ := hBody
      exact ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide),
        hz_mem.trans hy_mem, (hz_exec.regs_eq (by decide)).trans hy_i, hz_acc⟩, hz_k⟩)
    (by omega)
    (hK.symm ▸ ⟨hbase, rfl, hI, hAcc⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mem, hy_i, hy_acc⟩, -⟩ := hLoop
  exact ⟨y, hy_exec.mono (by rw [hK]; omega), hy_base, hy_mem, hy_i, hy_acc⟩

/-- Inner loop of Phase 1B: computes `gramMatSum inst i j cols` in `ProjReg.acc`. -/
private theorem exec_gramMatLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase : BaseRegs inst x y₀)
    (hmod : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    {i j : ℕ} (hi : i < inst.rows) (hj : j < inst.rows)
    (hI : y₀.regs ProjReg.idxI = i) (hJ : y₀.regs ProjReg.idxJ = j)
    (hK : y₀.regs ProjReg.idxK = 0) (hAcc : y₀.regs ProjReg.acc = encode 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxK ProjReg.cols) BareissCode.gramMatInnerBody)
        y₀ y (43 * inst.cols + 2) ∧
      BaseRegs inst x y ∧
      y.mem = y₀.mem ∧
      y.regs ProjReg.idxI = i ∧
      y.regs ProjReg.idxJ = j ∧
      y.regs ProjReg.acc = encode (gramMatSum inst i j inst.cols) := by
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 _ L).trans hw
  have hw_eq : (w - 2) + 2 = w := by omega
  have hEnv := arithEnvelope_fits hw
  have ⟨_, _, hFitMat, hFitObj, _, _, _, _, _⟩ := hLayout
  let P (k : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.mem = y₀.mem ∧ y.regs ProjReg.idxI = i ∧ y.regs ProjReg.idxJ = j ∧
    y.regs ProjReg.acc = encode (gramMatSum inst i j k)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxK) (limit := ProjReg.cols)
    (body := BareissCode.gramMatInnerBody) (N := inst.cols) (T := 41) (x := y₀) P
    (fun y hy => hy.left.cols)
    (fun y ⟨hy_base, hy_mem, hy_i, hy_j, hy_acc⟩ hk => by
      set k := y.regs ProjReg.idxK
      have hoff_i : i * inst.cols + k < inst.rows * inst.cols := mat_offset_lt hi hk
      have hoff_j : j * inst.cols + k < inst.rows * inst.cols := mat_offset_lt hj hk
      have hfit_muli : Fits w (i * inst.cols) := hFitMat.of_le (by omega)
      have hfit_offi : Fits w (i * inst.cols + k) := hFitMat.of_le (by omega)
      have hfit_a1 : Fits w (x.regs ProjReg.matBase + (i * inst.cols + k)) :=
        hFitMat.of_le (by omega)
      have hfit_mulj : Fits w (j * inst.cols) := hFitMat.of_le (by omega)
      have hfit_offj : Fits w (j * inst.cols + k) := hFitMat.of_le (by omega)
      have hfit_a2 : Fits w (x.regs ProjReg.matBase + (j * inst.cols + k)) :=
        hFitMat.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hFitObj.of_le (by omega)
      have hReadAi : y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) =
          encode (matGet inst i k) :=
        hy_mem ▸ read_mat_of_modifies hLayout hmod hi hk
      have hReadAj : y.mem (x.regs ProjReg.matBase + (j * inst.cols + k)) =
          encode (matGet inst j k) :=
        hy_mem ▸ read_mat_of_modifies hLayout hmod hj hk
      have h2L_gb := two_pow_mul_le_gramBound (inst.rows + inst.cols) L
      have hgb_env := gramBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
      have hfAi : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k) :=
        hEnv.of_natAbs_le ((matGet_natAbs_lt hMagA i k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfAj : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst j k) :=
        hEnv.of_natAbs_le ((matGet_natAbs_lt hMagA j k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfProd : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k * matGet inst j k) := by
        refine hEnv.of_natAbs_le ?_
        rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le
          (matGet_natAbs_lt hMagA j k).le).trans (h2L_gb.trans hgb_env)
      have hfAcc : Cslib.GenericRAM.Signed.Fits (w - 2) (gramMatSum inst i j k) :=
        hEnv.of_natAbs_le (((gramPartial_natAbs_le hMagA hMagC hk.le i j).right).trans hgb_env)
      have hBody : ∃ z, ExecWithin ((w - 2) + 2) BareissCode.gramMatInnerBody y z 41 ∧
          z.mem = y.mem ∧ z.regs ProjReg.idxK = k + 1 ∧
          z.regs ProjReg.acc = encode (gramMatSum inst i j (k + 1)) := by
        unfold BareissCode.gramMatInnerBody
        refine WP.exists_execWithin ?_
        wram_exec [hy_i, hy_j, hy_base.cols, hy_base.matBase, hy_base.one,
          hw_eq, hReadAi, hReadAj, k]
        wram_call (Signed.exec_multiply (r := 23) hfAi hfAj hfProd _
          (by wram_simp [hReadAi, k]) (by wram_simp [hReadAj, k])) with
          z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
        have hz₁_acc : z₁.regs ProjReg.acc = encode (gramMatSum inst i j k) :=
          (hz₁_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [hy_acc])
        have hz₁_k : z₁.regs ProjReg.idxK = k :=
          (hz₁_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [k])
        have hz₁_one : z₁.regs ProjReg.one = 1 :=
          (hz₁_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hy_base.one])
        wram_exec [hz₁_acc, hz₁_res]
        wram_call (Signed.exec_add (r := 23) hfAcc hfProd _) with
          z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
        have hz₂_k : z₂.regs ProjReg.idxK = k :=
          (hz₂_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [hz₁_k])
        have hz₂_one : z₂.regs ProjReg.one = 1 :=
          (hz₂_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hz₁_one])
        wram_exec [hz₂_res, hz₂_k, hz₂_one, hw_eq]
        wram_simp [gramMatSum, Finset.sum_range_succ, GenericRAM.Signed.Arithmetic.eval,
          hz₂_mem, hz₁_mem, k]
      rw [hw_eq] at hBody
      obtain ⟨z, hz_exec, hz_mem, hz_k, hz_acc⟩ := hBody
      exact ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide),
        hz_mem.trans hy_mem, (hz_exec.regs_eq (by decide)).trans hy_i,
        (hz_exec.regs_eq (by decide)).trans hy_j, hz_acc⟩, hz_k⟩)
    (by omega)
    (hK.symm ▸ ⟨hbase, rfl, hI, hJ, hAcc⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mem, hy_i, hy_j, hy_acc⟩, -⟩ := hLoop
  exact ⟨y, hy_exec.mono (by rw [hK]; omega), hy_base, hy_mem, hy_i, hy_j, hy_acc⟩

/-- Column loop inside Phase 1 (`gramMatColBody`): fills row `i` entries `T[i, 0..m-1]` with
`(A * Aᵀ)_{i, j}` while preserving earlier rows, `T[i, m]`, `pivColBase`, and `rowUsedBase`. -/
private theorem exec_gramMatColLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    {i : ℕ} (hi : i < inst.rows)
    (hI₀ : y₀.regs ProjReg.idxI = i) (hJ₀ : y₀.regs ProjReg.idxJ = 0)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hprev₀ : ∀ u < i, ∀ v < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry u v))
    (him₀ : y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
      encode ((augGramTable inst).entry i inst.rows))
    (hpiv₀ : ∀ u < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows)
    (hused₀ : ∀ u < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxJ ProjReg.rows) BareissCode.gramMatColBody)
        y₀ y (inst.rows * (43 * inst.cols + 12) + 2) ∧
      BaseRegs inst x y ∧ y.regs ProjReg.idxI = i ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ u < i, ∀ v < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
          encode ((augGramTable inst).entry u v)) ∧
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
        encode ((augGramTable inst).entry i inst.rows) ∧
      (∀ v < inst.rows,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + v)) =
          encode ((augGramTable inst).entry i v)) ∧
      (∀ u < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows) ∧
      (∀ u < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0) := by
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hfit_istr : Fits w (i * (inst.rows + 1)) :=
    hFitWs.of_le (by have := tbl_offset_lt hi (Nat.lt_succ_self inst.rows); dsimp only [workspaceLen]; omega)
  let PCol (colIdx : ℕ) (z : Data 32) : Prop :=
    BaseRegs inst x z ∧ z.regs ProjReg.idxI = i ∧
    Modifies (workspaceFootprint inst x) x.mem z.mem ∧
    (∀ u < i, ∀ v < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry u v)) ∧
    z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
      encode ((augGramTable inst).entry i inst.rows) ∧
    (∀ v < colIdx,
      z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry i v)) ∧
    (∀ u < inst.rows,
      z.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows) ∧
    (∀ u < inst.rows,
      z.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0)
  have hMid := ExecWithin.loop_count (w := w) (index := ProjReg.idxJ) (limit := ProjReg.rows)
    (body := BareissCode.gramMatColBody) (N := inst.rows) (T := 43 * inst.cols + 10)
    (x := y₀) PCol (fun z hz => hz.left.rows)
    (fun z ⟨hz_base, hz_i, hz_mod, hz_prev, hz_im, hz_row, hz_piv, hz_used⟩ hj => by
      set j := z.regs ProjReg.idxJ
      let z1 := (z.set ProjReg.acc 0).set ProjReg.idxK 0
      have hz1_exec : ExecWithin (B := .standard) w
          (ram[ ProjReg.acc ← #0; ProjReg.idxK ← #0 ]) z z1 2 :=
        ((Exec.const (B := .standard) hFit0).within).seq
          ((Exec.const (B := .standard) hFit0).within)
      have hz1_base : BaseRegs inst x z1 := hz_base.of_execWithin hz1_exec (by decide)
      obtain ⟨z2, hz2_exec, hz2_base, hz2_mem, hz2_i, hz2_j, hz2_acc⟩ :=
        exec_gramMatLoop hw hMagA hMagC hLayout hz1_base (hz_mod : Modifies _ _ z1.mem)
          hi hj hz_i rfl rfl rfl
      have hoff_ij : i * (inst.rows + 1) + j < inst.rows * (inst.rows + 1) :=
        tbl_offset_lt hi (Nat.lt_succ_of_lt hj)
      have hws_lt_ij : i * (inst.rows + 1) + j < workspaceLen inst := by
        dsimp only [workspaceLen]; omega
      have hfit_ij : Fits w (i * (inst.rows + 1) + j) := hFitWs.of_le (by omega)
      have hfit_aij : Fits w (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) :=
        hFitWs.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
      have hTail : ∃ z3, ExecWithin w (ram[
          ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
          ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
          ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
          *ProjReg.addr1 ← ProjReg.acc;
          ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]) z2 z3 5 ∧
          z3.regs ProjReg.idxI = i ∧ z3.regs ProjReg.idxJ = j + 1 ∧
          z3.mem = Function.update z.mem
            (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j))
            (encode (gramMatSum inst i j inst.cols)) := by
        wram_exec [hz2_i, hz2_j, hz2_base.stride, hz2_base.wsBase, hz2_base.one, hz2_acc]
        wram_simp [hz2_i, hz2_mem, z1, j]
      obtain ⟨z3, hz3_exec, hz3_i, hz3_j, hz3_mem⟩ := hTail
      have hColExec : ExecWithin w BareissCode.gramMatColBody z z3 (43 * inst.cols + 10) := by
        unfold BareissCode.gramMatColBody
        exact (execWithin_seqAppend hz1_exec (hz2_exec.seq hz3_exec)).mono (by omega)
      refine ⟨z3, hColExec, ⟨hz_base.of_execWithin hColExec (by decide), hz3_i, ?_,
        ?_, ?_, ?_, ?_, ?_⟩, hz3_j⟩
      · rw [hz3_mem]
        exact modifies_workspace_write hz_mod (by omega) (by omega) _
      · intro u hu v hv
        have := tbl_row_lt hu hv
        rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_prev u hu v hv
      · rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_im
      · intro v hv
        rw [hz3_mem]
        by_cases hvj : v = j
        · subst hvj
          rw [Function.update_self, augGramTable_entry inst hi (Nat.lt_succ_of_lt hj),
            ite_eq_left hj]
        · rw [Function.update_of_ne (by omega)]
          exact hz_row v (by omega)
      · intro u hu
        rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_piv u hu
      · intro u hu
        rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_used u hu)
    (by omega)
    (hJ₀.symm ▸ ⟨hbase₀, hI₀, hmod₀, hprev₀, him₀,
      fun _ h => absurd h (Nat.not_lt_zero _), hpiv₀, hused₀⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_i, hy_mod, hy_prev, hy_im, hy_row, hy_piv, hy_used⟩, -⟩ := hMid
  exact ⟨y, hy_exec.mono (by rw [hJ₀]; omega), hy_base, hy_i, hy_mod, hy_prev, hy_im,
    hy_row, hy_piv, hy_used⟩

/-- Phase 1: Build the `m × (m + 1)` augmented Gram table `augGramTable inst` at `wsBase`,
preserving `pivColBase` and `rowUsedBase`. -/
private theorem exec_buildGramCode {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs ProjReg.prevDet = encode 1)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hpiv₀ : ∀ i < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + i) = inst.rows)
    (hused₀ : ∀ i < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) :
    ∃ y, ExecWithin w BareissCode.buildGramCode y₀ y
        (43 * inst.rows ^ 2 * inst.cols + 41 * inst.rows * inst.cols +
          12 * inst.rows ^ 2 + 14 * inst.rows + 3) ∧
      BaseRegs inst x y ∧
      y.regs ProjReg.prevDet = encode 1 ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode ((augGramTable inst).entry i j)) ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + i) = inst.rows) ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) := by
  have ⟨_, _, _, _, hFitWs, _, _, _, _⟩ := hLayout
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hInitI := execWithin_zero_reg w ProjReg.idxI y₀
  set s₀ := y₀.set ProjReg.idxI 0
  let PRow (rowIdx : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧
    y.regs ProjReg.prevDet = encode 1 ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ u < rowIdx, ∀ v < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry u v)) ∧
    (∀ u < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows) ∧
    (∀ u < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0)
  let rowBodyBudget := 43 * inst.rows * inst.cols + 41 * inst.cols + 12 * inst.rows + 12
  have hOuter := ExecWithin.loop_count (w := w) (index := ProjReg.idxI) (limit := ProjReg.rows)
    (body := BareissCode.gramRowBody) (N := inst.rows) (T := rowBodyBudget) (x := s₀) PRow
    (fun y hy => hy.left.rows)
    (fun y ⟨hy_base, hy_det, hy_mod, hy_tbl, hy_piv, hy_used⟩ hi => by
      set i := y.regs ProjReg.idxI
      let y1 := (y.set ProjReg.acc 0).set ProjReg.idxK 0
      have hy1_exec : ExecWithin (B := .standard) w
          (ram[ ProjReg.acc ← #0; ProjReg.idxK ← #0 ]) y y1 2 :=
        ((Exec.const (B := .standard) hFit0).within).seq
          ((Exec.const (B := .standard) hFit0).within)
      obtain ⟨y2, hy2_exec, hy2_base, hy2_mem, hy2_i, hy2_acc⟩ :=
        exec_gramRhsLoop hw hMagA hMagC hLayout (hy_base.of_execWithin hy1_exec (by decide))
          (hy_mod : Modifies _ _ y1.mem) hi rfl rfl rfl
      have hoff_im := tbl_offset_lt hi (Nat.lt_succ_self inst.rows)
      obtain ⟨hfit_istr, hfit_im, hfit_aim⟩ := fits_tbl_entry hLayout hi (Nat.lt_succ_self _)
      have hStoreRhs : ∃ y3, ExecWithin w (ram[
          ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
          ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.rows;
          ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
          *ProjReg.addr1 ← ProjReg.acc;
          ProjReg.idxJ ← #0 ]) y2 y3 5 ∧
          y3.regs ProjReg.idxI = i ∧ y3.regs ProjReg.idxJ = 0 ∧
          y3.mem = Function.update y.mem
            (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows))
            (encode (gramRhsSum inst i inst.cols)) := by
        wram_exec [hy2_i, hy2_base.stride, hy2_base.rows, hy2_base.wsBase, hy2_acc]
        wram_simp [hy2_i, hy2_mem, y1]
      obtain ⟨y3, hy3_exec, hy3_i, hy3_j, hy3_mem⟩ := hStoreRhs
      obtain ⟨y4, hy4_exec, hy4_base, hy4_i, hy4_mod, hy4_prev, hy4_im, hy4_row,
        hy4_piv, hy4_used⟩ :=
        exec_gramMatColLoop hw hMagA hMagC hLayout (hy2_base.of_execWithin hy3_exec (by decide))
          hi hy3_i hy3_j
          (hy3_mem.symm ▸ modifies_workspace_write hy_mod (by omega)
            (by dsimp only [workspaceLen]; omega) _)
          (fun u hu v hv => by
            have := tbl_row_lt hu hv
            rw [hy3_mem, Function.update_of_ne (by omega)]
            exact hy_tbl u hu v hv)
          (by
            rw [hy3_mem, Function.update_self, augGramTable_entry inst hi (Nat.lt_succ_self _),
              ite_eq_right (lt_irrefl _)])
          (fun u hu => by
            rw [hy3_mem, Function.update_of_ne (by omega)]
            exact hy_piv u hu)
          (fun u hu => by
            rw [hy3_mem, Function.update_of_ne (by omega)]
            exact hy_used u hu)
      have hfit_i1 : Fits w (i + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
      have hIncI : ∃ y5, ExecWithin w (ram[ ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]) y4 y5 1 ∧
          y5.regs ProjReg.idxI = i + 1 ∧ y5.mem = y4.mem := by
        wram_exec [hy4_i, hy4_base.one]
        wram_simp
      obtain ⟨y5, hy5_exec, hy5_i, hy5_mem⟩ := hIncI
      have hRowExec : ExecWithin w BareissCode.gramRowBody y y5 rowBodyBudget :=
        (execWithin_seqAppend hy1_exec
          (hy2_exec.seq (execWithin_seqAppend hy3_exec (hy4_exec.seq hy5_exec)))).mono
          (by dsimp only [rowBodyBudget]; ring_nf; omega)
      refine ⟨y5, hRowExec, ⟨hy_base.of_execWithin hRowExec (by decide),
        (hRowExec.regs_eq (by decide)).trans hy_det, hy5_mem ▸ hy4_mod, ?_,
        hy5_mem ▸ hy4_piv, hy5_mem ▸ hy4_used⟩, hy5_i⟩
      intro u hu v hv
      rw [hy5_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hy4_prev u hlt v hv
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
        · exact hy4_row v hvlt
        · exact hy4_im)
    (by change 0 ≤ inst.rows; omega)
    (⟨hbase₀.of_execWithin hInitI (by decide), (hInitI.regs_eq (by decide)).trans hdet₀,
      hmod₀, fun _ h => absurd h (Nat.not_lt_zero _), hpiv₀, hused₀⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_det, hy_mod, hy_tbl, hy_piv, hy_used⟩, -⟩ := hOuter
  refine ⟨y, (hInitI.seq hy_exec).mono ?_, hy_base, hy_det, hy_mod, hy_tbl, hy_piv, hy_used⟩
  change 1 + ((inst.rows - 0) * (rowBodyBudget + 2) + 2) ≤ _
  dsimp only [rowBodyBudget]
  rw [Nat.sub_zero]
  ring_nf
  omega

/-- Single-row step of `findPivotBody`: checks whether `idxI` is an unused nonzero pivot in `col`. -/
private theorem exec_findPivotBody {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col : ℕ} (hcol : col < inst.rows)
    {y₀ y : Data 32} (hy_base : BaseRegs inst x y) (hy_mem : y.mem = y₀.mem)
    (hy_k : y.regs ProjReg.idxK = col) (hr : y.regs ProjReg.idxI < inst.rows)
    (htbl : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + col)) =
        encode (st.table.entry r col))
    (hused : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0) :
    ∃ z, ExecWithin w BareissCode.findPivotBody y z 13 ∧
      z.mem = y.mem ∧ z.regs ProjReg.idxI = y.regs ProjReg.idxI + 1 ∧
      z.regs ProjReg.pivRow =
        if y.regs ProjReg.pivRow = inst.rows then
          if y.regs ProjReg.idxI ∉ st.pivotRows ∧
              st.table.entry (y.regs ProjReg.idxI) col ≠ 0 then
            y.regs ProjReg.idxI
          else inst.rows
        else y.regs ProjReg.pivRow := by
  have hFitWs := hLayout.2.2.2.2.1
  have hoff := tbl_offset_lt hr (Nat.lt_succ_of_lt hcol)
  have hfit_r1 : Fits w (y.regs ProjReg.idxI + 1) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_used : Fits w
      (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + y.regs ProjReg.idxI) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_rstr : Fits w (y.regs ProjReg.idxI * (inst.rows + 1)) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_rc : Fits w (y.regs ProjReg.idxI * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_arc : Fits w (x.regs ProjReg.wsBase + (y.regs ProjReg.idxI * (inst.rows + 1) + col)) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  by_cases hpiv_eq : y.regs ProjReg.pivRow = inst.rows
  · by_cases hrmem : y.regs ProjReg.idxI ∈ st.pivotRows
    · have hused1 : y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) +
          inst.rows + y.regs ProjReg.idxI) = 1 := by
        rw [hused _ hr, ite_eq_left hrmem]
      wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
        hy_base.zero, hy_base.one, hy_mem, hused1]
      wram_simp [hpiv_eq, hrmem]
      simp
    · have hused0 : y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) +
          inst.rows + y.regs ProjReg.idxI) = 0 := by
        rw [hused _ hr, ite_eq_right hrmem]
      by_cases hnz : st.table.entry (y.regs ProjReg.idxI) col = 0
      · have htbl0 : y₀.mem (x.regs ProjReg.wsBase +
            (y.regs ProjReg.idxI * (inst.rows + 1) + col)) = 0 := by
          rw [htbl _ hr, hnz]
          rfl
        wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
          hy_base.wsBase, hy_base.stride, hy_base.zero, hy_base.one, hy_k, hy_mem, hused0, htbl0]
        wram_simp [hpiv_eq, hnz]
        simp
      · have htbl_pos : 0 < y₀.mem (x.regs ProjReg.wsBase +
            (y.regs ProjReg.idxI * (inst.rows + 1) + col)) := by
          rw [htbl _ hr]
          exact zero_lt_encode_iff.mpr hnz
        wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
          hy_base.wsBase, hy_base.stride, hy_base.zero, hy_base.one, hy_k, hy_mem,
          hused0, htbl_pos]
        wram_simp [hpiv_eq, hrmem, hnz]
        simp [hnz]
  · wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.one]
    wram_simp [hpiv_eq]

/-- Scan loop inside Phase 2 (`findPivotBody`): leaves `pivRow` equal to `p` if
`findPivotRow st col = some p`, and `inst.rows` if `findPivotRow st col = none`. -/
private theorem exec_findPivotLoop {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col : ℕ} (hcol : col < inst.rows)
    (hdims : st.table.numRows = inst.rows)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (htbl : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + col)) =
        encode (st.table.entry r col))
    (hused : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0)
    (hK0 : y₀.regs ProjReg.idxK = col)
    (hPiv0 : y₀.regs ProjReg.pivRow = inst.rows)
    (hI0 : y₀.regs ProjReg.idxI = 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.findPivotBody)
        y₀ y (15 * inst.rows + 2) ∧
      BaseRegs inst x y ∧
      y.mem = y₀.mem ∧
      y.regs ProjReg.idxK = col ∧
      y.regs ProjReg.prevDet = y₀.regs ProjReg.prevDet ∧
      y.regs ProjReg.pivRow =
        match Cslib.LinearAlgebra.findPivotRow st col with
        | some p => p
        | none => inst.rows := by
  let pred (r : ℕ) : Bool := !st.pivotRows.contains r && decide (st.table.entry r col ≠ 0)
  let P (r : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.mem = y₀.mem ∧ y.regs ProjReg.idxK = col ∧
    y.regs ProjReg.prevDet = y₀.regs ProjReg.prevDet ∧
    y.regs ProjReg.pivRow = match (List.range r).find? pred with
      | some p => p
      | none => inst.rows
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxI) (limit := ProjReg.rows)
    (body := BareissCode.findPivotBody) (N := inst.rows) (T := 13) (x := y₀) P
    (fun y hy => hy.left.rows)
    (fun y ⟨hy_base, hy_mem, hy_k, hy_det, hy_piv⟩ hr => by
      obtain ⟨z, hz_exec, hz_mem, hz_i, hz_piv⟩ :=
        exec_findPivotBody hLayout hcol hy_base hy_mem hy_k hr htbl hused
      refine ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide), hz_mem.trans hy_mem,
        (hz_exec.regs_eq (by decide)).trans hy_k,
        (hz_exec.regs_eq (by decide)).trans hy_det, ?_⟩, hz_i⟩
      rw [hz_piv, List.range_succ, List.find?_append]
      cases hfind : (List.range (y.regs ProjReg.idxI)).find? pred with
      | none =>
        rw [hfind] at hy_piv
        dsimp only at hy_piv
        rw [ite_eq_left hy_piv]
        dsimp only [List.find?, pred]
        by_cases hqual : y.regs ProjReg.idxI ∉ st.pivotRows ∧
            st.table.entry (y.regs ProjReg.idxI) col ≠ 0
        · obtain ⟨h1, h2⟩ := hqual
          have hb : (!st.pivotRows.contains (y.regs ProjReg.idxI) &&
              decide (st.table.entry (y.regs ProjReg.idxI) col ≠ 0)) = true := by
            simp [h1, h2]
          rw [hb, ite_eq_left ⟨h1, h2⟩]
          rfl
        · have hb : (!st.pivotRows.contains (y.regs ProjReg.idxI) &&
              decide (st.table.entry (y.regs ProjReg.idxI) col ≠ 0)) = false := by
            simpa [not_and_or] using hqual
          rw [hb, ite_eq_right hqual]
          rfl
      | some pFound =>
        rw [hfind] at hy_piv
        dsimp only at hy_piv
        have hp_lt : pFound < inst.rows :=
          (List.mem_range.mp (List.mem_of_find?_eq_some hfind)).trans hr
        have hpiv_ne : y.regs ProjReg.pivRow ≠ inst.rows := by omega
        rw [ite_eq_right hpiv_ne]
        exact hy_piv)
    (by omega)
    (hI0.symm ▸ ⟨hbase₀, rfl, hK0, rfl, hPiv0⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mem, hy_k, hy_det, hy_piv⟩, -⟩ := hLoop
  refine ⟨y, hy_exec.mono (by rw [hI0]; omega), hy_base, hy_mem, hy_k, hy_det, ?_⟩
  unfold Cslib.LinearAlgebra.findPivotRow
  rw [hdims]
  exact hy_piv

/-- Single-cell Sylvester–Bareiss update (`bareissCellBody`): computes
`(T[p, col] * T[i, j] - T[i, col] * T[p, j]) / prevDet` and writes it to `T[i, j]`. -/
private theorem exec_bareissCellBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p i j : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows) (hj : j < inst.rows + 1)
    {y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_pr : y.regs ProjReg.pivRow = p) (hy_pv : y.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hy_ric : y.regs ProjReg.rowIC = encode (st.table.entry i col))
    (hy_det : y.regs ProjReg.prevDet = encode st.pivotDet)
    (hy_i : y.regs ProjReg.idxI = i) (hy_j : y.regs ProjReg.idxJ = j)
    (hReadIJ : y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
      encode (st.table.entry i j))
    (hReadPJ : y.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
      encode (st.table.entry p j)) :
    ∃ z, ExecWithin w BareissCode.bareissCellBody y z 85 ∧
      z.regs ProjReg.idxJ = j + 1 ∧
      z.mem = Function.update y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j))
        (encode ((st.table.entry p col * st.table.entry i j -
          st.table.entry i col * st.table.entry p j) / st.pivotDet)) := by
  have hw_eq : (w - 2) + 2 = w := by
    have := (bareissGramWidth_ge_32 (inst.rows + inst.cols) L).trans hw
    omega
  have hEnv := arithEnvelope_fits hw
  obtain ⟨htbl_bd, hdet_bd⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hFitWs := hLayout.2.2.2.2.1
  set M := minorBound inst.rows (inst.rows + inst.cols) L
  have hM_le_env := minorBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  have hM2_le_env := minorBound_mul_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  obtain ⟨hfit_istr, hfit_ij, hfit_aij⟩ := fits_tbl_entry hLayout hi hj
  obtain ⟨hfit_pstr, hfit_pj, hfit_apj⟩ := fits_tbl_entry hLayout hp hj
  have hfit_j1 : Fits w (j + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hprod1_le : (st.table.entry p col * st.table.entry i j).natAbs ≤ M * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (htbl_bd p hp col (Nat.lt_succ_of_lt hcol)) (htbl_bd i hi j hj)
  have hprod2_le : (st.table.entry i col * st.table.entry p j).natAbs ≤ M * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (htbl_bd i hi col (Nat.lt_succ_of_lt hcol)) (htbl_bd p hp j hj)
  have hfPV := hEnv.of_natAbs_le ((htbl_bd p hp col (Nat.lt_succ_of_lt hcol)).trans hM_le_env)
  have hfIJ := hEnv.of_natAbs_le ((htbl_bd i hi j hj).trans hM_le_env)
  have hfRIC := hEnv.of_natAbs_le ((htbl_bd i hi col (Nat.lt_succ_of_lt hcol)).trans hM_le_env)
  have hfPJ := hEnv.of_natAbs_le ((htbl_bd p hp j hj).trans hM_le_env)
  have hfDet := hEnv.of_natAbs_le (hdet_bd.trans hM_le_env)
  have hfProd1 := hEnv.of_natAbs_le (hprod1_le.trans hM2_le_env)
  have hfProd2 := hEnv.of_natAbs_le (hprod2_le.trans hM2_le_env)
  have hfDiff : Cslib.GenericRAM.Signed.Fits (w - 2)
      (st.table.entry p col * st.table.entry i j - st.table.entry i col * st.table.entry p j) := by
    refine hEnv.of_natAbs_le ((Int.natAbs_sub_le _ _).trans ?_)
    dsimp only [arithEnvelope]
    rw [sq]
    linarith
  rw [← hw_eq]
  unfold BareissCode.bareissCellBody
  refine WP.exists_execWithin ?_
  wram_exec [hy_pv, hy_i, hy_j, hy_base.stride, hy_base.wsBase, hw_eq, hReadIJ]
  wram_call (Signed.exec_multiply (r := 23) hfPV hfIJ hfProd1 _) with
    z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
  have hz₁_ric : z₁.regs ProjReg.rowIC = encode (st.table.entry i col) :=
    (hz₁_regs ProjReg.rowIC (Or.inr (by decide))).trans (by wram_simp [hy_ric])
  have hz₁_pr : z₁.regs ProjReg.pivRow = p :=
    (hz₁_regs ProjReg.pivRow (Or.inr (by decide))).trans (by wram_simp [hy_pr])
  have hz₁_str : z₁.regs ProjReg.stride = inst.rows + 1 :=
    (hz₁_regs ProjReg.stride (Or.inr (by decide))).trans (by wram_simp [hy_base.stride])
  have hz₁_j : z₁.regs ProjReg.idxJ = j :=
    (hz₁_regs ProjReg.idxJ (Or.inr (by decide))).trans (by wram_simp [hy_j])
  have hz₁_ws : z₁.regs ProjReg.wsBase = x.regs ProjReg.wsBase :=
    (hz₁_regs ProjReg.wsBase (Or.inr (by decide))).trans (by wram_simp [hy_base.wsBase])
  wram_exec [hz₁_res, hz₁_ric, hz₁_pr, hz₁_str, hz₁_j, hz₁_ws, hw_eq, hz₁_mem, hReadPJ]
  wram_call (Signed.exec_multiply (r := 23) hfRIC hfPJ hfProd2 _) with
    z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
  have hz₂_acc : z₂.regs ProjReg.acc = encode (st.table.entry p col * st.table.entry i j) :=
    (hz₂_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [GenericRAM.Signed.Arithmetic.eval])
  wram_exec [hz₂_acc, hz₂_res]
  wram_call (Signed.exec_subtract (r := 23) hfProd1 hfProd2 _) with
    z₃ ⟨hz₃_res, hz₃_mem, hz₃_regs⟩
  have hz₃_det : z₃.regs ProjReg.prevDet = encode st.pivotDet :=
    (hz₃_regs ProjReg.prevDet (Or.inr (by decide))).trans
      (by wram_simp [hz₂_regs ProjReg.prevDet (Or.inr (by decide)),
        hz₁_regs ProjReg.prevDet (Or.inr (by decide)), hy_det])
  wram_exec [hz₃_res, hz₃_det]
  wram_call (Signed.exec_divide (r := 23) hfDiff hfDet _) with
    z₄ ⟨hz₄_res, hz₄_mem, hz₄_regs⟩
  have hkeep : ∀ r : Fin 32, r.val < 23 →
      r ≠ ProjReg.acc → r ≠ ProjReg.tmp1 → r ≠ ProjReg.addr1 →
      z₄.regs r = y.regs r := fun r hr h1 h2 h3 => by
    rw [hz₄_regs r (Or.inr hr)]
    wram_simp [hz₃_regs r (Or.inr hr), hz₂_regs r (Or.inr hr), hz₁_regs r (Or.inr hr), h1, h2, h3]
  have hz₄_i : z₄.regs ProjReg.idxI = i :=
    (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hy_i
  have hz₄_j : z₄.regs ProjReg.idxJ = j :=
    (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hy_j
  have hz₄_str : z₄.regs ProjReg.stride = inst.rows + 1 :=
    (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hy_base.stride
  have hz₄_ws : z₄.regs ProjReg.wsBase = x.regs ProjReg.wsBase :=
    (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hy_base.wsBase
  have hz₄_one : z₄.regs ProjReg.one = 1 :=
    (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans hy_base.one
  wram_exec [hz₄_res, hz₄_i, hz₄_j, hz₄_str, hz₄_ws, hz₄_one, hw_eq]
  wram_simp [GenericRAM.Signed.Arithmetic.eval, hz₄_mem, hz₃_mem, hz₂_mem, hz₁_mem]

/-- Inner column loop inside Phase 2 (`bareissCellBody`): updates row `i ≠ p` across all
`j < inst.rows + 1` via exact fraction-free Sylvester–Bareiss division. -/
private theorem exec_bareissCellLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p i : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows) (hip : i ≠ p)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hRowP : ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
        encode (st.table.entry p j))
    (hRowI : ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode (st.table.entry i j))
    (hPivRow : y₀.regs ProjReg.pivRow = p)
    (hPivVal : y₀.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hRowIC : y₀.regs ProjReg.rowIC = encode (st.table.entry i col))
    (hPrevDet : y₀.regs ProjReg.prevDet = encode st.pivotDet)
    (hK : y₀.regs ProjReg.idxK = col)
    (hI : y₀.regs ProjReg.idxI = i)
    (hJ : y₀.regs ProjReg.idxJ = 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxJ ProjReg.stride) BareissCode.bareissCellBody)
        y₀ y (87 * (inst.rows + 1) + 2) ∧
      BaseRegs inst x y ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      y.regs ProjReg.pivRow = p ∧
      y.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
      y.regs ProjReg.prevDet = encode st.pivotDet ∧
      y.regs ProjReg.idxK = col ∧
      y.regs ProjReg.idxI = i ∧
      (∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode ((st.table.entry p col * st.table.entry i j -
            st.table.entry i col * st.table.entry p j) / st.pivotDet)) ∧
      (∀ a, ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤ a ∧
          a < x.regs ProjReg.wsBase + i * (inst.rows + 1) + (inst.rows + 1)) →
        y.mem a = y₀.mem a) := by
  let newVal (j : ℕ) : ℤ :=
    (st.table.entry p col * st.table.entry i j -
      st.table.entry i col * st.table.entry p j) / st.pivotDet
  let P (q : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    y.regs ProjReg.pivRow = p ∧
    y.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
    y.regs ProjReg.rowIC = encode (st.table.entry i col) ∧
    y.regs ProjReg.prevDet = encode st.pivotDet ∧
    y.regs ProjReg.idxK = col ∧
    y.regs ProjReg.idxI = i ∧
    (∀ j < q, y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (newVal j)) ∧
    (∀ a, ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤ a ∧
        a < x.regs ProjReg.wsBase + i * (inst.rows + 1) + q) →
      y.mem a = y₀.mem a)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxJ) (limit := ProjReg.stride)
    (body := BareissCode.bareissCellBody) (N := inst.rows + 1) (T := 85) (x := y₀) P
    (fun y hy => hy.left.stride)
    (fun y ⟨hy_base, hy_mod, hy_pr, hy_pv, hy_ric, hy_det, hy_k, hy_i, hy_done, hy_frame⟩ hj => by
      set j := y.regs ProjReg.idxJ
      have hoff_i := tbl_offset_lt hi hj
      have hReadIJ : y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode (st.table.entry i j) := by
        rw [hy_frame _ (by omega), hRowI j hj]
      have hReadPJ : y.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
          encode (st.table.entry p j) := by
        have hdisj_ip : ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤
            x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j) ∧
            x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j) <
              x.regs ProjReg.wsBase + i * (inst.rows + 1) + j) := by
          rcases lt_or_gt_of_ne hip with hlt_ip | hgt_ip
          · have := tbl_row_lt hlt_ip hj
            omega
          · have := tbl_row_lt hgt_ip hj
            omega
        rw [hy_frame _ hdisj_ip, hRowP j hj]
      obtain ⟨z, hz_exec, hz_j, hz_mem⟩ :=
        exec_bareissCellBody hw hMagA hMagC hLayout hinv hcol hp hi hj hy_base hy_pr hy_pv
          hy_ric hy_det hy_i rfl hReadIJ hReadPJ
      have hz_addr_eq : x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j) =
          (x.regs ProjReg.wsBase + i * (inst.rows + 1)) + j := by ring
      obtain ⟨hdone', hframe'⟩ := prefix_write_step
        (d := x.regs ProjReg.wsBase + i * (inst.rows + 1)) (j := j)
        (e := fun v => encode (newVal v))
        (fun v hv => by simpa only [Nat.add_assoc] using hy_done v hv)
        hy_frame (by simpa only [hz_addr_eq] using hz_mem)
      refine ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide), ?_,
        (hz_exec.regs_eq (by decide)).trans hy_pr,
        (hz_exec.regs_eq (by decide)).trans hy_pv,
        (hz_exec.regs_eq (by decide)).trans hy_ric,
        (hz_exec.regs_eq (by decide)).trans hy_det,
        (hz_exec.regs_eq (by decide)).trans hy_k,
        (hz_exec.regs_eq (by decide)).trans hy_i,
        fun v hv => by simpa only [Nat.add_assoc] using hdone' v hv,
        hframe'⟩, hz_j⟩
      rw [hz_mem]
      exact modifies_workspace_write hy_mod (by omega) (by dsimp only [workspaceLen]; omega) _)
    (by omega)
    (hJ.symm ▸ ⟨hbase₀, hmod₀, hPivRow, hPivVal, hRowIC, hPrevDet, hK, hI,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mod, hy_pr, hy_pv, -, hy_det, hy_k, hy_i, hy_done,
    hy_frame⟩, -⟩ := hLoop
  exact ⟨y, hy_exec.mono (by rw [hJ]; omega), hy_base, hy_mod, hy_pr, hy_pv, hy_det,
    hy_k, hy_i, hy_done, hy_frame⟩

/-- Single-row step of `bareissRowBody`: leaves pivot row `p` untouched and updates every other row
via `exec_bareissCellLoop`. -/
private theorem exec_bareissRowBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    {y₃ z : Data 32} (hz_base : BaseRegs inst x z)
    (hz_mod : Modifies (workspaceFootprint inst x) x.mem z.mem)
    (hz_pr : z.regs ProjReg.pivRow = p)
    (hz_pv : z.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hz_det : z.regs ProjReg.prevDet = encode st.pivotDet)
    (hz_k : z.regs ProjReg.idxK = col)
    (hi : z.regs ProjReg.idxI < inst.rows)
    (hz_done : ∀ u < z.regs ProjReg.idxI, ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
        encode ((Cslib.LinearAlgebra.bareissStep st col).table.entry u j))
    (hz_todo : ∀ u, z.regs ProjReg.idxI ≤ u → u < inst.rows → ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
        encode (st.table.entry u j))
    (hz_high : ∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) →
      z.mem a = y₃.mem a) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ z', ExecWithin w BareissCode.bareissRowBody z z' (87 * (inst.rows + 1) + 10) ∧
      BaseRegs inst x z' ∧
      Modifies (workspaceFootprint inst x) x.mem z'.mem ∧
      z'.regs ProjReg.pivRow = p ∧
      z'.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
      z'.regs ProjReg.prevDet = encode st.pivotDet ∧
      z'.regs ProjReg.idxK = col ∧
      (∀ u < z.regs ProjReg.idxI + 1, ∀ j < inst.rows + 1,
        z'.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
          encode (st'.table.entry u j)) ∧
      (∀ u, z.regs ProjReg.idxI + 1 ≤ u → u < inst.rows → ∀ j < inst.rows + 1,
        z'.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
          encode (st.table.entry u j)) ∧
      (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → z'.mem a = y₃.mem a) ∧
      z'.regs ProjReg.idxI = z.regs ProjReg.idxI + 1 := by
  intro st'
  have hFitWs := hLayout.2.2.2.2.1
  set i := z.regs ProjReg.idxI
  have hst'_entry : ∀ r < inst.rows, ∀ j < inst.rows + 1,
      st'.table.entry r j =
        if r = p then st.table.entry p j
        else (st.table.entry p col * st.table.entry r j -
          st.table.entry r col * st.table.entry p j) / st.pivotDet := fun r hr j hj => by
    dsimp only [st', Cslib.LinearAlgebra.bareissStep]
    rw [hfind, hinv.dims.left, hinv.dims.right, Cslib.RowTable.entry_tabulate_of_lt _ hr hj]
  have hfit_i1 : Fits w (i + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  by_cases hip : i = p
  · have hSmall : ∃ z', ExecWithin w BareissCode.bareissRowBody z z' 4 ∧
        z'.regs ProjReg.pivRow = p ∧ z'.regs ProjReg.idxI = i + 1 ∧ z'.mem = z.mem := by
      wram_exec [BareissCode.bareissRowBody, hz_pr, hip, hz_base.one]
      wram_simp [hz_pr, hip]
    obtain ⟨z', hz', hz'_pr, hz'_i, hz'_mem⟩ := hSmall
    have hz'_exec := hz'.mono (by omega : 4 ≤ 87 * (inst.rows + 1) + 10)
    refine ⟨z', hz'_exec, hz_base.of_execWithin hz'_exec (by decide), hz'_mem ▸ hz_mod, hz'_pr,
      (hz'_exec.regs_eq (by decide)).trans hz_pv, (hz'_exec.regs_eq (by decide)).trans hz_det,
      (hz'_exec.regs_eq (by decide)).trans hz_k, ?_, ?_,
      fun a ha => (congrFun hz'_mem a).trans (hz_high a ha), hz'_i⟩
    · intro u hu j hj
      rw [hz'_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hz_done u hlt j hj
      · rw [hst'_entry i hi j hj, ite_eq_left hip, hip]
        exact hz_todo p (hip ▸ le_rfl) hp j hj
    · intro u hu1 hu2 j hj
      rw [hz'_mem]
      exact hz_todo u (by omega) hu2 j hj
  · have hNotEq : ¬Cond.Holds (.eq ProjReg.idxI ProjReg.pivRow) z := by
      simp [Cond.holds_eq, hz_pr, hip]
    obtain ⟨hfit_istr, hfit_icol, hfit_aicol⟩ := fits_tbl_entry hLayout hi (Nat.lt_succ_of_lt hcol)
    have hReadIC : z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + col)) =
        encode (st.table.entry i col) := hz_todo i le_rfl hi col (Nat.lt_succ_of_lt hcol)
    have hLoadIC : ∃ z1, ExecWithin w (ram[
        ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
        ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
        ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
        ProjReg.rowIC ← *ProjReg.addr1;
        ProjReg.idxJ ← #0 ]) z z1 5 ∧
        z1.regs ProjReg.rowIC = encode (st.table.entry i col) ∧
        z1.regs ProjReg.idxJ = 0 ∧ z1.mem = z.mem := by
      wram_exec [hz_base.stride, hz_k, hz_base.wsBase, hReadIC]
      wram_simp
    obtain ⟨z1, hz1_exec, hz1_ric, hz1_j, hz1_mem⟩ := hLoadIC
    have hz1_rowP : ∀ j < inst.rows + 1,
        z1.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
          encode (st.table.entry p j) := fun j hj => by
      rw [hz1_mem]
      rcases lt_or_gt_of_ne hip with hgt | hlt
      · exact hz_todo p hgt.le hp j hj
      · rw [hz_done p hlt j hj, hst'_entry p hp j hj, ite_eq_left rfl]
    obtain ⟨z2, hz2_exec, hz2_base, hz2_mod, hz2_pr, hz2_pv, hz2_det, hz2_k,
      hz2_i, hz2_row, hz2_frame⟩ :=
      exec_bareissCellLoop hw hMagA hMagC hLayout hinv hcol hp hi hip
        (hz_base.of_execWithin hz1_exec (by decide)) (hz1_mem ▸ hz_mod) hz1_rowP
        (fun j hj => hz1_mem.symm ▸ hz_todo i le_rfl hi j hj)
        ((hz1_exec.regs_eq (by decide)).trans hz_pr) ((hz1_exec.regs_eq (by decide)).trans hz_pv)
        hz1_ric ((hz1_exec.regs_eq (by decide)).trans hz_det)
        ((hz1_exec.regs_eq (by decide)).trans hz_k) (hz1_exec.regs_eq (by decide)) hz1_j
    have hIncI : ∃ z3, ExecWithin w (ram[ ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]) z2 z3 1 ∧
        z3.regs ProjReg.idxI = i + 1 ∧ z3.mem = z2.mem := by
      wram_exec [hz2_i, hz2_base.one]
      wram_simp
    obtain ⟨z3, hz3_exec, hz3_i, hz3_mem⟩ := hIncI
    have hRowExec : ExecWithin w BareissCode.bareissRowBody z z3 (87 * (inst.rows + 1) + 10) :=
      ((ExecWithin.branch_neg hNotEq (execWithin_seqAppend hz1_exec hz2_exec)).seq
        hz3_exec).mono (by omega)
    refine ⟨z3, hRowExec, hz_base.of_execWithin hRowExec (by decide), hz3_mem ▸ hz2_mod,
      (hz3_exec.regs_eq (by decide)).trans hz2_pr, (hz3_exec.regs_eq (by decide)).trans hz2_pv,
      (hz3_exec.regs_eq (by decide)).trans hz2_det, (hz3_exec.regs_eq (by decide)).trans hz2_k,
      ?_, ?_, ?_, hz3_i⟩
    · intro u hu j hj
      rw [hz3_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · have := tbl_row_lt hlt hj
        rw [hz2_frame _ (by omega), hz1_mem]
        exact hz_done u hlt j hj
      · rw [hz2_row j hj, hst'_entry i hi j hj, ite_eq_right hip]
    · intro u hu1 hu2 j hj
      have : (i + 1) * (inst.rows + 1) ≤ u * (inst.rows + 1) := Nat.mul_le_mul_right _ hu1
      rw [Nat.succ_mul] at this
      rw [hz3_mem, hz2_frame _ (by omega), hz1_mem]
      exact hz_todo u (by omega) hu2 j hj
    · intro a ha
      have : (i + 1) * (inst.rows + 1) ≤ inst.rows * (inst.rows + 1) := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      rw [hz3_mem, hz2_frame a (by omega), hz1_mem]
      exact hz_high a ha

/-- Row loop over `bareissRowBody`: applies one fraction-free Bareiss pivot step to all rows. -/
private theorem exec_bareissRowLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    {y₃ : Data 32} (hy₃_base : BaseRegs inst x y₃)
    (hy₃_mod : Modifies (workspaceFootprint inst x) x.mem y₃.mem)
    (hy₃_pr : y₃.regs ProjReg.pivRow = p)
    (hy₃_pv : y₃.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hy₃_det : y₃.regs ProjReg.prevDet = encode st.pivotDet)
    (hy₃_k : y₃.regs ProjReg.idxK = col) (hy₃_i : y₃.regs ProjReg.idxI = 0)
    (hy₃_tbl : ∀ u < inst.rows, ∀ j < inst.rows + 1,
      y₃.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st.table.entry u j)) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ y₄, ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.bareissRowBody)
        y₃ y₄ (inst.rows * (87 * (inst.rows + 1) + 12) + 2) ∧
      BaseRegs inst x y₄ ∧ Modifies (workspaceFootprint inst x) x.mem y₄.mem ∧
      y₄.regs ProjReg.pivVal = encode (st.table.entry p col) ∧ y₄.regs ProjReg.idxK = col ∧
      (∀ u < inst.rows, ∀ j < inst.rows + 1,
        y₄.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st'.table.entry u j)) ∧
      (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → y₄.mem a = y₃.mem a) := by
  intro st'
  let PRow (rowLim : ℕ) (z : Data 32) : Prop :=
    BaseRegs inst x z ∧ Modifies (workspaceFootprint inst x) x.mem z.mem ∧
    z.regs ProjReg.pivRow = p ∧ z.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
    z.regs ProjReg.prevDet = encode st.pivotDet ∧ z.regs ProjReg.idxK = col ∧
    (∀ u < rowLim, ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st'.table.entry u j)) ∧
    (∀ u, rowLim ≤ u → u < inst.rows → ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st.table.entry u j)) ∧
    (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → z.mem a = y₃.mem a)
  have hRowLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxI)
    (limit := ProjReg.rows) (body := BareissCode.bareissRowBody)
    (N := inst.rows) (T := 87 * (inst.rows + 1) + 10) (x := y₃) PRow (fun z hz => hz.left.rows)
    (fun z ⟨hz_base, hz_mod, hz_pr, hz_pv, hz_det, hz_k, hz_done, hz_todo, hz_high⟩ hi => by
      obtain ⟨z', hz'_exec, h1, h2, h3, h4, h5, h6, h7, h8, h9, hi'⟩ :=
        exec_bareissRowBody hw hMagA hMagC hLayout hinv hcol hp hfind hz_base hz_mod hz_pr hz_pv
          hz_det hz_k hi hz_done hz_todo hz_high
      exact ⟨z', hz'_exec, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hi'⟩)
    (by omega)
    (hy₃_i.symm ▸ ⟨hy₃_base, hy₃_mod, hy₃_pr, hy₃_pv, hy₃_det, hy₃_k,
      fun _ h => absurd h (Nat.not_lt_zero _), fun u _ hu j hj => hy₃_tbl u hu j hj,
      fun _ _ => rfl⟩)
  obtain ⟨y₄, hy₄_exec, ⟨hy₄_base, hy₄_mod, -, hy₄_pv, -, hy₄_k, hy₄_done, -, hy₄_high⟩, -⟩ :=
    hRowLoop
  exact ⟨y₄, hy₄_exec.mono (by rw [hy₃_i]; omega), hy₄_base, hy₄_mod, hy₄_pv, hy₄_k,
    hy₄_done, hy₄_high⟩

/-- Column-step helper when `findPivotRow st col = none`. -/
private theorem exec_bareissColBody_none {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = none)
    {y y2 : Data 32} (hy_base : BaseRegs inst x y)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_tbl : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st.table.entry i j))
    (hy_used : ∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0)
    (hy_piv : ∀ c < col,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        pivOfCol st inst.rows c)
    (hy2_exec : ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.findPivotBody)
      ((y.set ProjReg.pivRow inst.rows).set ProjReg.idxI 0) y2 (15 * inst.rows + 2))
    (hy2_base : BaseRegs inst x y2) (hy2_mem : y2.mem = y.mem)
    (hy2_k : y2.regs ProjReg.idxK = col) (hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet)
    (hy2_piv : y2.regs ProjReg.pivRow = inst.rows) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ y4, ExecWithin w BareissCode.bareissColBody y y4
        (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) ∧
      BaseRegs inst x y4 ∧
      y4.regs ProjReg.prevDet = encode st'.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y4.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y4.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st'.table.entry i j)) ∧
      (∀ r < inst.rows,
        y4.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
          if r ∈ st'.pivotRows then 1 else 0) ∧
      (∀ c < col + 1,
        y4.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
          pivOfCol st' inst.rows c) ∧
      y4.regs ProjReg.idxK = col + 1 := by
  intro st'
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hfit_col1 : Fits w (col + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_pivc : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hNotLt : ¬Cond.Holds (.lt ProjReg.pivRow ProjReg.rows) y2 := by
    simp [Cond.holds_lt, hy2_piv, hy2_base.rows]
  have hElse : ∃ y3, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
      *ProjReg.addr1 ← ProjReg.rows ]) y2 y3 2 ∧
      y3.regs ProjReg.idxK = col ∧
      y3.mem = Function.update y.mem
        (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) inst.rows := by
    wram_exec [hy2_base.pivColBase, hy2_k, hy2_base.rows]
    wram_simp [hy2_k, hy2_mem]
  obtain ⟨y3, hy3_exec, hy3_k, hy3_mem⟩ := hElse
  obtain ⟨y4, hy4_exec, hy4_k, hy4_mem⟩ :=
    exec_inc_idxK_one hy3_k (hy2_base.of_execWithin hy3_exec (by decide)).one hfit_col1
  have hColExec : ExecWithin w BareissCode.bareissColBody y y4
      (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) :=
    ((hy_base.rows ▸ Exec.copy (B := .standard)).within.seq
      ((Exec.const (B := .standard) hFit0).within.seq
        (hy2_exec.seq ((ExecWithin.branch_neg hNotLt hy3_exec).seq hy4_exec)))).mono (by omega)
  have hst_eq : st' = st := by simp [st', Cslib.LinearAlgebra.bareissStep, hfind]
  refine ⟨y4, hColExec, hy_base.of_execWithin hColExec (by decide), ?_, ?_, ?_, ?_, ?_, hy4_k⟩
  · rw [hst_eq]
    exact (hy4_exec.regs_eq (by decide)).trans ((hy3_exec.regs_eq (by decide)).trans hy2_det')
  · rw [hy4_mem, hy3_mem]
    exact modifies_workspace_write hy_mod (by omega) (by dsimp only [workspaceLen]; omega) _
  · intro i hi j hj
    have hoff := tbl_offset_lt hi hj
    rw [hst_eq, hy4_mem, hy3_mem, Function.update_of_ne (by omega)]
    exact hy_tbl i hi j hj
  · intro r hr
    rw [hst_eq, hy4_mem, hy3_mem, Function.update_of_ne (by omega)]
    exact hy_used r hr
  · intro c hc
    rw [hst_eq, hy4_mem, hy3_mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hy_piv c hlt
    · rw [Function.update_self]
      dsimp only [pivOfCol]
      have hnot_in : col ∉ st.pivotCols := fun hmem => Nat.lt_irrefl col (hinv.col_lt col hmem)
      rw [List.find?_eq_none.mpr fun ⟨_, q⟩ hq => by
        simpa using fun h : q = col => hnot_in (h ▸ (List.of_mem_zip hq).right)]

/-- Column-step helper when `findPivotRow st col = some p`. -/
private theorem exec_bareissColBody_some {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    {y y2 : Data 32} (hy_base : BaseRegs inst x y)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_tbl : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st.table.entry i j))
    (hy_used : ∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0)
    (hy_piv : ∀ c < col,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        pivOfCol st inst.rows c)
    (hy2_exec : ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.findPivotBody)
      ((y.set ProjReg.pivRow inst.rows).set ProjReg.idxI 0) y2 (15 * inst.rows + 2))
    (hy2_base : BaseRegs inst x y2) (hy2_mem : y2.mem = y.mem)
    (hy2_k : y2.regs ProjReg.idxK = col) (hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet)
    (hy2_piv : y2.regs ProjReg.pivRow = p) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ y6, ExecWithin w BareissCode.bareissColBody y y6
        (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) ∧
      BaseRegs inst x y6 ∧
      y6.regs ProjReg.prevDet = encode st'.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y6.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y6.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st'.table.entry i j)) ∧
      (∀ r < inst.rows,
        y6.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
          if r ∈ st'.pivotRows then 1 else 0) ∧
      (∀ c < col + 1,
        y6.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
          pivOfCol st' inst.rows c) ∧
      y6.regs ProjReg.idxK = col + 1 := by
  intro st'
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hp : p < inst.rows := hinv.dims.left ▸ List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hLt : Cond.Holds (.lt ProjReg.pivRow ProjReg.rows) y2 := by
    simp [Cond.holds_lt, hy2_piv, hy2_base.rows, hp]
  have hfit_col1 : Fits w (col + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_pivc : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_usedp : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + p) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  obtain ⟨hfit_pstr, hfit_pcol, hfit_apcol⟩ := fits_tbl_entry hLayout hp (Nat.lt_succ_of_lt hcol)
  have hHead : ∃ y3, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
      *ProjReg.addr1 ← ProjReg.pivRow;
      ProjReg.addr2 ← ProjReg.rowUsedBase + ProjReg.pivRow;
      *ProjReg.addr2 ← ProjReg.one;
      ProjReg.tmp1 ← ProjReg.pivRow * ProjReg.stride;
      ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
      ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
      ProjReg.pivVal ← *ProjReg.addr1;
      ProjReg.idxI ← #0 ]) y2 y3 9 ∧
      y3.regs ProjReg.pivRow = p ∧ y3.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
      y3.regs ProjReg.prevDet = encode st.pivotDet ∧ y3.regs ProjReg.idxK = col ∧
      y3.regs ProjReg.idxI = 0 ∧
      y3.mem = Function.update
        (Function.update y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) p)
        (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + p) 1 := by
    wram_exec [hy2_base.pivColBase, hy2_base.rowUsedBase, hy2_base.wsBase,
      hy2_base.stride, hy2_base.one, hy2_piv, hy2_k, hy2_mem]
    wram_simp [hy2_piv, hy2_det', hy2_k, hy2_mem, hy_tbl p hp col (Nat.lt_succ_of_lt hcol)]
  obtain ⟨y3, hy3_exec, hy3_pr, hy3_pv, hy3_det, hy3_k, hy3_i, hy3_mem⟩ := hHead
  have hy3_mod : Modifies (workspaceFootprint inst x) x.mem y3.mem := by
    rw [hy3_mem]
    exact modifies_workspace_write
      (modifies_workspace_write hy_mod (by omega) (by dsimp only [workspaceLen]; omega) _)
      (by omega) (by dsimp only [workspaceLen]; omega) _
  obtain ⟨y4, hy4_exec, hy4_base, hy4_mod, hy4_pv, hy4_k, hy4_done, hy4_high⟩ :=
    exec_bareissRowLoop hw hMagA hMagC hLayout hinv hcol hp hfind
      (hy2_base.of_execWithin hy3_exec (by decide)) hy3_mod hy3_pr hy3_pv hy3_det hy3_k hy3_i
      fun u hu j hj => by
        have hoff := tbl_offset_lt hu hj
        rw [hy3_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hy_tbl u hu j hj
  have hSetDet : ExecWithin (B := .standard) w (ram[ ProjReg.prevDet ← ProjReg.pivVal ])
      y4 (y4.set ProjReg.prevDet (y4.regs ProjReg.pivVal)) 1 := (Exec.copy (B := .standard)).within
  set y5 := y4.set ProjReg.prevDet (y4.regs ProjReg.pivVal)
  obtain ⟨y6, hy6_exec, hy6_k, hy6_mem⟩ :=
    exec_inc_idxK_one ((hSetDet.regs_eq (by decide)).trans hy4_k)
      (hy4_base.of_execWithin hSetDet (by decide)).one hfit_col1
  have hColExec : ExecWithin w BareissCode.bareissColBody y y6
      (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) := by
    refine ((hy_base.rows ▸ Exec.copy (B := .standard)).within.seq
      ((Exec.const (B := .standard) hFit0).within.seq
        (hy2_exec.seq ((ExecWithin.branch_pos hLt
          (execWithin_seqAppend hy3_exec (hy4_exec.seq hSetDet))).seq hy6_exec)))).mono ?_
    ring_nf
    omega
  have hst'_step : st'.pivotDet = st.table.entry p col ∧
      st'.pivotRows = st.pivotRows ++ [p] ∧ st'.pivotCols = st.pivotCols ++ [col] := by
    simp [st', Cslib.LinearAlgebra.bareissStep, hfind]
  refine ⟨y6, hColExec, hy_base.of_execWithin hColExec (by decide), ?_, hy6_mem ▸ hy4_mod,
    fun u hu j hj => hy6_mem ▸ hy4_done u hu j hj, ?_, ?_, hy6_k⟩
  · rw [hst'_step.1]
    exact (hy6_exec.regs_eq (by decide)).trans (by simp [y5, hy4_pv])
  · intro r hr
    rw [hst'_step.2.1, hy6_mem, show y5.mem = y4.mem from rfl, hy4_high _ (by omega), hy3_mem]
    by_cases hrp : r = p
    · subst hrp
      simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy_used r hr]
      simp [hrp]
  · intro c hc
    rw [hy6_mem, show y5.mem = y4.mem from rfl, hy4_high _ (by omega), hy3_mem,
      Function.update_of_ne (by omega)]
    dsimp only [pivOfCol]
    rw [hst'_step.2.1, hst'_step.2.2, List.zip_append hinv.len_eq, List.zip_cons_cons,
      List.zip_nil_right, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · rw [Function.update_of_ne (by omega), hy_piv c hlt]
      dsimp only [pivOfCol]
      cases (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == c) with
      | none =>
        have hne : (col == c) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hlt)
        simp [hne]
      | some _ => rfl
    · rw [Function.update_self]
      have hnot_in : col ∉ st.pivotCols := fun hmem => Nat.lt_irrefl col (hinv.col_lt col hmem)
      have hnone : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) = none :=
        List.find?_eq_none.mpr fun ⟨_, q⟩ hq => by
          simpa using fun h : q = col => hnot_in (h ▸ (List.of_mem_zip hq).right)
      rw [hnone]
      simp

/-- Phase 2: Complete fraction-free Bareiss–Jordan elimination across columns `0 .. rows - 1`. -/
private theorem exec_bareissElimCode {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs ProjReg.prevDet = encode 1)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((augGramTable inst).entry i j))
    (hused₀ : ∀ i < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) :
    let stFinal := gramBareissFinal inst
    ∃ y, ExecWithin w BareissCode.bareissElimCode y₀ y
        (87 * inst.rows ^ 3 + 114 * inst.rows ^ 2 + 20 * inst.rows + 3) ∧
      BaseRegs inst x y ∧
      y.regs ProjReg.prevDet = encode stFinal.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode (stFinal.table.entry i j)) ∧
      (∀ col < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
          pivOfCol stFinal inst.rows col) := by
  intro stFinal
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hInitK := execWithin_zero_reg w ProjReg.idxK y₀
  set s₀ := y₀.set ProjReg.idxK 0
  let stAt (col : ℕ) : Cslib.LinearAlgebra.BareissState :=
    (List.range col).foldl Cslib.LinearAlgebra.bareissStep
      (Cslib.LinearAlgebra.bareissInit (augGramTable inst))
  let PCol (col : ℕ) (y : Data 32) : Prop :=
    col ≤ inst.rows ∧ BaseRegs inst x y ∧
    y.regs ProjReg.prevDet = encode (stAt col).pivotDet ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((stAt col).table.entry i j)) ∧
    (∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ (stAt col).pivotRows then 1 else 0) ∧
    (∀ c < col,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        pivOfCol (stAt col) inst.rows c)
  let colBudget := 87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18
  have hOuter := ExecWithin.loop_count (w := w) (index := ProjReg.idxK) (limit := ProjReg.rows)
    (body := BareissCode.bareissColBody) (N := inst.rows) (T := colBudget) (x := s₀) PCol
    (fun y hy => hy.right.left.rows)
    (fun y ⟨_, hy_base, hy_det, hy_mod, hy_tbl, hy_used, hy_piv⟩ hcol => by
      set col := y.regs ProjReg.idxK
      set st := stAt col
      have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
        (colLimit := col) (hcol.le.trans (Nat.le_succ _))
      have hst_succ : stAt (col + 1) = Cslib.LinearAlgebra.bareissStep st col := by
        simp [stAt, st, List.range_succ]
      let y1 := (y.set ProjReg.pivRow inst.rows).set ProjReg.idxI 0
      have hy1_exec : ExecWithin (B := .standard) w
          (ram[ ProjReg.pivRow ← ProjReg.rows; ProjReg.idxI ← #0 ]) y y1 2 :=
        ((hy_base.rows ▸ Exec.copy (B := .standard)).within).seq
          ((Exec.const (B := .standard) hFit0).within)
      obtain ⟨y2, hy2_exec, hy2_base, hy2_mem, hy2_k, hy2_det, hy2_piv⟩ :=
        exec_findPivotLoop hLayout hcol hinv.dims.left (hy_base.of_execWithin hy1_exec (by decide))
          (fun r hr => hy_tbl r hr col (Nat.lt_succ_of_lt hcol)) hy_used rfl rfl rfl
      have hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet :=
        hy2_det.trans ((hy1_exec.regs_eq (by decide)).trans hy_det)
      cases hfind : Cslib.LinearAlgebra.findPivotRow st col with
      | none =>
        rw [hfind] at hy2_piv
        obtain ⟨y4, hColExec, h1, h2, h3, h4, h5, h6, hk'⟩ :=
          exec_bareissColBody_none hLayout hinv hcol hfind hy_base hy_mod hy_tbl hy_used hy_piv
            hy2_exec hy2_base hy2_mem hy2_k hy2_det' hy2_piv
        exact ⟨y4, hColExec, ⟨hcol, h1, hst_succ ▸ h2, h3, hst_succ ▸ h4, hst_succ ▸ h5,
          hst_succ ▸ h6⟩, hk'⟩
      | some p =>
        rw [hfind] at hy2_piv
        obtain ⟨y6, hColExec, h1, h2, h3, h4, h5, h6, hk'⟩ :=
          exec_bareissColBody_some hw hMagA hMagC hLayout hinv hcol hfind hy_base hy_mod hy_tbl
            hy_used hy_piv hy2_exec hy2_base hy2_mem hy2_k hy2_det' hy2_piv
        exact ⟨y6, hColExec, ⟨hcol, h1, hst_succ ▸ h2, h3, hst_succ ▸ h4, hst_succ ▸ h5,
          hst_succ ▸ h6⟩, hk'⟩)
    (by change 0 ≤ inst.rows; omega)
    (by
      change PCol 0 s₀
      exact ⟨Nat.zero_le _, hbase₀.of_execWithin hInitK (by decide),
        (hInitK.regs_eq (by decide)).trans hdet₀, hmod₀, htbl₀,
        fun r hr => by simpa [s₀, stAt, Cslib.LinearAlgebra.bareissInit] using hused₀ r hr,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  obtain ⟨y, hy_exec, ⟨_, hy_base, hy_det, hy_mod, hy_tbl, -, hy_piv⟩, -⟩ := hOuter
  have hstFinal_eq : stAt inst.rows = stFinal := rfl
  rw [hstFinal_eq] at hy_det hy_tbl hy_piv
  refine ⟨y, (hInitK.seq hy_exec).mono ?_, hy_base, hy_det, hy_mod, hy_tbl, hy_piv⟩
  change 1 + ((inst.rows - 0) * (colBudget + 2) + 2) ≤ _
  rw [Nat.sub_zero]
  dsimp only [colBudget]
  ring_nf
  omega

/-- Single-column step of `extractInnerBody`: subtracts `A[col, j] * y_num[col]` from `acc`
whenever `col` is a pivot column. -/
private theorem exec_extractInnerBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ y z : Data 32} (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_low : ∀ a, a < x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows →
      y.mem a = y₀.mem a)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((gramBareissFinal inst).table.entry i j))
    (hpiv₀ : ∀ col < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
        pivOfCol (gramBareissFinal inst) inst.rows col)
    {j col : ℕ} (hj : j < inst.cols) (hcol : col < inst.rows)
    (hz_base : BaseRegs inst x z) (hz_mem : z.mem = y.mem)
    (hz_i : z.regs ProjReg.idxI = col) (hz_j : z.regs ProjReg.idxJ = j)
    (hz_acc : z.regs ProjReg.acc = encode (projExtractSum inst j col)) :
    ∃ z', ExecWithin w BareissCode.extractInnerBody z z' 46 ∧
      z'.mem = z.mem ∧ z'.regs ProjReg.idxI = col + 1 ∧
      z'.regs ProjReg.acc = encode (projExtractSum inst j (col + 1)) := by
  obtain ⟨hw_eq, -, hfY_all, hfA_all, -, -, hfAY_all⟩ := gramBareissFinal_signedFits hw hMagA hMagC
  set stFinal := gramBareissFinal inst
  have hFitMat := hLayout.2.2.1
  have hFitWs := hLayout.2.2.2.2.1
  have hfit_col1 : Fits w (col + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_pivc : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hReadPiv : z.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
      pivOfCol stFinal inst.rows col := by
    rw [hz_mem, hy_low _ (by omega), hpiv₀ col hcol]
  set p := pivOfCol stFinal inst.rows col
  by_cases hp : p < inst.rows
  · have hoff_mat : col * inst.cols + j < inst.rows * inst.cols := mat_offset_lt hcol hj
    have hfit_cmul : Fits w (col * inst.cols) := hFitMat.of_le (by omega)
    have hfit_coff : Fits w (col * inst.cols + j) := hFitMat.of_le (by omega)
    have hfit_acj : Fits w (x.regs ProjReg.matBase + (col * inst.cols + j)) :=
      hFitMat.of_le (by omega)
    obtain ⟨hfit_pstr, hfit_pm, hfit_apm⟩ := fits_tbl_entry hLayout hp (Nat.lt_succ_self _)
    have hReadA : z.mem (x.regs ProjReg.matBase + (col * inst.cols + j)) =
        encode (matGet inst col j) :=
      hz_mem ▸ read_mat_of_modifies hLayout hy_mod hcol hj
    have hReadY : z.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + inst.rows)) =
        encode (stFinal.table.entry p inst.rows) := by
      rw [hz_mem, hy_low _ (by omega), htbl₀ p hp inst.rows (Nat.lt_succ_self _)]
    have hfAcc : Cslib.GenericRAM.Signed.Fits (w - 2) (projExtractSum inst j col) :=
      (arithEnvelope_fits hw).of_natAbs_le (projExtractPartial_natAbs_le hMagA hMagC hcol.le j)
    rw [← hw_eq]
    unfold BareissCode.extractInnerBody
    refine WP.exists_execWithin ?_
    wram_exec [hz_base.pivColBase, hz_base.rows, hz_base.cols, hz_base.matBase,
      hz_base.stride, hz_base.wsBase, hz_i, hz_j, hw_eq, p, hReadPiv, hp, hReadA, hReadY]
    wram_call (Signed.exec_multiply (r := 23) (hfA_all col j) (hfY_all p hp)
      (hfAY_all col j p hp) _
      (by wram_simp [hReadA]) (by wram_simp [hReadY, hReadPiv, p])) with
      z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
    have hz₁_acc : z₁.regs ProjReg.acc = encode (projExtractSum inst j col) :=
      (hz₁_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [hz_acc])
    wram_exec [hz₁_acc, hz₁_res]
    wram_call (Signed.exec_subtract (r := 23) hfAcc (hfAY_all col j p hp) _) with
      z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
    have hz₂_i : z₂.regs ProjReg.idxI = col :=
      (hz₂_regs ProjReg.idxI (Or.inr (by decide))).trans
        (by wram_simp [hz₁_regs ProjReg.idxI (Or.inr (by decide)), hz_i])
    have hz₂_one : z₂.regs ProjReg.one = 1 :=
      (hz₂_regs ProjReg.one (Or.inr (by decide))).trans
        (by wram_simp [hz₁_regs ProjReg.one (Or.inr (by decide)), hz_base.one])
    wram_exec [hz₂_res, hz₂_i, hz₂_one, hw_eq]
    have hnext : projExtractSum inst j col - matGet inst col j * stFinal.table.entry p inst.rows =
        projExtractSum inst j (col + 1) := by
      unfold projExtractSum gramYNum
      rw [Finset.sum_range_succ, show pivOfCol (gramBareissFinal inst) inst.rows col = p from rfl,
        ite_eq_left hp]
      ring
    wram_simp [GenericRAM.Signed.Arithmetic.eval, hnext, hz₂_mem, hz₁_mem]
  · have hSmall : ∃ z', ExecWithin w BareissCode.extractInnerBody z z' 7 ∧
        z'.mem = z.mem ∧ z'.regs ProjReg.idxI = col + 1 ∧ z'.regs ProjReg.acc = z.regs ProjReg.acc := by
      wram_exec [BareissCode.extractInnerBody, hz_base.pivColBase, hz_base.rows, hz_base.one,
        hz_i, hReadPiv, hp]
      wram_simp
    obtain ⟨z', hz'_exec, hz'_mem, hz'_i, hz'_acc⟩ := hSmall
    have hnext0 : projExtractSum inst j (col + 1) = projExtractSum inst j col := by
      unfold projExtractSum gramYNum
      rw [Finset.sum_range_succ, show pivOfCol (gramBareissFinal inst) inst.rows col = p from rfl,
        ite_eq_right hp, mul_zero, add_zero]
    exact ⟨z', hz'_exec.mono (by omega), hz'_mem, hz'_i, hz'_acc.trans (hnext0.symm ▸ hz_acc)⟩

/-- Single output-coordinate step (`extractColBody`): writes `p_num[j]` to `outBase + j`. -/
private theorem exec_extractColBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_det : y.regs ProjReg.prevDet = encode (gramBareissFinal inst).pivotDet)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_low : ∀ a, a < x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows →
      y.mem a = y₀.mem a)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((gramBareissFinal inst).table.entry i j))
    (hpiv₀ : ∀ col < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
        pivOfCol (gramBareissFinal inst) inst.rows col)
    (hj : y.regs ProjReg.idxJ < inst.cols) :
    let outBaseAddr := x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
    ∃ y₃, ExecWithin w BareissCode.extractColBody y y₃ (48 * inst.rows + 24) ∧
      y₃.regs ProjReg.idxJ = y.regs ProjReg.idxJ + 1 ∧
      y₃.mem = Function.update y.mem (outBaseAddr + y.regs ProjReg.idxJ)
        (encode (projExtractSum inst (y.regs ProjReg.idxJ) inst.rows)) := by
  intro outBaseAddr
  obtain ⟨hw_eq, hfDet, -, -, hfC_all, hfDetC_all, -⟩ := gramBareissFinal_signedFits hw hMagA hMagC
  have hFitObj := hLayout.2.2.2.1
  have hFitWs := hLayout.2.2.2.2.1
  set j := y.regs ProjReg.idxJ
  have hfit_objj : Fits w (x.regs ProjReg.objBase + j) := hFitObj.of_le (by omega)
  have hReadCj : y.mem (x.regs ProjReg.objBase + j) = encode (objGet inst j) :=
    read_obj_of_modifies hLayout hy_mod hj
  have hHead : ∃ y1, ExecWithin ((w - 2) + 2) (ram[
      Cslib.WordRAM.Signed.left ← ProjReg.prevDet;
      ProjReg.addr1 ← ProjReg.objBase + ProjReg.idxJ;
      Cslib.WordRAM.Signed.right ← *ProjReg.addr1;
      ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
      ProjReg.acc ← Cslib.WordRAM.Signed.result;
      ProjReg.idxI ← #0 ]) y y1 19 ∧
      y1.regs ProjReg.acc = encode (projExtractSum inst j 0) ∧
      y1.regs ProjReg.idxI = 0 ∧ y1.regs ProjReg.idxJ = j ∧ y1.mem = y.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hy_det, hy_base.objBase, hw_eq, hReadCj, j]
    wram_call (Signed.exec_multiply (r := 23) hfDet (hfC_all j) (hfDetC_all j) _
      (by wram_simp) (by wram_simp [hReadCj, j])) with
      z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
    have hz₁_j : z₁.regs ProjReg.idxJ = j :=
      (hz₁_regs ProjReg.idxJ (Or.inr (by decide))).trans (by wram_simp [j])
    wram_exec [hz₁_res, hz₁_j]
    wram_simp [projExtractSum, Finset.sum_range_zero, sub_zero,
      GenericRAM.Signed.Arithmetic.eval, hz₁_mem, hz₁_j, j]
  rw [hw_eq] at hHead
  obtain ⟨y1, hy1_exec, hy1_acc, hy1_i, hy1_j, hy1_mem⟩ := hHead
  let PIn (colLim : ℕ) (z : Data 32) : Prop :=
    BaseRegs inst x z ∧ z.mem = y.mem ∧ z.regs ProjReg.idxJ = j ∧
    z.regs ProjReg.acc = encode (projExtractSum inst j colLim)
  have hInner := ExecWithin.loop_count (w := w) (index := ProjReg.idxI)
    (limit := ProjReg.rows) (body := BareissCode.extractInnerBody)
    (N := inst.rows) (T := 46) (x := y1) PIn (fun z hz => hz.left.rows)
    (fun z ⟨hz_base, hz_mem, hz_j, hz_acc⟩ hcol => by
      obtain ⟨z', hz'_exec, hz'_mem, hz'_i, hz'_acc⟩ :=
        exec_extractInnerBody hw hMagA hMagC hLayout hy_mod hy_low htbl₀ hpiv₀ hj hcol
          hz_base hz_mem rfl hz_j hz_acc
      exact ⟨z', hz'_exec, ⟨hz_base.of_execWithin hz'_exec (by decide), hz'_mem.trans hz_mem,
        (hz'_exec.regs_eq (by decide)).trans hz_j, hz'_acc⟩, hz'_i⟩)
    (by omega)
    (hy1_i.symm ▸ ⟨hy_base.of_execWithin hy1_exec (by decide), hy1_mem, hy1_j, hy1_acc⟩)
  obtain ⟨y2, hy2_exec, ⟨hy2_base, hy2_mem, hy2_j, hy2_acc⟩, -⟩ := hInner
  have hfit_outj : Fits w (outBaseAddr + j) :=
    hFitWs.of_le (by dsimp only [outBaseAddr, workspaceLen]; omega)
  have hfit_j1 : Fits w (j + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hStoreOut : ∃ y3, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.outBase + ProjReg.idxJ;
      *ProjReg.addr1 ← ProjReg.acc;
      ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]) y2 y3 3 ∧
      y3.regs ProjReg.idxJ = j + 1 ∧
      y3.mem = Function.update y.mem (outBaseAddr + j)
        (encode (projExtractSum inst j inst.rows)) := by
    wram_exec [hy2_base.outBase, hy2_j, hy2_acc, hy2_base.one]
    wram_simp [hy2_mem, outBaseAddr]
  obtain ⟨y3, hy3_exec, hy3_j, hy3_mem⟩ := hStoreOut
  refine ⟨y3, (execWithin_seqAppend hy1_exec (hy2_exec.seq hy3_exec)).mono ?_, hy3_j, hy3_mem⟩
  rw [hy1_i, Nat.sub_zero]
  ring_nf
  omega

/-- Phase 3: Extract `p_num[0 .. cols - 1]` and `p_den` (`= pivotDet`) into `outBase`. -/
private theorem exec_extractProjCode {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs ProjReg.prevDet = encode (gramBareissFinal inst).pivotDet)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((gramBareissFinal inst).table.entry i j))
    (hpiv₀ : ∀ col < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
        pivOfCol (gramBareissFinal inst) inst.rows col) :
    ∃ y, ExecWithin w BareissCode.extractProjCode y₀ y
        (48 * inst.rows * inst.cols + 26 * inst.cols + 5) ∧
      BaseRegs inst x y ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ j : Fin inst.cols,
        y.mem (y.regs ProjReg.outBase + j.val) = encode (projNumVec inst j)) ∧
      y.mem (y.regs ProjReg.outBase + inst.cols) = encode (projDenVal inst) := by
  set stFinal := gramBareissFinal inst
  have hFitWs := hLayout.2.2.2.2.1
  have hInitJ := execWithin_zero_reg w ProjReg.idxJ y₀
  set s₀ := y₀.set ProjReg.idxJ 0
  let outBaseAddr := x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
  let PJ (jLim : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.regs ProjReg.prevDet = encode stFinal.pivotDet ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ u < jLim, y.mem (outBaseAddr + u) = encode (projExtractSum inst u inst.rows)) ∧
    (∀ a, a < outBaseAddr → y.mem a = y₀.mem a)
  let colBudget := 48 * inst.rows + 24
  have hOuter := ExecWithin.loop_count (w := w) (index := ProjReg.idxJ) (limit := ProjReg.cols)
    (body := BareissCode.extractColBody) (N := inst.cols) (T := colBudget) (x := s₀) PJ
    (fun y hy => hy.left.cols)
    (fun y ⟨hy_base, hy_det, hy_mod, hy_out, hy_low⟩ hj => by
      obtain ⟨y3, hColExec, hy3_j, hy3_mem⟩ :=
        exec_extractColBody hw hMagA hMagC hLayout hy_base hy_det hy_mod hy_low htbl₀ hpiv₀ hj
      refine ⟨y3, hColExec, ⟨hy_base.of_execWithin hColExec (by decide),
        (hColExec.regs_eq (by decide)).trans hy_det, ?_, ?_, ?_⟩, hy3_j⟩
      · rw [hy3_mem]
        exact modifies_workspace_write hy_mod (by dsimp only [outBaseAddr]; omega)
          (by dsimp only [outBaseAddr, workspaceLen]; omega) _
      · intro u hu
        rw [hy3_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          exact hy_out u hlt
        · exact Function.update_self _ _ _
      · intro a ha
        rw [hy3_mem, Function.update_of_ne (by omega)]
        exact hy_low a ha)
    (by change 0 ≤ inst.cols; omega)
    (⟨hbase₀.of_execWithin hInitJ (by decide), (hInitJ.regs_eq (by decide)).trans hdet₀,
      hmod₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
  obtain ⟨y1, hy1_exec, ⟨hy1_base, hy1_det, hy1_mod, hy1_out, -⟩, -⟩ := hOuter
  have hfit_outn : Fits w (outBaseAddr + inst.cols) :=
    hFitWs.of_le (by dsimp only [outBaseAddr, workspaceLen]; omega)
  have hStoreDen : ∃ y, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.outBase + ProjReg.cols;
      *ProjReg.addr1 ← ProjReg.prevDet ]) y1 y 2 ∧
      y.mem = Function.update y1.mem (outBaseAddr + inst.cols) (encode stFinal.pivotDet) := by
    wram_exec [hy1_base.outBase, hy1_base.cols, hy1_det]
    wram_simp [outBaseAddr]
  obtain ⟨y, hy_den_exec, hy_mem⟩ := hStoreDen
  have hy_base : BaseRegs inst x y := hy1_base.of_execWithin hy_den_exec (by decide)
  have hTotal : ExecWithin w BareissCode.extractProjCode y₀ y
      (48 * inst.rows * inst.cols + 26 * inst.cols + 5) := by
    unfold BareissCode.extractProjCode
    refine (hInitJ.seq (hy1_exec.seq hy_den_exec)).mono ?_
    change 1 + (((inst.cols - 0) * (colBudget + 2) + 2) + 2) ≤ _
    rw [Nat.sub_zero]
    dsimp only [colBudget]
    ring_nf
    omega
  refine ⟨y, hTotal, hy_base, ?_, ?_, ?_⟩
  · rw [hy_mem]
    exact modifies_workspace_write hy1_mod (by dsimp only [outBaseAddr]; omega)
      (by dsimp only [outBaseAddr, workspaceLen]; omega) _
  · intro j
    rw [hy_base.outBase, hy_mem, Function.update_of_ne (by dsimp only [outBaseAddr]; omega)]
    exact hy1_out j.val j.isLt
  · rw [hy_base.outBase, hy_mem]
    exact Function.update_self _ _ _

/-- **Checked `Cslib.WordRAM` execution of unweighted Gram–Bareiss kernel projection:**
for any `m × n` integer projection instance `inst` with entries of *both* `A` (`matEntries`) and
`c` (`objEntries`) bounded in magnitude by `2 ^ L`, and any super-logarithmic word width
`w ≥ bareissGramWidth (m + n) L = Θ((m + n) · (L + log(m + n)))` (sizing single machine words to
hold `m × m` Gram–Bareiss minors), `bareissKernelProjectCode` terminates within
`184 * (m + n + 1) ^ 3` `Basis.standard` instructions (strictly independent of `L` and `w`, with
zero GCD loops), preserves caller registers and sets `ProjReg.outBase` (`ProjectionRegs`), writes
the exact minor-scaled unweighted orthogonal projection `(p_num, p_den)` onto `ker(A)` with
`Signed.Fits (w - 2)` fit certificates (`EncodesKernelProjection`), and modifies memory only inside
`workspaceFootprint inst x`. -/
theorem bareissKernelProjectCode_execWithin (inst : ProjectionInstance)
    (L w : ℕ) (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (x : Cslib.WordRAM.Data 32)
    (hLayout : ValidProjectionInput w inst x) :
    ∃ y, Cslib.WordRAM.ExecWithin w bareissKernelProjectCode x y
        (184 * (inst.rows + inst.cols + 1) ^ 3) ∧
      ProjectionRegs inst x y ∧
      EncodesKernelProjection w y inst ∧
      Cslib.WordRAM.Modifies (workspaceFootprint inst x) x.mem y.mem := by
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 _ L).trans hw
  obtain ⟨y0, hy0_exec, hy0_base, hy0_det, hy0_mod, hy0_piv, hy0_used⟩ :=
    exec_initWorkspaceCode hw32 inst x hLayout
  obtain ⟨y1, hy1_exec, hy1_base, hy1_det, hy1_mod, hy1_tbl, -, hy1_used⟩ :=
    exec_buildGramCode hw hMagA hMagC hLayout hy0_base hy0_det hy0_mod hy0_piv hy0_used
  obtain ⟨y2, hy2_exec, hy2_base, hy2_det, hy2_mod, hy2_tbl, hy2_piv⟩ :=
    exec_bareissElimCode hw hMagA hMagC hLayout hy1_base hy1_det hy1_mod hy1_tbl hy1_used
  obtain ⟨y, hy3_exec, hy_base, hy_mod, hy_out_num, hy_out_den⟩ :=
    exec_extractProjCode hw hMagA hMagC hLayout hy2_base hy2_det hy2_mod hy2_tbl hy2_piv
  have hAll : ExecWithin w bareissKernelProjectCode x y
      (184 * (inst.rows + inst.cols + 1) ^ 3) := by
    unfold bareissKernelProjectCode
    refine (hy0_exec.seq (hy1_exec.seq (hy2_exec.seq hy3_exec))).mono ?_
    set m := inst.rows
    set n := inst.cols
    calc (7 * m + 11) + ((43 * m ^ 2 * n + 41 * m * n + 12 * m ^ 2 + 14 * m + 3) +
            ((87 * m ^ 3 + 114 * m ^ 2 + 20 * m + 3) + (48 * m * n + 26 * n + 5)))
        = 87 * m ^ 3 + 43 * (m ^ 2 * n) + 126 * m ^ 2 + 89 * (m * n) +
            41 * m + 26 * n + 22 := by ring
      _ ≤ 184 * m ^ 3 + 552 * (m ^ 2 * n) + 552 * (m * n ^ 2) + 184 * n ^ 3 +
            552 * m ^ 2 + 1104 * (m * n) + 552 * n ^ 2 + 552 * m + 552 * n + 184 := by
          omega
      _ = 184 * (m + n + 1) ^ 3 := by ring
  have hRegs : ProjectionRegs inst x y :=
    ⟨hy_base.rows, hy_base.cols, hy_base.matBase, hy_base.objBase, hy_base.wsBase, hy_base.outBase⟩
  have hFitOut : Fits w (y.regs ProjReg.outBase + (inst.cols + 1)) := by
    have hFitWs : Fits w (x.regs ProjReg.wsBase + workspaceLen inst) :=
      hLayout.right.right.right.right.left
    rw [hy_base.outBase]
    exact hFitWs.of_le (by unfold workspaceLen; omega)
  have hEnv := arithEnvelope_fits hw
  have hFitNum : ∀ j : Fin inst.cols,
      Cslib.GenericRAM.Signed.Fits (w - 2) (projNumVec inst j) := fun j =>
    hEnv.of_natAbs_le (projExtractPartial_natAbs_le hMagA hMagC le_rfl j.val)
  have hFitDen : Cslib.GenericRAM.Signed.Fits (w - 2) (projDenVal inst) := by
    have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
      (colLimit := inst.rows) (Nat.le_succ inst.rows)
    have hdet_bd := (bareissStage_natAbs_le hinv hMagA hMagC).right
    exact hEnv.of_natAbs_le
      (hdet_bd.trans (minorBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L))
  obtain ⟨hden_ne, hAp, hcp⟩ := gramBareiss_projection_correct inst
  exact ⟨y, hAll, hRegs,
    ⟨hFitOut, projNumVec inst, projDenVal inst, hden_ne, hFitNum, hFitDen,
      hy_out_num, hy_out_den, hAp, hcp⟩,
    hy_mod⟩

end WordRAMProof

end Cslib.Algorithms.WordRAM.LinearProgramming
