/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Soundness for Abstract Foldable-Code IOPPs

Establishes unconditional multi-round soundness (`foldable_iopp_multiround_soundness`, Theorem 11)
for any `k`-round `s`-foldable linear code family over any finite field `F` up to the
weighted-curve Mutual Correlated Agreement proximity radius `(1 - e / N)^(s + 1) > 1 - δ`.

For each adaptive folding round `r ∈ {0, …, k - 1}`, the consistent-leaf counts below each node
form a bounded integer weight function `nodeWeight` capped by `s^(r + 1)` with total capacity
`s^(r + 1) * |Dom (r + 1)| = N`. Applying `weighted_mca_curve_linear` per round bounds the bad
challenge transitions from an `e`-far state to an `e`-close state by `foldMcaBound N δ e s / |F|`,
yielding the final acceptance bound
`(1 - (e + 1) / N)^t + k * foldMcaBound N δ e s / |F|`.

## Main results

* `Cslib.Code.LinearCodeIOPP.foldable_iopp_multiround_soundness`: `t`-query adaptive multi-round
  soundness for any `k`-round `s`-foldable linear code family up to `(1 - e / N)^(s + 1) > 1 - δ`.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Decreasing monotonicity of `curveMcaBound` with respect to relative minimum distance `δ' ≥ δ`
when total weight capacity `B * n = N` and threshold `A_thr = N - e` are held fixed. -/
private lemma curveMcaBound_le_foldMcaBound {n d r B N e s : ℕ} {δ : ℝ}
    (hs : 2 ≤ s) (hr : r = s - 1) (hBN : B * n = N) (hN : 0 < N) (he : e < N)
    (hδ_le : δ ≤ (d : ℝ) / n)
    (hη : 0 < (1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ)) :
    curveMcaBound n d r B (N - e) ≤ foldMcaBound N δ e s := by
  subst hr
  unfold curveMcaBound foldMcaBound
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr1 : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
  have hr2 : ((s - 1 : ℕ) : ℝ) + 2 = (s : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
  have hpow_eq : s - 1 + 2 = s + 1 := by omega
  have hBN_real : (B : ℝ) * (n : ℝ) = (N : ℝ) := by exact_mod_cast hBN
  have hα_eq : ((N - e : ℕ) : ℝ) / ((B : ℝ) * (n : ℝ)) = 1 - (e : ℝ) / (N : ℝ) := by
    rw [hBN_real, Nat.cast_sub (le_of_lt he)]
    field_simp [hN_pos.ne']
  have hsub_eq : B * n - (N - e) + 1 = e + 1 := by omega
  rw [hpow_eq, hα_eq, hsub_eq, hr1, hr2]
  refine add_le_add_right ?_ _
  set δ' : ℝ := (d : ℝ) / n
  set a : ℝ := 2 * ((s - 1 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ)
  set b : ℝ := 2 * (s : ℝ) * ((s : ℝ) + 1)
  set c : ℝ := 1 - (1 - (e : ℝ) / N) ^ (s + 1)
  have hnum1 :
      2 * δ' * ((s - 1 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) + 2 * (s : ℝ) * ((s : ℝ) + 1) =
        a * δ' + b := by
    dsimp only [a, b]; ring
  have hnum2 :
      2 * δ * ((s - 1 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) + 2 * (s : ℝ) * ((s : ℝ) + 1) =
        a * δ + b := by
    dsimp only [a, b]; ring
  have hden1 : (1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ') = δ' - c := by dsimp only [c]; ring
  have hden2 : (1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ) = δ - c := by dsimp only [c]; ring
  rw [hnum1, hnum2, hden1, hden2]
  have hδc_pos : 0 < δ - c := by linarith
  have hδ'c_pos : 0 < δ' - c := by linarith
  have hc_nonneg : 0 ≤ c := by
    have h1me_nn : 0 ≤ 1 - (e : ℝ) / N := by
      have : (e : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr (le_of_lt he))
      linarith
    have h1me_le1 : 1 - (e : ℝ) / N ≤ 1 := by
      have : 0 ≤ (e : ℝ) / N := by positivity
      linarith
    have : (1 - (e : ℝ) / N) ^ (s + 1) ≤ 1 := pow_le_one₀ h1me_nn h1me_le1
    dsimp only [c]; linarith
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  rw [div_le_div_iff₀ hδ'c_pos hδc_pos]
  have hdiff : (a * δ + b) * (δ' - c) - (a * δ' + b) * (δ - c) = (δ' - δ) * (a * c + b) := by
    ring
  have hnn : 0 ≤ (δ' - δ) * (a * c + b) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg ha_nn hc_nonneg) hb_nn)
  linarith

/-- Domain cardinality scaling across levels of an `s`-foldable family:
`Fintype.card (fam.Dom 0) = s ^ r * Fintype.card (fam.Dom ⟨r, hr⟩)`. -/
private lemma card_dom_eq_pow_mul {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) :
    ∀ (r : ℕ) (hr : r ≤ k),
      Fintype.card (fam.Dom 0) = s ^ r * Fintype.card (fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩)
  | 0, _ => by
    simp only [pow_zero, one_mul]
    rfl
  | r + 1, hr => by
    have ih := card_dom_eq_pow_mul fam r (Nat.le_of_succ_le hr)
    have hstep : Fintype.card (fam.Dom ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩) =
        Fintype.card (fam.Dom ⟨r + 1, Nat.lt_succ_of_le hr⟩) * s := by
      have heq := Fintype.card_congr (fam.fiberEquiv ⟨r, hr⟩)
      rw [Fintype.card_prod, Fintype.card_fin] at heq
      exact heq
    rw [ih, hstep, pow_succ]
    ring

/-- Every node `y : fam.Dom ⟨r, _⟩` has exactly `s ^ r` descendant leaves in `fam.Dom 0`. -/
private lemma card_descendants_eq_pow {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) :
    ∀ (r : ℕ) (hr : r ≤ k) (y : fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩),
      (Finset.univ.filter (fun x : fam.Dom 0 =>
        ancestorNode fam ⟨r, Nat.lt_succ_of_le hr⟩ x = y)).card = s ^ r
  | 0, _, y => by
    let y0 : fam.Dom 0 := y
    have hfeq : Finset.univ.filter (fun x : fam.Dom 0 =>
        ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ x = y0) = {y0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ancestorNode]
      rfl
    change (Finset.univ.filter (fun x : fam.Dom 0 =>
      ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ x = y0)).card = s ^ 0
    rw [hfeq, Finset.card_singleton, pow_zero]
  | r + 1, hr, y => by
    have hr' : r < k := hr
    have hbij : (Finset.univ.filter (fun x : fam.Dom 0 =>
        ancestorNode fam ⟨r + 1, Nat.lt_succ_of_le hr⟩ x = y)).card =
        ((Finset.univ : Finset (Fin s)).sigma (fun a =>
          Finset.univ.filter (fun x : fam.Dom 0 =>
            ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x =
              (fam.fiberEquiv ⟨r, hr'⟩).symm (y, a)))).card := by
      refine Finset.card_bij
        (fun x _ =>
          ⟨(fam.fiberEquiv ⟨r, hr'⟩
            (ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x)).snd, x⟩)
        ?_ ?_ ?_
      · intro x hx
        have hpar : (fam.fiberEquiv ⟨r, hr'⟩
            (ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x)).fst = y := by
          have h := (Finset.mem_filter.mp hx).right
          simpa only [ancestorNode, parentNode] using h
        refine Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← hpar]
        exact ((fam.fiberEquiv ⟨r, hr'⟩).symm_apply_apply _).symm
      · intro _ _ _ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).right
      · rintro ⟨a, x⟩ h
        rcases Finset.mem_sigma.mp h with ⟨_, hfx⟩
        have hanc : ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x =
            (fam.fiberEquiv ⟨r, hr'⟩).symm (y, a) := (Finset.mem_filter.mp hfx).right
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [ancestorNode, parentNode, hanc, Equiv.apply_symm_apply]
        · refine Sigma.ext ?_ HEq.rfl
          simp only [hanc, Equiv.apply_symm_apply]
    rw [hbij, Finset.card_sigma]
    have hih : ∀ a : Fin s, (Finset.univ.filter (fun x : fam.Dom 0 =>
        ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x =
          (fam.fiberEquiv ⟨r, hr'⟩).symm (y, a))).card = s ^ r :=
      fun a => card_descendants_eq_pow fam r (Nat.le_of_succ_le hr) _
    rw [Finset.sum_congr rfl (fun a _ => hih a), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, pow_succ']

/-- `foldOracleAt` at level `r` depends only on challenges at rounds `< r`. -/
private lemma foldOracleAt_eq_of_prefix {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    {α₁ α₂ : Fin k → F} :
    ∀ (r : Fin (k + 1)), (∀ j : Fin k, j.val < r.val → α₁ j = α₂ j) →
      foldOracleAt fam f₀ prover α₁ r = foldOracleAt fam f₀ prover α₂ r
  | ⟨0, _⟩, _ => rfl
  | ⟨r + 1, hr⟩, hpre => by
    simp only [foldOracleAt]
    congr 1
    ext j
    exact hpre ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_of_succ_lt_succ hr)⟩ j.isLt

/-- Leaf path consistency through the first `r` folding rounds. -/
private def leafConsistent {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : ℕ) (x : fam.Dom 0) : Prop :=
  ∀ j : Fin k, j.val < r →
    foldOracleAt fam f₀ prover α j.succ (ancestorNode fam j.succ x) =
      foldWord fam j (foldOracleAt fam f₀ prover α j.castSucc) (α j)
        (ancestorNode fam j.succ x)

private lemma leafConsistent_imp_of_prefix {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    {α₁ α₂ : Fin k → F} {r : ℕ} (hpre : ∀ j : Fin k, j.val < r → α₁ j = α₂ j) (x : fam.Dom 0)
    (h : leafConsistent fam f₀ prover α₁ r x) :
    leafConsistent fam f₀ prover α₂ r x := by
  intro j hj
  have h1 := foldOracleAt_eq_of_prefix fam f₀ prover j.succ (fun i hi =>
    hpre i (by have : j.succ.val = j.val + 1 := rfl; omega))
  have h2 := foldOracleAt_eq_of_prefix fam f₀ prover j.castSucc (fun i hi =>
    hpre i (by have : j.castSucc.val = j.val := rfl; omega))
  rw [← h1, ← h2, ← hpre j hj]
  exact h j hj

private lemma leafConsistent_iff_of_prefix {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    {α₁ α₂ : Fin k → F} {r : ℕ} (hpre : ∀ j : Fin k, j.val < r → α₁ j = α₂ j) (x : fam.Dom 0) :
    leafConsistent fam f₀ prover α₁ r x ↔ leafConsistent fam f₀ prover α₂ r x :=
  ⟨leafConsistent_imp_of_prefix fam f₀ prover hpre x,
   leafConsistent_imp_of_prefix fam f₀ prover (fun j hj => (hpre j hj).symm) x⟩

/-- Integer weight at node `y : fam.Dom ⟨r, _⟩`: number of leaves `x` under `y` consistent through
the first `r` rounds. -/
private noncomputable def nodeWeight {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : ℕ) (hr : r ≤ k) (y : fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : fam.Dom 0 =>
    ancestorNode fam ⟨r, Nat.lt_succ_of_le hr⟩ x = y ∧ leafConsistent fam f₀ prover α r x)).card

/-- **Theorem 11 (Unconditional Multi-Round Soundness for Abstract Foldable-Code IOPPs).**
For any `k`-round `s`-foldable linear code family over a finite field `F` whose levels `1, …, k`
have relative minimum distance at least `δ > 0`, any proximity parameter `e < |Dom 0|` satisfying
`(1 - e / |Dom 0|)^(s + 1) > 1 - δ`, any word `f₀` at Hamming distance `> e` from `fam.code 0`,
and any adaptive prover, the fraction of challenge-query pairs `(α, q)` accepted by the `t`-query
foldable IOPP verifier is at most
`(1 - (e + 1) / |Dom 0|)^t + k * foldMcaBound |Dom 0| δ e s / |F|`. -/
theorem foldable_iopp_multiround_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k t e : ℕ} {δ : ℝ}
    (hs : 2 ≤ s) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (fam : FoldableCodeFamily F s k)
    (hN : 0 < Fintype.card (fam.Dom 0))
    (he : e < Fintype.card (fam.Dom 0))
    (hdist : ∀ r : Fin k, ∃ d_r : ℕ, 0 < d_r ∧ d_r ≤ Fintype.card (fam.Dom r.succ) ∧
      (d_r : ℕ∞) ≤ minDist (fam.code r.succ : Set (fam.Dom r.succ → F)) ∧
      δ ≤ (d_r : ℝ) / (Fintype.card (fam.Dom r.succ) : ℝ))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card (fam.Dom 0)) ^ (s + 1) - (1 - δ))
    (f₀ : fam.Dom 0 → F) (hfar : ∀ c ∈ fam.code 0, e < hammingDist f₀ c)
    (prover : AdaptiveFoldProver fam)
    (Acc : Finset ((Fin k → F) × (Fin t → fam.Dom 0)))
    (hAcc : ∀ p ∈ Acc, foldableVerifierAccepts fam f₀ prover p.fst p.snd) :
    (Acc.card : ℝ) /
        ((Fintype.card F : ℝ) ^ k * (Fintype.card (fam.Dom 0) : ℝ) ^ t) ≤
      (1 - ((e + 1 : ℕ) : ℝ) / Fintype.card (fam.Dom 0)) ^ t +
        (k : ℝ) * foldMcaBound (Fintype.card (fam.Dom 0)) δ e s / (Fintype.card F : ℝ) := by
  classical
  have _ := ht
  have _ := hδ1
  set N := Fintype.card (fam.Dom 0)
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ k * (N : ℝ) ^ t :=
    mul_pos (pow_pos hq_pos k) (pow_pos hN_pos t)
  let GoodState : ∀ (r : ℕ) (hr : r ≤ k), (Fin k → F) → Prop :=
    fun r hr α => ∃ c ∈ fam.code ⟨r, Nat.lt_succ_of_le hr⟩,
      N - e ≤ wtAgree (nodeWeight fam f₀ prover α r hr)
        (foldOracleAt fam f₀ prover α ⟨r, Nat.lt_succ_of_le hr⟩) c
  have hnotGood0 : ∀ α : Fin k → F, ¬ GoodState 0 (Nat.zero_le k) α := by
    intro α ⟨c, hcC, hagr⟩
    have hw0 : nodeWeight fam f₀ prover α 0 (Nat.zero_le k) = fun _ => 1 := by
      ext x
      let x0 : fam.Dom 0 := x
      change (Finset.univ.filter (fun z : fam.Dom 0 =>
        ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ z = x0 ∧
        leafConsistent fam f₀ prover α 0 z)).card = 1
      have hfeq : Finset.univ.filter (fun z : fam.Dom 0 =>
          ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ z = x0 ∧
          leafConsistent fam f₀ prover α 0 z) = {x0} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ancestorNode]
        exact ⟨fun h => h.left, fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
      rw [hfeq, Finset.card_singleton]
    let c0 : fam.Dom 0 → F := c
    have hwt : wtAgree (nodeWeight fam f₀ prover α 0 (Nat.zero_le k))
        (foldOracleAt fam f₀ prover α ⟨0, Nat.zero_lt_succ k⟩) c =
        wtAgree (fun _ : fam.Dom 0 => 1) f₀ c0 := by
      rw [hw0]; rfl
    have hcompl : wtAgree (fun _ : fam.Dom 0 => 1) f₀ c0 + hammingDist f₀ c0 = N :=
      wtAgree_one_add_hammingDist f₀ c0
    rw [hwt] at hagr
    have hfc := hfar c0 hcC
    omega
  let Jump : Fin k → Finset (Fin k → F) := fun r =>
    Finset.univ.filter (fun α =>
      ¬ GoodState r.val (le_of_lt r.isLt) α ∧ GoodState (r.val + 1) r.isLt α)
  have hJump_bound : ∀ r : Fin k,
      ((Jump r).card : ℝ) ≤ foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by
    intro r
    rcases hdist r with ⟨d_r, hd_r_pos, hd_r_le, hmin_r, hδ_r⟩
    have hBN : s ^ (r.val + 1) * Fintype.card (fam.Dom r.succ) = N :=
      (card_dom_eq_pow_mul fam (r.val + 1) r.isLt).symm
    have hn_r_pos : 0 < Fintype.card (fam.Dom r.succ) := by
      by_contra h0; push Not at h0
      have : Fintype.card (fam.Dom r.succ) = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hBN; omega
    let RestType := {j : Fin k // j ≠ r} → F
    let patch : RestType → F → (Fin k → F) := fun ρ β j =>
      if h : j = r then β else ρ ⟨j, h⟩
    have hJump_sum : (Jump r).card =
        ∑ ρ : RestType, (Finset.univ.filter (fun β : F => patch ρ β ∈ Jump r)).card := by
      have hbij : (Jump r).card =
          ((Finset.univ : Finset RestType).sigma (fun ρ =>
            Finset.univ.filter (fun β : F => patch ρ β ∈ Jump r))).card := by
        refine Finset.card_bij (fun α _ => ⟨fun j => α j.val, α r⟩) ?_ ?_ ?_
        · intro α hα
          refine Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hpat : patch (fun j => α j.val) (α r) = α := by
            ext j
            by_cases hj : j = r
            · subst hj; simp only [patch, ↓reduceDIte]
            · simp only [patch, hj, ↓reduceDIte]
          rwa [hpat]
        · intro α₁ _ α₂ _ h
          have h1 : (fun j : {j : Fin k // j ≠ r} => α₁ j.val) = (fun j => α₂ j.val) :=
            congr_arg Sigma.fst h
          have h2 : α₁ r = α₂ r := eq_of_heq (Sigma.mk.inj_iff.mp h).right
          ext j
          by_cases hj : j = r
          · subst hj; exact h2
          · exact congr_fun h1 ⟨j, hj⟩
        · rintro ⟨ρ, β⟩ h
          rcases Finset.mem_sigma.mp h with ⟨_, hf⟩
          refine ⟨patch ρ β, (Finset.mem_filter.mp hf).right, ?_⟩
          refine Sigma.ext ?_ (heq_of_eq ?_)
          · ext j; simp only [patch, j.property, ↓reduceDIte]
          · simp only [patch, ↓reduceDIte]
      rw [hbij, Finset.card_sigma]
    have hfiber_le : ∀ ρ : RestType,
        ((Finset.univ.filter (fun β : F => patch ρ β ∈ Jump r)).card : ℝ) ≤
          foldMcaBound N δ e s := by
      intro ρ
      set Sρ := Finset.univ.filter (fun β : F => patch ρ β ∈ Jump r)
      by_cases hSρ_emp : Sρ = ∅
      · rw [hSρ_emp, Finset.card_empty, Nat.cast_zero]
        unfold foldMcaBound; positivity
      obtain ⟨β₀, hβ₀⟩ := Finset.ne_empty_iff_nonempty.mp hSρ_emp
      let α₀ := patch ρ β₀
      have hpre_eq : ∀ β : F, ∀ j : Fin k, j.val < r.val → patch ρ β j = α₀ j := by
        intro β j hj
        have hne : j ≠ r := fun h => by subst h; omega
        simp only [patch, α₀, hne, ↓reduceDIte]
      let f_r : fam.Dom r.castSucc → F := foldOracleAt fam f₀ prover α₀ r.castSucc
      let w_r : fam.Dom r.castSucc → ℕ := nodeWeight fam f₀ prover α₀ r.val (le_of_lt r.isLt)
      let wBar : fam.Dom r.succ → ℕ := fun y =>
        ∑ a : Fin s, w_r ((fam.fiberEquiv r).symm (y, a))
      have hwBar_le : ∀ y : fam.Dom r.succ, wBar y ≤ s ^ (r.val + 1) := by
        intro y
        calc wBar y
            ≤ ∑ _a : Fin s, s ^ r.val := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              dsimp only [w_r, nodeWeight]
              rw [← card_descendants_eq_pow fam r.val (le_of_lt r.isLt)
                ((fam.fiberEquiv r).symm (y, a))]
              refine Finset.card_le_card (fun x hx => ?_)
              obtain ⟨_, hanc, _⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc⟩
          _ = s ^ (r.val + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
      let e_s : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
      let u_fold : Fin ((s - 1) + 1) → fam.Dom r.succ → F :=
        fun a => fiberDecomp fam r f_r (e_s a)
      have hcurve_eq : ∀ β : F, curveEval u_fold β = foldWord fam r f_r β := by
        intro β; ext y
        simp only [curveEval, u_fold, foldWord]
        refine Fintype.sum_equiv e_s _ _ (fun a => ?_)
        have hval : (e_s a : ℕ) = (a : ℕ) := rfl
        rw [hval]
      have hno_corr : ∀ v : Fin ((s - 1) + 1) → fam.Dom r.succ → F,
          ¬ IsCorrAgreeWt (fam.code r.succ) wBar (N - e) u_fold v := by
        intro v hv
        obtain ⟨_, hnotG0, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hβ₀).right
        apply hnotG0
        let v_s : Fin s → fam.Dom r.succ → F := fun a => v (e_s.symm a)
        let c_unfold : fam.Dom r.castSucc → F := fun x =>
          (fam.butterfly r (fam.fiberEquiv r x).fst).symm
            (fun a => v_s a (fam.fiberEquiv r x).fst) (fam.fiberEquiv r x).snd
        have hc_mem : c_unfold ∈ fam.code r.castSucc :=
          fam.unfold_mem r v_s (fun a => hv.left (e_s.symm a))
        refine ⟨c_unfold, hc_mem, ?_⟩
        let D' := Finset.univ.filter
          (fun y : fam.Dom r.succ => ∀ a : Fin ((s - 1) + 1), u_fold a y = v a y)
        have hchild_eq : ∀ y ∈ D', ∀ b : Fin s,
            f_r ((fam.fiberEquiv r).symm (y, b)) = c_unfold ((fam.fiberEquiv r).symm (y, b)) := by
          intro y hy b
          have hall : ∀ a : Fin s, fiberDecomp fam r f_r a y = v_s a y := by
            intro a
            have h1 := (Finset.mem_filter.mp hy).right (e_s.symm a)
            simpa only [u_fold, v_s, Equiv.apply_symm_apply] using h1
          have hbfly_eq : fam.butterfly r y (fun b' => f_r ((fam.fiberEquiv r).symm (y, b'))) =
              fun a => v_s a y := by
            ext a; exact hall a
          have hinv := congr_arg (fam.butterfly r y).symm hbfly_eq
          rw [LinearEquiv.symm_apply_apply] at hinv
          have hpt := congr_fun hinv b
          simpa only [c_unfold, Equiv.apply_symm_apply] using hpt
        have hsum_le : ∑ y ∈ D', wBar y ≤ wtAgree w_r f_r c_unfold := by
          unfold wBar wtAgree
          have h1 : ∑ y ∈ D', ∑ b : Fin s, w_r ((fam.fiberEquiv r).symm (y, b)) =
              ∑ x ∈ (D' ×ˢ (Finset.univ : Finset (Fin s))).image (fam.fiberEquiv r).symm,
                w_r x := by
            rw [Finset.sum_image (fun _ _ _ _ h => (fam.fiberEquiv r).symm.injective h),
              Finset.sum_product]
          rw [h1]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨y, b⟩, hyb, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hchild_eq y (Finset.mem_product.mp hyb).left b⟩
        have hhv : N - e ≤ ∑ y ∈ D', wBar y := by
          convert hv.right
        exact le_trans hhv hsum_le
      have hSρ_prop : ∀ β ∈ Sρ, ∃ c ∈ fam.code r.succ,
          N - e ≤ wtAgree wBar (curveEval u_fold β) c ∧
          ∀ v : Fin ((s - 1) + 1) → fam.Dom r.succ → F,
            IsCorrAgreeWt (fam.code r.succ) wBar (N - e) u_fold v → c ≠ curveEval v β := by
        intro β hβ
        obtain ⟨_, _, hG1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hβ).right
        rcases hG1 with ⟨c, hcC, hagr⟩
        refine ⟨c, hcC, ?_, fun v hv => absurd hv (hno_corr v)⟩
        rw [hcurve_eq β]
        have hpt_le : ∀ y : fam.Dom r.succ,
            (if foldOracleAt fam f₀ prover (patch ρ β) r.succ y = c y
              then nodeWeight fam f₀ prover (patch ρ β) (r.val + 1) r.isLt y else 0) ≤
            (if foldWord fam r f_r β y = c y then wBar y else 0) := by
          intro y
          by_cases h1 : foldOracleAt fam f₀ prover (patch ρ β) r.succ y = c y
          · simp only [h1, ↓reduceIte]
            by_cases h2 : foldWord fam r f_r β y = c y
            · simp only [h2, ↓reduceIte]
              dsimp only [nodeWeight, wBar, w_r]
              have hcard_le : (Finset.univ.filter (fun x : fam.Dom 0 =>
                  ancestorNode fam ⟨r.val + 1, Nat.lt_succ_of_le r.isLt⟩ x = y ∧
                  leafConsistent fam f₀ prover (patch ρ β) (r.val + 1) x)).card ≤
                  ∑ a : Fin s, (Finset.univ.filter (fun x : fam.Dom 0 =>
                    ancestorNode fam ⟨r.val, Nat.lt_succ_of_le (le_of_lt r.isLt)⟩ x =
                      (fam.fiberEquiv r).symm (y, a) ∧
                    leafConsistent fam f₀ prover α₀ r.val x)).card := by
                rw [← Finset.card_sigma]
                refine Finset.card_le_card_of_injOn
                  (fun x => ⟨(fam.fiberEquiv r (ancestorNode fam r.castSucc x)).snd, x⟩) ?_ ?_
                · intro x hx
                  rcases (Finset.mem_filter.mp hx).right with ⟨hanc, hcons⟩
                  refine Finset.mem_sigma.mpr
                    ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
                  · have hpar : (fam.fiberEquiv r (ancestorNode fam r.castSucc x)).fst = y := by
                      rcases r with ⟨rval, hrval⟩
                      simpa only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE,
                        ancestorNode, parentNode] using hanc
                    rw [← hpar]
                    exact ((fam.fiberEquiv r).symm_apply_apply _).symm
                  · rw [← leafConsistent_iff_of_prefix fam f₀ prover (hpre_eq β) x]
                    intro j hj; exact hcons j (Nat.lt_succ_of_lt hj)
                · intro _ _ _ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).right
              exact hcard_le
            · have hzero : nodeWeight fam f₀ prover (patch ρ β) (r.val + 1) r.isLt y = 0 := by
                dsimp only [nodeWeight]
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro x _ ⟨hanc, hcons⟩
                have hstep_r := hcons r (Nat.lt_succ_self r.val)
                have hfor_eq : foldOracleAt fam f₀ prover (patch ρ β) r.castSucc = f_r :=
                  foldOracleAt_eq_of_prefix fam f₀ prover r.castSucc (hpre_eq β)
                have hαr : patch ρ β r = β := by simp only [patch, ↓reduceDIte]
                have hanc' : ancestorNode fam r.succ x = y := hanc
                rw [hanc', hfor_eq, hαr, h1] at hstep_r
                exact h2 hstep_r.symm
              rw [hzero]; exact Nat.zero_le _
          · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
        have hsum_wt : wtAgree (nodeWeight fam f₀ prover (patch ρ β) (r.val + 1) r.isLt)
            (foldOracleAt fam f₀ prover (patch ρ β) r.succ) c ≤
            wtAgree wBar (foldWord fam r f_r β) c := by
          unfold wtAgree
          rw [Finset.sum_filter, Finset.sum_filter]
          exact Finset.sum_le_sum (fun y _ => hpt_le y)
        exact le_trans hagr hsum_wt
      have hη_r : 0 <
          (((N - e : ℕ) : ℝ) / ((s ^ (r.val + 1) : ℕ) * Fintype.card (fam.Dom r.succ))) ^
            ((s - 1) + 2) - (1 - (d_r : ℝ) / Fintype.card (fam.Dom r.succ)) := by
        have hBN_real :
            ((s ^ (r.val + 1) : ℕ) : ℝ) * (Fintype.card (fam.Dom r.succ) : ℝ) = (N : ℝ) := by
          exact_mod_cast hBN
        rw [hBN_real, Nat.cast_sub (le_of_lt he), show s - 1 + 2 = s + 1 by omega]
        have hsub : ((N : ℝ) - (e : ℝ)) / (N : ℝ) = 1 - (e : ℝ) / (N : ℝ) := by
          field_simp [hN_pos.ne']
        rw [hsub]
        linarith
      have hthm1 := weighted_mca_curve_linear hn_r_pos hd_r_pos hd_r_le (by omega : 1 ≤ s - 1)
        (pow_pos (by omega : 0 < s) (r.val + 1))
        (by omega : N - e ≤ s ^ (r.val + 1) * Fintype.card (fam.Dom r.succ))
        hmin_r wBar hwBar_le hη_r u_fold Sρ hSρ_prop
      have hmono := curveMcaBound_le_foldMcaBound hs rfl hBN hN he hδ_r hη
      exact le_trans hthm1 hmono
    have hRest_card : Fintype.card RestType = q ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin]
      have huniq : Fintype.card {j : Fin k // j = r} = 1 := Fintype.card_unique
      rw [huniq]
    have hsum_real : ((Jump r).card : ℝ) =
        ∑ ρ : RestType, ((Finset.univ.filter (fun β : F => patch ρ β ∈ Jump r)).card : ℝ) := by
      exact_mod_cast hJump_sum
    rw [hsum_real]
    calc ∑ ρ : RestType,
            ((Finset.univ.filter (fun β : F => patch ρ β ∈ Jump r)).card : ℝ)
        ≤ ∑ _ρ : RestType, foldMcaBound N δ e s :=
            Finset.sum_le_sum (fun ρ _ => hfiber_le ρ)
      _ = (Fintype.card RestType : ℝ) * foldMcaBound N δ e s := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by
            rw [hRest_card, Nat.cast_pow, mul_comm]
  let BadAlpha : Finset (Fin k → F) := Finset.univ.filter (fun α => GoodState k le_rfl α)
  have hBadAlpha_sub : BadAlpha ⊆ (Finset.univ : Finset (Fin k)).biUnion Jump := by
    intro α hα
    have hGk : GoodState k le_rfl α := (Finset.mem_filter.mp hα).right
    have hex_jump : ∀ (m : ℕ) (hm : m ≤ k), GoodState m hm α →
        ∃ r : Fin k, r.val < m ∧ α ∈ Jump r := by
      intro m
      induction m with
      | zero => intro _ hG0; exact absurd hG0 (hnotGood0 α)
      | succ m ih =>
        intro hm hGm1
        by_cases hGm : GoodState m (Nat.le_of_succ_le hm) α
        · rcases ih (Nat.le_of_succ_le hm) hGm with ⟨r, hrm, hrJ⟩
          exact ⟨r, Nat.lt_succ_of_lt hrm, hrJ⟩
        · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGm, hGm1⟩⟩
    rcases hex_jump k le_rfl hGk with ⟨r, _, hrJ⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hrJ⟩
  have hBadAlpha_le :
      (BadAlpha.card : ℝ) ≤ (k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by
    have hnat : BadAlpha.card ≤ ∑ r : Fin k, (Jump r).card :=
      le_trans (Finset.card_le_card hBadAlpha_sub) Finset.card_biUnion_le
    have hreal : (BadAlpha.card : ℝ) ≤ ∑ r : Fin k, ((Jump r).card : ℝ) := by exact_mod_cast hnat
    calc (BadAlpha.card : ℝ)
        ≤ ∑ r : Fin k, ((Jump r).card : ℝ) := hreal
      _ ≤ ∑ _r : Fin k, (foldMcaBound N δ e s * (q : ℝ) ^ (k - 1)) :=
          Finset.sum_le_sum (fun r _ => hJump_bound r)
      _ = (k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hAcc_le_nat : Acc.card ≤ BadAlpha.card * N ^ t + q ^ k * (N - (e + 1)) ^ t := by
    rw [card_prod_eq_sum_slice Acc]
    have hsplit :
        ∑ α : Fin k → F,
            (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc)).card =
          ∑ α ∈ BadAlpha,
            (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc)).card +
          ∑ α ∈ Finset.univ \ BadAlpha,
            (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc)).card :=
      ((add_comm _ _).trans (Finset.sum_sdiff (Finset.subset_univ BadAlpha))).symm
    rw [hsplit]
    refine add_le_add ?_ ?_
    · calc ∑ α ∈ BadAlpha,
              (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc)).card
          ≤ ∑ _α ∈ BadAlpha, N ^ t := by
            refine Finset.sum_le_sum (fun α _ => ?_)
            have hle := Finset.card_le_univ
              (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc))
            rw [Fintype.card_fun, Fintype.card_fin] at hle
            exact hle
        _ = BadAlpha.card * N ^ t := by rw [Finset.sum_const, smul_eq_mul]
    · calc ∑ α ∈ Finset.univ \ BadAlpha,
              (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc)).card
          ≤ ∑ _α ∈ Finset.univ \ BadAlpha, (N - (e + 1)) ^ t := by
            refine Finset.sum_le_sum (fun α hα => ?_)
            have hnotBad : ¬ GoodState k le_rfl α := by
              intro hG
              exact (Finset.mem_sdiff.mp hα).right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)
            by_cases hfk : foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩ ∈
                fam.code ⟨k, Nat.lt_succ_self k⟩
            · let ConsLeaves : Finset (fam.Dom 0) :=
                Finset.univ.filter (fun x : fam.Dom 0 => leafConsistent fam f₀ prover α k x)
              have hCons_sum : ConsLeaves.card =
                  ∑ y : fam.Dom ⟨k, Nat.lt_succ_self k⟩, nodeWeight fam f₀ prover α k le_rfl y := by
                dsimp only [nodeWeight]
                rw [← Finset.card_sigma]
                refine Finset.card_bij
                  (fun x _ => ⟨ancestorNode fam ⟨k, Nat.lt_succ_self k⟩ x, x⟩) ?_ ?_ ?_
                · intro x hx
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hx).right⟩⟩
                · intro _ _ _ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).right
                · rintro ⟨y, x⟩ h
                  rcases Finset.mem_sigma.mp h with ⟨_, hfx⟩
                  rcases (Finset.mem_filter.mp hfx).right with ⟨hanc, hcons⟩
                  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons⟩, ?_⟩
                  exact Sigma.ext hanc HEq.rfl
              have hCons_lt : ConsLeaves.card < N - e := by
                by_contra hge; push Not at hge
                apply hnotBad
                refine ⟨foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩, hfk, ?_⟩
                have hself : wtAgree (nodeWeight fam f₀ prover α k le_rfl)
                    (foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩)
                    (foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩) =
                    ∑ y : fam.Dom ⟨k, Nat.lt_succ_self k⟩,
                      nodeWeight fam f₀ prover α k le_rfl y := by
                  simp only [wtAgree, Finset.filter_true]
                rw [hself, ← hCons_sum]
                exact hge
              have hCons_le : ConsLeaves.card ≤ N - (e + 1) := by omega
              have hsub_q : Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc) ⊆
                  Fintype.piFinset (fun _ : Fin t => ConsLeaves) := by
                intro qs hqs
                refine Fintype.mem_piFinset.mpr
                  (fun ℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                intro j _
                exact (hAcc (α, qs) (Finset.mem_filter.mp hqs).right).right ℓ j
              calc (Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc)).card
                  ≤ (Fintype.piFinset (fun _ : Fin t => ConsLeaves)).card :=
                      Finset.card_le_card hsub_q
                _ = ConsLeaves.card ^ t := by rw [Fintype.card_piFinset_const]
                _ ≤ (N - (e + 1)) ^ t := Nat.pow_le_pow_left hCons_le t
            · have hemp : Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro qs hqs
                exact hfk (hAcc (α, qs) (Finset.mem_filter.mp hqs).right).left
              rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        _ = (Finset.univ \ BadAlpha).card * (N - (e + 1)) ^ t := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q ^ k * (N - (e + 1)) ^ t := by
            refine Nat.mul_le_mul_right _ ?_
            have hle := Finset.card_le_univ (Finset.univ \ BadAlpha)
            rwa [Fintype.card_fun, Fintype.card_fin] at hle
  have hreal_nat : (Acc.card : ℝ) ≤
      (BadAlpha.card : ℝ) * (N : ℝ) ^ t + (q : ℝ) ^ k * ((N - (e + 1) : ℕ) : ℝ) ^ t := by
    exact_mod_cast hAcc_le_nat
  have hpow_k : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hterm1 : (BadAlpha.card : ℝ) * (N : ℝ) ^ t / ((q : ℝ) ^ k * (N : ℝ) ^ t) ≤
      (k : ℝ) * foldMcaBound N δ e s / (q : ℝ) := by
    rw [div_le_iff₀ hden_pos,
      show ((k : ℝ) * foldMcaBound N δ e s / (q : ℝ)) * ((q : ℝ) ^ k * (N : ℝ) ^ t) =
        ((k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1)) * (N : ℝ) ^ t by
          rw [hpow_k]; field_simp [hq_pos.ne']]
    exact mul_le_mul_of_nonneg_right hBadAlpha_le (pow_pos hN_pos t).le
  have hterm2 : (q : ℝ) ^ k * ((N - (e + 1) : ℕ) : ℝ) ^ t / ((q : ℝ) ^ k * (N : ℝ) ^ t) =
      (1 - ((e + 1 : ℕ) : ℝ) / N) ^ t := by
    rw [show 1 - ((e + 1 : ℕ) : ℝ) / N = ((N - (e + 1) : ℕ) : ℝ) / N by
      rw [Nat.cast_sub (by omega : e + 1 ≤ N)]; field_simp [hN_pos.ne'], div_pow]
    field_simp [(pow_pos hq_pos k).ne', (pow_pos hN_pos t).ne']
  calc (Acc.card : ℝ) / ((q : ℝ) ^ k * (N : ℝ) ^ t)
      ≤ ((BadAlpha.card : ℝ) * (N : ℝ) ^ t + (q : ℝ) ^ k * ((N - (e + 1) : ℕ) : ℝ) ^ t) /
          ((q : ℝ) ^ k * (N : ℝ) ^ t) :=
        div_le_div_of_nonneg_right hreal_nat hden_pos.le
    _ = (BadAlpha.card : ℝ) * (N : ℝ) ^ t / ((q : ℝ) ^ k * (N : ℝ) ^ t) +
          (q : ℝ) ^ k * ((N - (e + 1) : ℕ) : ℝ) ^ t / ((q : ℝ) ^ k * (N : ℝ) ^ t) :=
        add_div _ _ _
    _ ≤ (1 - ((e + 1 : ℕ) : ℝ) / N) ^ t + (k : ℝ) * foldMcaBound N δ e s / (q : ℝ) := by
        linarith

end Cslib.Code.LinearCodeIOPP
