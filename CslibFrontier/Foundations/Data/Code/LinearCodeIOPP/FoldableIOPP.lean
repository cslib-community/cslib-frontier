/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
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
form a bounded integer weight function capped by `s^(r + 1)` with total capacity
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

/-- Slicing cardinality identity for `S ⊆ (Fin k → F)` along a single coordinate `r : Fin k`. -/
private lemma card_eq_sum_patch_coord {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (r : Fin k) (S : Finset (Fin k → F)) :
    S.card = ∑ ρ : {j : Fin k // j ≠ r} → F,
      (Finset.univ.filter (fun β : F =>
        (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ S)).card := by
  let e : (({j : Fin k // j ≠ r} → F) × F) ≃ (Fin k → F) :=
    { toFun := fun p j => if h : j = r then p.2 else p.1 ⟨j, h⟩
      invFun := fun α => (fun j => α j.val, α r)
      left_inv := fun ⟨ρ, β⟩ => by
        refine Prod.ext ?_ (by simp only [↓reduceDIte])
        ext j
        simp only [j.property, ↓reduceDIte]
      right_inv := fun α => by
        ext j
        by_cases hj : j = r
        · subst hj
          simp only [↓reduceDIte]
        · simp only [hj, ↓reduceDIte] }
  exact card_eq_sum_equiv_slice e S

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
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    ring
  have hr2 : ((s - 1 : ℕ) : ℝ) + 2 = (s : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    ring
  have hpow_eq : s - 1 + 2 = s + 1 := by omega
  have hBN_real : (B : ℝ) * (n : ℝ) = (N : ℝ) := by exact_mod_cast hBN
  have hα_eq : ((N - e : ℕ) : ℝ) / ((B : ℝ) * (n : ℝ)) = 1 - (e : ℝ) / (N : ℝ) := by
    rw [hBN_real, ← one_sub_natDiv_eq_sub_div hN (le_of_lt he)]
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
    dsimp only [a, b]
    ring
  have hnum2 :
      2 * δ * ((s - 1 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) + 2 * (s : ℝ) * ((s : ℝ) + 1) =
        a * δ + b := by
    dsimp only [a, b]
    ring
  have hden1 : (1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ') = δ' - c := by
    dsimp only [c]
    ring
  have hden2 : (1 - (e : ℝ) / N) ^ (s + 1) - (1 - δ) = δ - c := by
    dsimp only [c]
    ring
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
    dsimp only [c]
    linarith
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
      rwa [Fintype.card_prod, Fintype.card_fin] at heq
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
        ?_ (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).right) ?_
      · intro x hx
        have hpar : (fam.fiberEquiv ⟨r, hr'⟩
            (ancestorNode fam ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ x)).fst = y := by
          simpa only [ancestorNode, parentNode] using (Finset.mem_filter.mp hx).right
        refine Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [← hpar]
        exact ((fam.fiberEquiv ⟨r, hr'⟩).symm_apply_apply _).symm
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
    hpre i (lt_of_lt_of_le hi (Nat.succ_le_of_lt hj)))
  have h2 := foldOracleAt_eq_of_prefix fam f₀ prover j.castSucc (fun i hi =>
    hpre i (lt_trans hi hj))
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
    (α : Fin k → F) (r : ℕ) (hr : r ≤ k) (y : fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun x : fam.Dom 0 =>
    ancestorNode fam ⟨r, Nat.lt_succ_of_le hr⟩ x = y ∧ leafConsistent fam f₀ prover α r x)).card

/-- Good-state predicate at folding level `r ≤ k`: the level-`r` prover oracle agrees with some
level-`r` codeword on consistent-leaf weight at least `|Dom 0| - e`. -/
private def goodFoldState {F : Type*} [Field F] [DecidableEq F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (e r : ℕ) (hr : r ≤ k) (α : Fin k → F) : Prop :=
  ∃ c ∈ fam.code ⟨r, Nat.lt_succ_of_le hr⟩,
    Fintype.card (fam.Dom 0) - e ≤
      wtAgree (nodeWeight fam f₀ prover α r hr)
        (foldOracleAt fam f₀ prover α ⟨r, Nat.lt_succ_of_le hr⟩) c

/-- Aggregated parent weight at level `r + 1`, summing `nodeWeight` over the `s` children in the
fiber of `y`. -/
private noncomputable def parentWeight {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : Fin k) (y : fam.Dom r.succ) : ℕ :=
  ∑ a : Fin s, nodeWeight fam f₀ prover α r.val (le_of_lt r.isLt) ((fam.fiberEquiv r).symm (y, a))

private lemma nodeWeight_zero {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) :
    nodeWeight fam f₀ prover α 0 (Nat.zero_le k) = fun _ => 1 := by
  classical
  ext x
  let x0 : fam.Dom 0 := x
  have hfeq : Finset.univ.filter (fun z : fam.Dom 0 =>
      ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ z = x0 ∧
      leafConsistent fam f₀ prover α 0 z) = {x0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ancestorNode]
    exact ⟨fun h => h.left, fun h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  change (Finset.univ.filter (fun z : fam.Dom 0 =>
    ancestorNode fam ⟨0, Nat.zero_lt_succ k⟩ z = x0 ∧
    leafConsistent fam f₀ prover α 0 z)).card = 1
  rw [hfeq, Finset.card_singleton]

private lemma not_goodFoldState_zero {F : Type*} [Field F] [DecidableEq F] {s k e : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (hfar : ∀ c ∈ fam.code 0, e < hammingDist f₀ c) (α : Fin k → F) :
    ¬ goodFoldState fam f₀ prover e 0 (Nat.zero_le k) α := by
  rintro ⟨c, hcC, hagr⟩
  let c0 : fam.Dom 0 → F := c
  have hwt : wtAgree (nodeWeight fam f₀ prover α 0 (Nat.zero_le k))
      (foldOracleAt fam f₀ prover α ⟨0, Nat.zero_lt_succ k⟩) c =
      wtAgree (fun _ : fam.Dom 0 => 1) f₀ c0 := by
    rw [nodeWeight_zero]
    rfl
  have hcompl := wtAgree_one_add_hammingDist f₀ c0
  rw [hwt] at hagr
  have hfc := hfar c0 hcC
  omega

private lemma parentWeight_le_pow {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) (r : Fin k) (y : fam.Dom r.succ) :
    parentWeight fam f₀ prover α r y ≤ s ^ (r.val + 1) := by
  classical
  calc parentWeight fam f₀ prover α r y
      ≤ ∑ _a : Fin s, s ^ r.val := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        rw [← card_descendants_eq_pow fam r.val (le_of_lt r.isLt) ((fam.fiberEquiv r).symm (y, a))]
        refine Finset.card_le_card (fun x hx => ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).right.left⟩
    _ = s ^ (r.val + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']

/-- Unfolding a level-`(r + 1)` correlated-agreement codeword tuple contradicts
`¬ goodFoldState r`. -/
private lemma not_corrAgree_of_not_goodFoldState {F : Type*} [Field F] [DecidableEq F]
    {s k e : ℕ} (hs : 2 ≤ s) (fam : FoldableCodeFamily F s k)
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) (α₀ : Fin k → F) (r : Fin k)
    (hnotG0 : ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α₀)
    (v : Fin ((s - 1) + 1) → fam.Dom r.succ → F) :
    let e_s : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
    let f_r := foldOracleAt fam f₀ prover α₀ r.castSucc
    ¬ IsCorrAgreeWt (fam.code r.succ) (parentWeight fam f₀ prover α₀ r)
      (Fintype.card (fam.Dom 0) - e) (fun a => fiberDecomp fam r f_r (e_s a)) v := by
  classical
  intro e_s f_r hv
  apply hnotG0
  let v_s : Fin s → fam.Dom r.succ → F := fun a => v (e_s.symm a)
  let c_unfold : fam.Dom r.castSucc → F := fun x =>
    (fam.butterfly r (fam.fiberEquiv r x).fst).symm
      (fun a => v_s a (fam.fiberEquiv r x).fst) (fam.fiberEquiv r x).snd
  refine ⟨c_unfold, fam.unfold_mem r v_s (fun a => hv.left (e_s.symm a)), ?_⟩
  let D' := Finset.univ.filter
    (fun y : fam.Dom r.succ => ∀ a : Fin ((s - 1) + 1), fiberDecomp fam r f_r (e_s a) y = v a y)
  have hchild_eq : ∀ y ∈ D', ∀ b : Fin s,
      f_r ((fam.fiberEquiv r).symm (y, b)) = c_unfold ((fam.fiberEquiv r).symm (y, b)) := by
    intro y hy b
    have hbfly_eq : fam.butterfly r y (fun b' => f_r ((fam.fiberEquiv r).symm (y, b'))) =
        fun a => v_s a y := funext fun a => by
      simpa only [v_s, fiberDecomp, Equiv.apply_symm_apply] using
        (Finset.mem_filter.mp hy).right (e_s.symm a)
    have hinv := congr_arg (fam.butterfly r y).symm hbfly_eq
    rw [LinearEquiv.symm_apply_apply] at hinv
    simpa only [c_unfold, Equiv.apply_symm_apply] using congr_fun hinv b
  have hsum_le : ∑ y ∈ D', parentWeight fam f₀ prover α₀ r y ≤
      wtAgree (nodeWeight fam f₀ prover α₀ r.val (le_of_lt r.isLt)) f_r c_unfold := by
    unfold parentWeight wtAgree
    have h1 : ∑ y ∈ D', ∑ b : Fin s,
          nodeWeight fam f₀ prover α₀ r.val (le_of_lt r.isLt) ((fam.fiberEquiv r).symm (y, b)) =
        ∑ x ∈ (D' ×ˢ (Finset.univ : Finset (Fin s))).image (fam.fiberEquiv r).symm,
          nodeWeight fam f₀ prover α₀ r.val (le_of_lt r.isLt) x := by
      rw [Finset.sum_image (fun _ _ _ _ h => (fam.fiberEquiv r).symm.injective h),
        Finset.sum_product]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => Nat.zero_le _)
    rcases Finset.mem_image.mp hx with ⟨⟨y, b⟩, hyb, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hchild_eq y (Finset.mem_product.mp hyb).left b⟩
  exact (by convert hv.right : Fintype.card (fam.Dom 0) - e ≤ ∑ y ∈ D', _).trans hsum_le

/-- Level-`(r + 1)` consistent-leaf agreement with `c` is bounded above by the aggregated
`parentWeight` agreement of `foldWord fam r f_r β` with `c`. -/
private lemma wtAgree_nodeWeight_succ_le {F : Type*} [Field F] [DecidableEq F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α₀ α : Fin k → F) (r : Fin k)
    (hpre : ∀ j : Fin k, j.val < r.val → α j = α₀ j) (c : fam.Dom r.succ → F) :
    wtAgree (nodeWeight fam f₀ prover α (r.val + 1) r.isLt)
      (foldOracleAt fam f₀ prover α r.succ) c ≤
      wtAgree (parentWeight fam f₀ prover α₀ r)
        (foldWord fam r (foldOracleAt fam f₀ prover α₀ r.castSucc) (α r)) c := by
  classical
  set f_r := foldOracleAt fam f₀ prover α₀ r.castSucc
  unfold wtAgree
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum (fun y _ => ?_)
  by_cases h1 : foldOracleAt fam f₀ prover α r.succ y = c y
  · simp only [h1, ↓reduceIte]
    by_cases h2 : foldWord fam r f_r (α r) y = c y
    · simp only [h2, ↓reduceIte]
      unfold parentWeight
      unfold nodeWeight
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun x => ⟨(fam.fiberEquiv r (ancestorNode fam r.castSucc x)).snd, x⟩) ?_
        (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).right)
      intro x hx
      rcases (Finset.mem_filter.mp hx).right with ⟨hanc, hcons⟩
      refine Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · have hpar : (fam.fiberEquiv r (ancestorNode fam r.castSucc x)).fst = y := by
          rcases r with ⟨rval, hrval⟩
          simpa only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, ancestorNode, parentNode]
            using hanc
        rw [← hpar]
        exact ((fam.fiberEquiv r).symm_apply_apply _).symm
      · rw [← leafConsistent_iff_of_prefix fam f₀ prover hpre x]
        exact fun j hj => hcons j (Nat.lt_succ_of_lt hj)
    · have hzero : nodeWeight fam f₀ prover α (r.val + 1) r.isLt y = 0 := by
        unfold nodeWeight
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ ⟨hanc, hcons⟩
        have hstep_r := hcons r (Nat.lt_succ_self r.val)
        have hfor_eq : foldOracleAt fam f₀ prover α r.castSucc = f_r :=
          foldOracleAt_eq_of_prefix fam f₀ prover r.castSucc hpre
        have hanc' : ancestorNode fam r.succ x = y := hanc
        rw [hanc', hfor_eq, h1] at hstep_r
        exact h2 hstep_r.symm
      rw [hzero]
      exact Nat.zero_le _
  · simp only [h1, ↓reduceIte]
    exact Nat.zero_le _

/-- Per-fiber MCA bound: fixing all challenges outside round `r`, at most `foldMcaBound N δ e s`
values of `α r` trigger a bad jump from `¬ goodFoldState r` to `goodFoldState (r + 1)`. -/
private lemma card_jump_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k e d_r : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hδ0 : 0 < δ) (fam : FoldableCodeFamily F s k)
    (hN : 0 < Fintype.card (fam.Dom 0)) (he : e < Fintype.card (fam.Dom 0))
    (r : Fin k) (hd_r_pos : 0 < d_r) (hd_r_le : d_r ≤ Fintype.card (fam.Dom r.succ))
    (hmin_r : (d_r : ℕ∞) ≤ minDist (fam.code r.succ : Set (fam.Dom r.succ → F)))
    (hδ_r : δ ≤ (d_r : ℝ) / (Fintype.card (fam.Dom r.succ) : ℝ))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card (fam.Dom 0)) ^ (s + 1) - (1 - δ))
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) (ρ : {j : Fin k // j ≠ r} → F) :
    open scoped Classical in
    ((Finset.univ.filter (fun β : F =>
      let α : Fin k → F := fun j => if h : j = r then β else ρ ⟨j, h⟩
      ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)).card : ℝ) ≤
      foldMcaBound (Fintype.card (fam.Dom 0)) δ e s := by
  classical
  set N := Fintype.card (fam.Dom 0)
  let patch : F → (Fin k → F) := fun β j => if h : j = r then β else ρ ⟨j, h⟩
  set Sρ := Finset.univ.filter (fun β : F =>
    ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) (patch β) ∧
      goodFoldState fam f₀ prover e (r.val + 1) r.isLt (patch β))
  by_cases hSρ_emp : Sρ = ∅
  · rw [hSρ_emp, Finset.card_empty, Nat.cast_zero]
    unfold foldMcaBound
    positivity
  obtain ⟨β₀, hβ₀⟩ := Finset.ne_empty_iff_nonempty.mp hSρ_emp
  let α₀ := patch β₀
  have hpre_eq : ∀ β : F, ∀ j : Fin k, j.val < r.val → patch β j = α₀ j := fun β j hj => by
    have hne : j ≠ r := fun h => by
      subst h
      omega
    simp only [patch, α₀, hne, ↓reduceDIte]
  have hBN : s ^ (r.val + 1) * Fintype.card (fam.Dom r.succ) = N :=
    (card_dom_eq_pow_mul fam (r.val + 1) r.isLt).symm
  have hn_r_pos : 0 < Fintype.card (fam.Dom r.succ) := by
    by_contra h0
    push Not at h0
    have : Fintype.card (fam.Dom r.succ) = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, mul_zero] at hBN
    omega
  let e_s : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
  let f_r := foldOracleAt fam f₀ prover α₀ r.castSucc
  let u_fold : Fin ((s - 1) + 1) → fam.Dom r.succ → F := fun a => fiberDecomp fam r f_r (e_s a)
  have hcurve_eq : ∀ β : F, curveEval u_fold β = foldWord fam r f_r β := fun β => funext fun y => by
    simp only [curveEval, u_fold, foldWord]
    exact Fintype.sum_equiv e_s _ _ (fun _ => rfl)
  have hno_corr := not_corrAgree_of_not_goodFoldState hs fam f₀ prover α₀ r
    (Finset.mem_filter.mp hβ₀).2.1
  have hSρ_prop : ∀ β ∈ Sρ, ∃ c ∈ fam.code r.succ,
      N - e ≤ wtAgree (parentWeight fam f₀ prover α₀ r) (curveEval u_fold β) c ∧
      ∀ v : Fin ((s - 1) + 1) → fam.Dom r.succ → F,
        IsCorrAgreeWt (fam.code r.succ) (parentWeight fam f₀ prover α₀ r) (N - e) u_fold v →
          c ≠ curveEval v β := by
    intro β hβ
    rcases (Finset.mem_filter.mp hβ).2.2 with ⟨c, hcC, hagr⟩
    refine ⟨c, hcC, ?_, fun v hv => absurd hv (hno_corr v)⟩
    rw [hcurve_eq β]
    have hpat_r : patch β r = β := by simp only [patch, ↓reduceDIte]
    have hstep := wtAgree_nodeWeight_succ_le fam f₀ prover α₀ (patch β) r (hpre_eq β) c
    rw [hpat_r] at hstep
    exact hagr.trans hstep
  have hη_r : 0 < (((N - e : ℕ) : ℝ) / ((s ^ (r.val + 1) : ℕ) * Fintype.card (fam.Dom r.succ))) ^
      ((s - 1) + 2) - (1 - (d_r : ℝ) / Fintype.card (fam.Dom r.succ)) := by
    have hBN_real :
        ((s ^ (r.val + 1) : ℕ) : ℝ) * (Fintype.card (fam.Dom r.succ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hBN
    rw [hBN_real, ← one_sub_natDiv_eq_sub_div hN (le_of_lt he), show s - 1 + 2 = s + 1 by omega]
    linarith
  have hthm1 := weighted_mca_curve_linear hn_r_pos hd_r_pos hd_r_le (by omega : 1 ≤ s - 1)
    (pow_pos (by omega : 0 < s) (r.val + 1)) (by omega) hmin_r
    (parentWeight fam f₀ prover α₀ r) (parentWeight_le_pow fam f₀ prover α₀ r) hη_r u_fold
    Sρ hSρ_prop
  exact hthm1.trans (curveMcaBound_le_foldMcaBound hs rfl hBN hN he hδ_r hη)

/-- Total jump-set cardinality bound at round `r`: summing `card_jump_fiber_le` over the `k - 1`
remaining challenges yields `|Jump r| ≤ foldMcaBound N δ e s * |F|^(k - 1)`. -/
private lemma card_jump_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k e d_r : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hδ0 : 0 < δ) (fam : FoldableCodeFamily F s k)
    (hN : 0 < Fintype.card (fam.Dom 0)) (he : e < Fintype.card (fam.Dom 0))
    (r : Fin k) (hd_r_pos : 0 < d_r) (hd_r_le : d_r ≤ Fintype.card (fam.Dom r.succ))
    (hmin_r : (d_r : ℕ∞) ≤ minDist (fam.code r.succ : Set (fam.Dom r.succ → F)))
    (hδ_r : δ ≤ (d_r : ℝ) / (Fintype.card (fam.Dom r.succ) : ℝ))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card (fam.Dom 0)) ^ (s + 1) - (1 - δ))
    (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam) :
    open scoped Classical in
    ((Finset.univ.filter (fun α : Fin k → F =>
      ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)).card : ℝ) ≤
      foldMcaBound (Fintype.card (fam.Dom 0)) δ e s * (Fintype.card F : ℝ) ^ (k - 1) := by
  classical
  set JumpR := Finset.univ.filter (fun α : Fin k → F =>
    ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
      goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)
  have hsum_real : (JumpR.card : ℝ) = ∑ ρ : {j : Fin k // j ≠ r} → F,
      ((Finset.univ.filter (fun β : F =>
        (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ JumpR)).card : ℝ) := by
    exact_mod_cast card_eq_sum_patch_coord r JumpR
  have hRest_card : Fintype.card ({j : Fin k // j ≠ r} → F) = (Fintype.card F) ^ (k - 1) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin]
    have huniq : Fintype.card {j : Fin k // j = r} = 1 := Fintype.card_unique
    rw [huniq]
  rw [hsum_real]
  calc ∑ ρ : {j : Fin k // j ≠ r} → F,
        ((Finset.univ.filter (fun β : F =>
          (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ JumpR)).card : ℝ)
      ≤ ∑ _ρ : {j : Fin k // j ≠ r} → F, foldMcaBound (Fintype.card (fam.Dom 0)) δ e s := by
        refine Finset.sum_le_sum (fun ρ _ => ?_)
        have hfeq : Finset.univ.filter (fun β : F =>
            (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ JumpR) =
            Finset.univ.filter (fun β : F =>
              let α : Fin k → F := fun j => if h : j = r then β else ρ ⟨j, h⟩
              ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
                goodFoldState fam f₀ prover e (r.val + 1) r.isLt α) := by
          ext β
          simp only [JumpR, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfeq]
        exact card_jump_fiber_le hs hδ0 fam hN he r hd_r_pos hd_r_le hmin_r hδ_r hη f₀ prover ρ
    _ = (Fintype.card ({j : Fin k // j ≠ r} → F) : ℝ) *
          foldMcaBound (Fintype.card (fam.Dom 0)) δ e s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = foldMcaBound (Fintype.card (fam.Dom 0)) δ e s * (Fintype.card F : ℝ) ^ (k - 1) := by
        rw [hRest_card, Nat.cast_pow, mul_comm]

private lemma badAlpha_subset_biUnion_jump {F : Type*} [Field F] [DecidableEq F]
    {s k e : ℕ} (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F)
    (prover : AdaptiveFoldProver fam)
    (hnotG0 : ∀ α, ¬ goodFoldState fam f₀ prover e 0 (Nat.zero_le k) α)
    (α : Fin k → F) (hGk : goodFoldState fam f₀ prover e k le_rfl α) :
    ∃ r : Fin k, ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
      goodFoldState fam f₀ prover e (r.val + 1) r.isLt α := by
  have hex : ∀ (m : ℕ) (hm : m ≤ k), goodFoldState fam f₀ prover e m hm α →
      ∃ r : Fin k, r.val < m ∧ ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α := by
    intro m
    induction m with
    | zero => exact fun _ hG0 => absurd hG0 (hnotG0 α)
    | succ m ih =>
      intro hm hGm1
      by_cases hGm : goodFoldState fam f₀ prover e m (Nat.le_of_succ_le hm) α
      · rcases ih (Nat.le_of_succ_le hm) hGm with ⟨r, hrm, h1, h2⟩
        exact ⟨r, Nat.lt_succ_of_lt hrm, h1, h2⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hGm, hGm1⟩
  rcases hex k le_rfl hGk with ⟨r, _, h1, h2⟩
  exact ⟨r, h1, h2⟩

private lemma card_consistentLeaves_eq_sum_nodeWeight {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k) (f₀ : fam.Dom 0 → F) (prover : AdaptiveFoldProver fam)
    (α : Fin k → F) :
    open scoped Classical in
    (Finset.univ.filter (fun x : fam.Dom 0 => leafConsistent fam f₀ prover α k x)).card =
      ∑ y : fam.Dom ⟨k, Nat.lt_succ_self k⟩, nodeWeight fam f₀ prover α k le_rfl y := by
  classical
  unfold nodeWeight
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => ⟨ancestorNode fam ⟨k, Nat.lt_succ_self k⟩ x, x⟩)
    (fun x hx => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hx).right⟩⟩)
    (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).right) ?_
  rintro ⟨y, x⟩ h
  rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp h).right).right with ⟨hanc, hcons⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons⟩, Sigma.ext hanc HEq.rfl⟩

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
  let Jump : Fin k → Finset (Fin k → F) := fun r =>
    Finset.univ.filter (fun α =>
      ¬ goodFoldState fam f₀ prover e r.val (le_of_lt r.isLt) α ∧
        goodFoldState fam f₀ prover e (r.val + 1) r.isLt α)
  let BadAlpha : Finset (Fin k → F) := Finset.univ.filter (goodFoldState fam f₀ prover e k le_rfl)
  have hBadAlpha_sub : BadAlpha ⊆ (Finset.univ : Finset (Fin k)).biUnion Jump := by
    intro α hα
    obtain ⟨r, h1, h2⟩ := badAlpha_subset_biUnion_jump fam f₀ prover
      (not_goodFoldState_zero fam f₀ prover hfar) α (Finset.mem_filter.mp hα).right
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have hBadAlpha_le : (BadAlpha.card : ℝ) ≤ (k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by
    have hnat : BadAlpha.card ≤ ∑ r : Fin k, (Jump r).card :=
      (Finset.card_le_card hBadAlpha_sub).trans Finset.card_biUnion_le
    calc (BadAlpha.card : ℝ)
        ≤ ∑ r : Fin k, ((Jump r).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _r : Fin k, (foldMcaBound N δ e s * (q : ℝ) ^ (k - 1)) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rcases hdist r with ⟨d_r, hd_r_pos, hd_r_le, hmin_r, hδ_r⟩
          exact card_jump_le hs hδ0 fam hN he r hd_r_pos hd_r_le hmin_r hδ_r hη f₀ prover
      _ = (k : ℝ) * foldMcaBound N δ e s * (q : ℝ) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hAcc_le_nat : Acc.card ≤ BadAlpha.card * N ^ t + q ^ k * (N - (e + 1)) ^ t := by
    have htail := card_acc_le_bad_add_good_pow (M := N - (e + 1)) Acc BadAlpha (fun α hα => by
      have hnotBad : ¬ goodFoldState fam f₀ prover e k le_rfl α := fun hG =>
        hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)
      by_cases hfk : foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩ ∈
          fam.code ⟨k, Nat.lt_succ_self k⟩
      · let ConsLeaves :=
          Finset.univ.filter (fun x : fam.Dom 0 => leafConsistent fam f₀ prover α k x)
        have hCons_sum := card_consistentLeaves_eq_sum_nodeWeight fam f₀ prover α
        have hCons_le : ConsLeaves.card ≤ N - (e + 1) := by
          by_contra hgt
          push Not at hgt
          apply hnotBad
          refine ⟨foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩, hfk, ?_⟩
          have hself : wtAgree (nodeWeight fam f₀ prover α k le_rfl)
              (foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩)
              (foldOracleAt fam f₀ prover α ⟨k, Nat.lt_succ_self k⟩) =
              ∑ y : fam.Dom ⟨k, Nat.lt_succ_self k⟩, nodeWeight fam f₀ prover α k le_rfl y := by
            simp only [wtAgree, Finset.filter_true]
          rw [hself, ← hCons_sum]
          change N - e ≤ ConsLeaves.card
          omega
        exact card_filter_pi_le_pow _ ConsLeaves hCons_le (fun qs hqs ℓ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j _ => (hAcc (α, qs) hqs).right ℓ j⟩)
      · have hemp : Finset.univ.filter (fun qs : Fin t → fam.Dom 0 => (α, qs) ∈ Acc) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr (fun qs hqs =>
            hfk (hAcc (α, qs) (Finset.mem_filter.mp hqs).right).left)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _)
    simpa only [Fintype.card_fun, Fintype.card_fin] using htail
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
          rw [hpow_k]
          field_simp [hq_pos.ne']]
    exact mul_le_mul_of_nonneg_right hBadAlpha_le (pow_pos hN_pos t).le
  have hterm2 : (q : ℝ) ^ k * ((N - (e + 1) : ℕ) : ℝ) ^ t / ((q : ℝ) ^ k * (N : ℝ) ^ t) =
      (1 - ((e + 1 : ℕ) : ℝ) / N) ^ t := by
    rw [one_sub_natDiv_eq_sub_div hN (by omega), div_pow]
    field_simp [(pow_pos hq_pos k).ne', (pow_pos hN_pos t).ne']
  have hdiv := div_le_div_of_nonneg_right hreal_nat hden_pos.le
  rw [add_div] at hdiv
  linarith

end Cslib.Code.LinearCodeIOPP
