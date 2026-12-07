/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Core Elementary Step for Deterministic Weighted-Max Spread Plucking (`WPluck`)

Implements the local pruning operator `pruneFamily`, basic closure properties of `IsUnspread`,
and the elementary spread-plucking step `exists_wpluck_step` for deterministic locally-pruned
weighted-max spread plucking (`WPluck`), extending set-system plucking [CavalarKumarRossman2022]
to real-valued tropical weighted-max families in the monotone real circuit framework
[Razborov1985], [Pudlak1997].

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.pruneFamily`: removes dominated sets `T` admitting a proper
  subset `K ⊂ T` with `α_K ≥ α_T`, preserving `WeightedFamily.eval` identically.
* `Cslib.Circuits.Monotone.RealWPluck.StepData`: certificate for a single elementary `WPluck`
  step, recording the before/after pruned families, plucked core, `r`-spread link family,
  threshold weight, strict potential drop, and threshold-monotonicity invariants.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.isUnspread_subset`,
  `Cslib.Circuits.Monotone.RealWPluck.isUnspread_empty`: downward closure and empty-family
  base case for `IsUnspread`.
* `Cslib.Circuits.Monotone.RealWPluck.pruneFamily_isPruned`,
  `Cslib.Circuits.Monotone.RealWPluck.pruneFamily_eval`,
  `Cslib.Circuits.Monotone.RealWPluck.pruneFamily_potential_le`: correctness and non-increasing
  potential of `pruneFamily`.
* `Cslib.Circuits.Monotone.RealWPluck.exists_wpluck_step`: every pruned weighted family of width
  `≤ ℓ` that is not `r`-unspread (`r ≥ 2`) admits an elementary `WPluck` step strictly decreasing
  `familyPotential`.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds for the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

/-- Any subfamily of an `r`-unspread family of width `≤ ℓ` is again `r`-unspread. -/
theorem isUnspread_subset {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    {D₁ D₂ : Finset (Finset U)} (hsub : D₁ ⊆ D₂) (h₂ : IsUnspread r ℓ D₂) :
    IsUnspread r ℓ D₁ := by
  obtain ⟨h₂w, h₂c⟩ := h₂
  refine ⟨fun T hT => h₂w T (hsub hT), fun K s hKs hsℓ => ?_⟩
  have hf : D₁.filter (fun T => T.card = s ∧ K ⊆ T) ⊆
      D₂.filter (fun T => T.card = s ∧ K ⊆ T) :=
    Finset.filter_subset_filter _ hsub
  have hc : ((D₁.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) ≤
      ((D₂.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hf
  exact lt_of_le_of_lt hc (h₂c K s hKs hsℓ)

/-- The empty family is `r`-unspread for every `r > 0` and width bound `ℓ`. -/
theorem isUnspread_empty {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    IsUnspread r ℓ (∅ : Finset (Finset U)) := by
  refine ⟨fun T hT => absurd hT (Finset.notMem_empty T), fun K s _ _ => ?_⟩
  simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
  exact pow_pos hr _

/-- Local pruning operator removing every `T ∈ F.dom` dominated by a proper subset `K ⊂ T`
in `F.dom` with `F.weight K ≥ F.weight T`. -/
@[expose] noncomputable def pruneFamily {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    WeightedFamily U where
  dom := open Classical in
    F.dom.filter (fun T => ∀ K ∈ F.dom, K ⊂ T → F.weight K < F.weight T)
  empty_mem := by
    classical
    refine Finset.mem_filter.mpr ⟨F.empty_mem, fun K _ hK => ?_⟩
    have hlt := Finset.card_lt_card hK
    simp only [Finset.card_empty] at hlt
    omega
  weight := F.weight

/-- Pruning only removes sets from `F.dom`. -/
theorem pruneFamily_dom_sub {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    (pruneFamily F).dom ⊆ F.dom := by
  classical
  exact Finset.filter_subset _ F.dom

/-- The output of `pruneFamily` is always pruned. -/
theorem pruneFamily_isPruned {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    (pruneFamily F).IsPruned := by
  classical
  intro K hK T hT hKT
  have hKdom : K ∈ F.dom := pruneFamily_dom_sub F hK
  obtain ⟨_, hTp⟩ := Finset.mem_filter.mp hT
  exact hTp K hKdom hKT

/-- Pruning never increases the total-size potential `familyPotential`. -/
theorem pruneFamily_potential_le {U : Type*} [DecidableEq U] (F : WeightedFamily U) :
    familyPotential (pruneFamily F).dom ≤ familyPotential F.dom :=
  Finset.sum_le_sum_of_subset (pruneFamily_dom_sub F)

/-- Pruning preserves the evaluated weighted-max function `WeightedFamily.eval` identically. -/
theorem pruneFamily_eval {U : Type*} [DecidableEq U] (F : WeightedFamily U) (x : Finset U) :
    (pruneFamily F).eval x = F.eval x := by
  classical
  apply le_antisymm
  · unfold WeightedFamily.eval
    refine Finset.sup'_le _ _ fun T hT => ?_
    obtain ⟨hTp, hTx⟩ := Finset.mem_filter.mp hT
    exact Finset.le_sup' F.weight (Finset.mem_filter.mpr ⟨pruneFamily_dom_sub F hTp, hTx⟩)
  · have hbound : ∀ T ∈ F.dom, T ⊆ x → F.weight T ≤ (pruneFamily F).eval x := by
      intro T
      induction hc : T.card using Nat.strong_induction_on generalizing T with
      | _ m ih =>
        intro hT hTx
        by_cases hp : ∀ K ∈ F.dom, K ⊂ T → F.weight K < F.weight T
        · have hTp : T ∈ (pruneFamily F).dom := Finset.mem_filter.mpr ⟨hT, hp⟩
          exact Finset.le_sup' (pruneFamily F).weight (Finset.mem_filter.mpr ⟨hTp, hTx⟩)
        · push Not at hp
          obtain ⟨K, hKdom, hKT, hle⟩ := hp
          have hKcard : K.card < m := by rw [← hc]; exact Finset.card_lt_card hKT
          exact le_trans hle
            (ih K.card hKcard K rfl hKdom (Finset.Subset.trans (le_of_lt hKT) hTx))
    unfold WeightedFamily.eval
    refine Finset.sup'_le _ _ fun T hT => ?_
    obtain ⟨hTdom, hTx⟩ := Finset.mem_filter.mp hT
    exact hbound T hTdom hTx

private theorem exists_sorted_list {U : Type*}
    (s : Finset (Finset U)) (w : Finset U → ℝ) :
    ∃ L : List (Finset U), L.Nodup ∧ (∀ T, T ∈ L ↔ T ∈ s) ∧
      L.Pairwise (fun A B => w B ≤ w A) := by
  classical
  induction hn : s.card generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil⟩
    intro T
    simp only [List.not_mem_nil, Finset.notMem_empty]
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s w hne
    have hcard : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    obtain ⟨L', hnd', hmem', hpw'⟩ := ih (s.erase m) hcard
    refine ⟨m :: L', ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hmL => ?_, hnd'⟩
      exact (Finset.notMem_erase m s) ((hmem' m).mp hmL)
    · intro T
      simp only [List.mem_cons, hmem', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hTs⟩)
        · exact hm_mem
        · exact hTs
      · intro hTs
        by_cases hTm : T = m
        · exact Or.inl hTm
        · exact Or.inr ⟨hTm, hTs⟩
    · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, hpw'⟩
      have hBs : B ∈ s := Finset.mem_of_mem_erase ((hmem' B).mp hB)
      exact hm_max B hBs

private def initSeg {U : Type*} [DecidableEq U] (L : List (Finset U)) (m : ℕ) :
    Finset (Finset U) :=
  (L.take m).toFinset

private theorem initSeg_zero {U : Type*} [DecidableEq U] (L : List (Finset U)) :
    initSeg L 0 = ∅ := by
  simp only [initSeg, List.take_zero, List.toFinset_nil]

private theorem initSeg_length {U : Type*} [DecidableEq U] (L : List (Finset U)) :
    initSeg L L.length = L.toFinset := by
  simp only [initSeg, List.take_length]

private theorem initSeg_succ {U : Type*} [DecidableEq U] (L : List (Finset U))
    (m : ℕ) (hm : m < L.length) :
    initSeg L (m + 1) = insert L[m] (initSeg L m) := by
  unfold initSeg
  rw [← List.take_append_getElem (l := L) (i := m) hm]
  ext T
  simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_singleton, or_comm]

private theorem mem_take_iff_idx {α : Type*} :
    ∀ (L : List α) (m : ℕ) (x : α),
      x ∈ L.take m ↔ ∃ (k : ℕ) (hk : k < L.length), k < m ∧ L[k] = x
  | [], _, _ => by
    simp only [List.take_nil, List.not_mem_nil, false_iff, not_exists]
    intro k hk
    exact absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by
    simp only [List.take_zero, List.not_mem_nil, Nat.not_lt_zero, false_and, exists_false]
  | _ :: t, m + 1, x => by
    simp only [List.take_succ_cons, List.mem_cons, mem_take_iff_idx t m x]
    constructor
    · rintro (rfl | ⟨k, hk, hkm, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, Nat.succ_lt_succ hkm, rfl⟩
    · rintro ⟨k, hk, hkm, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k' => exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, Nat.lt_of_succ_lt_succ hkm, rfl⟩

private theorem pairwise_getElem_le {U : Type*} {L : List (Finset U)} {w : Finset U → ℝ}
    (hpw : L.Pairwise (fun A B => w B ≤ w A))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    w L[j] ≤ w L[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt

/-- Data and invariants for a single elementary `WPluck` spread-plucking step from `famBefore`
to `famAfter`. -/
structure StepData (U : Type*) [DecidableEq U] (ℓ : ℕ) (r : ℝ) where
  /-- Pruned weighted family before the step. -/
  famBefore : WeightedFamily U
  /-- Pruned weighted family after plucking `core` at threshold `theta`. -/
  famAfter : WeightedFamily U
  /-- Plucked core `K` of cardinality `< ℓ`. -/
  core : Finset U
  /-- Nonempty `r`-spread link family `H` on `U \ core`. -/
  link : Finset (Finset U)
  /-- Uniform cardinality `t ∈ [1, ℓ - |core|]` of sets in `link`. -/
  linkSize : ℕ
  /-- Plucking threshold weight `θ`. -/
  theta : ℝ
  /-- `famBefore` is pruned. -/
  before_pruned : famBefore.IsPruned
  /-- `famAfter` is pruned. -/
  after_pruned : famAfter.IsPruned
  /-- Every set in `famBefore.dom` has size `≤ ℓ`. -/
  before_width : ∀ T ∈ famBefore.dom, T.card ≤ ℓ
  /-- Every set in `famAfter.dom` has size `≤ ℓ`. -/
  after_width : ∀ T ∈ famAfter.dom, T.card ≤ ℓ
  /-- Every set in `famAfter.dom` is a subset of some set in `famBefore.dom`. -/
  after_sub_before : ∀ T ∈ famAfter.dom, ∃ T₀ ∈ famBefore.dom, T ⊆ T₀
  /-- Strict potential decrease `Φ(famAfter) + 1 ≤ Φ(famBefore)`. -/
  pot_drop : familyPotential famAfter.dom + 1 ≤ familyPotential famBefore.dom
  /-- Pointwise non-decreasing evaluation (zero downward error). -/
  step_mono : ∀ x, famBefore.eval x ≤ famAfter.eval x
  /-- The plucked core has size `< ℓ`. -/
  core_card_lt : core.card < ℓ
  /-- The link size is at least `1`. -/
  linkSize_ge : 1 ≤ linkSize
  /-- The link size satisfies `linkSize ≤ ℓ - |core|`. -/
  linkSize_le : linkSize ≤ ℓ - core.card
  /-- Every link set `A ∈ link` is disjoint from `core`. -/
  link_disjoint : ∀ A ∈ link, Disjoint A core
  /-- Every link set `A ∈ link` has exact size `linkSize`. -/
  link_uniform : ∀ A ∈ link, A.card = linkSize
  /-- The link family `link` is `r`-spread of width `≤ linkSize`. -/
  link_spread : IsSpread r linkSize link
  /-- Any input `y` with strict upward error contains `core` and avoids all `A ∈ link`. -/
  step_upward : ∀ y, famBefore.eval y < famAfter.eval y → core ⊆ y ∧ ∀ A ∈ link, ¬ A ⊆ y
  /-- After the step, `famAfter` evaluates to at least `theta` on `core`. -/
  after_eval_core : theta ≤ famAfter.eval core
  /-- Witness superset `T ⊃ core` in `famBefore.dom` of weight exactly `theta`. -/
  exists_sup_theta : ∃ T ∈ famBefore.dom, core ⊂ T ∧ famBefore.weight T = theta
  /-- The strict superlevel set `{T ∈ famBefore.dom : theta < weight T}` is `r`-unspread. -/
  strict_gt_unspread :
    IsUnspread r ℓ (famBefore.dom.filter (fun T => theta < famBefore.weight T))
  /-- Minimality of `theta`: any threshold `θ₀` with `r`-unspread strict superlevel set satisfies
  `theta ≤ θ₀`. -/
  theta_le_of_unspread :
    ∀ θ₀, IsUnspread r ℓ (famBefore.dom.filter (fun T => θ₀ < famBefore.weight T)) → theta ≤ θ₀
  /-- Strict superlevel sets above `theta` in `famAfter` are unchanged from `famBefore`. -/
  gt_step_sub :
    ∀ T ∈ famAfter.dom, theta < famAfter.weight T →
      T ∈ famBefore.dom ∧ famAfter.weight T = famBefore.weight T

private theorem exists_min_unspread_prefix {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hrpos : 0 < r) (F : WeightedFamily U)
    (hnot : ¬ IsUnspread r ℓ F.dom) :
    ∃ P Pprev : Finset (Finset U), ∃ Tstar : Finset U,
      P = insert Tstar Pprev ∧ P ⊆ F.dom ∧ Tstar ∈ F.dom ∧
      ¬ IsUnspread r ℓ P ∧ IsUnspread r ℓ Pprev ∧
      (∀ T ∈ P, F.weight Tstar ≤ F.weight T) ∧
      IsUnspread r ℓ (F.dom.filter (fun T => F.weight Tstar < F.weight T)) ∧
      (∀ θ₀, IsUnspread r ℓ (F.dom.filter (fun T => θ₀ < F.weight T)) →
        F.weight Tstar ≤ θ₀) := by
  classical
  obtain ⟨L, _, hmemL, hpw⟩ := exists_sorted_list F.dom F.weight
  have hex_m : ∃ m : ℕ, m ≤ L.length ∧ ¬ IsUnspread r ℓ (initSeg L m) := by
    refine ⟨L.length, le_rfl, ?_⟩
    rw [initSeg_length]
    have hEq : L.toFinset = F.dom := by
      ext T
      simp only [List.mem_toFinset, hmemL]
    rw [hEq]
    exact hnot
  let mstar := Nat.find hex_m
  obtain ⟨hmstar_le, hmstar_not⟩ : mstar ≤ L.length ∧ ¬ IsUnspread r ℓ (initSeg L mstar) :=
    Nat.find_spec hex_m
  have hmstar_pos : 1 ≤ mstar := by
    by_contra h0
    have hm0 : mstar = 0 := by omega
    have h0u : IsUnspread r ℓ (initSeg L mstar) := by
      rw [hm0, initSeg_zero]
      exact isUnspread_empty hrpos
    exact hmstar_not h0u
  have hmprev_lt : mstar - 1 < L.length := by omega
  have hprev_unspread : IsUnspread r ℓ (initSeg L (mstar - 1)) := by
    have hmin := Nat.find_min hex_m (by omega : mstar - 1 < mstar)
    push Not at hmin
    exact hmin (by omega)
  let P := initSeg L mstar
  let Pprev := initSeg L (mstar - 1)
  let Tstar := L[mstar - 1]'hmprev_lt
  have hP_eq : P = insert Tstar Pprev := by
    have hsucc : mstar = (mstar - 1) + 1 := by omega
    dsimp only [P, Pprev, Tstar]
    conv_lhs => rw [hsucc]
    exact initSeg_succ L (mstar - 1) hmprev_lt
  have hP_sub_dom : P ⊆ F.dom := by
    intro T hT
    rw [← hmemL]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hT)
  have hTstar_dom : Tstar ∈ F.dom := (hmemL Tstar).mp (List.getElem_mem hmprev_lt)
  have hP_ge_theta : ∀ T ∈ P, F.weight Tstar ≤ F.weight T := by
    intro T hT
    have htake : T ∈ L.take mstar := List.mem_toFinset.mp hT
    obtain ⟨k, hk, hkm, rfl⟩ := (mem_take_iff_idx L mstar T).mp htake
    exact pairwise_getElem_le hpw hk hmprev_lt (by omega)
  have hgt_sub_prev : F.dom.filter (fun T => F.weight Tstar < F.weight T) ⊆ Pprev := by
    intro T hT
    obtain ⟨hTdom, hTgt⟩ := Finset.mem_filter.mp hT
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hmemL T).mpr hTdom)
    have hlt : k < mstar - 1 := by
      by_contra hge
      have hle : F.weight L[k] ≤ F.weight Tstar := pairwise_getElem_le hpw hmprev_lt hk (by omega)
      linarith
    exact List.mem_toFinset.mpr ((mem_take_iff_idx L (mstar - 1) _).mpr ⟨k, hk, hlt, rfl⟩)
  refine ⟨P, Pprev, Tstar, hP_eq, hP_sub_dom, hTstar_dom, hmstar_not, hprev_unspread,
    hP_ge_theta, isUnspread_subset hgt_sub_prev hprev_unspread, fun θ₀ hθ₀ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hPsub : P ⊆ F.dom.filter (fun T => θ₀ < F.weight T) := fun T hT =>
    Finset.mem_filter.mpr ⟨hP_sub_dom hT, lt_of_lt_of_le hlt (hP_ge_theta T hT)⟩
  exact hmstar_not (isUnspread_subset hPsub hθ₀)

private theorem exists_max_violating_core {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} {P Pprev : Finset (Finset U)} {Tstar : Finset U}
    (hP_eq : P = insert Tstar Pprev) (hP_width : ∀ T ∈ P, T.card ≤ ℓ)
    (hP_not : ¬ IsUnspread r ℓ P) (hprev : IsUnspread r ℓ Pprev) :
    ∃ K : Finset U, ∃ s : ℕ,
      K.card < s ∧ s ≤ ℓ ∧
      r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) ∧
      (∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
        ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card)) ∧
      Tstar ∈ P.filter (fun T => T.card = s ∧ K ⊆ T) := by
  classical
  have hex_viol : ∃ K : Finset U, ∃ s : ℕ, K.card < s ∧ s ≤ ℓ ∧
      r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) := by
    have hn := hP_not
    unfold IsUnspread at hn
    push Not at hn
    exact hn hP_width
  let validCard : Finset ℕ := (Finset.Icc 0 ℓ).filter (fun c =>
    ∃ K : Finset U, ∃ s : ℕ, K.card = c ∧ K.card < s ∧ s ≤ ℓ ∧
      r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ))
  have hvc_ne : validCard.Nonempty := by
    obtain ⟨K, s, hKs, hsℓ, hviol⟩ := hex_viol
    exact ⟨K.card, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
      K, s, rfl, hKs, hsℓ, hviol⟩⟩
  obtain ⟨cmax, hcmax_mem, hcmax_max⟩ := Finset.exists_max_image validCard id hvc_ne
  obtain ⟨_, K, s, hKcard, hKs, hsℓ, hviol⟩ := Finset.mem_filter.mp hcmax_mem
  have hK_max : ∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
      ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card) := by
    intro K' s' hKK' hK's' hs'ℓ
    by_contra hge
    push Not at hge
    have hmem : K'.card ∈ validCard :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
        K', s', rfl, hK's', hs'ℓ, hge⟩
    have hle : K'.card ≤ cmax := hcmax_max K'.card hmem
    omega
  have hTstar_G : Tstar ∈ P.filter (fun T => T.card = s ∧ K ⊆ T) := by
    by_contra hnotin
    have hGsub : P.filter (fun T => T.card = s ∧ K ⊆ T) ⊆
        Pprev.filter (fun T => T.card = s ∧ K ⊆ T) := by
      intro T hT
      obtain ⟨hTP, hTs, hKT⟩ := Finset.mem_filter.mp hT
      rw [hP_eq] at hTP
      rcases Finset.mem_insert.mp hTP with rfl | hTprev
      · exact absurd hT hnotin
      · exact Finset.mem_filter.mpr ⟨hTprev, hTs, hKT⟩
    have hle : ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) ≤
        ((Pprev.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hGsub
    linarith [hprev.right K s hKs hsℓ]
  exact ⟨K, s, hKs, hsℓ, hviol, hK_max, hTstar_G⟩

private noncomputable def pluckedFamily {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K : Finset U) (θ : ℝ) : WeightedFamily U where
  dom := open Classical in
    insert K (F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ)))
  empty_mem := by
    classical
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨F.empty_mem, ?_⟩)
    rintro ⟨hKempty, _⟩
    have hlt := Finset.card_lt_card hKempty
    simp only [Finset.card_empty] at hlt
    omega
  weight := fun T => if T = K then θ else F.weight T

private theorem pluckedFamily_isPruned {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (hpruned : F.IsPruned) (K : Finset U) (θ : ℝ)
    (hsub_K_lt : ∀ K' ∈ F.dom, K' ⊆ K → F.weight K' < θ) :
    (pluckedFamily F K θ).IsPruned := by
  classical
  intro A hA B hB hAB
  have hAB_ne : A ≠ B := ne_of_lt hAB
  by_cases hAK : A = K
  · subst hAK
    have hBK : B ≠ A := hAB_ne.symm
    rcases Finset.mem_insert.mp hB with hBeq | hB'
    · exact absurd hBeq hBK
    · obtain ⟨_, hnot_del⟩ := Finset.mem_filter.mp hB'
      have hgt : θ < F.weight B := by
        by_contra hle
        push Not at hle
        exact hnot_del ⟨hAB, hle⟩
      simpa only [pluckedFamily, hBK, ↓reduceIte] using hgt
  · have hAdom : A ∈ F.dom := by
      rcases Finset.mem_insert.mp hA with hAeq | hA'
      · exact absurd hAeq hAK
      · exact (Finset.mem_filter.mp hA').left
    by_cases hBK : B = K
    · subst hBK
      simpa only [pluckedFamily, hAK, ↓reduceIte] using hsub_K_lt A hAdom (le_of_lt hAB)
    · have hBdom : B ∈ F.dom := by
        rcases Finset.mem_insert.mp hB with hBeq | hB'
        · exact absurd hBeq hBK
        · exact (Finset.mem_filter.mp hB').left
      simpa only [pluckedFamily, hAK, hBK, ↓reduceIte] using hpruned A hAdom B hBdom hAB

private theorem pluckedFamily_pot_drop {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K Tstar : Finset U) (θ : ℝ)
    (hTstar_dom : Tstar ∈ F.dom) (hK_ssub : K ⊂ Tstar) (hTstar_w : F.weight Tstar = θ) :
    familyPotential (pluckedFamily F K θ).dom + 1 ≤ familyPotential F.dom := by
  classical
  have hfilt_sub :
      F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ)) ⊆ F.dom.erase Tstar := by
    intro T hT
    obtain ⟨hTdom, hkeep⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_erase.mpr ⟨?_, hTdom⟩
    rintro rfl
    exact hkeep ⟨hK_ssub, le_of_eq hTstar_w⟩
  have hpot1 : familyPotential (pluckedFamily F K θ).dom ≤
      K.card + familyPotential (F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ))) := by
    unfold familyPotential
    dsimp only [pluckedFamily]
    by_cases hKmem : K ∈ F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ))
    · rw [Finset.insert_eq_of_mem hKmem]; omega
    · rw [Finset.sum_insert hKmem]
  have hpot2 :
      familyPotential (F.dom.filter (fun T => ¬ (K ⊂ T ∧ F.weight T ≤ θ))) ≤
      familyPotential (F.dom.erase Tstar) :=
    Finset.sum_le_sum_of_subset hfilt_sub
  have hpot3 : familyPotential (F.dom.erase Tstar) + Tstar.card = familyPotential F.dom :=
    Finset.sum_erase_add F.dom Finset.card hTstar_dom
  have hcard_lt : K.card < Tstar.card := Finset.card_lt_card hK_ssub
  omega

private theorem pluckedFamily_mono {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (K : Finset U) (θ : ℝ)
    (hsub_K_lt : ∀ K' ∈ F.dom, K' ⊆ K → F.weight K' < θ) (x : Finset U) :
    F.eval x ≤ (pluckedFamily F K θ).eval x := by
  classical
  unfold WeightedFamily.eval
  refine Finset.sup'_le _ _ fun T hT => ?_
  obtain ⟨hTdom, hTx⟩ := Finset.mem_filter.mp hT
  by_cases hkeep : ¬ (K ⊂ T ∧ F.weight T ≤ θ)
  · have hTF' : T ∈ (pluckedFamily F K θ).dom :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hTdom, hkeep⟩)
    have hTfilt : T ∈ (pluckedFamily F K θ).dom.filter (fun S => S ⊆ x) :=
      Finset.mem_filter.mpr ⟨hTF', hTx⟩
    have hw : F.weight T ≤ (pluckedFamily F K θ).weight T := by
      dsimp only [pluckedFamily]
      split_ifs with hTK
      · subst hTK
        exact le_of_lt (hsub_K_lt T hTdom (Finset.Subset.refl T))
      · exact le_rfl
    exact le_trans hw (Finset.le_sup' (pluckedFamily F K θ).weight hTfilt)
  · push Not at hkeep
    obtain ⟨hKT, hle⟩ := hkeep
    have hKfilt : K ∈ (pluckedFamily F K θ).dom.filter (fun S => S ⊆ x) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_insert_self K _, Finset.Subset.trans (le_of_lt hKT) hTx⟩
    have hKw : (pluckedFamily F K θ).weight K = θ := by simp only [pluckedFamily, ↓reduceIte]
    calc F.weight T ≤ θ := hle
      _ = (pluckedFamily F K θ).weight K := hKw.symm
      _ ≤ _ := Finset.le_sup' (pluckedFamily F K θ).weight hKfilt

private theorem pluckedFamily_upward {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) {P : Finset (Finset U)} (K : Finset U) {s : ℕ} (θ : ℝ)
    (hP_sub : P ⊆ F.dom) (hP_ge : ∀ T ∈ P, θ ≤ F.weight T) (y : Finset U)
    (hlt : F.eval y < (pluckedFamily F K θ).eval y) :
    K ⊆ y ∧ ∀ A ∈ (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K), ¬ A ⊆ y := by
  classical
  let F' := pluckedFamily F K θ
  have hne' : (F'.dom.filter (fun T => T ⊆ y)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨F'.empty_mem, Finset.empty_subset y⟩⟩
  obtain ⟨Tbest, hTbest_mem, hTbest_eq⟩ := Finset.exists_mem_eq_sup' hne' F'.weight
  obtain ⟨hTbest_dom, hTbest_sub⟩ := Finset.mem_filter.mp hTbest_mem
  have hTbest_eq_K : Tbest = K := by
    by_contra hneK
    rcases Finset.mem_insert.mp hTbest_dom with hEq | hTbest_filt
    · exact hneK hEq
    · have hTbest_F : Tbest ∈ F.dom := (Finset.mem_filter.mp hTbest_filt).left
      have hw : F'.weight Tbest = F.weight Tbest := by
        simp only [F', pluckedFamily, hneK, ↓reduceIte]
      have hle : F'.eval y ≤ F.eval y := by
        unfold WeightedFamily.eval
        rw [hTbest_eq, hw]
        exact Finset.le_sup' F.weight (Finset.mem_filter.mpr ⟨hTbest_F, hTbest_sub⟩)
      linarith
  subst hTbest_eq_K
  have hEval_lt_theta : F.eval y < θ := by
    have hF'y : F'.eval y = θ := by
      unfold WeightedFamily.eval
      rw [hTbest_eq]
      simp only [F', pluckedFamily, ↓reduceIte]
    linarith
  refine ⟨hTbest_sub, fun A hA hAy => ?_⟩
  obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hTP, _, hKT⟩ := Finset.mem_filter.mp hTG
  have hTy : T ⊆ y := by
    rw [← Finset.sdiff_union_of_subset hKT]
    exact Finset.union_subset hAy hTbest_sub
  have hTle : F.weight T ≤ F.eval y :=
    Finset.le_sup' F.weight (Finset.mem_filter.mpr ⟨hP_sub hTP, hTy⟩)
  linarith [hP_ge T hTP]

private theorem linkFamily_spread_lt {U : Type*} [DecidableEq U]
    {ℓ s : ℕ} {r : ℝ} (hrpos : 0 < r) {P : Finset (Finset U)} {K S : Finset U}
    (hsℓ : s ≤ ℓ) (hSpos : 0 < S.card) (hSlt : S.card < s - K.card)
    (hdisj : Disjoint S K)
    (hH_ge : r ^ (s - K.card) ≤
      (((P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)).card : ℝ))
    (hK_max : ∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
      ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card)) :
    let H := (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)
    ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ) := by
  intro H
  have hKS_card : (K ∪ S).card = K.card + S.card := Finset.card_union_of_disjoint hdisj.symm
  have hsub_img : H.filter (fun A => S ⊆ A) ⊆
      (P.filter (fun T => T.card = s ∧ K ∪ S ⊆ T)).image (fun T => T \ K) := by
    intro A hA
    obtain ⟨hAH, hSA⟩ := Finset.mem_filter.mp hA
    obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hAH
    obtain ⟨hTP, hTcard, hKT⟩ := Finset.mem_filter.mp hTG
    refine Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hTP, hTcard, ?_⟩, rfl⟩
    exact Finset.union_subset hKT (Finset.Subset.trans hSA Finset.sdiff_subset)
  have hcard_le : (H.filter (fun A => S ⊆ A)).card ≤
      (P.filter (fun T => T.card = s ∧ K ∪ S ⊆ T)).card :=
    le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
  have hlt_max := hK_max (K ∪ S) s (by omega) (by omega) hsℓ
  have hsub_exp : s - (K ∪ S).card = (s - K.card) - S.card := by omega
  have hr_eq : r ^ ((s - K.card) - S.card) = (r ^ S.card)⁻¹ * r ^ (s - K.card) := by
    have hpow : r ^ S.card * r ^ ((s - K.card) - S.card) = r ^ (s - K.card) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hSlt)]
    have hne0 : r ^ S.card ≠ 0 := pow_ne_zero _ (ne_of_gt hrpos)
    field_simp [hne0]
    linarith
  calc ((H.filter (fun A => S ⊆ A)).card : ℝ)
      ≤ ((P.filter (fun T => T.card = s ∧ K ∪ S ⊆ T)).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ r ^ (s - (K ∪ S).card) := le_of_lt hlt_max
    _ = (r ^ S.card)⁻¹ * r ^ (s - K.card) := by rw [hsub_exp, hr_eq]
    _ ≤ (r ^ S.card)⁻¹ * (H.card : ℝ) :=
        mul_le_mul_of_nonneg_left hH_ge (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))

private theorem linkFamily_isSpread {U : Type*} [DecidableEq U]
    {ℓ s : ℕ} {r : ℝ} (hrpos : 0 < r) {P : Finset (Finset U)} {K : Finset U}
    (hsℓ : s ≤ ℓ)
    (hviol : r ^ (s - K.card) ≤ ((P.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ))
    (hK_max : ∀ (K' : Finset U) (s' : ℕ), K.card < K'.card → K'.card < s' → s' ≤ ℓ →
      ((P.filter (fun T => T.card = s' ∧ K' ⊆ T)).card : ℝ) < r ^ (s' - K'.card)) :
    let H := (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)
    (∀ A ∈ H, Disjoint A K) ∧ (∀ A ∈ H, A.card = s - K.card) ∧
      IsSpread r (s - K.card) H := by
  intro H
  let G := P.filter (fun T => T.card = s ∧ K ⊆ T)
  let t := s - K.card
  have hH_card : H.card = G.card := by
    refine Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq => ?_
    obtain ⟨_, _, hK₁⟩ := Finset.mem_filter.mp hT₁
    obtain ⟨_, _, hK₂⟩ := Finset.mem_filter.mp hT₂
    calc T₁ = (T₁ \ K) ∪ K := (Finset.sdiff_union_of_subset hK₁).symm
      _ = (T₂ \ K) ∪ K := by rw [heq]
      _ = T₂ := Finset.sdiff_union_of_subset hK₂
  have hH_ge_rt : r ^ t ≤ (H.card : ℝ) := by rw [hH_card]; exact hviol
  have hH_ne : H.Nonempty := by
    have hcard_pos : 0 < H.card := by
      exact_mod_cast lt_of_lt_of_le (pow_pos hrpos t) hH_ge_rt
    exact Finset.card_pos.mp hcard_pos
  have hH_disj : ∀ A ∈ H, Disjoint A K := by
    intro A hA
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.sdiff_disjoint
  have hH_unif : ∀ A ∈ H, A.card = t := by
    intro A hA
    obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, hTcard, hKT⟩ := Finset.mem_filter.mp hTG
    have hadd : (T \ K).card + K.card = T.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hKT]
    omega
  refine ⟨hH_disj, hH_unif, hH_ne, fun A hA => le_of_eq (hH_unif A hA), fun S => ?_⟩
  by_cases hdisj : Disjoint S K
  · by_cases hSempty : S = ∅
    · subst hSempty
      have hEq : H.filter (fun A => (∅ : Finset U) ⊆ A) = H := by
        ext A; simp only [Finset.mem_filter, Finset.empty_subset, and_true]
      rw [hEq, Finset.card_empty, pow_zero, inv_one, one_mul]
    · have hSpos : 0 < S.card :=
        Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hSempty)
      by_cases hSlt : S.card < t
      · exact linkFamily_spread_lt hrpos hsℓ hSpos hSlt hdisj hH_ge_rt hK_max
      · by_cases hSeq : S.card = t
        · have hsub_sing : H.filter (fun A => S ⊆ A) ⊆ {S} := by
            intro A hA
            obtain ⟨hAH, hSA⟩ := Finset.mem_filter.mp hA
            rw [Finset.mem_singleton]
            exact (Finset.eq_of_subset_of_card_le hSA (by have := hH_unif A hAH; omega)).symm
          have hcard1 : ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ 1 := by
            exact_mod_cast (by
              simpa only [Finset.card_singleton] using Finset.card_le_card hsub_sing :
              (H.filter (fun A => S ⊆ A)).card ≤ 1)
          have hinv : (r ^ S.card)⁻¹ * r ^ t = 1 := by
            rw [hSeq, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hrpos))]
          calc ((H.filter (fun A => S ⊆ A)).card : ℝ)
              ≤ 1 := hcard1
            _ = (r ^ S.card)⁻¹ * r ^ t := hinv.symm
            _ ≤ (r ^ S.card)⁻¹ * (H.card : ℝ) :=
                mul_le_mul_of_nonneg_left hH_ge_rt
                  (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        · have hempty : H.filter (fun A => S ⊆ A) = ∅ := by
            ext A
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hAH hSA
            have := hH_unif A hAH
            have := Finset.card_le_card hSA
            omega
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _)) (Nat.cast_nonneg _)
  · have hempty : H.filter (fun A => S ⊆ A) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hAH hSA
      exact hdisj (Disjoint.mono_left hSA (hH_disj A hAH))
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _)) (Nat.cast_nonneg _)

/-- Every pruned weighted family `F` of width `≤ ℓ` that fails `IsUnspread r ℓ` (`r ≥ 2`) admits
an elementary `WPluck` step certifying strict potential decrease, zero downward error, an
`r`-spread upward-error link family, and threshold invariants. -/
theorem exists_wpluck_step {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 2 ≤ r)
    (F : WeightedFamily U) (hpruned : F.IsPruned)
    (hwidth : ∀ T ∈ F.dom, T.card ≤ ℓ)
    (hnot : ¬ IsUnspread r ℓ F.dom) :
    ∃ st : StepData U ℓ r, st.famBefore = F := by
  classical
  have hrpos : 0 < r := by linarith
  obtain ⟨P, Pprev, Tstar, hP_eq, hP_sub_dom, hTstar_dom, hmstar_not, hprev_unspread,
      hP_ge_theta, hstrict_gt_unspread, htheta_le_of_unspread⟩ :=
    exists_min_unspread_prefix hrpos F hnot
  obtain ⟨K, s, hKs, hsℓ, hviol, hK_max, hTstar_G⟩ :=
    exists_max_violating_core hP_eq (fun T hT => hwidth T (hP_sub_dom hT)) hmstar_not hprev_unspread
  obtain ⟨_, hTstar_card, hK_sub_Tstar⟩ := Finset.mem_filter.mp hTstar_G
  have hK_ssub_Tstar : K ⊂ Tstar :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub_Tstar, fun heq => by
      have : K.card = Tstar.card := congrArg Finset.card heq; omega⟩
  let θ := F.weight Tstar
  have hsub_K_lt_theta : ∀ K' ∈ F.dom, K' ⊆ K → F.weight K' < θ := fun K' hK'dom hK'K =>
    hpruned K' hK'dom Tstar hTstar_dom (lt_of_le_of_lt hK'K hK_ssub_Tstar)
  let F' := pluckedFamily F K θ
  have hF'_sub_F : ∀ T ∈ F'.dom, ∃ T₀ ∈ F.dom, T ⊆ T₀ := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact ⟨Tstar, hTstar_dom, le_of_lt hK_ssub_Tstar⟩
    · exact ⟨T, (Finset.mem_filter.mp hT').left, Finset.Subset.refl T⟩
  obtain ⟨hH_disj, hH_unif, hH_spread⟩ := linkFamily_isSpread hrpos hsℓ hviol hK_max
  refine ⟨{
    famBefore := F
    famAfter := F'
    core := K
    link := (P.filter (fun T => T.card = s ∧ K ⊆ T)).image (fun T => T \ K)
    linkSize := s - K.card
    theta := θ
    before_pruned := hpruned
    after_pruned := pluckedFamily_isPruned F hpruned K θ hsub_K_lt_theta
    before_width := hwidth
    after_width := fun T hT => by
      obtain ⟨T₀, hT₀, hTT₀⟩ := hF'_sub_F T hT
      exact le_trans (Finset.card_le_card hTT₀) (hwidth T₀ hT₀)
    after_sub_before := hF'_sub_F
    pot_drop := pluckedFamily_pot_drop F K Tstar θ hTstar_dom hK_ssub_Tstar rfl
    step_mono := pluckedFamily_mono F K θ hsub_K_lt_theta
    core_card_lt := by omega
    linkSize_ge := by omega
    linkSize_le := by omega
    link_disjoint := hH_disj
    link_uniform := hH_unif
    link_spread := hH_spread
    step_upward := pluckedFamily_upward F K θ hP_sub_dom hP_ge_theta
    after_eval_core := by
      have hKfilt : K ∈ F'.dom.filter (fun T => T ⊆ K) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self K _, Finset.Subset.refl K⟩
      have hKw : F'.weight K = θ := by simp only [F', pluckedFamily, ↓reduceIte]
      exact hKw ▸ Finset.le_sup' F'.weight hKfilt
    exists_sup_theta := ⟨Tstar, hTstar_dom, hK_ssub_Tstar, rfl⟩
    strict_gt_unspread := hstrict_gt_unspread
    theta_le_of_unspread := htheta_le_of_unspread
    gt_step_sub := fun T hT hTgt => by
      by_cases hTK : T = K
      · subst hTK; simp only [F', pluckedFamily, ↓reduceIte, lt_self_iff_false] at hTgt
      · rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact absurd rfl hTK
        · exact ⟨(Finset.mem_filter.mp hT').left, by simp only [F', pluckedFamily, hTK, ↓reduceIte]⟩
  }, rfl⟩

end Cslib.Circuits.Monotone.RealWPluck
