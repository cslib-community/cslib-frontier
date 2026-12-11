/-
Copyright (c) 2026 Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal Read-Once Restriction, Chebyshev Tail, and Complex-Product Fourier Helpers

Internal infrastructure supporting
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.AC0Ceiling` without depending on
`PoorMansCat`, `AC0`, or `Hastad`:

1. **Stage 2 read-once restriction and Chebyshev tail (`stageTwoAssign`, `stageTwoFreeCount`)**:
   unified read-once node-splitting counting bounds showing that a balanced `Fin (2 * B)` random
   restriction collapses pruned decision trees to depth `≤ 1` except on an `s ^ 2 / B ^ 2` fraction
   (`card_filter_depth_restrict_ge_two_le`), and leaves `> m / (2 * B)` free bits except on a
   `4 * B / m` fraction (`card_filter_stageTwoFreeCount_le`).
2. **Stage 3 affine parity and complex-product Fourier bound**: depth-`≤ 1` decision trees compute
   affine Boolean functions (`exists_parityOn_xor_const_of_forall_depth_le_one`), and the
   even-weight complex-product sum is bounded by `(√2) ^ k` (`norm_sum_evenWeight_sign_I_pow_le`).
-/

public section

namespace Cslib.Quantum.ParityHalvingAC0.Internal

open Cslib.BitString Cslib.DecisionTree Finset

/-! ### 1. Pure-`Finset` decision-tree depth-1 collapse and Chebyshev tail -/

/-- Second-stage restriction encoded by `u : Fin m → Fin (2 * B)` (for `B ≥ 2`): `u i < 2` leaves
bit `i` free (probability `1 / B`), `2 ≤ u i ≤ B` fixes it to `false` (probability
`(B - 1) / (2 * B)`), and `B < u i` fixes it to `true` (probability `(B - 1) / (2 * B)`). -/
@[expose] def stageTwoAssign {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) :
    PartialAssignment (Fin m) :=
  fun i =>
    if (u i).val < 2 then none
    else if (u i).val ≤ B then some false
    else some true

/-- Number of coordinates left free by `stageTwoAssign B u`. -/
@[expose] def stageTwoFreeCount {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (u i).val < 2).card

/-- The number of free coordinates of `stageTwoAssign B u` equals `stageTwoFreeCount B u`. -/
theorem card_free_stageTwoAssign {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) :
    (stageTwoAssign B u).free.card = stageTwoFreeCount B u := by
  unfold stageTwoFreeCount
  congr 1
  ext i
  simp only [PartialAssignment.mem_free, stageTwoAssign, Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs with h1 h2 <;> simp [h1]

/-- The set of variables queried anywhere in a decision tree. -/
private def treeVars {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Finset ι
  | .leaf _ => ∅
  | .node i t₀ t₁ => insert i (treeVars t₀ ∪ treeVars t₁)

/-- A decision tree is read-once if no variable is queried twice along any root-to-leaf path. -/
private def ReadOnce {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Prop
  | .leaf _ => True
  | .node i t₀ t₁ => i ∉ treeVars t₀ ∧ i ∉ treeVars t₁ ∧ ReadOnce t₀ ∧ ReadOnce t₁

private theorem mem_treeVars_prune_imp_none {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (ρ : PartialAssignment ι) {j : ι}
    (hj : j ∈ treeVars (t.prune ρ)) : ρ j = none := by
  induction t generalizing ρ with
  | leaf b => simp only [DecisionTree.prune, treeVars, Finset.notMem_empty] at hj
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune] at hj
    cases hρ : ρ i with
    | none =>
      simp only [hρ, treeVars, Finset.mem_insert, Finset.mem_union] at hj
      rcases hj with rfl | h0 | h1
      · exact hρ
      · have hne : j ≠ i := by
          intro hji
          subst hji
          have := ih₀ _ h0
          simp only [Function.update_self, reduceCtorEq] at this
        have := ih₀ _ h0
        rwa [Function.update_of_ne hne] at this
      · have hne : j ≠ i := by
          intro hji
          subst hji
          have := ih₁ _ h1
          simp only [Function.update_self, reduceCtorEq] at this
        have := ih₁ _ h1
        rwa [Function.update_of_ne hne] at this
    | some b =>
      cases b with
      | false =>
        simp only [hρ] at hj
        exact ih₀ ρ hj
      | true =>
        simp only [hρ] at hj
        exact ih₁ ρ hj

private theorem readOnce_prune {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (ρ : PartialAssignment ι) : ReadOnce (t.prune ρ) := by
  induction t generalizing ρ with
  | leaf b => trivial
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune]
    cases hρ : ρ i with
    | none =>
      refine ⟨?_, ?_, ih₀ _, ih₁ _⟩
      · intro hi
        have := mem_treeVars_prune_imp_none t₀ _ hi
        simp only [Function.update_self, reduceCtorEq] at this
      · intro hi
        have := mem_treeVars_prune_imp_none t₁ _ hi
        simp only [Function.update_self, reduceCtorEq] at this
    | some b =>
      cases b with
      | false => exact ih₀ ρ
      | true => exact ih₁ ρ

private theorem restrict_eq_of_eq_on_treeVars {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) {ρ₁ ρ₂ : PartialAssignment ι}
    (h : ∀ j ∈ treeVars t, ρ₁ j = ρ₂ j) : t.restrict ρ₁ = t.restrict ρ₂ := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : ρ₁ i = ρ₂ i := h i (Finset.mem_insert_self i _)
    have h0 : t₀.restrict ρ₁ = t₀.restrict ρ₂ :=
      ih₀ fun j hj => h j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    have h1 : t₁.restrict ρ₁ = t₁.restrict ρ₂ :=
      ih₁ fun j hj => h j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
    simp only [DecisionTree.restrict, hi, h0, h1]

private theorem restrict_stageTwoAssign_update_of_notMem {m B : ℕ}
    (t : DecisionTree (Fin m) Bool) {i : Fin m} (hi : i ∉ treeVars t)
    (u : Fin m → Fin (2 * B)) (v : Fin (2 * B)) :
    t.restrict (stageTwoAssign B (Function.update u i v)) = t.restrict (stageTwoAssign B u) := by
  refine restrict_eq_of_eq_on_treeVars t fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp only [stageTwoAssign, Function.update_of_ne hji]

/-- Factoring out an independent coordinate `i` from a `Finset` count over `Fin m → Fin N`. -/
private theorem mul_card_filter_coord_mem_and_indep {m N : ℕ} (hN : 0 < N) (i : Fin m)
    (A : Finset (Fin N)) (Q : (Fin m → Fin N) → Prop) [DecidablePred Q]
    (hQ : ∀ u v, Q (Function.update u i v) ↔ Q u) :
    N * (Finset.univ.filter fun u : Fin m → Fin N => u i ∈ A ∧ Q u).card =
      A.card * (Finset.univ.filter Q).card := by
  let v₀ : Fin N := ⟨0, hN⟩
  have hfactor (S : Finset (Fin N)) :
      (Finset.univ.filter fun u : Fin m → Fin N => u i ∈ S ∧ Q u).card =
        S.card * (Finset.univ.filter fun u : Fin m → Fin N => u i = v₀ ∧ Q u).card := by
    rw [← Finset.card_product]
    refine Finset.card_nbij'
      (fun u => (u i, Function.update u i v₀))
      (fun p => Function.update p.2 i p.1)
      (fun u hu => ?_) (fun p hp => ?_) (fun u _ => ?_) (fun p hp => ?_)
    · obtain ⟨huS, huQ⟩ := (Finset.mem_filter.1 hu).2
      exact Finset.mem_product.2 ⟨huS, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Function.update_self i v₀ u, (hQ u v₀).2 huQ⟩⟩
    · obtain ⟨hpS, hpQ⟩ := Finset.mem_product.1 hp
      obtain ⟨-, hQ2⟩ := (Finset.mem_filter.1 hpQ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, (hQ p.2 p.1).2 hQ2⟩
      dsimp only
      rw [Function.update_self]
      exact hpS
    · simp only [Function.update_idem, Function.update_eq_self]
    · obtain ⟨-, hpQ⟩ := Finset.mem_product.1 hp
      obtain ⟨hp0, -⟩ := (Finset.mem_filter.1 hpQ).2
      ext : 1
      · exact Function.update_self i p.1 p.2
      · dsimp only
        rw [Function.update_idem, Function.update_eq_self_iff.2 hp0.symm]
  have hall : (Finset.univ.filter Q).card =
      N * (Finset.univ.filter fun u : Fin m → Fin N => u i = v₀ ∧ Q u).card := by
    have h1 : (Finset.univ.filter Q) =
        (Finset.univ.filter fun u : Fin m → Fin N =>
          u i ∈ (Finset.univ : Finset (Fin N)) ∧ Q u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, hfactor Finset.univ, Finset.card_univ, Fintype.card_fin]
  rw [hfactor A, hall]
  ring

/-- Exact cardinalities of the three `stageTwoAssign B` buckets on `Fin (2 * B)` for `B ≥ 2`:
`2` free values, `B - 1` `false` values, and `B - 1` `true` values. -/
theorem card_stageTwo_buckets {B : ℕ} (hB : 2 ≤ B) :
    (Finset.univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 ∧
    (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ v.val ≤ B).card = B - 1 ∧
    (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ ¬ v.val ≤ B).card = B - 1 := by
  have hinterval (a len : ℕ) (hbound : a + len ≤ 2 * B) :
      (Finset.univ.filter fun v : Fin (2 * B) => a ≤ v.val ∧ v.val < a + len).card = len := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin len)))
      (fun v hv => ⟨v.val - a, by
        have := (Finset.mem_filter.1 hv).2
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h => by
        have h1 := (Finset.mem_filter.1 hv₁).2
        have h2 := (Finset.mem_filter.1 hv₂).2
        have hval := congrArg (Fin.val (n := len)) h
        dsimp only at hval
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨k.val + a, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          dsimp only
          omega⟩,
        Fin.ext (by
          dsimp only
          omega)⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
  refine ⟨?_, ?_, ?_⟩
  · convert hinterval 0 2 (by omega) using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · convert hinterval 2 (B - 1) (by omega) using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · convert hinterval (B + 1) (B - 1) (by omega) using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private theorem card_filter_depth_restrict_leaf {m B k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        k ≤ ((DecisionTree.leaf b).restrict (stageTwoAssign B u)).depth).card = 0 := by
  rw [Finset.filter_false_of_mem fun u _ => by
    simp only [DecisionTree.restrict, DecisionTree.depth_leaf]
    omega]
  exact Finset.card_empty

/-- Unified three-bucket counting step for a read-once decision-tree node `node i t₀ t₁` under
`stageTwoAssign B`: splitting on whether `u i` is free, fixed to `false`, or fixed to `true` and
factoring out the independent coordinate `i` bounds `2 * B` times the count of restrictions leaving
depth `≥ k`. -/
private theorem two_mul_B_mul_card_filter_depth_node_le {m B k : ℕ} (hB : 2 ≤ B)
    {i : Fin m} {t₀ t₁ : DecisionTree (Fin m) Bool}
    (hi₀ : i ∉ treeVars t₀) (hi₁ : i ∉ treeVars t₁)
    (Pfree : (Fin m → Fin (2 * B)) → Prop) [DecidablePred Pfree]
    (hPfree_indep : ∀ u v, Pfree (Function.update u i v) ↔ Pfree u)
    (hPfree_imp : ∀ u, (u i).val < 2 →
      k ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth → Pfree u) :
    2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        k ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card ≤
      2 * (Finset.univ.filter Pfree).card +
        (B - 1) * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          k ≤ (t₀.restrict (stageTwoAssign B u)).depth).card +
        (B - 1) * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          k ≤ (t₁.restrict (stageTwoAssign B u)).depth).card := by
  obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
  set Afree : Finset (Fin (2 * B)) := Finset.univ.filter fun v => v.val < 2
  set Afalse : Finset (Fin (2 * B)) := Finset.univ.filter fun v => ¬ v.val < 2 ∧ v.val ≤ B
  set Atrue : Finset (Fin (2 * B)) := Finset.univ.filter fun v => ¬ v.val < 2 ∧ ¬ v.val ≤ B
  have hsub : (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
      k ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth) ⊆
      ((Finset.univ.filter fun u : Fin m → Fin (2 * B) => u i ∈ Afree ∧ Pfree u) ∪
      (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        u i ∈ Afalse ∧ k ≤ (t₀.restrict (stageTwoAssign B u)).depth)) ∪
      (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        u i ∈ Atrue ∧ k ≤ (t₁.restrict (stageTwoAssign B u)).depth) := by
    intro u hu
    have hdepth := (Finset.mem_filter.1 hu).2
    by_cases h1 : (u i).val < 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
          hPfree_imp u h1 hdepth⟩))
    · by_cases h2 : (u i).val ≤ B
      · have hst : stageTwoAssign B u i = some false := by
          simp only [stageTwoAssign, ite_eq_right h1, ite_eq_left h2]
        simp only [DecisionTree.restrict, hst, Bool.cond_false] at hdepth
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hdepth⟩))
      · have hst : stageTwoAssign B u i = some true := by
          simp only [stageTwoAssign, ite_eq_right h1, ite_eq_right h2]
        simp only [DecisionTree.restrict, hst, Bool.cond_true] at hdepth
        exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hdepth⟩)
  have hsplit := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcfree := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afree
    Pfree hPfree_indep
  have hcfalse := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afalse
    (fun u => k ≤ (t₀.restrict (stageTwoAssign B u)).depth)
    (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₀ hi₀])
  have hctrue := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Atrue
    (fun u => k ≤ (t₁.restrict (stageTwoAssign B u)).depth)
    (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₁ hi₁])
  have hmul := Nat.mul_le_mul_left (2 * B) hsplit
  rw [hAfree] at hcfree
  rw [hAfalse] at hcfalse
  rw [hAtrue] at hctrue
  linarith

/-- Depth-`≥ 1` collapse bound for read-once decision trees under `stageTwoAssign B`:
at most a `t.depth / B` fraction of `u : Fin m → Fin (2 * B)` leave `t.restrict` non-constant. -/
private theorem card_filter_depth_restrict_ge_one_le_of_readOnce {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) (ht : ReadOnce t) :
    B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        1 ≤ (t.restrict (stageTwoAssign B u)).depth).card ≤ t.depth * (2 * B) ^ m := by
  induction t with
  | leaf b =>
    rw [card_filter_depth_restrict_leaf (by omega) b, mul_zero]
    exact Nat.zero_le _
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi₀, hi₁, hro₀, hro₁⟩ := ht
    have hstep := two_mul_B_mul_card_filter_depth_node_le (k := 1) hB hi₀ hi₁
      (fun _ => True) (fun _ _ => Iff.rfl) (fun _ _ _ => trivial)
    have huniv : (Finset.univ.filter fun _ : Fin m → Fin (2 * B) => True).card = (2 * B) ^ m := by
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hB0 := ih₀ hro₀
    have hB1 := ih₁ hro₁
    set d := (DecisionTree.node i t₀ t₁).depth
    have hd0 : t₀.depth ≤ d - 1 := by
      simp only [d, DecisionTree.depth_node]
      omega
    have hd1 : t₁.depth ≤ d - 1 := by
      simp only [d, DecisionTree.depth_node]
      omega
    have hd_pos : 1 ≤ d := by
      simp only [d, DecisionTree.depth_node]
      omega
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * B)
    have hcoeff : 2 * B + (B - 1) * (d - 1) + (B - 1) * (d - 1) ≤ 2 * B * d := by
      have h1 : B = (B - 1) + 1 := by omega
      have h2 : d = (d - 1) + 1 := by omega
      nlinarith
    calc 2 * B * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card)
        = B * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card) := by
          ring
      _ ≤ B * (2 * (2 * B) ^ m) +
          (B - 1) * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          (B - 1) * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) := by
          rw [huniv] at hstep
          have := Nat.mul_le_mul_left B hstep
          linarith
      _ ≤ B * (2 * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (2 * B) ^ m) := by
          have h0 : B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
              1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card ≤ (d - 1) * (2 * B) ^ m :=
            hB0.trans (Nat.mul_le_mul_right _ hd0)
          have h1 : B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
              1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card ≤ (d - 1) * (2 * B) ^ m :=
            hB1.trans (Nat.mul_le_mul_right _ hd1)
          gcongr
      _ = (2 * B + (B - 1) * (d - 1) + (B - 1) * (d - 1)) * (2 * B) ^ m := by ring
      _ ≤ (2 * B * d) * (2 * B) ^ m := Nat.mul_le_mul_right _ hcoeff
      _ = 2 * B * (d * (2 * B) ^ m) := by ring

private theorem coeff_depth_two_le (B d : ℕ) (hB : 2 ≤ B) (hd : 2 ≤ d) :
    2 * B * (d - 1) + 2 * B * (d - 1) +
      (B - 1) * ((d - 1) * (d - 2)) + (B - 1) * ((d - 1) * (d - 2)) ≤
      2 * B * (d * (d - 1)) := by
  have h1 : B = (B - 1) + 1 := by omega
  have h2 : d = (d - 2) + 2 := by omega
  have h3 : d - 1 = (d - 2) + 1 := by omega
  set b' := B - 1
  set d' := d - 2
  rw [h1, h3, h2]
  nlinarith

/-- Depth-`≥ 2` collapse bound for read-once decision trees under `stageTwoAssign B`:
at most a `t.depth * (t.depth - 1) / B ^ 2` fraction of `u : Fin m → Fin (2 * B)` leave
`t.restrict` with depth at least `2`. -/
private theorem card_filter_depth_restrict_ge_two_le_of_readOnce {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) (ht : ReadOnce t) :
    B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ (t.restrict (stageTwoAssign B u)).depth).card ≤
      t.depth * (t.depth - 1) * (2 * B) ^ m := by
  induction t with
  | leaf b =>
    rw [card_filter_depth_restrict_leaf (by omega) b, mul_zero]
    exact Nat.zero_le _
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi₀, hi₁, hro₀, hro₁⟩ := ht
    have hstep := two_mul_B_mul_card_filter_depth_node_le (k := 2) hB hi₀ hi₁
      (fun u => 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth ∨
        1 ≤ (t₁.restrict (stageTwoAssign B u)).depth)
      (fun u v => by
        rw [restrict_stageTwoAssign_update_of_notMem t₀ hi₀,
          restrict_stageTwoAssign_update_of_notMem t₁ hi₁])
      (fun u h1 hdepth => by
        have hst : stageTwoAssign B u i = none := by simp only [stageTwoAssign, ite_eq_left h1]
        simp only [DecisionTree.restrict, hst, DecisionTree.depth_node] at hdepth
        omega)
    have hor_card :
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          1 ≤ (t₀.restrict (stageTwoAssign B u)).depth ∨
          1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card ≤
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card +
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card := by
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    set d := (DecisionTree.node i t₀ t₁).depth
    have hd0 : t₀.depth ≤ d - 1 := by
      simp only [d, DecisionTree.depth_node]
      omega
    have hd1 : t₁.depth ≤ d - 1 := by
      simp only [d, DecisionTree.depth_node]
      omega
    have h10 : B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card ≤ (d - 1) * (2 * B) ^ m :=
      (card_filter_depth_restrict_ge_one_le_of_readOnce hB t₀ hro₀).trans
        (Nat.mul_le_mul_right _ hd0)
    have h11 : B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card ≤ (d - 1) * (2 * B) ^ m :=
      (card_filter_depth_restrict_ge_one_le_of_readOnce hB t₁ hro₁).trans
        (Nat.mul_le_mul_right _ hd1)
    have h20 : B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card ≤ (d - 1) * (d - 2) * (2 * B) ^ m :=
      (ih₀ hro₀).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd0 (by omega)))
    have h21 : B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card ≤ (d - 1) * (d - 2) * (2 * B) ^ m :=
      (ih₁ hro₁).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd1 (by omega)))
    have hcoeff : 2 * B * (d - 1) + 2 * B * (d - 1) +
        (B - 1) * ((d - 1) * (d - 2)) + (B - 1) * ((d - 1) * (d - 2)) ≤
        2 * B * (d * (d - 1)) := by
      rcases Nat.lt_or_ge d 2 with hdlt | hdge
      · have h0 : d - 1 = 0 := by
          simp only [d, DecisionTree.depth_node] at hdlt ⊢
          omega
        simp only [h0, mul_zero, zero_mul, add_zero, le_refl]
      · exact coeff_depth_two_le B d hB hdge
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * B)
    calc 2 * B * (B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card)
        = B ^ 2 * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card) := by
          ring
      _ ≤ 2 * B * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          2 * B * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) +
          (B - 1) * (B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          (B - 1) * (B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) := by
          have hm1 := Nat.mul_le_mul_left (B ^ 2) hstep
          have hm2 := Nat.mul_le_mul_left (2 * B ^ 2) hor_card
          have hsq : B ^ 2 = B * B := sq B
          linarith
      _ ≤ 2 * B * ((d - 1) * (2 * B) ^ m) +
          2 * B * ((d - 1) * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (d - 2) * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (d - 2) * (2 * B) ^ m) := by gcongr
      _ = (2 * B * (d - 1) + 2 * B * (d - 1) + (B - 1) * ((d - 1) * (d - 2)) +
            (B - 1) * ((d - 1) * (d - 2))) * (2 * B) ^ m := by ring
      _ ≤ (2 * B * (d * (d - 1))) * (2 * B) ^ m := Nat.mul_le_mul_right _ hcoeff
      _ = 2 * B * (d * (d - 1) * (2 * B) ^ m) := by ring

/-- Decision-tree depth-`≥ 2` collapse bound (for any decision tree, after pruning repeated
queries). -/
theorem card_filter_depth_restrict_ge_two_le {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) :
    B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ ((t.prune PartialAssignment.empty).restrict (stageTwoAssign B u)).depth).card ≤
      t.depth * (t.depth - 1) * (2 * B) ^ m :=
  (card_filter_depth_restrict_ge_two_le_of_readOnce hB _ (readOnce_prune t _)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (DecisionTree.depth_prune_le t _)
      (Nat.sub_le_sub_right (DecisionTree.depth_prune_le t _) 1)))

/-- Pure-`Finset` Chebyshev tail for `stageTwoFreeCount B u`: at most a `4 * B / m` fraction of
`u : Fin m → Fin (2 * B)` leave at most `m / (2 * B)` free bits. -/
theorem card_filter_stageTwoFreeCount_le {m B : ℕ} (hB : 2 ≤ B) :
    m * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 * B * stageTwoFreeCount B u ≤ m).card ≤ 4 * B * (2 * B) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let X : Fin (2 * B) → ℤ := fun v => if v.val < 2 then (B : ℤ) - 1 else -1
  have hAfree : (Finset.univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 :=
    (card_stageTwo_buckets hB).1
  have hAnot : (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2).card = 2 * B - 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * B))))
      (fun v => v.val < 2)
    rw [Finset.card_univ, Fintype.card_fin, hAfree] at h
    omega
  have hcast : ((2 * B - 2 : ℕ) : ℤ) = 2 * (B : ℤ) - 2 := by omega
  have hXsum : ∑ v : Fin (2 * B), X v = 0 := by
    simp only [X, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hAfree, hAnot, hcast]
    ring
  have hXsq : ∑ v : Fin (2 * B), (X v) ^ 2 = 2 * (B : ℤ) * ((B : ℤ) - 1) := by
    have hsq : ∀ v : Fin (2 * B), (X v) ^ 2 = if v.val < 2 then ((B : ℤ) - 1) ^ 2 else 1 := by
      intro v
      simp only [X]
      split_ifs <;> ring
    simp only [hsq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hAfree, hAnot, hcast]
    ring
  have hsum_u (u : Fin m → Fin (2 * B)) :
      ∑ i : Fin m, X (u i) = (B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => (u i).val < 2)
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    have haddZ : (stageTwoFreeCount B u : ℤ) +
        ((Finset.univ.filter fun i : Fin m => ¬ (u i).val < 2).card : ℤ) = (m : ℤ) := by
      exact_mod_cast hadd
    simp only [X, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    change (stageTwoFreeCount B u : ℤ) * ((B : ℤ) - 1) +
      ((Finset.univ.filter fun i : Fin m => ¬ (u i).val < 2).card : ℤ) * -1 = _
    linarith
  have hpair (i j : Fin m) :
      ∑ u : Fin m → Fin (2 * B), X (u i) * X (u j) =
        if i = j then ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m else 0 := by
    let e := Equiv.piSplitAt i (fun _ : Fin m => Fin (2 * B))
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hevi (v : Fin (2 * B)) (rest : (k : {k : Fin m // k ≠ i}) → Fin (2 * B)) :
        e.symm (v, rest) i = v := by simp only [e, Equiv.piSplitAt_symm_apply, dite_true]
    split_ifs with hij
    · subst hij
      simp only [hevi, ← sq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Fintype.card_subtype_compl, Fintype.card_subtype_eq, nsmul_eq_mul]
      rw [← Finset.mul_sum, hXsq]
      have hpow : (2 * (B : ℤ)) ^ m = 2 * (B : ℤ) * (2 * (B : ℤ)) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hpow]
      ring
    · have hevj (v : Fin (2 * B)) (rest : (k : {k : Fin m // k ≠ i}) → Fin (2 * B)) :
          e.symm (v, rest) j = rest ⟨j, Ne.symm hij⟩ := by
        simp only [e, Equiv.piSplitAt_symm_apply, dite_eq_right (Ne.symm hij)]
      simp only [hevi, hevj, ← Finset.mul_sum, ← Finset.sum_mul, hXsum, zero_mul]
  have hvar : ∑ u : Fin m → Fin (2 * B),
      ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 =
      (m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m := by
    calc ∑ u : Fin m → Fin (2 * B), ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2
        = ∑ u : Fin m → Fin (2 * B), ∑ i : Fin m, ∑ j : Fin m, X (u i) * X (u j) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hsum_u, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ u : Fin m → Fin (2 * B), X (u i) * X (u j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m,
            if i = j then ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m else 0 := by simp_rw [hpair]
      _ = (m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  set S := Finset.univ.filter fun u : Fin m → Fin (2 * B) => 2 * B * stageTwoFreeCount B u ≤ m
  have hcheb : (m : ℤ) ^ 2 * (S.card : ℤ) ≤ 4 * (m : ℤ) * (B : ℤ) * (2 * (B : ℤ)) ^ m := by
    calc (m : ℤ) ^ 2 * (S.card : ℤ)
        = ∑ _u ∈ S, (m : ℤ) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, 4 * ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 :=
          Finset.sum_le_sum fun u hu => by
            have hleZ : 2 * (B : ℤ) * (stageTwoFreeCount B u : ℤ) ≤ (m : ℤ) := by
              exact_mod_cast (Finset.mem_filter.1 hu).2
            nlinarith
      _ ≤ ∑ u : Fin m → Fin (2 * B),
            4 * ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun u => by positivity
      _ = 4 * ((m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m) := by rw [← Finset.mul_sum, hvar]
      _ ≤ 4 * (m : ℤ) * (B : ℤ) * (2 * (B : ℤ)) ^ m := by
          nlinarith [show (0 : ℤ) ≤ (m : ℤ) * (2 * (B : ℤ)) ^ m by positivity]
  refine Nat.le_of_mul_le_mul_left (Int.ofNat_le.1 ?_) hm
  push_cast
  linarith

/-! ### 2. Complex-product Fourier bound for depth-`≤ 1` (affine) parity -/

private theorem exists_parityOn_xor_const_of_depth_le_one {k : ℕ}
    (t : DecisionTree (Fin k) Bool) (hd : t.depth ≤ 1) :
    ∃ (S : Finset (Fin k)) (c : Bool), ∀ w : BitString k, t.eval w = (parityOn S w ^^ c) := by
  cases t with
  | leaf b =>
    exact ⟨∅, b, fun w => by simp only [DecisionTree.eval_leaf, parityOn_empty, Bool.false_xor]⟩
  | node i t₀ t₁ =>
    simp only [DecisionTree.depth_node] at hd
    cases t₀ with
    | node _ _ _ =>
      simp only [DecisionTree.depth_node] at hd
      omega
    | leaf b₀ =>
      cases t₁ with
      | node _ _ _ =>
        simp only [DecisionTree.depth_node] at hd
        omega
      | leaf b₁ =>
        by_cases h : b₀ = b₁
        · subst h
          refine ⟨∅, b₀, fun w => ?_⟩
          simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, parityOn_empty, Bool.false_xor]
          cases w i <;> rfl
        · refine ⟨{i}, b₀, fun w => ?_⟩
          simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, parityOn_singleton]
          cases b₀ <;> cases b₁ <;> cases w i <;> simp_all

/-- If every output bit `f j` (`j : Fin n`) is computed by a decision tree of depth `≤ 1`, then
the overall output parity `parity n (fun j => f j w)` is an affine Boolean function
`parityOn S w ^^ c`. -/
theorem exists_parityOn_xor_const_of_forall_depth_le_one {k n : ℕ}
    (f : Fin n → BitString k → Bool)
    (hf : ∀ j : Fin n, ∃ t : DecisionTree (Fin k) Bool, t.Computes (f j) ∧ t.depth ≤ 1) :
    ∃ (S : Finset (Fin k)) (c : Bool), ∀ w : BitString k,
      parity n (fun j => f j w) = (parityOn S w ^^ c) := by
  choose t ht hd using hf
  have haff : ∀ j : Fin n, ∃ (S : Finset (Fin k)) (c : Bool),
      ∀ w : BitString k, f j w = (parityOn S w ^^ c) := by
    intro j
    obtain ⟨S, c, hSc⟩ := exists_parityOn_xor_const_of_depth_le_one (t j) (hd j)
    exact ⟨S, c, fun w => (ht j w).symm.trans (hSc w)⟩
  choose Sj cj hSj using haff
  have hind : ∀ A : Finset (Fin n), ∃ (S : Finset (Fin k)) (c : Bool),
      ∀ w : BitString k, parityOn A (fun j => f j w) = (parityOn S w ^^ c) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨∅, false, fun w => by simp only [parityOn_empty, Bool.xor_false]⟩
    | insert j A hj ih =>
      obtain ⟨S, c, hSc⟩ := ih
      refine ⟨symmDiff (Sj j) S, cj j ^^ c, fun w => ?_⟩
      rw [parityOn_insert hj, hSj j w, hSc w, parityOn_symmDiff]
      cases parityOn (Sj j) w <;> cases cj j <;> cases parityOn S w <;> cases c <;> rfl
  simpa only [parity] using hind Finset.univ

/-- Complex `±1` sign of a Boolean bit (`true ↦ -1`, `false ↦ 1`). -/
@[expose] def signC (b : Bool) : ℂ :=
  if b then -1 else 1

/-- `signC` turns Boolean XOR into multiplication in `ℂ`. -/
theorem signC_xor (a b : Bool) : signC (a ^^ b) = signC a * signC b := by
  cases a <;> cases b <;> simp [signC]

private theorem signC_parityOn_prod {k : ℕ} (S : Finset (Fin k)) (w : BitString k) :
    signC (parityOn S w) = ∏ i ∈ S, signC (w i) := by
  induction S using Finset.induction_on with
  | empty => simp only [parityOn_empty, signC, Bool.false_eq_true, ↓reduceIte, Finset.prod_empty]
  | insert i S hi ih =>
    rw [parityOn_insert hi, signC_xor, Finset.prod_insert hi, ih]

private theorem signC_parityOn {k : ℕ} (S : Finset (Fin k)) (w : BitString k) :
    signC (parityOn S w) = ∏ i : Fin k, if i ∈ S then signC (w i) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : (Finset.univ.filter fun i : Fin k => i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact signC_parityOn_prod S w

private theorem norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private theorem norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private theorem norm_sum_full_signC_mul_pow {k : ℕ} (S : Finset (Fin k)) {ζ : ℂ}
    (hζ : ζ = Complex.I ∨ ζ = -Complex.I) :
    ‖∑ w : BitString k, signC (parityOn S w) * ζ ^ BitString.weight w‖ = (Real.sqrt 2) ^ k := by
  have hterm (w : BitString k) :
      signC (parityOn S w) * ζ ^ BitString.weight w =
        ∏ i : Fin k, (if i ∈ S then signC (w i) else 1) * ζ ^ (w i).toNat := by
    rw [signC_parityOn, BitString.weight_eq_sum_toNat, ← Finset.prod_pow_eq_pow_sum,
      Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (if i ∈ S then signC b else 1) * ζ ^ b.toNat)]
  rw [norm_prod]
  have hfac (i : Fin k) :
      ‖∑ b : Bool, (if i ∈ S then signC b else 1) * ζ ^ b.toNat‖ = Real.sqrt 2 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, signC, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false,
        pow_one, pow_zero, mul_one, neg_one_mul]
      rcases hζ with rfl | rfl
      · simpa only [neg_add_eq_sub] using norm_one_sub_I
      · simpa only [neg_neg, add_comm] using norm_one_add_I
    · simp only [hi, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, one_mul]
      rcases hζ with rfl | rfl
      · simpa only [add_comm] using norm_one_add_I
      · simpa only [neg_add_eq_sub] using norm_one_sub_I
  simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact complex-product Fourier bound for affine functions on `k` free bits with offset weight
`W₀`: `‖∑_{w : (wt w + W₀) even} (-1)^(parityOn S w) * I^(wt w + W₀)‖ ≤ (√2) ^ k`. -/
theorem norm_sum_evenWeight_sign_I_pow_le {k : ℕ} (W₀ : ℕ) (S : Finset (Fin k)) :
    ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ ≤ (Real.sqrt 2) ^ k := by
  have htwo : (2 : ℂ) *
      ∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀) =
      Complex.I ^ W₀ * (∑ w : BitString k, signC (parityOn S w) * Complex.I ^ BitString.weight w) +
      (-Complex.I) ^ W₀ *
        (∑ w : BitString k, signC (parityOn S w) * (-Complex.I) ^ BitString.weight w) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hneg : (-Complex.I : ℂ) ^ (BitString.weight w + W₀) =
        (-1 : ℂ) ^ (BitString.weight w + W₀) * Complex.I ^ (BitString.weight w + W₀) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsplit : Complex.I ^ W₀ * (signC (parityOn S w) * Complex.I ^ BitString.weight w) +
        (-Complex.I) ^ W₀ * (signC (parityOn S w) * (-Complex.I) ^ BitString.weight w) =
        (1 + (-1 : ℂ) ^ (BitString.weight w + W₀)) *
          (signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)) := by
      have h1 : Complex.I ^ W₀ * Complex.I ^ BitString.weight w =
          Complex.I ^ (BitString.weight w + W₀) := by
        rw [pow_add]
        ring
      have h2 : (-Complex.I : ℂ) ^ W₀ * (-Complex.I : ℂ) ^ BitString.weight w =
          (-Complex.I : ℂ) ^ (BitString.weight w + W₀) := by
        rw [pow_add]
        ring
      calc Complex.I ^ W₀ * (signC (parityOn S w) * Complex.I ^ BitString.weight w) +
            (-Complex.I) ^ W₀ * (signC (parityOn S w) * (-Complex.I) ^ BitString.weight w)
          = signC (parityOn S w) * (Complex.I ^ W₀ * Complex.I ^ BitString.weight w) +
            signC (parityOn S w) * ((-Complex.I) ^ W₀ * (-Complex.I) ^ BitString.weight w) := by
            ring
        _ = signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀) +
            signC (parityOn S w) * ((-1 : ℂ) ^ (BitString.weight w + W₀) *
              Complex.I ^ (BitString.weight w + W₀)) := by rw [h1, h2, hneg]
        _ = (1 + (-1 : ℂ) ^ (BitString.weight w + W₀)) *
            (signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)) := by ring
    rw [hsplit]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight w + W₀) with heven | hodd
    · simp only [heven, ↓reduceIte]
      have hpow : (-1 : ℂ) ^ (BitString.weight w + W₀) = 1 :=
        (Nat.even_iff.2 heven).neg_one_pow
      rw [hpow]
      ring
    · simp only [hodd, one_ne_zero, ↓reduceIte]
      have hpow : (-1 : ℂ) ^ (BitString.weight w + W₀) = -1 :=
        (Nat.odd_iff.2 hodd).neg_one_pow
      rw [hpow]
      ring
  have hnorm_two : 2 *
      ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ ≤ 2 * (Real.sqrt 2) ^ k := by
    calc 2 * ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
            signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖
        = ‖(2 : ℂ) * ∑ w ∈ Finset.univ.filter (fun w : BitString k =>
            (BitString.weight w + W₀) % 2 = 0),
            signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ := by
          rw [norm_mul, Complex.norm_ofNat]
      _ = ‖Complex.I ^ W₀ * (∑ w : BitString k,
            signC (parityOn S w) * Complex.I ^ BitString.weight w) +
          (-Complex.I) ^ W₀ *
            (∑ w : BitString k, signC (parityOn S w) * (-Complex.I) ^ BitString.weight w)‖ := by
          rw [htwo]
      _ ≤ ‖Complex.I ^ W₀ * (∑ w : BitString k,
            signC (parityOn S w) * Complex.I ^ BitString.weight w)‖ +
          ‖(-Complex.I) ^ W₀ *
            (∑ w : BitString k, signC (parityOn S w) * (-Complex.I) ^ BitString.weight w)‖ :=
          norm_add_le _ _
      _ = (Real.sqrt 2) ^ k + (Real.sqrt 2) ^ k := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_neg, Complex.norm_I,
            one_pow, one_mul, one_mul,
            norm_sum_full_signC_mul_pow S (Or.inl rfl),
            norm_sum_full_signC_mul_pow S (Or.inr rfl)]
      _ = 2 * (Real.sqrt 2) ^ k := by ring
  linarith

/-- Half of the `2 ^ k` bit strings of length `k ≥ 1` have `(weight w + W₀) % 2 = 0`. -/
theorem card_evenOffset {k : ℕ} (hk : 1 ≤ k) (W₀ : ℕ) :
    (Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0).card =
      2 ^ (k - 1) := by
  have heq : (Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0) =
      Finset.univ.filter fun w : BitString k => parity k w = decide (W₀ % 2 = 1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, parity_eq_decide_weight]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight w) with hw | hw <;>
      rcases Nat.mod_two_eq_zero_or_one W₀ with hW | hW <;>
      simp [Nat.add_mod, hw, hW]
  rw [heq]
  cases h : decide (W₀ % 2 = 1)
  · exact card_filter_parity_eq_false hk
  · exact card_filter_parity_eq_true hk

end Cslib.Quantum.ParityHalvingAC0.Internal
