/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal relabel-to-front `refine(ε)` engine and `3(n - 1)` relabeling bound

Implements the pure executable relabel-to-front `refine(ε)` subroutines (`saturateNeg`,
`moveToFront`, `pushArc`, `discharge`, `refineLoop`) together with the loop invariants
(`DischargeInv`, `RefineInv`), potential-drop telescoping against a `(2ε)`-optimal base flow,
and work potentials (`uWork`, `dischargeRank`, `refineRank`, `totalWork`, `remRel`) shared by the
pure specification in `Solver` and the Word-RAM refinement proofs in `Internal.WordRAM*`.

## Implementation notes

* `admissibleOrdered_length_eq` packages the permutation length `ord.length = n` directly from
  `AdmissibleOrdered`.
* `DischargeStepPost` bundles the five step postconditions shared across push, cursor-advance, and
  relabel branches of `discharge` without introducing `let`-bindings in theorem statements.
* `relabelPi` and `RefineState.initDischarge` name the repeated potential-update and initial
  discharge-state expressions used in both the pure invariant proofs and the Word-RAM specs.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Helper sum lemmas and pseudoflow extensionality -/

section Helpers

theorem sum_ite_and_fin_left {n : ℕ} (a b x : Fin n) (c : ℤ) :
    (∑ p : Fin n, if p = a ∧ x = b then c else 0) = if x = b then c else 0 := by
  by_cases h : x = b
  · subst h
    simp only [and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

theorem sum_ite_and_fin_right {n : ℕ} (a b x : Fin n) (c : ℤ) :
    (∑ q : Fin n, if x = a ∧ q = b then c else 0) = if x = a then c else 0 := by
  by_cases h : x = a
  · subst h
    simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

theorem pseudoflow_ext {n : ℕ} {M : CostNetwork (Fin n) ℤ} {a b : Pseudoflow M}
    (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  congr

end Helpers

/-! ### Executable `refine(ε)` subroutines -/

section CoreDefs

/-- Convert a zero-excess pseudoflow into a feasible `CostNetwork.Flow`. -/
@[expose] def pseudoflowToFlow {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (h0 : ∀ v, f.excess v = 0) : M.Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  balance_eq v := by
    have hv := h0 v
    unfold Pseudoflow.excess at hv
    omega

/-- Residual arc corresponding to slot `idx < 2 * n` leaving vertex `u`. -/
@[expose] def slotArc {n : ℕ} (u : Fin n) (idx : ℕ) (hidx : idx < 2 * n) : ResArc (Fin n) :=
  if h : idx < n then ⟨u, ⟨idx, h⟩, true⟩
  else ⟨u, ⟨idx - n, by omega⟩, false⟩

/-- Saturate every negative-reduced-cost residual arc of `(f, π)` on `M`, yielding a `0`-optimal
pseudoflow. -/
@[expose] def saturateNeg {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f : Pseudoflow M) (π : Fin n → ℤ) :
    Pseudoflow M where
  toFun u v :=
    let rc := reducedCost M π u v
    if rc < 0 then M.cap u v
    else if 0 < rc then 0
    else f.toFun u v
  le_cap u v := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
    · exact f.le_cap u v

/-- Move vertex at index `pos` to the head of `ord`. -/
@[expose] def moveToFront {α : Type*} (ord : List α) (pos : ℕ) : List α :=
  match ord[pos]? with
  | none => ord
  | some u => u :: ord.take pos ++ ord.drop (pos + 1)

/-- Push `δ` units along residual arc `a` (updating `flow` while keeping capacities valid). -/
@[expose] def pushArc {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M) (a : ResArc (Fin n))
    (δ : ℕ) (hδ : δ ≤ f.resCap a) : Pseudoflow M where
  toFun x y :=
    if a.isFwd then
      if x = a.src ∧ y = a.dst then f.toFun x y + δ else f.toFun x y
    else
      if x = a.dst ∧ y = a.src then f.toFun x y - δ else f.toFun x y
  le_cap x y := by
    split_ifs with hf hxy hxy'
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [Pseudoflow.resCap, hf, ↓reduceIte] at hδ
      have hle := f.le_cap a.src a.dst
      omega
    · exact f.le_cap x y
    · exact (Nat.sub_le _ _).trans (f.le_cap x y)
    · exact f.le_cap x y

/-- Decrease potential `π` at vertex `u` by `ε`. -/
abbrev relabelPi {n : ℕ} (π : Fin n → ℤ) (u : Fin n) (ε : ℕ) : Fin n → ℤ :=
  Function.update π u (π u - (ε : ℤ))

/-- Result of discharging a single active vertex `u` inside `refine(ε)`. -/
structure DischargeResult {n : ℕ} (M : CostNetwork (Fin n) ℤ) where
  /-- Updated pseudoflow after discharging `u`. -/
  flow : Pseudoflow M
  /-- Updated integer node potentials. -/
  pi : Fin n → ℤ
  /-- Updated current-arc cursors. -/
  cur : Fin n → ℕ
  /-- Updated per-vertex relabel counters. -/
  relCount : Fin n → ℕ
  /-- Updated nonsaturating push counter. -/
  nonsatPushes : ℕ
  /-- Whether vertex `u` was relabeled during this discharge call. -/
  didRelabel : Bool

/-- Initial discharge record extracted from a `RefineState` before discharging the active vertex. -/
abbrev initDischarge {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) :
    DischargeResult M :=
  ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩

/-- Discharge loop on vertex `u` at scale `ε` with explicit fuel. -/
@[expose] def discharge {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n) :
    ℕ → DischargeResult M → DischargeResult M
  | 0, r => r
  | fuel + 1, r =>
    if 0 < r.flow.excess u then
      if hlt : r.cur u < 2 * n then
        let a := slotArc u (r.cur u) hlt
        let rcCap := r.flow.resCap a
        if 0 < rcCap ∧ resReducedCost M r.pi a < 0 then
          let exNat := (r.flow.excess u).toNat
          let δ := min exNat rcCap
          let f' := pushArc r.flow a δ (Nat.min_le_right _ _)
          let cur' := if δ = rcCap then Function.update r.cur u (r.cur u + 1) else r.cur
          let nsp' := if δ < rcCap then r.nonsatPushes + 1 else r.nonsatPushes
          discharge M ε u fuel ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩
        else
          discharge M ε u fuel
            ⟨r.flow, r.pi, Function.update r.cur u (r.cur u + 1), r.relCount,
              r.nonsatPushes, r.didRelabel⟩
      else
        let pi' := relabelPi r.pi u ε
        let cur' := Function.update r.cur u 0
        let rels' := Function.update r.relCount u (r.relCount u + 1)
        discharge M ε u fuel ⟨r.flow, pi', cur', rels', r.nonsatPushes, true⟩
    else r

/-- Transition a `RefineState` after discharging the vertex at `st.pos`. -/
abbrev refineNext {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M)
    (res : DischargeResult M) : RefineState M :=
  if res.didRelabel then
    ⟨res.flow, res.pi, res.cur, moveToFront st.ord st.pos, 1, res.relCount, res.nonsatPushes⟩
  else
    ⟨res.flow, res.pi, res.cur, st.ord, st.pos + 1, res.relCount, res.nonsatPushes⟩

/-- Outer relabel-to-front loop for one `refine(ε)` phase with explicit fuel. -/
@[expose] def refineLoop {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) :
    ℕ → RefineState M → RefineState M
  | 0, st => st
  | fuel + 1, st =>
    if st.pos < n then
      match st.ord[st.pos]? with
      | none => st
      | some u =>
        let innerFuel := (3 * n + 1) * (2 * n + 1) + 2
        let res := discharge M ε u innerFuel (initDischarge st)
        refineLoop M ε fuel (refineNext st res)
    else st

/-- Initial `RefineState` formed by saturating negative-reduced-cost arcs of `(f₀, π₀)`. -/
abbrev initRefineState {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f₀ : Pseudoflow M)
    (π₀ : Fin n → ℤ) : RefineState M :=
  ⟨saturateNeg M f₀ π₀, π₀, fun _ => 0, List.finRange n, 0, fun _ => 0, 0⟩

end CoreDefs

/-! ### Saturation, excess, push, and order invariants -/

section BasicInvariants

variable {n : ℕ} {M : CostNetwork (Fin n) ℤ}

private theorem saturateNeg_zero_optimal (M : CostNetwork (Fin n) ℤ) (f : Pseudoflow M)
    (π : Fin n → ℤ) :
    (saturateNeg M f π).IsEpsOptimal π 0 := by
  intro a ha
  rcases a with ⟨u, v, b⟩
  cases b
  · simp only [Pseudoflow.resCap, Bool.false_eq_true, ↓reduceIte, saturateNeg] at ha
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte, neg_zero]
    split_ifs at ha with hlt hgt
    · unfold reducedCost at hlt
      omega
    · omega
    · unfold reducedCost at hlt hgt
      omega
  · simp only [Pseudoflow.resCap, ↓reduceIte, saturateNeg] at ha
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, neg_zero]
    split_ifs at ha with hlt hgt
    · omega
    · unfold reducedCost at hgt
      omega
    · unfold reducedCost at hlt hgt
      omega

private theorem pseudoflow_sum_excess_eq_zero (f₀ : M.Flow) (f : Pseudoflow M) :
    (∑ v : Fin n, f.excess v) = 0 := by
  have hbal : (∑ v : Fin n, M.balance v) = 0 := by
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => (f₀.balance_eq v).symm
    rw [h, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
  unfold Pseudoflow.excess
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hbal, zero_add, Finset.sum_comm (f := fun v u => (f.toFun u v : ℤ)), sub_self]

private theorem pseudoflow_excess_eq_zero_of_le_zero (f₀ : M.Flow) (f : Pseudoflow M)
    (hle : ∀ v, f.excess v ≤ 0) (v : Fin n) : f.excess v = 0 := by
  by_contra hne
  have hlt : f.excess v < 0 := lt_of_le_of_ne (hle v) hne
  have hneg : (∑ x : Fin n, f.excess x) < 0 := by
    have hpos : 0 < ∑ x : Fin n, (-f.excess x) :=
      Finset.sum_pos' (fun x _ => by have := hle x; omega) ⟨v, Finset.mem_univ v, by omega⟩
    rw [Finset.sum_neg_distrib] at hpos
    omega
  have h0 := pseudoflow_sum_excess_eq_zero f₀ f
  omega

theorem pseudoflow_excess_pushArc (f : Pseudoflow M) {a : ResArc (Fin n)} (hne : a.src ≠ a.dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap a) (x : Fin n) :
    (pushArc f a δ hδ).excess x =
      f.excess x - (if x = a.src then (δ : ℤ) else 0) + (if x = a.dst then (δ : ℤ) else 0) := by
  rcases a with ⟨u, v, b⟩
  dsimp only at hne ⊢
  cases b
  · have hle_f : δ ≤ f.toFun v u := by
      simpa [Pseudoflow.resCap] using hδ
    have hcoe : ∀ p q : Fin n, ((pushArc f ⟨u, v, false⟩ δ hδ).toFun p q : ℤ) =
        (f.toFun p q : ℤ) - (if p = v ∧ q = u then (δ : ℤ) else 0) := fun p q => by
      simp only [pushArc, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        omega
      · omega
    unfold Pseudoflow.excess
    simp only [hcoe, Finset.sum_sub_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
    omega
  · have hcoe : ∀ p q : Fin n, ((pushArc f ⟨u, v, true⟩ δ hδ).toFun p q : ℤ) =
        (f.toFun p q : ℤ) + (if p = u ∧ q = v then (δ : ℤ) else 0) := fun p q => by
      simp only [pushArc, ↓reduceIte]
      split_ifs <;> omega
    unfold Pseudoflow.excess
    simp only [hcoe, Finset.sum_add_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
    omega

private theorem pushArc_resCap_pos_imp {f : Pseudoflow M} {a b : ResArc (Fin n)} {δ : ℕ}
    (hδ : δ ≤ f.resCap a) (hb : 0 < (pushArc f a δ hδ).resCap b) :
    0 < f.resCap b ∨ b = flipArc a := by
  rcases a with ⟨u, v, fa⟩
  rcases b with ⟨x, y, fb⟩
  cases fa <;> cases fb
  · simp only [Pseudoflow.resCap, pushArc, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    split_ifs at hb <;> omega
  · simp only [Pseudoflow.resCap, pushArc, flipArc, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] at hb ⊢
    split_ifs at hb with h
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr rfl
    · exact Or.inl hb
  · simp only [Pseudoflow.resCap, pushArc, flipArc, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hb ⊢
    split_ifs at hb with h
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr rfl
    · exact Or.inl hb
  · simp only [Pseudoflow.resCap, pushArc, ↓reduceIte] at hb ⊢
    split_ifs at hb <;> omega

private theorem pushArc_resCap_self {f : Pseudoflow M} {a : ResArc (Fin n)} {δ : ℕ}
    (hδ : δ ≤ f.resCap a) : (pushArc f a δ hδ).resCap a = f.resCap a - δ := by
  rcases a with ⟨u, v, b⟩
  cases b
  · simp [Pseudoflow.resCap, pushArc]
  · simp only [Pseudoflow.resCap, pushArc, ↓reduceIte, and_self]
    have hle := f.le_cap u v
    simp only [Pseudoflow.resCap, ↓reduceIte] at hδ
    omega

private theorem pushArc_preserves_epsOptimal {f : Pseudoflow M} {π : Fin n → ℤ} {ε : ℤ}
    (hε : 0 ≤ ε) (hopt : f.IsEpsOptimal π ε) {a : ResArc (Fin n)} (hadm : f.IsAdmissible π a)
    {δ : ℕ} (hδ : δ ≤ f.resCap a) : (pushArc f a δ hδ).IsEpsOptimal π ε := by
  intro b hb
  rcases pushArc_resCap_pos_imp hδ hb with hfb | rfl
  · exact hopt b hfb
  · rw [resReducedCost_flipArc]
    have hneg := hadm.2
    omega

private theorem pushArc_preserves_not_admissible {f : Pseudoflow M} {π : Fin n → ℤ}
    {a b : ResArc (Fin n)} (hadm : f.IsAdmissible π a) {δ : ℕ} (hδ : δ ≤ f.resCap a)
    (hnb : ¬ f.IsAdmissible π b) : ¬ (pushArc f a δ hδ).IsAdmissible π b := by
  intro ⟨hbcap, hbrc⟩
  rcases pushArc_resCap_pos_imp hδ hbcap with hfb | rfl
  · exact hnb ⟨hfb, hbrc⟩
  · rw [resReducedCost_flipArc] at hbrc
    have hneg := hadm.2
    omega

private theorem pushArc_preserves_admissibleOrdered {f : Pseudoflow M} {π : Fin n → ℤ}
    {ord : List (Fin n)} (hord : AdmissibleOrdered f π ord) {a : ResArc (Fin n)}
    (hadm : f.IsAdmissible π a) {δ : ℕ} (hδ : δ ≤ f.resCap a) :
    AdmissibleOrdered (pushArc f a δ hδ) π ord := by
  refine ⟨hord.nodup, hord.mem, fun b hb => ?_⟩
  rcases pushArc_resCap_pos_imp hδ hb.1 with hfb | rfl
  · exact hord.idxOf_lt b ⟨hfb, hb.2⟩
  · exfalso
    have h1 := hb.2
    rw [resReducedCost_flipArc] at h1
    have hneg := hadm.2
    omega

private theorem mem_slotArc_iff {u : Fin n} (a : ResArc (Fin n)) (hsrc : a.src = u) :
    ∃ (j : ℕ) (hj : j < 2 * n), slotArc u j hj = a := by
  rcases a with ⟨s, v, b⟩
  dsimp only at hsrc
  subst hsrc
  cases b
  · refine ⟨n + v.val, by omega, ?_⟩
    have hnot : ¬ n + v.val < n := by omega
    simp only [slotArc, dite_eq_right hnot, Nat.add_sub_cancel_left, Fin.eta]
  · refine ⟨v.val, by omega, ?_⟩
    simp only [slotArc, dite_eq_left v.isLt, Fin.eta]

theorem admissible_ne_endpoints {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)}
    (hord : AdmissibleOrdered f π ord) {a : ResArc (Fin n)} (ha : f.IsAdmissible π a) :
    a.src ≠ a.dst := by
  intro heq
  have hlt := hord.idxOf_lt a ha
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem ord_length_eq {ord : List (Fin n)} (hnd : ord.Nodup) (hmem : ∀ v : Fin n, v ∈ ord) :
    ord.length = n :=
  (hnd.length_eq_card_of_forall_mem hmem).trans (Fintype.card_fin n)

theorem admissibleOrdered_length_eq {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)}
    (hord : AdmissibleOrdered f π ord) : ord.length = n :=
  ord_length_eq hord.nodup hord.mem

theorem moveToFront_eq_cons {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) :
    moveToFront ord pos = u :: (ord.take pos ++ ord.drop (pos + 1)) := by
  simp [moveToFront, hget]

private theorem moveToFront_nodup_mem {ord : List (Fin n)} (hnd : ord.Nodup)
    (hmem : ∀ v : Fin n, v ∈ ord) {pos : ℕ} {u : Fin n} (hget : ord[pos]? = some u) :
    (moveToFront ord pos).Nodup ∧ (∀ v : Fin n, v ∈ moveToFront ord pos) := by
  rw [moveToFront_eq_cons hget]
  have hsplit := List.take_append_cons_drop hget
  rw [← hsplit] at hnd
  obtain ⟨hnd_take, hnd_cons, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨hu_not_drop, hnd_drop⟩ := List.nodup_cons.mp hnd_cons
  refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_take, hnd_drop, fun a ha b hb =>
      hdisj a ha b (List.mem_cons_of_mem u hb)⟩⟩, fun v => ?_⟩
  · intro hm
    rcases List.mem_append.mp hm with htake | hdrop
    · exact hdisj u htake u List.mem_cons_self rfl
    · exact hu_not_drop hdrop
  · have hv := hmem v
    rw [← hsplit, List.mem_append, List.mem_cons] at hv
    simp only [List.mem_cons, List.mem_append]
    tauto

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : ℕ) (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => by simp at hi
  | a :: t, hnd, 0, _ => by simp [List.idxOf_cons_self]
  | a :: t, hnd, i + 1, hi => by
    have hnd' := List.nodup_cons.mp hnd
    have hlt : i < t.length := by simpa using hi
    have hne : a ≠ t[i]'hlt := fun heq => hnd'.1 (heq ▸ List.getElem_mem hlt)
    simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne,
      idxOf_getElem_of_nodup hnd'.2 i hlt]

private theorem idxOf_eq_of_getElem?_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} {x : α} (hg : l[i]? = some x) : l.idxOf x = i := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  exact idxOf_getElem_of_nodup hnd i hlt

private theorem moveToFront_idxOf_lt {ord : List (Fin n)} {pos : ℕ} {u : Fin n}
    (hget : ord[pos]? = some u) {x y : Fin n} (hx : x ≠ u) (hy : y ≠ u)
    (hlt : ord.idxOf x < ord.idxOf y) :
    (moveToFront ord pos).idxOf x < (moveToFront ord pos).idxOf y := by
  rw [moveToFront_eq_cons hget]
  have hsplit := List.take_append_cons_drop hget
  set A := ord.take pos
  set B := ord.drop (pos + 1)
  rw [← hsplit] at hlt
  rw [List.idxOf_cons_ne _ hx.symm, List.idxOf_cons_ne _ hy.symm]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · rw [List.idxOf_append_of_mem hxA, List.idxOf_append_of_mem hyA] at hlt ⊢
    omega
  · rw [List.idxOf_append_of_mem hxA, List.idxOf_append_of_notMem hyA]
    have hxlt : A.idxOf x < A.length := List.idxOf_lt_length_iff.mpr hxA
    omega
  · rw [List.idxOf_append_of_notMem hxA, List.idxOf_append_of_mem hyA] at hlt
    have hylt : A.idxOf y < A.length := List.idxOf_lt_length_iff.mpr hyA
    omega
  · rw [List.idxOf_append_of_notMem hxA, List.idxOf_append_of_notMem hyA] at hlt ⊢
    rw [List.idxOf_cons_ne _ hx.symm, List.idxOf_cons_ne _ hy.symm] at hlt
    omega

private theorem relabel_preserves_invariants {ε : ℕ} {f : Pseudoflow M} {π : Fin n → ℤ}
    {ord : List (Fin n)} {pos : ℕ} {u : Fin n}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) (hord : AdmissibleOrdered f π ord)
    (hget : ord[pos]? = some u)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < f.resCap a → 0 ≤ resReducedCost M π a) :
    f.IsEpsOptimal (relabelPi π u ε) (ε : ℤ) ∧
      AdmissibleOrdered f (relabelPi π u ε) (moveToFront ord pos) ∧
      ∀ a : ResArc (Fin n), a.src ≠ u → ¬ f.IsAdmissible π a →
        ¬ f.IsAdmissible (relabelPi π u ε) a := by
  have hrc : ∀ a : ResArc (Fin n),
      resReducedCost M (relabelPi π u ε) a =
        resReducedCost M π a - (if a.src = u then (ε : ℤ) else 0) +
          (if a.dst = u then (ε : ℤ) else 0) := fun a => by
    unfold resReducedCost relabelPi
    by_cases hs : a.src = u <;> by_cases hd : a.dst = u <;> simp [hs, hd] <;> omega
  -- `ε`-optimality holds after lowering `π u` by `ε` because outgoing arcs had `c_π ≥ 0`.
  have hopt' : f.IsEpsOptimal (relabelPi π u ε) (ε : ℤ) := fun a ha => by
    rw [hrc a]
    by_cases hs : a.src = u <;> by_cases hd : a.dst = u
    · have h := hopt a ha
      simp [hs, hd]
      omega
    · have h := hno_out a hs ha
      simp [hs, hd]
      omega
    · have h := hopt a ha
      simp [hs, hd]
      omega
    · have h := hopt a ha
      simp [hs, hd]
      omega
  -- Moving `u` to the front restores a topological order since `u` has no incoming admissible arcs.
  obtain ⟨hnd', hmem'⟩ := moveToFront_nodup_mem hord.nodup hord.mem hget
  have hord' : AdmissibleOrdered f (relabelPi π u ε) (moveToFront ord pos) := by
    refine ⟨hnd', hmem', fun a ⟨hacap, harc⟩ => ?_⟩
    rw [hrc a] at harc
    by_cases hd : a.dst = u
    · exfalso
      by_cases hs : a.src = u
      · have h := hno_out a hs hacap
        simp [hs, hd] at harc
        omega
      · have h := hopt a hacap
        simp [hs, hd] at harc
        omega
    · by_cases hs : a.src = u
      · rw [moveToFront_eq_cons hget, hs, List.idxOf_cons_self,
          List.idxOf_cons_ne _ (Ne.symm hd)]
        omega
      · simp only [hs, hd, ↓reduceIte, sub_zero, add_zero] at harc
        exact moveToFront_idxOf_lt hget hs hd (hord.idxOf_lt a ⟨hacap, harc⟩)
  refine ⟨hopt', hord', fun a hne hna ⟨hacap, harc⟩ => ?_⟩
  rw [hrc a] at harc
  by_cases hd : a.dst = u
  · have h := hopt a hacap
    simp [hne, hd] at harc
    omega
  · simp only [hne, hd, ↓reduceIte, sub_zero, add_zero] at harc
    exact hna ⟨hacap, harc⟩

end BasicInvariants

/-! ### Deficit-path telescoping and sharp `3(n - 1)` relabeling bound -/

section Telescoping

variable {n : ℕ} {M : CostNetwork (Fin n) ℤ}

private def pseudoDiffRel (f₀ : M.Flow) (f : Pseudoflow M) (x y : Fin n) : Prop :=
  f.toFun x y < f₀ x y ∨ f₀ y x < f.toFun y x

private theorem exists_deficit_path {f₀ : M.Flow} {f : Pseudoflow M} {u : Fin n}
    (hpos : 0 < f.excess u) :
    ∃ w : Fin n, f.excess w < 0 ∧ Relation.ReflTransGen (pseudoDiffRel f₀ f) u w := by
  classical
  by_contra hnone
  push Not at hnone
  let S : Finset (Fin n) := Finset.univ.filter fun z =>
    Relation.ReflTransGen (pseudoDiffRel f₀ f) u z
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
  have hsum_pos : 0 < ∑ x ∈ S, f.excess x :=
    Finset.sum_pos'
      (fun x hx => not_lt.mp fun hlt => hnone x hlt (Finset.mem_filter.mp hx).2) ⟨u, huS, hpos⟩
  have hex_diff : ∀ x : Fin n,
      f.excess x = ∑ y : Fin n,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ))) := fun x => by
    have h0 := f₀.balance_eq x
    unfold Pseudoflow.excess
    simp only [Finset.sum_sub_distrib]
    omega
  have hcut : (∑ x ∈ S, f.excess x) =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ))) := by
    rw [Finset.sum_congr rfl fun x _ => hex_diff x]
    exact sum_sdiff_antisymm S (fun x y => (f.toFun y x : ℤ) - (f₀ y x : ℤ))
  have hnonpos :
      (∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ)))) ≤ 0 := by
    refine Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => ?_
    have hnot : ¬ pseudoDiffRel f₀ f x y := fun hxy =>
      (Finset.mem_sdiff.mp hy).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.tail hxy⟩)
    unfold pseudoDiffRel at hnot
    omega
  omega

private theorem step_potential_diff_le {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) {f : Pseudoflow M} {π : Fin n → ℤ}
    {x y : Fin n} (hrel : pseudoDiffRel f₀ f x y) {c : ℤ}
    (hstep : ∀ a : ResArc (Fin n), a.src = x → a.dst = y → 0 < f.resCap a →
      c ≤ resReducedCost M π a) :
    (π₀ x - π x) - (π₀ y - π y) ≤ 2 * (ε : ℤ) - c := by
  rcases hrel with hlt | hlt
  · have hf_cap : 0 < f.resCap ⟨x, y, true⟩ := by
      have hcap := f₀.le_cap x y
      simp only [Pseudoflow.resCap, ↓reduceIte]
      omega
    have hf0_cap : 0 < f₀.resCap ⟨y, x, false⟩ := by
      simp only [CostNetwork.Flow.resCap, Bool.false_eq_true, ↓reduceIte]
      omega
    have h1 := hstep ⟨x, y, true⟩ rfl rfl hf_cap
    have h2 := hopt₀ ⟨y, x, false⟩ hf0_cap
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    omega
  · have hf_cap : 0 < f.resCap ⟨x, y, false⟩ := by
      simp only [Pseudoflow.resCap, Bool.false_eq_true, ↓reduceIte]
      omega
    have hf0_cap : 0 < f₀.resCap ⟨y, x, true⟩ := by
      have hcap := f.le_cap y x
      simp only [CostNetwork.Flow.resCap, ↓reduceIte]
      omega
    have h1 := hstep ⟨x, y, false⟩ rfl rfl hf_cap
    have h2 := hopt₀ ⟨y, x, true⟩ hf0_cap
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    omega

private theorem path_potential_telescope {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) {f : Pseudoflow M} {π : Fin n → ℤ}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) :
    ∀ (p : List (Fin n)) (x y : Fin n),
      p.head? = some x → p.getLast? = some y →
      (∀ e ∈ p.consecutivePairs, pseudoDiffRel f₀ f e.fst e.snd) →
      (π₀ x - π x) - (π₀ y - π y) ≤ ((p.length - 1 : ℕ) : ℤ) * (3 * (ε : ℤ))
  | [], _, _, hh, _, _ => by simp at hh
  | [z], x, y, hh, hl, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl
    simp
  | z :: w :: qs, x, y, hh, hl, harcs => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : z = x := hh
    have hlast' : (w :: qs).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
    have h1 := step_potential_diff_le hopt₀ (harcs (z, w) (by simp))
      (fun a _ _ ha => hopt a ha)
    have ih := path_potential_telescope hopt₀ hopt (w :: qs) w y rfl hlast'
      fun e he => harcs e (List.mem_cons_of_mem _ he)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hcast : ((qs.length + 1 : ℕ) : ℤ) = (qs.length : ℤ) + 1 := by omega
    rw [hcast]
    nlinarith

/-- Sharp first-arc path telescoping bound: right before relabeling active vertex `u`,
`π₀ u - π u + ε ≤ 3 * (n - 1) * ε`. -/
private theorem relabel_potential_drop_le {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) {f : Pseudoflow M} {π : Fin n → ℤ}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) (hdef : ∀ w, f.excess w < 0 → π w = π₀ w)
    {u : Fin n} (hpos : 0 < f.excess u)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < f.resCap a → 0 ≤ resReducedCost M π a) :
    π₀ u - π u + (ε : ℤ) ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := by
  obtain ⟨w, hw_neg, hreach⟩ := exists_deficit_path (f₀ := f₀) hpos
  obtain ⟨p, hnd, hh, hl, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have huw : u ≠ w := fun heq => by
    subst heq
    omega
  have hlen : p.length ≤ n := by
    simpa [Fintype.card_fin] using hnd.length_le_card
  cases p with
  | nil => simp at hh
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : a = u := hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd hl huw
    | cons v₁ qs =>
      have hlast' : (v₁ :: qs).getLast? = some w := by simpa [List.getLast?_cons_cons] using hl
      have hfirst := step_potential_diff_le hopt₀ (harcs (a, v₁) (by simp))
        (fun arc hs _ hcap => hno_out arc hs hcap)
      have htail := path_potential_telescope hopt₀ hopt (v₁ :: qs) v₁ w rfl hlast'
        fun e he => harcs e (List.mem_cons_of_mem _ he)
      have hpw : π w = π₀ w := hdef w hw_neg
      simp only [List.length_cons, Nat.add_sub_cancel] at htail hlen
      have hle_n : qs.length + 1 ≤ n - 1 := by omega
      have h1 : π₀ a - π a + (ε : ℤ) ≤ ((qs.length + 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) := by
        push_cast
        linarith
      have h2 : ((qs.length + 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) ≤
          ((n - 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle_n) (by positivity)
      have h3 : ((n - 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) = (3 * (n - 1) : ℕ) * (ε : ℤ) := by
        push_cast
        ring
      omega

end Telescoping

/-! ### `DischargeInv`, `discharge` step invariants, and termination -/

section DischargeInvariants

/-- Loop invariant maintained across every push, cursor advance, and relabel inside `discharge`. -/
structure DischargeInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (ord₀ : List (Fin n)) (pos₀ : ℕ) (u : Fin n)
    (rel₀ : Fin n → ℕ) (nsp₀ : ℕ) (r : DischargeResult M) : Prop where
  /-- Current pseudoflow and potentials are `ε`-optimal. -/
  epsOpt : r.flow.IsEpsOptimal r.pi (ε : ℤ)
  /-- Admissible arcs respect the current vertex ordering. -/
  ordOk : AdmissibleOrdered r.flow r.pi (if r.didRelabel then moveToFront ord₀ pos₀ else ord₀)
  /-- If `u` has not been relabeled yet, every vertex strictly before `pos₀` remains inactive. -/
  prefixInact : r.didRelabel = false →
    ∀ i < pos₀, ∀ x, ord₀[i]? = some x → r.flow.excess x ≤ 0
  /-- Every vertex cursor lies in `[0, 2 * n]`. -/
  curLe : ∀ x, r.cur x ≤ 2 * n
  /-- No residual arc before cursor `r.cur x` is admissible. -/
  curInv : ∀ x j (_hj : j < r.cur x) (hj2 : j < 2 * n),
    ¬ r.flow.IsAdmissible r.pi (slotArc x j hj2)
  /-- Vertices with negative excess retain their phase-start potential `π₀`. -/
  deficitEq : ∀ w, r.flow.excess w < 0 → r.pi w = π₀ w
  /-- Each vertex potential equals `π₀ v - relCount v * ε`. -/
  piTrack : ∀ v, r.pi v = π₀ v - (r.relCount v : ℤ) * (ε : ℤ)
  /-- Every vertex is relabeled at most `3 * (n - 1)` times per phase. -/
  relBound : ∀ v, r.relCount v ≤ 3 * (n - 1)
  /-- Relabel counts of vertices other than `u` are untouched during `discharge u`. -/
  relOther : ∀ v, v ≠ u → r.relCount v = rel₀ v
  /-- Relabel count of `u` never decreases. -/
  relMono : rel₀ u ≤ r.relCount u
  /-- If `didRelabel = true`, then `u` was relabeled at least once. -/
  relIf : r.didRelabel = true → rel₀ u + 1 ≤ r.relCount u
  /-- If `didRelabel = false`, then `u`'s relabel count is unchanged. -/
  relNot : r.didRelabel = false → r.relCount u = rel₀ u
  /-- At most one nonsaturating push occurs per discharge, ending active status of `u`. -/
  nspBound : r.nonsatPushes ≤ nsp₀ + (if r.flow.excess u ≤ 0 then 1 else 0)

/-- Remaining per-vertex relabel-and-scan work potential for `u`. -/
@[expose] def uWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (u : Fin n)
    (r : DischargeResult M) : ℕ :=
  (3 * (n - 1) - r.relCount u) * (2 * n + 1) + (2 * n - r.cur u)

/-- Strict termination measure for `discharge` on vertex `u`. -/
@[expose] def dischargeRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (u : Fin n)
    (r : DischargeResult M) : ℕ :=
  uWork u r + (if 0 < r.flow.excess u then 1 else 0)

/-- Bundled postcondition for one step `r₁ = discharge M ε u 1 r` of an active vertex `u`. -/
structure DischargeStepPost {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (ord₀ : List (Fin n)) (pos₀ : ℕ) (u : Fin n)
    (rel₀ : Fin n → ℕ) (nsp₀ : ℕ) (r r₁ : DischargeResult M) : Prop where
  /-- `DischargeInv` is preserved. -/
  inv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r₁
  /-- `dischargeRank` strictly decreases. -/
  rank_lt : dischargeRank u r₁ < dischargeRank u r
  /-- Either `u` becomes inactive or `uWork u` drops by at least `1`. -/
  drop_or_done : r₁.flow.excess u ≤ 0 ∨ uWork u r₁ + 1 ≤ uWork u r
  /-- `uWork u` is nonincreasing. -/
  uWork_le : uWork u r₁ ≤ uWork u r
  /-- Cursors of vertices other than `u` are unchanged. -/
  cur_other : ∀ v, v ≠ u → r₁.cur v = r.cur v

variable {n : ℕ}

theorem discharge_of_not_pos (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n)
    (r : DischargeResult M) (h : ¬ 0 < r.flow.excess u) :
    ∀ fuel, discharge M ε u fuel r = r
  | 0 => rfl
  | fuel + 1 => by simp [discharge, h]

theorem discharge_succ_eq (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n)
    (fuel : ℕ) (r : DischargeResult M) :
    discharge M ε u (fuel + 1) r = discharge M ε u fuel (discharge M ε u 1 r) := by
  conv_lhs => unfold discharge
  conv_rhs =>
    rhs
    unfold discharge
  by_cases hact : 0 < r.flow.excess u
  · simp only [hact, ↓reduceIte]
    by_cases hlt : r.cur u < 2 * n
    · simp only [hlt, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [hlt, ↓reduceDIte]
      rfl
  · simp only [hact, ↓reduceIte]
    exact (discharge_of_not_pos M ε u r hact fuel).symm

private theorem curLe_update {cur : Fin n → ℕ} {u : Fin n} {val : ℕ}
    (hcur : ∀ x, cur x ≤ 2 * n) (hval : val ≤ 2 * n) (x : Fin n) :
    Function.update cur u val x ≤ 2 * n := by
  by_cases hxu : x = u
  · subst hxu
    simpa using hval
  · simp [Function.update_of_ne hxu, hcur x]

section StepProofs

variable {M : CostNetwork (Fin n) ℤ} {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
variable {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} {rel₀ : Fin n → ℕ} {nsp₀ : ℕ}

private theorem pushArc_preserves_prefixInact {r : DischargeResult M}
    (hget : ord₀[pos₀]? = some u)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    {a : ResArc (Fin n)} (ha_src : a.src = u) (ha_adm : r.flow.IsAdmissible r.pi a)
    (hne_end : a.src ≠ a.dst) {δ : ℕ} (hδ : δ ≤ r.flow.resCap a)
    (hrel : r.didRelabel = false) {i : ℕ} (hi : i < pos₀) {x : Fin n} (hgx : ord₀[i]? = some x) :
    (pushArc r.flow a δ hδ).excess x ≤ 0 := by
  have hord_raw : AdmissibleOrdered r.flow r.pi ord₀ := by
    simpa only [hrel, Bool.false_eq_true, ↓reduceIte] using hinv.ordOk
  have hord_u := idxOf_eq_of_getElem?_nodup hord_raw.nodup hget
  have hord_x := idxOf_eq_of_getElem?_nodup hord_raw.nodup hgx
  have hxa_dst : x ≠ a.dst := fun heq => by
    have hlt := hord_raw.idxOf_lt a ha_adm
    rw [ha_src, ← heq, hord_u, hord_x] at hlt
    omega
  have hxs : x ≠ a.src := ha_src.symm ▸ fun heq => by
    rw [heq, hord_u] at hord_x
    omega
  have hsame := pseudoflow_excess_pushArc r.flow hne_end δ hδ x
  rw [ite_eq_right hxs, ite_eq_right hxa_dst, sub_zero, add_zero] at hsame
  exact hsame.symm ▸ hinv.prefixInact hrel i hi x hgx

private theorem pushArc_preserves_curInv {r : DischargeResult M}
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hlt : r.cur u < 2 * n)
    (ha_adm : r.flow.IsAdmissible r.pi (slotArc u (r.cur u) hlt))
    {δ : ℕ} (hδ : δ ≤ r.flow.resCap (slotArc u (r.cur u) hlt))
    (x : Fin n) (j : ℕ)
    (hj : j < (if δ = r.flow.resCap (slotArc u (r.cur u) hlt)
      then Function.update r.cur u (r.cur u + 1) else r.cur) x)
    (hj2 : j < 2 * n) :
    ¬ (pushArc r.flow (slotArc u (r.cur u) hlt) δ hδ).IsAdmissible r.pi (slotArc x j hj2) := by
  split_ifs at hj with hsat
  · by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self] at hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact pushArc_preserves_not_admissible ha_adm hδ (hinv.curInv x j hj' hj2)
      · intro ⟨hcap', _⟩
        rw [pushArc_resCap_self, hsat, Nat.sub_self] at hcap'
        omega
    · exact pushArc_preserves_not_admissible ha_adm hδ
        (hinv.curInv x j (by simpa only [Function.update_of_ne hxu] using hj) hj2)
  · exact pushArc_preserves_not_admissible ha_adm hδ (hinv.curInv x j hj hj2)

private theorem discharge_push_step_inv (hget : ord₀[pos₀]? = some u)
    (r : DischargeResult M) (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hact : 0 < r.flow.excess u) (hlt : r.cur u < 2 * n)
    (hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hlt) ∧
      resReducedCost M r.pi (slotArc u (r.cur u) hlt) < 0) :
    DischargeStepPost M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r (discharge M ε u 1 r) := by
  set a := slotArc u (r.cur u) hlt
  set rcCap := r.flow.resCap a
  have ha_adm : r.flow.IsAdmissible r.pi a := hadm
  have hne_end : a.src ≠ a.dst := admissible_ne_endpoints hinv.ordOk ha_adm
  have ha_src : a.src = u := by
    simp only [a, slotArc]
    split_ifs <;> rfl
  set exNat := (r.flow.excess u).toNat
  set δ := min exNat rcCap
  set f' := pushArc r.flow a δ (Nat.min_le_right _ _)
  set cur' := if δ = rcCap then Function.update r.cur u (r.cur u + 1) else r.cur
  set nsp' := if δ < rcCap then r.nonsatPushes + 1 else r.nonsatPushes
  -- Track excess changes on `u` and on every other vertex after pushing `δ` along `a`.
  have hex_u : f'.excess u = r.flow.excess u - (δ : ℤ) := by
    simpa only [ha_src, ha_src ▸ hne_end, ↓reduceIte, add_zero] using
      pseudoflow_excess_pushArc r.flow hne_end δ (Nat.min_le_right _ _) u
  have hex_other : ∀ x, x ≠ u → r.flow.excess x ≤ f'.excess x := fun x hxu => by
    have hpush : f'.excess x = r.flow.excess x - (if x = a.src then (δ : ℤ) else 0) +
        (if x = a.dst then (δ : ℤ) else 0) :=
      pseudoflow_excess_pushArc r.flow hne_end δ (Nat.min_le_right _ _) x
    rw [ite_eq_right (ha_src.symm ▸ hxu), sub_zero] at hpush
    split_ifs at hpush <;> omega
  have hex_u_nonneg : 0 ≤ f'.excess u :=
    hex_u.symm ▸ sub_nonneg.mpr
      (le_trans (Int.ofNat_le.mpr (Nat.min_le_left exNat rcCap)) (by omega))
  -- Assemble the preserved `DischargeInv` record for the post-push state.
  have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀
      ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ :=
    { epsOpt := pushArc_preserves_epsOptimal (Int.natCast_nonneg ε) hinv.epsOpt ha_adm
        (Nat.min_le_right _ _)
      ordOk := pushArc_preserves_admissibleOrdered hinv.ordOk ha_adm (Nat.min_le_right _ _)
      prefixInact := fun hrel _ hi _ hgx =>
        pushArc_preserves_prefixInact hget hinv ha_src ha_adm hne_end (Nat.min_le_right _ _)
          hrel hi hgx
      curLe := fun x => by
        by_cases hsat : δ = rcCap <;>
          simp [cur', hsat, curLe_update hinv.curLe (val := r.cur u + 1) (by omega), hinv.curLe]
      curInv := fun x j hj hj2 =>
        pushArc_preserves_curInv hinv hlt ha_adm (Nat.min_le_right _ _) x j hj hj2
      deficitEq := fun w (hw : f'.excess w < 0) =>
        hinv.deficitEq w (lt_of_le_of_lt
          (hex_other w fun heq => absurd (heq ▸ hex_u_nonneg) (not_le.mpr hw)) hw)
      piTrack := hinv.piTrack
      relBound := hinv.relBound
      relOther := hinv.relOther
      relMono := hinv.relMono
      relIf := hinv.relIf
      relNot := hinv.relNot
      nspBound := by
        have hnsp := hinv.nspBound
        have hnot_le : ¬ r.flow.excess u ≤ 0 := by omega
        simp only [hnot_le, ↓reduceIte, add_zero] at hnsp
        dsimp only [nsp']
        split_ifs <;> omega }
  have hr1 : discharge M ε u 1 r = ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ := by
    simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte]
    exact ite_eq_left hadm
  rw [hr1]
  -- Case split on saturating (`δ = rcCap`, cursor advances) vs. nonsaturating (`f'.excess u = 0`).
  by_cases hsat : δ = rcCap
  · have hcu : cur' = Function.update r.cur u (r.cur u + 1) := ite_eq_left hsat
    have huw : uWork u ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ + 1 = uWork u r := by
      simp only [uWork, hcu, Function.update_self]
      omega
    refine ⟨hinv', ?_, Or.inr (by omega), by omega, fun v hvu => by
        change cur' v = r.cur v
        rw [hcu, Function.update_of_ne hvu]⟩
    simp only [dischargeRank, hact, ↓reduceIte]
    split_ifs <;> omega
  · have hcu : cur' = r.cur := ite_eq_right hsat
    have hδ_eq : δ = exNat := by omega
    have hnot_pos : ¬ 0 < f'.excess u := by omega
    refine ⟨hinv', ?_, Or.inl (not_lt.mp hnot_pos), by simp [uWork, hcu],
      fun v _ => congrFun hcu v⟩
    simp only [dischargeRank, uWork, hcu, hact, hnot_pos, ↓reduceIte]
    omega

private theorem relabel_preserves_discharge_ord {r : DischargeResult M}
    (hget : ord₀[pos₀]? = some u)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < r.flow.resCap a →
      0 ≤ resReducedCost M r.pi a) :
    AdmissibleOrdered r.flow (relabelPi r.pi u ε) (moveToFront ord₀ pos₀) ∧
      r.flow.IsEpsOptimal (relabelPi r.pi u ε) (ε : ℤ) ∧
      ∀ a : ResArc (Fin n), a.src ≠ u → ¬ r.flow.IsAdmissible r.pi a →
        ¬ r.flow.IsAdmissible (relabelPi r.pi u ε) a := by
  let ord₁ := if r.didRelabel then moveToFront ord₀ pos₀ else ord₀
  let p₁ := if r.didRelabel then 0 else pos₀
  have hget₁ : ord₁[p₁]? = some u := by
    cases hdid : r.didRelabel
    · simpa only [ord₁, p₁, hdid, Bool.false_eq_true, ↓reduceIte] using hget
    · simp only [ord₁, p₁, hdid, ↓reduceIte, moveToFront_eq_cons hget]
      rfl
  have hmtf : moveToFront ord₁ p₁ = moveToFront ord₀ pos₀ := by
    cases hdid : r.didRelabel
    · simp [ord₁, p₁, hdid]
    · simp only [ord₁, p₁, hdid, ↓reduceIte]
      rw [moveToFront_eq_cons hget]
      simp [moveToFront]
  obtain ⟨hopt', hord', hna'⟩ := relabel_preserves_invariants hinv.epsOpt hinv.ordOk hget₁ hno_out
  exact ⟨hmtf ▸ hord', hopt', hna'⟩

private theorem discharge_relabel_step_inv (hε : 0 < ε)
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) (hget : ord₀[pos₀]? = some u)
    (r : DischargeResult M) (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hact : 0 < r.flow.excess u) (hlt : ¬ r.cur u < 2 * n) :
    DischargeStepPost M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r (discharge M ε u 1 r) := by
  have hcur_eq : r.cur u = 2 * n := le_antisymm (hinv.curLe u) (not_lt.mp hlt)
  -- Since the cursor reached `2 * n`, vertex `u` has no admissible outgoing residual arcs.
  have hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < r.flow.resCap a →
      0 ≤ resReducedCost M r.pi a := fun a hs hcap => by
    obtain ⟨j, hj, hslot⟩ := mem_slotArc_iff a hs
    have hna := hinv.curInv u j (hcur_eq ▸ hj) hj
    rw [hslot] at hna
    exact not_lt.mp fun hlt0 => hna ⟨hcap, hlt0⟩
  -- Apply deficit-path telescoping to bound the incremented relabel count by `3 * (n - 1)`.
  have hdrop := relabel_potential_drop_le hopt₀ hinv.epsOpt hinv.deficitEq hact hno_out
  have hrel_lt : r.relCount u + 1 ≤ 3 * (n - 1) := by
    have htr := hinv.piTrack u
    have hmul : ((r.relCount u + 1 : ℕ) : ℤ) * (ε : ℤ) ≤
        ((3 * (n - 1) : ℕ) : ℤ) * (ε : ℤ) := by
      push_cast at htr hdrop ⊢
      linarith
    exact Int.ofNat_le.mp (le_of_mul_le_mul_right hmul (Int.natCast_pos.mpr hε))
  obtain ⟨hord', hopt', hna'⟩ := relabel_preserves_discharge_ord hget hinv hno_out
  have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀
      ⟨r.flow, relabelPi r.pi u ε, Function.update r.cur u 0,
        Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ :=
    { epsOpt := hopt'
      ordOk := by simpa only [↓reduceIte] using hord'
      prefixInact := fun h => by simp at h
      curLe := curLe_update hinv.curLe (Nat.zero_le _)
      curInv := fun x j hj hj2 => by
        by_cases hxu : x = u
        · subst hxu
          simp only [Function.update_self] at hj
          omega
        · have hsrc_ne : (slotArc x j hj2).src ≠ u := by
            simp only [slotArc]
            split_ifs <;> exact hxu
          exact hna' _ hsrc_ne
            (hinv.curInv x j (by simpa only [Function.update_of_ne hxu] using hj) hj2)
      deficitEq := fun w hw => by
        dsimp only at hw
        have hwu : w ≠ u := fun heq => by
          rw [heq] at hw
          omega
        simpa only [relabelPi, Function.update_of_ne hwu] using hinv.deficitEq w hw
      piTrack := fun v => by
        by_cases hvu : v = u
        · subst hvu
          simp only [relabelPi, Function.update_self, hinv.piTrack v]
          push_cast
          ring
        · simpa only [relabelPi, Function.update_of_ne hvu] using hinv.piTrack v
      relBound := fun v => by
        by_cases hvu : v = u
        · subst hvu
          simpa only [Function.update_self] using hrel_lt
        · simpa only [Function.update_of_ne hvu] using hinv.relBound v
      relOther := fun v hvu => by
        simpa only [Function.update_of_ne hvu] using hinv.relOther v hvu
      relMono := by simpa only [Function.update_self] using Nat.le_succ_of_le hinv.relMono
      relIf := fun _ => by simpa only [Function.update_self] using Nat.succ_le_succ hinv.relMono
      relNot := fun h => by simp at h
      nspBound := hinv.nspBound }
  have hr1 : discharge M ε u 1 r =
      ⟨r.flow, relabelPi r.pi u ε, Function.update r.cur u 0,
        Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ := by
    simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte]
  have huw : uWork u (discharge M ε u 1 r) + 1 = uWork u r := by
    rw [hr1]
    unfold uWork
    simp only [Function.update_self, hcur_eq, Nat.sub_self, Nat.sub_zero, add_zero]
    have hsub : 3 * (n - 1) - r.relCount u = (3 * (n - 1) - (r.relCount u + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, one_mul]
    omega
  rw [hr1] at huw ⊢
  refine ⟨hinv', ?_, Or.inr (by omega), by omega, fun v hvu => by
      simp only [Function.update_of_ne hvu]⟩
  unfold dischargeRank
  simp only [hact, ↓reduceIte]
  omega

theorem discharge_step_inv (hε : 0 < ε) (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (hget : ord₀[pos₀]? = some u) (r : DischargeResult M)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r) (hact : 0 < r.flow.excess u) :
    DischargeStepPost M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r (discharge M ε u 1 r) := by
  by_cases hlt : r.cur u < 2 * n
  · by_cases hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hlt) ∧
        resReducedCost M r.pi (slotArc u (r.cur u) hlt) < 0
    · exact discharge_push_step_inv hget r hinv hact hlt hadm
    · have hr1 : discharge M ε u 1 r =
          ⟨r.flow, r.pi, Function.update r.cur u (r.cur u + 1), r.relCount,
            r.nonsatPushes, r.didRelabel⟩ := by
        simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte, hadm]
      have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ (discharge M ε u 1 r) := by
        rw [hr1]
        exact { hinv with
          curLe := curLe_update hinv.curLe (by omega)
          curInv := fun x j hj hj2 => by
            by_cases hxu : x = u
            · subst hxu
              simp only [Function.update_self] at hj
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
              · exact hinv.curInv x j hj' hj2
              · exact hadm
            · simp only [Function.update_of_ne hxu] at hj
              exact hinv.curInv x j hj hj2 }
      refine ⟨hinv', ?_, Or.inr ?_, ?_, fun v hvu => by
          rw [hr1]
          simp only [Function.update_of_ne hvu]⟩
      · rw [hr1]
        unfold dischargeRank uWork
        simp only [Function.update_self, hact, ↓reduceIte]
        omega
      · rw [hr1]
        unfold uWork
        simp only [Function.update_self]
        omega
      · rw [hr1]
        unfold uWork
        simp only [Function.update_self]
        omega
  · exact discharge_relabel_step_inv hε hopt₀ hget r hinv hact hlt

private theorem discharge_spec (hε : 0 < ε) (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (hget : ord₀[pos₀]? = some u) :
    ∀ (fuel : ℕ) (r : DischargeResult M),
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      dischargeRank u r ≤ fuel →
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ (discharge M ε u fuel r) ∧
        (discharge M ε u fuel r).flow.excess u ≤ 0
  | 0, r, hinv, hrank => by
    unfold dischargeRank at hrank
    have hnot : ¬ 0 < r.flow.excess u := fun hpos => by simp [hpos] at hrank
    exact ⟨hinv, not_lt.mp hnot⟩
  | fuel + 1, r, hinv, hrank => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · obtain ⟨hinv₁, hrank₁, _, _, _⟩ := discharge_step_inv hε hopt₀ hget r hinv hact
      exact discharge_spec hε hopt₀ hget fuel _ hinv₁ (by omega)
    · rw [discharge_of_not_pos M ε u r hact 1, discharge_of_not_pos M ε u r hact fuel]
      exact ⟨hinv, not_lt.mp hact⟩

theorem discharge_cur_other_and_uWork (hε : 0 < ε) (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (hget : ord₀[pos₀]? = some u) :
    ∀ (fuel : ℕ) (r : DischargeResult M),
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      uWork u (discharge M ε u fuel r) ≤ uWork u r ∧
        ∀ v, v ≠ u → (discharge M ε u fuel r).cur v = r.cur v
  | 0, _, _ => ⟨le_rfl, fun _ _ => rfl⟩
  | fuel + 1, r, hinv => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · obtain ⟨hinv₁, _, _, huw₁, hcur₁⟩ := discharge_step_inv hε hopt₀ hget r hinv hact
      obtain ⟨huw₂, hcur₂⟩ := discharge_cur_other_and_uWork hε hopt₀ hget fuel _ hinv₁
      exact ⟨huw₂.trans huw₁, fun v hvu => (hcur₂ v hvu).trans (hcur₁ v hvu)⟩
    · rw [discharge_of_not_pos M ε u r hact 1, discharge_of_not_pos M ε u r hact fuel]
      exact ⟨le_rfl, fun _ _ => rfl⟩

end StepProofs

end DischargeInvariants

/-! ### Outer `RefineInv`, work potentials, and `refineLoop` specification -/

section RefineInvariants

/-- Outer relabel-to-front loop invariant for one `refine(ε)` phase. -/
structure RefineInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) : Prop where
  /-- Current pseudoflow and potentials are `ε`-optimal. -/
  epsOpt : st.flow.IsEpsOptimal st.pi (ε : ℤ)
  /-- `st.ord` is a topological order of the admissible graph. -/
  ordOk : AdmissibleOrdered st.flow st.pi st.ord
  /-- Scan position lies in `[0, n]`. -/
  posLe : st.pos ≤ n
  /-- Every vertex strictly before `st.pos` in `st.ord` is inactive. -/
  prefixInact : ∀ i < st.pos, ∀ x, st.ord[i]? = some x → st.flow.excess x ≤ 0
  /-- Every vertex cursor lies in `[0, 2 * n]`. -/
  curLe : ∀ x, st.cur x ≤ 2 * n
  /-- No residual arc before `st.cur x` is admissible. -/
  curInv : ∀ x j (_hj : j < st.cur x) (hj2 : j < 2 * n),
    ¬ st.flow.IsAdmissible st.pi (slotArc x j hj2)
  /-- Vertices with negative excess retain `π₀`. -/
  deficitEq : ∀ w, st.flow.excess w < 0 → st.pi w = π₀ w
  /-- Potential drop equals `relCount v * ε`. -/
  piTrack : ∀ v, st.pi v = π₀ v - (st.relCount v : ℤ) * (ε : ℤ)
  /-- Per-vertex relabel count is at most `3 * (n - 1)`. -/
  relBound : ∀ v, st.relCount v ≤ 3 * (n - 1)
  /-- Nonsaturating push bound `(∑ v, relCount v) * (n - 1) + st.pos`. -/
  nspBound : st.nonsatPushes ≤ (∑ v : Fin n, st.relCount v) * (n - 1) + st.pos

/-- Lexicographic outer termination measure for `refineLoop`. -/
@[expose] def refineRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  (3 * n * (n - 1) - ∑ v : Fin n, st.relCount v) * n + (n - st.pos)

/-- Total remaining per-vertex scan-and-relabel work across all vertices in `st`. -/
@[expose] def totalWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  ∑ v : Fin n, ((3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))

/-- Remaining global relabel budget in `st`. -/
@[expose] def remRel {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) : ℕ :=
  3 * n * (n - 1) - ∑ v : Fin n, st.relCount v

private theorem sum_relCount_le {n : ℕ} {rel : Fin n → ℕ} (hb : ∀ v, rel v ≤ 3 * (n - 1)) :
    (∑ v : Fin n, rel v) ≤ 3 * n * (n - 1) := by
  calc (∑ v : Fin n, rel v)
      ≤ ∑ _ : Fin n, 3 * (n - 1) := Finset.sum_le_sum fun v _ => hb v
    _ = n * (3 * (n - 1)) := by simp
    _ = 3 * n * (n - 1) := by ring

private theorem sum_fin_add_of_eq_other {n : ℕ} {f₀ f₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → f₁ v = f₀ v) :
    (∑ v : Fin n, f₁ v) + f₀ u = (∑ v : Fin n, f₀ v) + f₁ u := by
  rw [← Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ f₀ (Finset.mem_univ u),
    Finset.sum_congr rfl fun v hv => hother v (Finset.mem_erase.mp hv).1]
  ring

private theorem sum_relCount_ge_of_inc {n : ℕ} {rel₀ rel₁ : Fin n → ℕ} {u : Fin n}
    (hother : ∀ v, v ≠ u → rel₁ v = rel₀ v) (hinc : rel₀ u + 1 ≤ rel₁ u) :
    (∑ v : Fin n, rel₀ v) + 1 ≤ ∑ v : Fin n, rel₁ v := by
  have h := sum_fin_add_of_eq_other hother
  omega

theorem refineLoop_of_not_lt {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (st : RefineState M)
    (h : ¬ st.pos < n) : ∀ fuel, refineLoop M ε fuel st = st
  | 0 => rfl
  | fuel + 1 => by simp [refineLoop, h]

theorem refineLoop_succ_eq {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (fuel : ℕ)
    (st : RefineState M) :
    refineLoop M ε (fuel + 1) st = refineLoop M ε fuel (refineLoop M ε 1 st) := by
  conv_lhs => unfold refineLoop
  conv_rhs =>
    rhs
    unfold refineLoop
  by_cases hpos : st.pos < n
  · simp only [hpos, ↓reduceIte]
    cases hget : st.ord[st.pos]? with
    | none =>
      dsimp only [refineLoop]
      induction fuel with
      | zero => rfl
      | succ k _ => simp [refineLoop, hpos, hget]
    | some u => rfl
  · simp only [hpos, ↓reduceIte]
    exact (refineLoop_of_not_lt M ε st hpos fuel).symm

theorem refineInv_to_dischargeInit {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} {st : RefineState M}
    (hinv : RefineInv M ε f₀ π₀ st) (u : Fin n) :
    DischargeInv M ε f₀ π₀ st.ord st.pos u st.relCount st.nonsatPushes (initDischarge st) ∧
      dischargeRank u (initDischarge st) ≤ (3 * n + 1) * (2 * n + 1) + 2 := by
  refine ⟨{ epsOpt := hinv.epsOpt
            ordOk := by simpa [initDischarge] using hinv.ordOk
            prefixInact := fun _ => hinv.prefixInact
            curLe := hinv.curLe
            curInv := hinv.curInv
            deficitEq := hinv.deficitEq
            piTrack := hinv.piTrack
            relBound := hinv.relBound
            relOther := fun _ _ => rfl
            relMono := le_rfl
            relIf := fun h => by simp at h
            relNot := fun _ => rfl
            nspBound := by simp }, ?_⟩
  unfold dischargeRank uWork
  have h1 : 3 * (n - 1) - st.relCount u ≤ 3 * n := by omega
  have h2 : (3 * (n - 1) - st.relCount u) * (2 * n + 1) ≤ 3 * n * (2 * n + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : 2 * n - st.cur u ≤ 2 * n := Nat.sub_le _ _
  split_ifs <;> nlinarith

theorem refineLoop_one_eq {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {st : RefineState M} {u : Fin n} (hpos : st.pos < n) (hget : st.ord[st.pos]? = some u) :
    refineLoop M ε 1 st =
      refineNext st (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)) := by
  simp only [refineLoop, refineNext, hpos, ↓reduceIte, hget]

/-- Bundled postcondition for one outer step `st' = refineLoop M ε 1 st` discharging vertex `u`. -/
structure RefineStepPost {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (st : RefineState M) (u : Fin n) (st' : RefineState M) : Prop where
  /-- `RefineInv` is preserved. -/
  inv : RefineInv M ε f₀ π₀ st'
  /-- `refineRank` strictly decreases. -/
  rank_lt : refineRank st' < refineRank st
  /-- `totalWork` is nonincreasing. -/
  totalWork_le : totalWork st' ≤ totalWork st
  /-- The drop in `totalWork` matches the drop in `uWork u` during `discharge`. -/
  totalWork_diff :
    totalWork st - totalWork st' =
      uWork u (initDischarge st) -
        uWork u (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st))
  /-- `remRel` drops by at least `1` on a relabel and is preserved otherwise. -/
  remRel_step :
    if (discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)).didRelabel then
      remRel st' + 1 ≤ remRel st
    else remRel st' = remRel st

theorem refine_step_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (st : RefineState M) (hinv : RefineInv M ε f₀ π₀ st) (hpos : st.pos < n)
    {u : Fin n} (hget : st.ord[st.pos]? = some u) :
    RefineStepPost M ε f₀ π₀ st u (refineLoop M ε 1 st) := by
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨hdis_inv, hex_u_le⟩ :=
    discharge_spec hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st)
      hr₀_inv hr₀_rank
  obtain ⟨huw_le, hcur_other⟩ :=
    discharge_cur_other_and_uWork hε hopt₀ hget ((3 * n + 1) * (2 * n + 1) + 2)
      (initDischarge st) hr₀_inv
  set res := discharge M ε u ((3 * n + 1) * (2 * n + 1) + 2) (initDischarge st) with hres
  have hnsp_res : res.nonsatPushes ≤ st.nonsatPushes + 1 := by
    simpa only [hex_u_le, ↓reduceIte] using hdis_inv.nspBound
  -- Relate the global `totalWork` drop to the local `uWork u` drop.
  have htw_eq : ∀ (ord' : List (Fin n)) (pos' : ℕ),
      totalWork ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ ≤
          totalWork st ∧
        totalWork st -
            totalWork ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ =
          uWork u (initDischarge st) - uWork u res := by
    intro ord' pos'
    have hsum := sum_fin_add_of_eq_other (u := u)
      (f₀ := fun v => (3 * (n - 1) - st.relCount v) * (2 * n + 1) + (2 * n - st.cur v))
      (f₁ := fun v => (3 * (n - 1) - res.relCount v) * (2 * n + 1) + (2 * n - res.cur v))
      fun v hvu => by simp only [hdis_inv.relOther v hvu, hcur_other v hvu]
    unfold totalWork at hsum ⊢
    unfold uWork at huw_le ⊢
    dsimp only [initDischarge] at huw_le ⊢
    omega
  have mkInv : ∀ (ord' : List (Fin n)) (pos' : ℕ),
      AdmissibleOrdered res.flow res.pi ord' → pos' ≤ n →
      (∀ i < pos', ∀ x : Fin n, ord'[i]? = some x → res.flow.excess x ≤ 0) →
      res.nonsatPushes ≤ (∑ v : Fin n, res.relCount v) * (n - 1) + pos' →
      RefineInv M ε f₀ π₀ ⟨res.flow, res.pi, res.cur, ord', pos', res.relCount, res.nonsatPushes⟩ :=
    fun _ _ hord hple hpre hnsp =>
      { epsOpt := hdis_inv.epsOpt
        ordOk := hord
        posLe := hple
        prefixInact := hpre
        curLe := hdis_inv.curLe
        curInv := hdis_inv.curInv
        deficitEq := hdis_inv.deficitEq
        piTrack := hdis_inv.piTrack
        relBound := hdis_inv.relBound
        nspBound := hnsp }
  rw [refineLoop_one_eq hpos hget, refineNext]
  -- Split on whether `discharge` relabeled `u` (move-to-front, `pos := 1`) or advanced `pos`.
  cases hdid : res.didRelabel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi st.ord := by
      simpa only [hdid, Bool.false_eq_true, ↓reduceIte] using hdis_inv.ordOk
    have hsum_eq : (∑ v : Fin n, res.relCount v) = ∑ v : Fin n, st.relCount v :=
      Finset.sum_congr rfl fun v _ =>
        if hvu : v = u then hvu ▸ hdis_inv.relNot hdid else hdis_inv.relOther v hvu
    have hinv' := mkInv st.ord (st.pos + 1) hord_res (by omega)
      (fun i hi x hgx => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact hdis_inv.prefixInact hdid i hi' x hgx
        · rw [hget, Option.some.injEq] at hgx
          exact hgx ▸ hex_u_le)
      (by
        rw [hsum_eq]
        exact Nat.le_trans hnsp_res (Nat.add_le_add_right hinv.nspBound 1))
    obtain ⟨htw1, htw2⟩ := htw_eq st.ord (st.pos + 1)
    refine ⟨hinv', ?_, htw1, htw2,
      by simp only [remRel, ← hres, hdid, Bool.false_eq_true, ↓reduceIte, hsum_eq]⟩
    simp only [refineRank, ← hres, hsum_eq]
    omega
  · simp only [↓reduceIte]
    have hord_res : AdmissibleOrdered res.flow res.pi (moveToFront st.ord st.pos) := by
      simpa only [hdid, ↓reduceIte] using hdis_inv.ordOk
    have hsum_inc : (∑ v : Fin n, st.relCount v) + 1 ≤ ∑ v : Fin n, res.relCount v :=
      sum_relCount_ge_of_inc hdis_inv.relOther (hdis_inv.relIf hdid)
    have hsum_le : (∑ v : Fin n, res.relCount v) ≤ 3 * n * (n - 1) :=
      sum_relCount_le hdis_inv.relBound
    have hinv' := mkInv (moveToFront st.ord st.pos) 1 hord_res (by omega)
      (fun i hi x hgx => by
        obtain rfl : i = 0 := by omega
        rw [moveToFront_eq_cons hget] at hgx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgx
        exact hgx ▸ hex_u_le)
      (by stride_omega [hinv.nspBound])
    obtain ⟨htw1, htw2⟩ := htw_eq (moveToFront st.ord st.pos) 1
    refine ⟨hinv', ?_, htw1, htw2, ?_⟩
    · unfold refineRank
      rw [← hres]
      stride_omega
    · simp only [remRel, ← hres, hdid, ↓reduceIte]
      omega

private theorem refineLoop_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    ∀ (fuel : ℕ) (st : RefineState M),
      RefineInv M ε f₀ π₀ st → refineRank st ≤ fuel →
      RefineInv M ε f₀ π₀ (refineLoop M ε fuel st) ∧ (refineLoop M ε fuel st).pos = n
  | 0, st, hinv, hrank => by
    unfold refineRank at hrank
    have hle := hinv.posLe
    have hsub : n - st.pos ≤ 0 := Nat.le_of_add_left_le hrank
    simp only [refineLoop]
    exact ⟨hinv, by omega⟩
  | fuel + 1, st, hinv, hrank => by
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < n
    · have hlen := admissibleOrdered_length_eq hinv.ordOk
      have hget : st.ord[st.pos]? = some (st.ord[st.pos]'(hlen.symm ▸ hpos)) :=
        List.getElem?_eq_getElem _
      obtain ⟨hinv₁, hrank₁, _, _, _⟩ := refine_step_inv hε hopt₀ st hinv hpos hget
      exact refineLoop_spec hε hopt₀ fuel _ hinv₁ (by omega)
    · rw [refineLoop_of_not_lt M ε st hpos 1, refineLoop_of_not_lt M ε st hpos fuel]
      exact ⟨hinv, by have := hinv.posLe; omega⟩

theorem initRefineState_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ}
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} :
    RefineInv M ε f₀ π₀ (initRefineState M (ofFlow f₀) π₀) ∧
      refineRank (initRefineState M (ofFlow f₀) π₀) ≤ 3 * n * n * n + n + 1 := by
  have h0opt := saturateNeg_zero_optimal M (ofFlow f₀) π₀
  refine ⟨{ epsOpt := fun a ha => by
              have h := h0opt a ha
              dsimp only [initRefineState]
              omega
            ordOk := ⟨List.nodup_finRange n, List.mem_finRange, fun a ⟨hcap, hlt⟩ => by
              have h := h0opt a hcap
              dsimp only [initRefineState] at hlt
              omega⟩
            posLe := Nat.zero_le n
            prefixInact := fun _ hi => by
              dsimp only [initRefineState] at hi
              omega
            curLe := fun _ => Nat.zero_le _
            curInv := fun _ _ hj => by
              dsimp only [initRefineState] at hj
              omega
            deficitEq := fun _ _ => rfl
            piTrack := fun _ => by simp
            relBound := fun _ => Nat.zero_le _
            nspBound := by simp }, ?_⟩
  unfold refineRank
  simp only [Finset.sum_const_zero, Nat.sub_zero]
  have h1 : 3 * n * (n - 1) * n ≤ 3 * n * n * n := by
    have hle : n - 1 ≤ n := Nat.sub_le n 1
    gcongr
  omega

theorem refinePhase_inv {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    RefineInv M ε f₀ π₀
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)) ∧
      (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).pos = n := by
  obtain ⟨hinv₀, hrank₀⟩ := initRefineState_inv (M := M) (ε := ε) (f₀ := f₀) (π₀ := π₀)
  exact refineLoop_spec hε hopt (3 * n * n * n + n + 1) _ hinv₀ hrank₀

theorem refinePhase_core_bounds {n : ℕ} {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (hε : 0 < ε)
    {f₀ : M.Flow} {π₀ : Fin n → ℤ} (hopt : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) :
    (∀ v, (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).flow.excess v = 0) ∧
      (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).flow.IsEpsOptimal
        (refineLoop M ε (3 * n * n * n + n + 1)
          (initRefineState M (ofFlow f₀) π₀)).pi (ε : ℤ) ∧
      AdmissibleOrdered
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).flow
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).pi
        (refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)).ord ∧
      (∑ v : Fin n, (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).relCount v) ≤ 3 * n * (n - 1) ∧
      (refineLoop M ε (3 * n * n * n + n + 1)
        (initRefineState M (ofFlow f₀) π₀)).nonsatPushes ≤ 3 * n ^ 3 ∧
      (∀ v,
        0 ≤ π₀ v - (refineLoop M ε (3 * n * n * n + n + 1)
            (initRefineState M (ofFlow f₀) π₀)).pi v ∧
        π₀ v - (refineLoop M ε (3 * n * n * n + n + 1)
            (initRefineState M (ofFlow f₀) π₀)).pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ)) := by
  obtain ⟨hinv, hpos⟩ := refinePhase_inv hε hopt
  set st := refineLoop M ε (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)
  have hle0 : ∀ v : Fin n, st.flow.excess v ≤ 0 := fun v => by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hinv.ordOk.mem v)
    have hlen := admissibleOrdered_length_eq hinv.ordOk
    exact hinv.prefixInact i (by omega) v ((List.getElem?_eq_getElem hi).trans (congrArg some hget))
  have hex0 : ∀ v : Fin n, st.flow.excess v = 0 :=
    pseudoflow_excess_eq_zero_of_le_zero f₀ st.flow hle0
  have hsum_rel : (∑ v : Fin n, st.relCount v) ≤ 3 * n * (n - 1) :=
    sum_relCount_le hinv.relBound
  have hnsp : st.nonsatPushes ≤ 3 * n ^ 3 := by
    have h1 := hinv.nspBound
    rw [hpos] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1 ⊢
      omega
    · have h2 : (∑ v : Fin n, st.relCount v) * (n - 1) ≤ 3 * n * (n - 1) * (n - 1) :=
        Nat.mul_le_mul_right (n - 1) hsum_rel
      have h3 : 3 * n * (n - 1) * (n - 1) + n ≤ 3 * n ^ 3 := by
        rcases n with _ | _ | k
        · omega
        · simp
        · have hpoly : 3 * (k + 2) * (k + 1) * (k + 1) + (k + 2) ≤ 3 * (k + 2) ^ 3 := by nlinarith
          simpa using hpoly
      omega
  have hpi : ∀ v, 0 ≤ π₀ v - st.pi v ∧ π₀ v - st.pi v ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := fun v => by
    have htr := hinv.piTrack v
    have hrb := hinv.relBound v
    refine ⟨?_, ?_⟩
    · have hnn : (0 : ℤ) ≤ (st.relCount v : ℤ) * (ε : ℤ) := by positivity
      omega
    · have hmul : (st.relCount v : ℤ) * (ε : ℤ) ≤ ((3 * (n - 1) : ℕ) : ℤ) * (ε : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hrb) (Int.natCast_nonneg ε)
      omega
  exact ⟨hex0, hinv.epsOpt, hinv.ordOk, hsum_rel, hnsp, hpi⟩

end RefineInvariants

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
