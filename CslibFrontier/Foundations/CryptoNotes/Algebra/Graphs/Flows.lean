/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! # Flows and Hall's theorem

The theorem of Gale and Hoffman on feasible flows, and its consequences: max-flow min-cut and the
weighted form of Hall's
theorem. The values lie in any ordered ring, so `ℝ` gives the fractional statements and `ℤ` the
integral ones.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace Flow
variable {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K]
variable (tail head : E → V)

/-- The total of `f` on the edges out of `v`, less its total on the edges into `v`. -/
def netOut (f : E → K) (v : V) : K := ∑ e with tail e = v, f e - ∑ e with head e = v, f e

/-- The total of `c` on the edges that leave `S`. -/
def capacity (c : E → K) (S : Finset V) : K := ∑ e with tail e ∈ S ∧ head e ∉ S, c e

omit [Fintype V] [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_netOut (f : E → K) (S : Finset V) :
    ∑ v ∈ S, netOut tail head f v = capacity tail head f S - capacity head tail f S := by
  simp only [netOut, capacity, sum_filter, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
  by_cases tail e ∈ S <;> by_cases head e ∈ S <;> simp [*]

/-- The most that one edge can carry out of `S`. -/
private def room (l u : E → K) (S : Finset V) (e : E) : K :=
  (if tail e ∈ S ∧ head e ∉ S then u e else 0) - if head e ∈ S ∧ tail e ∉ S then l e else 0

omit [Fintype V] in
/-- The value on one edge can be fixed without violating a cut, because the slack of the cuts is
submodular. -/
private theorem fix_edge [Finite V] [DecidableEq E] {l u : E → K} {b : V → K} (hlu : ∀ e, l e ≤ u e)
    (h : ∀ S, ∑ v ∈ S, b v ≤ ∑ e, room tail head l u S e) (a : E) : ∃ t, l a ≤ t ∧ t ≤ u a ∧
      ∀ S, ∑ v ∈ S, b v ≤ ∑ e, room tail head (Function.update l a t) (Function.update u a t) S e :=
          haveI := Fintype.ofFinite V;
          by
  obtain ⟨rest, hrest⟩ : ∃ rest : Finset V → K, ∀ S,
    rest S = ∑ e ∈ univ.erase a, room tail head l u S e - ∑ v ∈ S, b v := ⟨_, fun _ => rfl⟩
  have old (S) : 0 ≤ rest S + room tail head l u S a := by
    have := h S
    rw [← add_sum_erase _ _ (mem_univ a)] at this
    rw [hrest]; linarith
  have submodular (S T) : rest (S ∪ T) + rest (S ∩ T) ≤ rest S + rest T := by
    have : ∑ e ∈ univ.erase a, (room tail head l u (S ∪ T) e + room tail head l u (S ∩ T) e) ≤
        ∑ e ∈ univ.erase a, (room tail head l u S e + room tail head l u T e) :=
            sum_le_sum fun e _ => by
      by_cases h₁ : tail e ∈ S <;>
          by_cases h₂ : head e ∈ S <;> by_cases h₃ : tail e ∈ T <;> by_cases h₄ : head e ∈ T <;>
        simp [room, h₁, h₂, h₃, h₄, hlu e]
    simp only [sum_add_distrib] at this
    simp only [hrest]
    linarith [sum_union_inter (s₁ := S) (s₂ := T) (f := b)]
  -- The least value that satisfies the lower bound and all the cuts that the edge leaves.
  let need (S : Finset V) : K := if tail a ∈ S ∧ head a ∉ S then -rest S else l a
  obtain ⟨S, -, hS⟩ := exists_max_image univ need univ_nonempty
  refine ⟨need S, by simpa [need] using hS ∅ (mem_univ _), ?_, fun T => ?_⟩
  · have := old S
    by_cases h₁ : tail a ∈ S <;>
        by_cases h₂ : head a ∈ S <;> simp [need, room, h₁, h₂, hlu a] at this ⊢
    linarith
  rw [← add_sum_erase _ _ (mem_univ a), sum_congr (s₁ := univ.erase a) rfl (g :=
      room tail head l u T) fun e he => by
    simp [room, Function.update_of_ne (ne_of_mem_erase he)]]
  have hT := old T; have hU := old (S ∪ T); have hI := old (S ∩ T); have hm := hS T (mem_univ _)
  have := submodular S T; have := hrest T
  generalize ∑ e ∈ univ.erase a, room tail head l u T e = r at *
  by_cases h₁ : tail a ∈ S <;>
      by_cases h₂ : head a ∈ S <;> by_cases h₃ : tail a ∈ T <;> by_cases h₄ : head a ∈ T <;>
    simp only [need, room, h₁, h₂, h₃, h₄, mem_union, mem_inter, Function.update_self, not_true,
        not_false_iff, and_true,
      and_false, or_true, or_false, ite_true, ite_false] at hT hU hI hm ⊢ <;> linarith

/-- The theorem of Gale and Hoffman: there is a flow between `l` and `u` with net outflow `b`,
unless some set has more to
send than its edges allow. -/
theorem exists_feasible {l u : E → K} {b : V → K} (hlu : ∀ e, l e ≤ u e) (hb : ∑ v, b v = 0)
    (h : ∀ S, ∑ v ∈ S, b v ≤ capacity tail head u S - capacity head tail l S) :
    ∃ f : E → K, (∀ e, l e ≤ f e ∧ f e ≤ u e) ∧ ∀ v, netOut tail head f v = b v := by
  classical
  have eq (l u : E → K) (S) : capacity tail head u S - capacity head tail l S = ∑ e,
      room tail head l u S e := by
    simp only [capacity, room, sum_filter, sum_sub_distrib]
  have fix (F : Finset E) : ∃ l' u' : E → K, (∀ e,
      l e ≤ l' e ∧ l' e ≤ u' e ∧ u' e ≤ u e) ∧ (∀ e ∈ F, l' e = u' e) ∧
      ∀ S, ∑ v ∈ S, b v ≤ ∑ e, room tail head l' u' S e := by
    induction F using Finset.induction_on with
    | empty => exact ⟨l, u, by simpa, by simp, fun S => eq l u S ▸ h S⟩
    | insert a F _ ih =>
      obtain ⟨l', u', h₁, h₂, h₃⟩ := ih
      obtain ⟨t, lo, hi, ht⟩ := fix_edge tail head (fun e => (h₁ e).2.1) h₃ a
      refine ⟨_, _, fun e => ?_, fun e he => ?_, ht⟩ <;> obtain rfl | ne := eq_or_ne e a
      · simpa using ⟨(h₁ e).1.trans lo, hi.trans (h₁ e).2.2⟩
      · simpa [ne] using h₁ e
      · simp
      · simpa [ne] using h₂ e (by simpa [ne] using he)
  obtain ⟨f, f', h₁, h₂, h₃⟩ := fix univ
  obtain rfl : f = f' := funext fun e => h₂ e (mem_univ _)
  have le (v) : b v ≤ netOut tail head f v := by simpa [← eq, ← sum_netOut] using h₃ {v}
  refine ⟨f, fun e =>
      ⟨(h₁ e).1, (h₁ e).2.2⟩, fun v =>
      ((sum_eq_sum_iff_of_le (s := univ) fun v _ => le v).1 ?_ v (mem_univ _)).symm⟩
  simp [hb, sum_netOut, capacity]

omit [Fintype V] in
/-- No flow sends more out of a set than the capacity of its cut. -/
theorem sum_netOut_le_capacity {f c : E → K} (h : ∀ e, 0 ≤ f e ∧ f e ≤ c e) (S : Finset V) :
    ∑ v ∈ S, netOut tail head f v ≤ capacity tail head c S := by
  rw [sum_netOut]
  exact (sub_le_self _ (sum_nonneg fun e _ => (h e).1)).trans (sum_le_sum fun e _ => (h e).2)

omit [Fintype V] in
/-- If every cut between `s` and `t` has capacity at least `x`, then some flow sends `x` from `s` to
`t`. -/
theorem exists_flow_of_le_capacity [Finite V] {c : E → K} (hc : ∀ e,
    0 ≤ c e) {s t : V} (hst : s ≠ t) {x : K} (hx : 0 ≤ x)
    (h : ∀ S, s ∈ S → t ∉ S → x ≤ capacity tail head c S) :
    ∃ f : E → K, (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ (∀ v, v ≠ s → v ≠ t → netOut tail head f v = 0) ∧
      netOut tail head f s = x ∧ netOut tail head f t = -x := by
  have := Fintype.ofFinite V
  obtain ⟨f, hf, hn⟩ := exists_feasible tail head (l := 0) (u := c)
    (b := fun v =>
        (if v = s then x else 0) - if v = t then x else 0) hc (by
        simp [sum_sub_distrib]) fun S => by
      have : 0 ≤ capacity tail head c S := sum_nonneg fun e _ => hc e
      rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq',
          show capacity head tail (0 : E → K) S = 0 by simp [capacity]]
      split_ifs with hs ht <;> first | linarith | linarith [h S hs ht]
  exact ⟨f, hf, fun v hs ht => by simp [hn, hs, ht], by simp [hn, hst], by simp [hn, hst.symm]⟩

omit [Fintype V] in
/-- The max-flow min-cut theorem. -/
theorem max_flow_min_cut [Finite V] {c : E → K} (hc : ∀ e, 0 ≤ c e) {s t : V} (hst : s ≠ t) :
    ∃ (f : E → K) (S : Finset V), (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ (∀ v,
        v ≠ s → v ≠ t → netOut tail head f v = 0) ∧
      s ∈ S ∧ t ∉ S ∧ netOut tail head f s = capacity tail head c S := by
  have := Fintype.ofFinite V
  obtain ⟨S, hS, least⟩ :=
      exists_min_image {S : Finset V |
      s ∈ S ∧ t ∉ S} (capacity tail head c) ⟨{s}, by simp [hst.symm]⟩
  obtain ⟨f, h₁, h₂, h₃, -⟩ := exists_flow_of_le_capacity tail head hc hst (x :=
      capacity tail head c S)
    (sum_nonneg fun e _ => hc e) fun T hs ht => least T (by simp [hs, ht])
  exact ⟨f, S, h₁, h₂, (mem_filter.1 hS).2.1, (mem_filter.1 hS).2.2, h₃⟩

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]

/-- The weighted form of Hall's theorem: the supplies `a` can be sent to neighbors with the
capacities `b`, provided that
every set of suppliers has enough capacity among its neighbors. -/
theorem exists_transport (N : L → Finset R) {a : L → K} {b : R → K} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j,
    0 ≤ b j)
    (h : ∀ S : Finset L, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion N, b j) :
    ∃ f : L → R → K, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, j ∉ N i → f i j = 0) ∧ (∀ i, ∑ j,
        f i j = a i) ∧ ∀ j, ∑ i, f i j ≤ b j := by
  classical
  let u : L × R ⊕ R → K := Sum.elim (fun p => if p.2 ∈ N p.1 then a p.1 else 0) b
  have hu : ∀ e, 0 ≤ u e := by
    rintro (p | j)
    · simp only [u, Sum.elim_inl]; split_ifs <;> simp [ha]
    · exact hb j
  obtain ⟨f, hf, hn⟩ := exists_feasible (V := L ⊕ Option R) (E := L × R ⊕ R) (Sum.elim (fun p =>
      .inl p.1) fun j => .inr j)
    (Sum.elim (fun p => .inr p.2) fun _ => .inr none) (l := 0) (u := u)
    (b := Sum.elim a fun o =>
        o.elim (-∑ i, a i) fun _ =>
        0) hu (by simp [Fintype.sum_sum_type, Fintype.sum_option]) fun S => by
      rw [show capacity _ _ (0 : L × R ⊕ R → K) S = 0 by
          simp [capacity], sub_zero, ← filter_univ_mem S, sum_filter,
        filter_univ_mem]
      simp only [Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim,
          ite_self, sum_const_zero,
        add_zero]
      by_cases sink : .inr none ∈ S
      · refine le_trans ?_ (sum_nonneg fun e _ => hu e)
        rw [ite_eq_left sink, ← sub_eq_add_neg, sub_nonpos]
        exact sum_le_sum fun i _ => by split_ifs <;> simp [ha]
      let T : Finset L := {i | ∀ j ∈ N i, .inr (some j) ∈ S}
      have hall := (h T).trans (sum_le_sum_of_subset_of_nonneg (t := {j | .inr (some j) ∈ S})
        (fun j hj =>
            by obtain ⟨i, hi, hj⟩ :=
            mem_biUnion.1 hj; simpa using (mem_filter.1 hi).2 j hj) fun j _ _ => hb j)
      simp only [T, sum_filter] at hall
      simp only [capacity, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
          Sum.elim_inr, sink,
        not_false_iff, and_true, ite_false, add_zero]
      refine le_trans ?_ (add_le_add le_rfl hall)
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have nn : ∀ j ∈ univ, 0 ≤ if .inl i ∈ S ∧ .inr (some j) ∉ S then u (.inl (i, j)) else 0 :=
          fun j _ => by
        split_ifs; exacts [hu _, le_rfl]
      have := sum_nonneg nn
      by_cases hi : .inl i ∈ S
      · by_cases all : ∀ j ∈ N i, .inr (some j) ∈ S
        · rw [ite_eq_left hi, ite_eq_left all]; exact le_add_of_nonneg_left this
        · rw [ite_eq_left hi, ite_eq_right all, add_zero]
          obtain ⟨j, hj, out⟩ : ∃ j ∈ N i, .inr (some j) ∉ S := by simpa using all
          exact le_trans (by simp [u, hi, hj, out]) (single_le_sum nn (mem_univ j))
      · rw [ite_eq_right hi]; exact add_nonneg this (by split_ifs <;> simp [ha])
  simp only [netOut, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type] at hn
  refine ⟨fun i j =>
      f (.inl (i, j)), fun i j =>
      (hf _).1, fun i j n => le_antisymm ?_ (hf _).1, fun i => ?_, fun j => ?_⟩
  · simpa [u, n] using (hf (.inl (i, j))).2
  · simpa using hn (.inl i)
  · have : f (.inr j) = ∑ i, f (.inl (i, j)) := by simpa [sub_eq_zero] using hn (.inr j)
    exact this ▸ (hf (.inr j)).2

/-- The weighted form of Hall's theorem with a defect `d`: all but `d` of the supply can be sent. -/
theorem exists_transport_of_defect (N : L → Finset R) {a : L → K} {b : R → K} {d : K} (ha : ∀ i,
    0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ S : Finset L, ∑ i ∈ S, a i ≤ ∑ j ∈ S.biUnion N, b j + d) :
    ∃ f : L → R → K, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, j ∉ N i → f i j = 0) ∧ (∀ i, ∑ j,
        f i j ≤ a i) ∧ (∀ j, ∑ i, f i j ≤ b j) ∧
      ∑ i, a i - d ≤ ∑ i, ∑ j, f i j := by
  have hd : 0 ≤ d := by simpa using h ∅
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_transport (fun i =>
      insert none ((N i).image some)) (b := fun o => o.elim d b) ha
    (fun o => by cases o <;> simp [hd, hb]) fun S => by
      obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
      · simp
      have hS : (S.biUnion fun i => insert none ((N i).image some)) =
          insert none ((S.biUnion N).image some) := by
        ext (_ | j)
        · simp only [mem_biUnion, mem_insert, mem_image, reduceCtorEq, and_false, exists_false,
            or_false, and_true, iff_true]
          exact ⟨i, hi⟩
        · simp
      rw [hS, sum_insert (by simp), sum_image (by simp [Set.InjOn]), add_comm]
      exact h S
  simp only [Fintype.sum_option] at h₃
  refine ⟨fun i j =>
      f i j, fun i j =>
      h₁ i j, fun i j n => h₂ i j (by simpa), fun i => by linarith [h₃ i, h₁ i none],
    fun j => h₄ j, ?_⟩
  have : ∑ i, f i none ≤ d := h₄ none
  simp only [← h₃, sum_add_distrib]
  linarith

end Flow

end Cslib.CryptoNotes
