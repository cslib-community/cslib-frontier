/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Prefix.OptimalDepth.Recurrence
public import CslibFrontier.Computability.Circuit.Prefix.OptimalDepth.Trees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting outputs of a generalized prefix tree

The auxiliary bound `(t.outCount : ℝ) ≤ W k r d h` for the segment trees used in the proof of
Sergeev's theorem [Sergeev2025PrefixDepth]. At a split `m`, stop following edges when their
target reaches `m`. This counts the left part without rebuilding the tree. A branch entering
the right part must land exactly at `m`, so at most one branch crosses. A direct crossing
uses a root slot; any deeper crossing takes at least two levels.

## Main results

* `Cslib.Circuits.Prefix.GenPrefixTree.outCount_le_W`: bounds `t.outCount` by `W k r d h` when
  the interval tree `I` on `[a, b)` has depth at most `d` and `t` has height at most `h`.
  Every node has at most `k` uses, and the root also has at most `r`. All states are below `b`,
  with no prescribed start. Steps copy a state or advance along a proper interval of `I`.
  Each state occurs at most once as an output and at most once as a `mul` target.

## References

* [I. S. Sergeev, *A Note on the Depth of Optimal Fanout-Bounded Prefix
  Circuits*][Sergeev2025PrefixDepth]
-/

public section

namespace Cslib.Circuits.Prefix

/-- At fanout two the depth-two split can fail for the real estimates. In that case
the height bound alone fits. Here `r` counts the root uses retained on the left. -/
private theorem split_or_height {k r d h : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hrk : r ≤ k) :
    W k r d (h + 2) + V k d h ≤ W k r (d + 1) (h + 2) ∨
      (k : ℝ) ^ (h + 2) ≤ W k r (d + 1) (h + 2) := by
  obtain rfl | hk3 := hk.eq_or_lt
  · obtain rfl := hr.antisymm hrk
    rw [W_eq_V le_rfl, W_eq_V le_rfl, Nat.cast_ofNat]
    have step (i j : ℕ) : V 2 (i + 1) (j + 1) = 2 * V 2 i j := by
      rw [← W_eq_V le_rfl, ← W_split_depth_one le_rfl, two_mul]
      rfl
    induction d generalizing h with
    | zero =>
      left
      rw [step]
      cases h <;> norm_num [V]
    | succ d ih =>
      cases h with
      | zero =>
        right
        rw [step, step, V_zero_right]
        linarith [show (1 : ℝ) ≤ (3 / 2) ^ d from one_le_pow₀ (by norm_num)]
      | succ h =>
        rw [step d (h + 2), step d h, step (d + 1) (h + 2), pow_succ' _ (h + 2)]
        rcases @ih h with ht | ht
        · exact .inl (by linarith)
        · exact .inr (by linarith)
  exact .inl (W_split_depth_two hk3 hr)

namespace GenPrefixTree

/-- Count the root's output and descend only along edges with target below `b`. -/
private def outBefore (b : ℕ) : GenPrefixTree → ℕ
  | .node _ out n _ ch =>
    (if out then 1 else 0) + ∑ i : Fin n, if (ch i).state < b then (ch i).outBefore b else 0

/-- Root uses retained by `outBefore`, including any output at the root. -/
private def uses (b : ℕ) : GenPrefixTree → ℕ
  | .node _ out n _ ch =>
    (if out then 1 else 0) + ∑ i : Fin n, if (ch i).state < b then 1 else 0

private theorem before_le (b : ℕ) (t : GenPrefixTree) :
    t.outBefore b ≤ t.outCount ∧ (t.MaxStateLt b → t.outBefore b = t.outCount) := by
  induction t with
  | node s out n mul ch ih =>
    rw [outBefore, outCount]
    refine ⟨Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _, fun h => ?_⟩
    · split
      · exact (ih i).1
      · exact Nat.zero_le _
    · have hs (u : GenPrefixTree) (hu : u.MaxStateLt b) : u.state < b := by
        cases u
        exact hu.1
      rw [Finset.sum_congr rfl fun i _ => (ite_eq_left (hs _ (h.2 i))).trans ((ih i).2 (h.2 i))]

private theorem uses_le (b : ℕ) (t : GenPrefixTree) : t.uses b ≤ t.rootBudget := by
  rcases t with ⟨s, out, n, mul, ch⟩
  rw [uses, rootBudget, add_comm, ← Finset.card_filter]
  exact Nat.add_le_add_right ((Finset.card_filter_le _ _).trans_eq (by simp)) _

/-- Constraints inherited by every subtree, independent of the current cutoff. -/
private structure Admissible (k : ℕ) (E : Finset (ℕ × ℕ)) (t : GenPrefixTree) : Prop where
  fan : t.FanoutAtMost k
  valid : t.Valid E
  displays : ∀ s, t.outAt s ≤ 1
  targets : ∀ s, t.mulCount s ≤ 1

private theorem Admissible.child {k s n : ℕ} {E : Finset (ℕ × ℕ)} {out : Bool}
    {mul : Fin n → Bool} {ch : Fin n → GenPrefixTree}
    (ht : (node s out n mul ch).Admissible k E) (i : Fin n) :
    (ch i).Admissible k E ∧ s ≤ (ch i).state := by
  obtain ⟨⟨_, hf⟩, ⟨he, hv⟩, ho, hm⟩ := ht
  refine ⟨⟨hf i, hv i, fun x => ?_, fun x => ?_⟩, ?_⟩
  · exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun j => (ch j).outAt x)
      (Finset.mem_univ i)).trans ((Nat.le_add_left _ _).trans (ho x))
  · exact (Nat.le_add_left _ _).trans ((Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => (if mul j ∧ (ch j).state = x then 1 else 0) + (ch j).mulCount x)
      (Finset.mem_univ i)).trans (hm x))
  · have := he i
    split_ifs at this <;> omega

private theorem Admissible.uses_le {k : ℕ} {E : Finset (ℕ × ℕ)} {t : GenPrefixTree}
    (ht : t.Admissible k E) (b : ℕ) : t.uses b ≤ k := by
  refine (GenPrefixTree.uses_le b t).trans ?_
  cases t
  exact ht.fan.1

/-- The interval tree need only cover strict advances still reachable before the cutoff. -/
private def Covers (E : Finset (ℕ × ℕ)) (s : ℕ) {a b : ℕ} (I : IntervalTree a b) : Prop :=
  ∀ ⦃p q⦄, (p, q) ∈ E → s < q → q < b → (p, q) ∈ I.intervals

private theorem Covers.mono {E : Finset (ℕ × ℕ)} {s s' a b : ℕ} {I : IntervalTree a b}
    (hc : Covers E s I) (hs : s ≤ s') : Covers E s' I :=
  fun _ _ he hq => hc he (hs.trans_lt hq)

private theorem before_leaf {a k : ℕ} {E : Finset (ℕ × ℕ)} {t : GenPrefixTree}
    (ht : t.Admissible k E) (hc : Covers E t.state (.leaf a)) :
    t.outBefore (a + 1) ≤ t.outAt t.state := by
  induction t with
  | node s out n mul ch ih =>
    dsimp only [state] at hc ⊢
    simp only [outBefore, outAt, and_true]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
    split
    next hi =>
      have he := ht.valid.1 i
      split_ifs at he
      · have hmem := hc he.2 he.1 hi
        simp only [IntervalTree.intervals, Finset.mem_singleton, Prod.mk.injEq] at hmem
        omega
      · simpa only [he] using ih i (ht.child i).1 (hc.mono (ht.child i).2)
    next => exact Nat.zero_le _

private theorem uses_mono {m b : ℕ} (t : GenPrefixTree) (hm : m ≤ b) :
    t.uses m ≤ t.uses b := by
  cases t
  simp only [uses]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> omega) _

private theorem uses_strict {s n m b : ℕ} {out : Bool} {mul : Fin n → Bool}
    {ch : Fin n → GenPrefixTree} (i : Fin n) (hi : (ch i).state = m) (hb : m < b) :
    (node s out n mul ch).uses m < (node s out n mul ch).uses b := by
  simp only [uses]
  exact Nat.add_lt_add_left (Finset.sum_lt_sum (fun _ _ => by split_ifs <;> omega)
    ⟨i, Finset.mem_univ _, by simp [hi, hb]⟩) _

/-- Charge at most `x` outputs to each edge landing at `m`. At the first such edge
either two levels have elapsed or the left part has lost a root use. -/
private theorem split_count {k m b : ℕ} {E : Finset (ℕ × ℕ)} {t : GenPrefixTree}
    (ht : t.Admissible k E) (hs : t.state < m) (hb : m < b)
    (cross : ∀ ⦃p q⦄, (p, q) ∈ E → p < m → m ≤ q → q < b → q = m)
    {x : ℝ} (hx : 0 ≤ x)
    (right : ∀ u : GenPrefixTree, u.Admissible k E → u.state = m → u.depth + 1 ≤ t.depth →
      (u.depth + 2 ≤ t.depth ∨ t.uses m < t.uses b) → (u.outBefore b : ℝ) ≤ x) :
    (t.outBefore b : ℝ) ≤ t.outBefore m + t.mulCount m * x := by
  induction t with
  | node s out n mul ch ih =>
    dsimp only [state] at hs
    simp only [outBefore, mulCount, Nat.cast_sum, Nat.cast_add]
    rw [add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    have hd : (ch i).depth + 1 ≤ (node s out n mul ch).depth := child_depth_lt i
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) ((ch i).mulCount m)) hx
    by_cases hl : (ch i).state < m
    · rw [ite_eq_left (hl.trans hb), ite_eq_left hl, ite_eq_right (fun h => hl.ne h.2),
        Nat.cast_zero, zero_add]
      exact ih i (ht.child i).1 hl fun u hu he hd' _ =>
        right u hu he (by omega) (.inl (by omega))
    rw [ite_eq_right hl, Nat.cast_zero, zero_add, add_mul]
    split
    next hr =>
      have he := ht.valid.1 i
      split_ifs at he with hm
      · have hi := cross he.2 hs (le_of_not_gt hl) hr
        rw [ite_eq_left (And.intro hm hi), Nat.cast_one, one_mul]
        exact (right (ch i) (ht.child i).1 hi hd (.inr (uses_strict i hi hb))).trans
          (le_add_of_nonneg_right hn)
      · omega
    next => exact Nat.cast_zero.trans_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hx) hn)

private theorem before_le_uses {k b : ℕ} {E : Finset (ℕ × ℕ)} {t : GenPrefixTree}
    (ht : t.Admissible k E) {x : ℝ} (hx : 1 ≤ x)
    (step : ∀ u : GenPrefixTree, u.Admissible k E → t.state ≤ u.state → u.state < b →
      u.depth < t.depth → (u.outBefore b : ℝ) ≤ x) :
    (t.outBefore b : ℝ) ≤ t.uses b * x := by
  rcases t with ⟨s, out, n, mul, ch⟩
  simp only [outBefore, uses, Nat.cast_add, add_mul]
  refine add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hx) ?_
  rw [← Finset.sum_filter, ← Finset.card_filter, Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    step (ch i) (ht.child i).1 (ht.child i).2 (Finset.mem_filter.mp hi).2 (child_depth_lt i)

private theorem before_le_W {E : Finset (ℕ × ℕ)} {k : ℕ} (hk : 2 ≤ k) :
    ∀ (d h r a b : ℕ) (I : IntervalTree a b) (t : GenPrefixTree),
      1 ≤ r → I.depth ≤ d → t.depth ≤ h → t.Admissible k E → Covers E t.state I →
      t.uses b ≤ r → (t.outBefore b : ℝ) ≤ W k r d h := by
  intro d h
  induction hn : d + h using Nat.strong_induction_on generalizing d h with
  | _ n ih =>
    intro r a b I t hr hd hh ht hc hu
    have height : (t.outBefore b : ℝ) ≤ (k : ℝ) ^ h := by
      exact_mod_cast (before_le b t).1.trans ((t.outCount_le_pow ht.fan hh).trans (min_le_left _ _))
    by_cases cap : (k : ℝ) ^ h ≤ W k r d h
    · exact height.trans cap
    cases h with
    | zero => exact height.trans (by simpa only [pow_zero] using W_one_le hr d 0)
    | succ h =>
      have hone := W_one_le (k := k) hr d (h + 1)
      obtain rfl | hr2 := hr.eq_or_lt
      · -- With one use, keep the interval tree and spend a level of distribution.
        change _ ≤ V k d h
        change 1 ≤ V k d h at hone
        refine (before_le_uses ht hone ?_).trans
          (mul_le_of_le_one_left (zero_le_one.trans hone) (Nat.cast_le_one.mpr hu))
        intro u hv hsu _ hdu
        rw [← W_eq_V hk]
        exact ih (d + h) (by omega) d h rfl k a b I u (by omega) hd (by omega)
          hv (hc.mono hsu) (hv.uses_le b)
      cases I with
      | leaf a =>
        exact (Nat.cast_le_one.mpr ((before_leaf ht hc).trans (ht.displays _))).trans hone
      | @node a m b L R =>
        simp only [IntervalTree.depth] at hd
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hb := R.lt
        have mem {p q} (he : (p, q) ∈ E) (hq : t.state < q) (hq' : q < b) :
            (p, q) ∈ L.intervals ∨ (p, q) ∈ R.intervals := by
          rw [← Finset.mem_union, ← IntervalTree.erase_root_eq_union]
          exact Finset.mem_erase.mpr ⟨fun h => hq'.ne (Prod.mk.inj h).2, hc he hq hq'⟩
        have cR {s} (hs₁ : t.state ≤ s) (hs₂ : m ≤ s) : Covers E s R := by
          intro p q he hq hq'
          exact (mem he (by omega) hq').resolve_left fun h => by
            have := L.mem_intervals_bounds h
            omega
        have mono := W_mono_left k r d (h + 1)
        by_cases hl : t.state < m
        case neg =>
          exact (ih (d + (h + 1)) (by omega) d (h + 1) rfl r m b R t hr (by omega) hh
            ht (cR le_rfl (by omega)) hu).trans mono
        have left (i : ℕ) (hi : 1 ≤ i) (hi' : t.uses m ≤ i) :
            (t.outBefore m : ℝ) ≤ W k i d (h + 1) := by
          refine ih (d + (h + 1)) (by omega) d (h + 1) rfl i a m L t hi (by omega) hh ht ?_ hi'
          intro p q he hq hq'
          exact (mem he hq (by omega)).resolve_right fun h => by
            have := R.mem_intervals_bounds h
            omega
        have cross : ∀ ⦃p q⦄, (p, q) ∈ E → p < m → m ≤ q → q < b → q = m := by
          intro p q he hp hq hq'
          rcases mem he (by omega) hq' with h | h
          · have := L.mem_intervals_bounds h
            omega
          · have := R.mem_intervals_bounds h
            omega
        have hle := (uses_mono t hb.le).trans hu
        -- Give the unique crossing the difference between the total allowance and the left count.
        have hx := sub_nonneg.mpr ((left r hr hle).trans mono)
        refine (split_count ht hl hb cross hx ?_).trans
          ((add_le_add le_rfl (mul_le_of_le_one_left hx
            (Nat.cast_le_one.mpr (ht.targets m)))).trans_eq (by rw [add_comm, sub_add_cancel]))
        intro u hv he hu' hstep
        have right (j : ℕ) (hj : u.depth ≤ j) (hj' : j ≤ h) :
            (u.outBefore b : ℝ) ≤ V k d j := by
          rw [← W_eq_V hk]
          exact ih (d + j) (by omega) d j rfl k m b R u (by omega) (by omega) hj hv
            (cR (by omega) he.ge) (hv.uses_le b)
        rw [le_sub_iff_add_le']
        obtain lt | eq := hle.lt_or_eq
        · exact (add_le_add (left (r - 1) (by omega) (by omega))
            (right h (by omega) le_rfl)).trans_eq (W_split_depth_one hr2)
        -- Only in the saturated case is `r` an actual count, hence bounded by `k`.
        have hrk : r ≤ k := eq ▸ ht.uses_le m
        obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
        exact (add_le_add (left r hr hle) (right h (by omega) (by omega))).trans
          ((split_or_height hk hr2 hrk).resolve_right cap)

/-- Let `I : IntervalTree a b` have depth at most `d` and `t` have height at most `h`.
Each node has at most `k` uses, counting its children and any output at the node. The root
also has at most `r` uses; the allowance `r` may exceed `k`.

All states lie below `b`, but the root need not start at `a`. Copies preserve the state and
`mul` steps advance along intervals in `I.intervals.erase (a, b)`. If each state occurs at most
once as an output and at most once as a `mul` target, then `t` has at most `W k r d h` outputs. -/
theorem outCount_le_W {k : ℕ} :
    ∀ (d h r a b : ℕ) (I : IntervalTree a b) (t : GenPrefixTree),
      I.depth ≤ d →
      t.depth ≤ h →
      t.MaxStateLt b →
      t.rootBudget ≤ r →
      t.FanoutAtMost k →
      t.Valid (I.intervals.erase (a, b)) →
      (∀ s, t.outAt s ≤ 1) →
      (∀ m, t.mulCount m ≤ 1) →
      (t.outCount : ℝ) ≤ W k r d h := by
  intro d h r a b I t hd hh hm hr hf hv ho hu
  have hp := t.outCount_le_pow hf hh
  obtain rfl | hr' := Nat.eq_zero_or_pos r
  · rw [show t.rootBudget = 0 by omega, Nat.zero_mul] at hp
    rw [show t.outCount = 0 by omega, Nat.cast_zero]
    cases h with
    | zero => exact pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) _
    | succ h => simp [W]
  by_cases hk : 2 ≤ k
  · rw [← (before_le b t).2 hm]
    exact before_le_W hk d h r a b I t hr' hd hh ⟨hf, hv, ho, hu⟩
      (fun _ _ he _ _ => Finset.mem_of_mem_erase he) ((uses_le b t).trans hr)
  refine le_trans ?_ (W_one_le hr' _ _)
  apply Nat.cast_le_one.mpr
  simpa only [one_pow] using
    (hp.trans (min_le_left _ _)).trans (Nat.pow_le_pow_left (by omega : k ≤ 1) h)

end GenPrefixTree
end Cslib.Circuits.Prefix
