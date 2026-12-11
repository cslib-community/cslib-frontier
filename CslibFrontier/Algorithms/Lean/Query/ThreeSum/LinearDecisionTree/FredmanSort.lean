/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Pure-`ℕ` Dyadic-Midpoint Fredman Sorting

This module formalizes Fredman's information-theoretic sorting algorithm (`fredmanSort`) in
`FreeM (LinearSignQuery n (r + r))` over arbitrary ordered abelian groups.

## Main definitions

* `Cslib.Query.ThreeSum.lexLt`: strict lexicographic order on `Fin m` induced by linear forms
  `f : Fin m → LinearQuery n r` on input `x`, breaking value ties by index order `i < j`.
* `Cslib.Query.ThreeSum.lexRankPerm`: the unique rank permutation `Equiv.Perm (Fin m)` matching
  `lexLt f x`.
* `Cslib.Query.ThreeSum.fredmanSort`: pure-`ℕ` dyadic-midpoint Fredman sorting program in `FreeM`.

## Main results

* `Cslib.Query.ThreeSum.lexRankPerm_lt_iff`: `lexRankPerm f x` strictly reflects and preserves
  `lexLt f x`.
* `Cslib.Query.ThreeSum.eval_fredmanSort`: correctness of `fredmanSort` whenever
  `lexRankPerm f x ∈ Γ`.
* `Cslib.Query.ThreeSum.countQueries_fredmanSort_le`: Fredman's sorting bound
  `countQueries ≤ Nat.log 2 Γ.card + 2 * (m - 1)` ([Fredman1976Sort]).

## Implementation notes

Value ties among `(f i).eval x` are broken deterministically by `decide (i < j)` inside a single
ternary query (`compareLexQ`), so arbitrary inputs induce a strict total order `lexLt f x` and a
unique rank permutation `lexRankPerm f x` at zero extra query cost. Each insertion bisects the
integer midpoint interval `[0, 2 * Γ.card]` using only `ℕ` arithmetic, avoiding rational weights.

## References

* [Michael L. Fredman, *How good is the information theory bound in sorting?*][Fredman1976Sort]
  (distinct from `[Fredman1976]` on all-pairs shortest paths).
-/

public section

namespace Cslib.Query.ThreeSum

section LexOrder

variable {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Strict lexicographic order on `Fin m` induced by linear forms `f` on input `x`,
breaking value ties by index order `i < j`. -/
@[expose] def lexLt (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) : Prop :=
  (f i).eval x < (f j).eval x ∨ ((f i).eval x = (f j).eval x ∧ i < j)

/-- `lexLt f x` is irreflexive. -/
theorem lexLt_irrefl (f : Fin m → LinearQuery n r) (x : Fin n → G) (i : Fin m) :
    ¬ lexLt f x i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma lexLt_trans (f : Fin m → LinearQuery n r) (x : Fin n → G) {i j k : Fin m}
    (hij : lexLt f x i j) (hjk : lexLt f x j k) : lexLt f x i k := by
  rcases hij with h1 | ⟨e1, h1⟩ <;> rcases hjk with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

private lemma lexLt_trichotomous (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    lexLt f x i j ∨ i = j ∨ lexLt f x j i := by
  by_cases heq : (f i).eval x = (f j).eval x
  · exact (lt_trichotomy i j).imp (fun h => Or.inr ⟨heq, h⟩)
      (fun h => h.imp id fun hgt => Or.inr ⟨heq.symm, hgt⟩)
  · exact (lt_or_gt_of_ne heq).elim (fun h => Or.inl (Or.inl h))
      (fun h => Or.inr (Or.inr (Or.inl h)))

private lemma card_filter_lexLt_lt (f : Fin m → LinearQuery n r) (x : Fin n → G)
    [DecidableRel (lexLt f x)] (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => lexLt f x j i).card < m := by
  have hss : (Finset.univ.filter fun j : Fin m => lexLt f x j i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hi : i ∈ Finset.univ.filter (fun j : Fin m => lexLt f x j i) := by
      rw [heq]
      exact Finset.mem_univ i
    exact lexLt_irrefl f x i (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss

/-- The rank of `i : Fin m` under `lexLt f x`: the number of items strictly preceding `i`. -/
private noncomputable def lexRank (f : Fin m → LinearQuery n r) (x : Fin n → G) (i : Fin m) :
    Fin m :=
  open Classical in
  ⟨(Finset.univ.filter fun j : Fin m => lexLt f x j i).card, card_filter_lexLt_lt f x i⟩

private lemma lexRank_lt_of_lexLt (f : Fin m → LinearQuery n r) (x : Fin n → G) {i j : Fin m}
    (h : lexLt f x i j) : lexRank f x i < lexRank f x j := by
  classical
  unfold lexRank
  change (Finset.univ.filter fun k : Fin m => lexLt f x k i).card <
    (Finset.univ.filter fun k : Fin m => lexLt f x k j).card
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk => ?_, fun heq => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      lexLt_trans f x (Finset.mem_filter.mp hk).2 h⟩
  · have hi : i ∈ Finset.univ.filter (fun k : Fin m => lexLt f x k j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [← heq] at hi
    exact lexLt_irrefl f x i (Finset.mem_filter.mp hi).2

private theorem lexRank_injective (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    Function.Injective (lexRank f x) := by
  intro i j hij
  rcases lexLt_trichotomous f x i j with h | h | h
  · exact absurd hij (ne_of_lt (lexRank_lt_of_lexLt f x h))
  · exact h
  · exact absurd hij.symm (ne_of_lt (lexRank_lt_of_lexLt f x h))

/-- The unique rank permutation `Equiv.Perm (Fin m)` matching `lexLt f x`. -/
noncomputable def lexRankPerm (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (lexRank f x) ((Finite.injective_iff_bijective).mp (lexRank_injective f x))

/-- `lexRankPerm f x` strictly reflects and preserves `lexLt f x`. -/
theorem lexRankPerm_lt_iff (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    lexRankPerm f x i < lexRankPerm f x j ↔ lexLt f x i j := by
  constructor
  · intro hlt
    rcases lexLt_trichotomous f x i j with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lexRank_lt_of_lexLt f x h) (not_lt.mpr (le_of_lt hlt))
  · exact lexRank_lt_of_lexLt f x

/-- Two inputs inducing the same strict lexicographic order `lexLt f` yield the same rank
permutation `lexRankPerm f`. -/
theorem lexRankPerm_eq_of_lexLt_iff (f : Fin m → LinearQuery n r) {x₁ x₂ : Fin n → G}
    (hiff : ∀ a b : Fin m, lexLt f x₁ a b ↔ lexLt f x₂ a b) :
    lexRankPerm f x₁ = lexRankPerm f x₂ := by
  classical
  ext i
  change (Finset.univ.filter fun j : Fin m => lexLt f x₁ j i).card =
    (Finset.univ.filter fun j : Fin m => lexLt f x₂ j i).card
  refine congrArg Finset.card ?_
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hiff j i

end LexOrder

section CompareAndSlots

variable {n r m : ℕ}

/-- One-query ternary comparison for `lexLt`: compares `(f i).eval x - (f j).eval x` against `0`
and breaks `.eq` ties by `decide (i < j)` with zero extra queries. -/
private def compareLexQ (f : Fin m → LinearQuery n r) (i j : Fin m) :
    FreeM (LinearSignQuery n (r + r)) Bool := do
  let ord ← LinearSignQuery.askM ((f i).sub (f j))
  match ord with
  | .lt => return true
  | .gt => return false
  | .eq => return decide (i < j)

private theorem eval_compareLexQ {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLexQ f i j).eval (honestLinearOracle x) = true ↔ lexLt f x i j := by
  unfold compareLexQ
  rw [FreeM.eval_bind]
  change (match compare (((f i).sub (f j)).eval x) 0 with
    | .lt => (pure true : FreeM _ Bool)
    | .gt => pure false
    | .eq => pure (decide (i < j))).eval (honestLinearOracle x) = true ↔ lexLt f x i j
  rw [LinearQuery.eval_sub]
  rcases lt_trichotomy ((f i).eval x) ((f j).eval x) with hlt | heq | hgt
  · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hlt), FreeM.eval_pure]
    exact ⟨fun _ => Or.inl hlt, fun _ => rfl⟩
  · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq), FreeM.eval_pure, decide_eq_true_eq]
    constructor
    · intro hij
      exact Or.inr ⟨heq, hij⟩
    · rintro (h | ⟨_, hij⟩)
      · exact absurd (heq ▸ h) (lt_irrefl _)
      · exact hij
  · rw [compare_gt_iff_gt.mpr (sub_pos.mpr hgt), FreeM.eval_pure]
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro (h | ⟨heq, _⟩)
      · exact absurd (lt_trans h hgt) (lt_irrefl _)
      · exact absurd (heq ▸ hgt) (lt_irrefl _)

private theorem countQueries_compareLexQ {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLexQ f i j).countQueries (honestLinearOracle x) = 1 := by
  unfold compareLexQ
  rw [FreeM.countQueries_bind]
  change 1 + (match compare (((f i).sub (f j)).eval x) 0 with
    | .lt => (pure true : FreeM _ Bool)
    | .gt => pure false
    | .eq => pure (decide (i < j))).countQueries (honestLinearOracle x) = 1
  cases compare (((f i).sub (f j)).eval x) 0 <;> rfl

/-- The insertion slot of `u` into a list `sorted` according to permutation `π`:
the number of elements `a ∈ sorted` with `π a < π u`. -/
private def slot (π : Equiv.Perm (Fin m)) (sorted : List (Fin m)) (u : Fin m) : ℕ :=
  (sorted.filter fun a => decide (π a < π u)).length

private lemma slot_le_length (π : Equiv.Perm (Fin m)) (sorted : List (Fin m)) (u : Fin m) :
    slot π sorted u ≤ sorted.length :=
  List.length_filter_le _ _

private lemma slot_eq_index_of_pairwise (π : Equiv.Perm (Fin m)) (sorted : List (Fin m))
    (hsorted : sorted.Pairwise fun a b => π a < π b) (u : Fin m) (hu : u ∉ sorted) :
    (∀ (j : ℕ) (hj : j < sorted.length), j < slot π sorted u → π sorted[j] < π u) ∧
    (∀ (j : ℕ) (hj : j < sorted.length), slot π sorted u ≤ j → π u < π sorted[j]) := by
  induction sorted with
  | nil =>
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simp only [List.length_nil] at hj
      omega
    · simp only [List.length_nil] at hj
      omega
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsorted
    have hua : u ≠ a := fun h => hu (by simp only [h, List.mem_cons, true_or])
    have hurest : u ∉ rest := fun h => hu (List.mem_cons_of_mem a h)
    obtain ⟨ih1, ih2⟩ := ih hsorted.2 hurest
    unfold slot at ih1 ih2 ⊢
    rw [List.filter_cons]
    by_cases hlt : π a < π u
    · -- `a` precedes `u`, so every index shifts by one.
      simp only [hlt, decide_true, ↓reduceIte, List.length_cons]
      refine ⟨fun j hj hjs => ?_, fun j hj hjs => ?_⟩
      · cases j with
        | zero => exact hlt
        | succ j' => exact ih1 j' (Nat.lt_of_succ_lt_succ hj) (by omega)
      · cases j with
        | zero => omega
        | succ j' => exact ih2 j' (Nat.lt_of_succ_lt_succ hj) (by omega)
    · -- `u` precedes `a`, hence also precedes every element of `rest`, so `slot = 0`.
      have hgt : π u < π a :=
        lt_of_le_of_ne (not_lt.mp hlt) fun heq => hua (π.injective heq)
      have hall : ∀ b ∈ rest, ¬ (π b < π u) := fun b hb =>
        not_lt.mpr (le_of_lt (lt_trans hgt (hsorted.1 b hb)))
      have hfilt : (rest.filter fun b => decide (π b < π u)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [decide_eq_true_eq]
        exact hall b hb
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hfilt, List.length_nil]
      refine ⟨fun j _ hjs => by omega, fun j hj _ => ?_⟩
      cases j with
      | zero => exact hgt
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        exact lt_trans hgt (hsorted.1 rest[j'] (List.getElem_mem hj'))

/-- Count of surviving permutations in `Γ` placing `u` at insertion slot `t`. -/
private def slotCount (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (t : ℕ) : ℕ :=
  (Γ.filter fun π => slot π sorted u = t).card

/-- Prefix sum `∑ j < t, slotCount Γ sorted u j`. -/
private def slotPrefix (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, slotCount Γ sorted u j

/-- Integer midpoint `2 * P(t) + c(t)` of slot `t` in `[0, 2 * Γ.card]`. -/
private def slotMid (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (t : ℕ) : ℕ :=
  2 * slotPrefix Γ sorted u t + slotCount Γ sorted u t

private lemma slotPrefix_succ (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (t : ℕ) :
    slotPrefix Γ sorted u (t + 1) = slotPrefix Γ sorted u t + slotCount Γ sorted u t := by
  simp only [slotPrefix, Finset.sum_range_succ]

private lemma slotPrefix_mono (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) {a b : ℕ} (hab : a ≤ b) :
    slotPrefix Γ sorted u a ≤ slotPrefix Γ sorted u b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma slotPrefix_total (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) : slotPrefix Γ sorted u (sorted.length + 1) = Γ.card := by
  unfold slotPrefix slotCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hπ, _⟩
      exact hπ
    · intro hπ
      exact ⟨slot π sorted u, Nat.lt_succ_of_le (slot_le_length π sorted u), hπ, rfl⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro π ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

private lemma slotMid_dist (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) {a b : ℕ} (hab : a < b) :
    slotMid Γ sorted u a + slotCount Γ sorted u a + slotCount Γ sorted u b ≤
      slotMid Γ sorted u b := by
  have hle : slotPrefix Γ sorted u (a + 1) ≤ slotPrefix Γ sorted u b :=
    slotPrefix_mono Γ sorted u hab
  rw [slotPrefix_succ] at hle
  unfold slotMid
  omega

private lemma slotMid_le_two_mul_card (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) {t : ℕ} (ht : t ≤ sorted.length) :
    slotMid Γ sorted u t ≤ 2 * Γ.card := by
  have h1 : slotPrefix Γ sorted u (t + 1) ≤ slotPrefix Γ sorted u (sorted.length + 1) :=
    slotPrefix_mono Γ sorted u (Nat.succ_le_succ ht)
  rw [slotPrefix_succ, slotPrefix_total] at h1
  unfold slotMid
  omega

/-- Active slots in `[0, sorted.length]` whose midpoint lies in `[L, R]`. -/
private def activeSlotsIn (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (L R : ℕ) : List ℕ :=
  (List.range (sorted.length + 1)).filter fun t =>
    decide (0 < slotCount Γ sorted u t ∧ L ≤ slotMid Γ sorted u t ∧ slotMid Γ sorted u t ≤ R)

/-- Pure-`ℕ` dyadic-midpoint bisection isolating the insertion slot of `u` into `sorted`. -/
private def dyadicFind (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) (L R : ℕ) : FreeM (LinearSignQuery n (r + r)) ℕ :=
  match activeSlotsIn Γ sorted u L R with
  | [] => pure 0
  | [t] => pure t
  | t₁ :: t₂ :: rest =>
    if hLR : L < R then
      match (t₁ :: t₂ :: rest).filter fun t => decide (slotMid Γ sorted u t ≤ (L + R) / 2) with
      | [] => dyadicFind f Γ sorted u ((L + R) / 2 + 1) R
      | _ :: _ =>
        match (t₁ :: t₂ :: rest).filter fun t => decide ((L + R) / 2 < slotMid Γ sorted u t) with
        | [] => dyadicFind f Γ sorted u L ((L + R) / 2)
        | j :: _ =>
          if hj : 0 < j ∧ j - 1 < sorted.length then do
            let isLt ← compareLexQ f u sorted[j - 1]
            if isLt then
              dyadicFind f Γ sorted u L ((L + R) / 2)
            else
              dyadicFind f Γ sorted u ((L + R) / 2 + 1) R
          else
            pure t₁
    else
      pure t₁
termination_by R - L
decreasing_by all_goals omega

private lemma activeSlotsIn_sorted (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (L R : ℕ) :
    (activeSlotsIn Γ sorted u L R).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_activeSlotsIn {Γ : Finset (Equiv.Perm (Fin m))} {sorted : List (Fin m)}
    {u : Fin m} {L R t : ℕ} :
    t ∈ activeSlotsIn Γ sorted u L R ↔
      t ≤ sorted.length ∧ 0 < slotCount Γ sorted u t ∧
      L ≤ slotMid Γ sorted u t ∧ slotMid Γ sorted u t ≤ R := by
  simp only [activeSlotsIn, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

private lemma dyadicFind_pow_step {q cnt sub d : ℕ} (hdist : cnt < d) (hsub : 2 * sub ≤ d)
    (hcnt : q = 0 ∨ 2 ^ q * cnt ≤ 2 * sub) : 2 ^ (1 + q) * cnt ≤ 2 * d := by
  rcases hcnt with rfl | hpow
  · simp only [add_zero, pow_one]
    omega
  · calc 2 ^ (1 + q) * cnt
        = 2 * (2 ^ q * cnt) := by rw [pow_add, pow_one, mul_assoc]
      _ ≤ 2 * (2 * sub) := Nat.mul_le_mul_left 2 hpow
      _ ≤ 2 * d := by omega

private lemma dyadicFind_cmp_iff {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (sorted : List (Fin m)) (u : Fin m)
    (x : Fin n → G) (hsorted : sorted.Pairwise fun a b => lexLt f x a b) (hu : u ∉ sorted)
    {j : ℕ} (hj_pos : 0 < j) (hj_lt : j - 1 < sorted.length) :
    (compareLexQ f u sorted[j - 1]).eval (honestLinearOracle x) = true ↔
      slot (lexRankPerm f x) sorted u < j := by
  have hsortedπ : sorted.Pairwise fun a b => lexRankPerm f x a < lexRankPerm f x b :=
    hsorted.imp fun h => (lexRankPerm_lt_iff f x _ _).mpr h
  have hslot_idx := slot_eq_index_of_pairwise (lexRankPerm f x) sorted hsortedπ u hu
  rw [eval_compareLexQ, ← lexRankPerm_lt_iff]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    exact lt_asymm hlt (hslot_idx.1 (j - 1) hj_lt (by omega))
  · intro hlt
    exact hslot_idx.2 (j - 1) hj_lt (by omega)

private lemma dyadicFind_active_bounds {Γ : Finset (Equiv.Perm (Fin m))} {sorted : List (Fin m)}
    {u : Fin m} {L R pos t₁ t₂ : ℕ} {rest : List ℕ}
    (hact : activeSlotsIn Γ sorted u L R = t₁ :: t₂ :: rest)
    (hpos : pos ∈ activeSlotsIn Γ sorted u L R) :
    L < R ∧ slotCount Γ sorted u pos < R - L := by
  have hact_pw : (t₁ :: t₂ :: rest).Pairwise (· < ·) :=
    hact ▸ activeSlotsIn_sorted Γ sorted u L R
  have hpos_info := mem_activeSlotsIn.mp hpos
  rw [hact] at hpos
  have ht₁ := mem_activeSlotsIn.mp (hact.symm ▸ List.mem_cons_self)
  have ht₂ := mem_activeSlotsIn.mp (hact.symm ▸ List.mem_cons_of_mem t₁ List.mem_cons_self)
  have hdist12 := slotMid_dist Γ sorted u ((List.pairwise_cons.mp hact_pw).1 t₂ List.mem_cons_self)
  refine ⟨by omega, ?_⟩
  by_cases hpt₁ : pos = t₁
  · rw [hpt₁]
    omega
  · have hmem' : pos ∈ t₂ :: rest := (List.mem_cons.mp hpos).resolve_left hpt₁
    have hdist := slotMid_dist Γ sorted u ((List.pairwise_cons.mp hact_pw).1 pos hmem')
    omega

private lemma dyadicFind_split_bounds {Γ : Finset (Equiv.Perm (Fin m))} {sorted : List (Fin m)}
    {u : Fin m} {L R mid l₀ j : ℕ} {xs lrest rrest : List ℕ}
    (hact : activeSlotsIn Γ sorted u L R = xs)
    (hleft : xs.filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) = l₀ :: lrest)
    (hright : xs.filter (fun t => decide (mid < slotMid Γ sorted u t)) = j :: rrest) :
    (0 < j ∧ j - 1 < sorted.length) ∧ mid < slotMid Γ sorted u j := by
  have hl₀_mem : l₀ ∈ xs.filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) :=
    hleft.symm ▸ List.mem_cons_self
  have hj_mem : j ∈ xs.filter (fun t => decide (mid < slotMid Γ sorted u t)) :=
    hright.symm ▸ List.mem_cons_self
  have hl₀_le : slotMid Γ sorted u l₀ ≤ mid :=
    decide_eq_true_eq.mp (List.mem_filter.mp hl₀_mem).2
  have hj_gt : mid < slotMid Γ sorted u j :=
    decide_eq_true_eq.mp (List.mem_filter.mp hj_mem).2
  have hj_info := mem_activeSlotsIn.mp (hact.symm ▸ (List.mem_filter.mp hj_mem).1)
  have hl₀_lt_j : l₀ < j := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · omega
    · have hdist := slotMid_dist Γ sorted u hlt
      omega
  exact ⟨by omega, hj_gt⟩

private lemma dyadicFind_spec {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (x : Fin n → G) (hsorted : sorted.Pairwise fun a b => lexLt f x a b)
    (hu : u ∉ sorted) (hmem : lexRankPerm f x ∈ Γ) :
    ∀ L R,
      L ≤ slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) →
      slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ R →
      (dyadicFind f Γ sorted u L R).eval (honestLinearOracle x) = slot (lexRankPerm f x) sorted u ∧
      ((dyadicFind f Γ sorted u L R).countQueries (honestLinearOracle x) = 0 ∨
        2 ^ (dyadicFind f Γ sorted u L R).countQueries (honestLinearOracle x) *
          slotCount Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ 2 * (R - L)) := by
  set π := lexRankPerm f x
  set pos := slot π sorted u
  have hpos_le : pos ≤ sorted.length := slot_le_length π sorted u
  have hpos_cnt : 0 < slotCount Γ sorted u pos :=
    Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  intro L R hL hR
  induction hlen : R - L using Nat.strong_induction_on generalizing L R with
  | _ d ih =>
    have hpos_active : pos ∈ activeSlotsIn Γ sorted u L R :=
      mem_activeSlotsIn.mpr ⟨hpos_le, hpos_cnt, hL, hR⟩
    unfold dyadicFind
    have hact_pw : (activeSlotsIn Γ sorted u L R).Pairwise (· < ·) :=
      activeSlotsIn_sorted Γ sorted u L R
    -- Case split on the number of active slots in `[L, R]`.
    cases hact : activeSlotsIn Γ sorted u L R with
    | nil =>
      rw [hact] at hpos_active
      exact absurd hpos_active List.not_mem_nil
    | cons t₁ tail =>
      cases tail with
      | nil =>
        rw [hact] at hpos_active
        exact ⟨by simp only [FreeM.eval_pure, List.mem_singleton.mp hpos_active], Or.inl rfl⟩
      | cons t₂ rest =>
        obtain ⟨hLR, hpos_dist⟩ := dyadicFind_active_bounds hact hpos_active
        rw [hact] at hpos_active hact_pw
        simp only [hLR, ↓reduceDIte]
        set mid := (L + R) / 2
        -- Partition active slots around `mid`; free halving if one side is empty.
        cases hleft : (t₁ :: t₂ :: rest).filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) with
        | nil =>
          have hpos_gt_mid : mid < slotMid Γ sorted u pos := by
            by_contra hle
            push Not at hle
            have hm : pos ∈ (t₁ :: t₂ :: rest).filter
                (fun t => decide (slotMid Γ sorted u t ≤ mid)) :=
              List.mem_filter.mpr ⟨hpos_active, decide_eq_true hle⟩
            rw [hleft] at hm
            exact List.not_mem_nil hm
          obtain ⟨hev, hcnt⟩ := ih (R - (mid + 1)) (by omega) (mid + 1) R hpos_gt_mid hR rfl
          exact ⟨hev, hcnt.imp_right fun h => h.trans (Nat.mul_le_mul_left 2 (by omega))⟩
        | cons l₀ lrest =>
          cases hright :
              (t₁ :: t₂ :: rest).filter (fun t => decide (mid < slotMid Γ sorted u t)) with
          | nil =>
            have hpos_le_mid : slotMid Γ sorted u pos ≤ mid := by
              by_contra hgt
              push Not at hgt
              have hm : pos ∈ (t₁ :: t₂ :: rest).filter
                  (fun t => decide (mid < slotMid Γ sorted u t)) :=
                List.mem_filter.mpr ⟨hpos_active, decide_eq_true hgt⟩
              rw [hright] at hm
              exact List.not_mem_nil hm
            obtain ⟨hev, hcnt⟩ := ih (mid - L) (by omega) L mid hL hpos_le_mid rfl
            exact ⟨hev, hcnt.imp_right fun h => h.trans (Nat.mul_le_mul_left 2 (by omega))⟩
          | cons j rrest =>
            -- Both sides nonempty: query `u` against `sorted[j - 1]` and halve `[L, R]`.
            obtain ⟨hj_bounds, hj_gt⟩ := dyadicFind_split_bounds hact hleft hright
            dsimp only
            rw [dite_eq_left hj_bounds]
            simp only [FreeM.eval_bind, FreeM.countQueries_bind, countQueries_compareLexQ]
            have hcmp_iff := dyadicFind_cmp_iff f sorted u x hsorted hu hj_bounds.1 hj_bounds.2
            by_cases hpos_lt_j : pos < j
            · simp only [hcmp_iff.mpr hpos_lt_j, ↓reduceIte]
              have hpos_le_mid : slotMid Γ sorted u pos ≤ mid := by
                by_contra hgt
                push Not at hgt
                have hpos_r : pos ∈ j :: rrest :=
                  hright ▸ List.mem_filter.mpr ⟨hpos_active, decide_eq_true hgt⟩
                have hr_pw : (j :: rrest).Pairwise (· < ·) :=
                  hright ▸ List.Pairwise.filter _ hact_pw
                rcases List.mem_cons.mp hpos_r with rfl | hmem_r
                · exact lt_irrefl _ hpos_lt_j
                · exact lt_asymm hpos_lt_j ((List.pairwise_cons.mp hr_pw).1 pos hmem_r)
              obtain ⟨hev, hcnt⟩ := ih (mid - L) (by omega) L mid hL hpos_le_mid rfl
              exact ⟨hev, Or.inr (dyadicFind_pow_step (by omega) (by omega) hcnt)⟩
            · have hcmp_f :
                  (compareLexQ f u sorted[j - 1]).eval (honestLinearOracle x) = false :=
                Bool.eq_false_iff.mpr fun hv => hpos_lt_j (hcmp_iff.mp hv)
              simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte]
              have hpos_gt_mid : mid < slotMid Γ sorted u pos := by
                rcases eq_or_lt_of_le (not_lt.mp hpos_lt_j) with rfl | hlt
                · exact hj_gt
                · have hdist := slotMid_dist Γ sorted u hlt
                  omega
              obtain ⟨hev, hcnt⟩ := ih (R - (mid + 1)) (by omega) (mid + 1) R hpos_gt_mid hR rfl
              exact ⟨hev, Or.inr (dyadicFind_pow_step (by omega) (by omega) hcnt)⟩

end CompareAndSlots

section FredmanSort

variable {n r m : ℕ}

/-- Insert `u` at position `pos` in a list `xs`. -/
private def insertAt {α : Type*} : List α → ℕ → α → List α
  | xs, 0, u => u :: xs
  | [], _ + 1, u => [u]
  | x :: xs, pos + 1, u => x :: insertAt xs pos u

private lemma insertAt_perm {α : Type*} (xs : List α) (pos : ℕ) (u : α) :
    (insertAt xs pos u).Perm (u :: xs) := by
  induction xs generalizing pos with
  | nil => cases pos <;> exact List.Perm.refl _
  | cons x xs ih =>
    cases pos with
    | zero => exact List.Perm.refl _
    | succ pos => exact ((ih pos).cons x).trans (List.Perm.swap u x xs)

private lemma insertAt_pairwise {α : Type*} {R : α → α → Prop} (xs : List α) (hxs : xs.Pairwise R)
    (pos : ℕ) (u : α)
    (hbefore : ∀ (j : ℕ) (hj : j < xs.length), j < pos → R xs[j] u)
    (hafter : ∀ (j : ℕ) (hj : j < xs.length), pos ≤ j → R u xs[j]) :
    (insertAt xs pos u).Pairwise R := by
  induction xs generalizing pos with
  | nil => cases pos <;> exact List.pairwise_singleton R u
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    cases pos with
    | zero =>
      rw [insertAt, List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hxs⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hafter 0 (by simp only [List.length_cons]; omega) (Nat.zero_le _)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact hafter (j + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hj)
          (Nat.zero_le _)
    | succ pos =>
      rw [insertAt, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih hxs.2 pos
        (fun j hj hjp => hbefore (j + 1)
          (by simpa only [List.length_cons] using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjp))
        (fun j hj hjp => hafter (j + 1)
          (by simpa only [List.length_cons] using Nat.succ_lt_succ hj) (Nat.succ_le_succ hjp))⟩
      have hy' : y ∈ u :: xs := (insertAt_perm xs pos u).subset hy
      rcases List.mem_cons.mp hy' with rfl | hmem
      · exact hbefore 0 (by simp only [List.length_cons]; omega) (Nat.zero_lt_succ _)
      · exact hxs.1 y hmem

/-- Recursive insertion loop of Fredman sorting, inserting items `k, k + 1, ..., m - 1`
into `sorted` while shrinking the consistent permutation family `Γ`. -/
private def fredmanInsertLoop (f : Fin m → LinearQuery n r) (k : ℕ) (sorted : List (Fin m))
    (Γ : Finset (Equiv.Perm (Fin m))) : FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  if hk : k < m then do
    let u : Fin m := ⟨k, hk⟩
    let pos ← dyadicFind f Γ sorted u 0 (2 * Γ.card)
    let sorted' := insertAt sorted pos u
    let Γ' := Γ.filter fun π => slot π sorted u = pos
    fredmanInsertLoop f (k + 1) sorted' Γ'
  else
    pure sorted
termination_by m - k
decreasing_by omega

/-- Pure-`ℕ` dyadic-midpoint Fredman sorting program in `FreeM (LinearSignQuery n (r + r))`. -/
def fredmanSort (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m))) :
    FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  if hm : 0 < m then
    fredmanInsertLoop f 1 [⟨0, hm⟩] Γ
  else
    pure []

private lemma fredmanInsertLoop_spec {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    ∀ (k : ℕ) (_hk : k ≤ m) (sorted : List (Fin m)) (Γ : Finset (Equiv.Perm (Fin m))),
      sorted.Pairwise (lexLt f x) →
      sorted.Perm ((List.finRange m).take k) →
      lexRankPerm f x ∈ Γ →
      ((fredmanInsertLoop f k sorted Γ).eval (honestLinearOracle x)).Pairwise (lexLt f x) ∧
      ((fredmanInsertLoop f k sorted Γ).eval (honestLinearOracle x)).Perm (List.finRange m) ∧
      2 ^ (fredmanInsertLoop f k sorted Γ).countQueries (honestLinearOracle x) ≤
        4 ^ (m - k) * Γ.card := by
  intro k hk sorted Γ hpw hperm hmem
  induction hrem : m - k generalizing k sorted Γ with
  | zero =>
    have hkm : k = m := by omega
    subst hkm
    unfold fredmanInsertLoop
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure, pow_zero, one_mul]
    rw [List.take_of_length_le (by simp only [List.length_finRange, le_refl])] at hperm
    exact ⟨hpw, hperm, Finset.card_pos.mpr ⟨lexRankPerm f x, hmem⟩⟩
  | succ rem ih =>
    -- Insert `u = ⟨k, hlt⟩` via `dyadicFind` and verify the loop invariant for `k + 1`.
    have hlt : k < m := by omega
    set u : Fin m := ⟨k, hlt⟩
    have hu_not_mem : u ∉ sorted := by
      intro hmem_u
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hperm.subset hmem_u)
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hj
      rw [List.getElem_take, List.getElem_finRange] at hjeq
      have hval : j = k := congrArg Fin.val hjeq
      omega
    have hmid_le : slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ 2 * Γ.card :=
      slotMid_le_two_mul_card Γ sorted u (slot_le_length _ _ _)
    obtain ⟨hfind_ev, hfind_q⟩ :=
      dyadicFind_spec f Γ sorted u x hpw hu_not_mem hmem 0 (2 * Γ.card) (Nat.zero_le _) hmid_le
    set pos := slot (lexRankPerm f x) sorted u
    set sorted' := insertAt sorted pos u
    set Γ' := Γ.filter fun π => slot π sorted u = pos
    have hsorted_π : sorted.Pairwise fun a b => lexRankPerm f x a < lexRankPerm f x b :=
      hpw.imp fun h => (lexRankPerm_lt_iff f x _ _).mpr h
    have hslot_idx := slot_eq_index_of_pairwise (lexRankPerm f x) sorted hsorted_π u hu_not_mem
    have hpw' : sorted'.Pairwise (lexLt f x) :=
      insertAt_pairwise sorted hpw pos u
        (fun j hj hjp => (lexRankPerm_lt_iff f x _ _).mp (hslot_idx.1 j hj hjp))
        (fun j hj hjp => (lexRankPerm_lt_iff f x _ _).mp (hslot_idx.2 j hj hjp))
    have htake_succ : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [u] := by
      rw [List.take_add_one,
        List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact hlt)]
      simp only [Option.toList_some, List.getElem_finRange]
      rfl
    have hperm' : sorted'.Perm ((List.finRange m).take (k + 1)) := by
      rw [htake_succ]
      exact (insertAt_perm sorted pos u).trans
        ((hperm.cons u).trans (List.perm_append_singleton u _).symm)
    have hmem' : lexRankPerm f x ∈ Γ' := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    obtain ⟨ih_pw, ih_perm, ih_q⟩ :=
      ih (k + 1) (by omega) sorted' Γ' hpw' hperm' hmem' (by omega)
    -- Combine the insertion step's query count with the recursive bound.
    unfold fredmanInsertLoop
    simp only [hlt, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    have hfind_ev' : (dyadicFind f Γ sorted ⟨k, hlt⟩ 0 (2 * Γ.card)).eval
        (honestLinearOracle x) = pos := hfind_ev
    rw [hfind_ev']
    refine ⟨ih_pw, ih_perm, ?_⟩
    set q₁ := (dyadicFind f Γ sorted u 0 (2 * Γ.card)).countQueries (honestLinearOracle x)
    set q₂ := (fredmanInsertLoop f (k + 1) sorted' Γ').countQueries (honestLinearOracle x)
    have hstep : 2 ^ q₁ * Γ'.card ≤ 4 * Γ.card := by
      rcases hfind_q with h0 | hpow
      · rw [h0, pow_zero, one_mul]
        have hsub : Γ'.card ≤ Γ.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      · rw [Nat.sub_zero] at hpow
        change 2 ^ q₁ * slotCount Γ sorted u pos ≤ 4 * Γ.card
        omega
    calc 2 ^ (q₁ + q₂)
        = 2 ^ q₁ * 2 ^ q₂ := pow_add 2 q₁ q₂
      _ ≤ 2 ^ q₁ * (4 ^ rem * Γ'.card) := Nat.mul_le_mul_left _ ih_q
      _ = 4 ^ rem * (2 ^ q₁ * Γ'.card) := by ring
      _ ≤ 4 ^ rem * (4 * Γ.card) := Nat.mul_le_mul_left _ hstep
      _ = 4 ^ (rem + 1) * Γ.card := by rw [pow_succ]; ring

private lemma fredmanSort_pos_spec {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hm : 0 < m) (hmem : lexRankPerm f x ∈ Γ) :
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Pairwise (lexLt f x) ∧
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Perm (List.finRange m) ∧
    2 ^ (fredmanSort f Γ).countQueries (honestLinearOracle x) ≤ 4 ^ (m - 1) * Γ.card := by
  unfold fredmanSort
  simp only [hm, ↓reduceDIte]
  have htake1 : (List.finRange m).take 1 = [⟨0, hm⟩] := by
    cases m with
    | zero => exact absurd hm (lt_irrefl 0)
    | succ m' =>
      rw [List.finRange_succ, List.take_succ_cons, List.take_zero]
      rfl
  exact fredmanInsertLoop_spec f x 1 hm [⟨0, hm⟩] Γ (List.pairwise_singleton _ _)
    (by rw [htake1]) hmem

/-- Correctness of `fredmanSort`: returns a permutation of `List.finRange m` sorted strictly
by `lexLt f x` (and hence non-decreasingly by `(f ·).eval x`). -/
theorem eval_fredmanSort {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m))) (x : Fin n → G)
    (hmem : lexRankPerm f x ∈ Γ) :
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Pairwise (lexLt f x) ∧
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Perm (List.finRange m) := by
  by_cases hm : 0 < m
  · obtain ⟨hpw, hperm, _⟩ := fredmanSort_pos_spec f Γ x hm hmem
    exact ⟨hpw, hperm⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    unfold fredmanSort
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, List.finRange_zero]
    exact ⟨List.Pairwise.nil, List.Perm.refl []⟩

/-- Fredman's sorting theorem (Fredman, 1976): sorting `m` linear forms whose realized rank
permutation lies in `Γ` takes at most `Nat.log 2 Γ.card + 2 * (m - 1)` ternary linear queries. -/
theorem countQueries_fredmanSort_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hmem : lexRankPerm f x ∈ Γ) :
    (fredmanSort f Γ).countQueries (honestLinearOracle x) ≤
      Nat.log 2 Γ.card + 2 * (m - 1) := by
  by_cases hm : 0 < m
  · obtain ⟨_, _, hpow⟩ := fredmanSort_pos_spec f Γ x hm hmem
    set q := (fredmanSort f Γ).countQueries (honestLinearOracle x)
    have h4 : (4 : ℕ) ^ (m - 1) = 2 ^ (2 * (m - 1)) := by
      calc (4 : ℕ) ^ (m - 1) = (2 ^ 2) ^ (m - 1) := rfl
        _ = 2 ^ (2 * (m - 1)) := (pow_mul 2 2 (m - 1)).symm
    rw [h4] at hpow
    have hq_lt : q < Nat.log 2 Γ.card + 2 * (m - 1) + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (hpow.trans_lt (by nat_log : 2 ^ (2 * (m - 1)) * Γ.card <
          2 ^ (Nat.log 2 Γ.card + 2 * (m - 1) + 1)))
    omega
  · unfold fredmanSort
    simp only [hm, ↓reduceDIte, FreeM.countQueries_pure, Nat.zero_le]

end FredmanSort

end Cslib.Query.ThreeSum
