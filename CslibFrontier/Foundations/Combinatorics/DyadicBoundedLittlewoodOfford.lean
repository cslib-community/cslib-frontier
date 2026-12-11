/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.LacunaryLittlewoodOfford
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic-Bounded and `q`-Lacunary Exponential Littlewood–Offord Anti-Concentration

Generalizes `LacunaryLittlewoodOfford` from `2`-lacunary (`r = 1`) weights to `r`-dyadic-bounded
weights (`IsDyadicBoundedOn r S a`, at most `r` weights in every half-open dyadic shell
`[x, 2 * x)`) and arbitrary `q`-lacunary weights (`q > 1`):
- `isDyadicBoundedOn_one_iff_twoLacunary`: exact equivalence `IsDyadicBoundedOn 1 ↔ 2-lacunary`.
- `exists_twoLacunary_subset_of_isDyadicBoundedOn`: greedy extraction of a `2`-lacunary subset
  `U ⊆ S` with `#S ≤ r * #U`.
- `sum_abs_le_two_mul_of_isDyadicBoundedOn`: dyadic tail-sum bound `∑ i ∈ S, |a i| ≤ 2 * r * M`.
- `card_filter_sum_bool_le_of_isDyadicBoundedOn` and
  `card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn`: exponential Littlewood–Offord bounds
  `≤ k * 2 ^ |ι| / 2 ^ ((#S + r - 1) / r)`.
- `sum_inv_two_pow_rank_div_le`: universal geometric rank-sum bound
  `∑ i ∈ S, 1 / 2 ^ ((rank(i) - 1) / r) ≤ 2 * r` (recovering constant `2` at `r = 1`).
- `isDyadicBoundedOn_of_qLacunary`: any `q`-lacunary set (`q > 1`, `2 ≤ q ^ r`) is
  `r`-dyadic-bounded.

## References

* P. Erdős, *On a lemma of Littlewood and Offord* [Erdos1945].
-/

public section
namespace Cslib.Combinatorics.LittlewoodOfford
open Finset

/-- A weight vector `a` is `r`-dyadic-bounded on `S` if every half-open dyadic shell `[x, 2 * x)`
(`x > 0`) contains at most `r` coordinates of `S`. -/
@[expose] def IsDyadicBoundedOn {ι : Type*} (r : ℕ) (S : Finset ι) (a : ι → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → #{i ∈ S | x ≤ |a i| ∧ |a i| < 2 * x} ≤ r

/-- `IsDyadicBoundedOn` is antitone in `S` and monotone in `r`. -/
theorem IsDyadicBoundedOn.mono {ι : Type*} {r₁ r₂ : ℕ} {S₁ S₂ : Finset ι} {a : ι → ℝ}
    (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) (h : IsDyadicBoundedOn r₁ S₂ a) :
    IsDyadicBoundedOn r₂ S₁ a := fun x hx =>
  (card_le_card (filter_subset_filter _ hS)).trans ((h x hx).trans hr)

/-- `1`-dyadic-boundedness is equivalent to `2`-lacunarity. -/
theorem isDyadicBoundedOn_one_iff_twoLacunary {ι : Type*} {S : Finset ι} {a : ι → ℝ} :
    IsDyadicBoundedOn 1 S a ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i| := by
  classical
  constructor
  · intro h i hi j hj hne
    have hstep (u v : ι) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hle : |a u| ≤ |a v|) :
        2 * |a u| ≤ |a v| := by
      rcases eq_or_lt_of_le (abs_nonneg (a u)) with hau0 | hau0
      · linarith [abs_nonneg (a v)]
      · by_contra hlt; push Not at hlt
        have hsub : ({u, v} : Finset ι) ⊆
            S.filter fun k => |a u| ≤ |a k| ∧ |a k| < 2 * |a u| := by
          intro k hk; rcases mem_insert.mp hk with rfl | hk'
          · exact mem_filter.mpr ⟨hu, le_rfl, by linarith⟩
          · rw [mem_singleton.mp hk']; exact mem_filter.mpr ⟨hv, hle, hlt⟩
        have h2 := (card_pair huv).symm.le.trans ((card_le_card hsub).trans (h |a u| hau0))
        omega
    rcases le_total |a i| |a j| with hij | hji
    · exact Or.inl (hstep i j hi hj hne hij)
    · exact Or.inr (hstep j i hj hi hne.symm hji)
  · intro hl x hx
    refine card_le_one.mpr fun i hi j hj => by_contra fun hne => ?_
    have ⟨hiS, hi1, hi2⟩ := mem_filter.mp hi
    have ⟨hjS, hj1, hj2⟩ := mem_filter.mp hj
    rcases hl i hiS j hjS hne with h | h <;> linarith

/-- Under `IsDyadicBoundedOn r S a`, any upper dyadic shell `(M / 2, M]` (`M > 0`) contains at
most `r` elements of `S`. -/
theorem card_filter_half_lt_le_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} {S : Finset ι}
    {a : ι → ℝ} (hd : IsDyadicBoundedOn r S a) {M : ℝ} (hM : 0 < M) :
    #{j ∈ S | M / 2 < |a j| ∧ |a j| ≤ M} ≤ r := by
  classical
  set T := S.filter fun j => M / 2 < |a j| ∧ |a j| ≤ M
  rcases T.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, card_empty]; exact Nat.zero_le r
  · obtain ⟨j₁, hj₁, hmin⟩ := T.exists_min_image (|a ·|) hne
    have hpos : 0 < |a j₁| := by linarith [(mem_filter.mp hj₁).2.1]
    have hsub : T ⊆ S.filter fun j => |a j₁| ≤ |a j| ∧ |a j| < 2 * |a j₁| := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1, hmin j hj,
        by linarith [(mem_filter.mp hj).2.2, (mem_filter.mp hj₁).2.1]⟩
    exact (card_le_card hsub).trans (hd |a j₁| hpos)

/-- Greedy `2`-lacunary subset extraction: any `r`-dyadic-bounded positive-magnitude set `S`
contains a `2`-lacunary subset `U ⊆ S` with `#S ≤ r * #U`. -/
theorem exists_twoLacunary_subset_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} (S : Finset ι)
    (a : ι → ℝ) (hp : ∀ i ∈ S, 0 < |a i|) (hd : IsDyadicBoundedOn r S a) :
    ∃ U ⊆ S, #S ≤ r * #U ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i| := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp [← hn], fun _ h => absurd h (notMem_empty _)⟩
    · obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (|a ·|) hne
      set Shell := S.filter fun j => |a i₀| ≤ |a j| ∧ |a j| < 2 * |a i₀|
      have hShSub : Shell ⊆ S := filter_subset _ _
      have hi₀Sh : i₀ ∈ Shell := mem_filter.mpr ⟨hi₀, le_rfl, by linarith [hp i₀ hi₀]⟩
      have hSh_le : #Shell ≤ r := hd |a i₀| (hp i₀ hi₀)
      set S' := S \ Shell
      have hpart : #S' + #Shell = #S := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hShSub]
      have hSh_pos : 0 < #Shell := card_pos.mpr ⟨i₀, hi₀Sh⟩
      have hcard_lt : #S' < n := by omega
      obtain ⟨U', hU'S', hU'card, hU'lac⟩ := ih #S' hcard_lt S'
        (fun i hi => hp i (mem_sdiff.mp hi).1) (hd.mono le_rfl sdiff_subset) rfl
      refine ⟨insert i₀ U', insert_subset hi₀ (hU'S'.trans sdiff_subset), ?_, ?_⟩
      · have hi₀not : i₀ ∉ U' := fun h => (mem_sdiff.mp (hU'S' h)).2 hi₀Sh
        rw [card_insert_of_notMem hi₀not, mul_add, mul_one]
        omega
      · intro i hi j hj hne'
        have hge (u : ι) (hu : u ∈ U') : 2 * |a i₀| ≤ |a u| := by
          have ⟨huS, huNot⟩ := mem_sdiff.mp (hU'S' hu)
          simp only [Shell, mem_filter, huS, hmin u huS, true_and, not_lt] at huNot
          exact huNot
        rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hne'
        · exact Or.inl (hge j hj')
        · exact Or.inr (hge i hi')
        · exact hU'lac i hi' j hj' hne'

/-- Dyadic geometric tail-sum bound: if `a` is `r`-dyadic-bounded on `S` with magnitudes bounded
above by `M` (`0 ≤ M`), then `∑ i ∈ S, |a i| ≤ 2 * r * M`. -/
theorem sum_abs_le_two_mul_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} (S : Finset ι) (a : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hmax : ∀ i ∈ S, |a i| ≤ M)
    (hd : IsDyadicBoundedOn r S a) :
    ∑ i ∈ S, |a i| ≤ 2 * (r : ℝ) * M := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S M with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty]; positivity
    · obtain ⟨i₀, hi₀, hi₀max⟩ := S.exists_max_image (|a ·|) hne
      rcases eq_or_lt_of_le (abs_nonneg (a i₀)) with hi₀zero | hi₀pos
      · have hsum0 : ∑ j ∈ S, |a j| = 0 :=
          sum_eq_zero fun j hj => le_antisymm ((hi₀max j hj).trans hi₀zero.symm.le) (abs_nonneg _)
        rw [hsum0]; positivity
      · set Shell := S.filter fun j => |a i₀| / 2 < |a j| ∧ |a j| ≤ |a i₀|
        have hShSub : Shell ⊆ S := filter_subset _ _
        have hi₀Sh : i₀ ∈ Shell := mem_filter.mpr ⟨hi₀, by linarith, le_rfl⟩
        have hSh_le : #Shell ≤ r := card_filter_half_lt_le_of_isDyadicBoundedOn hd hi₀pos
        set S' := S \ Shell
        have hpart : #S' + #Shell = #S := by
          rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hShSub]
        have hSh_pos : 0 < #Shell := card_pos.mpr ⟨i₀, hi₀Sh⟩
        have hcard_lt : #S' < n := by omega
        have hS'max : ∀ j ∈ S', |a j| ≤ |a i₀| / 2 := fun j hj => by
          have ⟨hjS, hjNot⟩ := mem_sdiff.mp hj
          simp only [Shell, mem_filter, hjS, hi₀max j hjS, and_true, true_and, not_lt] at hjNot
          exact hjNot
        have hS'sum : ∑ j ∈ S', |a j| ≤ 2 * (r : ℝ) * (|a i₀| / 2) :=
          ih #S' hcard_lt S' (by positivity) hS'max (hd.mono le_rfl sdiff_subset) rfl
        have hShsum : ∑ j ∈ Shell, |a j| ≤ (r : ℝ) * |a i₀| :=
          (sum_le_sum fun j hj => (mem_filter.mp hj).2.2).trans <| by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSh_le) hi₀pos.le
        rw [← sdiff_union_of_subset hShSub, sum_union disjoint_sdiff_self_left]
        have hleM : |a i₀| ≤ M := hmax i₀ hi₀
        nlinarith

/-- **Exponential `r`-dyadic-bounded Littlewood–Offord bound**: on an `r`-dyadic-bounded set `S`
(`1 ≤ r`) with `∀ i ∈ S, δ ≤ |a i|`, any diameter-`< δ` predicate holds for at most
`2 ^ |ι| / 2 ^ ((#S + r - 1) / r)` Boolean vectors. -/
theorem card_filter_sum_bool_le_of_isDyadicBoundedOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) (a : ι → ℝ) (S : Finset ι) {δ : ℝ}
    (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i ∈ S, δ ≤ |a i|) (hd : IsDyadicBoundedOn r S a)
    (hP : ∀ x y, P x → P y → |x - y| < δ) :
    (#{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((#S + r - 1) / r) := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · rw [filter_false_of_mem fun w _ hw => by
      have h := hP _ _ hw hw; rw [sub_self, abs_zero] at h; linarith, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨U, hUS, hcard, hUlac⟩ := exists_twoLacunary_subset_of_isDyadicBoundedOn S a
    (fun i hi => hδ0.trans_le (hδ i hi)) hd
  have hdiv : (#S + r - 1) / r ≤ #U := by
    have : #S + r - 1 < r * (#U + 1) := by rw [mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))
  refine (card_filter_sum_bool_le_of_twoLacunary a U P (fun i hi => hδ i (hUS hi)) hUlac hP).trans
    ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hdiv)

/-- Half-open interval `k`-width corollary of `card_filter_sum_bool_le_of_isDyadicBoundedOn`:
for `[c, c + k * δ)`, at most `k * 2 ^ |ι| / 2 ^ ((#S + r - 1) / r)` vectors qualify. -/
theorem card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) (a : ι → ℝ) (S : Finset ι) (c : ℝ) {δ : ℝ}
    (k : ℕ) (hδ : ∀ i ∈ S, δ ≤ |a i|) (hd : IsDyadicBoundedOn r S a) :
    (#{w : ι → Bool | c ≤ ∑ i : ι, a i * (w i).toNat ∧
        (∑ i : ι, a i * (w i).toNat) < c + (k : ℝ) * δ} : ℝ) ≤
      (k : ℝ) * ((2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((#S + r - 1) / r)) := by
  have hsum : (∑ _i ∈ range k, δ) = (k : ℝ) * δ := by simp
  have hcov := card_filter_Ico_sum_le (fun w : ι → Bool => ∑ i : ι, a i * (w i).toNat)
    (range k) (fun _ => δ) (fun _ => (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((#S + r - 1) / r))
    (fun _ _ c' => card_filter_sum_bool_le_of_isDyadicBoundedOn hr a S
      (fun x => c' ≤ x ∧ x < c' + δ) hδ hd (fun x y hx hy => by
        rw [abs_lt]; constructor <;> linarith)) (c + (k : ℝ) * δ)
  simpa only [hsum, add_sub_cancel_right, sum_const, card_range, nsmul_eq_mul] using hcov

/-- Geometric step-sum bound on `range N`: `∑ k ∈ range N, 1 / 2 ^ (k / r) ≤ 2 * r`. -/
theorem sum_inv_two_pow_div_range_le {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    (∑ k ∈ range N, (1 : ℝ) / (2 : ℝ) ^ (k / r)) ≤ 2 * (r : ℝ) := by
  have hblock (q : ℕ) :
      (∑ k ∈ range (q * r), (1 : ℝ) / (2 : ℝ) ^ (k / r)) =
        (r : ℝ) * ∑ t ∈ range q, (1 / 2 : ℝ) ^ t := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      have hconst : ∑ j ∈ range r, (1 : ℝ) / (2 : ℝ) ^ ((q * r + j) / r) =
          ∑ _j ∈ range r, (1 / 2 : ℝ) ^ q := by
        refine sum_congr rfl fun j hj => ?_
        have hdiv : (q * r + j) / r = q := by
          rw [Nat.mul_comm q r, Nat.mul_add_div (by omega : 0 < r),
            Nat.div_eq_of_lt (mem_range.mp hj), add_zero]
        rw [hdiv, one_div_pow]
      rw [hconst, sum_const, card_range, nsmul_eq_mul]
  have hgeom (q : ℕ) : (∑ t ∈ range q, (1 / 2 : ℝ) ^ t) = 2 - 2 * (1 / 2 : ℝ) ^ q := by
    induction q with
    | zero => norm_num
    | succ q ih => rw [sum_range_succ, ih, pow_succ]; ring
  have hsub : N ≤ (N + 1) * r := by nlinarith
  calc (∑ k ∈ range N, (1 : ℝ) / (2 : ℝ) ^ (k / r))
      ≤ ∑ k ∈ range ((N + 1) * r), (1 : ℝ) / (2 : ℝ) ^ (k / r) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hsub) fun _ _ _ => by positivity
    _ = (r : ℝ) * ∑ t ∈ range (N + 1), (1 / 2 : ℝ) ^ t := hblock (N + 1)
    _ ≤ (r : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hgeom (N + 1)]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
        linarith
    _ = 2 * (r : ℝ) := by ring

/-- Universal rank-grouped geometric sum bound: for ANY weight vector `a` on `S` and `1 ≤ r`,
`∑ i ∈ S, 1 / 2 ^ ((#{j ∈ S | |a i| ≤ |a j|} - 1) / r) ≤ 2 * r`. -/
theorem sum_inv_two_pow_rank_div_le {ι : Type*} {r : ℕ} (hr : 1 ≤ r) (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, (1 : ℝ) / (2 : ℝ) ^ ((#{j ∈ S | |a i| ≤ |a j|} - 1) / r)) ≤ 2 * (r : ℝ) := by
  classical
  have haux : ∀ (n : ℕ) (T : Finset ι), #T = n →
      (∑ i ∈ T, (1 : ℝ) / (2 : ℝ) ^ ((#{j ∈ T | |a i| ≤ |a j|} - 1) / r)) ≤
        ∑ k ∈ range n, (1 : ℝ) / (2 : ℝ) ^ (k / r) := by
    intro n
    induction n with
    | zero => intro T hT; rw [card_eq_zero.mp hT, sum_empty, sum_range_zero]
    | succ m ih =>
      intro T hT
      obtain ⟨i₀, hi₀, hmin⟩ := T.exists_min_image (|a ·|) (card_pos.mp (by omega))
      rw [← add_sum_erase _ _ hi₀, filter_true_of_mem fun j hj => hmin j hj, hT,
        Nat.add_sub_cancel, sum_range_succ, add_comm]
      have hcard_er : #(T.erase i₀) = m := by rw [card_erase_of_mem hi₀, hT]; omega
      have hsum : (∑ i ∈ T.erase i₀, (1 : ℝ) / (2 : ℝ) ^ ((#{j ∈ T | |a i| ≤ |a j|} - 1) / r)) ≤
          ∑ k ∈ range m, (1 : ℝ) / (2 : ℝ) ^ (k / r) := by
        refine (sum_le_sum fun i _ => ?_).trans (ih (T.erase i₀) hcard_er)
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
          (Nat.div_le_div_right (Nat.sub_le_sub_right
            (card_le_card (filter_subset_filter _ (erase_subset i₀ T))) 1)))
      linarith
  exact (haux #S S rfl).trans (sum_inv_two_pow_div_range_le hr #S)

/-- Under `IsDyadicBoundedOn r S a`, at most `r` weights in `S` have magnitude in
`[|a i|, 2 * |a i|)`, so `#{j ∈ S | |a i| ≤ |a j|} ≤ r + #{j ∈ S | 2 * |a i| ≤ |a j|}`. -/
theorem rank_le_add_card_two_mul_le_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} {S : Finset ι}
    {a : ι → ℝ} (hd : IsDyadicBoundedOn r S a) {i : ι} (hp : 0 < |a i|) :
    #{j ∈ S | |a i| ≤ |a j|} ≤ r + #{j ∈ S | 2 * |a i| ≤ |a j|} := by
  classical
  exact (card_filter_le_add S (p := fun j => |a i| ≤ |a j| ∧ |a j| < 2 * |a i|)
    (q := (2 * |a i| ≤ |a ·|)) fun j _ hle => (lt_or_ge |a j| (2 * |a i|)).imp (⟨hle, ·⟩) id).trans
    (Nat.add_le_add_right (hd |a i| hp) _)

/-- Every `q`-lacunary set (`q > 1`, `2 ≤ q ^ r`) is `r`-dyadic-bounded. -/
theorem isDyadicBoundedOn_of_qLacunary {ι : Type*} {q : ℝ} (hq : 1 < q) {r : ℕ}
    (hqr : 2 ≤ q ^ r) {S : Finset ι} {a : ι → ℝ}
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q * |a i| ≤ |a j| ∨ q * |a j| ≤ |a i|) :
    IsDyadicBoundedOn r S a := by
  classical
  have hspread : ∀ (n : ℕ) (T : Finset ι), T ⊆ S → (∀ j ∈ T, 0 < |a j|) → #T = n + 1 →
      ∀ i_min ∈ T, (∀ j ∈ T, |a i_min| ≤ |a j|) →
      ∃ i_max ∈ T, q ^ n * |a i_min| ≤ |a i_max| := by
    intro n
    induction n with
    | zero => intro T _ _ _ i₀ hi₀ _; exact ⟨i₀, hi₀, by simp⟩
    | succ m ih =>
      intro T hTS hpos hT i₀ hi₀ hmin
      have hne : (T.erase i₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi₀, hT]; omega)
      obtain ⟨j₀, hj₀, hj₀min⟩ := (T.erase i₀).exists_min_image (|a ·|) hne
      have ⟨hne', hj₀T⟩ := mem_erase.mp hj₀
      have hqstep : q * |a i₀| ≤ |a j₀| :=
        (hl i₀ (hTS hi₀) j₀ (hTS hj₀T) hne'.symm).resolve_right
          (by nlinarith [hmin j₀ hj₀T, hpos j₀ hj₀T])
      obtain ⟨i_max, himax, hbound⟩ := ih (T.erase i₀) ((erase_subset _ _).trans hTS)
        (fun j hj => hpos j (mem_of_mem_erase hj))
        (by rw [card_erase_of_mem hi₀, hT]; omega) j₀ hj₀ hj₀min
      refine ⟨i_max, mem_of_mem_erase himax, ?_⟩
      calc q ^ (m + 1) * |a i₀| = q ^ m * (q * |a i₀|) := by ring
        _ ≤ q ^ m * |a j₀| := mul_le_mul_of_nonneg_left hqstep (by positivity)
        _ ≤ |a i_max| := hbound
  intro x hx
  by_contra hgt; push Not at hgt
  set T := S.filter fun j => x ≤ |a j| ∧ |a j| < 2 * x
  obtain ⟨i_min, himin, hmin⟩ := T.exists_min_image (|a ·|) (card_pos.mp (by omega))
  obtain ⟨i_max, himax, hbound⟩ :=
    hspread (#T - 1) T (filter_subset _ _) (fun j hj => hx.trans_le (mem_filter.mp hj).2.1)
      (by omega) i_min himin hmin
  have hpow : (2 : ℝ) ≤ q ^ (#T - 1) := hqr.trans (pow_le_pow_right₀ hq.le (by omega))
  have hlo : x ≤ |a i_min| := (mem_filter.mp himin).2.1
  have hhi : |a i_max| < 2 * x := (mem_filter.mp himax).2.2
  nlinarith

end Cslib.Combinatorics.LittlewoodOfford
