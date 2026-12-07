/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hennie–Stearns buffered two-work-tape simulation

Any deterministic `k`-work-tape binary multi-tape Turing machine (`Turing.MultiTapeTM k Bool State`)
is simulated by a canonical `2`-work-tape binary multi-tape Turing machine
(`Turing.MultiTapeTM 2 Bool State₂`) with logarithmic time overhead: a run halting in `T` steps is
reproduced with the exact same output within `C * ((T + 1) * (Nat.log2 (T + 2) + 1))` steps, where
`C` depends only on the simulated machine [HennieStearns1966] (used in the proof of
[AroraBarak09, Theorem 1.9]).

## Architecture

1. **Amortized exponential-zone accounting:** Each of the `2 * k` half-tapes (left and right of
   each virtual head) is stored in exponentially growing zones `m = 0, 1, 2, ...` of width `2 ^ m`,
   with occupancy `occ m ∈ {0, 1, 2}` (empty, half-full, full; uninitialized zones beyond the
   high-water mark `H` behave as half-full of blanks). Every push or pop reaching zone `i` resets
   zones `0, ..., i - 1` to half-full (`occ = 1`), so consecutive operations reaching level `≥ i`
   are separated by at least `2 ^ i` steps. Summing over `i ≤ Nat.log2 T` bounds the total
   rebalancing work across `T` steps by `O(T * (Nat.log2 T + 1))`.
2. **Buffered two-work-tape machine over a finite track alphabet (`WorkTM`):** All `k` virtual
   head symbols live in finite control, all `2 * k` half-tapes sit in parallel tracks on work
   tape `0` at positions `[0, 2 ^ H - 2]`, and work tape `1` serves as an initially blank shift
   buffer. Because `MultiTapeTM 2 Bool` retains the same read-only input tape and write-only output
   tape as `tm`, input head moves and emitted output symbols are replayed directly without copying
   the input.
3. **Fixed-width binary work-tape compiler:** A general 2-work-tape block compiler encodes each
   cell of a finite work alphabet `Γ` into `B` binary cells (with blank `none` encoded by `B`
   blanks `none`), executing every `WorkTM` step in `3 * B` steps of a canonical
   `MultiTapeTM 2 Bool`.

## Main results

* `Turing.MultiTapeTM.exists_twoWorkTape_runFrom`: halting and output-exact `O(T log T)`
  simulation of any finite `k`-work-tape binary `MultiTapeTM` by a `2`-work-tape binary
  `MultiTapeTM`.
* `Turing.MultiTapeTM.exists_twoWorkTape_computesInTimeAndSpace`: lifts the simulation to
  `ComputesInTimeAndSpace`.
* `Turing.MultiTapeTM.exists_twoWorkTape_computesFunInTimeAndSpace`: lifts the simulation to
  `ComputesFunInTimeAndSpace`.

## References

* [F. C. Hennie, R. E. Stearns, *Two-Tape Simulation of Multitape Turing Machines*]
  [HennieStearns1966]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 1.9][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM

namespace HennieStearns

/-! ### Section 1: Pure amortized `O(T log T)` accounting -/

private lemma coe_two_pow_sub_two (i : ℕ) :
    ((2 ^ (i + 1) - 2 : ℕ) : ℤ) = (2 ^ (i + 1) : ℤ) - 2 := by
  have h2 : 2 ≤ 2 ^ (i + 1) := by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [Nat.cast_sub h2]
  simp

/-- Signed cell excess stored in zones `0, ..., i - 1` relative to the half-full baseline. -/
private def excess (occ : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ m ∈ Finset.range i, ((occ m : ℤ) - 1) * (2 ^ m : ℤ)

private lemma sum_two_pow_int (i : ℕ) :
    ∑ m ∈ Finset.range i, (2 ^ m : ℤ) = (2 ^ i : ℤ) - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma excess_eq_zero_of_all_one {occ : ℕ → ℕ} {i : ℕ}
    (h : ∀ m < i, occ m = 1) : excess occ i = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [h m (Finset.mem_range.mp hm)]
  norm_num

private lemma excess_eq_of_all_two {occ : ℕ → ℕ} {i : ℕ}
    (h : ∀ m < i, occ m = 2) : excess occ i = (2 ^ i : ℤ) - 1 := by
  calc excess occ i = ∑ m ∈ Finset.range i, (2 ^ m : ℤ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [h m (Finset.mem_range.mp hm)]
        norm_num
    _ = (2 ^ i : ℤ) - 1 := sum_two_pow_int i

private lemma excess_eq_of_all_zero {occ : ℕ → ℕ} {i : ℕ}
    (h : ∀ m < i, occ m = 0) : excess occ i = -((2 ^ i : ℤ) - 1) := by
  calc excess occ i = -∑ m ∈ Finset.range i, (2 ^ m : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [h m (Finset.mem_range.mp hm)]
        norm_num
    _ = -((2 ^ i : ℤ) - 1) := by rw [sum_two_pow_int i]

/-- One valid occupancy transition of a single buffered half-tape: no-op (`none`), or a push/pop
rebalancing zones `0, ..., j` (`some j`). -/
private inductive OccStep (occ occ' : ℕ → ℕ) : Option ℕ → Prop
  | nop (h : occ' = occ) : OccStep occ occ' none
  | push (j : ℕ)
      (hbelow : ∀ m < j, occ m = 2)
      (hreset : ∀ m < j, occ' m = 1)
      (hat : occ' j = occ j + 1 ∨ (∀ m ≥ j, occ m = 1 ∧ occ' m = 1))
      (habove : ∀ m > j, occ' m = occ m) : OccStep occ occ' (some j)
  | pop (j : ℕ)
      (hbelow : ∀ m < j, occ m = 0)
      (hreset : ∀ m < j, occ' m = 1)
      (hat : occ j = occ' j + 1 ∨ (∀ m ≥ j, occ m = 1 ∧ occ' m = 1))
      (habove : ∀ m > j, occ' m = occ m) : OccStep occ occ' (some j)

private lemma excess_sub_of_reset_lt {occ occ' : ℕ → ℕ} {j i : ℕ} {δ : ℤ} (hji : j < i)
    (hbelow : ∀ m < j, (occ' m : ℤ) - (occ m : ℤ) = -δ)
    (hat : (occ' j : ℤ) - (occ j : ℤ) = δ) (habove : ∀ m > j, occ' m = occ m) :
    excess occ' i - excess occ i = δ := by
  have hdiff : excess occ' i - excess occ i =
      ∑ m ∈ Finset.range i, (((occ' m : ℤ) - (occ m : ℤ)) * (2 ^ m : ℤ)) := by
    simp only [excess, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff]
  have hsplit : Finset.range i =
      (Finset.range j ∪ {j}) ∪ (Finset.range i \ Finset.range (j + 1)) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_sdiff]
    omega
  have hd1 : Disjoint (Finset.range j) {j} := by
    simp only [Finset.disjoint_singleton_right, Finset.mem_range, lt_self_iff_false,
      not_false_eq_true]
  have hd2 : Disjoint (Finset.range j ∪ {j}) (Finset.range i \ Finset.range (j + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hm1
    simp only [Finset.mem_sdiff, Finset.mem_range] at hm2
    omega
  rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have h1 : ∑ m ∈ Finset.range j, ((occ' m : ℤ) - (occ m : ℤ)) * (2 ^ m : ℤ) =
      -δ * ((2 ^ j : ℤ) - 1) := by
    rw [← sum_two_pow_int j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hbelow m (Finset.mem_range.mp hm)]
  have h2 : ((occ' j : ℤ) - (occ j : ℤ)) * (2 ^ j : ℤ) = δ * (2 ^ j : ℤ) := by rw [hat]
  have h3 : ∑ m ∈ Finset.range i \ Finset.range (j + 1),
      ((occ' m : ℤ) - (occ m : ℤ)) * (2 ^ m : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_sdiff, Finset.mem_range] at hm
    rw [habove m (by omega)]
    ring
  rw [h1, h2, h3]
  ring

private lemma OccStep.abs_excess_le {occ occ' : ℕ → ℕ} {op : Option ℕ}
    (h : OccStep occ occ' op) (i : ℕ) :
    |excess occ' i| ≤ |excess occ i| + 1 := by
  have hstep {j : ℕ} {δ : ℤ} (hδ : |δ| = 1)
      (hbelow : ∀ m < j, (occ' m : ℤ) - (occ m : ℤ) = -δ)
      (hreset : ∀ m < j, occ' m = 1)
      (hat : ((occ' j : ℤ) - (occ j : ℤ) = δ) ∨ (∀ m ≥ j, occ m = 1 ∧ occ' m = 1))
      (habove : ∀ m > j, occ' m = occ m) : |excess occ' i| ≤ |excess occ i| + 1 := by
    by_cases hji : j < i
    · rcases hat with hat | hhor
      · have hd := excess_sub_of_reset_lt hji hbelow hat habove
        rw [show excess occ' i = excess occ i + δ by linarith]
        exact (abs_add_le _ _).trans (by linarith)
      · have hz : excess occ' i = 0 := excess_eq_zero_of_all_one fun m _ =>
          if hmj : m < j then hreset m hmj else (hhor m (by omega)).2
        rw [hz, abs_zero]
        positivity
    · rw [excess_eq_zero_of_all_one fun m hm => hreset m (by omega), abs_zero]
      positivity
  cases h with
  | nop heq => subst heq; omega
  | push j hbelow hreset hat habove =>
    exact hstep (δ := 1) (by norm_num) (fun m hm => by rw [hbelow m hm, hreset m hm]; norm_num)
      hreset (hat.imp_left fun h => by rw [h]; push_cast; ring) habove
  | pop j hbelow hreset hat habove =>
    exact hstep (δ := -1) (by norm_num) (fun m hm => by rw [hbelow m hm, hreset m hm]; norm_num)
      hreset (hat.imp_left fun h => by rw [h]; push_cast; ring) habove

private lemma OccStep.abs_excess_of_ge {occ occ' : ℕ → ℕ} {j i : ℕ}
    (h : OccStep occ occ' (some j)) (hij : i ≤ j) :
    |excess occ i| = (2 ^ i : ℤ) - 1 ∧ excess occ' i = 0 := by
  have hpos : (0 : ℤ) ≤ (2 ^ i : ℤ) - 1 := by
    have : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    omega
  cases h with
  | push _ hbelow hreset _ _ =>
    refine ⟨?_, excess_eq_zero_of_all_one fun m hm => hreset m (by omega)⟩
    rw [excess_eq_of_all_two fun m hm => hbelow m (by omega), abs_of_nonneg hpos]
  | pop _ hbelow hreset _ _ =>
    refine ⟨?_, excess_eq_zero_of_all_one fun m hm => hreset m (by omega)⟩
    rw [excess_eq_of_all_zero fun m hm => hbelow m (by omega), abs_neg, abs_of_nonneg hpos]

/-- **Core Hennie–Stearns amortized bound**: along any sequence of `T` occupancy transitions from
the all-half-full baseline (`occ 0 = fun _ => 1`), the sum of `2 ^ j` over all active operations is
at most `T * (Nat.log2 T + 1)`. -/
private theorem sum_two_pow_le_mul_log2 {occ : ℕ → ℕ → ℕ} {op : ℕ → Option ℕ}
    (h0 : ∀ m, occ 0 m = 1) (hstep : ∀ t, OccStep (occ t) (occ (t + 1)) (op t)) (T : ℕ) :
    ∑ t ∈ Finset.range T, (op t).elim 0 (fun j => 2 ^ j) ≤ T * (Nat.log2 T + 1) := by
  have hgrow : ∀ i a b, a ≤ b → |excess (occ b) i| ≤ |excess (occ a) i| + (b - a : ℕ) := by
    intro i a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := (hstep (a + d)).abs_excess_le i
      rw [← Nat.add_assoc]
      push_cast
      linarith
  have hfirst : ∀ {i t j}, op t = some j → i ≤ j → 2 ^ i - 1 ≤ t := by
    intro i t j hopt hij
    have h1 := hgrow i 0 t (Nat.zero_le t)
    have h2 : excess (occ 0) i = 0 := excess_eq_zero_of_all_one fun m _ => h0 m
    have h3 := ((hopt ▸ hstep t).abs_excess_of_ge hij).1
    rw [h2, abs_zero, zero_add, Nat.sub_zero, h3] at h1
    have hc := Int.natCast_two_pow_pred i
    omega
  have hsep : ∀ {i t₁ t₂ j₁ j₂}, t₁ < t₂ → op t₁ = some j₁ → op t₂ = some j₂ →
      i ≤ j₁ → i ≤ j₂ → t₁ + 2 ^ i ≤ t₂ := by
    intro i t₁ t₂ j₁ j₂ hlt h1 h2 hi1 hi2
    have hg := hgrow i (t₁ + 1) t₂ hlt
    have hz := ((h1 ▸ hstep t₁).abs_excess_of_ge hi1).2
    have ha := ((h2 ▸ hstep t₂).abs_excess_of_ge hi2).1
    rw [hz, abs_zero, zero_add, ha] at hg
    have hc := Int.natCast_two_pow_pred i
    omega
  -- Card bound at each level `i`
  have hcard : ∀ i, ((Finset.range T).filter fun t => op t = some i).card ≤ T / 2 ^ i := by
    intro i
    let S := (Finset.range T).filter fun t => op t = some i
    have hinj : Set.InjOn (fun t : ℕ => (t + 1) / 2 ^ i) (S : Set ℕ) := by
      have hdiv_lt : ∀ {a b}, a < b → op a = some i → op b = some i →
          (a + 1) / 2 ^ i < (b + 1) / 2 ^ i := by
        intro a b hab ha hb
        have hs := hsep hab ha hb le_rfl le_rfl
        have hle := Nat.div_le_div_right (c := 2 ^ i) (by omega : (a + 1) + 2 ^ i ≤ b + 1)
        rw [Nat.add_div_right _ (Nat.two_pow_pos i)] at hle
        omega
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (hdiv_lt hlt ht₁.2 ht₂.2))
      · rfl
      · exact absurd heq.symm (ne_of_lt (hdiv_lt hgt ht₂.2 ht₁.2))
    have hmaps : Set.MapsTo (fun t : ℕ => (t + 1) / 2 ^ i) (S : Set ℕ)
        ((Finset.Icc 1 (T / 2 ^ i) : Finset ℕ) : Set ℕ) := by
      intro t ht
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ht
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hf := hfirst ht.2 le_rfl
      have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      refine ⟨?_, Nat.div_le_div_right (by omega)⟩
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mpr (by omega)
    calc S.card ≤ (Finset.Icc 1 (T / 2 ^ i)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = T / 2 ^ i := by simp
  -- Every active level `j` for `t < T` satisfies `j < Nat.log2 T + 1`
  have hbound : ∀ t ∈ Finset.range T, ∀ j, op t = some j → j < Nat.log2 T + 1 := by
    intro t ht j hj
    have hltT : t < T := Finset.mem_range.mp ht
    have hf := hfirst hj le_rfl
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2j : 2 ^ j ≤ T := by omega
    have hlog : j ≤ Nat.log2 T := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) h2j
    omega
  -- Partition the sum by level `i ∈ range (Nat.log2 T + 1)`
  have hsum_eq :
      ∑ t ∈ Finset.range T, (op t).elim 0 (fun j => 2 ^ j) =
        ∑ i ∈ Finset.range (Nat.log2 T + 1),
          ∑ t ∈ (Finset.range T).filter (fun t => op t = some i), 2 ^ i := by
    calc ∑ t ∈ Finset.range T, (op t).elim 0 (fun j => 2 ^ j)
        = ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range (Nat.log2 T + 1),
            if op t = some i then 2 ^ i else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          cases hop : op t with
          | none => simp
          | some j =>
            have hj := hbound t ht j hop
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              simp [hij.symm]
            · intro hnot
              exact absurd (Finset.mem_range.mpr hj) hnot
      _ = ∑ i ∈ Finset.range (Nat.log2 T + 1), ∑ t ∈ Finset.range T,
            if op t = some i then 2 ^ i else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (Nat.log2 T + 1),
            ∑ t ∈ (Finset.range T).filter (fun t => op t = some i), 2 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
  rw [hsum_eq]
  calc ∑ i ∈ Finset.range (Nat.log2 T + 1),
        ∑ _t ∈ (Finset.range T).filter (fun t => op t = some i), 2 ^ i
      = ∑ i ∈ Finset.range (Nat.log2 T + 1),
          ((Finset.range T).filter (fun t => op t = some i)).card * 2 ^ i := by
        refine Finset.sum_congr rfl fun i _ => by simp
    _ ≤ ∑ i ∈ Finset.range (Nat.log2 T + 1), (T / 2 ^ i) * 2 ^ i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hcard i)
    _ ≤ ∑ _i ∈ Finset.range (Nat.log2 T + 1), T :=
        Finset.sum_le_sum fun i _ => Nat.div_mul_le_self T (2 ^ i)
    _ = T * (Nat.log2 T + 1) := by
        simp [Finset.sum_const, mul_comm]

/-! ### Section 2: Pure buffered half-tape model (`ZoneData`, `pushHalf`, `popHalf`) -/

/-- The contents of a single zone `m` (of width `2 ^ m`): empty (`0`), half-full (`1` block), or
full (`2` blocks, nearer block first). -/
private inductive ZoneData where
  | empty
  | half (b1 : List (Option Bool))
  | full (b1 b2 : List (Option Bool))
deriving DecidableEq

private def ZoneData.occ : ZoneData → ℕ
  | .empty => 0
  | .half _ => 1
  | .full _ _ => 2

private def ZoneData.toList : ZoneData → List (Option Bool)
  | .empty => []
  | .half b1 => b1
  | .full b1 b2 => b1 ++ b2

private def ZoneData.WellSized (m : ℕ) : ZoneData → Prop
  | .empty => True
  | .half b1 => b1.length = 2 ^ m
  | .full b1 b2 => b1.length = 2 ^ m ∧ b2.length = 2 ^ m

private def blankZone (m : ℕ) : ZoneData :=
  .half (List.replicate (2 ^ m) none)

private lemma blankZone_wellSized (m : ℕ) : (blankZone m).WellSized m :=
  List.length_replicate

private lemma ZoneData.length_toList {m : ℕ} {z : ZoneData} (hz : z.WellSized m) :
    z.toList.length = z.occ * 2 ^ m := by
  cases z with
  | empty => simp [toList, occ]
  | half b1 =>
    simp only [WellSized] at hz
    simp [toList, occ, hz]
  | full b1 b2 =>
    simp only [WellSized] at hz
    simp only [toList, occ, List.length_append, hz.1, hz.2]
    omega

/-- Concatenation of zones `0, ..., n - 1`. -/
private def prefixList (zones : ℕ → ZoneData) (n : ℕ) : List (Option Bool) :=
  (List.range n).flatMap fun m => (zones m).toList

private lemma prefixList_succ (zones : ℕ → ZoneData) (n : ℕ) :
    prefixList zones (n + 1) = prefixList zones n ++ (zones n).toList := by
  simp only [prefixList, List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma prefixList_append_range' {zones₁ zones₂ : ℕ → ZoneData} {k n : ℕ}
    (hkn : k ≤ n) (hagree : ∀ m, k ≤ m → zones₁ m = zones₂ m) :
    prefixList zones₁ n =
      prefixList zones₁ k ++ (List.range' k (n - k)).flatMap (fun m => (zones₂ m).toList) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp only [Nat.add_zero, List.range'_zero, List.flatMap_nil, List.append_nil]
  | succ d ih =>
    rw [← Nat.add_assoc, prefixList_succ, ih, List.range'_1_concat, List.flatMap_append]
    simp only [List.flatMap_singleton, List.append_assoc, hagree (k + d) (Nat.le_add_right k d)]

private lemma length_prefixList_of_full {zones : ℕ → ZoneData} {i : ℕ}
    (hws : ∀ m < i, (zones m).WellSized m) (hfull : ∀ m < i, (zones m).occ = 2) :
    (prefixList zones i).length = 2 * (2 ^ i - 1) := by
  induction i with
  | zero => simp [prefixList]
  | succ i ih =>
    rw [prefixList_succ, List.length_append,
      ih (fun m hm => hws m (by omega)) (fun m hm => hfull m (by omega)),
      ZoneData.length_toList (hws i (Nat.lt_succ_self i)), hfull i (Nat.lt_succ_self i), pow_succ]
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega

private lemma prefixList_of_empty {zones : ℕ → ZoneData} {i : ℕ}
    (hempty : ∀ m < i, (zones m).occ = 0) :
    prefixList zones i = [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prefixList_succ, ih (fun m hm => hempty m (by omega))]
    have hi := hempty i (Nat.lt_succ_self i)
    cases h : zones i <;> simp [h, ZoneData.occ, ZoneData.toList] at hi ⊢

/-- A half-tape validity predicate at high-water mark `H`. -/
private structure HalfInv (H : ℕ) (zones : ℕ → ZoneData) : Prop where
  wellSized : ∀ m, (zones m).WellSized m
  above : ∀ m ≥ H, zones m = blankZone m

/-- Semantic evaluation of a buffered half-tape as an infinite sequence `ℕ → Option Bool`. -/
private def evalHalf (H : ℕ) (zones : ℕ → ZoneData) (idx : ℕ) : Option Bool :=
  (prefixList zones H).getD idx none

private lemma evalHalf_succ_of_above {H : ℕ} {zones : ℕ → ZoneData}
    (h : HalfInv H zones) (idx : ℕ) :
    evalHalf (H + 1) zones idx = evalHalf H zones idx := by
  simp only [evalHalf, prefixList_succ, h.above H le_rfl, blankZone, ZoneData.toList,
    List.getD_eq_getElem?_getD]
  by_cases hlt : idx < (prefixList zones H).length
  · rw [List.getElem?_append_left hlt]
  · have hge : (prefixList zones H).length ≤ idx := by omega
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hge]
    by_cases h2 : idx - (prefixList zones H).length < 2 ^ H
    · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact h2),
        List.getElem_replicate]
      rfl
    · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

private lemma flatMap_drop_take_pow (L : List (Option Bool)) (i : ℕ)
    (hlen : 2 ^ i - 1 ≤ L.length) :
    ((List.range i).flatMap fun m => (L.drop (2 ^ m - 1)).take (2 ^ m)) =
      L.take (2 ^ i - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpow : 2 ^ (i + 1) - 1 = (2 ^ i - 1) + 2 ^ i := by rw [pow_succ]; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ih (by omega), hpow, List.take_add]

private lemma flatMap_drop_take_pow_shift (L : List (Option Bool)) (i : ℕ)
    (hlen : 2 ^ i ≤ L.length) :
    ((List.range i).flatMap fun m => (L.drop (2 ^ m)).take (2 ^ m)) =
      (L.drop 1).take (2 ^ i - 1) := by
  have h := flatMap_drop_take_pow (L.drop 1) i (by rw [List.length_drop]; omega)
  rw [← h]
  refine List.flatMap_congr fun m _ => ?_
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [List.drop_drop, show 1 + (2 ^ m - 1) = 2 ^ m by omega]

private lemma find_occ_level_spec (H : ℕ) (p : ℕ → Bool) :
    let lvl := ((List.range H).find? p).getD H
    lvl ≤ H ∧ (∀ m < lvl, p m = false) ∧ (lvl < H → p lvl = true) := by
  dsimp only
  cases hf : (List.range H).find? p with
  | none =>
    refine ⟨le_rfl, fun m hm => ?_, fun hlt => (Nat.lt_irrefl _ hlt).elim⟩
    exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hf m (List.mem_range.mpr hm))
  | some i =>
    have hiH : i < H := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    refine ⟨hiH.le, fun m hm => ?_, fun _ => List.find?_some hf⟩
    obtain ⟨_, idx, hidx_lt, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hi_eq : idx = i := (List.getElem_range hidx_lt).symm.trans hget
    have hnot := hmin m (hi_eq.symm ▸ hm)
    rw [List.getElem_range (by rw [List.length_range]; exact lt_trans hm hiH)] at hnot
    simpa only [Bool.not_eq_true'] using hnot

/-- Least zone `i ≤ H` that is either uninitialized (`i = H`) or not full (`occ < 2`). -/
private def pushLevel (H : ℕ) (zones : ℕ → ZoneData) : ℕ :=
  ((List.range H).find? (fun m => decide ((zones m).occ < 2))).getD H

private lemma ZoneData.occ_le_two (z : ZoneData) : z.occ ≤ 2 := by
  cases z <;> simp only [ZoneData.occ, Nat.zero_le, Nat.one_le_ofNat, le_refl]

private lemma pushLevel_spec (H : ℕ) (zones : ℕ → ZoneData) :
    pushLevel H zones ≤ H ∧
    (∀ m < pushLevel H zones, (zones m).occ = 2) ∧
    (pushLevel H zones < H → (zones (pushLevel H zones)).occ < 2) := by
  obtain ⟨hle, hbelow, hlt⟩ := find_occ_level_spec H (fun m => decide ((zones m).occ < 2))
  refine ⟨hle, fun m hm => ?_, fun h => of_decide_eq_true (hlt h)⟩
  have hge := Nat.le_of_not_lt (of_decide_eq_false (hbelow m hm))
  have hle2 := (zones m).occ_le_two
  omega

/-- Pure push operation on a buffered half-tape: prepends `y` and returns `(newH, newZones)`. -/
private def pushHalf (H : ℕ) (zones : ℕ → ZoneData) (y : Option Bool) : ℕ × (ℕ → ZoneData) :=
  let i := pushLevel H zones
  let buf := y :: prefixList zones i
  let blk := (buf.drop (2 ^ i - 1)).take (2 ^ i)
  let H' := if i = H then H + 1 else H
  let zones' : ℕ → ZoneData := fun m =>
    if m < i then
      .half ((buf.drop (2 ^ m - 1)).take (2 ^ m))
    else if m = i then
      if i = H then .half blk
      else match zones i with
        | .empty => .half blk
        | .half b1 => .full blk b1
        | .full b1 b2 => .full b1 b2
    else zones m
  (H', zones')

private lemma pushHalf_spec {H : ℕ} {zones : ℕ → ZoneData} (h : HalfInv H zones)
    (y : Option Bool) :
    let res := pushHalf H zones y
    HalfInv res.1 res.2 ∧
    OccStep (fun m => (zones m).occ) (fun m => (res.2 m).occ) (some (pushLevel H zones)) ∧
    (∀ idx, evalHalf res.1 res.2 idx = if idx = 0 then y else evalHalf H zones (idx - 1)) := by
  obtain ⟨hiH, hbelow, hlt_occ⟩ := pushLevel_spec H zones
  set i := pushLevel H zones
  set buf := y :: prefixList zones i
  set blk := (buf.drop (2 ^ i - 1)).take (2 ^ i)
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hbuf_len : buf.length = 2 ^ (i + 1) - 1 := by
    simp only [buf, List.length_cons,
      length_prefixList_of_full (fun m hm => h.wellSized m) hbelow, pow_succ]
    omega
  have hblk_len : blk.length = 2 ^ i := by
    simp only [blk, List.length_take, List.length_drop, hbuf_len, pow_succ]
    omega
  have hbuf_split : buf.take (2 ^ i - 1) ++ blk = buf := by
    have hdrop : buf.drop (2 ^ i - 1) = blk := by
      simp only [blk]
      rw [List.take_of_length_le]
      rw [List.length_drop, hbuf_len, pow_succ]
      omega
    rw [← hdrop, List.take_append_drop]
  have hpref_i : prefixList (pushHalf H zones y).2 i = buf.take (2 ^ i - 1) := by
    have heq : prefixList (pushHalf H zones y).2 i =
        (List.range i).flatMap fun m => (buf.drop (2 ^ m - 1)).take (2 ^ m) := by
      refine List.flatMap_congr fun m hm => ?_
      have hmi : m < i := List.mem_range.mp hm
      simp [pushHalf, i, buf, hmi, ZoneData.toList]
    rw [heq]
    exact flatMap_drop_take_pow buf i (by rw [hbuf_len, pow_succ]; omega)
  have hinv : HalfInv (pushHalf H zones y).1 (pushHalf H zones y).2 := by
    constructor
    · intro m
      dsimp only [pushHalf]
      change (if m < i then ZoneData.half ((buf.drop (2 ^ m - 1)).take (2 ^ m))
        else if m = i then
          if i = H then ZoneData.half blk
          else match zones i with
            | .empty => .half blk
            | .half b1 => .full blk b1
            | .full b1 b2 => .full b1 b2
        else zones m).WellSized m
      split_ifs with h1 h2 h3
      · simp only [ZoneData.WellSized, List.length_take, List.length_drop, hbuf_len]
        have h2m : 2 ^ (m + 1) ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [pow_succ] at h2m
        omega
      · subst h2; exact hblk_len
      · subst h2
        have hws := h.wellSized i
        cases hz : zones i with
        | empty => exact hblk_len
        | half b1 =>
          rw [hz] at hws
          exact ⟨hblk_len, hws⟩
        | full b1 b2 =>
          rw [hz] at hws
          exact hws
      · exact h.wellSized m
    · intro m hm
      dsimp only [pushHalf] at hm ⊢
      change (if i = H then H + 1 else H) ≤ m at hm
      change (if m < i then ZoneData.half ((buf.drop (2 ^ m - 1)).take (2 ^ m))
        else if m = i then
          if i = H then ZoneData.half blk
          else match zones i with
            | .empty => .half blk
            | .half b1 => .full blk b1
            | .full b1 b2 => .full b1 b2
        else zones m) = blankZone m
      have hm_gt : ¬ m < i := by split_ifs at hm <;> omega
      have hm_ne : m ≠ i := by split_ifs at hm <;> omega
      rw [ite_eq_right hm_gt, ite_eq_right hm_ne]
      exact h.above m (by split_ifs at hm <;> omega)
  have hocc : OccStep (fun m => (zones m).occ) (fun m => ((pushHalf H zones y).2 m).occ)
      (some i) := by
    refine .push i hbelow (fun m hm => ?_) ?_ (fun m hm => ?_)
    · simp [pushHalf, i, hm, ZoneData.occ]
    · by_cases hiEq : i = H
      · right
        intro m hm
        have hab := h.above m (by omega)
        refine ⟨by rw [hab]; rfl, ?_⟩
        by_cases hmi : m = i
        · subst hmi; simp [pushHalf, i, hiEq, ZoneData.occ]
        · have hgt : ¬ m < i := by omega
          simp [pushHalf, i, hgt, hmi, hab, blankZone, ZoneData.occ]
      · left
        have hiLt : i < H := by omega
        have hoc : (zones i).occ < 2 := hlt_occ hiLt
        simp only [pushHalf, i, lt_self_iff_false, ↓reduceIte, hiEq]
        cases hz : zones i with
        | empty => simp [ZoneData.occ]
        | half b1 => simp [ZoneData.occ]
        | full b1 b2 => simp [hz, ZoneData.occ] at hoc
    · have h1 : ¬ m < i := by omega
      have h2 : m ≠ i := by omega
      simp [pushHalf, i, h1, h2]
  -- Semantic equivalence
  have heval : ∀ idx, evalHalf (pushHalf H zones y).1 (pushHalf H zones y).2 idx =
      if idx = 0 then y else evalHalf H zones (idx - 1) := by
    intro idx
    by_cases hiEq : i = H
    · have hH' : (pushHalf H zones y).1 = H + 1 := by simp [pushHalf, i, hiEq]
      have hpref' : prefixList (pushHalf H zones y).2 (H + 1) = y :: prefixList zones H := by
        have h1 : prefixList (pushHalf H zones y).2 (H + 1) =
            prefixList (pushHalf H zones y).2 (i + 1) := congrArg _ (congrArg (· + 1) hiEq.symm)
        have h2 : prefixList zones H = prefixList zones i := congrArg _ hiEq.symm
        rw [h1, h2, prefixList_succ, hpref_i]
        have hzi : ((pushHalf H zones y).2 i).toList = blk := by
          simp [pushHalf, i, hiEq, ZoneData.toList, blk, buf]
        rw [hzi, hbuf_split]
      rw [evalHalf, hH', hpref']
      cases idx with
      | zero => simp
      | succ k => simp [evalHalf]
    · have hH' : (pushHalf H zones y).1 = H := by simp [pushHalf, i, hiEq]
      have hiLt : i < H := by omega
      have hzi_eq : ((pushHalf H zones y).2 i).toList = blk ++ (zones i).toList := by
        have hoc := hlt_occ hiLt
        change (if i < i then ZoneData.half ((buf.drop (2 ^ i - 1)).take (2 ^ i))
          else if i = i then
            if i = H then ZoneData.half blk
            else match zones i with
              | .empty => .half blk
              | .half b1 => .full blk b1
              | .full b1 b2 => .full b1 b2
          else zones i).toList = blk ++ (zones i).toList
        simp only [lt_self_iff_false, ↓reduceIte, hiEq]
        cases hz : zones i with
        | empty => simp [ZoneData.toList]
        | half b1 => simp [ZoneData.toList]
        | full b1 b2 => simp [hz, ZoneData.occ] at hoc
      have hpref_succ' : prefixList (pushHalf H zones y).2 (i + 1) =
          y :: prefixList zones (i + 1) := by
        rw [prefixList_succ, hpref_i, hzi_eq, ← List.append_assoc, hbuf_split, prefixList_succ]
        rfl
      have htail := prefixList_append_range' (zones₁ := (pushHalf H zones y).2) (zones₂ := zones)
        hiLt fun m hm => by
          have hgt : ¬ m < i := by omega
          have hne : m ≠ i := by omega
          simp only [pushHalf, i, hgt, hne, ↓reduceIte]
      have htail_orig := prefixList_append_range' (zones₁ := zones) (zones₂ := zones)
        hiLt fun _ _ => rfl
      have hpref_H : prefixList (pushHalf H zones y).2 H = y :: prefixList zones H := by
        rw [htail, htail_orig, hpref_succ']
        rfl
      rw [evalHalf, hH', hpref_H]
      cases idx with
      | zero => simp
      | succ k => simp [evalHalf]
  exact ⟨hinv, hocc, heval⟩

/-- Least zone `i ≤ H` that is either uninitialized (`i = H`) or non-empty (`occ > 0`). -/
private def popLevel (H : ℕ) (zones : ℕ → ZoneData) : ℕ :=
  ((List.range H).find? (fun m => decide (0 < (zones m).occ))).getD H

private lemma popLevel_spec (H : ℕ) (zones : ℕ → ZoneData) :
    popLevel H zones ≤ H ∧
    (∀ m < popLevel H zones, (zones m).occ = 0) ∧
    (popLevel H zones < H → 0 < (zones (popLevel H zones)).occ) := by
  obtain ⟨hle, hbelow, hlt⟩ := find_occ_level_spec H (fun m => decide (0 < (zones m).occ))
  refine ⟨hle, fun m hm => ?_, fun h => of_decide_eq_true (hlt h)⟩
  have hle0 := Nat.le_of_not_lt (of_decide_eq_false (hbelow m hm))
  omega

/-- Pure pop operation on a buffered half-tape: returns `(poppedSymbol, newZones)` at the same
high-water mark `H`. -/
private def popHalf (H : ℕ) (zones : ℕ → ZoneData) : Option Bool × (ℕ → ZoneData) :=
  let i := popLevel H zones
  let blk : List (Option Bool) :=
    if i < H then
      match zones i with
      | .half b1 => b1
      | .full b1 _ => b1
      | .empty => List.replicate (2 ^ i) none
    else List.replicate (2 ^ i) none
  let zones' : ℕ → ZoneData := fun m =>
    if m < i then
      .half ((blk.drop (2 ^ m)).take (2 ^ m))
    else if m = i then
      if i < H then
        match zones i with
        | .full _ b2 => .half b2
        | _ => .empty
      else zones m
    else zones m
  (blk.headD none, zones')

private lemma popHalf_spec {H : ℕ} {zones : ℕ → ZoneData} (h : HalfInv H zones) :
    let res := popHalf H zones
    HalfInv H res.2 ∧
    OccStep (fun m => (zones m).occ) (fun m => (res.2 m).occ) (some (popLevel H zones)) ∧
    res.1 = evalHalf H zones 0 ∧
    (∀ idx, evalHalf H res.2 idx = evalHalf H zones (idx + 1)) := by
  obtain ⟨hiH, hbelow, hlt_occ⟩ := popLevel_spec H zones
  set i := popLevel H zones
  set blk : List (Option Bool) :=
    if i < H then
      match zones i with
      | .half b1 => b1
      | .full b1 _ => b1
      | .empty => List.replicate (2 ^ i) none
    else List.replicate (2 ^ i) none
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hblk_len : blk.length = 2 ^ i := by
    simp only [blk]
    split_ifs with hlt
    · have hws := h.wellSized i
      cases hz : zones i with
      | empty => exact List.length_replicate
      | half b1 => rw [hz] at hws; exact hws
      | full b1 b2 => rw [hz] at hws; exact hws.1
    · exact List.length_replicate
  have hblk_cons : blk.headD none :: (blk.drop 1).take (2 ^ i - 1) = blk := by
    cases hblk : blk with
    | nil => rw [hblk, List.length_nil] at hblk_len; omega
    | cons a t =>
      have ht : t.length = 2 ^ i - 1 := by
        rw [hblk, List.length_cons] at hblk_len; omega
      simp [List.take_of_length_le ht.le]
  have hpref_i : prefixList (popHalf H zones).2 i = (blk.drop 1).take (2 ^ i - 1) := by
    have heq : prefixList (popHalf H zones).2 i =
        (List.range i).flatMap fun m => (blk.drop (2 ^ m)).take (2 ^ m) := by
      refine List.flatMap_congr fun m hm => ?_
      have hmi : m < i := List.mem_range.mp hm
      simp [popHalf, i, blk, hmi, ZoneData.toList]
    rw [heq]
    exact flatMap_drop_take_pow_shift blk i hblk_len.ge
  have hinv : HalfInv H (popHalf H zones).2 := by
    constructor
    · intro m
      dsimp only [popHalf]
      change (if m < i then ZoneData.half ((blk.drop (2 ^ m)).take (2 ^ m))
        else if m = i then
          if i < H then
            match zones i with
            | .full _ b2 => .half b2
            | _ => .empty
          else zones m
        else zones m).WellSized m
      split_ifs with h1 h2 h3
      · simp only [ZoneData.WellSized, List.length_take, List.length_drop, hblk_len]
        have h2m : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at h2m
        omega
      · subst h2
        have hws := h.wellSized i
        cases hz : zones i with
        | empty => trivial
        | half _ => trivial
        | full _ b2 => rw [hz] at hws; exact hws.2
      · exact h.wellSized m
      · exact h.wellSized m
    · intro m hm
      dsimp only [popHalf]
      change (if m < i then ZoneData.half ((blk.drop (2 ^ m)).take (2 ^ m))
        else if m = i then
          if i < H then
            match zones i with
            | .full _ b2 => .half b2
            | _ => .empty
          else zones m
        else zones m) = blankZone m
      have hm_gt : ¬ m < i := by omega
      rw [ite_eq_right hm_gt]
      by_cases hmi : m = i
      · rw [ite_eq_left hmi, ite_eq_right (by omega)]
        exact h.above m hm
      · rw [ite_eq_right hmi]
        exact h.above m hm
  have hocc : OccStep (fun m => (zones m).occ) (fun m => ((popHalf H zones).2 m).occ)
      (some i) := by
    refine .pop i hbelow (fun m hm => ?_) ?_ (fun m hm => ?_)
    · simp [popHalf, i, hm, ZoneData.occ]
    · by_cases hiLt : i < H
      · left
        have hoc := hlt_occ hiLt
        simp only [popHalf, i, lt_self_iff_false, ↓reduceIte, hiLt]
        cases hz : zones i with
        | empty => simp [hz, ZoneData.occ] at hoc
        | half b1 => simp [ZoneData.occ]
        | full b1 b2 => simp [ZoneData.occ]
      · right
        have hiEq : i = H := by omega
        intro m hm
        have hab := h.above m (by omega)
        refine ⟨by rw [hab]; rfl, ?_⟩
        by_cases hmi : m = i
        · subst hmi; simp [popHalf, i, hiLt, hab, blankZone, ZoneData.occ]
        · have hgt : ¬ m < i := by omega
          simp [popHalf, i, hgt, hmi, hab, blankZone, ZoneData.occ]
    · have h1 : ¬ m < i := by omega
      have h2 : m ≠ i := by omega
      simp [popHalf, i, h1, h2]
  -- Semantic equivalence
  have hsem : (popHalf H zones).1 = evalHalf H zones 0 ∧
      ∀ idx, evalHalf H (popHalf H zones).2 idx = evalHalf H zones (idx + 1) := by
    have hpref_orig_i : prefixList zones i = [] := prefixList_of_empty hbelow
    by_cases hiLt : i < H
    · have hzi_eq : (zones i).toList = blk ++ ((popHalf H zones).2 i).toList := by
        have hoc := hlt_occ hiLt
        simp only [popHalf, i, blk, hiLt, lt_self_iff_false, ↓reduceIte]
        cases hz : zones i with
        | empty => simp [hz, ZoneData.occ] at hoc
        | half b1 => simp [ZoneData.toList]
        | full b1 b2 => simp [ZoneData.toList]
      have htail := prefixList_append_range' (zones₁ := (popHalf H zones).2) (zones₂ := zones)
        hiLt fun m hm => by
          have hgt : ¬ m < i := by omega
          have hne : m ≠ i := by omega
          simp only [popHalf, i, hgt, hne, ↓reduceIte]
      have htail_orig := prefixList_append_range' (zones₁ := zones) (zones₂ := zones)
        hiLt fun _ _ => rfl
      have hcons_H : blk.headD none :: prefixList (popHalf H zones).2 H = prefixList zones H := by
        rw [htail, htail_orig, prefixList_succ, prefixList_succ, hpref_i,
          hpref_orig_i, List.nil_append, hzi_eq]
        calc blk.headD none ::
              (((blk.drop 1).take (2 ^ i - 1) ++ ((popHalf H zones).2 i).toList) ++
                (List.range' (i + 1) (H - (i + 1))).flatMap (fun m => (zones m).toList))
            = (blk.headD none :: (blk.drop 1).take (2 ^ i - 1)) ++
                (((popHalf H zones).2 i).toList ++
                  (List.range' (i + 1) (H - (i + 1))).flatMap (fun m => (zones m).toList)) := by
                simp [List.append_assoc]
          _ = (blk ++ ((popHalf H zones).2 i).toList) ++
                (List.range' (i + 1) (H - (i + 1))).flatMap (fun m => (zones m).toList) := by
                rw [hblk_cons, List.append_assoc]
      refine ⟨?_, fun idx => ?_⟩
      · change blk.headD none = (prefixList zones H).getD 0 none
        rw [← hcons_H]
        rfl
      · simp only [evalHalf, ← hcons_H, List.getD_cons_succ]
    · have hiEq : i = H := by omega
      have hblk_rep : blk = List.replicate (2 ^ H) none := by
        simp [blk, hiEq]
      have hpref_orig_H : prefixList zones H = [] := by rw [← hiEq]; exact hpref_orig_i
      have hpref_new_H : prefixList (popHalf H zones).2 H =
          List.replicate (2 ^ H - 1) none := by
        have h1 : prefixList (popHalf H zones).2 H = prefixList (popHalf H zones).2 i :=
          congrArg _ hiEq.symm
        rw [h1, hpref_i, hblk_rep, List.drop_replicate, List.take_replicate, hiEq]
        have : min (2 ^ H - 1) (2 ^ H - 1) = 2 ^ H - 1 := min_self _
        rw [this]
      refine ⟨?_, fun idx => ?_⟩
      · change blk.headD none = (prefixList zones H).getD 0 none
        rw [hblk_rep, hpref_orig_H]
        have hpos : 0 < 2 ^ H := Nat.two_pow_pos H
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ H ≠ 0)
        rw [hm, List.replicate_succ]
        rfl
      · simp only [evalHalf, hpref_new_H, hpref_orig_H, List.getD_eq_getElem?_getD]
        by_cases hlt : idx < 2 ^ H - 1
        · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hlt),
            List.getElem_replicate]
          rfl
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
          rfl
  exact ⟨hinv, hocc, hsem.1, hsem.2⟩

/-! ### Section 3: Two-work-tape `WorkTM` and fixed-width binary compiler -/

/-- Action of a two-work-tape machine with binary I/O and finite work alphabet `Γ`. -/
private structure WorkAction (Γ State : Type*) where
  inputTape : SignType
  w0 : Option (Option Γ) × SignType
  w1 : Option (Option Γ) × SignType
  output : Option Bool
  state : Option State

/-- Configuration of a `WorkTM`. -/
private structure WorkCfg (Γ State : Type*) (input : List Bool) where
  state : Option State
  inputPos : Fin (input.length + 2)
  tape0 : ℤ → Option Γ
  tape1 : ℤ → Option Γ
  pos0 : ℤ
  pos1 : ℤ
  output : List Bool

/-- A two-work-tape deterministic machine with binary I/O and arbitrary work alphabet `Γ`. -/
private structure WorkTM (Γ State : Type*) where
  q₀ : State
  tr : State → Option Bool → Option Γ → Option Γ → WorkAction Γ State

private def WorkCfg.inputSymbol {Γ State : Type*} {input : List Bool}
    (c : WorkCfg Γ State input) : Option Bool :=
  Turing.inputAt input c.inputPos.val

private lemma cfg_inputSymbol_eq_work {k : ℕ} {Γ State₁ State₂ : Type*} {input : List Bool}
    (c : WorkCfg Γ State₁ input) (cfg : Cfg k Bool State₂ input)
    (hip : cfg.inputPos = c.inputPos) :
    cfg.inputSymbol = c.inputSymbol := by
  rw [Cfg.inputSymbol_eq_inputAt, hip, WorkCfg.inputSymbol]

private def WorkCfg.init {Γ State : Type*} (q₀ : State) (input : List Bool) :
    WorkCfg Γ State input where
  state := some q₀
  inputPos := 1
  tape0 := fun _ => none
  tape1 := fun _ => none
  pos0 := 0
  pos1 := 0
  output := []

private def WorkAction.apply {Γ State : Type*} {input : List Bool}
    (a : WorkAction Γ State) (c : WorkCfg Γ State input) : WorkCfg Γ State input where
  state := a.state
  inputPos := moveInputPos c.inputPos a.inputTape
  tape0 := match a.w0.1 with
    | none => c.tape0
    | some v => Function.update c.tape0 c.pos0 v
  tape1 := match a.w1.1 with
    | none => c.tape1
    | some v => Function.update c.tape1 c.pos1 v
  pos0 := c.pos0 + a.w0.2
  pos1 := c.pos1 + a.w1.2
  output := c.output ++ a.output.toList

private def WorkTM.step {Γ State : Type*} {input : List Bool}
    (M : WorkTM Γ State) (c : WorkCfg Γ State input) : WorkCfg Γ State input :=
  match c.state with
  | none => c
  | some q => (M.tr q c.inputSymbol (c.tape0 c.pos0) (c.tape1 c.pos1)).apply c

private def WorkTM.runFrom {Γ State : Type*} {input : List Bool}
    (M : WorkTM Γ State) (c : WorkCfg Γ State input) (t : ℕ) : WorkCfg Γ State input :=
  M.step^[t] c

private lemma WorkTM.runFrom_add {Γ State : Type*} {input : List Bool}
    (M : WorkTM Γ State) (c : WorkCfg Γ State input) (m n : ℕ) :
    M.runFrom c (m + n) = M.runFrom (M.runFrom c m) n := by
  rw [WorkTM.runFrom, Nat.add_comm, Function.iterate_add_apply]
  rfl

private lemma WorkTM.runFrom_succ {Γ State : Type*} {input : List Bool}
    (M : WorkTM Γ State) (c : WorkCfg Γ State input) (n : ℕ) :
    M.runFrom c (n + 1) = M.step (M.runFrom c n) :=
  Function.iterate_succ_apply' _ _ _

/-! #### Fixed-width binary work-tape compiler (`WorkTM Γ State → MultiTapeTM 2 Bool`) -/

section BinaryCompiler

variable {Γ State : Type} [Fintype Γ]

/-- Block width (in binary cells) encoding each cell of `Option Γ`; always at least `2`. -/
private def blockWidth (Γ : Type) [Fintype Γ] : ℕ :=
  Nat.size (Fintype.card Γ) + 2

private lemma two_le_blockWidth (Γ : Type) [Fintype Γ] : 2 ≤ blockWidth Γ :=
  Nat.le_add_left 2 _

private lemma card_lt_two_pow_blockWidth (Γ : Type) [Fintype Γ] :
    Fintype.card Γ < 2 ^ blockWidth Γ := by
  have h1 : Fintype.card Γ < 2 ^ Nat.size (Fintype.card Γ) := by
    by_contra h
    exact Nat.lt_irrefl _ (Nat.lt_size.mpr (Nat.le_of_not_lt h))
  have h2 : 2 ^ Nat.size (Fintype.card Γ) ≤ 2 ^ blockWidth Γ :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  omega

/-- Encode `Option Γ` as `blockWidth Γ` binary tape cells, sending `none` to all `none`. -/
private noncomputable def encCell (x : Option Γ) : Fin (blockWidth Γ) → Option Bool :=
  match x with
  | none => fun _ => none
  | some γ => fun i => some ((Fintype.equivFin Γ γ).val.testBit i.val)

private lemma encCell_injective : Function.Injective (encCell (Γ := Γ)) := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some γ =>
      have h0 := congrFun hxy ⟨0, by have := two_le_blockWidth Γ; omega⟩
      simp [encCell] at h0
  | some γ₁ =>
    cases y with
    | none =>
      have h0 := congrFun hxy ⟨0, by have := two_le_blockWidth Γ; omega⟩
      simp [encCell] at h0
    | some γ₂ =>
      congr 1
      apply (Fintype.equivFin Γ).injective
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < blockWidth Γ
      · have h := congrFun hxy ⟨i, hi⟩
        simpa only [encCell, Option.some.injEq] using h
      · have hb := card_lt_two_pow_blockWidth Γ
        have h1 : (Fintype.equivFin Γ γ₁).val < 2 ^ i :=
          lt_of_lt_of_le (lt_trans (Fintype.equivFin Γ γ₁).isLt hb)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : (Fintype.equivFin Γ γ₂).val < 2 ^ i :=
          lt_of_lt_of_le (lt_trans (Fintype.equivFin Γ γ₂).isLt hb)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private noncomputable def decCell (v : Fin (blockWidth Γ) → Option Bool) : Option Γ :=
  Function.invFun (encCell (Γ := Γ)) v

private lemma decCell_encCell (x : Option Γ) : decCell (encCell x) = x :=
  Function.leftInverse_invFun encCell_injective x

/-- Physical binary tape `t` encodes virtual `Γ`-tape `T` at block width `blockWidth Γ`. -/
private def TapeRep (T : ℤ → Option Γ) (t : ℤ → Option Bool) : Prop :=
  ∀ (z : ℤ) (i : Fin (blockWidth Γ)),
    t ((blockWidth Γ : ℤ) * z + i.val) = encCell (T z) i

private lemma tapeRep_blank : TapeRep (Γ := Γ) (fun _ => none) (fun _ => none) := by
  intro _ _; rfl

/-- States of the binary-compiled 2-work-tape machine. -/
private inductive BinState (Γ State : Type) [Fintype Γ] where
  | read (q : State) (i : Fin (blockWidth Γ))
      (acc0 acc1 : Fin (blockWidth Γ) → Option Bool)
  | write (a : WorkAction Γ State) (i : Fin (blockWidth Γ))
  | move (next : Option State) (m0 m1 : SignType) (i : Fin (blockWidth Γ))

private instance [Fintype State] : Fintype (WorkAction Γ State) :=
  Fintype.ofEquiv
    (SignType × (Option (Option Γ) × SignType) × (Option (Option Γ) × SignType) ×
      Option Bool × Option State)
    { toFun := fun ⟨i, w0, w1, o, s⟩ => ⟨i, w0, w1, o, s⟩
      invFun := fun a => ⟨a.inputTape, a.w0, a.w1, a.output, a.state⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance [Fintype State] : Fintype (BinState Γ State) :=
  Fintype.ofEquiv
    ((State × Fin (blockWidth Γ) × (Fin (blockWidth Γ) → Option Bool) ×
        (Fin (blockWidth Γ) → Option Bool)) ⊕
      (WorkAction Γ State × Fin (blockWidth Γ)) ⊕
      (Option State × SignType × SignType × Fin (blockWidth Γ)))
    { toFun
        | .inl ⟨q, i, a0, a1⟩ => .read q i a0 a1
        | .inr (.inl ⟨a, i⟩) => .write a i
        | .inr (.inr ⟨s, m0, m1, i⟩) => .move s m0 m1 i
      invFun
        | .read q i a0 a1 => .inl ⟨q, i, a0, a1⟩
        | .write a i => .inr (.inl ⟨a, i⟩)
        | .move s m0 m1 i => .inr (.inr ⟨s, m0, m1, i⟩)
      left_inv := fun x => by rcases x with _ | _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def finZero (Γ : Type) [Fintype Γ] : Fin (blockWidth Γ) :=
  ⟨0, by have := two_le_blockWidth Γ; omega⟩

private def finLast (Γ : Type) [Fintype Γ] : Fin (blockWidth Γ) :=
  ⟨blockWidth Γ - 1, by have := two_le_blockWidth Γ; omega⟩

/-- Compile any `WorkTM Γ State` into a canonical binary `MultiTapeTM 2 Bool`. -/
private noncomputable def compileBinary (M : WorkTM Γ State) :
    MultiTapeTM 2 Bool (BinState Γ State) :=
  MultiTapeTM.ofTr (.read M.q₀ (finZero Γ) (fun _ => none) (fun _ => none)) fun st inp work =>
    let B := blockWidth Γ
    match st with
    | .read q i acc0 acc1 =>
      let acc0' := Function.update acc0 i (work 0)
      let acc1' := Function.update acc1 i (work 1)
      if h : i.val + 1 < B then
        { inputTape := 0
          workTapes := fun _ => (none, 1)
          output := none
          state := some (.read q ⟨i.val + 1, h⟩ acc0' acc1') }
      else
        let a := M.tr q inp (decCell acc0') (decCell acc1')
        { inputTape := a.inputTape
          workTapes := fun _ => (none, 0)
          output := a.output
          state := some (.write a (finLast Γ)) }
    | .write a i =>
      let w : Fin 2 → Option (Option Bool) := fun t =>
        if t = 0 then a.w0.1.map (fun v => encCell v i)
        else a.w1.1.map (fun v => encCell v i)
      if h : 0 < i.val then
        { inputTape := 0
          workTapes := fun t => (w t, -1)
          output := none
          state := some (.write a ⟨i.val - 1, by omega⟩) }
      else
        { inputTape := 0
          workTapes := fun t => (w t, 0)
          output := none
          state := some (.move a.state a.w0.2 a.w1.2 (finZero Γ)) }
    | .move next m0 m1 i =>
      let mv : Fin 2 → SignType := fun t => if t = 0 then m0 else m1
      if h : i.val + 1 < B then
        { inputTape := 0
          workTapes := fun t => (none, mv t)
          output := none
          state := some (.move next m0 m1 ⟨i.val + 1, h⟩) }
      else
        { inputTape := 0
          workTapes := fun t => (none, mv t)
          output := none
          state := next.map fun q' => .read q' (finZero Γ) (fun _ => none) (fun _ => none) }

/-- Configuration correspondence between `WorkCfg` and the compiled binary `Cfg 2 Bool`. -/
private structure BinRel {input : List Bool}
    (c : WorkCfg Γ State input) (bcfg : Cfg 2 Bool (BinState Γ State) input) : Prop where
  state : bcfg.state = c.state.map fun q => .read q (finZero Γ) (fun _ => none) (fun _ => none)
  inputPos : bcfg.inputPos = c.inputPos
  rep0 : TapeRep c.tape0 (bcfg.workTapes 0)
  rep1 : TapeRep c.tape1 (bcfg.workTapes 1)
  pos0 : bcfg.workTapePos 0 = (blockWidth Γ : ℤ) * c.pos0
  pos1 : bcfg.workTapePos 1 = (blockWidth Γ : ℤ) * c.pos1
  output : bcfg.output = c.output

private lemma binRel_init (M : WorkTM Γ State) (input : List Bool) :
    BinRel (WorkCfg.init M.q₀ input) ((compileBinary M).initCfg input) where
  state := rfl
  inputPos := rfl
  rep0 := tapeRep_blank
  rep1 := tapeRep_blank
  pos0 := by simp [Cfg.init, WorkCfg.init]
  pos1 := by simp [Cfg.init, WorkCfg.init]
  output := rfl

private lemma compileBinary_read_loop (M : WorkTM Γ State) {input : List Bool}
    (q : State) (ip : Fin (input.length + 2)) (T0 T1 : ℤ → Option Γ)
    (t0 t1 : ℤ → Option Bool) (z0 z1 : ℤ) (out : List Bool)
    (hrep0 : TapeRep T0 t0) (hrep1 : TapeRep T1 t1) :
    ∀ (r : ℕ) (hr : r < blockWidth Γ)
      (acc0 acc1 : Fin (blockWidth Γ) → Option Bool),
      (∀ j : Fin (blockWidth Γ), j.val < r → acc0 j = encCell (T0 z0) j) →
      (∀ j : Fin (blockWidth Γ), j.val < r → acc1 j = encCell (T1 z1) j) →
      (compileBinary M).runFrom
        ⟨some (.read q ⟨r, hr⟩ acc0 acc1), ip,
          fun t => if t = 0 then t0 else t1,
          fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
          out⟩ (blockWidth Γ - r) =
      let a := M.tr q (WorkCfg.inputSymbol ⟨some q, ip, T0, T1, z0, z1, out⟩) (T0 z0) (T1 z1)
      ⟨some (.write a (finLast Γ)), moveInputPos ip a.inputTape,
        fun t => if t = 0 then t0 else t1,
        fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + (blockWidth Γ - 1 : ℕ)
          else (blockWidth Γ : ℤ) * z1 + (blockWidth Γ - 1 : ℕ),
        out ++ a.output.toList⟩ := by
  intro r hr
  induction hrem : blockWidth Γ - r generalizing r with
  | zero => omega
  | succ rem ih =>
    intro acc0 acc1 ha0 ha1
    rw [show rem + 1 = 1 + rem by omega, runFrom_add, runFrom_one]
    have hw0 : t0 ((blockWidth Γ : ℤ) * z0 + r) = encCell (T0 z0) ⟨r, hr⟩ := hrep0 z0 ⟨r, hr⟩
    have hw1 : t1 ((blockWidth Γ : ℤ) * z1 + r) = encCell (T1 z1) ⟨r, hr⟩ := hrep1 z1 ⟨r, hr⟩
    have hstep_eq :
        (compileBinary M).step
          ⟨some (.read q ⟨r, hr⟩ acc0 acc1), ip,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
            out⟩ =
        let acc0' := Function.update acc0 ⟨r, hr⟩ (encCell (T0 z0) ⟨r, hr⟩)
        let acc1' := Function.update acc1 ⟨r, hr⟩ (encCell (T1 z1) ⟨r, hr⟩)
        if h : r + 1 < blockWidth Γ then
          ⟨some (.read q ⟨r + 1, h⟩ acc0' acc1'), ip,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + (r + 1 : ℕ)
              else (blockWidth Γ : ℤ) * z1 + (r + 1 : ℕ),
            out⟩
        else
          let a := M.tr q (WorkCfg.inputSymbol ⟨some q, ip, T0, T1, z0, z1, out⟩)
            (decCell acc0') (decCell acc1')
          ⟨some (.write a (finLast Γ)), moveInputPos ip a.inputTape,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
            out ++ a.output.toList⟩ := by
      rw [step_of_state rfl]
      have hinp : Cfg.inputSymbol
          (⟨some (.read q ⟨r, hr⟩ acc0 acc1), ip,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
            out⟩ : Cfg 2 Bool (BinState Γ State) input) =
          WorkCfg.inputSymbol ⟨some q, ip, T0, T1, z0, z1, out⟩ :=
        cfg_inputSymbol_eq_work _ _ rfl
      have hws0 : Cfg.workTapeSymbols
          (⟨some (.read q ⟨r, hr⟩ acc0 acc1), ip,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
            out⟩ : Cfg 2 Bool (BinState Γ State) input) 0 = encCell (T0 z0) ⟨r, hr⟩ := by
        simpa [Cfg.workTapeSymbols] using hw0
      have hws1 : Cfg.workTapeSymbols
          (⟨some (.read q ⟨r, hr⟩ acc0 acc1), ip,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
            out⟩ : Cfg 2 Bool (BinState Γ State) input) 1 = encCell (T1 z1) ⟨r, hr⟩ := by
        simpa [Cfg.workTapeSymbols] using hw1
      simp only [compileBinary, tr_ofTr, hinp, hws0, hws1]
      split_ifs with h
      · refine Cfg.ext rfl (moveInputPos_zero ip) (funext fun t => rfl) (funext fun t => ?_)
          (List.append_nil out)
        simp only [Action.apply_workTapePos, SignType.coe_one, Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
      · refine Cfg.ext rfl rfl (funext fun t => rfl) (funext fun t => ?_) rfl
        simp only [Action.apply_workTapePos, SignType.coe_zero, add_zero]
    rw [hstep_eq]
    by_cases h : r + 1 < blockWidth Γ
    · simp only [h, ↓reduceDIte]
      refine ih (r + 1) h (by omega) _ _ ?_ ?_
      · intro j hj
        by_cases hje : j.val = r
        · have : j = ⟨r, hr⟩ := Fin.ext hje
          subst this; simp
        · rw [Function.update_of_ne (fun he => hje (congrArg Fin.val he))]
          exact ha0 j (by omega)
      · intro j hj
        by_cases hje : j.val = r
        · have : j = ⟨r, hr⟩ := Fin.ext hje
          subst this; simp
        · rw [Function.update_of_ne (fun he => hje (congrArg Fin.val he))]
          exact ha1 j (by omega)
    · have hrem0 : rem = 0 := by omega
      have hr_last : r = blockWidth Γ - 1 := by omega
      subst hrem0
      simp only [h, ↓reduceDIte, runFrom, Function.iterate_zero_apply]
      have ha0_eq : Function.update acc0 ⟨r, hr⟩ (encCell (T0 z0) ⟨r, hr⟩) = encCell (T0 z0) := by
        funext j
        by_cases hje : j.val = r
        · have : j = ⟨r, hr⟩ := Fin.ext hje; subst this; simp
        · rw [Function.update_of_ne (fun he => hje (congrArg Fin.val he))]
          exact ha0 j (by omega)
      have ha1_eq : Function.update acc1 ⟨r, hr⟩ (encCell (T1 z1) ⟨r, hr⟩) = encCell (T1 z1) := by
        funext j
        by_cases hje : j.val = r
        · have : j = ⟨r, hr⟩ := Fin.ext hje; subst this; simp
        · rw [Function.update_of_ne (fun he => hje (congrArg Fin.val he))]
          exact ha1 j (by omega)
      rw [ha0_eq, ha1_eq, decCell_encCell, decCell_encCell, hr_last]

private noncomputable def writeCellRange (B : ℕ) (z : ℤ) (w : Option (Option Γ))
    (t : ℤ → Option Bool) (lo hi : ℕ) : ℤ → Option Bool :=
  fun p =>
    match w with
    | none => t p
    | some v =>
      if _ : (B : ℤ) * z + lo ≤ p ∧ p ≤ (B : ℤ) * z + hi then
        if hlt : (p - (B : ℤ) * z).toNat < blockWidth Γ then
          encCell v ⟨(p - (B : ℤ) * z).toNat, hlt⟩
        else t p
      else t p

private lemma update_writeCellRange (z : ℤ) (w : Option (Option Γ))
    (t : ℤ → Option Bool) (r : ℕ) (hr : r < blockWidth Γ) :
    (match w.map (fun v => encCell v ⟨r, hr⟩) with
      | none => writeCellRange (blockWidth Γ) z w t (r + 1) (blockWidth Γ - 1)
      | some s => Function.update
          (writeCellRange (blockWidth Γ) z w t (r + 1) (blockWidth Γ - 1))
          ((blockWidth Γ : ℤ) * z + r) s) =
      writeCellRange (blockWidth Γ) z w t r (blockWidth Γ - 1) := by
  cases w with
  | none =>
    funext p
    simp [writeCellRange]
  | some v =>
    funext p
    simp only [Option.map_some, Function.update_apply, writeCellRange]
    by_cases hp : p = (blockWidth Γ : ℤ) * z + r
    · subst hp
      have hsub : ((blockWidth Γ : ℤ) * z + r - (blockWidth Γ : ℤ) * z).toNat = r := by omega
      simp only [↓reduceIte, le_refl, true_and]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext hsub.symm
    · simp only [hp, ↓reduceIte]
      by_cases h1 : (blockWidth Γ : ℤ) * z + (r + 1 : ℕ) ≤ p ∧
          p ≤ (blockWidth Γ : ℤ) * z + (blockWidth Γ - 1 : ℕ)
      · have h2 : (blockWidth Γ : ℤ) * z + (r : ℕ) ≤ p ∧
            p ≤ (blockWidth Γ : ℤ) * z + (blockWidth Γ - 1 : ℕ) := by omega
        simp only [h1, h2]
      · have h2 : ¬ ((blockWidth Γ : ℤ) * z + (r : ℕ) ≤ p ∧
            p ≤ (blockWidth Γ : ℤ) * z + (blockWidth Γ - 1 : ℕ)) := by omega
        simp only [h1, h2]

private lemma tapeRep_writeCellRange {T : ℤ → Option Γ} {t : ℤ → Option Bool}
    (hrep : TapeRep T t) (z : ℤ) (w : Option (Option Γ)) :
    TapeRep (match w with | none => T | some v => Function.update T z v)
      (writeCellRange (blockWidth Γ) z w t 0 (blockWidth Γ - 1)) := by
  intro z' i
  cases w with
  | none => simpa [writeCellRange] using hrep z' i
  | some v =>
    simp only [writeCellRange, Function.update_apply]
    have hB : 0 < blockWidth Γ := by have := two_le_blockWidth Γ; omega
    by_cases hzz : z' = z
    · subst hzz
      have hsub : ((blockWidth Γ : ℤ) * z' + i.val - (blockWidth Γ : ℤ) * z').toNat = i.val := by
        omega
      rw [dite_eq_left (by omega), dite_eq_left (by omega), ite_eq_left rfl]
      congr 1; exact Fin.ext hsub
    · have hout : ¬ ((blockWidth Γ : ℤ) * z + (0 : ℕ) ≤ (blockWidth Γ : ℤ) * z' + i.val ∧
          (blockWidth Γ : ℤ) * z' + i.val ≤ (blockWidth Γ : ℤ) * z + (blockWidth Γ - 1 : ℕ)) := by
        intro ⟨hlo, hhi⟩
        have hlt : (i.val : ℤ) < (blockWidth Γ : ℤ) := by exact_mod_cast i.isLt
        rcases lt_or_gt_of_ne hzz with hltz | hgtz
        · have : (blockWidth Γ : ℤ) * z' + (blockWidth Γ : ℤ) ≤ (blockWidth Γ : ℤ) * z := by
            nlinarith
          omega
        · have : (blockWidth Γ : ℤ) * z + (blockWidth Γ : ℤ) ≤ (blockWidth Γ : ℤ) * z' := by
            nlinarith
          omega
      rw [dite_eq_right hout, ite_eq_right hzz]
      exact hrep z' i

private lemma compileBinary_write_loop (M : WorkTM Γ State) {input : List Bool}
    (a : WorkAction Γ State) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (z0 z1 : ℤ) (out : List Bool) :
    ∀ (r : ℕ) (hr : r < blockWidth Γ),
      (compileBinary M).runFrom
        ⟨some (.write a ⟨r, hr⟩), ip,
          fun t =>
            if t = 0 then writeCellRange (blockWidth Γ) z0 a.w0.1 t0 (r + 1) (blockWidth Γ - 1)
            else writeCellRange (blockWidth Γ) z1 a.w1.1 t1 (r + 1) (blockWidth Γ - 1),
          fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
          out⟩ (r + 1) =
      ⟨some (.move a.state a.w0.2 a.w1.2 (finZero Γ)), ip,
        fun t => if t = 0 then writeCellRange (blockWidth Γ) z0 a.w0.1 t0 0 (blockWidth Γ - 1)
          else writeCellRange (blockWidth Γ) z1 a.w1.1 t1 0 (blockWidth Γ - 1),
        fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 else (blockWidth Γ : ℤ) * z1,
        out⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr
    rw [runFrom_one, step_of_state rfl]
    simp only [compileBinary, tr_ofTr, Nat.not_lt_zero, ↓reduceDIte]
    refine Cfg.ext rfl (moveInputPos_zero ip) (funext fun t => ?_) (funext fun t => ?_)
      (List.append_nil out)
    · fin_cases t
      · rw [Action.apply_workTapes]
        have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        simp only [h0, ↓reduceIte]
        have hu := update_writeCellRange z0 a.w0.1 t0 0 hr
        cases hw : a.w0.1 <;> rw [hw] at hu <;> exact hu
      · rw [Action.apply_workTapes]
        have h1 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
        simp only [h1, ↓reduceIte]
        have hu := update_writeCellRange z1 a.w1.1 t1 0 hr
        cases hw : a.w1.1 <;> rw [hw] at hu <;> exact hu
    · simp only [Action.apply_workTapePos, SignType.coe_zero, add_zero, Nat.cast_zero]
  | succ r ih =>
    intro hr
    have hsplit : ∀ cfg : Cfg 2 Bool (BinState Γ State) input,
        (compileBinary M).runFrom cfg (r + 1 + 1) =
          (compileBinary M).runFrom ((compileBinary M).step cfg) (r + 1) := fun cfg => by
      rw [show r + 1 + 1 = 1 + (r + 1) by omega, runFrom_add, runFrom_one]
    rw [hsplit, step_of_state rfl]
    have hstep_eq : ∀ inp ws,
        ((compileBinary M).tr (.write a ⟨r + 1, hr⟩) inp ws).apply
          ⟨some (.write a ⟨r + 1, hr⟩), ip,
            fun t => if t = 0
              then writeCellRange (blockWidth Γ) z0 a.w0.1 t0 (r + 1 + 1) (blockWidth Γ - 1)
              else writeCellRange (blockWidth Γ) z1 a.w1.1 t1 (r + 1 + 1) (blockWidth Γ - 1),
            fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + (r + 1 : ℕ)
              else (blockWidth Γ : ℤ) * z1 + (r + 1 : ℕ),
            out⟩ =
        ⟨some (.write a ⟨r, by omega⟩), ip,
          fun t => if t = 0
            then writeCellRange (blockWidth Γ) z0 a.w0.1 t0 (r + 1) (blockWidth Γ - 1)
            else writeCellRange (blockWidth Γ) z1 a.w1.1 t1 (r + 1) (blockWidth Γ - 1),
          fun t => if t = 0 then (blockWidth Γ : ℤ) * z0 + r else (blockWidth Γ : ℤ) * z1 + r,
          out⟩ := by
      intro inp ws
      simp only [compileBinary, tr_ofTr, Nat.zero_lt_succ, ↓reduceDIte]
      refine Cfg.ext (by simp) (moveInputPos_zero ip) (funext fun t => ?_) (funext fun t => ?_)
        (List.append_nil out)
      · fin_cases t
        · rw [Action.apply_workTapes]
          have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          simp only [h0, ↓reduceIte]
          have hu := update_writeCellRange z0 a.w0.1 t0 (r + 1) hr
          cases hw : a.w0.1 <;> rw [hw] at hu <;> exact hu
        · rw [Action.apply_workTapes]
          have h1 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
          simp only [h1, ↓reduceIte]
          have hu := update_writeCellRange z1 a.w1.1 t1 (r + 1) hr
          cases hw : a.w1.1 <;> rw [hw] at hu <;> exact hu
      · simp only [Action.apply_workTapePos, SignType.coe_neg_one, Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
    rw [hstep_eq]
    exact ih (by omega)

private lemma compileBinary_move_loop (M : WorkTM Γ State) {input : List Bool}
    (next : Option State) (m0 m1 : SignType) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (p0 p1 : ℤ) (out : List Bool) :
    ∀ (r : ℕ) (hr : r < blockWidth Γ),
      (compileBinary M).runFrom
        ⟨some (.move next m0 m1 ⟨r, hr⟩), ip,
          fun t => if t = 0 then t0 else t1,
          fun t => if t = 0 then p0 + (r : ℤ) * m0 else p1 + (r : ℤ) * m1,
          out⟩ (blockWidth Γ - r) =
      ⟨next.map fun q' => .read q' (finZero Γ) (fun _ => none) (fun _ => none), ip,
        fun t => if t = 0 then t0 else t1,
        fun t => if t = 0 then p0 + (blockWidth Γ : ℤ) * m0 else p1 + (blockWidth Γ : ℤ) * m1,
        out⟩ := by
  intro r hr
  induction hrem : blockWidth Γ - r generalizing r with
  | zero => omega
  | succ rem ih =>
    rw [show rem + 1 = 1 + rem by omega, runFrom_add, runFrom_one, step_of_state rfl]
    simp only [compileBinary, tr_ofTr]
    by_cases h : r + 1 < blockWidth Γ
    · simp only [h, ↓reduceDIte]
      have hcfg :
          ({ inputTape := 0
             workTapes := fun t : Fin 2 => (none, if t = 0 then m0 else m1)
             output := none
             state := some (.move next m0 m1 ⟨r + 1, h⟩) } : Action 2 Bool (BinState Γ State)).apply
            ⟨some (.move next m0 m1 ⟨r, hr⟩), ip,
              fun t => if t = 0 then t0 else t1,
              fun t => if t = 0 then p0 + (r : ℤ) * m0 else p1 + (r : ℤ) * m1,
              out⟩ =
          ⟨some (.move next m0 m1 ⟨r + 1, h⟩), ip,
            fun t => if t = 0 then t0 else t1,
            fun t => if t = 0 then p0 + ((r + 1 : ℕ) : ℤ) * m0
              else p1 + ((r + 1 : ℕ) : ℤ) * m1,
            out⟩ := by
        refine Cfg.ext rfl (moveInputPos_zero ip) (funext fun t => rfl) (funext fun t => ?_)
          (List.append_nil out)
        simp only [Action.apply_workTapePos, Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
      rw [hcfg]
      exact ih (r + 1) h (by omega)
    · have hrem0 : rem = 0 := by omega
      have hr_eq : r + 1 = blockWidth Γ := by omega
      subst hrem0
      simp only [h, ↓reduceDIte, runFrom, Function.iterate_zero_apply]
      refine Cfg.ext rfl (moveInputPos_zero ip) (funext fun t => rfl) (funext fun t => ?_)
        (List.append_nil out)
      simp only [Action.apply_workTapePos]
      have hcast : (r : ℤ) + 1 = (blockWidth Γ : ℤ) := by exact_mod_cast hr_eq
      split_ifs <;> rw [← hcast] <;> ring

private lemma compileBinary_step (M : WorkTM Γ State) {input : List Bool}
    {c : WorkCfg Γ State input} {bcfg : Cfg 2 Bool (BinState Γ State) input}
    (hrel : BinRel c bcfg) :
    BinRel (M.step c) ((compileBinary M).runFrom bcfg (3 * blockWidth Γ)) := by
  cases hst : c.state with
  | none =>
    have hb : bcfg.state = none := by rw [hrel.state, hst]; rfl
    rw [WorkTM.step, hst, runFrom_eq_of_halt (compileBinary M) bcfg (Nat.zero_le _) hb]
    exact hrel
  | some q =>
    have hbcfg : bcfg =
        ⟨some (.read q (finZero Γ) (fun _ => none) (fun _ => none)), c.inputPos,
          fun t => if t = 0 then bcfg.workTapes 0 else bcfg.workTapes 1,
          fun t => if t = 0 then (blockWidth Γ : ℤ) * c.pos0 + (0 : ℕ)
            else (blockWidth Γ : ℤ) * c.pos1 + (0 : ℕ),
          c.output⟩ := by
      refine Cfg.ext (by rw [hrel.state, hst]; rfl) hrel.inputPos
        (funext fun t => by fin_cases t <;> rfl)
        (funext fun t => by fin_cases t <;> simp [hrel.pos0, hrel.pos1])
        hrel.output
    rw [hbcfg, show 3 * blockWidth Γ = blockWidth Γ + (blockWidth Γ + blockWidth Γ) by omega,
      runFrom_add, runFrom_add]
    have hB : 0 < blockWidth Γ := by have := two_le_blockWidth Γ; omega
    have hread := compileBinary_read_loop M q c.inputPos c.tape0 c.tape1
      (bcfg.workTapes 0) (bcfg.workTapes 1) c.pos0 c.pos1 c.output hrel.rep0 hrel.rep1
      0 hB (fun _ => none) (fun _ => none) (fun _ h => (Nat.not_lt_zero _ h).elim)
      (fun _ h => (Nat.not_lt_zero _ h).elim)
    rw [Nat.sub_zero] at hread
    have hc_eq : (⟨some q, c.inputPos, c.tape0, c.tape1, c.pos0, c.pos1, c.output⟩ :
        WorkCfg Γ State input) = c := by cases c; dsimp only at hst; rw [hst]
    rw [hc_eq] at hread
    change (compileBinary M).runFrom
      ((compileBinary M).runFrom
        ((compileBinary M).runFrom
          ⟨some (.read q ⟨0, hB⟩ (fun _ => none) (fun _ => none)), c.inputPos,
            fun t => if t = 0 then bcfg.workTapes 0 else bcfg.workTapes 1,
            fun t => if t = 0 then (blockWidth Γ : ℤ) * c.pos0 + (0 : ℕ)
              else (blockWidth Γ : ℤ) * c.pos1 + (0 : ℕ),
            c.output⟩ (blockWidth Γ)) (blockWidth Γ)) (blockWidth Γ) |> BinRel (M.step c)
    rw [hread]
    set a := M.tr q c.inputSymbol (c.tape0 c.pos0) (c.tape1 c.pos1)
    have hwrite_init : ∀ t : Fin 2,
        (if t = 0 then bcfg.workTapes 0 else bcfg.workTapes 1) =
        (if t = 0
          then writeCellRange (blockWidth Γ) c.pos0 a.w0.1 (bcfg.workTapes 0)
            (blockWidth Γ - 1 + 1) (blockWidth Γ - 1)
          else writeCellRange (blockWidth Γ) c.pos1 a.w1.1 (bcfg.workTapes 1)
            (blockWidth Γ - 1 + 1) (blockWidth Γ - 1)) := by
      have hw_empty : ∀ (z : ℤ) (w : Option (Option Γ)) (t : ℤ → Option Bool),
          t = writeCellRange (blockWidth Γ) z w t (blockWidth Γ - 1 + 1) (blockWidth Γ - 1) := by
        intro z w t
        funext p
        cases w with
        | none => rfl
        | some v =>
          simp only [writeCellRange]
          have hnot : ¬ ((blockWidth Γ : ℤ) * z + (blockWidth Γ - 1 + 1 : ℕ) ≤ p ∧
              p ≤ (blockWidth Γ : ℤ) * z + (blockWidth Γ - 1 : ℕ)) := by
            intro ⟨h1, h2⟩
            push_cast at h1
            omega
          rw [dite_eq_right hnot]
      intro t
      split_ifs
      · exact hw_empty c.pos0 a.w0.1 (bcfg.workTapes 0)
      · exact hw_empty c.pos1 a.w1.1 (bcfg.workTapes 1)
    have hwrite_cfg :
        (⟨some (.write a (finLast Γ)), moveInputPos c.inputPos a.inputTape,
          fun t => if t = 0 then bcfg.workTapes 0 else bcfg.workTapes 1,
          fun t => if t = 0 then (blockWidth Γ : ℤ) * c.pos0 + (blockWidth Γ - 1 : ℕ)
            else (blockWidth Γ : ℤ) * c.pos1 + (blockWidth Γ - 1 : ℕ),
          c.output ++ a.output.toList⟩ : Cfg 2 Bool (BinState Γ State) input) =
        ⟨some (.write a ⟨blockWidth Γ - 1, by omega⟩), moveInputPos c.inputPos a.inputTape,
          fun t => if t = 0
            then writeCellRange (blockWidth Γ) c.pos0 a.w0.1 (bcfg.workTapes 0)
              (blockWidth Γ - 1 + 1) (blockWidth Γ - 1)
            else writeCellRange (blockWidth Γ) c.pos1 a.w1.1 (bcfg.workTapes 1)
              (blockWidth Γ - 1 + 1) (blockWidth Γ - 1),
          fun t => if t = 0 then (blockWidth Γ : ℤ) * c.pos0 + (blockWidth Γ - 1 : ℕ)
            else (blockWidth Γ : ℤ) * c.pos1 + (blockWidth Γ - 1 : ℕ),
          c.output ++ a.output.toList⟩ :=
      Cfg.ext rfl rfl (funext hwrite_init) rfl rfl
    rw [hwrite_cfg]
    have hwrite := (congrArg (fun n => (compileBinary M).runFrom _ n)
      (Nat.sub_add_cancel hB).symm).trans
      (compileBinary_write_loop M a (moveInputPos c.inputPos a.inputTape)
        (bcfg.workTapes 0) (bcfg.workTapes 1) c.pos0 c.pos1 (c.output ++ a.output.toList)
        (blockWidth Γ - 1) (by omega))
    rw [hwrite]
    have hmove := compileBinary_move_loop M a.state a.w0.2 a.w1.2
      (moveInputPos c.inputPos a.inputTape)
      (writeCellRange (blockWidth Γ) c.pos0 a.w0.1 (bcfg.workTapes 0) 0 (blockWidth Γ - 1))
      (writeCellRange (blockWidth Γ) c.pos1 a.w1.1 (bcfg.workTapes 1) 0 (blockWidth Γ - 1))
      ((blockWidth Γ : ℤ) * c.pos0) ((blockWidth Γ : ℤ) * c.pos1)
      (c.output ++ a.output.toList) 0 hB
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hmove
    change BinRel (M.step c) ((compileBinary M).runFrom
      ⟨some (.move a.state a.w0.2 a.w1.2 ⟨0, hB⟩),
        moveInputPos c.inputPos a.inputTape,
        fun t => if t = 0
          then writeCellRange (blockWidth Γ) c.pos0 a.w0.1 (bcfg.workTapes 0) 0 (blockWidth Γ - 1)
          else writeCellRange (blockWidth Γ) c.pos1 a.w1.1 (bcfg.workTapes 1) 0 (blockWidth Γ - 1),
        fun t => if t = 0 then (blockWidth Γ : ℤ) * c.pos0 else (blockWidth Γ : ℤ) * c.pos1,
        c.output ++ a.output.toList⟩ (blockWidth Γ))
    rw [hmove]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [WorkTM.step, hst, WorkAction.apply, a]
    · simp [WorkTM.step, hst, WorkAction.apply, a]
    · simp only [WorkTM.step, hst, WorkAction.apply, a, ↓reduceIte]
      exact tapeRep_writeCellRange hrel.rep0 c.pos0 a.w0.1
    · simp only [WorkTM.step, hst, WorkAction.apply, a, Fin.reduceEq, ↓reduceIte]
      exact tapeRep_writeCellRange hrel.rep1 c.pos1 a.w1.1
    · simp only [WorkTM.step, hst, WorkAction.apply, a, ↓reduceIte]
      ring
    · simp only [WorkTM.step, hst, WorkAction.apply, a, Fin.reduceEq, ↓reduceIte]
      ring
    · simp [WorkTM.step, hst, WorkAction.apply, a]

private lemma compileBinary_runFrom (M : WorkTM Γ State) (input : List Bool) (t : ℕ) :
    BinRel (M.runFrom (WorkCfg.init M.q₀ input) t)
      ((compileBinary M).runFrom ((compileBinary M).initCfg input) (3 * blockWidth Γ * t)) := by
  induction t with
  | zero => exact binRel_init M input
  | succ t ih =>
    rw [WorkTM.runFrom_succ, Nat.mul_succ, runFrom_add]
    exact compileBinary_step M ih

end BinaryCompiler

/-! ### Section 4: Hennie–Stearns buffered 2-tape `WorkTM` -/

/-- A pair of optional virtual tape symbols stored in one physical cell of a half-tape track:
`slot1` is the nearer block's symbol, `slot2` is the farther block's symbol. -/
private structure SlotPair where
  slot1 : Option (Option Bool)
  slot2 : Option (Option Bool)
deriving DecidableEq

private instance : Fintype SlotPair :=
  Fintype.ofEquiv (Option (Option Bool) × Option (Option Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.slot1, s.slot2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A cell on work tape `0` storing zone boundary tags and slot pairs for all `k` tracks and both
sides (`false` = left half-tape, `true` = right half-tape). -/
private structure TrackCell (k : ℕ) where
  isStart : Bool
  isEnd : Bool
  tracks : Fin k → Bool → SlotPair
deriving DecidableEq

private instance (k : ℕ) : Fintype (TrackCell k) :=
  Fintype.ofEquiv (Bool × Bool × (Fin k → Bool → SlotPair))
    { toFun := fun ⟨s, e, tr⟩ => ⟨s, e, tr⟩
      invFun := fun c => ⟨c.isStart, c.isEnd, c.tracks⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Work alphabet shared by tape `0` (`Sum.inl`) and scratch tape `1` (`Sum.inr`). -/
private abbrev HSWorkSym (k : ℕ) := TrackCell k ⊕ Option Bool

private def TrackCell.setTrack {k : ℕ} (c : TrackCell k) (j : Fin k) (side : Bool)
    (sp : SlotPair) : TrackCell k :=
  { c with tracks := fun j' s' => if j' = j ∧ s' = side then sp else c.tracks j' s' }

private def TrackCell.fresh {k : ℕ} (isStart isEnd : Bool) (j : Fin k) (side : Bool)
    (b : Option Bool) : TrackCell k where
  isStart := isStart
  isEnd := isEnd
  tracks := fun j' s' => if j' = j ∧ s' = side then ⟨some b, none⟩ else ⟨some none, none⟩

/-- Extract the `SlotPair` at offset `r` of a `ZoneData`. -/
private def ZoneData.slotAt (z : ZoneData) (r : ℕ) : SlotPair :=
  match z with
  | .empty => ⟨none, none⟩
  | .half b1 => ⟨some (b1.getD r none), none⟩
  | .full b1 b2 => ⟨some (b1.getD r none), some (b2.getD r none)⟩

/-- Physical cell stored on Tape 0 at zone `m`, offset `r < 2 ^ m`. -/
private def expectedCell {k : ℕ} (B : Fin k → Bool → ℕ → ZoneData) (m r : ℕ) : TrackCell k where
  isStart := decide (r = 0)
  isEnd := decide (r + 1 = 2 ^ m)
  tracks j s := (B j s m).slotAt r

/-- Tape 0 holds the exact layout of `B` up to high-water mark `H`, and is blank outside
`[0, 2 ^ H - 2]`. -/
private def Tape0Rep {k : ℕ} (H : ℕ) (B : Fin k → Bool → ℕ → ZoneData)
    (t0 : ℤ → Option (HSWorkSym k)) : Prop :=
  (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0 p = none) ∧
  (∀ (m : ℕ), m < H → ∀ (r : ℕ), r < 2 ^ m →
    t0 ((2 ^ m - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B m r)))

private lemma tape0Rep_blank (k : ℕ) :
    Tape0Rep (k := k) 0 (fun _ _ m => blankZone m) (fun _ => none) := by
  refine ⟨fun _ _ => rfl, fun m hm => (Nat.not_lt_zero _ hm).elim⟩

/-- Scratch tape `1` holds a list `L` in cells `[0 .. L.length - 1]` and is blank elsewhere. -/
private def Tape1Rep {k : ℕ} (L : List (Option Bool))
    (t1 : ℤ → Option (HSWorkSym k)) : Prop :=
  ∀ p : ℤ, t1 p =
    if h : 0 ≤ p ∧ p.toNat < L.length then some (.inr (L[p.toNat]'h.2)) else none

private lemma tape1Rep_nil (k : ℕ) : Tape1Rep (k := k) [] (fun _ => none) := by
  intro p; simp

private lemma tape1Rep_update_snoc {k : ℕ} {L : List (Option Bool)} {t1 : ℤ → Option (HSWorkSym k)}
    (ht1 : Tape1Rep L t1) (b : Option Bool) :
    Tape1Rep (L ++ [b]) (Function.update t1 (L.length : ℤ) (some (.inr b))) := by
  intro p
  rw [Function.update_apply]
  by_cases hp : p = (L.length : ℤ)
  · subst hp
    have hlt : (L.length : ℤ).toNat < (L ++ [b]).length := by simp
    rw [ite_eq_left rfl, dite_eq_left ⟨Int.natCast_nonneg _, hlt⟩]
    simp
  · rw [ite_eq_right hp, ht1 p]
    by_cases h1 : 0 ≤ p ∧ p.toNat < L.length
    · rw [dite_eq_left h1, dite_eq_left ⟨h1.1, by simp; omega⟩]
      congr 2
      exact (List.getElem_append_left h1.2).symm
    · rw [dite_eq_right h1, dite_eq_right]
      intro ⟨h0, hlt⟩
      simp only [List.length_append, List.length_singleton] at hlt
      have : p.toNat = L.length := by omega
      exact hp (by omega)

private lemma tape1Rep_erase_last {k : ℕ} {L : List (Option Bool)} {b : Option Bool}
    {t1 : ℤ → Option (HSWorkSym k)} (ht1 : Tape1Rep (L ++ [b]) t1) :
    Tape1Rep L (Function.update t1 (L.length : ℤ) none) := by
  intro p
  rw [Function.update_apply]
  by_cases hp : p = (L.length : ℤ)
  · subst hp
    rw [ite_eq_left rfl, dite_eq_right]
    intro ⟨_, hlt⟩; omega
  · rw [ite_eq_right hp, ht1 p]
    by_cases h1 : 0 ≤ p ∧ p.toNat < L.length
    · rw [dite_eq_left ⟨h1.1, by simp; omega⟩, dite_eq_left h1]
      congr 2
      exact List.getElem_append_left h1.2
    · rw [dite_eq_right, dite_eq_right h1]
      intro ⟨h0, hlt⟩
      simp only [List.length_append, List.length_singleton] at hlt
      have : p.toNat = L.length := by omega
      exact hp (by omega)

private lemma tape1Rep_get {k : ℕ} {L : List (Option Bool)} {t1 : ℤ → Option (HSWorkSym k)}
    (ht1 : Tape1Rep L t1) {n : ℕ} (hn : n < L.length) :
    t1 (n : ℤ) = some (.inr (L[n]'hn)) := by
  rw [ht1 (n : ℤ), dite_eq_left ⟨Int.natCast_nonneg n, by simpa using hn⟩]
  simp only [Int.toNat_natCast]

private lemma tape1Rep_take_get {k : ℕ} {L : List (Option Bool)} {m n : ℕ}
    {t1 : ℤ → Option (HSWorkSym k)} (ht1 : Tape1Rep (L.take m) t1) (hnm : n < m)
    (hn : n < L.length) : t1 (n : ℤ) = some (.inr (L[n]'hn)) := by
  have hlt : n < (L.take m).length := by rw [List.length_take]; omega
  rw [tape1Rep_get ht1 hlt, List.getElem_take]

private lemma tape1Rep_erase_take {k : ℕ} {L : List (Option Bool)} {n : ℕ}
    {t1 : ℤ → Option (HSWorkSym k)} (hn : n < L.length) (ht1 : Tape1Rep (L.take (n + 1)) t1) :
    Tape1Rep (L.take n) (Function.update t1 (n : ℤ) none) := by
  have hlen : (L.take n).length = n := by rw [List.length_take]; omega
  have htake : L.take (n + 1) = L.take n ++ [L[n]'hn] := List.take_succ_eq_append_getElem hn
  rw [htake] at ht1
  have her := tape1Rep_erase_last ht1
  rwa [hlen] at her

/-- Micro-routine phases for `PUSH` and `POP` on a single half-tape `(j, side)`. -/
private inductive ShiftPhase where
  | pushInit (y : Option Bool)
  | pushScanZone
  | pushDump1
  | pushDumpBack
  | pushDump2
  | pushSeekEnd
  | pushFillTarget
  | pushFillLower
  | pushGrowAlignLeft
  | pushGrowAlignRight
  | pushGrowFirst
  | pushGrowRest
  | pushGrowMarkEnd
  | pushGrowRewind
  | popScan
  | popFillBlank
  | popCopy
  | popBackTarget
  | popDistribute
deriving DecidableEq

private instance : Fintype ShiftPhase :=
  Fintype.ofEquiv (Option Bool ⊕ Fin 18)
    { toFun
        | .inl y => .pushInit y
        | .inr i =>
          match i.val with
          | 0 => .pushScanZone
          | 1 => .pushDump1
          | 2 => .pushDumpBack
          | 3 => .pushDump2
          | 4 => .pushSeekEnd
          | 5 => .pushFillTarget
          | 6 => .pushFillLower
          | 7 => .pushGrowAlignLeft
          | 8 => .pushGrowAlignRight
          | 9 => .pushGrowFirst
          | 10 => .pushGrowRest
          | 11 => .pushGrowMarkEnd
          | 12 => .pushGrowRewind
          | 13 => .popScan
          | 14 => .popFillBlank
          | 15 => .popCopy
          | 16 => .popBackTarget
          | _ => .popDistribute
      invFun
        | .pushInit y => .inl y
        | .pushScanZone => .inr 0
        | .pushDump1 => .inr 1
        | .pushDumpBack => .inr 2
        | .pushDump2 => .inr 3
        | .pushSeekEnd => .inr 4
        | .pushFillTarget => .inr 5
        | .pushFillLower => .inr 6
        | .pushGrowAlignLeft => .inr 7
        | .pushGrowAlignRight => .inr 8
        | .pushGrowFirst => .inr 9
        | .pushGrowRest => .inr 10
        | .pushGrowMarkEnd => .inr 11
        | .pushGrowRewind => .inr 12
        | .popScan => .inr 13
        | .popFillBlank => .inr 14
        | .popCopy => .inr 15
        | .popBackTarget => .inr 16
        | .popDistribute => .inr 17
      left_inv := fun x => by
        rcases x with y | i
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Result of one micro-step of the shift machine: tape 0 write/move, tape 1 write/move, and
either the next shift phase (`Sum.inl`) or completion with returned symbol (`Sum.inr`). -/
private structure ShiftStepResult (k : ℕ) where
  write0 : Option (Option (HSWorkSym k))
  move0 : SignType
  write1 : Option (Option (HSWorkSym k))
  move1 : SignType
  next : ShiftPhase ⊕ Option Bool

private def shiftStep {k : ℕ} (j : Fin k) (side : Bool) (ph : ShiftPhase)
    (c0 c1 : Option (HSWorkSym k)) : ShiftStepResult k :=
  let bufVal : Option (Option Bool) :=
    match c1 with
    | some (.inr b) => some b
    | _ => none
  match ph with
  | .pushInit y =>
    ⟨none, 0, some (some (.inr y)), 1, .inl .pushScanZone⟩
  | .pushScanZone =>
    match c0 with
    | none =>
      ⟨none, -1, none, -1, .inl .pushGrowAlignLeft⟩
    | some (.inl cell) =>
      if (cell.tracks j side).slot2.isSome then
        ⟨none, 0, none, 0, .inl .pushDump1⟩
      else
        ⟨none, 0, none, 0, .inl .pushSeekEnd⟩
    | some (.inr _) => ⟨none, 0, none, 0, .inr none⟩
  | .pushDump1 =>
    match c0 with
    | some (.inl cell) =>
      let b := (cell.tracks j side).slot1.getD none
      if cell.isEnd then
        ⟨none, 0, some (some (.inr b)), 1, .inl .pushDumpBack⟩
      else
        ⟨none, 1, some (some (.inr b)), 1, .inl .pushDump1⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .pushDumpBack =>
    match c0 with
    | some (.inl cell) =>
      if cell.isStart then
        ⟨none, 0, none, 0, .inl .pushDump2⟩
      else
        ⟨none, -1, none, 0, .inl .pushDumpBack⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .pushDump2 =>
    match c0 with
    | some (.inl cell) =>
      let b := (cell.tracks j side).slot2.getD none
      let cell' := cell.setTrack j side ⟨none, none⟩
      if cell.isEnd then
        ⟨some (some (.inl cell')), 1, some (some (.inr b)), 1, .inl .pushScanZone⟩
      else
        ⟨some (some (.inl cell')), 1, some (some (.inr b)), 1, .inl .pushDump2⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .pushSeekEnd =>
    match c0 with
    | some (.inl cell) =>
      if cell.isEnd then
        ⟨none, 0, none, -1, .inl .pushFillTarget⟩
      else
        ⟨none, 1, none, 0, .inl .pushSeekEnd⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .pushFillTarget =>
    match c0 with
    | some (.inl cell) =>
      let b := bufVal.getD none
      let sp := cell.tracks j side
      let cell' := cell.setTrack j side ⟨some b, sp.slot1⟩
      if cell.isStart then
        ⟨some (some (.inl cell')), -1, some none, -1, .inl .pushFillLower⟩
      else
        ⟨some (some (.inl cell')), -1, some none, -1, .inl .pushFillTarget⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .pushFillLower =>
    match c0 with
    | none =>
      ⟨none, 1, none, 1, .inr none⟩
    | some (.inl cell) =>
      let b := bufVal.getD none
      let cell' := cell.setTrack j side ⟨some b, none⟩
      ⟨some (some (.inl cell')), -1, some none, -1, .inl .pushFillLower⟩
    | some (.inr _) => ⟨none, 0, none, 0, .inr none⟩
  | .pushGrowAlignLeft =>
    match c0 with
    | none =>
      ⟨none, 1, none, 0, .inl .pushGrowAlignRight⟩
    | some _ =>
      ⟨none, -1, none, -1, .inl .pushGrowAlignLeft⟩
  | .pushGrowAlignRight =>
    match c0 with
    | none =>
      ⟨none, 0, none, 0, .inl .pushGrowFirst⟩
    | some _ =>
      ⟨none, 1, none, 0, .inl .pushGrowAlignRight⟩
  | .pushGrowFirst =>
    let b := bufVal.getD none
    let cell' := TrackCell.fresh true false j side b
    ⟨some (some (.inl cell')), 1, some none, 1, .inl .pushGrowRest⟩
  | .pushGrowRest =>
    match bufVal with
    | some b =>
      let cell' := TrackCell.fresh false false j side b
      ⟨some (some (.inl cell')), 1, some none, 1, .inl .pushGrowRest⟩
    | none =>
      ⟨none, -1, none, -1, .inl .pushGrowMarkEnd⟩
  | .pushGrowMarkEnd =>
    match c0 with
    | some (.inl cell) =>
      let cell' := { cell with isEnd := true }
      ⟨some (some (.inl cell')), -1, none, -1, .inl .pushGrowRewind⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .pushGrowRewind =>
    match c0 with
    | none =>
      ⟨none, 1, none, 1, .inr none⟩
    | some (.inl cell) =>
      match bufVal with
      | none =>
        ⟨none, -1, none, -1, .inl .pushGrowRewind⟩
      | some b =>
        let cell' := cell.setTrack j side ⟨some b, none⟩
        ⟨some (some (.inl cell')), -1, some none, -1, .inl .pushGrowRewind⟩
    | some (.inr _) => ⟨none, 0, none, 0, .inr none⟩
  | .popScan =>
    match c0 with
    | none =>
      ⟨none, -1, none, 0, .inl .popFillBlank⟩
    | some (.inl cell) =>
      if (cell.tracks j side).slot1.isSome then
        ⟨none, 0, none, 0, .inl .popCopy⟩
      else
        ⟨none, 1, none, 0, .inl .popScan⟩
    | some (.inr _) => ⟨none, 0, none, 0, .inr none⟩
  | .popFillBlank =>
    match c0 with
    | none =>
      ⟨none, 1, none, 0, .inr none⟩
    | some (.inl cell) =>
      let cell' := cell.setTrack j side ⟨some none, none⟩
      ⟨some (some (.inl cell')), -1, none, 0, .inl .popFillBlank⟩
    | some (.inr _) => ⟨none, 0, none, 0, .inr none⟩
  | .popCopy =>
    match c0 with
    | some (.inl cell) =>
      let sp := cell.tracks j side
      let b := sp.slot1.getD none
      let cell' := cell.setTrack j side ⟨sp.slot2, none⟩
      if cell.isEnd then
        ⟨some (some (.inl cell')), 0, some (some (.inr b)), 0, .inl .popBackTarget⟩
      else
        ⟨some (some (.inl cell')), 1, some (some (.inr b)), 1, .inl .popCopy⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .popBackTarget =>
    match c0 with
    | some (.inl cell) =>
      if cell.isStart then
        ⟨none, -1, none, 0, .inl .popDistribute⟩
      else
        ⟨none, -1, none, 0, .inl .popBackTarget⟩
    | _ => ⟨none, 0, none, 0, .inr none⟩
  | .popDistribute =>
    let b := bufVal.getD none
    match c0 with
    | none =>
      ⟨none, 1, some none, 0, .inr b⟩
    | some (.inl cell) =>
      let cell' := cell.setTrack j side ⟨some b, none⟩
      ⟨some (some (.inl cell')), -1, some none, -1, .inl .popDistribute⟩
    | some (.inr _) => ⟨none, 0, none, 0, .inr none⟩

/-- Standalone state of the shift micro-machine, used to verify `PUSH` and `POP` independently. -/
private structure ShiftCfg (k : ℕ) where
  phase : ShiftPhase ⊕ Option Bool
  t0 : ℤ → Option (HSWorkSym k)
  t1 : ℤ → Option (HSWorkSym k)
  p0 : ℤ
  p1 : ℤ

private def shiftCfgStep {k : ℕ} (j : Fin k) (side : Bool) (c : ShiftCfg k) : ShiftCfg k :=
  match c.phase with
  | .inr _ => c
  | .inl ph =>
    let res := shiftStep j side ph (c.t0 c.p0) (c.t1 c.p1)
    let t0' := match res.write0 with
      | none => c.t0
      | some v => Function.update c.t0 c.p0 v
    let t1' := match res.write1 with
      | none => c.t1
      | some v => Function.update c.t1 c.p1 v
    ⟨res.next, t0', t1', c.p0 + res.move0, c.p1 + res.move1⟩

private def shiftRun {k : ℕ} (j : Fin k) (side : Bool) (c : ShiftCfg k) (n : ℕ) : ShiftCfg k :=
  (shiftCfgStep j side)^[n] c

private lemma shiftRun_add {k : ℕ} (j : Fin k) (side : Bool) (c : ShiftCfg k) (a b : ℕ) :
    shiftRun j side c (a + b) = shiftRun j side (shiftRun j side c a) b := by
  rw [shiftRun, Nat.add_comm, Function.iterate_add_apply]; rfl

private lemma shiftRun_one {k : ℕ} (j : Fin k) (side : Bool) (c : ShiftCfg k) :
    shiftRun j side c 1 = shiftCfgStep j side c := rfl

/-- Update only track `(j, side)` of `B` with a new zone function `z'`. -/
private def updateTrack {k : ℕ} (B : Fin k → Bool → ℕ → ZoneData) (j : Fin k) (side : Bool)
    (z' : ℕ → ZoneData) : Fin k → Bool → ℕ → ZoneData :=
  fun j' s' => if j' = j ∧ s' = side then z' else B j' s'

private lemma expectedCell_setTrack_updateTrack {k : ℕ} (B : Fin k → Bool → ℕ → ZoneData)
    (j : Fin k) (side : Bool) (z' : ℕ → ZoneData) (m r : ℕ) (sp : SlotPair)
    (hsp : (z' m).slotAt r = sp) :
    (expectedCell B m r).setTrack j side sp =
      expectedCell (updateTrack B j side z') m r := by
  simp only [TrackCell.setTrack, expectedCell, updateTrack]
  congr 1
  funext j' s'
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact hsp.symm
  · rfl

private lemma expectedCell_setTrack {k : ℕ} (B : Fin k → Bool → ℕ → ZoneData)
    (j : Fin k) (side : Bool) (m r : ℕ) (sp : SlotPair) (z' : ZoneData)
    (hsp : z'.slotAt r = sp) :
    (expectedCell B m r).setTrack j side sp =
      expectedCell (updateTrack B j side (Function.update (B j side) m z')) m r :=
  expectedCell_setTrack_updateTrack B j side (Function.update (B j side) m z') m r sp
    (by simp only [Function.update_self, hsp])

private lemma expectedCell_updateTrack_eq {k : ℕ} (B : Fin k → Bool → ℕ → ZoneData)
    (j : Fin k) (side : Bool) (z' : ℕ → ZoneData) {m r : ℕ} (h : z' m = B j side m) :
    expectedCell (updateTrack B j side z') m r = expectedCell B m r := by
  simp only [expectedCell, updateTrack]
  congr 1
  funext j' s'
  split_ifs with hs
  · rcases hs with ⟨rfl, rfl⟩
    rw [h]
  · rfl

private lemma zone_pos_lt_two_pow_sub_one {m r H : ℕ} (hm : m < H) (hr : r < 2 ^ m) :
    2 ^ m - 1 + r < 2 ^ H - 1 := by
  have h2mH : 2 ^ (m + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hm
  have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ] at h2mH
  omega

private lemma zone_lt_of_pos_lt {m r i : ℕ} (hpos : 2 ^ m - 1 + r < 2 ^ i - 1) : m < i := by
  by_contra hge
  have : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma pos_unique_zone {m₁ m₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 2 ^ m₁) (hr₂ : r₂ < 2 ^ m₂)
    (heq : 2 ^ m₁ - 1 + r₁ = 2 ^ m₂ - 1 + r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  have hp1 : 1 ≤ 2 ^ m₁ := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ m₂ := Nat.one_le_two_pow
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hle : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at hle
    omega
  · exact ⟨rfl, by omega⟩
  · have hle : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
    rw [pow_succ] at hle
    omega

private lemma tape0_blank_outside_update {k : ℕ} {H n : ℕ} {t0 : ℤ → Option (HSWorkSym k)}
    (hblank : ∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0 p = none)
    (hn : n < 2 ^ H - 1) (v : Option (HSWorkSym k)) :
    ∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → Function.update t0 (n : ℤ) v p = none := by
  intro p hp
  rw [Function.update_of_ne (by omega)]
  exact hblank p hp

private lemma tape0_cells_update_zone {k : ℕ} {H m r : ℕ} {B B' : Fin k → Bool → ℕ → ZoneData}
    {t0 : ℤ → Option (HSWorkSym k)} {P Q : ℕ → ℕ → Prop}
    [∀ m' r', Decidable (P m' r')] [∀ m' r', Decidable (Q m' r')]
    (hr : r < 2 ^ m)
    (hcells : ∀ m' < H, ∀ r' < 2 ^ m',
      t0 ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
        some (.inl (if P m' r' then expectedCell B' m' r' else expectedCell B m' r')))
    (hQ_at : Q m r)
    (hQ_ne : ∀ m' < H, ∀ r' < 2 ^ m',
      2 ^ m' - 1 + r' ≠ 2 ^ m - 1 + r → ¬ (m' = m ∧ r' = r) → (Q m' r' ↔ P m' r')) :
    ∀ m' < H, ∀ r' < 2 ^ m',
      Function.update t0 ((2 ^ m - 1 + r : ℕ) : ℤ) (some (.inl (expectedCell B' m r)))
          ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
        some (.inl (if Q m' r' then expectedCell B' m' r' else expectedCell B m' r')) := by
  intro m' hm' r' hr'
  rw [Function.update_apply]
  by_cases heq : ((2 ^ m' - 1 + r' : ℕ) : ℤ) = ((2 ^ m - 1 + r : ℕ) : ℤ)
  · obtain ⟨rfl, rfl⟩ := pos_unique_zone hr' hr (Int.ofNat.inj heq)
    simp only [↓reduceIte, hQ_at]
  · rw [ite_eq_right heq, hcells m' hm' r' hr']
    have hpos_ne : 2 ^ m' - 1 + r' ≠ 2 ^ m - 1 + r := fun h => heq (by exact_mod_cast h)
    have hne : ¬ (m' = m ∧ r' = r) := fun ⟨hm_eq, hr_eq⟩ => heq (by subst hm_eq hr_eq; rfl)
    congr 2
    exact if_congr (hQ_ne m' hm' r' hr' hpos_ne hne).symm rfl rfl

private lemma tape0_cells_update_zone_lt {k : ℕ} {H m r : ℕ} {B B' : Fin k → Bool → ℕ → ZoneData}
    {t0 : ℤ → Option (HSWorkSym k)} (hr : r < 2 ^ m)
    (hcells : ∀ m' < H, ∀ r' < 2 ^ m',
      t0 ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
        some (.inl (if m' = m ∧ r' < r then expectedCell B' m' r' else expectedCell B m' r'))) :
    ∀ m' < H, ∀ r' < 2 ^ m',
      Function.update t0 ((2 ^ m - 1 + r : ℕ) : ℤ) (some (.inl (expectedCell B' m r)))
          ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
        some (.inl (if m' = m ∧ r' < r + 1 then expectedCell B' m' r'
          else expectedCell B m' r')) :=
  tape0_cells_update_zone (B := B) (B' := B')
    (P := fun m' r' => m' = m ∧ r' < r) (Q := fun m' r' => m' = m ∧ r' < r + 1)
    hr hcells ⟨rfl, Nat.lt_succ_self r⟩ fun m' _ r' _ _ hne => by
      by_cases hm_eq : m' = m
      · subst hm_eq; simp only [true_and] at hne ⊢; omega
      · simp only [hm_eq, false_and]

private lemma list_drop_take_getD_zone {buf : List (Option Bool)} {m r n : ℕ}
    (hr : r < 2 ^ m) (hpos : n = 2 ^ m - 1 + r) (hn : n < buf.length) :
    ((buf.drop (2 ^ m - 1)).take (2 ^ m)).getD r none = buf[n]'hn := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt hr, List.getElem?_drop, ← hpos, List.getElem?_eq_getElem hn]
  rfl

/-- Tape 0 at arbitrary position `p ∈ [0, 2^H - 2]` is `some (.inl _)`. -/
private lemma exists_zone_of_lt_two_pow_sub_one {H p : ℕ} (hp : p < 2 ^ H - 1) :
    ∃ m < H, ∃ r < 2 ^ m, p = 2 ^ m - 1 + r := by
  induction H with
  | zero => simp at hp
  | succ H ih =>
    have hpow : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    by_cases hlt : p < 2 ^ H - 1
    · obtain ⟨m, hm, r, hr, hEq⟩ := ih hlt
      exact ⟨m, by omega, r, hr, hEq⟩
    · refine ⟨H, Nat.lt_succ_self H, p - (2 ^ H - 1), ?_, by omega⟩
      rw [pow_succ] at hp
      omega

private lemma exists_zone_of_lt_sub_one_le {i H n : ℕ} (hiH : i ≤ H) (hn : n < 2 ^ i - 1) :
    ∃ m < i, m < H ∧ ∃ r < 2 ^ m, n = 2 ^ m - 1 + r := by
  have hn_ltH : n < 2 ^ H - 1 := by
    have : 2 ^ i ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hiH
    omega
  obtain ⟨m, hmH, r, hr, hpos⟩ := exists_zone_of_lt_two_pow_sub_one hn_ltH
  exact ⟨m, zone_lt_of_pos_lt (hpos ▸ hn), hmH, r, hr, hpos⟩

private lemma tape0Rep_isSome {k : ℕ} {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData}
    {t0 : ℤ → Option (HSWorkSym k)} (ht0 : Tape0Rep H B t0) {p : ℕ} (hp : p < 2 ^ H - 1) :
    ∃ c : TrackCell k, t0 (p : ℤ) = some (.inl c) := by
  obtain ⟨m, hm, r, hr, rfl⟩ := exists_zone_of_lt_two_pow_sub_one hp
  exact ⟨expectedCell B m r, ht0.2 m hm r hr⟩

/-! #### Walk lemmas for `PUSH` and `POP` -/

/-- `pushDump1` walks across a full zone `m`, copying `slot1` (`b1`) onto Tape 1. -/
private lemma shiftRun_pushDump1 {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {m : ℕ} (hm : m < H) {b1 b2 : List (Option Bool)}
    (hz : B j side m = .full b1 b2) (hb1 : b1.length = 2 ^ m)
    {L : List (Option Bool)} (_ht1 : Tape1Rep L t1) :
    ∀ (r : ℕ) (_hr : r < 2 ^ m) (t1' : ℤ → Option (HSWorkSym k)),
      Tape1Rep (L ++ b1.take r) t1' →
      ∃ t1'', Tape1Rep (L ++ b1) t1'' ∧
        shiftRun j side ⟨.inl .pushDump1, t0, t1', (2 ^ m - 1 + r : ℕ), (L.length + r : ℕ)⟩
          (2 ^ m - r) =
        ⟨.inl .pushDumpBack, t0, t1'', (2 ^ m - 1 + (2 ^ m - 1) : ℕ), (L.length + 2 ^ m : ℕ)⟩ := by
  intro r hr
  induction hrem : 2 ^ m - r generalizing r with
  | zero => omega
  | succ rem ih =>
    intro t1' ht1'
    have hcell : t0 ((2 ^ m - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B m r)) := ht0.2 m hm r hr
    have hlen_take : (L ++ b1.take r).length = L.length + r := by
      rw [List.length_append, List.length_take, hb1, Nat.min_eq_left hr.le]
    have hslot1 : ((expectedCell B m r).tracks j side).slot1.getD none = b1[r]'(by omega) := by
      simp [expectedCell, hz, ZoneData.slotAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : r < b1.length)]
    have htake_succ : (L ++ b1.take r) ++ [b1[r]'(by omega)] = L ++ b1.take (r + 1) := by
      rw [List.append_assoc, List.take_succ_eq_append_getElem (by omega)]
    have ht1_next : Tape1Rep (L ++ b1.take (r + 1))
        (Function.update t1' ((L.length + r : ℕ) : ℤ) (some (.inr (b1[r]'(by omega))))) := by
      rw [← htake_succ, ← hlen_take]
      exact tape1Rep_update_snoc ht1' _
    rw [show rem + 1 = 1 + rem by omega, shiftRun_add, shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hcell, hslot1]
    by_cases hend : r + 1 = 2 ^ m
    · have hrem0 : rem = 0 := by omega
      subst hrem0
      have hEndT : (expectedCell B m r).isEnd = true := by simp [expectedCell, hend]
      simp only [hEndT, ↓reduceIte, SignType.coe_zero, add_zero, SignType.coe_one,
        shiftRun, Function.iterate_zero_apply]
      refine ⟨Function.update t1' ((L.length + r : ℕ) : ℤ) (some (.inr (b1[r]'(by omega)))), ?_, ?_⟩
      · simpa [hend, ← hb1] using ht1_next
      · congr 1
        · omega
        · have heq : L.length + r + 1 = L.length + 2 ^ m := by omega
          have heqZ : ((L.length + r : ℕ) : ℤ) + 1 = ((L.length + 2 ^ m : ℕ) : ℤ) := by
            exact_mod_cast heq
          exact heqZ
    · have hEndF : (expectedCell B m r).isEnd = false := by simp [expectedCell, hend]
      simp only [hEndF, Bool.false_eq_true, ↓reduceIte, SignType.coe_one]
      have hpos0 : ((2 ^ m - 1 + r : ℕ) : ℤ) + 1 = ((2 ^ m - 1 + (r + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have hpos1 : ((L.length + r : ℕ) : ℤ) + 1 = ((L.length + (r + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hpos0, hpos1]
      exact ih (r + 1) (by omega) (by omega) _ ht1_next

/-- `pushDumpBack` walks left from `2^m - 1 + r` back to `2^m - 1`. -/
private lemma shiftRun_pushDumpBack {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {m : ℕ} (hm : m < H) (p1 : ℤ) :
    ∀ (r : ℕ) (_hr : r < 2 ^ m),
      shiftRun j side ⟨.inl .pushDumpBack, t0, t1, (2 ^ m - 1 + r : ℕ), p1⟩ (r + 1) =
        ⟨.inl .pushDump2, t0, t1, (2 ^ m - 1 : ℕ), p1⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hcell : t0 ((2 ^ m - 1 : ℕ) : ℤ) = some (.inl (expectedCell B m 0)) := by
      simpa using ht0.2 m hm 0 hr
    rw [shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hcell, expectedCell, decide_true,
      ↓reduceIte, SignType.coe_zero, add_zero]
  | succ r ih =>
    intro hr
    have hcell : t0 ((2 ^ m - 1 + (r + 1) : ℕ) : ℤ) =
        some (.inl (expectedCell B m (r + 1))) := ht0.2 m hm (r + 1) hr
    rw [show r + 1 + 1 = 1 + (r + 1) by omega, shiftRun_add, shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hcell, expectedCell, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, decide_false, Bool.false_eq_true, ↓reduceIte, SignType.coe_neg_one,
      SignType.coe_zero, add_zero]
    have hpos : ((2 ^ m - 1 + (r + 1) : ℕ) : ℤ) + -1 = ((2 ^ m - 1 + r : ℕ) : ℤ) := by
      push_cast; ring
    rw [hpos]
    exact ih (by omega)

/-- `pushDump2` walks across zone `m`, copying `slot2` (`b2`) onto Tape 1 and clearing `(j, side)`
in zone `m`. -/
private lemma shiftRun_pushDump2 {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {m : ℕ} (hm : m < H) {b1 b2 : List (Option Bool)}
    (hz : B j side m = .full b1 b2) (hb2 : b2.length = 2 ^ m)
    {L : List (Option Bool)} (ht1 : Tape1Rep L t1) :
    let B' := updateTrack B j side (Function.update (B j side) m .empty)
    ∃ t0' t1', Tape0Rep H B' t0' ∧ Tape1Rep (L ++ b2) t1' ∧
      shiftRun j side ⟨.inl .pushDump2, t0, t1, (2 ^ m - 1 : ℕ), (L.length : ℤ)⟩ (2 ^ m) =
        ⟨.inl .pushScanZone, t0', t1', (2 ^ (m + 1) - 1 : ℕ), (L.length + 2 ^ m : ℕ)⟩ := by
  intro B'
  -- Invariant at offset `r ≤ 2 ^ m`: cells `< r` in zone `m` have been cleared to `.empty`,
  -- cells `≥ r` still match `B`.
  have hloop : ∀ (r : ℕ) (hr : r < 2 ^ m) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if m' = m ∧ r' < r then expectedCell B' m' r' else expectedCell B m' r'))) →
      Tape1Rep (L ++ b2.take r) t1' →
      ∃ t0'' t1'', Tape0Rep H B' t0'' ∧ Tape1Rep (L ++ b2) t1'' ∧
        shiftRun j side ⟨.inl .pushDump2, t0', t1', (2 ^ m - 1 + r : ℕ), (L.length + r : ℕ)⟩
          (2 ^ m - r) =
        ⟨.inl .pushScanZone, t0'', t1'', (2 ^ (m + 1) - 1 : ℕ), (L.length + 2 ^ m : ℕ)⟩ := by
    intro r hr
    induction hrem : 2 ^ m - r generalizing r with
    | zero => omega
    | succ rem ih =>
      intro t0' t1' hblank hcells ht1'
      have hcell : t0' ((2 ^ m - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B m r)) := by
        simpa [lt_self_iff_false] using hcells m hm r hr
      have hlen_take : (L ++ b2.take r).length = L.length + r := by
        rw [List.length_append, List.length_take, hb2, Nat.min_eq_left hr.le]
      have hslot2 : ((expectedCell B m r).tracks j side).slot2.getD none = b2[r]'(by omega) := by
        simp [expectedCell, hz, ZoneData.slotAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : r < b2.length)]
      have hset : (expectedCell B m r).setTrack j side ⟨none, none⟩ = expectedCell B' m r :=
        expectedCell_setTrack B j side m r ⟨none, none⟩ .empty rfl
      have htake_succ : (L ++ b2.take r) ++ [b2[r]'(by omega)] = L ++ b2.take (r + 1) := by
        rw [List.append_assoc, List.take_succ_eq_append_getElem (by omega)]
      have ht1_next : Tape1Rep (L ++ b2.take (r + 1))
          (Function.update t1' ((L.length + r : ℕ) : ℤ) (some (.inr (b2[r]'(by omega))))) := by
        rw [← htake_succ, ← hlen_take]
        exact tape1Rep_update_snoc ht1' _
      let t0_next := Function.update t0' ((2 ^ m - 1 + r : ℕ) : ℤ)
        (some (.inl (expectedCell B' m r)))
      have hblank_next := tape0_blank_outside_update hblank (zone_pos_lt_two_pow_sub_one hm hr)
        (some (.inl (expectedCell B' m r)))
      have hcells_next := tape0_cells_update_zone_lt hr hcells
      rw [show rem + 1 = 1 + rem by omega, shiftRun_add, shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hcell, hslot2, hset]
      have hpos0 : ((2 ^ m - 1 + r : ℕ) : ℤ) + 1 = ((2 ^ m - 1 + (r + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have hpos1 : ((L.length + r : ℕ) : ℤ) + 1 = ((L.length + (r + 1) : ℕ) : ℤ) := by
        push_cast; ring
      by_cases hend : r + 1 = 2 ^ m
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        have hEndTrue : (expectedCell B m r).isEnd = true := by simp [expectedCell, hend]
        simp only [hEndTrue, ↓reduceIte, SignType.coe_one, shiftRun, Function.iterate_zero_apply]
        refine ⟨t0_next,
          Function.update t1' ((L.length + r : ℕ) : ℤ) (some (.inr (b2[r]'(by omega)))),
          ⟨hblank_next, fun m' hm' r' hr' => ?_⟩, ?_, ?_⟩
        · dsimp only [t0_next]
          rw [hcells_next m' hm' r' hr']
          by_cases hm_eq : m' = m
          · subst hm_eq; simp only [true_and, show r' < r + 1 by omega, ↓reduceIte]
          · have hneq := expectedCell_updateTrack_eq B j side
              (Function.update (B j side) m .empty) (r := r') (Function.update_of_ne hm_eq _ _)
            simp only [hm_eq, false_and, ↓reduceIte, B', hneq]
        · simpa [hend, ← hb2] using ht1_next
        · have hc1 := Int.natCast_two_pow_pred m
          have hc2 := Int.natCast_two_pow_pred (m + 1)
          congr 1
          · push_cast; rw [pow_succ]; omega
          · push_cast; omega
      · have hEndFalse : (expectedCell B m r).isEnd = false := by simp [expectedCell, hend]
        simp only [hEndFalse, Bool.false_eq_true, ↓reduceIte, SignType.coe_one]
        rw [hpos0, hpos1]
        exact ih (r + 1) (by omega) (by omega) t0_next _ hblank_next hcells_next ht1_next
  have h0 := hloop 0 (Nat.two_pow_pos m) t0 t1 ht0.1
    (fun m' hm' r' hr' => by simpa using ht0.2 m' hm' r' hr')
    (by simpa using ht1)
  simpa using h0

/-- Scanning zones `0, ..., i - 1` (all full) during `PUSH`. -/
private lemma shiftRun_pushScan_prefix {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) (hws : ∀ m, (B j side m).WellSized m)
    {i : ℕ} (hiH : i ≤ H) (hfull : ∀ m < i, (B j side m).occ = 2)
    (y : Option Bool) (ht1 : Tape1Rep [y] t1) :
    let B_clear := updateTrack B j side (fun m => if m < i then .empty else B j side m)
    ∃ t0' t1' steps,
      steps ≤ 4 * 2 ^ i ∧
      Tape0Rep H B_clear t0' ∧
      Tape1Rep (y :: prefixList (B j side) i) t1' ∧
      shiftRun j side ⟨.inl .pushScanZone, t0, t1, 0, 1⟩ steps =
        ⟨.inl .pushScanZone, t0', t1', (2 ^ i - 1 : ℕ), (2 ^ (i + 1) - 1 : ℕ)⟩ := by
  induction i with
  | zero =>
    refine ⟨t0, t1, 0, by simp, ?_, by simpa [prefixList] using ht1, rfl⟩
    have hBeq : updateTrack B j side (fun m => if m < 0 then .empty else B j side m) = B := by
      funext j' s' m
      simp only [updateTrack, Nat.not_lt_zero, ↓reduceIte]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rfl
    rw [hBeq]; exact ht0
  | succ i ih =>
    obtain ⟨t0₁, t1₁, st₁, hst₁, ht0₁, ht1₁, hrun₁⟩ :=
      ih (by omega) (fun m hm => hfull m (by omega))
    have hi_lt : i < H := hiH
    have hi_full : (B j side i).occ = 2 := hfull i (Nat.lt_succ_self i)
    cases hzi : B j side i with
    | empty => simp [hzi, ZoneData.occ] at hi_full
    | half _ => simp [hzi, ZoneData.occ] at hi_full
    | full b1 b2 =>
      have hws_i := hws i
      rw [hzi] at hws_i
      have hcell : t0₁ ((2 ^ i - 1 : ℕ) : ℤ) =
          some (.inl (expectedCell
            (updateTrack B j side (fun m => if m < i then .empty else B j side m)) i 0)) := by
        simpa using ht0₁.2 i hi_lt 0 (Nat.two_pow_pos i)
      have hslot2_some : ((expectedCell
          (updateTrack B j side (fun m => if m < i then .empty else B j side m)) i 0).tracks
            j side).slot2.isSome = true := by
        simp [expectedCell, updateTrack, hzi, ZoneData.slotAt]
      have hstep_enter :
          shiftRun j side ⟨.inl .pushScanZone, t0₁, t1₁, (2 ^ i - 1 : ℕ), (2 ^ (i + 1) - 1 : ℕ)⟩ 1 =
            ⟨.inl .pushDump1, t0₁, t1₁, (2 ^ i - 1 : ℕ), (2 ^ (i + 1) - 1 : ℕ)⟩ := by
        rw [shiftRun_one]
        simp only [shiftCfgStep, shiftStep, hcell, hslot2_some, ↓reduceIte,
          SignType.coe_zero, add_zero]
      have hLlen : (y :: prefixList (B j side) i).length = 2 ^ (i + 1) - 1 := by
        have hpref_len := length_prefixList_of_full (zones := B j side) (i := i)
          (fun m _ => hws m) (fun m hm => hfull m (by omega))
        have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [List.length_cons, hpref_len, pow_succ]
        omega
      have hz_cur : updateTrack B j side (fun m => if m < i then .empty else B j side m) j side i =
          .full b1 b2 := by
        simp [updateTrack, hzi]
      obtain ⟨t1₂, ht1₂, hdump1⟩ :=
        shiftRun_pushDump1 j side ht0₁ hi_lt hz_cur hws_i.1 ht1₁ 0 (Nat.two_pow_pos i) t1₁
          (by simpa using ht1₁)
      simp only [Nat.add_zero, Nat.sub_zero, hLlen] at hdump1
      have hback := shiftRun_pushDumpBack j side ht0₁ hi_lt (t1 := t1₂)
        (((2 ^ (i + 1) - 1 + 2 ^ i : ℕ) : ℤ)) (2 ^ i - 1) (by
          have : 1 ≤ 2 ^ i := Nat.one_le_two_pow; omega)
      have hL2len : ((y :: prefixList (B j side) i) ++ b1).length = 2 ^ (i + 1) - 1 + 2 ^ i := by
        rw [List.length_append, hLlen, hws_i.1]
      obtain ⟨t0₃, t1₃, ht0₃, ht1₃, hdump2⟩ :=
        shiftRun_pushDump2 j side ht0₁ hi_lt hz_cur hws_i.2 ht1₂
      rw [hL2len] at hdump2
      have hBeq :
          updateTrack (updateTrack B j side (fun m => if m < i then .empty else B j side m))
            j side (Function.update
              (updateTrack B j side (fun m => if m < i then .empty else B j side m) j side)
                i .empty) =
          updateTrack B j side (fun m => if m < i + 1 then .empty else B j side m) := by
        funext j' s' m
        simp only [updateTrack]
        by_cases h1 : j' = j ∧ s' = side
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Function.update_apply]
          by_cases hmi : m = i
          · subst hmi; simp
          · by_cases hlt : m < i
            · simp [hmi, hlt, show m < i + 1 by omega]
            · simp [hmi, hlt, show ¬ m < i + 1 by omega]
        · simp [h1]
      have hL3 : ((y :: prefixList (B j side) i) ++ b1) ++ b2 =
          y :: prefixList (B j side) (i + 1) := by
        rw [prefixList_succ, hzi, ZoneData.toList, List.append_assoc]
        rfl
      have hlen3 : ((2 ^ (i + 1) - 1 + 2 ^ i + 2 ^ i : ℕ) : ℤ) =
          ((2 ^ (i + 1 + 1) - 1 : ℕ) : ℤ) := by
        have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [pow_succ, pow_succ]
        omega
      refine ⟨t0₃, t1₃, st₁ + (1 + (2 ^ i + (2 ^ i - 1 + 1 + 2 ^ i))), ?_,
        hBeq ▸ ht0₃, hL3 ▸ ht1₃, ?_⟩
      · have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [pow_succ]; omega
      · rw [shiftRun_add, hrun₁, shiftRun_add, hstep_enter, shiftRun_add, hdump1,
          shiftRun_add, hback, hdump2, hlen3]

/-- Helper: `pushSeekEnd` walks right from `2^i - 1 + r` to `2^(i+1) - 2` and steps `p1` left 1. -/
private lemma shiftRun_pushSeekEnd {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {i : ℕ} (hiH : i < H) (p1 : ℤ) :
    ∀ (r : ℕ) (_hr : r < 2 ^ i),
      shiftRun j side ⟨.inl .pushSeekEnd, t0, t1, (2 ^ i - 1 + r : ℕ), p1⟩ (2 ^ i - r) =
        ⟨.inl .pushFillTarget, t0, t1, (2 ^ i - 1 + (2 ^ i - 1) : ℕ), p1 - 1⟩ := by
  intro r hr
  induction hrem : 2 ^ i - r generalizing r with
  | zero => omega
  | succ rem ih =>
    have hcell : t0 ((2 ^ i - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B i r)) := ht0.2 i hiH r hr
    rw [show rem + 1 = 1 + rem by omega, shiftRun_add, shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hcell, expectedCell]
    by_cases hend : r + 1 = 2 ^ i
    · have hrem0 : rem = 0 := by omega
      subst hrem0
      simp only [hend, decide_true, ↓reduceIte, SignType.coe_zero, add_zero, SignType.coe_neg_one,
        shiftRun, Function.iterate_zero_apply]
      congr 1; omega
    · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte, SignType.coe_one,
        SignType.coe_zero, add_zero]
      have hpos0 : ((2 ^ i - 1 + r : ℕ) : ℤ) + 1 = ((2 ^ i - 1 + (r + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hpos0]
      exact ih (r + 1) (by omega) (by omega)

/-- Helper: `pushFillTarget` walks left across Zone `i`, updating `slot1 := Tape1[p]` and
`slot2 := old slot1`
and erasing `Tape1[p]`. -/
private lemma shiftRun_pushFillTarget {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {i : ℕ} (hiH : i < H)
    (hocc : (B j side i).occ < 2)
    {buf : List (Option Bool)} (hbuf_len : buf.length = 2 ^ (i + 1) - 1)
    (ht1 : Tape1Rep buf t1) :
    let blk := (buf.drop (2 ^ i - 1)).take (2 ^ i)
    let zi' := match B j side i with
      | .empty => .half blk | .half b1 => .full blk b1 | .full b1 b2 => .full b1 b2
    let B' := updateTrack B j side (Function.update (B j side) i zi')
    ∃ t0' t1', Tape0Rep H B' t0' ∧ Tape1Rep (buf.take (2 ^ i - 1)) t1' ∧
      shiftRun j side
        ⟨.inl .pushFillTarget, t0, t1, (2 ^ (i + 1) - 2 : ℤ), (2 ^ (i + 1) - 2 : ℤ)⟩ (2 ^ i) =
        ⟨.inl .pushFillLower, t0', t1', (2 ^ i - 2 : ℤ), (2 ^ i - 2 : ℤ)⟩ := by
  intro blk zi' B'
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hstep_prep : ∀ (r : ℕ) (hr : r < 2 ^ i) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if m' = i ∧ r < r' then expectedCell B' m' r' else expectedCell B m' r'))) →
      Tape1Rep (buf.take (2 ^ i - 1 + r + 1)) t1' →
      ∃ (v : Option Bool),
        t0' ((2 ^ i - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B i r)) ∧
        t1' ((2 ^ i - 1 + r : ℕ) : ℤ) = some (.inr v) ∧
        (expectedCell B i r).setTrack j side
          ⟨some v, ((expectedCell B i r).tracks j side).slot1⟩ = expectedCell B' i r ∧
        Tape1Rep (buf.take (2 ^ i - 1 + r))
          (Function.update t1' ((2 ^ i - 1 + r : ℕ) : ℤ) none) := by
    intro r hr t0' t1' hcells ht1'
    have hlt_buf : 2 ^ i - 1 + r < buf.length := by rw [hbuf_len, pow_succ]; omega
    have hcell : t0' ((2 ^ i - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B i r)) := by
      simpa only [lt_self_iff_false, and_false, ↓reduceIte] using hcells i hiH r hr
    refine ⟨buf[2 ^ i - 1 + r]'hlt_buf, hcell,
      tape1Rep_take_get ht1' (by omega) hlt_buf, ?_, tape1Rep_erase_take hlt_buf ht1'⟩
    have hblkr : blk.getD r none = buf[2 ^ i - 1 + r]'hlt_buf :=
      list_drop_take_getD_zone hr rfl hlt_buf
    refine expectedCell_setTrack B j side i r _ zi' ?_
    dsimp only [zi']
    cases hz : B j side i with
    | empty => simp only [expectedCell, ZoneData.slotAt, hz, hblkr]
    | half b1 => simp only [expectedCell, ZoneData.slotAt, hz, hblkr]
    | full b1 b2 => simp [hz, ZoneData.occ] at hocc
  have hloop : ∀ (r : ℕ) (hr : r < 2 ^ i) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if m' = i ∧ r < r' then expectedCell B' m' r' else expectedCell B m' r'))) →
      Tape1Rep (buf.take (2 ^ i - 1 + r + 1)) t1' →
      ∃ t0'' t1'', Tape0Rep H B' t0'' ∧ Tape1Rep (buf.take (2 ^ i - 1)) t1'' ∧
        shiftRun j side ⟨.inl .pushFillTarget, t0', t1', (2 ^ i - 1 + r : ℕ), (2 ^ i - 1 + r : ℕ)⟩
          (r + 1) =
        ⟨.inl .pushFillLower, t0'', t1'', (2 ^ i - 2 : ℤ), (2 ^ i - 2 : ℤ)⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr t0' t1' hblank hcells ht1'
      obtain ⟨v, hcell, ht1_val, hset, ht1_next⟩ := hstep_prep 0 hr t0' t1' hcells ht1'
      simp only [Nat.add_zero] at hcell ht1_val ht1_next
      let t0_next := Function.update t0' ((2 ^ i - 1 : ℕ) : ℤ) (some (.inl (expectedCell B' i 0)))
      have hblank_next := tape0_blank_outside_update hblank
        (by simpa only [Nat.add_zero] using zone_pos_lt_two_pow_sub_one hiH hr)
        (some (.inl (expectedCell B' i 0)))
      have hcells_next := tape0_cells_update_zone (B := B) (B' := B')
        (P := fun m' r' => m' = i ∧ 0 < r') (Q := fun m' _ => m' = i)
        hr hcells rfl fun m' _ r' _ _ hne => by
          by_cases hm_eq : m' = i
          · subst hm_eq; simp only [true_and, true_iff] at hne ⊢; omega
          · simp only [hm_eq, false_and]
      have hrep_next : Tape0Rep H B' t0_next := by
        refine ⟨hblank_next, fun m' hm' r' hr' => ?_⟩
        have hc := hcells_next m' hm' r' hr'
        simp only [Nat.add_zero] at hc
        dsimp only [t0_next]
        rw [hc]
        by_cases hm_eq : m' = i
        · simp only [hm_eq, ↓reduceIte]
        · have hneq := expectedCell_updateTrack_eq B j side
            (Function.update (B j side) i zi') (r := r') (Function.update_of_ne hm_eq _ _)
          simp only [hm_eq, ↓reduceIte, B', hneq]
      rw [shiftRun_one]
      have hstart : (expectedCell B i 0).isStart = true := by simp only [expectedCell, decide_true]
      simp only [shiftCfgStep, shiftStep, Nat.add_zero, hcell, ht1_val, Option.getD_some, hstart,
        ↓reduceIte, hset, SignType.coe_neg_one]
      refine ⟨t0_next, _, hrep_next, ht1_next, ?_⟩
      have hc := Int.natCast_two_pow_pred i
      congr 1 <;> omega
    | succ r ih =>
      intro hr t0' t1' hblank hcells ht1'
      obtain ⟨v, hcell, ht1_val, hset, ht1_next⟩ := hstep_prep (r + 1) hr t0' t1' hcells ht1'
      let t0_next := Function.update t0' ((2 ^ i - 1 + (r + 1) : ℕ) : ℤ)
        (some (.inl (expectedCell B' i (r + 1))))
      have hblank_next := tape0_blank_outside_update hblank (zone_pos_lt_two_pow_sub_one hiH hr)
        (some (.inl (expectedCell B' i (r + 1))))
      have hcells_next := tape0_cells_update_zone (B := B) (B' := B')
        (P := fun m' r' => m' = i ∧ r + 1 < r') (Q := fun m' r' => m' = i ∧ r < r')
        hr hcells ⟨rfl, Nat.lt_succ_self r⟩ fun m' _ r' _ _ hne => by
          by_cases hm_eq : m' = i
          · subst hm_eq; simp only [true_and]; omega
          · simp only [hm_eq, false_and]
      rw [show r + 1 + 1 = 1 + (r + 1) by omega, shiftRun_add, shiftRun_one]
      have hstart : (expectedCell B i (r + 1)).isStart = false := by
        simp only [expectedCell, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
      simp only [shiftCfgStep, shiftStep, hcell, ht1_val, Option.getD_some, hstart,
        Bool.false_eq_true, ↓reduceIte, hset, SignType.coe_neg_one]
      have hpos : ((2 ^ i - 1 + (r + 1) : ℕ) : ℤ) + -1 = ((2 ^ i - 1 + r : ℕ) : ℤ) := by
        push_cast; ring
      rw [hpos]
      exact ih (by omega) t0_next _ hblank_next hcells_next
        (by simpa only [Nat.add_assoc] using ht1_next)
  have h0 := hloop (2 ^ i - 1) (by omega) t0 t1 ht0.1
    (fun m' hm' r' hr' => by
      have : ¬ (m' = i ∧ 2 ^ i - 1 < r') := fun ⟨h1, h2⟩ => by subst h1; omega
      simpa [this] using ht0.2 m' hm' r' hr')
    (by
      have heq : 2 ^ i - 1 + (2 ^ i - 1) + 1 = buf.length := by rw [hbuf_len, pow_succ]; omega
      simpa [heq] using ht1)
  have hpos_eq : ((2 ^ i - 1 + (2 ^ i - 1) : ℕ) : ℤ) = (2 ^ (i + 1) - 2 : ℤ) := by
    have h1 := Int.natCast_two_pow_pred i
    push_cast
    rw [pow_succ]; omega
  have hsteps : 2 ^ i - 1 + 1 = 2 ^ i := by omega
  rw [hpos_eq, hsteps] at h0
  exact h0

/-- Helper: `pushFillLower` fills zones `0 .. i - 1` from `buf.take (2^i - 1)`, erasing Tape 1,
and ends at `(0, 0)`. Works uniformly for `i = 0` as well (`p0 = p1 = -1`). -/
private lemma shiftRun_pushFillLower {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {i : ℕ} (hiH : i ≤ H)
    {buf : List (Option Bool)} (hbuf_len : 2 ^ i - 1 ≤ buf.length)
    (ht1 : Tape1Rep (buf.take (2 ^ i - 1)) t1) :
    let B' := updateTrack B j side (fun m =>
      if m < i then .half ((buf.drop (2 ^ m - 1)).take (2 ^ m)) else B j side m)
    ∃ t0' t1', Tape0Rep H B' t0' ∧ Tape1Rep [] t1' ∧
      shiftRun j side ⟨.inl .pushFillLower, t0, t1, (2 ^ i - 2 : ℤ), (2 ^ i - 2 : ℤ)⟩ (2 ^ i) =
        ⟨.inr none, t0', t1', 0, 0⟩ := by
  intro B'
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  -- Induct on remaining count `n` from `0` to `2 ^ i - 1`: when `n` cells `[0 .. n - 1]` remain
  -- on Tape 1 and heads are at `(n - 1 : ℤ)`, `n + 1` steps finish at `(0, 0)`.
  have hloop : ∀ (n : ℕ) (hn : n ≤ 2 ^ i - 1) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if n ≤ 2 ^ m' - 1 + r' then expectedCell B' m' r'
            else expectedCell B m' r'))) →
      Tape1Rep (buf.take n) t1' →
      ∃ t0'' t1'', Tape0Rep H B' t0'' ∧ Tape1Rep [] t1'' ∧
        shiftRun j side ⟨.inl .pushFillLower, t0', t1', (n : ℤ) - 1, (n : ℤ) - 1⟩ (n + 1) =
          ⟨.inr none, t0'', t1'', 0, 0⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ t0' t1' hblank hcells ht1'
      have hneg : t0' (-1) = none := hblank (-1) (Or.inl (by omega))
      rw [shiftRun_one]
      simp only [Nat.cast_zero, zero_sub, shiftCfgStep, shiftStep, hneg, SignType.coe_one,
        neg_add_cancel]
      refine ⟨t0', t1', ⟨hblank, fun m' hm' r' hr' => ?_⟩, by simpa using ht1', rfl⟩
      simpa using hcells m' hm' r' hr'
    | succ n ih =>
      intro hn t0' t1' hblank hcells ht1'
      obtain ⟨m, hmi, hmH, r, hr, hpos_eq⟩ :=
        exists_zone_of_lt_sub_one_le hiH (by omega : n < 2 ^ i - 1)
      have hn_ltH : n < 2 ^ H - 1 := hpos_eq ▸ zone_pos_lt_two_pow_sub_one hmH hr
      have hcell : t0' (n : ℤ) = some (.inl (expectedCell B m r)) := by
        have hc := hcells m hmH r hr
        rw [← hpos_eq] at hc
        simpa only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] using hc
      have hn_buf : n < buf.length := by omega
      have ht1_val : t1' (n : ℤ) = some (.inr (buf[n]'hn_buf)) :=
        tape1Rep_take_get ht1' (Nat.lt_succ_self n) hn_buf
      have hset : (expectedCell B m r).setTrack j side ⟨some (buf[n]'hn_buf), none⟩ =
          expectedCell B' m r :=
        expectedCell_setTrack_updateTrack B j side _ m r _
          (by simp only [hmi, ↓reduceIte, ZoneData.slotAt,
            list_drop_take_getD_zone hr hpos_eq hn_buf])
      have ht1_next : Tape1Rep (buf.take n) (Function.update t1' (n : ℤ) none) :=
        tape1Rep_erase_take hn_buf ht1'
      let t0_next := Function.update t0' (n : ℤ) (some (.inl (expectedCell B' m r)))
      have hblank_next := tape0_blank_outside_update hblank hn_ltH
        (some (.inl (expectedCell B' m r)))
      have hcells_next : ∀ m' < H, ∀ r' < 2 ^ m',
          t0_next ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
            some (.inl (if n ≤ 2 ^ m' - 1 + r' then expectedCell B' m' r'
              else expectedCell B m' r')) := by
        simpa only [t0_next, ← hpos_eq] using tape0_cells_update_zone (B := B) (B' := B')
          (P := fun m' r' => n + 1 ≤ 2 ^ m' - 1 + r') (Q := fun m' r' => n ≤ 2 ^ m' - 1 + r')
          hr hcells (by omega) fun _ _ _ _ hpos _ => by omega
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, shiftRun_add, shiftRun_one]
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [hsub]
      simp only [shiftCfgStep, shiftStep, hcell, ht1_val, Option.getD_some, hset,
        SignType.coe_neg_one]
      have hsub2 : (n : ℤ) + -1 = (n : ℤ) - 1 := by ring
      rw [hsub2]
      exact ih (by omega) t0_next _ hblank_next hcells_next ht1_next
  have h0 := hloop (2 ^ i - 1) le_rfl t0 t1 ht0.1
    (fun m' hm' r' hr' => by
      by_cases hge : 2 ^ i - 1 ≤ 2 ^ m' - 1 + r'
      · have hm_ge : ¬ m' < i := fun hlt =>
          absurd (zone_pos_lt_two_pow_sub_one hlt hr') (by omega)
        have heq_cell := expectedCell_updateTrack_eq B j side
          (fun m => if m < i then .half ((buf.drop (2 ^ m - 1)).take (2 ^ m)) else B j side m)
          (r := r') (ite_eq_right hm_ge)
        simpa only [hge, ↓reduceIte, B', heq_cell] using ht0.2 m' hm' r' hr'
      · simpa only [hge, ↓reduceIte] using ht0.2 m' hm' r' hr')
    ht1
  have hpos_eq : ((2 ^ i - 1 : ℕ) : ℤ) - 1 = (2 ^ i - 2 : ℤ) := by
    rw [Int.natCast_two_pow_pred]; ring
  have hsteps : 2 ^ i - 1 + 1 = 2 ^ i := by omega
  rw [hpos_eq, hsteps] at h0
  exact h0

/-- Growth branch of `PUSH` when `pushLevel = H` (Tape 0 hit blank at `2^H - 1`). -/
private lemma shiftRun_pushGrow {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) (habove : ∀ j' s' m, H ≤ m → B j' s' m = blankZone m)
    {buf : List (Option Bool)} (hbuf_len : buf.length = 2 ^ (H + 1) - 1)
    (ht1 : Tape1Rep buf t1) :
    let B' := updateTrack B j side (fun m =>
      if m < H then .half ((buf.drop (2 ^ m - 1)).take (2 ^ m))
      else if m = H then .half ((buf.drop (2 ^ H - 1)).take (2 ^ H))
      else B j side m)
    ∃ t0' t1' steps,
      steps ≤ 6 * 2 ^ H + 6 ∧
      Tape0Rep (H + 1) B' t0' ∧
      Tape1Rep [] t1' ∧
      shiftRun j side
        ⟨.inl .pushGrowAlignLeft, t0, t1, (2 ^ H - 2 : ℤ), (2 ^ (H + 1) - 2 : ℤ)⟩ steps =
        ⟨.inr none, t0', t1', 0, 0⟩ := by
  intro B'
  have hp : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  -- 1. Align left: `2 ^ H` steps from `(2^H - 2, 2^(H+1) - 2)` to `(0, 2^H - 1)`
  -- in `pushGrowAlignRight`.
  have halignL : ∀ (n : ℕ) (hn : n ≤ 2 ^ H - 1),
      shiftRun j side
        ⟨.inl .pushGrowAlignLeft, t0, t1, (n : ℤ) - 1, (n + 2 ^ H : ℤ) - 1⟩ (n + 1) =
        ⟨.inl .pushGrowAlignRight, t0, t1, 0, (2 ^ H - 1 : ℕ)⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      have hneg : t0 (-1) = none := ht0.1 (-1) (Or.inl (by omega))
      rw [shiftRun_one]
      simp only [Nat.cast_zero, zero_sub, zero_add, shiftCfgStep, shiftStep, hneg,
        SignType.coe_one, SignType.coe_zero, neg_add_cancel, add_zero]
      congr 1
      exact (Int.natCast_two_pow_pred H).symm
    | succ n ih =>
      intro hn
      obtain ⟨c, hc⟩ := tape0Rep_isSome ht0 (p := n) (by omega)
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, shiftRun_add, shiftRun_one]
      have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [h1]
      simp only [shiftCfgStep, shiftStep, hc, SignType.coe_neg_one]
      have h2 : (n : ℤ) + -1 = (n : ℤ) - 1 := by ring
      have h3 : ((n + 1 : ℕ) + (2 ^ H : ℤ) - 1) + -1 = (n + (2 ^ H : ℤ) - 1) := by push_cast; ring
      rw [h2, h3]
      exact ih (by omega)
  have halignL0 := halignL (2 ^ H - 1) le_rfl
  have hp0_l : ((2 ^ H - 1 : ℕ) : ℤ) - 1 = (2 ^ H - 2 : ℤ) := by
    rw [Int.natCast_two_pow_pred]; ring
  have hp1_l : ((2 ^ H - 1 : ℕ) : ℤ) + (2 ^ H : ℤ) - 1 = (2 ^ (H + 1) - 2 : ℤ) := by
    rw [Int.natCast_two_pow_pred, pow_succ]; ring
  rw [hp0_l, hp1_l] at halignL0
  -- 2. Align right: `2 ^ H` steps from `(0, 2^H - 1)` to `(2^H - 1, 2^H - 1)` in `pushGrowFirst`.
  have halignR : ∀ (r : ℕ) (hr : r ≤ 2 ^ H - 1),
      shiftRun j side
        ⟨.inl .pushGrowAlignRight, t0, t1, (r : ℤ), (2 ^ H - 1 : ℕ)⟩ (2 ^ H - r) =
        ⟨.inl .pushGrowFirst, t0, t1, (2 ^ H - 1 : ℕ), (2 ^ H - 1 : ℕ)⟩ := by
    intro r hr
    induction hrem : 2 ^ H - r generalizing r with
    | zero => omega
    | succ rem ih =>
      rw [show rem + 1 = 1 + rem by omega, shiftRun_add, shiftRun_one]
      by_cases hlt : r < 2 ^ H - 1
      · obtain ⟨c, hc⟩ := tape0Rep_isSome ht0 hlt
        simp only [shiftCfgStep, shiftStep, hc, SignType.coe_one, SignType.coe_zero, add_zero]
        have hcast : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        exact ih (r + 1) (by omega) (by omega)
      · have hr_eq : r = 2 ^ H - 1 := by omega
        have hrem0 : rem = 0 := by omega
        subst hr_eq hrem0
        have hnone : t0 ((2 ^ H - 1 : ℕ) : ℤ) = none := ht0.1 _ (Or.inr le_rfl)
        simp only [shiftCfgStep, shiftStep, hnone, SignType.coe_zero, add_zero, shiftRun,
          Function.iterate_zero_apply]
  have halignR0 := halignR 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, Nat.sub_zero] at halignR0
  -- Helper: expected cell in newly grown zone H with `isEnd := false`
  let growCell (r : ℕ) (b : Option Bool) : TrackCell k :=
    TrackCell.fresh (decide (r = 0)) false j side b
  have hgrow_eq : ∀ (r : ℕ) (hr : r < 2 ^ H),
      { growCell r (buf[2 ^ H - 1 + r]'(by rw [hbuf_len, pow_succ]; omega)) with
        isEnd := decide (r + 1 = 2 ^ H) } = expectedCell B' H r := by
    intro r hr
    have hlt_buf : 2 ^ H - 1 + r < buf.length := by rw [hbuf_len, pow_succ]; omega
    simp only [growCell, TrackCell.fresh, expectedCell]
    congr 1
    funext j' s'
    by_cases hs : j' = j ∧ s' = side
    · rcases hs with ⟨rfl, rfl⟩
      have hdrop :
          ((buf.drop (2 ^ H - 1)).take (2 ^ H)).getD r none = buf[2 ^ H - 1 + r]'hlt_buf := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_take_of_lt hr, List.getElem?_drop, List.getElem?_eq_getElem hlt_buf]
        rfl
      simp only [B', updateTrack, and_self, ↓reduceIte, lt_self_iff_false, ZoneData.slotAt, hdrop]
    · simp only [B', updateTrack, hs, ↓reduceIte, habove j' s' H le_rfl, blankZone, ZoneData.slotAt,
        List.getD_eq_getElem?_getD, List.getElem?_replicate, hr, Option.getD_some]
  -- 3. Grow First + Grow Rest: fills `[2^H - 1 .. 2^(H+1) - 2]` with `isEnd := false` and erases
  -- Tape 1 on `[2^H - 1 .. 2^(H+1) - 2]`, ending at `(2^(H+1) - 2, 2^(H+1) - 2)`
  -- in `pushGrowMarkEnd`.
  have hlt0 : 2 ^ H - 1 < buf.length := by rw [hbuf_len, pow_succ]; omega
  let t0_1 := Function.update t0 ((2 ^ H - 1 : ℕ) : ℤ)
    (some (.inl (growCell 0 (buf[2 ^ H - 1]'hlt0))))
  let t1_1 := Function.update t1 ((2 ^ H - 1 : ℕ) : ℤ) none
  have ht1_0 : t1 ((2 ^ H - 1 : ℕ) : ℤ) = some (.inr (buf[2 ^ H - 1]'hlt0)) :=
    tape1Rep_get ht1 hlt0
  have hfirst_step :
      shiftRun j side ⟨.inl .pushGrowFirst, t0, t1, (2 ^ H - 1 : ℕ), (2 ^ H - 1 : ℕ)⟩ 1 =
        ⟨.inl .pushGrowRest, t0_1, t1_1, (2 ^ H : ℕ), (2 ^ H : ℕ)⟩ := by
    rw [shiftRun_one]
    simp only [shiftCfgStep, shiftStep, ht1_0, Option.getD_some, SignType.coe_one]
    have hcast : ((2 ^ H - 1 : ℕ) : ℤ) + 1 = ((2 ^ H : ℕ) : ℤ) := by
      rw [Int.natCast_two_pow_pred]; simp
    rw [hcast]
    rfl
  -- Loop `pushGrowRest` for `r = 1 .. 2^H` (`2^H` steps total: `2^H - 1` writes + 1 blank stop).
  have hrest_loop : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ H)
      (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ ((2 ^ H - 1 + r : ℕ) : ℤ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) = some (.inl (expectedCell B m' r'))) →
      (∀ (r' : ℕ) (hr' : r' < r), t0' ((2 ^ H - 1 + r' : ℕ) : ℤ) =
        some (.inl (growCell r' (buf[2 ^ H - 1 + r']'(by
          have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; rw [hbuf_len, pow_succ]; omega))))) →
      (∀ p : ℤ, t1' p =
        if h : (0 ≤ p ∧ p.toNat < 2 ^ H - 1) ∨
            ((2 ^ H - 1 + r : ℕ) ≤ p ∧ p.toNat < buf.length) then
          some (.inr (buf[p.toNat]'(by
            have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; rw [hbuf_len, pow_succ] at *; omega)))
        else none) →
      ∃ t0'' t1'',
        (∀ p : ℤ, p < 0 ∨ ((2 ^ (H + 1) - 1 : ℕ) : ℤ) ≤ p → t0'' p = none) ∧
        (∀ m' < H, ∀ r' < 2 ^ m',
          t0'' ((2 ^ m' - 1 + r' : ℕ) : ℤ) = some (.inl (expectedCell B m' r'))) ∧
        (∀ (r' : ℕ) (hr' : r' < 2 ^ H), t0'' ((2 ^ H - 1 + r' : ℕ) : ℤ) =
          some (.inl (growCell r' (buf[2 ^ H - 1 + r']'(by
            have : 1 ≤ 2 ^ H := Nat.one_le_two_pow; rw [hbuf_len, pow_succ]; omega))))) ∧
        Tape1Rep (buf.take (2 ^ H - 1)) t1'' ∧
        shiftRun j side
          ⟨.inl .pushGrowRest, t0', t1', (2 ^ H - 1 + r : ℕ), (2 ^ H - 1 + r : ℕ)⟩
          (2 ^ H - r + 1) =
        ⟨.inl .pushGrowMarkEnd, t0'', t1'', (2 ^ (H + 1) - 2 : ℤ), (2 ^ (H + 1) - 2 : ℤ)⟩ := by
    intro r hr1 hr
    induction hrem : 2 ^ H - r generalizing r with
    | zero =>
      intro t0' t1' hblank hlow hhigh ht1'
      have hr_eq : r = 2 ^ H := by omega
      subst hr_eq
      have hpos_end : 2 ^ H - 1 + 2 ^ H = 2 ^ (H + 1) - 1 := by rw [pow_succ]; omega
      have ht1_none : t1' ((2 ^ H - 1 + 2 ^ H : ℕ) : ℤ) = none := by
        rw [ht1', dite_eq_right]
        intro h; rw [hbuf_len, pow_succ] at h; omega
      rw [Nat.zero_add, shiftRun_one]
      simp only [shiftCfgStep, shiftStep, ht1_none, SignType.coe_neg_one]
      refine ⟨t0', t1', by simpa [hpos_end] using hblank, hlow, hhigh, ?_, ?_⟩
      · intro p
        rw [ht1' p]
        by_cases h1 : 0 ≤ p ∧ p.toNat < (buf.take (2 ^ H - 1)).length
        · have hlt : p.toNat < 2 ^ H - 1 := by
            rw [List.length_take] at h1; omega
          rw [dite_eq_left (Or.inl ⟨h1.1, hlt⟩), dite_eq_left h1]
          simp
        · rw [dite_eq_right, dite_eq_right h1]
          intro h
          rw [List.length_take, hbuf_len, pow_succ] at h1
          rw [hbuf_len, pow_succ] at h
          omega
      · have hc := Int.natCast_two_pow_pred (H + 1)
        rw [hpos_end, hc]
        congr 1 <;> ring
    | succ rem ih =>
      intro t0' t1' hblank hlow hhigh ht1'
      have hr_lt : r < 2 ^ H := by omega
      have hlt_buf : 2 ^ H - 1 + r < buf.length := by rw [hbuf_len, pow_succ]; omega
      have ht1_val : t1' ((2 ^ H - 1 + r : ℕ) : ℤ) =
          some (.inr (buf[2 ^ H - 1 + r]'hlt_buf)) := by
        have hcond : (0 ≤ ((2 ^ H - 1 + r : ℕ) : ℤ) ∧
              ((2 ^ H - 1 + r : ℕ) : ℤ).toNat < 2 ^ H - 1) ∨
            (((2 ^ H - 1 + r : ℕ) : ℤ) ≤ ((2 ^ H - 1 + r : ℕ) : ℤ) ∧
              ((2 ^ H - 1 + r : ℕ) : ℤ).toNat < buf.length) :=
          Or.inr ⟨le_rfl, by rw [Int.toNat_natCast]; exact hlt_buf⟩
        rw [ht1', dite_eq_left hcond]
        simp only [Int.toNat_natCast]
      rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, shiftRun_add, shiftRun_one]
      simp only [shiftCfgStep, shiftStep, ht1_val, SignType.coe_one]
      have hpos : ((2 ^ H - 1 + r : ℕ) : ℤ) + 1 = ((2 ^ H - 1 + (r + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hpos]
      have hcell_eq : TrackCell.fresh false false j side (buf[2 ^ H - 1 + r]'hlt_buf) =
          growCell r (buf[2 ^ H - 1 + r]'hlt_buf) := by
        simp [growCell, show r ≠ 0 by omega]
      rw [hcell_eq]
      refine ih (r + 1) (by omega) (by omega) (by omega) _ _ ?_ ?_ ?_ ?_
      · intro p hp0
        rw [Function.update_of_ne (by omega)]
        exact hblank p (by omega)
      · intro m' hm' r' hr'
        have hlt_low := zone_pos_lt_two_pow_sub_one hm' hr'
        rw [Function.update_of_ne (by omega)]
        exact hlow m' hm' r' hr'
      · intro r' hr'
        rw [Function.update_apply]
        by_cases hrr : r' = r
        · subst hrr; simp
        · rw [ite_eq_right (by omega)]
          exact hhigh r' (by omega)
      · intro p
        rw [Function.update_apply]
        by_cases hp0 : p = ((2 ^ H - 1 + r : ℕ) : ℤ)
        · subst hp0; rw [ite_eq_left rfl, dite_eq_right]; omega
        · rw [ite_eq_right hp0, ht1' p]
          by_cases h1 : (0 ≤ p ∧ p.toNat < 2 ^ H - 1) ∨
              ((2 ^ H - 1 + (r + 1) : ℕ) ≤ p ∧ p.toNat < buf.length)
          · rw [dite_eq_left (by omega), dite_eq_left h1]
          · rw [dite_eq_right (by omega), dite_eq_right h1]
  obtain ⟨t0_2, t1_2, hblank_2, hlow_2, hhigh_2, ht1_2, hrest_run⟩ :=
    hrest_loop 1 le_rfl hp t0_1 t1_1
      (fun p hp0 => by
        dsimp only [t0_1]
        rw [Function.update_of_ne (by omega)]
        exact ht0.1 p (by omega))
      (fun m' hm' r' hr' => by
        have hlt_low := zone_pos_lt_two_pow_sub_one hm' hr'
        dsimp only [t0_1]
        rw [Function.update_of_ne (by omega)]
        exact ht0.2 m' hm' r' hr')
      (fun r' hr' => by
        have hr0 : r' = 0 := by omega
        subst hr0; simp [t0_1])
      (fun p => by
        dsimp only [t1_1]
        rw [Function.update_apply]
        by_cases hp0 : p = ((2 ^ H - 1 : ℕ) : ℤ)
        · subst hp0; rw [ite_eq_left rfl, dite_eq_right]; omega
        · rw [ite_eq_right hp0, ht1 p]
          by_cases h1 : 0 ≤ p ∧ p.toNat < buf.length
          · rw [dite_eq_left h1, dite_eq_left (by omega)]
          · rw [dite_eq_right h1, dite_eq_right (by omega)])
  have h1_pos : (2 ^ H - 1 + 1 : ℕ) = 2 ^ H := by omega
  rw [h1_pos] at hrest_run
  -- 4. Mark end at `2^(H+1) - 2`: `1` step, updating Zone H to `expectedCell B' H _`.
  have hlast_pos : ((2 ^ H - 1 + (2 ^ H - 1) : ℕ) : ℤ) = (2 ^ (H + 1) - 2 : ℤ) := by
    have hc := Int.natCast_two_pow_pred H
    push_cast; rw [pow_succ]; omega
  have hlast_cell : t0_2 (2 ^ (H + 1) - 2 : ℤ) =
      some (.inl (growCell (2 ^ H - 1)
        (buf[2 ^ H - 1 + (2 ^ H - 1)]'(by rw [hbuf_len, pow_succ]; omega)))) := by
    rw [← hlast_pos]; exact hhigh_2 (2 ^ H - 1) (by omega)
  let t0_3 := Function.update t0_2 (2 ^ (H + 1) - 2 : ℤ)
    (some (.inl (expectedCell B' H (2 ^ H - 1))))
  have hmark_cell :
      { growCell (2 ^ H - 1) (buf[2 ^ H - 1 + (2 ^ H - 1)]'(by rw [hbuf_len, pow_succ]; omega)) with
        isEnd := true } = expectedCell B' H (2 ^ H - 1) := by
    simpa [show 2 ^ H - 1 + 1 = 2 ^ H by omega] using hgrow_eq (2 ^ H - 1) (by omega)
  have hmark_step :
      shiftRun j side
        ⟨.inl .pushGrowMarkEnd, t0_2, t1_2, (2 ^ (H + 1) - 2 : ℤ), (2 ^ (H + 1) - 2 : ℤ)⟩ 1 =
        ⟨.inl .pushGrowRewind, t0_3, t1_2, (2 ^ (H + 1) - 3 : ℤ), (2 ^ (H + 1) - 3 : ℤ)⟩ := by
    rw [shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hlast_cell, hmark_cell, SignType.coe_neg_one]
    congr 1 <;> ring
  have ht0_3_high : ∀ r' < 2 ^ H, t0_3 ((2 ^ H - 1 + r' : ℕ) : ℤ) =
      some (.inl (expectedCell B' H r')) := by
    intro r' hr'
    dsimp only [t0_3]
    rw [Function.update_apply]
    by_cases hlast : r' = 2 ^ H - 1
    · subst hlast; rw [ite_eq_left hlast_pos]
    · rw [ite_eq_right (by rw [← hlast_pos]; omega), hhigh_2 r' hr']
      congr 2
      have hge := hgrow_eq r' hr'
      have hne : r' + 1 ≠ 2 ^ H := by omega
      simp only [hne, decide_false] at hge
      exact hge
  have ht0_3_low : ∀ m' < H, ∀ r' < 2 ^ m',
      t0_3 ((2 ^ m' - 1 + r' : ℕ) : ℤ) = some (.inl (expectedCell B m' r')) := by
    intro m' hm' r' hr'
    have hlt_low := zone_pos_lt_two_pow_sub_one hm' hr'
    dsimp only [t0_3]
    rw [Function.update_of_ne (by rw [← hlast_pos]; omega)]
    exact hlow_2 m' hm' r' hr'
  have ht0_3_blank : ∀ p : ℤ, p < 0 ∨ ((2 ^ (H + 1) - 1 : ℕ) : ℤ) ≤ p → t0_3 p = none := by
    intro p hp0
    dsimp only [t0_3]
    have hc := Int.natCast_two_pow_pred (H + 1)
    rw [Function.update_of_ne (by omega)]
    exact hblank_2 p hp0
  -- 5. Rewind from `2^(H+1) - 3` to `-1` (`2^(H+1) - 1` steps): skips `[2^H - 1 .. 2^(H+1) - 3]`
  -- where `t1 = none`, and fills `[0 .. 2^H - 2]` from `t1`.
  have hrew : ∀ (n : ℕ) (hn : n ≤ 2 ^ (H + 1) - 2) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ ((2 ^ (H + 1) - 1 : ℕ) : ℤ) ≤ p → t0' p = none) →
      (∀ m' < H + 1, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if n ≤ 2 ^ m' - 1 + r' ∨ 2 ^ H - 1 ≤ 2 ^ m' - 1 + r'
            then expectedCell B' m' r' else expectedCell B m' r'))) →
      Tape1Rep (buf.take (min n (2 ^ H - 1))) t1' →
      ∃ t0'' t1'', Tape0Rep (H + 1) B' t0'' ∧ Tape1Rep [] t1'' ∧
        shiftRun j side ⟨.inl .pushGrowRewind, t0', t1', (n : ℤ) - 1, (n : ℤ) - 1⟩ (n + 1) =
          ⟨.inr none, t0'', t1'', 0, 0⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ t0' t1' hbl hcl ht1'
      have hneg : t0' (-1) = none := hbl (-1) (Or.inl (by omega))
      rw [shiftRun_one]
      simp only [Nat.cast_zero, zero_sub, shiftCfgStep, shiftStep, hneg, SignType.coe_one,
        neg_add_cancel]
      refine ⟨t0', t1', ⟨hbl, fun m' hm' r' hr' => by simpa using hcl m' hm' r' hr'⟩,
        by simpa using ht1', rfl⟩
    | succ n ih =>
      intro hn t0' t1' hbl hcl ht1'
      have hn_lt : n < 2 ^ (H + 1) - 1 := by omega
      obtain ⟨m, hmH, r, hr, hpos_eq⟩ := exists_zone_of_lt_two_pow_sub_one hn_lt
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, shiftRun_add, shiftRun_one]
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have hsub2 : (n : ℤ) + -1 = (n : ℤ) - 1 := by ring
      rw [hsub]
      by_cases hhi : 2 ^ H - 1 ≤ n
      · have hcell_some : ∃ c, t0' (n : ℤ) = some (.inl c) := by
          have hc := hcl m hmH r hr
          rw [← hpos_eq] at hc
          exact ⟨_, hc⟩
        obtain ⟨c, hc⟩ := hcell_some
        have ht1_none : t1' (n : ℤ) = none := by
          rw [ht1', dite_eq_right]
          intro ⟨_, hlt⟩
          rw [List.length_take] at hlt
          omega
        simp only [shiftCfgStep, shiftStep, hc, ht1_none, SignType.coe_neg_one, hsub2]
        refine ih (by omega) t0' t1' hbl (fun m' hm' r' hr' => ?_) ?_
        · rw [hcl m' hm' r' hr']
          congr 2
          exact if_congr (by omega) rfl rfl
        · have : min n (2 ^ H - 1) = min (n + 1) (2 ^ H - 1) := by omega
          rw [this]; exact ht1'
      · have hmi : m < H := zone_lt_of_pos_lt (by omega : 2 ^ m - 1 + r < 2 ^ H - 1)
        have hcell : t0' (n : ℤ) = some (.inl (expectedCell B m r)) := by
          have hc := hcl m hmH r hr
          rw [← hpos_eq] at hc
          rw [ite_eq_right (by omega)] at hc
          exact hc
        have hn_buf : n < buf.length := by rw [hbuf_len, pow_succ]; omega
        have hmin_eq : min (n + 1) (2 ^ H - 1) = n + 1 := by omega
        have hmin_eq' : min n (2 ^ H - 1) = n := by omega
        have ht1_take : Tape1Rep (buf.take (n + 1)) t1' := by rwa [hmin_eq] at ht1'
        have ht1_val : t1' (n : ℤ) = some (.inr (buf[n]'hn_buf)) :=
          tape1Rep_take_get ht1_take (Nat.lt_succ_self n) hn_buf
        have hset : (expectedCell B m r).setTrack j side ⟨some (buf[n]'hn_buf), none⟩ =
            expectedCell B' m r :=
          expectedCell_setTrack_updateTrack B j side _ m r _
            (by simp only [hmi, ↓reduceIte, ZoneData.slotAt,
              list_drop_take_getD_zone hr hpos_eq hn_buf])
        have ht1_next : Tape1Rep (buf.take n) (Function.update t1' (n : ℤ) none) :=
          tape1Rep_erase_take hn_buf ht1_take
        let t0_next := Function.update t0' (n : ℤ) (some (.inl (expectedCell B' m r)))
        simp only [shiftCfgStep, shiftStep, hcell, ht1_val, hset, SignType.coe_neg_one, hsub2]
        refine ih (by omega) t0_next _
          (tape0_blank_outside_update hbl hn_lt (some (.inl (expectedCell B' m r))))
          (by
            simpa only [t0_next, ← hpos_eq] using tape0_cells_update_zone (B := B) (B' := B')
              (P := fun m' r' => n + 1 ≤ 2 ^ m' - 1 + r' ∨ 2 ^ H - 1 ≤ 2 ^ m' - 1 + r')
              (Q := fun m' r' => n ≤ 2 ^ m' - 1 + r' ∨ 2 ^ H - 1 ≤ 2 ^ m' - 1 + r')
              hr hcl (Or.inl (by omega)) fun _ _ _ _ hpos _ => by omega)
          (by rw [hmin_eq']; exact ht1_next)
  obtain ⟨t0_4, t1_4, ht0_4, ht1_4, hrew_run⟩ :=
    hrew (2 ^ (H + 1) - 2) le_rfl t0_3 t1_2 ht0_3_blank
      (fun m' hm' r' hr' => by
        by_cases hm_eq : m' = H
        · subst hm_eq
          have hge : 2 ^ m' - 1 ≤ 2 ^ m' - 1 + r' := Nat.le_add_right _ _
          rw [ite_eq_left (Or.inr hge)]
          exact ht0_3_high r' hr'
        · have hlt : m' < H := by omega
          have hlt_pos := zone_pos_lt_two_pow_sub_one hlt hr'
          have hnot : ¬ (2 ^ (H + 1) - 2 ≤ 2 ^ m' - 1 + r' ∨ 2 ^ H - 1 ≤ 2 ^ m' - 1 + r') := by
            rw [pow_succ]; omega
          rw [ite_eq_right hnot]
          exact ht0_3_low m' hlt r' hr')
      (by
        have hmin : min (2 ^ (H + 1) - 2) (2 ^ H - 1) = 2 ^ H - 1 := by rw [pow_succ]; omega
        rw [hmin]; exact ht1_2)
  have hpos_rew : ((2 ^ (H + 1) - 2 : ℕ) : ℤ) - 1 = (2 ^ (H + 1) - 3 : ℤ) := by
    rw [coe_two_pow_sub_two]; ring
  rw [hpos_rew] at hrew_run
  refine ⟨t0_4, t1_4,
    (2 ^ H - 1 + 1) + (2 ^ H + (1 + ((2 ^ H - 1 + 1) + (1 + (2 ^ (H + 1) - 2 + 1))))),
    ?_, ht0_4, ht1_4, ?_⟩
  · rw [pow_succ]; omega
  · rw [shiftRun_add, halignL0, shiftRun_add, halignR0, shiftRun_add, hfirst_step,
      shiftRun_add, show 2 ^ H - 1 + 1 = 2 ^ H by omega, hrest_run, shiftRun_add, hmark_step,
      hrew_run]

/-- Full specification of `PUSH(j, side, y)` on the shift micro-machine. -/
private lemma shiftRun_push {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) (ht1 : Tape1Rep [] t1)
    (hinv : ∀ j' s', HalfInv H (B j' s')) (y : Option Bool) :
    let res := pushHalf H (B j side) y
    let B' := updateTrack B j side res.2
    ∃ t0' t1' steps,
      steps ≤ 12 * 2 ^ pushLevel H (B j side) + 8 ∧
      Tape0Rep res.1 B' t0' ∧
      Tape1Rep [] t1' ∧
      shiftRun j side ⟨.inl (.pushInit y), t0, t1, 0, 0⟩ steps =
        ⟨.inr none, t0', t1', 0, 0⟩ := by
  intro res B'
  set i := pushLevel H (B j side)
  obtain ⟨hiH, hbelow, hlt_occ⟩ := pushLevel_spec H (B j side)
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  -- Step 0: `pushInit y` writes `y` at Tape 1 cell 0 and moves `p1` to `1`.
  let t1_0 := Function.update t1 0 (some (.inr y))
  have ht1_0 : Tape1Rep [y] t1_0 := by
    simpa using tape1Rep_update_snoc ht1 y
  have hinit : shiftRun j side ⟨.inl (.pushInit y), t0, t1, 0, 0⟩ 1 =
      ⟨.inl .pushScanZone, t0, t1_0, 0, 1⟩ := by
    rw [shiftRun_one]; simp [shiftCfgStep, shiftStep, t1_0]
  -- Scan zones `0 .. i - 1`.
  obtain ⟨t0₁, t1₁, st₁, hst₁, ht0₁, ht1₁, hscan⟩ :=
    shiftRun_pushScan_prefix j side ht0 (hinv j side).wellSized hiH hbelow y ht1_0
  set B_clear := updateTrack B j side (fun m => if m < i then .empty else B j side m)
  set buf := y :: prefixList (B j side) i
  have hbuf_len : buf.length = 2 ^ (i + 1) - 1 := by
    have hpref_len := length_prefixList_of_full (zones := B j side) (i := i)
      (fun m _ => (hinv j side).wellSized m) hbelow
    rw [List.length_cons, hpref_len, pow_succ]
    omega
  by_cases hiEq : i = H
  · -- Growth case `i = H`.
    have hnone : t0₁ ((2 ^ H - 1 : ℕ) : ℤ) = none := ht0₁.1 _ (Or.inr le_rfl)
    have hstep_grow :
        shiftRun j side ⟨.inl .pushScanZone, t0₁, t1₁, (2 ^ H - 1 : ℕ), (2 ^ (H + 1) - 1 : ℕ)⟩ 1 =
          ⟨.inl .pushGrowAlignLeft, t0₁, t1₁, (2 ^ H - 2 : ℤ), (2 ^ (H + 1) - 2 : ℤ)⟩ := by
      rw [shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hnone, SignType.coe_neg_one]
      have hc1 := Int.natCast_two_pow_pred H
      have hc2 := Int.natCast_two_pow_pred (H + 1)
      congr 1 <;> omega
    have habove_clear : ∀ j' s' m, H ≤ m → B_clear j' s' m = blankZone m := by
      intro j' s' m hm
      simp only [B_clear, updateTrack]
      split_ifs with hs
      · rcases hs with ⟨rfl, rfl⟩
        have hnot : ¬ m < i := by omega
        simp only [hnot, ↓reduceIte]
        exact (hinv j' s').above m hm
      · exact (hinv j' s').above m hm
    obtain ⟨t0₂, t1₂, st₂, hst₂, ht0₂, ht1₂, hgrow⟩ :=
      shiftRun_pushGrow j side ht0₁ habove_clear (hiEq ▸ hbuf_len) ht1₁
    have hH_eq : res.1 = H + 1 := by simp [res, pushHalf, i, hiEq]
    have hB_eq :
        updateTrack B_clear j side (fun m =>
          if m < H then .half ((buf.drop (2 ^ m - 1)).take (2 ^ m))
          else if m = H then .half ((buf.drop (2 ^ H - 1)).take (2 ^ H))
          else B_clear j side m) = B' := by
      funext j' s' m
      simp only [B', B_clear, res, pushHalf, updateTrack]
      by_cases h1 : j' = j ∧ s' = side
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hiEq' : pushLevel H (B j' s') = H := hiEq
        by_cases h2 : m < H
        · simp only [h2, hiEq', ↓reduceIte, buf, i]
        · by_cases h3 : m = H
          · simp only [h3, hiEq', ↓reduceIte, buf, i]
          · simp only [h2, h3, hiEq', ↓reduceIte]
            exact ite_eq_right (by omega)
      · simp [h1]
    refine ⟨t0₂, t1₂, 1 + (st₁ + (1 + st₂)), ?_, hH_eq.symm ▸ (hB_eq ▸ ht0₂), ht1₂, ?_⟩
    · have hpow_eq : 2 ^ H = 2 ^ i := congrArg (2 ^ ·) hiEq.symm
      have hst₁' : st₁ ≤ 4 * 2 ^ i := hst₁
      omega
    · have hscan' : shiftRun j side ⟨.inl .pushScanZone, t0, t1_0, 0, 1⟩ st₁ =
          ⟨.inl .pushScanZone, t0₁, t1₁, (2 ^ H - 1 : ℕ), (2 ^ (H + 1) - 1 : ℕ)⟩ := by
        simpa only [i, hiEq] using hscan
      rw [shiftRun_add, hinit, shiftRun_add, hscan', shiftRun_add, hstep_grow, hgrow]
  · -- In-place case `i < H`.
    have hiLt : i < H := by omega
    have hocc_lt : (B j side i).occ < 2 := hlt_occ hiLt
    have hcell : t0₁ ((2 ^ i - 1 : ℕ) : ℤ) = some (.inl (expectedCell B_clear i 0)) := by
      simpa using ht0₁.2 i hiLt 0 (Nat.two_pow_pos i)
    have hslot2_none : ((expectedCell B_clear i 0).tracks j side).slot2.isSome = false := by
      have hBc : B_clear j side i = B j side i := by simp [B_clear, updateTrack]
      simp only [expectedCell, hBc]
      cases hz : B j side i with
      | empty => rfl
      | half _ => rfl
      | full _ _ => simp [hz, ZoneData.occ] at hocc_lt
    have hstep_seek :
        shiftRun j side ⟨.inl .pushScanZone, t0₁, t1₁, (2 ^ i - 1 : ℕ), (2 ^ (i + 1) - 1 : ℕ)⟩ 1 =
          ⟨.inl .pushSeekEnd, t0₁, t1₁, (2 ^ i - 1 : ℕ), (2 ^ (i + 1) - 1 : ℕ)⟩ := by
      rw [shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hcell, hslot2_none, Bool.false_eq_true, ↓reduceIte,
        SignType.coe_zero, add_zero]
    have hseek := shiftRun_pushSeekEnd j side ht0₁ hiLt (t1 := t1₁)
      ((2 ^ (i + 1) - 1 : ℕ) : ℤ) 0 (Nat.two_pow_pos i)
    simp only [Nat.add_zero, Nat.sub_zero] at hseek
    have hseek_pos0 : ((2 ^ i - 1 + (2 ^ i - 1) : ℕ) : ℤ) = (2 ^ (i + 1) - 2 : ℤ) := by
      have hc := Int.natCast_two_pow_pred i
      push_cast; rw [pow_succ]; omega
    have hseek_pos1 : ((2 ^ (i + 1) - 1 : ℕ) : ℤ) - 1 = (2 ^ (i + 1) - 2 : ℤ) := by
      rw [Int.natCast_two_pow_pred]; ring
    rw [hseek_pos0, hseek_pos1] at hseek
    have hocc_clear : (B_clear j side i).occ < 2 := by
      simpa [B_clear, updateTrack] using hocc_lt
    obtain ⟨t0₂, t1₂, ht0₂, ht1₂, hfillT⟩ :=
      shiftRun_pushFillTarget j side ht0₁ hiLt hocc_clear hbuf_len ht1₁
    have hbuf_ge : 2 ^ i - 1 ≤ buf.length := by
      have h1 : buf.length = 2 ^ (i + 1) - 1 := hbuf_len
      rw [h1, pow_succ]
      omega
    obtain ⟨t0₃, t1₃, ht0₃, ht1₃, hfillL⟩ :=
      shiftRun_pushFillLower j side ht0₂ hiH hbuf_ge ht1₂
    have hH_eq : res.1 = H := by simp [res, pushHalf, i, hiEq]
    have hB_eq :
        updateTrack
          (updateTrack B_clear j side
            (Function.update (B_clear j side) i
              (match B_clear j side i with
              | .empty => .half ((buf.drop (2 ^ i - 1)).take (2 ^ i))
              | .half b1 => .full ((buf.drop (2 ^ i - 1)).take (2 ^ i)) b1
              | .full b1 b2 => .full b1 b2)))
          j side (fun m =>
            if m < i then .half ((buf.drop (2 ^ m - 1)).take (2 ^ m))
            else updateTrack B_clear j side
              (Function.update (B_clear j side) i
                (match B_clear j side i with
                | .empty => .half ((buf.drop (2 ^ i - 1)).take (2 ^ i))
                | .half b1 => .full ((buf.drop (2 ^ i - 1)).take (2 ^ i)) b1
                | .full b1 b2 => .full b1 b2)) j side m) = B' := by
      funext j' s' m
      simp only [B', B_clear, res, pushHalf, updateTrack]
      by_cases h1 : j' = j ∧ s' = side
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        by_cases h2 : m < i
        · simp only [h2, i, ↓reduceIte, buf]
        · by_cases h3 : m = i
          · subst h3
            simp only [lt_self_iff_false, ↓reduceIte, Function.update_self, i, hiEq, buf]
          · simp only [h2, h3, ↓reduceIte, Function.update_of_ne h3, i]
      · simp [h1]
    refine ⟨t0₃, t1₃, 1 + (st₁ + (1 + (2 ^ i + (2 ^ i + 2 ^ i)))), ?_,
      hH_eq.symm ▸ (hB_eq ▸ ht0₃), ht1₃, ?_⟩
    · have hst₁' : st₁ ≤ 4 * 2 ^ i := hst₁
      change 1 + (st₁ + (1 + (2 ^ i + (2 ^ i + 2 ^ i)))) ≤ 12 * 2 ^ i + 8
      omega
    · rw [shiftRun_add, hinit, shiftRun_add, hscan, shiftRun_add, hstep_seek,
        shiftRun_add, hseek, shiftRun_add, hfillT, hfillL]

/-- `popScan` walks across empty zones `0 .. i - 1` from `0` to `2^i - 1`. -/
private lemma shiftRun_popScan {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {i : ℕ} (hiH : i ≤ H)
    (hempty : ∀ m < i, (B j side m).occ = 0) :
    shiftRun j side ⟨.inl .popScan, t0, t1, 0, 0⟩ (2 ^ i - 1) =
      ⟨.inl .popScan, t0, t1, (2 ^ i - 1 : ℕ), 0⟩ := by
  have hloop : ∀ (n : ℕ) (hn : n ≤ 2 ^ i - 1),
      shiftRun j side ⟨.inl .popScan, t0, t1, (n : ℤ), 0⟩ (2 ^ i - 1 - n) =
        ⟨.inl .popScan, t0, t1, (2 ^ i - 1 : ℕ), 0⟩ := by
    intro n hn
    induction hrem : 2 ^ i - 1 - n generalizing n with
    | zero =>
      have : n = 2 ^ i - 1 := by omega
      subst this; rfl
    | succ rem ih =>
      obtain ⟨m, hmi, hmH, r, hr, hpos_eq⟩ :=
        exists_zone_of_lt_sub_one_le hiH (by omega : n < 2 ^ i - 1)
      have hcell : t0 (n : ℤ) = some (.inl (expectedCell B m r)) := by
        rw [hpos_eq]; exact ht0.2 m hmH r hr
      have hslot1_none : ((expectedCell B m r).tracks j side).slot1.isSome = false := by
        have h0 := hempty m hmi
        simp only [expectedCell]
        cases hz : B j side m with
        | empty => rfl
        | half _ => simp [hz, ZoneData.occ] at h0
        | full _ _ => simp [hz, ZoneData.occ] at h0
      rw [show rem + 1 = 1 + rem by omega, shiftRun_add, shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hcell, hslot1_none, Bool.false_eq_true, ↓reduceIte,
        SignType.coe_one, SignType.coe_zero, add_zero]
      have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast]
      exact ih (n + 1) (by omega) (by omega)
  simpa using hloop 0 (Nat.zero_le _)

/-- `popFillBlank` fills `[0 .. 2^H - 2]` on `(j, side)` with `⟨some none, none⟩` and returns
`none`. -/
private lemma shiftRun_popFillBlank {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) :
    let B' := updateTrack B j side (fun m =>
      if m < H then .half (List.replicate (2 ^ m) none) else B j side m)
    ∃ t0', Tape0Rep H B' t0' ∧
      shiftRun j side ⟨.inl .popFillBlank, t0, t1, (2 ^ H - 2 : ℤ), 0⟩ (2 ^ H) =
        ⟨.inr none, t0', t1, 0, 0⟩ := by
  intro B'
  have hp : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have hloop : ∀ (n : ℕ) (hn : n ≤ 2 ^ H - 1) (t0' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if n ≤ 2 ^ m' - 1 + r' then expectedCell B' m' r'
            else expectedCell B m' r'))) →
      ∃ t0'', Tape0Rep H B' t0'' ∧
        shiftRun j side ⟨.inl .popFillBlank, t0', t1, (n : ℤ) - 1, 0⟩ (n + 1) =
          ⟨.inr none, t0'', t1, 0, 0⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ t0' hbl hcl
      have hneg : t0' (-1) = none := hbl (-1) (Or.inl (by omega))
      rw [shiftRun_one]
      simp only [Nat.cast_zero, zero_sub, shiftCfgStep, shiftStep, hneg, SignType.coe_one,
        SignType.coe_zero, neg_add_cancel, add_zero]
      exact ⟨t0', ⟨hbl, fun m' hm' r' hr' => by simpa using hcl m' hm' r' hr'⟩, rfl⟩
    | succ n ih =>
      intro hn t0' hbl hcl
      obtain ⟨m, hmH, r, hr, hpos_eq⟩ :=
        exists_zone_of_lt_two_pow_sub_one (by omega : n < 2 ^ H - 1)
      have hcell : t0' (n : ℤ) = some (.inl (expectedCell B m r)) := by
        have hc := hcl m hmH r hr
        rw [← hpos_eq] at hc
        simpa [show ¬ n + 1 ≤ n by omega] using hc
      have hset : (expectedCell B m r).setTrack j side ⟨some none, none⟩ = expectedCell B' m r := by
        refine expectedCell_setTrack_updateTrack B j side _ m r _ ?_
        simp only [hmH, ↓reduceIte, ZoneData.slotAt, List.getD_eq_getElem?_getD,
          List.getElem?_replicate, hr, Option.getD_some]
      let t0_next := Function.update t0' (n : ℤ) (some (.inl (expectedCell B' m r)))
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, shiftRun_add, shiftRun_one]
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have hsub2 : (n : ℤ) + -1 = (n : ℤ) - 1 := by ring
      rw [hsub]
      simp only [shiftCfgStep, shiftStep, hcell, hset, SignType.coe_neg_one, SignType.coe_zero,
        add_zero, hsub2]
      refine ih (by omega) t0_next
        (tape0_blank_outside_update hbl (by omega) (some (.inl (expectedCell B' m r))))
        (by
          simpa only [t0_next, ← hpos_eq] using tape0_cells_update_zone (B := B) (B' := B')
            (P := fun m' r' => n + 1 ≤ 2 ^ m' - 1 + r') (Q := fun m' r' => n ≤ 2 ^ m' - 1 + r')
            hr hcl (by omega) fun _ _ _ _ hpos _ => by omega)
  have h0 := hloop (2 ^ H - 1) le_rfl t0 ht0.1
    (fun m' hm' r' hr' => by
      have hlt := zone_pos_lt_two_pow_sub_one hm' hr'
      simpa only [show ¬ 2 ^ H - 1 ≤ 2 ^ m' - 1 + r' by omega, ↓reduceIte] using
        ht0.2 m' hm' r' hr')
  have hpos_eq : ((2 ^ H - 1 : ℕ) : ℤ) - 1 = (2 ^ H - 2 : ℤ) := by
    rw [Int.natCast_two_pow_pred]; ring
  have hsteps : 2 ^ H - 1 + 1 = 2 ^ H := by omega
  rw [hpos_eq, hsteps] at h0
  exact h0

/-- `popCopy` copies `slot1` (`blk`) of non-empty Zone `i` to Tape 1 and shifts `slot2 → slot1`. -/
private lemma shiftRun_popCopy {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) (ht1 : Tape1Rep [] t1) {i : ℕ} (hiH : i < H)
    (hws_i : (B j side i).WellSized i) (hocc : 0 < (B j side i).occ) :
    let blk := match B j side i with | .half b1 => b1 | .full b1 _ => b1 | .empty => []
    let zi' := match B j side i with | .full _ b2 => .half b2 | _ => .empty
    let B' := updateTrack B j side (Function.update (B j side) i zi')
    ∃ t0' t1', Tape0Rep H B' t0' ∧ Tape1Rep blk t1' ∧
      shiftRun j side ⟨.inl .popCopy, t0, t1, (2 ^ i - 1 : ℕ), 0⟩ (2 ^ i) =
        ⟨.inl .popBackTarget, t0', t1', (2 ^ i - 1 + (2 ^ i - 1) : ℕ), (2 ^ i - 1 : ℕ)⟩ := by
  intro blk zi' B'
  have hblk_len : blk.length = 2 ^ i := by
    cases hz : B j side i with
    | empty => simp [hz, ZoneData.occ] at hocc
    | half b1 =>
      rw [hz] at hws_i
      dsimp only [ZoneData.WellSized] at hws_i
      simpa [blk, hz] using hws_i
    | full b1 b2 =>
      rw [hz] at hws_i
      dsimp only [ZoneData.WellSized] at hws_i
      simpa [blk, hz] using hws_i.1
  have hloop : ∀ (r : ℕ) (hr : r < 2 ^ i) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if m' = i ∧ r' < r then expectedCell B' m' r' else expectedCell B m' r'))) →
      Tape1Rep (blk.take r) t1' →
      ∃ t0'' t1'', Tape0Rep H B' t0'' ∧ Tape1Rep blk t1'' ∧
        shiftRun j side ⟨.inl .popCopy, t0', t1', (2 ^ i - 1 + r : ℕ), (r : ℤ)⟩ (2 ^ i - r) =
          ⟨.inl .popBackTarget, t0'', t1'', (2 ^ i - 1 + (2 ^ i - 1) : ℕ), (2 ^ i - 1 : ℕ)⟩ := by
    intro r hr
    induction hrem : 2 ^ i - r generalizing r with
    | zero => omega
    | succ rem ih =>
      intro t0' t1' hbl hcl ht1'
      have hcell : t0' ((2 ^ i - 1 + r : ℕ) : ℤ) = some (.inl (expectedCell B i r)) := by
        simpa [lt_self_iff_false] using hcl i hiH r hr
      have hslot1 : ((expectedCell B i r).tracks j side).slot1.getD none = blk[r]'(by omega) := by
        simp only [expectedCell]
        cases hz : B j side i with
        | empty => simp [hz, ZoneData.occ] at hocc
        | half b1 =>
          have hb1_len : b1.length = 2 ^ i := by rw [hz] at hws_i; exact hws_i
          have hr1 : r < b1.length := by omega
          simp only [ZoneData.slotAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1,
            Option.getD_some]
          simp [blk, hz]
        | full b1 b2 =>
          have hb1_len : b1.length = 2 ^ i := by rw [hz] at hws_i; exact hws_i.1
          have hr1 : r < b1.length := by omega
          simp only [ZoneData.slotAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1,
            Option.getD_some]
          simp [blk, hz]
      have hsp : zi'.slotAt r = ⟨((B j side i).slotAt r).slot2, none⟩ := by
        dsimp only [zi']
        cases hz : B j side i with
        | empty => simp [hz, ZoneData.occ] at hocc
        | half b1 => simp [ZoneData.slotAt]
        | full b1 b2 => simp [ZoneData.slotAt]
      have hset : (expectedCell B i r).setTrack j side
          ⟨((expectedCell B i r).tracks j side).slot2, none⟩ = expectedCell B' i r :=
        expectedCell_setTrack B j side i r _ zi' hsp
      have ht1_next : Tape1Rep (blk.take (r + 1))
          (Function.update t1' (r : ℤ) (some (.inr (blk[r]'(by omega))))) := by
        have hlen_t : (blk.take r).length = r := by rw [List.length_take, hblk_len]; omega
        have hsnoc := tape1Rep_update_snoc ht1' (blk[r]'(by omega))
        rw [hlen_t, ← List.take_succ_eq_append_getElem (by omega)] at hsnoc
        exact hsnoc
      let t0_next := Function.update t0' ((2 ^ i - 1 + r : ℕ) : ℤ)
        (some (.inl (expectedCell B' i r)))
      have hbl_next := tape0_blank_outside_update hbl (zone_pos_lt_two_pow_sub_one hiH hr)
        (some (.inl (expectedCell B' i r)))
      have hcl_next := tape0_cells_update_zone_lt hr hcl
      rw [show rem + 1 = 1 + rem by omega, shiftRun_add, shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hcell, hslot1, hset]
      by_cases hend : r + 1 = 2 ^ i
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        have hEndT : (expectedCell B i r).isEnd = true := by simp [expectedCell, hend]
        simp only [hEndT, ↓reduceIte, SignType.coe_zero, add_zero, shiftRun,
          Function.iterate_zero_apply]
        refine ⟨t0_next, Function.update t1' (r : ℤ) (some (.inr (blk[r]'(by omega)))),
          ⟨hbl_next, fun m' hm' r' hr' => ?_⟩, ?_, ?_⟩
        · dsimp only [t0_next]
          rw [hcl_next m' hm' r' hr']
          by_cases hm_eq : m' = i
          · subst hm_eq; simp only [true_and, show r' < r + 1 by omega, ↓reduceIte]
          · have hneq := expectedCell_updateTrack_eq B j side
              (Function.update (B j side) i zi') (r := r') (Function.update_of_ne hm_eq _ _)
            simp only [hm_eq, false_and, ↓reduceIte, B', hneq]
        · simpa [hend, ← hblk_len] using ht1_next
        · congr 1 <;> omega
      · have hEndF : (expectedCell B i r).isEnd = false := by simp [expectedCell, hend]
        simp only [hEndF, Bool.false_eq_true, ↓reduceIte, SignType.coe_one]
        have hpos0 : ((2 ^ i - 1 + r : ℕ) : ℤ) + 1 = ((2 ^ i - 1 + (r + 1) : ℕ) : ℤ) := by
          push_cast; ring
        have hpos1 : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hpos0, hpos1]
        exact ih (r + 1) (by omega) (by omega) t0_next _ hbl_next hcl_next ht1_next
  simpa using hloop 0 (Nat.two_pow_pos i) t0 t1 ht0.1
    (fun m' hm' r' hr' => by simpa using ht0.2 m' hm' r' hr') (by simpa using ht1)

/-- `popBackTarget` walks `p0` left across Zone `i` to `2^i - 2`, keeping `p1` stationary. -/
private lemma shiftRun_popBackTarget {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {i : ℕ} (hiH : i < H) (p1 : ℤ) :
    ∀ (r : ℕ) (_hr : r < 2 ^ i),
      shiftRun j side ⟨.inl .popBackTarget, t0, t1, (2 ^ i - 1 + r : ℕ), p1⟩ (r + 1) =
        ⟨.inl .popDistribute, t0, t1, (2 ^ i - 2 : ℤ), p1⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hcell : t0 ((2 ^ i - 1 : ℕ) : ℤ) = some (.inl (expectedCell B i 0)) := by
      simpa using ht0.2 i hiH 0 hr
    rw [shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hcell, expectedCell, decide_true, ↓reduceIte,
      SignType.coe_neg_one, SignType.coe_zero, add_zero]
    have hc := Int.natCast_two_pow_pred i
    congr 1; omega
  | succ r ih =>
    intro hr
    have hcell : t0 ((2 ^ i - 1 + (r + 1) : ℕ) : ℤ) =
        some (.inl (expectedCell B i (r + 1))) := ht0.2 i hiH (r + 1) hr
    rw [show r + 1 + 1 = 1 + (r + 1) by omega, shiftRun_add, shiftRun_one]
    simp only [shiftCfgStep, shiftStep, hcell, expectedCell, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, decide_false, Bool.false_eq_true, ↓reduceIte, SignType.coe_neg_one,
      SignType.coe_zero, add_zero]
    have hpos : ((2 ^ i - 1 + (r + 1) : ℕ) : ℤ) + -1 = ((2 ^ i - 1 + r : ℕ) : ℤ) := by
      push_cast; ring
    rw [hpos]
    exact ih (by omega)

/-- `popDistribute` distributes `blk[1 .. 2^i - 1]` into zones `0 .. i - 1`, erases Tape 1,
and returns `blk.headD none` at `(0, 0)`. -/
private lemma shiftRun_popDistribute {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) {i : ℕ} (hiH : i ≤ H)
    {blk : List (Option Bool)} (hblk_len : blk.length = 2 ^ i)
    (ht1 : Tape1Rep blk t1) :
    let B' := updateTrack B j side (fun m =>
      if m < i then .half ((blk.drop (2 ^ m)).take (2 ^ m)) else B j side m)
    ∃ t0' t1', Tape0Rep H B' t0' ∧ Tape1Rep [] t1' ∧
      shiftRun j side ⟨.inl .popDistribute, t0, t1, (2 ^ i - 2 : ℤ), (2 ^ i - 1 : ℕ)⟩ (2 ^ i) =
        ⟨.inr (blk.headD none), t0', t1', 0, 0⟩ := by
  intro B'
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hloop : ∀ (n : ℕ) (hn : n ≤ 2 ^ i - 1) (t0' t1' : ℤ → Option (HSWorkSym k)),
      (∀ p : ℤ, p < 0 ∨ (2 ^ H - 1 : ℕ) ≤ p → t0' p = none) →
      (∀ m' < H, ∀ r' < 2 ^ m',
        t0' ((2 ^ m' - 1 + r' : ℕ) : ℤ) =
          some (.inl (if n ≤ 2 ^ m' - 1 + r' then expectedCell B' m' r'
            else expectedCell B m' r'))) →
      Tape1Rep (blk.take (n + 1)) t1' →
      ∃ t0'' t1'', Tape0Rep H B' t0'' ∧ Tape1Rep [] t1'' ∧
        shiftRun j side ⟨.inl .popDistribute, t0', t1', (n : ℤ) - 1, (n : ℤ)⟩ (n + 1) =
          ⟨.inr (blk.headD none), t0'', t1'', 0, 0⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ t0' t1' hbl hcl ht1'
      have hneg : t0' (-1) = none := hbl (-1) (Or.inl (by omega))
      have hblk0_lt : 0 < blk.length := by omega
      have hhead : blk[0]'hblk0_lt = blk.headD none := by
        cases blk with
        | nil => simp at hblk0_lt
        | cons a t => rfl
      have ht1_0 : t1' 0 = some (.inr (blk.headD none)) := by
        have hget := tape1Rep_take_get ht1' Nat.zero_lt_one hblk0_lt
        simpa [hhead] using hget
      have ht1_next : Tape1Rep [] (Function.update t1' 0 none) := by
        simpa using tape1Rep_erase_take hblk0_lt ht1'
      rw [shiftRun_one]
      simp only [Nat.cast_zero, zero_sub, shiftCfgStep, shiftStep, hneg, ht1_0, Option.getD_some,
        SignType.coe_one, SignType.coe_zero, neg_add_cancel, add_zero]
      refine ⟨t0', _, ⟨hbl, fun m' hm' r' hr' => by simpa using hcl m' hm' r' hr'⟩, ht1_next, rfl⟩
    | succ n ih =>
      intro hn t0' t1' hbl hcl ht1'
      obtain ⟨m, hmi, hmH, r, hr, hpos_eq⟩ :=
        exists_zone_of_lt_sub_one_le hiH (by omega : n < 2 ^ i - 1)
      have hn_ltH : n < 2 ^ H - 1 := hpos_eq ▸ zone_pos_lt_two_pow_sub_one hmH hr
      have hcell : t0' (n : ℤ) = some (.inl (expectedCell B m r)) := by
        have hc := hcl m hmH r hr
        rw [← hpos_eq] at hc
        simpa only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] using hc
      have hlt_blk : n + 1 < blk.length := by omega
      have ht1_val : t1' ((n + 1 : ℕ) : ℤ) = some (.inr (blk[n + 1]'hlt_blk)) :=
        tape1Rep_take_get ht1' (Nat.lt_succ_self (n + 1)) hlt_blk
      have hset : (expectedCell B m r).setTrack j side ⟨some (blk[n + 1]'hlt_blk), none⟩ =
          expectedCell B' m r := by
        refine expectedCell_setTrack_updateTrack B j side _ m r _ ?_
        have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hidx : 2 ^ m + r = n + 1 := by omega
        have hdrop : ((blk.drop (2 ^ m)).take (2 ^ m)).getD r none = blk[n + 1]'hlt_blk := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_take_of_lt hr, List.getElem?_drop, hidx,
            List.getElem?_eq_getElem hlt_blk]
          rfl
        simp only [hmi, ↓reduceIte, ZoneData.slotAt, hdrop]
      have ht1_next : Tape1Rep (blk.take (n + 1))
          (Function.update t1' ((n + 1 : ℕ) : ℤ) none) :=
        tape1Rep_erase_take hlt_blk ht1'
      let t0_next := Function.update t0' (n : ℤ) (some (.inl (expectedCell B' m r)))
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, shiftRun_add, shiftRun_one]
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have hsub2 : (n : ℤ) + -1 = (n : ℤ) - 1 := by ring
      have hsub3 : ((n + 1 : ℕ) : ℤ) + -1 = (n : ℤ) := by push_cast; ring
      rw [hsub]
      simp only [shiftCfgStep, shiftStep, hcell, ht1_val, Option.getD_some, hset,
        SignType.coe_neg_one, hsub2, hsub3]
      refine ih (by omega) t0_next _
        (tape0_blank_outside_update hbl hn_ltH (some (.inl (expectedCell B' m r))))
        (by
          simpa only [t0_next, ← hpos_eq] using tape0_cells_update_zone (B := B) (B' := B')
            (P := fun m' r' => n + 1 ≤ 2 ^ m' - 1 + r') (Q := fun m' r' => n ≤ 2 ^ m' - 1 + r')
            hr hcl (by omega) fun _ _ _ _ hpos _ => by omega)
        ht1_next
  have h0 := hloop (2 ^ i - 1) le_rfl t0 t1 ht0.1
    (fun m' hm' r' hr' => by
      by_cases hge : 2 ^ i - 1 ≤ 2 ^ m' - 1 + r'
      · have hm_ge : ¬ m' < i := fun hlt =>
          absurd (zone_pos_lt_two_pow_sub_one hlt hr') (by omega)
        have heq_cell := expectedCell_updateTrack_eq B j side
          (fun m => if m < i then .half ((blk.drop (2 ^ m)).take (2 ^ m)) else B j side m)
          (r := r') (ite_eq_right hm_ge)
        simpa only [hge, ↓reduceIte, B', heq_cell] using ht0.2 m' hm' r' hr'
      · simpa only [hge, ↓reduceIte] using ht0.2 m' hm' r' hr')
    (by
      have heq : 2 ^ i - 1 + 1 = blk.length := by omega
      simpa [heq] using ht1)
  have hpos_eq : ((2 ^ i - 1 : ℕ) : ℤ) - 1 = (2 ^ i - 2 : ℤ) := by
    rw [Int.natCast_two_pow_pred]; ring
  have hsteps : 2 ^ i - 1 + 1 = 2 ^ i := by omega
  rw [hpos_eq, hsteps] at h0
  exact h0

/-- Full specification of `POP(j, side)` on the shift micro-machine. -/
private lemma shiftRun_pop {k : ℕ} (j : Fin k) (side : Bool)
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData} {t0 t1 : ℤ → Option (HSWorkSym k)}
    (ht0 : Tape0Rep H B t0) (ht1 : Tape1Rep [] t1)
    (hinv : ∀ j' s', HalfInv H (B j' s')) :
    let res := popHalf H (B j side)
    let B' := updateTrack B j side res.2
    ∃ t0' t1' steps,
      steps ≤ 12 * 2 ^ popLevel H (B j side) + 8 ∧
      Tape0Rep H B' t0' ∧
      Tape1Rep [] t1' ∧
      shiftRun j side ⟨.inl .popScan, t0, t1, 0, 0⟩ steps =
        ⟨.inr res.1, t0', t1', 0, 0⟩ := by
  intro res B'
  set i := popLevel H (B j side)
  obtain ⟨hiH, hbelow, hlt_occ⟩ := popLevel_spec H (B j side)
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hscan := shiftRun_popScan j side ht0 hiH hbelow (t1 := t1)
  by_cases hiEq : i = H
  · -- Horizon blank pop (`i = H`).
    have hnone : t0 ((2 ^ H - 1 : ℕ) : ℤ) = none := ht0.1 _ (Or.inr le_rfl)
    have hstep_bl :
        shiftRun j side ⟨.inl .popScan, t0, t1, (2 ^ H - 1 : ℕ), 0⟩ 1 =
          ⟨.inl .popFillBlank, t0, t1, (2 ^ H - 2 : ℤ), 0⟩ := by
      rw [shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hnone, SignType.coe_neg_one, SignType.coe_zero, add_zero]
      have hc := Int.natCast_two_pow_pred H
      congr 1; omega
    obtain ⟨t0', ht0', hfill⟩ := shiftRun_popFillBlank j side ht0 (t1 := t1)
    have hres1 : res.1 = none := by
      simp only [res, popHalf, i, hiEq, lt_self_iff_false, ↓reduceIte]
      have hpos : 0 < 2 ^ H := Nat.two_pow_pos H
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ H ≠ 0)
      rw [hm, List.replicate_succ]; rfl
    have hB_eq :
        updateTrack B j side (fun m =>
          if m < H then .half (List.replicate (2 ^ m) none) else B j side m) = B' := by
      funext j' s' m
      simp only [B', res, popHalf, updateTrack]
      by_cases h1 : j' = j ∧ s' = side
      · rcases h1 with ⟨rfl, rfl⟩
        have hiEq' : popLevel H (B j' s') = H := hiEq
        simp only [and_self, ↓reduceIte, hiEq', lt_self_iff_false]
        by_cases h2 : m < H
        · have hle : 2 ^ m + 2 ^ m ≤ 2 ^ H := by
            have h2m : 2 ^ (m + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) h2
            rw [pow_succ] at h2m; omega
          simp only [h2, ↓reduceIte, List.drop_replicate, List.take_replicate]
          congr 2; omega
        · by_cases h3 : m = H <;> simp [h2, h3]
      · simp [h1]
    have hscan' : shiftRun j side ⟨.inl .popScan, t0, t1, 0, 0⟩ (2 ^ H - 1) =
        ⟨.inl .popScan, t0, t1, (2 ^ H - 1 : ℕ), 0⟩ := by
      simpa only [i, hiEq] using hscan
    refine ⟨t0', t1, (2 ^ H - 1) + (1 + 2 ^ H), ?_, hB_eq ▸ ht0', ht1, ?_⟩
    · rw [← hiEq]; omega
    · rw [shiftRun_add, hscan', shiftRun_add, hstep_bl, hfill, hres1]
  · -- In-place pop (`i < H`).
    have hiLt : i < H := by omega
    have hocc : 0 < (B j side i).occ := hlt_occ hiLt
    have hcell : t0 ((2 ^ i - 1 : ℕ) : ℤ) = some (.inl (expectedCell B i 0)) := by
      simpa using ht0.2 i hiLt 0 (Nat.two_pow_pos i)
    have hslot1_some : ((expectedCell B i 0).tracks j side).slot1.isSome = true := by
      simp only [expectedCell]
      cases hz : B j side i with
      | empty => simp [hz, ZoneData.occ] at hocc
      | half _ => rfl
      | full _ _ => rfl
    have hstep_enter :
        shiftRun j side ⟨.inl .popScan, t0, t1, (2 ^ i - 1 : ℕ), 0⟩ 1 =
          ⟨.inl .popCopy, t0, t1, (2 ^ i - 1 : ℕ), 0⟩ := by
      rw [shiftRun_one]
      simp only [shiftCfgStep, shiftStep, hcell, hslot1_some, ↓reduceIte,
        SignType.coe_zero, add_zero]
    obtain ⟨t0₁, t1₁, ht0₁, ht1₁, hcopy⟩ :=
      shiftRun_popCopy j side ht0 ht1 hiLt ((hinv j side).wellSized i) hocc
    have hback := shiftRun_popBackTarget j side ht0₁ hiLt (t1 := t1₁)
      ((2 ^ i - 1 : ℕ) : ℤ) (2 ^ i - 1)
      (by omega)
    set blk := match B j side i with | .half b1 => b1 | .full b1 _ => b1 | .empty => []
    have hblk_len : blk.length = 2 ^ i := by
      have hws := (hinv j side).wellSized i
      cases hz : B j side i with
      | empty => simp [hz, ZoneData.occ] at hocc
      | half b1 =>
        rw [hz] at hws
        dsimp only [ZoneData.WellSized] at hws
        simpa [blk, hz] using hws
      | full b1 b2 =>
        rw [hz] at hws
        dsimp only [ZoneData.WellSized] at hws
        simpa [blk, hz] using hws.1
    obtain ⟨t0₂, t1₂, ht0₂, ht1₂, hdist⟩ :=
      shiftRun_popDistribute j side ht0₁ hiH hblk_len ht1₁
    have hres1 : res.1 = blk.headD none := by
      simp only [res, popHalf, i, hiLt, ↓reduceIte, blk]
      cases hz : B j side i with
      | empty => simp [hz, ZoneData.occ] at hocc
      | half _ => rfl
      | full _ _ => rfl
    have hB_eq :
        updateTrack
          (updateTrack B j side (Function.update (B j side) i
            (match B j side i with | .full _ b2 => .half b2 | _ => .empty)))
          j side (fun m =>
            if m < i then .half ((blk.drop (2 ^ m)).take (2 ^ m))
            else updateTrack B j side (Function.update (B j side) i
              (match B j side i with | .full _ b2 => .half b2 | _ => .empty)) j side m) = B' := by
      funext j' s' m
      simp only [B', res, popHalf, updateTrack]
      by_cases h1 : j' = j ∧ s' = side
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        by_cases h2 : m < i
        · simp only [h2, i, hiLt, ↓reduceIte, blk]
          have hocc' : 0 < (B j' s' (popLevel H (B j' s'))).occ := hocc
          cases hz : B j' s' (popLevel H (B j' s')) with
          | empty => rw [hz] at hocc'; cases hocc'
          | half _ => rfl
          | full _ _ => rfl
        · by_cases h3 : m = i
          · subst h3
            simp only [lt_self_iff_false, ↓reduceIte, Function.update_self, i, hiLt]
          · simp only [h2, h3, ↓reduceIte, Function.update_of_ne h3, i]
      · simp [h1]
    refine ⟨t0₂, t1₂, (2 ^ i - 1) + (1 + (2 ^ i + ((2 ^ i - 1 + 1) + 2 ^ i))), ?_,
      hB_eq ▸ ht0₂, ht1₂, ?_⟩
    · omega
    · rw [shiftRun_add, hscan, shiftRun_add, hstep_enter, shiftRun_add, hcopy,
        shiftRun_add, hback, hdist, hres1]

/-! #### Outer `WorkTM` simulating `tm : MultiTapeTM k Bool State` -/

/-- States of the Hennie–Stearns `WorkTM` simulating `tm : MultiTapeTM k Bool State`. -/
private inductive HSState (k : ℕ) (State : Type) where
  | dispatch (q : State) (cur : Fin k → Option Bool)
  | trackLoop (q' : State) (cur : Fin k → Option Bool) (moves : Fin k → SignType)
      (idx : Fin (k + 1))
  | pushing (q' : State) (cur : Fin k → Option Bool) (moves : Fin k → SignType)
      (j : Fin k) (side : Bool) (ph : ShiftPhase)
  | popping (q' : State) (cur : Fin k → Option Bool) (moves : Fin k → SignType)
      (j : Fin k) (side : Bool) (ph : ShiftPhase)

private instance (k : ℕ) (State : Type) [Fintype State] : Fintype (HSState k State) :=
  Fintype.ofEquiv
    ((State × (Fin k → Option Bool)) ⊕
      (State × (Fin k → Option Bool) × (Fin k → SignType) × Fin (k + 1)) ⊕
      (State × (Fin k → Option Bool) × (Fin k → SignType) × Fin k × Bool × ShiftPhase) ⊕
      (State × (Fin k → Option Bool) × (Fin k → SignType) × Fin k × Bool × ShiftPhase))
    { toFun
        | .inl ⟨q, c⟩ => .dispatch q c
        | .inr (.inl ⟨q, c, m, idx⟩) => .trackLoop q c m idx
        | .inr (.inr (.inl ⟨q, c, m, j, s, ph⟩)) => .pushing q c m j s ph
        | .inr (.inr (.inr ⟨q, c, m, j, s, ph⟩)) => .popping q c m j s ph
      invFun
        | .dispatch q c => .inl ⟨q, c⟩
        | .trackLoop q c m idx => .inr (.inl ⟨q, c, m, idx⟩)
        | .pushing q c m j s ph => .inr (.inr (.inl ⟨q, c, m, j, s, ph⟩))
        | .popping q c m j s ph => .inr (.inr (.inr ⟨q, c, m, j, s, ph⟩))
      left_inv := fun x => by rcases x with _ | _ | _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The Hennie–Stearns `WorkTM` simulating `tm : MultiTapeTM k Bool State`. -/
private noncomputable def hsWorkTM {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    WorkTM (HSWorkSym k) (HSState k State) where
  q₀ := .dispatch tm.q₀ (fun _ => none)
  tr st inp c0 c1 :=
    match st with
    | .dispatch q cur =>
      let a := tm.tr q inp cur
      let cur' : Fin k → Option Bool := fun j =>
        match (a.workTapes j).1 with
        | none => cur j
        | some v => v
      let moves : Fin k → SignType := fun j => (a.workTapes j).2
      { inputTape := a.inputTape
        w0 := (none, 0)
        w1 := (none, 0)
        output := a.output
        state := a.state.map fun q' => .trackLoop q' cur' moves ⟨0, Nat.zero_lt_succ k⟩ }
    | .trackLoop q' cur moves idx =>
      if h : idx.val < k then
        let j : Fin k := ⟨idx.val, h⟩
        match moves j with
        | .zero =>
          { inputTape := 0, w0 := (none, 0), w1 := (none, 0), output := none,
            state := some (.trackLoop q' cur moves ⟨idx.val + 1, by omega⟩) }
        | .pos =>
          { inputTape := 0, w0 := (none, 0), w1 := (none, 0), output := none,
            state := some (.pushing q' cur moves j false (.pushInit (cur j))) }
        | .neg =>
          { inputTape := 0, w0 := (none, 0), w1 := (none, 0), output := none,
            state := some (.pushing q' cur moves j true (.pushInit (cur j))) }
      else
        { inputTape := 0, w0 := (none, 0), w1 := (none, 0), output := none,
          state := some (.dispatch q' cur) }
    | .pushing q' cur moves j side ph =>
      let res := shiftStep j side ph c0 c1
      { inputTape := 0, w0 := (res.write0, res.move0), w1 := (res.write1, res.move1),
        output := none,
        state := some (res.next.elim (.pushing q' cur moves j side)
          (fun _ => .popping q' cur moves j (!side) .popScan)) }
    | .popping q' cur moves j side ph =>
      let res := shiftStep j side ph c0 c1
      { inputTape := 0, w0 := (res.write0, res.move0), w1 := (res.write1, res.move1),
        output := none,
        state := some (res.next.elim (.popping q' cur moves j side)
          (fun newSym => .trackLoop q' (Function.update cur j newSym) moves
            ⟨j.val + 1, by omega⟩)) }

/-- Lift `shiftRun` into `hsWorkTM` while executing any shift-mode state (`pushing` or `popping`)
until completion. -/
private lemma hsWorkTM_run_shiftPhase {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {input : List Bool} (j : Fin k) (side : Bool)
    (mkState : ShiftPhase → HSState k State) (exitState : Option Bool → HSState k State)
    (htr : ∀ ph inp c0 c1,
      (hsWorkTM tm).tr (mkState ph) inp c0 c1 =
        let res := shiftStep j side ph c0 c1
        { inputTape := 0, w0 := (res.write0, res.move0), w1 := (res.write1, res.move1),
          output := none, state := some (res.next.elim mkState exitState) })
    (ip : Fin (input.length + 2)) (out : List Bool)
    {ph : ShiftPhase} {t0 t1 t0' t1' : ℤ → Option (HSWorkSym k)} {p0 p1 p0' p1' : ℤ}
    {res : Option Bool} {n : ℕ}
    (hrun : shiftRun j side ⟨.inl ph, t0, t1, p0, p1⟩ n = ⟨.inr res, t0', t1', p0', p1'⟩) :
    ∃ m ≤ n,
      (hsWorkTM tm).runFrom ⟨some (mkState ph), ip, t0, t1, p0, p1, out⟩ m =
        ⟨some (exitState res), ip, t0', t1', p0', p1', out⟩ := by
  induction n generalizing ph t0 t1 p0 p1 with
  | zero => simp [shiftRun] at hrun
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, shiftRun_add, shiftRun_one] at hrun
    simp only [shiftCfgStep] at hrun
    generalize hsr : shiftStep j side ph (t0 p0) (t1 p1) = stepRes at hrun
    cases hnext : stepRes.next with
    | inr r =>
      have hfix : ∀ (u0 u1 : ℤ → Option (HSWorkSym k)) (q0 q1 : ℤ) (d : ℕ),
          shiftRun j side ⟨.inr r, u0, u1, q0, q1⟩ d = ⟨.inr r, u0, u1, q0, q1⟩ := by
        intro u0 u1 q0 q1 d
        induction d with
        | zero => rfl
        | succ d ihd => rw [shiftRun_add, ihd]; rfl
      rw [hnext, hfix _ _ _ _ n] at hrun
      cases hrun
      refine ⟨1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
      simp only [WorkTM.runFrom, Function.iterate_one, WorkTM.step, htr, hsr, hnext,
        Sum.elim_inr, WorkAction.apply, moveInputPos_zero, Option.toList_none, List.append_nil]
      cases stepRes.write0 <;> cases stepRes.write1 <;> rfl
    | inl ph' =>
      rw [hnext] at hrun
      obtain ⟨m, hm, hmrun⟩ := ih hrun
      refine ⟨1 + m, by omega, ?_⟩
      rw [WorkTM.runFrom_add]
      have h1 : (hsWorkTM tm).runFrom ⟨some (mkState ph), ip, t0, t1, p0, p1, out⟩ 1 =
          ⟨some (mkState ph'), ip,
            (match stepRes.write0 with | none => t0 | some v => Function.update t0 p0 v),
            (match stepRes.write1 with | none => t1 | some v => Function.update t1 p1 v),
            p0 + stepRes.move0, p1 + stepRes.move1, out⟩ := by
        simp only [WorkTM.runFrom, Function.iterate_one, WorkTM.step, htr, hsr, hnext,
          Sum.elim_inl, WorkAction.apply, moveInputPos_zero, Option.toList_none, List.append_nil]
        cases stepRes.write0 <;> cases stepRes.write1 <;> rfl
      rw [h1]
      exact hmrun

/-- Semantic agreement between a `MultiTapeTM k Bool State` configuration `cfg` and a buffered
configuration `(H, B, cur, t0, t1)` of `hsWorkTM tm`. Tape invariants apply while running. -/
private structure HSRel {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Cfg k Bool State input) (wcfg : WorkCfg (HSWorkSym k) (HSState k State) input)
    (H : ℕ) (B : Fin k → Bool → ℕ → ZoneData) : Prop where
  state : wcfg.state = cfg.state.map fun q => .dispatch q cfg.workTapeSymbols
  inputPos : wcfg.inputPos = cfg.inputPos
  output : wcfg.output = cfg.output
  pos0 : wcfg.pos0 = 0
  pos1 : wcfg.pos1 = 0
  t0rep : Tape0Rep H B wcfg.tape0
  t1rep : Tape1Rep [] wcfg.tape1
  hinv : ∀ j s, HalfInv H (B j s)
  tapeLeft : cfg.state.isSome → ∀ (j : Fin k) (m : ℕ),
    evalHalf H (B j false) m = cfg.workTapes j (cfg.workTapePos j - 1 - m)
  tapeRight : cfg.state.isSome → ∀ (j : Fin k) (m : ℕ),
    evalHalf H (B j true) m = cfg.workTapes j (cfg.workTapePos j + 1 + m)

private lemma hsRel_init {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (input : List Bool) :
    HSRel (tm.initCfg input) (WorkCfg.init (hsWorkTM tm).q₀ input) 0
      (fun _ _ m => blankZone m) where
  state := rfl
  inputPos := rfl
  output := rfl
  pos0 := rfl
  pos1 := rfl
  t0rep := tape0Rep_blank k
  t1rep := tape1Rep_nil k
  hinv := fun _ _ => ⟨blankZone_wellSized, fun _ _ => rfl⟩
  tapeLeft := fun _ _ _ => rfl
  tapeRight := fun _ _ _ => rfl

/-- Tape coordinate of index `m` on half-tape `side` (`false` = left, `true` = right) relative
to head position `pos`. -/
private def halfPos (pos : ℤ) (side : Bool) (m : ℕ) : ℤ :=
  if side then pos + 1 + m else pos - 1 - m

private lemma halfPos_ne (pos : ℤ) (s : Bool) (m : ℕ) : halfPos pos s m ≠ pos := by
  cases s <;> simp only [halfPos, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma sum_ops_update_track {k : ℕ} (opsi : Fin k → Bool → Option ℕ) (j0 : Fin k)
    (pushSide : Bool) (lPush lPop : ℕ) (hnone : ∀ s : Bool, opsi j0 s = none) :
    let opsi' : Fin k → Bool → Option ℕ := fun j s =>
      if j = j0 then (if s = pushSide then some lPush else some lPop) else opsi j s
    (∑ j : Fin k, ∑ s : Bool, (opsi' j s).elim 0 (fun l => 2 ^ l)) =
      (∑ j : Fin k, ∑ s : Bool, (opsi j s).elim 0 (fun l => 2 ^ l)) +
        2 ^ lPush + 2 ^ lPop := by
  intro opsi'
  have hsplit (f : Fin k → ℕ) :
      ∑ j : Fin k, f j = f j0 + ∑ j ∈ Finset.univ.erase j0, f j :=
    (Finset.add_sum_erase _ f (Finset.mem_univ j0)).symm
  rw [hsplit, hsplit (fun j => ∑ s : Bool, (opsi j s).elim 0 (fun l => 2 ^ l))]
  have herase : ∑ j ∈ Finset.univ.erase j0, ∑ s : Bool, (opsi' j s).elim 0 (fun l => 2 ^ l) =
      ∑ j ∈ Finset.univ.erase j0, ∑ s : Bool, (opsi j s).elim 0 (fun l => 2 ^ l) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [opsi', (Finset.mem_erase.mp hj).1, ↓reduceIte]
  rw [herase]
  have hbool (f : Bool → ℕ) : ∑ s : Bool, f s = f false + f true := by
    rw [show (Finset.univ : Finset Bool) = {false, true} from by decide,
      Finset.sum_pair (by decide)]
  rw [hbool, hbool]
  cases pushSide <;>
    simp only [opsi', ↓reduceIte, hnone false, hnone true, Option.elim_none, Option.elim_some,
      Bool.false_eq_true, Bool.true_eq_false] <;> omega

/-- One non-stationary track update in `hsWorkTM.trackLoop`: pushes `curi j0` onto
`(j0, pushSide)` and pops `(j0, !pushSide)`, handling both right (`pushSide = false`) and left
(`pushSide = true`) virtual head moves uniformly. -/
private lemma trackLoop_step_move {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {input : List Bool} {cfg cfg' : Cfg k Bool State input} {q' : State}
    {cur' : Fin k → Option Bool} {moves : Fin k → SignType}
    {B : Fin k → Bool → ℕ → ZoneData} {t0_0 t1_0 : ℤ → Option (HSWorkSym k)}
    (hwt_at : ∀ j : Fin k, cfg'.workTapes j (cfg.workTapePos j) = cur' j)
    (hwt_ne : ∀ (j : Fin k) (z : ℤ), z ≠ cfg.workTapePos j →
      cfg'.workTapes j z = cfg.workTapes j z)
    {idx : ℕ} (hidx : idx < k) (pushSide : Bool)
    (hmv : moves ⟨idx, hidx⟩ = if pushSide then .neg else .pos)
    (hpos_mv : cfg'.workTapePos ⟨idx, hidx⟩ = cfg.workTapePos ⟨idx, hidx⟩ + moves ⟨idx, hidx⟩)
    {Hi : ℕ} {Bi : Fin k → Bool → ℕ → ZoneData} {curi : Fin k → Option Bool}
    {opsi : Fin k → Bool → Option ℕ} {t0i t1i : ℤ → Option (HSWorkSym k)} {sti : ℕ}
    (hrest : ∀ j s, idx ≤ j.val → Bi j s = B j s ∧ opsi j s = none)
    (hocc : ∀ j s, OccStep (fun m => (B j s m).occ) (fun m => (Bi j s m).occ) (opsi j s))
    (hcuri : ∀ j : Fin k, curi j = if j.val < idx then cfg'.workTapeSymbols j else cur' j)
    (ht0i : Tape0Rep Hi Bi t0i) (ht1i : Tape1Rep [] t1i)
    (hinvi : ∀ j s, HalfInv Hi (Bi j s))
    (hHalf : ∀ (j : Fin k) (s : Bool) (m : ℕ), evalHalf Hi (Bi j s) m =
      if j.val < idx then cfg'.workTapes j (halfPos (cfg'.workTapePos j) s m)
      else cfg.workTapes j (halfPos (cfg.workTapePos j) s m))
    (hsti : sti ≤ (12 * ∑ j : Fin k, ∑ s : Bool, (opsi j s).elim 0 (fun l => 2 ^ l)) + 18 * idx)
    (hruni : (hsWorkTM tm).runFrom
      ⟨some (.trackLoop q' cur' moves ⟨0, Nat.zero_lt_succ k⟩),
        cfg'.inputPos, t0_0, t1_0, 0, 0, cfg'.output⟩ sti =
      ⟨some (.trackLoop q' curi moves ⟨idx, by omega⟩),
        cfg'.inputPos, t0i, t1i, 0, 0, cfg'.output⟩) :
    ∃ (H' : ℕ) (B' : Fin k → Bool → ℕ → ZoneData) (cur'' : Fin k → Option Bool)
      (ops' : Fin k → Bool → Option ℕ) (t0' t1' : ℤ → Option (HSWorkSym k)) (st : ℕ),
      (∀ j s, idx + 1 ≤ j.val → B' j s = B j s ∧ ops' j s = none) ∧
      (∀ j s, OccStep (fun m => (B j s m).occ) (fun m => (B' j s m).occ) (ops' j s)) ∧
      (∀ j : Fin k, cur'' j = if j.val < idx + 1 then cfg'.workTapeSymbols j else cur' j) ∧
      Tape0Rep H' B' t0' ∧ Tape1Rep [] t1' ∧ (∀ j s, HalfInv H' (B' j s)) ∧
      (∀ (j : Fin k) (s : Bool) (m : ℕ), evalHalf H' (B' j s) m =
        if j.val < idx + 1 then cfg'.workTapes j (halfPos (cfg'.workTapePos j) s m)
        else cfg.workTapes j (halfPos (cfg.workTapePos j) s m)) ∧
      st ≤ (12 * ∑ j : Fin k, ∑ s : Bool, (ops' j s).elim 0 (fun l => 2 ^ l)) + 18 * (idx + 1) ∧
      (hsWorkTM tm).runFrom
        ⟨some (.trackLoop q' cur' moves ⟨0, Nat.zero_lt_succ k⟩),
          cfg'.inputPos, t0_0, t1_0, 0, 0, cfg'.output⟩ st =
        ⟨some (.trackLoop q' cur'' moves ⟨idx + 1, by omega⟩),
          cfg'.inputPos, t0', t1', 0, 0, cfg'.output⟩ := by
  let j0 : Fin k := ⟨idx, hidx⟩
  have hcuri_j0 : curi j0 = cur' j0 := by simp only [hcuri, j0, lt_self_iff_false, ↓reduceIte]
  have hj0_untouched : ∀ s, Bi j0 s = B j0 s ∧ opsi j0 s = none := fun s => hrest j0 s le_rfl
  have henter : (hsWorkTM tm).runFrom
      ⟨some (.trackLoop q' curi moves ⟨idx, by omega⟩),
        cfg'.inputPos, t0i, t1i, 0, 0, cfg'.output⟩ 1 =
      ⟨some (.pushing q' curi moves j0 pushSide (.pushInit (curi j0))),
        cfg'.inputPos, t0i, t1i, 0, 0, cfg'.output⟩ := by
    rw [WorkTM.runFrom, Function.iterate_one, WorkTM.step]
    cases pushSide <;>
      simp only [hsWorkTM, hidx, ↓reduceDIte, j0, hmv, Bool.false_eq_true, ↓reduceIte,
        WorkAction.apply, moveInputPos_zero, SignType.coe_zero, add_zero, Option.toList_none,
        List.append_nil]
  obtain ⟨t0p, t1p, stp, hstp, ht0p, ht1p, hpush_run⟩ :=
    shiftRun_push j0 pushSide ht0i ht1i hinvi (curi j0)
  obtain ⟨mp, hmp_le, hmp_run⟩ := hsWorkTM_run_shiftPhase tm j0 pushSide
    (.pushing q' curi moves j0 pushSide)
    (fun _ => .popping q' curi moves j0 (!pushSide) .popScan)
    (fun _ _ _ _ => rfl) cfg'.inputPos cfg'.output hpush_run
  set resP := pushHalf Hi (Bi j0 pushSide) (curi j0)
  set Bp := updateTrack Bi j0 pushSide resP.2
  obtain ⟨hinvP, hoccP, hevalP⟩ := pushHalf_spec (hinvi j0 pushSide) (curi j0)
  have hinvBp : ∀ j s, HalfInv resP.1 (Bp j s) := by
    intro j s
    simp only [Bp, updateTrack]
    split_ifs with hs
    · rcases hs with ⟨rfl, rfl⟩; exact hinvP
    · refine ⟨(hinvi j s).wellSized, fun m hm => (hinvi j s).above m ?_⟩
      have : Hi ≤ resP.1 := by dsimp only [resP, pushHalf]; split_ifs <;> omega
      omega
  obtain ⟨t0q, t1q, stq, hstq, ht0q, ht1q, hpop_run⟩ :=
    shiftRun_pop j0 (!pushSide) ht0p ht1p hinvBp
  obtain ⟨mq, hmq_le, hmq_run⟩ := hsWorkTM_run_shiftPhase tm j0 (!pushSide)
    (.popping q' curi moves j0 (!pushSide))
    (fun newSym => .trackLoop q' (Function.update curi j0 newSym) moves ⟨idx + 1, by omega⟩)
    (fun _ _ _ _ => rfl) cfg'.inputPos cfg'.output hpop_run
  set resQ := popHalf resP.1 (Bp j0 (!pushSide))
  set Bq := updateTrack Bp j0 (!pushSide) resQ.2
  obtain ⟨hinvQ, hoccQ, hresQ1, hevalQ⟩ := popHalf_spec (hinvBp j0 (!pushSide))
  have hinvBq : ∀ j s, HalfInv resP.1 (Bq j s) := by
    intro j s
    simp only [Bq, updateTrack]
    split_ifs with hs
    · rcases hs with ⟨rfl, rfl⟩; exact hinvQ
    · exact hinvBp j s
  have heval_raise : ∀ (j : Fin k) (s : Bool) (m : ℕ),
      evalHalf resP.1 (Bi j s) m = evalHalf Hi (Bi j s) m := by
    intro j s m
    dsimp only [resP, pushHalf]
    split_ifs
    · exact evalHalf_succ_of_above (hinvi j s) m
    · rfl
  have hBp_pop : Bp j0 (!pushSide) = Bi j0 (!pushSide) := by
    cases pushSide <;> simp only [Bp, updateTrack, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, and_false, ↓reduceIte]
  let opsi' : Fin k → Bool → Option ℕ := fun j s =>
    if j = j0 then
      if s = pushSide then some (pushLevel Hi (Bi j0 pushSide))
      else some (popLevel resP.1 (Bp j0 (!pushSide)))
    else opsi j s
  have hsum_ops := sum_ops_update_track opsi j0 pushSide
    (pushLevel Hi (Bi j0 pushSide)) (popLevel resP.1 (Bp j0 (!pushSide)))
    (fun s => (hj0_untouched s).2)
  have hpos_j0 : cfg'.workTapePos j0 = cfg.workTapePos j0 + if pushSide then -1 else 1 := by
    rw [hpos_mv, hmv]
    cases pushSide with
    | false =>
      simp only [j0, Bool.false_eq_true, ↓reduceIte, SignType.pos_eq_one, SignType.coe_one]
    | true =>
      simp only [j0, ↓reduceIte, SignType.neg_eq_neg_one, SignType.coe_neg_one]
  refine ⟨resP.1, Bq, Function.update curi j0 resQ.1, opsi', t0q, t1q,
    sti + (1 + (mp + mq)), ?_, ?_, ?_, ht0q, ht1q, hinvBq, ?_, ?_, ?_⟩
  · intro j s hj
    have hne : j ≠ j0 := fun h => by subst h; simp only [j0] at hj; omega
    exact ⟨by
        simp only [Bq, Bp, updateTrack, hne, false_and, ↓reduceIte]
        exact (hrest j s (by omega)).1,
      by simp only [opsi', hne, ↓reduceIte]; exact (hrest j s (by omega)).2⟩
  · intro j s
    by_cases hje : j = j0
    · subst hje
      by_cases hs : s = pushSide
      · subst hs
        have hBq_p : Bq j0 s = resP.2 := by
          cases s <;> simp only [Bq, Bp, updateTrack, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, ↓reduceIte]
        rw [hBq_p]
        simp only [opsi', ↓reduceIte]
        rwa [← (hj0_untouched s).1]
      · have hs' : s = !pushSide := by cases s <;> cases pushSide <;> simp_all
        subst hs'
        have hBq_q : Bq j0 (!pushSide) = resQ.2 := by
          simp only [Bq, updateTrack, and_self, ↓reduceIte]
        rw [hBq_q]
        simp only [opsi', hs, ↓reduceIte]
        have heq : B j0 (!pushSide) = Bp j0 (!pushSide) :=
          (hj0_untouched (!pushSide)).1.symm.trans hBp_pop.symm
        rw [heq]
        exact hoccQ
    · have hBq_o : Bq j s = Bi j s := by
        simp only [Bq, Bp, updateTrack, hje, false_and, ↓reduceIte]
      simpa only [hBq_o, opsi', hje, ↓reduceIte] using hocc j s
  · intro j
    by_cases hje : j = j0
    · subst hje
      simp only [Function.update_self, j0, Nat.lt_succ_self, ↓reduceIte, Cfg.workTapeSymbols]
      rw [hresQ1, hBp_pop, heval_raise, hHalf j0 (!pushSide) 0]
      simp only [j0, lt_self_iff_false, ↓reduceIte]
      have hcoord : cfg'.workTapePos j0 = halfPos (cfg.workTapePos j0) (!pushSide) 0 := by
        cases pushSide with
        | false =>
          simp only [halfPos, hpos_j0, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Nat.cast_zero, add_zero]
        | true =>
          simp only [halfPos, hpos_j0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Nat.cast_zero, sub_zero]
          ring
      rw [hcoord]
      exact (hwt_ne j0 _ (halfPos_ne _ _ _)).symm
    · rw [Function.update_of_ne hje, hcuri j]
      have hiff : j.val < idx + 1 ↔ j.val < idx := by
        have : j.val ≠ idx := fun h => hje (Fin.ext h)
        omega
      simp only [hiff]
  · intro j s m
    by_cases hje : j = j0
    · subst hje
      by_cases hs : s = pushSide
      · subst hs
        have hBq_p : Bq j0 s = resP.2 := by
          cases s <;> simp only [Bq, Bp, updateTrack, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, ↓reduceIte]
        rw [hBq_p, hevalP]
        cases m with
        | zero =>
          rw [ite_eq_left rfl, hcuri_j0]
          simp only [j0, Nat.lt_succ_self, ↓reduceIte]
          have hcoord : halfPos (cfg'.workTapePos j0) s 0 = cfg.workTapePos j0 := by
            cases s <;>
              simp only [halfPos, hpos_j0, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
                add_zero, sub_zero] <;> ring
          rw [hcoord]
          exact (hwt_at j0).symm
        | succ m =>
          simp only [j0, Nat.lt_succ_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, Nat.add_sub_cancel]
          rw [hHalf j0 s m]
          simp only [j0, lt_self_iff_false, ↓reduceIte]
          have hcoord : halfPos (cfg'.workTapePos j0) s (m + 1) =
              halfPos (cfg.workTapePos j0) s m := by
            cases s <;>
              simp only [halfPos, hpos_j0, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
          rw [hcoord]
          exact (hwt_ne j0 _ (halfPos_ne _ _ _)).symm
      · have hs' : s = !pushSide := by cases s <;> cases pushSide <;> simp_all
        subst hs'
        have hBq_q : Bq j0 (!pushSide) = resQ.2 := by
          simp only [Bq, updateTrack, and_self, ↓reduceIte]
        rw [hBq_q, hevalQ, hBp_pop, heval_raise, hHalf j0 (!pushSide) (m + 1)]
        simp only [j0, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false]
        have hcoord : halfPos (cfg'.workTapePos j0) (!pushSide) m =
            halfPos (cfg.workTapePos j0) (!pushSide) (m + 1) := by
          cases pushSide <;>
            simp only [halfPos, hpos_j0, Bool.not_false, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] <;> push_cast <;> ring
        rw [hcoord]
        exact (hwt_ne j0 _ (halfPos_ne _ _ _)).symm
    · have hBq_o : Bq j s = Bi j s := by
        simp only [Bq, Bp, updateTrack, hje, false_and, ↓reduceIte]
      rw [hBq_o, heval_raise, hHalf j s m]
      have hiff : j.val < idx + 1 ↔ j.val < idx := by
        have : j.val ≠ idx := fun h => hje (Fin.ext h)
        omega
      simp only [hiff]
  · rw [hsum_ops]; omega
  · rw [WorkTM.runFrom_add, hruni, WorkTM.runFrom_add, henter, WorkTM.runFrom_add, hmp_run,
      hmq_run]

/-- Single simulated step of `tm` on `hsWorkTM tm`: updates `(H, B)` with at most one `OccStep`
per half-tape `(j, side)`, taking time proportional to `∑ (j, side), 2 ^ opLevel`. -/
private lemma hsWorkTM_sim_step {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {input : List Bool} {cfg : Cfg k Bool State input}
    {wcfg : WorkCfg (HSWorkSym k) (HSState k State) input}
    {H : ℕ} {B : Fin k → Bool → ℕ → ZoneData}
    (hrel : HSRel cfg wcfg H B) :
    ∃ (H' : ℕ) (B' : Fin k → Bool → ℕ → ZoneData) (ops : Fin k → Bool → Option ℕ) (steps : ℕ),
      (∀ j s, OccStep (fun m => (B j s m).occ) (fun m => (B' j s m).occ) (ops j s)) ∧
      steps ≤ (12 * ∑ j : Fin k, ∑ s : Bool, (ops j s).elim 0 (fun l => 2 ^ l)) + (18 * k + 3) ∧
      HSRel (tm.step cfg) ((hsWorkTM tm).runFrom wcfg steps) H' B' := by
  cases hq : cfg.state with
  | none =>
    refine ⟨H, B, fun _ _ => none, 0, fun _ _ => .nop rfl, by omega, ?_⟩
    rw [step_of_halt hq]
    exact hrel
  | some q =>
    have hsome : cfg.state.isSome = true := by simp only [hq, Option.isSome_some]
    have hinp : wcfg.inputSymbol = cfg.inputSymbol :=
      (cfg_inputSymbol_eq_work wcfg cfg hrel.inputPos.symm).symm
    set a := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    set cur' : Fin k → Option Bool := fun j =>
      match (a.workTapes j).1 with
      | none => cfg.workTapeSymbols j
      | some v => v
    set moves : Fin k → SignType := fun j => (a.workTapes j).2
    have hstep_cfg : tm.step cfg = a.apply cfg := step_of_state hq
    have hdisp : (hsWorkTM tm).runFrom wcfg 1 =
        ⟨a.state.map fun q' => .trackLoop q' cur' moves ⟨0, Nat.zero_lt_succ k⟩,
          moveInputPos cfg.inputPos a.inputTape,
          wcfg.tape0, wcfg.tape1, 0, 0, cfg.output ++ a.output.toList⟩ := by
      rw [WorkTM.runFrom, Function.iterate_one, WorkTM.step]
      have hst : wcfg.state = some (.dispatch q cfg.workTapeSymbols) := by
        rw [hrel.state, hq]; rfl
      rw [hst, hinp]
      simp [hsWorkTM, WorkAction.apply, hrel.inputPos, hrel.pos0, hrel.pos1, hrel.output,
        a, cur', moves]
    cases ha_st : a.state with
    | none =>
      refine ⟨H, B, fun _ _ => none, 1, fun _ _ => .nop rfl, by omega, ?_⟩
      rw [hdisp, ha_st, hstep_cfg]
      refine ⟨by simp [Action.apply, ha_st], rfl, rfl, rfl, rfl, hrel.t0rep, hrel.t1rep,
        hrel.hinv, fun hs => by simp [Action.apply, ha_st] at hs,
        fun hs => by simp [Action.apply, ha_st] at hs⟩
    | some q' =>
      let cfg' := a.apply cfg
      have hwt_at : ∀ j : Fin k, cfg'.workTapes j (cfg.workTapePos j) = cur' j := by
        intro j
        simp only [cfg', Action.apply_workTapes, cur', Cfg.workTapeSymbols]
        cases (a.workTapes j).1 <;> simp
      have hwt_ne : ∀ (j : Fin k) (z : ℤ), z ≠ cfg.workTapePos j →
          cfg'.workTapes j z = cfg.workTapes j z := by
        intro j z hz
        simp only [cfg', Action.apply_workTapes]
        cases (a.workTapes j).1 <;> simp [Function.update_of_ne hz]
      have hloop : ∀ (idx : ℕ) (hidx : idx ≤ k),
          ∃ (Hi : ℕ) (Bi : Fin k → Bool → ℕ → ZoneData) (curi : Fin k → Option Bool)
            (opsi : Fin k → Bool → Option ℕ) (t0i t1i : ℤ → Option (HSWorkSym k)) (st : ℕ),
            (∀ j s, idx ≤ j.val → Bi j s = B j s ∧ opsi j s = none) ∧
            (∀ j s, OccStep (fun m => (B j s m).occ) (fun m => (Bi j s m).occ) (opsi j s)) ∧
            (∀ j : Fin k, curi j = if j.val < idx then cfg'.workTapeSymbols j else cur' j) ∧
            Tape0Rep Hi Bi t0i ∧ Tape1Rep [] t1i ∧ (∀ j s, HalfInv Hi (Bi j s)) ∧
            (∀ (j : Fin k) (s : Bool) (m : ℕ), evalHalf Hi (Bi j s) m =
              if j.val < idx then cfg'.workTapes j (halfPos (cfg'.workTapePos j) s m)
              else cfg.workTapes j (halfPos (cfg.workTapePos j) s m)) ∧
            st ≤ (12 * ∑ j : Fin k, ∑ s : Bool, (opsi j s).elim 0 (fun l => 2 ^ l)) + 18 * idx ∧
            (hsWorkTM tm).runFrom
              ⟨some (.trackLoop q' cur' moves ⟨0, Nat.zero_lt_succ k⟩),
                cfg'.inputPos, wcfg.tape0, wcfg.tape1, 0, 0, cfg'.output⟩ st =
              ⟨some (.trackLoop q' curi moves ⟨idx, by omega⟩),
                cfg'.inputPos, t0i, t1i, 0, 0, cfg'.output⟩ := by
        intro idx
        induction idx with
        | zero =>
          intro _
          refine ⟨H, B, cur', fun _ _ => none, wcfg.tape0, wcfg.tape1, 0,
            fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => .nop rfl,
            fun _ => by simp only [Nat.not_lt_zero, ↓reduceIte], hrel.t0rep, hrel.t1rep, hrel.hinv,
            fun j s m => by
              cases s
              · simpa only [Nat.not_lt_zero, ↓reduceIte, halfPos, Bool.false_eq_true] using
                  hrel.tapeLeft hsome j m
              · simpa only [Nat.not_lt_zero, ↓reduceIte, halfPos] using hrel.tapeRight hsome j m,
            by simp, rfl⟩
        | succ idx ih =>
          intro hidx
          obtain ⟨Hi, Bi, curi, opsi, t0i, t1i, sti, hrest, hocc, hcuri, ht0i, ht1i, hinvi,
            hHalf, hsti, hruni⟩ := ih (by omega)
          let j0 : Fin k := ⟨idx, hidx⟩
          have hmv_eq : cfg'.workTapePos j0 = cfg.workTapePos j0 + moves j0 := rfl
          cases hmv : moves j0 with
          | zero =>
            have hstep1 : (hsWorkTM tm).runFrom
                ⟨some (.trackLoop q' curi moves ⟨idx, by omega⟩),
                  cfg'.inputPos, t0i, t1i, 0, 0, cfg'.output⟩ 1 =
                ⟨some (.trackLoop q' curi moves ⟨idx + 1, by omega⟩),
                  cfg'.inputPos, t0i, t1i, 0, 0, cfg'.output⟩ := by
              rw [WorkTM.runFrom, Function.iterate_one, WorkTM.step]
              have hlt_k : idx < k := hidx
              simp only [hsWorkTM, hlt_k, ↓reduceDIte, j0, hmv, WorkAction.apply,
                moveInputPos_zero, SignType.coe_zero, add_zero, Option.toList_none, List.append_nil]
            have hpos_j0 : cfg'.workTapePos j0 = cfg.workTapePos j0 := by
              rw [hmv_eq, hmv]
              simp only [SignType.zero_eq_zero, SignType.coe_zero, add_zero]
            refine ⟨Hi, Bi, curi, opsi, t0i, t1i, sti + 1,
              fun j s hj => hrest j s (by omega), hocc, fun j => ?_,
              ht0i, ht1i, hinvi, fun j s m => ?_, by omega, ?_⟩
            · rw [hcuri j]
              by_cases hje : j.val = idx
              · have : j = j0 := Fin.ext hje
                subst this
                simp only [j0, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false,
                  Cfg.workTapeSymbols, hpos_j0, hwt_at]
              · simp only [show j.val < idx + 1 ↔ j.val < idx by omega]
            · rw [hHalf j s m]
              by_cases hje : j.val = idx
              · have : j = j0 := Fin.ext hje
                subst this
                simp only [j0, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, hpos_j0]
                exact (hwt_ne j0 _ (halfPos_ne _ _ _)).symm
              · simp only [show j.val < idx + 1 ↔ j.val < idx by omega]
            · rw [WorkTM.runFrom_add, hruni, hstep1]
          | pos =>
            exact trackLoop_step_move tm hwt_at hwt_ne hidx false hmv hmv_eq
              hrest hocc hcuri ht0i ht1i hinvi hHalf hsti hruni
          | neg =>
            exact trackLoop_step_move tm hwt_at hwt_ne hidx true hmv hmv_eq
              hrest hocc hcuri ht0i ht1i hinvi hHalf hsti hruni
      obtain ⟨Hk, Bk, curk, opsk, t0k, t1k, stk, -, hocck, hcurk, ht0k, ht1k, hinvk, hHalfk,
        hstk, hrunk⟩ := hloop k le_rfl
      have hcurk_eq : curk = cfg'.workTapeSymbols := funext fun j => by
        simpa only [j.isLt, ↓reduceIte] using hcurk j
      have hexit : (hsWorkTM tm).runFrom
          ⟨some (.trackLoop q' curk moves ⟨k, Nat.lt_succ_self k⟩),
            cfg'.inputPos, t0k, t1k, 0, 0, cfg'.output⟩ 1 =
          ⟨some (.dispatch q' cfg'.workTapeSymbols),
            cfg'.inputPos, t0k, t1k, 0, 0, cfg'.output⟩ := by
        rw [WorkTM.runFrom, Function.iterate_one, WorkTM.step]
        simp [hsWorkTM, hcurk_eq, WorkAction.apply]
      refine ⟨Hk, Bk, opsk, 1 + (stk + 1), hocck, by omega, ?_⟩
      rw [WorkTM.runFrom_add, hdisp, ha_st, Option.map_some, WorkTM.runFrom_add,
        show moveInputPos cfg.inputPos a.inputTape = cfg'.inputPos from rfl,
        show cfg.output ++ a.output.toList = cfg'.output from rfl, hrunk, hexit, hstep_cfg]
      refine ⟨by simp [cfg', Action.apply, ha_st], rfl, rfl, rfl, rfl, ht0k, ht1k, hinvk,
        fun _ j m => by
          simpa only [j.isLt, ↓reduceIte, halfPos, Bool.false_eq_true] using hHalfk j false m,
        fun _ j m => by
          simpa only [j.isLt, ↓reduceIte, halfPos] using hHalfk j true m⟩

/-- Simulation trajectory state at step `t` of `tm`: high-water mark `H`, zone table `B`, total
simulator step count `tot`, and invariant witness `HSRel`. -/
private structure SimTraj {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (input : List Bool) (t : ℕ) where
  H : ℕ
  B : Fin k → Bool → ℕ → ZoneData
  tot : ℕ
  rel : HSRel (tm.runFrom (tm.initCfg input) t)
    ((hsWorkTM tm).runFrom (WorkCfg.init (hsWorkTM tm).q₀ input) tot) H B

/-- One bundled transition along `SimTraj`, pairing the next trajectory state with its occupancy
operations and per-step simulator time bound. -/
private structure SimStep {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (input : List Bool) (t : ℕ) (p : SimTraj tm input t) where
  next : SimTraj tm input (t + 1)
  ops : Fin k → Bool → Option ℕ
  st : ℕ
  occ : ∀ j s, OccStep (fun m => (p.B j s m).occ) (fun m => (next.B j s m).occ) (ops j s)
  st_le : st ≤ (12 * ∑ j : Fin k, ∑ s : Bool, (ops j s).elim 0 (fun l => 2 ^ l)) + (18 * k + 3)
  tot_eq : next.tot = p.tot + st

/-- Multi-step simulation of `tm` on `hsWorkTM tm` with amortized `O(T log T)` total time. -/
private theorem hsWorkTM_sim_run {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (input : List Bool) (T : ℕ) :
    ∃ (steps : ℕ) (H : ℕ) (B : Fin k → Bool → ℕ → ZoneData),
      steps ≤ (24 * k + 18 * k + 3) * ((T + 1) * (Nat.log2 (T + 2) + 1)) ∧
      HSRel (tm.runFrom (tm.initCfg input) T)
        ((hsWorkTM tm).runFrom (WorkCfg.init (hsWorkTM tm).q₀ input) steps) H B := by
  let nextStep (t : ℕ) (p : SimTraj tm input t) : SimStep tm input t p :=
    Classical.choice (by
      obtain ⟨H', B', ops, st, hocc, hst, hrel⟩ := hsWorkTM_sim_step tm p.rel
      exact ⟨{
        next := ⟨H', B', p.tot + st, by rwa [runFrom_succ, WorkTM.runFrom_add]⟩
        ops := ops, st := st, occ := hocc, st_le := hst, tot_eq := rfl }⟩)
  let traj : (t : ℕ) → SimTraj tm input t :=
    Nat.rec ⟨0, fun _ _ m => blankZone m, 0, hsRel_init tm input⟩
      (fun t ih => (nextStep t ih).next)
  let stepAt (t : ℕ) : SimStep tm input t (traj t) := nextStep t (traj t)
  have htot_eq : ∀ n, (traj n).tot = ∑ t ∈ Finset.range n, (stepAt t).st := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, (stepAt n).tot_eq, ih]
  have hsum_st : ∑ t ∈ Finset.range T, (stepAt t).st ≤
      (24 * k + 18 * k + 3) * ((T + 1) * (Nat.log2 (T + 2) + 1)) := by
    have h1 : ∑ t ∈ Finset.range T, (stepAt t).st ≤
        ∑ t ∈ Finset.range T,
          ((12 * ∑ j : Fin k, ∑ s : Bool, ((stepAt t).ops j s).elim 0 (fun l => 2 ^ l)) +
            (18 * k + 3)) :=
      Finset.sum_le_sum fun t _ => (stepAt t).st_le
    have h2 : ∑ t ∈ Finset.range T,
          ∑ j : Fin k, ∑ s : Bool, ((stepAt t).ops j s).elim 0 (fun l => 2 ^ l) ≤
        2 * k * (T * (Nat.log2 T + 1)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin k,
          ∑ t ∈ Finset.range T, ∑ s : Bool, ((stepAt t).ops j s).elim 0 (fun l => 2 ^ l) ≤
            2 * (T * (Nat.log2 T + 1)) := by
        intro j
        rw [Finset.sum_comm]
        have hside : ∀ s : Bool,
            ∑ t ∈ Finset.range T, ((stepAt t).ops j s).elim 0 (fun l => 2 ^ l) ≤
              T * (Nat.log2 T + 1) := fun s =>
          sum_two_pow_le_mul_log2
            (occ := fun t m => ((traj t).B j s m).occ)
            (op := fun t => (stepAt t).ops j s)
            (fun _ => rfl) (fun t => (stepAt t).occ j s) T
        calc ∑ s : Bool, ∑ t ∈ Finset.range T, ((stepAt t).ops j s).elim 0 (fun l => 2 ^ l)
            ≤ ∑ _s : Bool, T * (Nat.log2 T + 1) := Finset.sum_le_sum fun s _ => hside s
          _ = 2 * (T * (Nat.log2 T + 1)) := by simp
      calc ∑ j : Fin k, ∑ t ∈ Finset.range T,
            ∑ s : Bool, ((stepAt t).ops j s).elim 0 (fun l => 2 ^ l)
          ≤ ∑ _j : Fin k, 2 * (T * (Nat.log2 T + 1)) := Finset.sum_le_sum fun j _ => hinner j
        _ = 2 * k * (T * (Nat.log2 T + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            change k * (2 * (T * (Nat.log2 T + 1))) = _
            ring
    have hlog : Nat.log2 T ≤ Nat.log2 (T + 2) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by omega)
    have hT_le : T * (Nat.log2 T + 1) ≤ (T + 1) * (Nat.log2 (T + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hT_lin : T ≤ (T + 1) * (Nat.log2 (T + 2) + 1) :=
      (Nat.le_succ T).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range] at h1
    change _ ≤ _ + T * (18 * k + 3) at h1
    nlinarith
  exact ⟨(traj T).tot, (traj T).H, (traj T).B, (htot_eq T).symm ▸ hsum_st, (traj T).rel⟩

end HennieStearns

/-! ### Section 5: Public Hennie–Stearns two-work-tape simulation theorems -/

/-- **Hennie–Stearns (1966) two-work-tape simulation (run-level)**: every deterministic
`k`-work-tape binary multi-tape Turing machine with finitely many states is simulated by a
canonical `2`-work-tape binary multi-tape Turing machine with time overhead
`C * ((T + 1) * (Nat.log2 (T + 2) + 1))`, preserving halting and output [HennieStearns1966]
(used in the proof of [AroraBarak09, Theorem 1.9]). -/
theorem exists_twoWorkTape_runFrom {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ (State₂ : Type) (_ : Fintype State₂) (tm₂ : MultiTapeTM 2 Bool State₂) (C : ℕ),
      ∀ (x : List Bool) (T : ℕ),
        (tm.runFrom (tm.initCfg x) T).Halted →
        let T₂ := C * ((T + 1) * (Nat.log2 (T + 2) + 1))
        (tm₂.runFrom (tm₂.initCfg x) T₂).Halted ∧
        (tm₂.runFrom (tm₂.initCfg x) T₂).output = (tm.runFrom (tm.initCfg x) T).output := by
  have : Fintype State := Fintype.ofFinite State
  let M := HennieStearns.hsWorkTM tm
  let tm₂ := HennieStearns.compileBinary M
  let B := HennieStearns.blockWidth (HennieStearns.HSWorkSym k)
  let C := 3 * B * (24 * k + 18 * k + 3)
  refine ⟨HennieStearns.BinState (HennieStearns.HSWorkSym k) (HennieStearns.HSState k State),
    inferInstance, tm₂, C, fun x T hhalt => ?_⟩
  intro T₂
  obtain ⟨steps, H, Bst, hsteps, hrel⟩ := HennieStearns.hsWorkTM_sim_run tm x T
  have hwhalt : (M.runFrom (HennieStearns.WorkCfg.init M.q₀ x) steps).state = none := by
    rw [hrel.state, show (tm.runFrom (tm.initCfg x) T).state = none from hhalt]
    rfl
  have hbin := HennieStearns.compileBinary_runFrom M x steps
  have hbhalt : (tm₂.runFrom (tm₂.initCfg x) (3 * B * steps)).Halted := by
    change (tm₂.runFrom (tm₂.initCfg x) (3 * B * steps)).state = none
    rw [hbin.state, hwhalt]
    rfl
  have hle : 3 * B * steps ≤ T₂ := by
    calc 3 * B * steps ≤ 3 * B * ((24 * k + 18 * k + 3) * ((T + 1) * (Nat.log2 (T + 2) + 1))) :=
          Nat.mul_le_mul_left _ hsteps
      _ = T₂ := by simp only [T₂, C]; ring
  rw [runFrom_eq_of_halt tm₂ (tm₂.initCfg x) hle hbhalt]
  exact ⟨hbhalt, hbin.output.trans hrel.output⟩

/-- **Hennie–Stearns (1966) two-work-tape simulation (`ComputesInTimeAndSpace`)**: any
`k`-work-tape binary machine `tm` is simulated by a `2`-work-tape binary machine `tm₂` with
time and space `C * ((t + 1) * (Nat.log2 (t + 2) + 1))` [HennieStearns1966]. -/
theorem exists_twoWorkTape_computesInTimeAndSpace {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ (State₂ : Type) (_ : Fintype State₂) (tm₂ : MultiTapeTM 2 Bool State₂) (C : ℕ),
      ∀ {x out : List Bool} {t s : ℕ},
        tm.ComputesInTimeAndSpace x out t s →
        tm₂.ComputesInTimeAndSpace x out
          (C * ((t + 1) * (Nat.log2 (t + 2) + 1)))
          (C * ((t + 1) * (Nat.log2 (t + 2) + 1))) := by
  obtain ⟨State₂, hfin, tm₂, C₀, hsim⟩ := exists_twoWorkTape_runFrom tm
  refine ⟨State₂, hfin, tm₂, 2 * (C₀ + 1) + 2, fun {x out t s} hcomp => ?_⟩
  obtain ⟨hhalt, hout⟩ := hcomp.runFrom_of_le le_rfl
  obtain ⟨h2halt, h2out⟩ := hsim x t hhalt
  set W := (t + 1) * (Nat.log2 (t + 2) + 1)
  have hW1 : 1 ≤ W := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos _)
  have hC0_le : C₀ * W ≤ (2 * (C₀ + 1) + 2) * W := Nat.mul_le_mul_right W (by omega)
  have hrun_eq := runFrom_eq_of_halt tm₂ (tm₂.initCfg x) hC0_le h2halt
  have h2halt' : (tm₂.runFrom (tm₂.initCfg x) ((2 * (C₀ + 1) + 2) * W)).Halted := by
    rw [hrun_eq]; exact h2halt
  have h2out' : (tm₂.runFrom (tm₂.initCfg x) ((2 * (C₀ + 1) + 2) * W)).output = out := by
    rw [hrun_eq, h2out, hout]
  refine ⟨⟨_, h2halt', h2out'⟩, runsInTime_of_halted h2halt',
    runsInSpace_of_halted h2halt (by
      have hsp := (MultiTapeNTM.RunPath.ofDeterministic tm₂ (tm₂.initCfg x)
        (C₀ * W)).space_le_mul_time_add_one
      have htime : (MultiTapeNTM.RunPath.ofDeterministic tm₂ (tm₂.initCfg x)
        (C₀ * W)).time = C₀ * W := rfl
      rw [htime] at hsp
      have hmul : 2 * (C₀ * W + 1) ≤ (2 * (C₀ + 1) + 2) * W := by nlinarith
      exact hsp.trans hmul)⟩

/-- **Hennie–Stearns (1966) two-work-tape simulation (`ComputesFunInTimeAndSpace`)**: lifts the
`O(t log t)` two-work-tape simulation to any encoded function computation [HennieStearns1966]. -/
theorem exists_twoWorkTape_computesFunInTimeAndSpace {k : ℕ} {State : Type} [Finite State]
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (tm : MultiTapeTM k Bool State) (h : tm.ComputesFunInTimeAndSpace encIn encOut f t s) :
    ∃ (State₂ : Type) (_ : Fintype State₂) (tm₂ : MultiTapeTM 2 Bool State₂) (C : ℕ),
      tm₂.ComputesFunInTimeAndSpace encIn encOut f
        (fun a => C * ((t a + 1) * (Nat.log2 (t a + 2) + 1)))
        (fun a => C * ((t a + 1) * (Nat.log2 (t a + 2) + 1))) := by
  obtain ⟨State₂, hfin, tm₂, C, hsim⟩ := exists_twoWorkTape_computesInTimeAndSpace tm
  exact ⟨State₂, hfin, tm₂, C, fun a => hsim (h a)⟩

end Turing.MultiTapeTM


