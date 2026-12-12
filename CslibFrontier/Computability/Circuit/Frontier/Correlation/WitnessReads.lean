/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# How accepting multiplicities force witness reads

One input with few accepting witnesses forces the verifier to read nearly the entire
hidden suffix. This saves a term in the cycle rank, even if other inputs have many witnesses.

## Main results

* `Cslib.Circuits.Frontier.two_pow_unread_le_ncard_witnesses` varies unread hidden inputs.
* `Cslib.Circuits.Frontier.cycleRank_add_visible_add_hidden_le_of_few_witnesses`
  bounds the cycle rank from one nonempty fiber.
* `Cslib.Circuits.Frontier.correlation_or_cycleRank_of_witnessTail` charges the remaining
  case to the average binomial tail.
-/

public section
namespace Cslib.Circuits.Frontier
open Set

variable {σ : Signature} {n k : ℕ} (c : Circuit σ (n + k) 1)
  (I : Interpretation σ Bool) (Acc : Set Bool)

/-- Varying an unread suffix coordinate preserves acceptance, independently for each bit. -/
theorem two_pow_unread_le_ncard_witnesses (x : Fin n → Bool) (y : Fin k → Bool)
    (hy : c.eval I (Fin.append x y) 0 ∈ Acc) :
    2 ^ (Fin.natAdd n ⁻¹' (Compiler.network c I fun _ => Acc).read)ᶜ.ncard ≤
      {z : Fin k → Bool | c.eval I (Fin.append x z) 0 ∈ Acc}.ncard := by
  classical
  let N := Compiler.network c I fun _ => Acc
  let U := (Fin.natAdd n ⁻¹' N.read)ᶜ
  let f (a : U → Bool) (i : Fin k) := if h : i ∈ U then a ⟨i, h⟩ else y i
  have hi : Function.Injective f := by
    intro a b h
    funext i
    simpa only [f, dite_eq_left i.property] using congrFun h i.val
  have hc : (univ : Set (U → Bool)).ncard = 2 ^ U.ncard := by
    rw [ncard_univ, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  rw [← hc]
  refine Set.ncard_le_ncard_of_injOn f ?_ hi.injOn
  intro a _
  have h : Fin.append x y ∈ N.accepted := by
    rw [show N.accepted = _ from accepted_network_eq_eval I Acc c]
    exact hy
  have h' : Fin.append x (f a) ∈ N.accepted := by
    refine (N.dependsOn_read (x := Fin.append x y) (y := Fin.append x (f a)) ?_).mp h
    intro i
    induction i using Fin.addCases with
    | left j => intro; simp only [Fin.append_left]
    | right j =>
      intro hj
      have hn : j ∉ U := fun hu => hu hj
      simp only [Fin.append_right, f, dite_eq_right hn]
  rw [show N.accepted = _ from accepted_network_eq_eval I Acc c] at h'
  exact h'

/-- From a single accepting fiber of size at most `d`, all but at most `⌊log₂ d⌋` hidden bits
are read. With fan-in two their reads decrease the cycle-rank budget one for one. -/
theorem cycleRank_add_visible_add_hidden_le_of_few_witnesses (hfan : c.FanInAtMost 2)
    (x : Fin n → Bool) (y : Fin k → Bool) (hy : c.eval I (Fin.append x y) 0 ∈ Acc)
    {d : ℕ} (hd : {z : Fin k → Bool | c.eval I (Fin.append x z) 0 ∈ Acc}.ncard ≤ d) :
    (Compiler.graph c).cycleRank +
      (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard + k ≤
        c.multiarySize + 1 + Nat.log 2 d := by
  let R := (Compiler.network c I fun _ => Acc).read
  let V := Fin.castAdd k ⁻¹' R
  let H := Fin.natAdd n ⁻¹' R
  have hlow : Hᶜ.ncard ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide)
    ((two_pow_unread_le_ncard_witnesses c I Acc x y hy).trans hd)
  have hdis : Disjoint (Fin.castAdd k '' V) (Fin.natAdd n '' H) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, he⟩
    have h := congrArg Fin.val he
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  have hu : V.ncard + H.ncard ≤ R.ncard := by
    rw [← ncard_image_of_injective V (Fin.castAdd_injective n k),
      ← ncard_image_of_injective H (Fin.natAdd_injective k n), ← ncard_union_eq hdis]
    exact ncard_le_ncard (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _))
  have hv : (Compiler.hiddenNetwork c I fun _ => Acc).read = V := by
    ext i
    simp [Compiler.hiddenNetwork, Network.read_hide, Network.read_reindex, V, R]
  have hc : (Compiler.graph c).cycleRank + R.ncard ≤ c.multiarySize + 1 := by
    simpa using Compiler.cycleRank_add_ncard_read_le_multiarySize I (fun _ => Acc)
      hfan (Compiler.connected c)
  have hh : H.ncard + Hᶜ.ncard = k := (ncard_add_ncard_compl H).trans (Nat.card_fin k)
  rw [hv]
  omega

private theorem abs_correlation_le_bias_add_of_high_counts (S : Set (Fin n → Bool))
    (T : Set (Fin n → Bool)) (a : (Fin n → Bool) → ℕ) (d : ℕ)
    (ha : ∀ x ∈ T, d < a x) {δ : ℝ}
    (ht : (∑ x, ((a x - 1).choose d : ℝ)) ≤ δ * 2 ^ n) :
    |correlation S T| ≤ |correlation S ∅| + 2 * δ := by
  classical
  have h : |correlation S T - correlation S ∅| ≤ 2 * δ := by
    let N := Fintype.card (Fin n → Bool)
    have hn : N = 2 ^ n := by simp [N, Fintype.card_bool]
    have hp : (0 : ℝ) < N := by rw [hn]; positivity
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, correlation_mul_card_eq_sum,
      correlation_mul_card_eq_sum, ← Finset.sum_sub_distrib, mul_assoc, hn, Nat.cast_pow,
      Nat.cast_ofNat]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ T
    · have hh : 1 ≤ (a x - 1).choose d :=
        Nat.choose_pos (show d ≤ a x - 1 by have := ha x hx; omega)
      by_cases hs : x ∈ S <;> norm_num [hx, hs] <;> exact hh
    · simp [hx]
  exact (abs_sub_abs_le_abs_sub (correlation S T) (correlation S ∅)).trans h |>
    sub_le_iff_le_add'.mp

/-- Any target either has correlation at most its bias plus twice the average
binomial tail, or all but `⌊log₂ d⌋` witness bits count against the cycle budget.
No pointwise ambiguity bound is required. -/
theorem correlation_or_cycleRank_of_witnessTail (hfan : c.FanInAtMost 2)
    (S : Set (Fin n → Bool)) (d : ℕ) {δ : ℝ}
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n) :
    |correlation S {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        |correlation S ∅| + 2 * δ ∨
      (Compiler.graph c).cycleRank +
        (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard + k ≤
          c.multiarySize + 1 + Nat.log 2 d := by
  by_cases h : ∃ (x : Fin n → Bool) (y : Fin k → Bool),
      c.eval I (Fin.append x y) 0 ∈ Acc ∧
      {z : Fin k → Bool | c.eval I (Fin.append x z) 0 ∈ Acc}.ncard ≤ d
  · obtain ⟨x, y, hy, hd⟩ := h
    exact Or.inr (cycleRank_add_visible_add_hidden_le_of_few_witnesses c I Acc hfan x y hy hd)
  · refine Or.inl (abs_correlation_le_bias_add_of_high_counts S _ (fun x =>
      {z : Fin k → Bool | c.eval I (Fin.append x z) 0 ∈ Acc}.ncard) d ?_ ht)
    rintro x ⟨y, hy⟩
    exact lt_of_not_ge fun hd => h ⟨x, y, hy, hd⟩

end Cslib.Circuits.Frontier
