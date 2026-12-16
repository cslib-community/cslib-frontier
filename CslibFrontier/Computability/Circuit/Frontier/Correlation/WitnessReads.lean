/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# How accepting multiplicities force witness reads

One input with few accepting witnesses forces the verifier to read nearly the entire
hidden suffix. This saves a term in the cycle rank, even if other inputs have many witnesses.

## Main results

* `Cslib.Circuits.Frontier.two_pow_unread_le_ncard_witnesses` varies unread hidden inputs.
* `Cslib.Circuits.Frontier.cycleRank_add_visible_add_hidden_le_of_few_witnesses`
  bounds the cycle rank from one nonempty fiber.
* `Cslib.Circuits.Frontier.correlation_or_cycleRank_of_witnessDensity` charges the remaining
  case to the fraction of visible inputs with more than `d` accepting witnesses.
* `Cslib.Circuits.Frontier.correlation_or_cycleRank_of_witnessTail` derives the binomial-tail
  corollary for `1 ≤ d`.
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
    (Compiler.graph c).connectedRank +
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
  have hc : (Compiler.graph c).connectedRank + R.ncard ≤ c.multiarySize + 1 := by
    simpa using Compiler.cycleRank_add_ncard_read_le_multiarySize I (fun _ => Acc)
      hfan (Compiler.connected c)
  have hh : H.ncard + Hᶜ.ncard = k := (ncard_add_ncard_compl H).trans (Nat.card_fin k)
  rw [hv]
  omega

private theorem abs_correlation_le_bias_add_ncard (S T : Set (Fin n → Bool)) :
    |correlation S T| ≤ |correlation S ∅| + 2 * (T.ncard : ℝ) / 2 ^ n := by
  classical
  have h : |correlation S T - correlation S ∅| ≤ 2 * (T.ncard : ℝ) / 2 ^ n := by
    have hn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp [Fintype.card_bool]
    have hp : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, sub_mul,
      ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ← hn, correlation_mul_card_eq_sum,
      correlation_mul_card_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ x : Fin n → Bool,
          |(if (x ∈ S ↔ x ∈ T) then (1 : ℝ) else -1) -
            (if (x ∈ S ↔ x ∈ (∅ : Set _)) then 1 else -1)|
        ≤ ∑ x : Fin n → Bool, if x ∈ T then (2 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ T <;> by_cases hs : x ∈ S <;> norm_num [hx, hs]
      _ = 2 * (T.ncard : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
            mul_comm, Set.ncard_eq_toFinset_card']
          congr 3
          ext x
          simp
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub (correlation S T) (correlation S ∅)).trans h)

/-- Any target either has correlation at most its bias plus twice the fraction of visible inputs
with more than `d` accepting witnesses, or all but `⌊log₂ d⌋` witness bits count against the
cycle budget. No pointwise ambiguity or binomial-tail bound is required. -/
theorem correlation_or_cycleRank_of_witnessDensity (hfan : c.FanInAtMost 2)
    (S : Set (Fin n → Bool)) (d : ℕ) :
    |correlation S {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        |correlation S ∅| +
          2 * ({x : Fin n → Bool |
            d < {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard}.ncard : ℝ) /
              2 ^ n ∨
      (Compiler.graph c).connectedRank +
        (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard + k ≤
          c.multiarySize + 1 + Nat.log 2 d := by
  by_cases h : ∃ (x : Fin n → Bool) (y : Fin k → Bool),
      c.eval I (Fin.append x y) 0 ∈ Acc ∧
      {z : Fin k → Bool | c.eval I (Fin.append x z) 0 ∈ Acc}.ncard ≤ d
  · obtain ⟨x, y, hy, hd⟩ := h
    exact Or.inr (cycleRank_add_visible_add_hidden_le_of_few_witnesses c I Acc hfan x y hy hd)
  · left
    refine (abs_correlation_le_bias_add_ncard S _).trans ?_
    have hsub : {x : Fin n → Bool | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc} ⊆
        {x : Fin n → Bool |
          d < {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard} := by
      rintro x ⟨y, hy⟩
      exact lt_of_not_ge fun hd => h ⟨x, y, hy, hd⟩
    have hcard : ({x : Fin n → Bool |
        ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}.ncard : ℝ) ≤
        ({x : Fin n → Bool |
          d < {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub
    gcongr

/-- Any target either has correlation at most its bias plus twice the average
binomial tail, or all but `⌊log₂ d⌋` witness bits count against the cycle budget.
Requires `1 ≤ d` so inputs with at most `d` accepting witnesses (including zero) contribute
zero to `(a(x) - 1).choose d`; for `d = 0` or the sharper density bound use
`correlation_or_cycleRank_of_witnessDensity`. -/
theorem correlation_or_cycleRank_of_witnessTail (hfan : c.FanInAtMost 2)
    (S : Set (Fin n → Bool)) (d : ℕ) (hd : 1 ≤ d) {δ : ℝ}
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n) :
    |correlation S {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        |correlation S ∅| + 2 * δ ∨
      (Compiler.graph c).connectedRank +
        (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard + k ≤
          c.multiarySize + 1 + Nat.log 2 d := by
  classical
  refine (correlation_or_cycleRank_of_witnessDensity c I Acc hfan S d).imp_left fun hcorr => ?_
  let a : (Fin n → Bool) → ℕ := fun x =>
    {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard
  have hsum : ∑ x ∈ Finset.univ.filter (fun x => d < a x), ((a x - 1).choose d : ℝ) =
      ∑ x : Fin n → Bool, ((a x - 1).choose d : ℝ) := by
    refine Finset.sum_filter_of_ne fun x _ hx => ?_
    contrapose! hx
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
  have hcard : ({x : Fin n → Bool | d < a x}.ncard : ℝ) ≤ δ * 2 ^ n := by
    calc
      ({x : Fin n → Bool | d < a x}.ncard : ℝ)
        = ∑ _x ∈ Finset.univ.filter (fun x => d < a x), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card',
            Set.toFinset_ofPred]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => d < a x), ((a x - 1).choose d : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hdx : d < a x := (Finset.mem_filter.mp hx).2
          exact_mod_cast Nat.choose_pos (show d ≤ a x - 1 by omega)
      _ = ∑ x : Fin n → Bool, ((a x - 1).choose d : ℝ) := hsum
      _ ≤ δ * 2 ^ n := ht
  have hdiv : 2 * ({x : Fin n → Bool | d < a x}.ncard : ℝ) / 2 ^ n ≤ 2 * δ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    linarith
  linarith

end Cslib.Circuits.Frontier
