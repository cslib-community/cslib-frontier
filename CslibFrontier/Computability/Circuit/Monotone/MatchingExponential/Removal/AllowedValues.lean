/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Tables
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Halfway
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.OneBit
import CslibFrontier.Foundations.CryptoNotes.Probability.Bernoulli
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Uniform
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Removal for tables of allowed values

The variable that lies halfway between an entry `x` and its set `y` of allowed values is one of the
two sets `y` and `{x}`, as
a coin decides. A fair coin would give `α = β = 1/2` in the removal lemma. A small bias makes their
sum less than 1.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace MonotoneMatching

open Law

namespace Removal

variable {W : Type}

/-- The set that allows only the value `x`. -/
def exactly : Option W → Allowed W
  | none => .empty
  | some w => .only w

/-- The halfway variable is `y` with probability `1/2` if `x = ⊥`, and with probability `p` if not.
Otherwise it is `{x}`. -/
def setOrValue (y : Allowed W) (x : Option W) : Law (Allowed W) :=
  (coin (if x.isSome then bias else 1 / 2)).map fun heads => if heads then y else exactly x

/-- The halfway variable determines `x` if it has one element, and `y` if it has two. -/
theorem setOrValue_determines (z : Allowed W) :
    (∃ x₀, ∀ y x, x ∈ y.sample.support → z ∈ (setOrValue y x).support → x = x₀) ∨
      ∀ y x, z ∈ (setOrValue y x).support → y = z := by
  have cases {y x} (h : z ∈ (setOrValue y x).support) : y = z ∨ exactly x = z := by
    obtain ⟨_ | _, -, same⟩ := mem_support_map.1 h
    exacts [.inr same, .inl same]
  have single (x₀ : Option W) (hz : z = exactly x₀) (y : Allowed W) (x) (hx : x ∈ y.sample.support)
      (h : z ∈ (setOrValue y x).support) : x = x₀ := by
    obtain rfl | same := hz ▸ cases h
    · cases x₀ <;> simpa [exactly, Allowed.sample] using hx
    · cases x₀ <;> cases x <;> cases same <;> rfl
  match z with
  | .empty => exact .inl ⟨none, single _ rfl⟩
  | .only w => exact .inl ⟨some w, single _ rfl⟩
  | .either w => exact .inr fun y x h => (cases h).resolve_right (by cases x <;> simp [exactly])

/-- Given `y`, the halfway variable reveals a little less than half of the information about `x`. -/
theorem contracts_given_set (y : Allowed W) : Contracts y.sample (setOrValue y) (1 / 2 - 1 / 300) 0
    :=
  match y with
  | .empty | .only _ => contracts_pure _ _ _
  | .either w =>
    contracts_biased_erase.map (e := fun b =>
        if b then some w else none) (by rintro (_ | _) (_ | _) <;> simp)
      (fun z => z.elim (.either w) fun b => if b then .only w else .empty) rfl fun b => by
        cases b <;> exact Law.map_congr (coin _) (by rintro (_ | _) <;> rfl)

variable [Finite W] [Nonempty W]

/-- The law of the set of allowed values, given the entry. -/
def allowedGiven : Option W → Law (Allowed W)
  | none => (unif W).bind fun w => law fun b : Bool => if b then .either w else .empty
  | some w => law fun b : Bool => if b then .either w else .only w

theorem isReverse_allowedGiven : IsReverse (allowedLaw W) Allowed.sample allowedGiven := by
  have mean (φ : Allowed W → ℝ) :
      (allowedLaw W).ex φ = (unif W).ex fun w =>
          (φ .empty + φ (.only w) + φ (.either w) + φ (.either w)) / 4 :=
    (unif W).ex_congr fun w => by simp [ex_unif, Fin.sum_univ_succ, add_assoc]
  refine Law.ext' fun φ => ?_
  simp only [joint, ex_bind, ex_map, mean, Allowed.sample, allowedGiven, ex_pure, ex_law,
      ex_unif_bool, ite_true, ite_false,
    Bool.false_eq_true, ex_add, ex_div_const, ex_const, Prod.swap]
  ring

/-- Given `x`, the halfway variable reveals at most half of the information about `y`. -/
theorem contracts_given_value (x : Option W) : Contracts (allowedGiven x) (setOrValue ·
    x) (1 / 2) 0 :=
  match x with
  | none => by
    have erase := contracts_erase (allowedGiven (W := W) none) id .empty
    simp only [law, ← coin_half] at erase
    exact erase
  | some w =>
    contracts_and_coin.map (e := fun b =>
        if b then .either w else .only w) (by rintro (_ | _) (_ | _) <;> simp)
      (fun b => if b then .either w else .only w) rfl fun b => by
        cases b <;> exact Law.map_congr (coin _) (by rintro (_ | _) <;> rfl)

theorem isHalfway_setOrValue : IsHalfway (allowedLaw W) Allowed.sample setOrValue (1 / 2) (1 / 2 - 1
    / 300) 0 where
  indep z := by
    classical
    let weight (y : Allowed W) (x : Option W) : ℝ :=
        (allowedLaw W).mass y * y.sample.mass x * (setOrValue y x).mass z
    have possible {y x} (h : weight y x ≠ 0) : x ∈ y.sample.support
        ∧ z ∈ (setOrValue y x).support :=
      ⟨mem_support.2 (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
          mem_support.2 (right_ne_zero_of_mul h)⟩
    obtain ⟨x₀, determined⟩ | determined := setOrValue_determines z
    · refine ⟨(weight · x₀), fun x => if x = x₀ then 1 else 0, fun y x => ?_⟩
      by_cases same : x = x₀
      · simp [same, weight]
      · simpa only [ite_eq_right same, mul_zero] using not_not.1 fun h =>
          same (determined y x (possible h).1 (possible h).2)
    · refine ⟨fun y => if y = z then 1 else 0, weight z, fun y x => ?_⟩
      by_cases same : y = z
      · simp [same, weight]
      · simpa only [ite_eq_right same, zero_mul] using not_not.1 fun h =>
          same (determined y x (possible h).2)
  given_x := ⟨_, isReverse_allowedGiven, contracts_given_value⟩
  given_y := contracts_given_set

end Removal

/-- **Lemma 3.6.** Tables of allowed values have the removal property, with absolute constants. -/
theorem hasRemoval_tableIn {V : Type} [Finite V] (L : Type) [Finite L] (W : V → Type) [∀ u,
    Finite (W u)]
    [∀ u, Nonempty (W u)] :
    HasRemoval (.pi fun u =>
        (allowedLaw (W u)).iid L) (fun y => .pi fun u => tableIn (y u)) 1 (1 / 600) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  have (u : V) : Fintype (W u) := Fintype.ofFinite (W u)
  have halfway := Removal.IsHalfway.pi fun u =>
      .pi fun _ : L => Removal.isHalfway_setOrValue (W := W u)
  have removal := halfway.hasRemoval (by norm_num) (by norm_num) (by norm_num)
  rwa [mul_zero, mul_zero, zero_div, Real.exp_zero,
      show ((1 - (1 / 2 + (1 / 2 - 1 / 300))) / 2 : ℝ) = 1 / 600 by norm_num]
    at removal

end MonotoneMatching

end Cslib.CryptoNotes
