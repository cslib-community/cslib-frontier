/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns`

Concrete instantiations and axiom checks for `MvPolynomial.card_commonZeros_diagMonic_le`,
`MvPolynomial.card_zeroPatterns_mvPoly_le`, `MvPolynomial.card_components_mvPolyZero_le`,
`MvPolynomial.card_strictSignPatterns_mvPoly_le`, and
`MvPolynomial.card_strictSignPatterns_mvPoly_closed_le`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns

open Finset _root_.MvPolynomial
open scoped BigOperators

/-- Tight instantiation of `MvPolynomial.card_commonZeros_diagMonic_le` over `ℚ` at `n = 1, D = 2`
for `X 0 ^ 2 - 1` with the two roots `±1`. -/
example :
    #({(fun _ : Fin 1 => (1 : ℚ)), (fun _ : Fin 1 => (-1 : ℚ))} : Finset (Fin 1 → ℚ)) ≤ 2 ^ 1 := by
  refine card_commonZeros_diagMonic_le (K := ℚ) (n := 1) (D := 2) (by decide)
    (fun _ => C (1 : ℚ)) (fun _ => by simp) _ ?_
  intro z hz j
  fin_cases j
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · simp
  · rcases Finset.mem_singleton.mp hz' with rfl
    simp

/-- Tight instantiation of `MvPolynomial.card_zeroPatterns_mvPoly_le` over the integral domain `ℤ`
at `n = 1, m = 2, d = 1` for `P = ![X 0, X 0 - 1]` with the three realized zero-patterns
`∅`, `{0}`, and `{1}`. -/
example :
    #({(∅ : Finset (Fin 2)), ({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} :
        Finset (Finset (Fin 2))) ≤ (1 + 2 * 1).choose 1 := by
  let P : Fin 2 → MvPolynomial (Fin 1) ℤ := ![X 0, X 0 - C 1]
  have hd : ∀ i : Fin 2, (P i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [P, totalDegree_X]
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      simp [totalDegree_X]
  refine card_zeroPatterns_mvPoly_le (K := ℤ) (n := 1) (m := 2) (d := 1) P hd _ ?_
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS1
  · refine ⟨fun _ => 2, fun i => ?_⟩
    fin_cases i <;> simp [P]
  · rcases Finset.mem_insert.mp hS1 with rfl | hS2
    · refine ⟨fun _ => 0, fun i => ?_⟩
      fin_cases i <;> simp [P]
    · rcases Finset.mem_singleton.mp hS2 with rfl
      refine ⟨fun _ => 1, fun i => ?_⟩
      fin_cases i <;> simp [P]

/-- Concrete instantiation of `MvPolynomial.card_components_mvPolyZero_le` on the two-point real
variety `V(X 0 ^ 2 - 1) ⊆ ℝ¹` (`n = 1, d = 2, k = 1`). -/
example :
    #({(fun _ : Fin 1 => (-1 : ℝ)), (fun _ : Fin 1 => (1 : ℝ))} : Finset (Fin 1 → ℝ)) ≤
      (2 * 2 + 1) ^ 1 := by
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ => X 0 ^ 2 - C 1
  have hd : ∀ r : Fin 1, (h r).totalDegree ≤ 2 := by
    intro r
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    simp [totalDegree_X_pow]
  refine card_components_mvPolyZero_le h hd _ ?_ ?_
  · intro a ha r
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · simp [h]
    · rcases Finset.mem_singleton.mp ha' with rfl
      simp [h]
  · intro a ha b hb hab hconn
    have hpc : IsPreconnected (connectedComponentIn {x : Fin 1 → ℝ | ∀ r, eval x (h r) = 0} a) :=
      isPreconnected_connectedComponentIn
    let Oneg : Set (Fin 1 → ℝ) := {x | x 0 < 0}
    let Opos : Set (Fin 1 → ℝ) := {x | 0 < x 0}
    have hOneg : IsOpen Oneg := isOpen_lt (continuous_apply 0) continuous_const
    have hOpos : IsOpen Opos := isOpen_lt continuous_const (continuous_apply 0)
    have hcov : connectedComponentIn {x : Fin 1 → ℝ | ∀ r, eval x (h r) = 0} a ⊆ Oneg ∪ Opos := by
      intro x hx
      have hxV := connectedComponentIn_subset _ _ hx (0 : Fin 1)
      simp only [h, map_sub, map_pow, eval_X, eval_C] at hxV
      have hne : x 0 ≠ 0 := by intro h0; rw [h0] at hxV; norm_num at hxV
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    have haV : a ∈ {x : Fin 1 → ℝ | ∀ r, eval x (h r) = 0} := by
      intro r
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp [h]
      · rcases Finset.mem_singleton.mp ha' with rfl; simp [h]
    have ha_mem := mem_connectedComponentIn haV
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hab rfl
      · rcases Finset.mem_singleton.mp hb' with rfl
        obtain ⟨z, _, hz1, hz2⟩ :=
          hpc Oneg Opos hOneg hOpos hcov ⟨_, ha_mem, by norm_num [Oneg]⟩
            ⟨_, hconn, by norm_num [Opos]⟩
        have hz1' : z 0 < 0 := hz1
        have hz2' : 0 < z 0 := hz2
        linarith
    · rcases Finset.mem_singleton.mp ha' with rfl
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · obtain ⟨z, _, hz1, hz2⟩ :=
          hpc Oneg Opos hOneg hOpos hcov ⟨_, hconn, by norm_num [Oneg]⟩
            ⟨_, ha_mem, by norm_num [Opos]⟩
        have hz1' : z 0 < 0 := hz1
        have hz2' : 0 < z 0 := hz2
        linarith
      · rcases Finset.mem_singleton.mp hb' with rfl
        exact hab rfl

/-- Concrete instantiations of `MvPolynomial.card_strictSignPatterns_mvPoly_le` (`d = 1`) and
`MvPolynomial.card_strictSignPatterns_mvPoly_closed_le` (`d = 2`) for `P = ![X 0, X 0 - 1]`
over `ℝ` at `n = 1, m = 2` with the three strict sign patterns `![false, false]`,
`![true, false]`, and `![true, true]`. -/
example :
    let 𝒮 : Finset (Fin 2 → Bool) := {![false, false], ![true, false], ![true, true]}
    #𝒮 ≤ 1 + 2 * (2 * max 1 2 + 1) ^ 1 * ∑ k ∈ Icc 1 (min 1 2), 2 ^ k * Nat.choose 2 k ∧
    (#𝒮 : ℝ) ≤ 2 * (2 * Real.exp 1 * ((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) / (1 : ℝ)) ^ 1 := by
  let P : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0, X 0 - C 1]
  have hd1 : ∀ i : Fin 2, (P i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [P, totalDegree_X]
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      simp [totalDegree_X]
  have hrealized : ∀ σ ∈ ({![false, false], ![true, false], ![true, true]} :
        Finset (Fin 2 → Bool)),
      ∃ x : Fin 1 → ℝ, ∀ i : Fin 2, eval x (P i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P i)) := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ1
    · refine ⟨fun _ => -1, fun i => ?_⟩
      fin_cases i
      · simp [P]
      · simp [P]; norm_num
    · rcases Finset.mem_insert.mp hσ1 with rfl | hσ2
      · refine ⟨fun _ => (1 / 2 : ℝ), fun i => ?_⟩
        fin_cases i
        · simp [P]
        · simp [P]; norm_num
      · rcases Finset.mem_singleton.mp hσ2 with rfl
        refine ⟨fun _ => 2, fun i => ?_⟩
        fin_cases i
        · simp [P]
        · simp [P]; norm_num
  refine ⟨card_strictSignPatterns_mvPoly_le (by decide) (by decide) (by decide) P hd1 _ hrealized,
    ?_⟩
  simpa using card_strictSignPatterns_mvPoly_closed_le (d := 2) (by decide) (by decide) (by decide)
    P (fun i => (hd1 i).trans (by decide)) _ hrealized

/-- Non-triviality instantiations strictly beating the trivial `2 ^ m` Bool-assignment bound:
at `n = 1, m = 8, d = 1`, `MvPolynomial.card_strictSignPatterns_mvPoly_le` bounds `#(𝒮 8) = 9`
realized strict sign patterns by `161 < 2 ^ 8`; at `n = 1, m = 9, d = 2`,
`MvPolynomial.card_strictSignPatterns_mvPoly_closed_le` bounds `#(𝒮 9) = 10` realized strict sign
patterns by `180 * exp 1 < 2 ^ 9`. -/
example :
    let pat (m : ℕ) (t : Fin (m + 1)) (i : Fin m) : Bool := decide (i.val < t.val)
    let 𝒮 (m : ℕ) : Finset (Fin m → Bool) := Finset.univ.image (pat m)
    let B₈ : ℕ := 1 + 2 * (2 * max 1 2 + 1) ^ 1 * ∑ k ∈ Icc 1 (min 1 8), 2 ^ k * Nat.choose 8 k
    let B₉ : ℝ := 2 * (2 * Real.exp 1 * ((2 * 2 + 1 : ℕ) : ℝ) * ((9 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 1
    #(𝒮 8) = 9 ∧ #(𝒮 8) ≤ B₈ ∧ B₈ < 2 ^ 8 ∧
    #(𝒮 9) = 10 ∧ (#(𝒮 9) : ℝ) ≤ B₉ ∧ B₉ < (2 : ℝ) ^ 9 := by
  intro pat 𝒮 B₈ B₉
  let P (m : ℕ) (i : Fin m) : MvPolynomial (Fin 1) ℝ := X 0 - C (i.val : ℝ)
  have hd1 (m : ℕ) (i : Fin m) : (P m i).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_C _).trans_le (Nat.zero_le 1)))
    simp [totalDegree_X]
  have hpat_inj (m : ℕ) : Function.Injective (pat m) := by
    intro t₁ t₂ hEq
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : t₁.val < m := by omega
      have h := congrFun hEq ⟨t₁.val, hi⟩
      simp [pat, hlt] at h
    · have hi : t₂.val < m := by omega
      have h := congrFun hEq ⟨t₂.val, hi⟩
      simp [pat, hgt] at h
  have hcard (m : ℕ) : #(𝒮 m) = m + 1 := by
    dsimp only [𝒮]
    rw [Finset.card_image_of_injective _ (hpat_inj m), Finset.card_univ, Fintype.card_fin]
  have hrealized (m : ℕ) : ∀ σ ∈ 𝒮 m, ∃ x : Fin 1 → ℝ, ∀ i : Fin m,
      eval x (P m i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P m i)) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨t, _, rfl⟩
    refine ⟨fun _ => (t.val : ℝ) - 1 / 2, fun i => ?_⟩
    have hev : eval (fun _ : Fin 1 => (t.val : ℝ) - 1 / 2) (P m i) =
        (t.val : ℝ) - 1 / 2 - (i.val : ℝ) := by
      simp [P]
    rw [hev]
    refine ⟨?_, ?_⟩
    · intro h0
      have h2 : ((2 * t.val : ℕ) : ℝ) = ((2 * i.val + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hnat : 2 * t.val = 2 * i.val + 1 := Nat.cast_inj.mp h2
      omega
    · simp only [pat, decide_eq_true_eq]
      constructor
      · intro hlt
        have hle : (i.val : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · intro hpos
        by_contra hge
        have hle : (t.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
        linarith
  refine ⟨hcard 8,
    card_strictSignPatterns_mvPoly_le (by decide) (by decide) (by decide) (P 8) (hd1 8)
      (𝒮 8) (hrealized 8),
    by decide, hcard 9, ?_, ?_⟩
  · exact card_strictSignPatterns_mvPoly_closed_le (d := 2) (by decide) (by decide) (by decide)
      (P 9) (fun i => (hd1 9 i).trans (by decide)) (𝒮 9) (hrealized 9)
  · dsimp only [B₉]
    push_cast
    linarith [Real.exp_one_lt_d9]

/--
info: 'MvPolynomial.card_commonZeros_diagMonic_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_commonZeros_diagMonic_le

/--
info: 'MvPolynomial.card_zeroPatterns_mvPoly_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_zeroPatterns_mvPoly_le

/--
info: 'MvPolynomial.card_components_mvPolyZero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_components_mvPolyZero_le

/--
info: 'MvPolynomial.card_strictSignPatterns_mvPoly_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_strictSignPatterns_mvPoly_le

/--
info: 'MvPolynomial.card_strictSignPatterns_mvPoly_closed_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_strictSignPatterns_mvPoly_closed_le

end CslibFrontierTests.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns
