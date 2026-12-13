/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Computability.Circuit.Boolean.Yablonskii

/-!
# Exact De Morgan Formula Size of `parity 3` and Submultiplicativity at `parity 9`

Establishes exact leaf-size bounds for parity formulas without any communication-protocol
dependency [Khrapchenko1971b, Yablonskii1954]:

* `formulaSize_parity_three`: `formulaSize (parity 3) = 10` (combining Yablonskii's upper bound
  with a root-splitting Khrapchenko lower bound ruling out size `9`).
* `formulaSize_parity_nine_le`: `formulaSize (parity 9) ≤ 88` (`< 10 ^ 2`, witnessing strict
  leaf-size submultiplicativity under `parity 3 ⋄ parity 3 = parity 9`).

## Main results

* `Cslib.Communication.formulaSize_parity_three`: exact De Morgan formula leaf size
  `formulaSize (parity 3) = 10`.
* `Cslib.Communication.formulaSize_parity_nine_le`: Yablonskii upper bound
  `formulaSize (parity 9) ≤ 88`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. V. Yablonskii, *Realization of a linear function in the class of π-schemes*][Yablonskii1954]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

section ParityFormulaSize

/-- Every `x : BitString 3` has `3` Hamming-1 neighbors of opposite parity. -/
private theorem card_hammingEdges_parity3_subset (b : Bool)
    (S : Finset (BitString 3)) (hS : ∀ y ∈ S, (parity 3 y ^^ b) = false) :
    3 * #S ≤ #(hammingEdges (univ.filter fun x : BitString 3 => (parity 3 x ^^ b) = true) S) := by
  let A : Finset (BitString 3) := univ.filter fun x : BitString 3 => (parity 3 x ^^ b) = true
  rw [card_hammingEdges_comm, card_hammingEdges_eq_sum_card_filter]
  have hdeg : ∀ y ∈ S, 3 ≤ #{a ∈ A | hammingDist y a = 1} := by
    intro y hy
    have hyb : (parity 3 y ^^ b) = false := hS y hy
    have hinj : Set.InjOn (fun i : Fin 3 => Function.update y i (!y i))
        ((univ : Finset (Fin 3)) : Set (Fin 3)) := by
      intro i _ j _ h
      by_contra hij
      have hi := congrFun h i
      simp only [Function.update_self, Function.update_of_ne hij] at hi
      exact Bool.not_ne_self (y i) hi
    calc 3 = #(univ : Finset (Fin 3)) := by simp
      _ ≤ #{a ∈ A | hammingDist y a = 1} := card_le_card_of_injOn
          (fun i : Fin 3 => Function.update y i (!y i))
          (fun i _ => by
            simp only [mem_coe, mem_filter, A, mem_univ, true_and]
            refine ⟨?_, hammingDist_update_of_ne (Bool.not_ne_self (y i)).symm⟩
            rw [parity, parityOn_update_not (mem_univ i)]
            cases hp : parityOn univ y <;> cases b <;> simp_all [parity])
          hinj
  calc 3 * #S = ∑ _ ∈ S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S, #{a ∈ A | hammingDist y a = 1} := sum_le_sum hdeg

/-- Every `3`-bit parity class (or its negation) has cardinality `4`. -/
private theorem card_parity3_xor (b c : Bool) :
    #{x : BitString 3 | (parity 3 x ^^ b) = c} = 4 := by
  have heq : (univ.filter fun x : BitString 3 => (parity 3 x ^^ b) = c) =
      univ.filter fun x : BitString 3 => parity 3 x = (c ^^ b) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    cases parity 3 x <;> cases b <;> cases c <;> decide
  rw [heq]
  cases c ^^ b
  · exact card_filter_parity_eq_false (by decide : 1 ≤ 3)
  · exact card_filter_parity_eq_true (by decide : 1 ≤ 3)

private theorem nine_le_leafSize_of_computes_parity3_xor (F : Formula signature 3) (b : Bool)
    (hF : ∀ x : BitString 3, F.eval interpretation x = (parity 3 x ^^ b)) :
    9 ≤ F.leafSize := by
  have hcomp : (if b then F.not else F).Computes interpretation (parity 3) := fun x => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Formula.eval_not, hF x]
    · exact Bool.xor_false _
    · cases parity 3 x <;> decide
  have h9 := sq_le_leafSize_of_computes_parity hcomp
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Formula.leafSize_not] at h9 <;> omega

private theorem ten_le_leafSize_and_of_computes_parity3_xor (G H : Formula signature 3) (b : Bool)
    (hF : ∀ x : BitString 3,
      (G.eval interpretation x && H.eval interpretation x) = (parity 3 x ^^ b))
    (ihG : (∀ x, G.eval interpretation x = (parity 3 x ^^ b)) → 10 ≤ G.leafSize)
    (ihH : (∀ x, H.eval interpretation x = (parity 3 x ^^ b)) → 10 ≤ H.leafSize) :
    10 ≤ G.leafSize + H.leafSize := by
  let A : Finset (BitString 3) := univ.filter fun x => (parity 3 x ^^ b) = true
  let B : Finset (BitString 3) := univ.filter fun x => (parity 3 x ^^ b) = false
  let B₁ : Finset (BitString 3) := B.filter fun y => G.eval interpretation y = false
  let B₂ : Finset (BitString 3) := B.filter fun y => ¬ (G.eval interpretation y = false)
  have hAcard : #A = 4 := card_parity3_xor b true
  have hsumB : #B₁ + #B₂ = 4 :=
    (card_filter_add_card_filter_not (s := B) _).trans (card_parity3_xor b false)
  have hA_GH : ∀ x ∈ A, G.eval interpretation x = true ∧ H.eval interpretation x = true :=
    fun x hx => Bool.and_eq_true _ _ |>.mp ((hF x).trans (mem_filter.mp hx).2)
  have hB₂_H : ∀ y ∈ B₂, H.eval interpretation y = false := fun y hy => by
    have hyB : y ∈ B := (mem_filter.mp hy).1
    have hGtrue : G.eval interpretation y = true :=
      Bool.eq_true_of_not_eq_false (mem_filter.mp hy).2
    simpa only [hGtrue, Bool.true_and] using (hF y).trans (mem_filter.mp hyB).2
  by_cases h0 : #B₁ = 0
  · have h10 : 10 ≤ H.leafSize := ihH fun x => by
      cases hx : (parity 3 x ^^ b)
      · have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hx⟩
        have hGne : ¬ (G.eval interpretation x = false) := fun hGf => by
          have : x ∈ B₁ := mem_filter.mpr ⟨hxB, hGf⟩
          rw [card_eq_zero.mp h0] at this
          exact notMem_empty x this
        exact hB₂_H x (mem_filter.mpr ⟨hxB, hGne⟩)
      · exact (hA_GH x (mem_filter.mpr ⟨mem_univ _, hx⟩)).2
    omega
  · by_cases h4 : #B₂ = 0
    · have h10 : 10 ≤ G.leafSize := ihG fun x => by
        cases hx : (parity 3 x ^^ b)
        · have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hx⟩
          by_contra hne
          have : x ∈ B₂ := mem_filter.mpr ⟨hxB, hne⟩
          rw [card_eq_zero.mp h4] at this
          exact notMem_empty x this
        · exact (hA_GH x (mem_filter.mpr ⟨mem_univ _, hx⟩)).1
      omega
    · have hsq (K : Formula signature 3) (S : Finset (BitString 3))
          (hA : ∀ x ∈ A, K.eval interpretation x = true)
          (hS : ∀ y ∈ S, K.eval interpretation y = false)
          (hsub : ∀ y ∈ S, (parity 3 y ^^ b) = false) :
          (3 * #S) ^ 2 ≤ K.leafSize * 4 * #S :=
        (Nat.pow_le_pow_left (card_hammingEdges_parity3_subset b S hsub) 2).trans
          (hAcard ▸ K.sq_card_hammingEdges_le hA hS)
      have hsq1 := hsq G B₁ (fun x hx => (hA_GH x hx).1) (fun y hy => (mem_filter.mp hy).2)
        (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
      have hsq2 := hsq H B₂ (fun x hx => (hA_GH x hx).2) hB₂_H
        (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
      have hB1 : #B₁ = 1 ∨ #B₁ = 2 ∨ #B₁ = 3 := by omega
      rcases hB1 with h1 | h2 | h3
      · have hB2 : #B₂ = 3 := by omega
        rw [h1] at hsq1
        rw [hB2] at hsq2
        omega
      · have hB2 : #B₂ = 2 := by omega
        rw [h2] at hsq1
        rw [hB2] at hsq2
        omega
      · have hB2 : #B₂ = 1 := by omega
        rw [h3] at hsq1
        rw [hB2] at hsq2
        omega

/-- Any De Morgan formula computing `parity 3 ^^ b` (`b : Bool`) has leaf size at least `10`,
proved by root-splitting Khrapchenko inequalities (`3 + 7`, `5 + 5`, `7 + 3`) and De Morgan
duality for `or`. -/
private theorem ten_le_leafSize_of_computes_parity3_xor :
    ∀ (F : Formula signature 3) (b : Bool),
      (∀ x : BitString 3, F.eval interpretation x = (parity 3 x ^^ b)) →
      10 ≤ F.leafSize := by
  intro F
  induction F with
  | input i =>
    intro b hF
    have h9 := nine_le_leafSize_of_computes_parity3_xor (.input i) b hF
    simp only [Formula.leafSize_input] at h9
    omega
  | gate op args ih =>
    intro b hF
    cases op with
    | const c =>
      have h9 := nine_le_leafSize_of_computes_parity3_xor (.gate (Op.const c) args) b hF
      simp only [Formula.leafSize_gate, univ_eq_empty, sum_empty] at h9
      omega
    | not =>
      have harg : ∀ x, (args 0).eval interpretation x = (parity 3 x ^^ !b) := fun x => by
        have hx := hF x
        simp only [Formula.eval_gate, interpretation] at hx
        cases ha : (args 0).eval interpretation x <;> cases hp : parity 3 x <;>
          cases b <;> simp_all
      simpa only [Formula.leafSize_gate, Fin.sum_univ_one] using ih 0 (!b) harg
    | and =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      exact ten_le_leafSize_and_of_computes_parity3_xor (args 0) (args 1) b
        (fun x => by simpa [Formula.eval_gate, interpretation] using hF x) (ih 0 b) (ih 1 b)
    | or =>
      have hOrNot : ∀ a₁ a₂ c d : Bool, (a₁ || a₂) = (c ^^ d) → (!a₁ && !a₂) = (c ^^ !d) := by
        decide
      have hNotEq : ∀ a c d : Bool, (!a) = (c ^^ !d) → a = (c ^^ d) := by decide
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      have h := ten_le_leafSize_and_of_computes_parity3_xor (args 0).not (args 1).not (!b)
        (fun x => by
          have hx := hF x
          simp only [Formula.eval_gate, interpretation] at hx
          simpa only [Formula.eval_not] using hOrNot _ _ _ _ hx)
        (fun hG => by
          rw [Formula.leafSize_not]
          exact ih 0 b fun x => hNotEq _ _ _ (by simpa only [Formula.eval_not] using hG x))
        (fun hH => by
          rw [Formula.leafSize_not]
          exact ih 1 b fun x => hNotEq _ _ _ (by simpa only [Formula.eval_not] using hH x))
      simpa only [Formula.leafSize_not] using h

/-- **Exact De Morgan formula leaf size of `parity 3`:** `formulaSize (parity 3) = 10`
(strictly above Khrapchenko's `3 ^ 2 = 9` bound). -/
theorem formulaSize_parity_three : formulaSize (parity 3) = 10 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hL⟩ := exists_formula_parity_two_pow_add (k := 1) (r := 1) (by decide)
    exact (formulaSize_le hF).trans hL
  · exact le_formulaSize_iff.mpr fun F hF =>
      ten_le_leafSize_of_computes_parity3_xor F false fun x => by
        rw [Bool.xor_false]
        exact hF x

/-- **Yablonskii strict leaf-size submultiplicativity witness at `parity 9`:**
`formulaSize (parity 9) ≤ 88` (`< 90` and `< 100 = formulaSize (parity 3) ^ 2`)
[Yablonskii1954]. -/
theorem formulaSize_parity_nine_le : formulaSize (parity 9) ≤ 88 := by
  obtain ⟨F, hF, hL⟩ := exists_formula_parity_two_pow_add (k := 3) (r := 1) (by decide)
  exact (formulaSize_le hF).trans hL

end ParityFormulaSize

end Cslib.Communication
