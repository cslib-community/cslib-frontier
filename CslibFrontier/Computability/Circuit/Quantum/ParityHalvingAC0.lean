/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `QNC⁰/qpoly` and 2-round `QNC⁰` vs. `AC⁰` separation via Parity Halving

This module formalizes an unconditional separation between shallow quantum circuits (`QNC⁰/qpoly`
with a `GHZ` advice state, and 2-round advice-free `QNC⁰` using the depth-3 1D poor man's cat
state, accepting with exact probability `1`) and classical constant-depth polynomial-size
unbounded-fan-in circuits (`AC⁰` / `RAC⁰`, achieving average winning probability at most `1 / 2 + ε`
for every constant depth `d`, polynomially bounded size `S`, and fixed `ε > 0`) for the **Parity
Halving** search problem [WattsKothariSchaefferTal2019], [GrierSchaeffer2020]: given an even-weight
input `x : BitString n` supported on a subset `I ⊆ Fin n`, output `y : BitString n` whose parity
equals `(weight x / 2) % 2`. (The finite switching-lemma ceiling `parityHalving_ac0_avg_win_le` is
proved quantitatively, while the asymptotic headlines instantiate polynomially bounded `AC⁰` size
and fixed gap `ε > 0` rather than an exponential size bound.)

## Proof outline

1. **Subset restriction (`restrictUnboundedCircuitToSubset`)**: fixing inputs outside `I` to
   `false` via a single `constCircuit false` gate reduces any `n`-input `AC⁰` circuit `C` to an
   `m`-input circuit (`m = #I`) of size `C.size + 1` and depth at most `C.depth + 1`.
2. **Stage 1 (Håstad switching lemma)**: applying
   `Cslib.Circuits.Boolean.Unbounded.two_pow_mul_card_filter_exists_not_shallow_le` [Hastad1986]
   with `m₁ = m / (16 * s + 1) ^ d` leaves all gates of `C` with decision tree depth `< s` except
   on at most a `C.size / 2 ^ s` fraction of restrictions `ρ₁ ∈ withFree (Fin m) m₁`.
3. **Stage 2 (Pure-`Finset` decision-tree depth-1 collapse & Chebyshev tail)**: on the `m₁`
   remaining free coordinates, a balanced second-stage restriction `u : Fin m₁ → Fin (2 * B)`
   (`u i < 2` free, `2 ≤ u i ≤ B` fixed to `false`, `B < u i` fixed to `true`) collapses every
   pruned depth-`< s` decision tree to depth `≤ 1` except on an `s ^ 2 / B ^ 2` fraction
   (`card_filter_depth_restrict_ge_two_le`), and leaves at least `m₁ / (2 * B)` free bits except
   on a `4 * B / m₁` fraction (`card_filter_stageTwoFreeCount_le`).
4. **Stage 3 (Complex-product Fourier bound for affine parity)**: when every output coordinate has
   decision tree depth `≤ 1`, the output parity `parity n (f w)` is an affine Boolean function
   `parityOn S w ^^ c`. Factoring `∑ w, (-1)^(parityOn S w) * I^(weight w + W₀)` over the `k`
   free coordinates yields the exact bound `1 / 2 + (√2)⁻¹ ^ k`
   (`card_agree_affine_parityHalving_le`).
5. **Classical finite, randomized/2-round, and asymptotic ceilings**: combining Stages 1–3 gives
   `parityHalving_ac0_avg_win_le`, `parityHalving_randomized_ac0_avg_win_le`,
   `parityHalving_ac0_asymptotic_ceiling` (`≤ 1 / 2 + ε` on any subset `I` with `2 * #I ≥ n`),
   and `parityHalving_ac0_not_exact`.
6. **Shallow quantum upper bounds & headline separations**: instantiating `PoorMansCat` at `p = 2`
   with `parityHalvingPhase = (1, i)` gives exact acceptance probability `1` for both `QNC⁰/qpoly`
   (depth `2`, arity `≤ 2`, `pGHzState 2 n`) and 2-round advice-free `QNC⁰` (Round 1 depth `3`,
   arity `≤ 2`; Round 2 depth `2`, arity `≤ 2`, `n ≤ 2 * #(I z)`), yielding the unconditional
   separations `parityHalving_qnc0QPoly_vs_ac0` and `parityHalving_twoRoundQNC0_vs_twoRoundAC0`.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. B. Watts, R. Kothari, L. Schaeffer, A. Tal, *Exponential separation between shallow quantum
  circuits and unbounded fan-in shallow classical circuits*][WattsKothariSchaefferTal2019]
* [D. Grier, L. Schaeffer, *Interactive shallow Clifford circuits: quantum advantage against NC¹
  and beyond*][GrierSchaeffer2020]
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.DecisionTree Finset

/-! ### 1. Parity Halving relation, subset support, and circuit restriction -/

/-- Acceptance predicate for the `n`-bit Parity Halving relation: the parity of `y` equals the
second least-significant bit `(weight x / 2) % 2` of the Hamming weight of `x`. -/
@[expose] def parityHalvingAccepts (n : ℕ) (x y : BitString n) : Prop :=
  parity n y = decide ((BitString.weight x / 2) % 2 = 1)

instance (n : ℕ) (x y : BitString n) : Decidable (parityHalvingAccepts n x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- The even-weight bit strings of length `n` supported on `I : Finset (Fin n)`. -/
@[expose] def evenSupported {n : ℕ} (I : Finset (Fin n)) : Finset (BitString n) :=
  Finset.univ.filter fun x => supportedOn I x ∧ parity n x = false

/-- There are `2 ^ (I.card - 1)` even-weight bit strings supported on any nonempty `I`. -/
theorem card_evenSupported {n : ℕ} {I : Finset (Fin n)} (hI : 1 ≤ I.card) :
    (evenSupported I).card = 2 ^ (I.card - 1) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  rw [← card_filter_parity_eq_false hI]
  refine Finset.card_nbij' (fun x => fun j : Fin I.card => x (e j).val) (embedSupport I e)
    (fun x hx => ?_) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => ?_)
  · obtain ⟨hsup, hpar⟩ := (Finset.mem_filter.1 hx).2
    have hback : embedSupport I e (fun j => x (e j).val) = x := by
      funext i
      by_cases hi : i ∈ I
      · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
      · simp only [embedSupport, dite_eq_right hi]
        cases hxi : x i
        · rfl
        · exact absurd (hsup i hxi) hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← parity_embedSupport I e, hback, hpar]
  · have hpar := (Finset.mem_filter.1 hw).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, supportedOn_embedSupport I e w,
      (parity_embedSupport I e w).trans hpar⟩
  · obtain ⟨hsup, -⟩ := (Finset.mem_filter.1 hx).2
    funext i
    by_cases hi : i ∈ I
    · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
    · simp only [embedSupport, dite_eq_right hi]
      cases hxi : x i
      · rfl
      · exact absurd (hsup i hxi) hi
  · funext j
    simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

/-- Average-case winning probability of `f : BitString n → BitString n` on Parity Halving over
uniform even-weight inputs supported on `I`. -/
@[expose] noncomputable def parityHalvingAvgWin {n : ℕ} (I : Finset (Fin n))
    (f : BitString n → BitString n) : ℝ :=
  (((evenSupported I).filter fun x => parityHalvingAccepts n x (f x)).card : ℝ) /
    ((evenSupported I).card : ℝ)

theorem parityHalvingAvgWin_le_one {n : ℕ} (I : Finset (Fin n))
    (f : BitString n → BitString n) : parityHalvingAvgWin I f ≤ 1 := by
  unfold parityHalvingAvgWin
  rcases Nat.eq_zero_or_pos (evenSupported I).card with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · rw [div_le_one (Nat.cast_pos.2 hpos)]
    exact Nat.cast_le.2 (Finset.card_filter_le _ _)

/-- Restrict an `n`-input unbounded fan-in circuit `C` to the coordinates in `I` (enumerated by
`e : Fin I.card ≃ I`), hardwiring all coordinates outside `I` to `false` via a single constant
gate. -/
private def restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    Cslib.Circuits.Circuit Unbounded.signature I.card r :=
  let sel : Fin n → Fin (I.card + 1) := fun i =>
    if h : i ∈ I then Fin.castAdd 1 (e.symm ⟨i, h⟩) else Fin.last I.card
  let prep : Cslib.Circuits.Circuit Unbounded.signature I.card (I.card + 1) :=
    (Cslib.Circuits.Circuit.wiring Unbounded.signature id).append
      (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false)
  C.comp ((Cslib.Circuits.Circuit.wiring Unbounded.signature sel).comp prep)

private theorem eval_restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I)
    (C : Cslib.Circuits.Circuit Unbounded.signature n r) (w : BitString I.card) :
    (restrictUnboundedCircuitToSubset I e C).eval Unbounded.interpretation w =
      C.eval Unbounded.interpretation (embedSupport I e w) := by
  unfold restrictUnboundedCircuitToSubset
  simp only [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
    Cslib.Circuits.Circuit.eval_append]
  congr 1
  funext i
  by_cases hi : i ∈ I
  · simp only [Function.comp_apply, dite_eq_left hi, Fin.append_left, id_eq, embedSupport]
  · simp only [Function.comp_apply, dite_eq_right hi, embedSupport]
    have hlast : Fin.last I.card = Fin.natAdd I.card (0 : Fin 1) := Fin.ext (by simp)
    rw [hlast, Fin.append_right, Unbounded.eval_constCircuit]

private theorem size_restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    (restrictUnboundedCircuitToSubset I e C).size = C.size + 1 := by
  unfold restrictUnboundedCircuitToSubset
  simp only [Cslib.Circuits.Circuit.size_comp, Cslib.Circuits.Circuit.size_wiring,
    Cslib.Circuits.Circuit.size_append, Unbounded.size_constCircuit, zero_add]
  omega

private theorem depth_restrictUnboundedCircuitToSubset_le {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    (restrictUnboundedCircuitToSubset I e C).depth ≤ C.depth + 1 := by
  unfold restrictUnboundedCircuitToSubset
  refine (Cslib.Circuits.Circuit.depth_comp_le _ _).trans ?_
  have h1 := Cslib.Circuits.Circuit.depth_comp_le
    (Cslib.Circuits.Circuit.wiring Unbounded.signature
      (fun i : Fin n => if h : i ∈ I then Fin.castAdd 1 (e.symm ⟨i, h⟩) else Fin.last I.card))
    ((Cslib.Circuits.Circuit.wiring Unbounded.signature id).append
      (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false))
  have h2 := Cslib.Circuits.Circuit.depth_append_le
    (Cslib.Circuits.Circuit.wiring Unbounded.signature (inputCount := I.card) id)
    (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false)
  have h3 := Unbounded.depth_constCircuit_le (n := I.card)
    (φ := Signature.Hom.id Unbounded.signature) false
  rw [Cslib.Circuits.Circuit.depth_wiring] at h1 h2
  omega

private theorem card_filter_evenSupported_eq {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (f : BitString n → BitString n) :
    ((evenSupported I).filter fun x => parityHalvingAccepts n x (f x)).card =
      (Finset.univ.filter fun w : BitString I.card =>
        parity I.card w = false ∧
        parity n (f (embedSupport I e w)) = decide ((BitString.weight w / 2) % 2 = 1)).card := by
  refine Finset.card_nbij' (fun x => fun j : Fin I.card => x (e j).val) (embedSupport I e)
    (fun x hx => ?_) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => ?_)
  · obtain ⟨hxE, hacc⟩ := Finset.mem_filter.1 hx
    obtain ⟨hsup, hpar⟩ := (Finset.mem_filter.1 hxE).2
    have hback : embedSupport I e (fun j => x (e j).val) = x := by
      funext i
      by_cases hi : i ∈ I
      · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
      · simp only [embedSupport, dite_eq_right hi]
        cases hxi : x i
        · rfl
        · exact absurd (hsup i hxi) hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← parity_embedSupport I e, hback, hpar]
    · rw [hback, ← weight_embedSupport I e, hback]
      exact hacc
  · obtain ⟨hpar, hacc⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      supportedOn_embedSupport I e w, (parity_embedSupport I e w).trans hpar⟩, ?_⟩
    unfold parityHalvingAccepts
    rw [weight_embedSupport I e w]
    exact hacc
  · obtain ⟨hxE, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨hsup, -⟩ := (Finset.mem_filter.1 hxE).2
    funext i
    by_cases hi : i ∈ I
    · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
    · simp only [embedSupport, dite_eq_right hi]
      cases hxi : x i
      · rfl
      · exact absurd (hsup i hxi) hi
  · funext j
    simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

/-! ### 2. Pure-`Finset` decision-tree depth-1 collapse and Chebyshev tail -/

/-- Second-stage restriction encoded by `u : Fin m → Fin (2 * B)` (for `B ≥ 2`): `u i < 2` leaves
bit `i` free (probability `1 / B`), `2 ≤ u i ≤ B` fixes it to `false` (probability
`(B - 1) / (2 * B)`), and `B < u i` fixes it to `true` (probability `(B - 1) / (2 * B)`). -/
private def stageTwoAssign {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) : PartialAssignment (Fin m) :=
  fun i =>
    if (u i).val < 2 then none
    else if (u i).val ≤ B then some false
    else some true

/-- Number of coordinates left free by `stageTwoAssign B u`. -/
private def stageTwoFreeCount {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (u i).val < 2).card

private theorem card_free_stageTwoAssign {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) :
    (stageTwoAssign B u).free.card = stageTwoFreeCount B u := by
  unfold stageTwoFreeCount
  congr 1
  ext i
  simp only [PartialAssignment.mem_free, stageTwoAssign, Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs with h1 h2 <;> simp [h1]

/-- The set of variables queried anywhere in a decision tree. -/
private def treeVars {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Finset ι
  | .leaf _ => ∅
  | .node i t₀ t₁ => insert i (treeVars t₀ ∪ treeVars t₁)

/-- A decision tree is read-once if no variable is queried twice along any root-to-leaf path. -/
private def ReadOnce {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → Prop
  | .leaf _ => True
  | .node i t₀ t₁ => i ∉ treeVars t₀ ∧ i ∉ treeVars t₁ ∧ ReadOnce t₀ ∧ ReadOnce t₁

private theorem depth_prune_le {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (ρ : PartialAssignment ι) : (t.prune ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf b => simp only [DecisionTree.prune, le_refl]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune, DecisionTree.depth_node]
    cases hρ : ρ i with
    | none =>
      simp only [DecisionTree.depth_node]
      have h0 := ih₀ (Function.update ρ i (some false))
      have h1 := ih₁ (Function.update ρ i (some true))
      omega
    | some b =>
      cases b with
      | false =>
        have h0 := ih₀ ρ
        exact h0.trans (le_trans (le_max_left _ _) (Nat.le_succ _))
      | true =>
        have h1 := ih₁ ρ
        exact h1.trans (le_trans (le_max_right _ _) (Nat.le_succ _))

private theorem mem_treeVars_prune_imp_none {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (ρ : PartialAssignment ι) {j : ι}
    (hj : j ∈ treeVars (t.prune ρ)) : ρ j = none := by
  induction t generalizing ρ with
  | leaf b => simp only [DecisionTree.prune, treeVars, Finset.notMem_empty] at hj
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune] at hj
    cases hρ : ρ i with
    | none =>
      simp only [hρ, treeVars, Finset.mem_insert, Finset.mem_union] at hj
      rcases hj with rfl | h0 | h1
      · exact hρ
      · have hne : j ≠ i := by
          intro hji
          subst hji
          have := ih₀ _ h0
          simp only [Function.update_self, reduceCtorEq] at this
        have := ih₀ _ h0
        rwa [Function.update_of_ne hne] at this
      · have hne : j ≠ i := by
          intro hji
          subst hji
          have := ih₁ _ h1
          simp only [Function.update_self, reduceCtorEq] at this
        have := ih₁ _ h1
        rwa [Function.update_of_ne hne] at this
    | some b =>
      cases b with
      | false =>
        simp only [hρ] at hj
        exact ih₀ ρ hj
      | true =>
        simp only [hρ] at hj
        exact ih₁ ρ hj

private theorem readOnce_prune {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (ρ : PartialAssignment ι) : ReadOnce (t.prune ρ) := by
  induction t generalizing ρ with
  | leaf b => trivial
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.prune]
    cases hρ : ρ i with
    | none =>
      refine ⟨?_, ?_, ih₀ _, ih₁ _⟩
      · intro hi
        have := mem_treeVars_prune_imp_none t₀ _ hi
        simp only [Function.update_self, reduceCtorEq] at this
      · intro hi
        have := mem_treeVars_prune_imp_none t₁ _ hi
        simp only [Function.update_self, reduceCtorEq] at this
    | some b =>
      cases b with
      | false => exact ih₀ ρ
      | true => exact ih₁ ρ

private theorem restrict_eq_of_eq_on_treeVars {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) {ρ₁ ρ₂ : PartialAssignment ι}
    (h : ∀ j ∈ treeVars t, ρ₁ j = ρ₂ j) : t.restrict ρ₁ = t.restrict ρ₂ := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : ρ₁ i = ρ₂ i := h i (Finset.mem_insert_self i _)
    have h0 : t₀.restrict ρ₁ = t₀.restrict ρ₂ :=
      ih₀ fun j hj => h j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    have h1 : t₁.restrict ρ₁ = t₁.restrict ρ₂ :=
      ih₁ fun j hj => h j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
    simp only [DecisionTree.restrict, hi, h0, h1]

private theorem restrict_stageTwoAssign_update_of_notMem {m B : ℕ}
    (t : DecisionTree (Fin m) Bool) {i : Fin m} (hi : i ∉ treeVars t)
    (u : Fin m → Fin (2 * B)) (v : Fin (2 * B)) :
    t.restrict (stageTwoAssign B (Function.update u i v)) = t.restrict (stageTwoAssign B u) := by
  refine restrict_eq_of_eq_on_treeVars t fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp only [stageTwoAssign, Function.update_of_ne hji]

/-- Factoring out an independent coordinate `i` from a `Finset` count over `Fin m → Fin N`. -/
private theorem mul_card_filter_coord_mem_and_indep {m N : ℕ} (hN : 0 < N) (i : Fin m)
    (A : Finset (Fin N)) (Q : (Fin m → Fin N) → Prop) [DecidablePred Q]
    (hQ : ∀ u v, Q (Function.update u i v) ↔ Q u) :
    N * (Finset.univ.filter fun u : Fin m → Fin N => u i ∈ A ∧ Q u).card =
      A.card * (Finset.univ.filter Q).card := by
  let v₀ : Fin N := ⟨0, hN⟩
  have hA : (Finset.univ.filter fun u : Fin m → Fin N => u i ∈ A ∧ Q u).card =
      A.card * (Finset.univ.filter fun u : Fin m → Fin N => u i = v₀ ∧ Q u).card := by
    rw [← Finset.card_product]
    refine Finset.card_nbij'
      (fun u => (u i, Function.update u i v₀))
      (fun p => Function.update p.2 i p.1)
      (fun u hu => ?_) (fun p hp => ?_) (fun u _ => ?_) (fun p hp => ?_)
    · obtain ⟨huA, huQ⟩ := (Finset.mem_filter.1 hu).2
      exact Finset.mem_product.2 ⟨huA, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Function.update_self i v₀ u, (hQ u v₀).2 huQ⟩⟩
    · obtain ⟨hpA, hpQ⟩ := Finset.mem_product.1 hp
      obtain ⟨-, hQ2⟩ := (Finset.mem_filter.1 hpQ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, (hQ p.2 p.1).2 hQ2⟩
      dsimp only
      rw [Function.update_self]
      exact hpA
    · simp only [Function.update_idem, Function.update_eq_self]
    · obtain ⟨-, hpQ⟩ := Finset.mem_product.1 hp
      obtain ⟨hp0, -⟩ := (Finset.mem_filter.1 hpQ).2
      ext : 1
      · exact Function.update_self i p.1 p.2
      · dsimp only
        rw [Function.update_idem, Function.update_eq_self_iff.2 hp0.symm]
  have hall : (Finset.univ.filter Q).card =
      N * (Finset.univ.filter fun u : Fin m → Fin N => u i = v₀ ∧ Q u).card := by
    have h1 : (Finset.univ.filter Q) =
        (Finset.univ.filter fun u : Fin m → Fin N =>
          u i ∈ (Finset.univ : Finset (Fin N)) ∧ Q u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1]
    have := Finset.card_nbij'
      (s := Finset.univ.filter fun u : Fin m → Fin N =>
        u i ∈ (Finset.univ : Finset (Fin N)) ∧ Q u)
      (t := (Finset.univ : Finset (Fin N)) ×ˢ
        (Finset.univ.filter fun u : Fin m → Fin N => u i = v₀ ∧ Q u))
      (fun u => (u i, Function.update u i v₀))
      (fun p => Function.update p.2 i p.1)
      (fun u hu => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
        ⟨Finset.mem_univ _, Function.update_self i v₀ u, (hQ u v₀).2 (Finset.mem_filter.1 hu).2.2⟩⟩)
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
        (hQ p.2 p.1).2 (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2.2⟩)
      (fun u _ => by simp only [Function.update_idem, Function.update_eq_self])
      (fun p hp => by
        have hp0 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2.1
        ext : 1
        · exact Function.update_self i p.1 p.2
        · dsimp only
          rw [Function.update_idem, Function.update_eq_self_iff.2 hp0.symm])
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hA, hall]
  ring

private theorem card_stageTwo_buckets {B : ℕ} (hB : 2 ≤ B) :
    (Finset.univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 ∧
    (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ v.val ≤ B).card = B - 1 ∧
    (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ ¬ v.val ≤ B).card = B - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Finset.card_bij
      (s := Finset.univ.filter fun v : Fin (2 * B) => v.val < 2)
      (t := (Finset.univ : Finset (Fin 2)))
      (fun v hv => ⟨v.val, (Finset.mem_filter.1 hv).2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 2)) h))
      (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.isLt⟩,
        Fin.ext rfl⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
  · refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (B - 1))))
      (fun v hv => ⟨v.val - 2, by have := (Finset.mem_filter.1 hv).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h => by
        have h1 := (Finset.mem_filter.1 hv₁).2
        have h2 := (Finset.mem_filter.1 hv₂).2
        have hval := congrArg (Fin.val (n := B - 1)) h
        dsimp only at hval
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨k.val + 2, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans (by simp)
  · refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (B - 1))))
      (fun v hv => ⟨v.val - (B + 1), by have := (Finset.mem_filter.1 hv).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h => by
        have h1 := (Finset.mem_filter.1 hv₁).2
        have h2 := (Finset.mem_filter.1 hv₂).2
        have hval := congrArg (Fin.val (n := B - 1)) h
        dsimp only at hval
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨k.val + (B + 1), by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans (by simp)

private theorem card_filter_depth_restrict_leaf {m B k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        k ≤ ((DecisionTree.leaf b).restrict (stageTwoAssign B u)).depth).card = 0 := by
  rw [Finset.filter_false_of_mem fun u _ => by
    simp only [DecisionTree.restrict, DecisionTree.depth_leaf]; omega]
  exact Finset.card_empty

private theorem coeff_depth_one_le (B d : ℕ) (hB : 2 ≤ B) (hd : 1 ≤ d) :
    2 * B + (B - 1) * (d - 1) + (B - 1) * (d - 1) ≤ 2 * B * d := by
  have h1 : B = (B - 1) + 1 := by omega
  have h2 : d = (d - 1) + 1 := by omega
  set b' := B - 1
  set d' := d - 1
  rw [h1, h2]
  have : 2 * (b' + 1) * (d' + 1) = 2 * (b' + 1) + b' * d' + b' * d' + 2 * d' := by ring
  omega

/-- Depth-`≥ 1` collapse bound for read-once decision trees under `stageTwoAssign B`:
at most a `t.depth / B` fraction of `u : Fin m → Fin (2 * B)` leave `t.restrict` non-constant. -/
private theorem card_filter_depth_restrict_ge_one_le_of_readOnce {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) (ht : ReadOnce t) :
    B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        1 ≤ (t.restrict (stageTwoAssign B u)).depth).card ≤ t.depth * (2 * B) ^ m := by
  induction t with
  | leaf b =>
    rw [card_filter_depth_restrict_leaf (by omega) b, mul_zero]
    exact Nat.zero_le _
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi₀, hi₁, hro₀, hro₁⟩ := ht
    obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
    set Afree : Finset (Fin (2 * B)) := Finset.univ.filter fun v => v.val < 2
    set Afalse : Finset (Fin (2 * B)) := Finset.univ.filter fun v => ¬ v.val < 2 ∧ v.val ≤ B
    set Atrue : Finset (Fin (2 * B)) := Finset.univ.filter fun v => ¬ v.val < 2 ∧ ¬ v.val ≤ B
    have hsplit : (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        1 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card ≤
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) => u i ∈ Afree ∧ True).card +
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          u i ∈ Afalse ∧ 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card +
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          u i ∈ Atrue ∧ 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card := by
      have hsub : (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          1 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth) ⊆
          ((Finset.univ.filter fun u : Fin m → Fin (2 * B) => u i ∈ Afree ∧ True) ∪
          (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afalse ∧ 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth)) ∪
          (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Atrue ∧ 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth) := by
        intro u hu
        have hdepth := (Finset.mem_filter.1 hu).2
        by_cases h1 : (u i).val < 2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
              trivial⟩))
        · by_cases h2 : (u i).val ≤ B
          · have hst : stageTwoAssign B u i = some false := by
              simp only [stageTwoAssign, ite_eq_right h1, ite_eq_left h2]
            simp only [DecisionTree.restrict, hst, Bool.cond_false] at hdepth
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hdepth⟩))
          · have hst : stageTwoAssign B u i = some true := by
              simp only [stageTwoAssign, ite_eq_right h1, ite_eq_right h2]
            simp only [DecisionTree.restrict, hst, Bool.cond_true] at hdepth
            exact Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hdepth⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcfree := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afree
      (fun _ => True) (fun _ _ => Iff.rfl)
    have hcfalse := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afalse
      (fun u => 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth)
      (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₀ hi₀])
    have hctrue := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Atrue
      (fun u => 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth)
      (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₁ hi₁])
    have huniv : (Finset.univ.filter fun _ : Fin m → Fin (2 * B) => True).card = (2 * B) ^ m := by
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hB0 := ih₀ hro₀
    have hB1 := ih₁ hro₁
    set d := (DecisionTree.node i t₀ t₁).depth
    have hd0 : t₀.depth ≤ d - 1 := by simp only [d, DecisionTree.depth_node]; omega
    have hd1 : t₁.depth ≤ d - 1 := by simp only [d, DecisionTree.depth_node]; omega
    have hd_pos : 1 ≤ d := by simp only [d, DecisionTree.depth_node]; omega
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * B)
    calc 2 * B * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card)
        ≤ B * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afree ∧ True).card) +
          B * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afalse ∧ 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          B * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Atrue ∧ 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) := by
          have := Nat.mul_le_mul_left (2 * B * B) hsplit
          linarith
      _ = B * (Afree.card * (2 * B) ^ m) +
          Afalse.card * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          Atrue.card * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) := by
          rw [hcfree, huniv, hcfalse, hctrue]; ring
      _ ≤ B * (2 * (2 * B) ^ m) +
          (B - 1) * (t₀.depth * (2 * B) ^ m) +
          (B - 1) * (t₁.depth * (2 * B) ^ m) := by
          rw [hAfree, hAfalse, hAtrue]
          gcongr
      _ ≤ B * (2 * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (2 * B) ^ m) := by gcongr
      _ ≤ 2 * B * (d * (2 * B) ^ m) := by
          have hcoeff := coeff_depth_one_le B d hB (by omega)
          calc B * (2 * (2 * B) ^ m) + (B - 1) * ((d - 1) * (2 * B) ^ m) +
                (B - 1) * ((d - 1) * (2 * B) ^ m)
              = (2 * B + (B - 1) * (d - 1) + (B - 1) * (d - 1)) * (2 * B) ^ m := by ring
            _ ≤ (2 * B * d) * (2 * B) ^ m := Nat.mul_le_mul_right _ hcoeff
            _ = 2 * B * (d * (2 * B) ^ m) := by ring

private theorem coeff_depth_two_le (B d : ℕ) (hB : 2 ≤ B) (hd : 2 ≤ d) :
    2 * B * (d - 1) + 2 * B * (d - 1) +
      (B - 1) * ((d - 1) * (d - 2)) + (B - 1) * ((d - 1) * (d - 2)) ≤
      2 * B * (d * (d - 1)) := by
  have h1 : B = (B - 1) + 1 := by omega
  have h2 : d = (d - 2) + 2 := by omega
  have h3 : d - 1 = (d - 2) + 1 := by omega
  set b' := B - 1
  set d' := d - 2
  rw [h1, h3, h2]
  have : 2 * (b' + 1) * ((d' + 2) * (d' + 1)) =
      2 * (b' + 1) * (d' + 1) + 2 * (b' + 1) * (d' + 1) +
        b' * ((d' + 1) * d') + b' * ((d' + 1) * d') + 2 * ((d' + 1) * d') := by ring
  omega

/-- Depth-`≥ 2` collapse bound for read-once decision trees under `stageTwoAssign B`:
at most a `t.depth * (t.depth - 1) / B ^ 2` fraction of `u : Fin m → Fin (2 * B)` leave
`t.restrict` with depth at least `2`. -/
private theorem card_filter_depth_restrict_ge_two_le_of_readOnce {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) (ht : ReadOnce t) :
    B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ (t.restrict (stageTwoAssign B u)).depth).card ≤
      t.depth * (t.depth - 1) * (2 * B) ^ m := by
  induction t with
  | leaf b =>
    rw [card_filter_depth_restrict_leaf (by omega) b, mul_zero]
    exact Nat.zero_le _
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi₀, hi₁, hro₀, hro₁⟩ := ht
    obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
    let Afree : Finset (Fin (2 * B)) := Finset.univ.filter fun v => v.val < 2
    let Afalse : Finset (Fin (2 * B)) := Finset.univ.filter fun v => ¬ v.val < 2 ∧ v.val ≤ B
    let Atrue : Finset (Fin (2 * B)) := Finset.univ.filter fun v => ¬ v.val < 2 ∧ ¬ v.val ≤ B
    have hsplit : (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card ≤
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          u i ∈ Afree ∧ 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card +
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          u i ∈ Afree ∧ 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card +
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          u i ∈ Afalse ∧ 2 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card +
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          u i ∈ Atrue ∧ 2 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card := by
      have hsub : (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
          2 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth) ⊆
          (((Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afree ∧ 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth) ∪
          (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afree ∧ 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth)) ∪
          (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afalse ∧ 2 ≤ (t₀.restrict (stageTwoAssign B u)).depth)) ∪
          (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Atrue ∧ 2 ≤ (t₁.restrict (stageTwoAssign B u)).depth) := by
        intro u hu
        have hdepth := (Finset.mem_filter.1 hu).2
        by_cases h1 : (u i).val < 2
        · have hst : stageTwoAssign B u i = none := by simp only [stageTwoAssign, ite_eq_left h1]
          simp only [DecisionTree.restrict, hst, DecisionTree.depth_node] at hdepth
          have hor : 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth ∨
              1 ≤ (t₁.restrict (stageTwoAssign B u)).depth := by omega
          rcases hor with h0 | h1'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h0⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h1'⟩)))
        · by_cases h2 : (u i).val ≤ B
          · have hst : stageTwoAssign B u i = some false := by
              simp only [stageTwoAssign, ite_eq_right h1, ite_eq_left h2]
            simp only [DecisionTree.restrict, hst, Bool.cond_false] at hdepth
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hdepth⟩))
          · have hst : stageTwoAssign B u i = some true := by
              simp only [stageTwoAssign, ite_eq_right h1, ite_eq_right h2]
            simp only [DecisionTree.restrict, hst, Bool.cond_true] at hdepth
            exact Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, hdepth⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hcfree0 := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afree
      (fun u => 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth)
      (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₀ hi₀])
    have hcfree1 := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afree
      (fun u => 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth)
      (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₁ hi₁])
    have hcfalse := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afalse
      (fun u => 2 ≤ (t₀.restrict (stageTwoAssign B u)).depth)
      (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₀ hi₀])
    have hctrue := mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Atrue
      (fun u => 2 ≤ (t₁.restrict (stageTwoAssign B u)).depth)
      (fun u v => by rw [restrict_stageTwoAssign_update_of_notMem t₁ hi₁])
    have h10 := card_filter_depth_restrict_ge_one_le_of_readOnce hB t₀ hro₀
    have h11 := card_filter_depth_restrict_ge_one_le_of_readOnce hB t₁ hro₁
    have h20 := ih₀ hro₀
    have h21 := ih₁ hro₁
    set d := (DecisionTree.node i t₀ t₁).depth
    have hd0 : t₀.depth ≤ d - 1 := by simp only [d, DecisionTree.depth_node]; omega
    have hd1 : t₁.depth ≤ d - 1 := by simp only [d, DecisionTree.depth_node]; omega
    have hd0' : t₀.depth - 1 ≤ d - 2 := by omega
    have hd1' : t₁.depth - 1 ≤ d - 2 := by omega
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * B)
    calc 2 * B * (B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth).card)
        ≤ B ^ 2 * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afree ∧ 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          B ^ 2 * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afree ∧ 1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) +
          B ^ 2 * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Afalse ∧ 2 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          B ^ 2 * (2 * B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            u i ∈ Atrue ∧ 2 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) := by
          have := Nat.mul_le_mul_left (2 * B * B ^ 2) hsplit
          linarith
      _ = Afree.card * B * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          Afree.card * B * (B * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) +
          Afalse.card * (B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ (t₀.restrict (stageTwoAssign B u)).depth).card) +
          Atrue.card * (B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
            2 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card) := by
          rw [hcfree0, hcfree1, hcfalse, hctrue]; ring
      _ ≤ 2 * B * (t₀.depth * (2 * B) ^ m) +
          2 * B * (t₁.depth * (2 * B) ^ m) +
          (B - 1) * (t₀.depth * (t₀.depth - 1) * (2 * B) ^ m) +
          (B - 1) * (t₁.depth * (t₁.depth - 1) * (2 * B) ^ m) := by
          rw [hAfree, hAfalse, hAtrue]
          gcongr
      _ ≤ 2 * B * ((d - 1) * (2 * B) ^ m) +
          2 * B * ((d - 1) * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (d - 2) * (2 * B) ^ m) +
          (B - 1) * ((d - 1) * (d - 2) * (2 * B) ^ m) := by gcongr
      _ ≤ 2 * B * (d * (d - 1) * (2 * B) ^ m) := by
          have hcoeff : 2 * B * (d - 1) + 2 * B * (d - 1) +
              (B - 1) * ((d - 1) * (d - 2)) + (B - 1) * ((d - 1) * (d - 2)) ≤
              2 * B * (d * (d - 1)) := by
            rcases Nat.lt_or_ge d 2 with hdlt | hdge
            · have : d - 1 = 0 := by
                simp only [d, DecisionTree.depth_node] at hdlt ⊢; omega
              simp only [this, mul_zero, zero_mul, add_zero, le_refl]
            · exact coeff_depth_two_le B d hB hdge
          calc 2 * B * ((d - 1) * (2 * B) ^ m) + 2 * B * ((d - 1) * (2 * B) ^ m) +
                (B - 1) * ((d - 1) * (d - 2) * (2 * B) ^ m) +
                (B - 1) * ((d - 1) * (d - 2) * (2 * B) ^ m)
              = (2 * B * (d - 1) + 2 * B * (d - 1) + (B - 1) * ((d - 1) * (d - 2)) +
                  (B - 1) * ((d - 1) * (d - 2))) * (2 * B) ^ m := by ring
            _ ≤ (2 * B * (d * (d - 1))) * (2 * B) ^ m := Nat.mul_le_mul_right _ hcoeff
            _ = 2 * B * (d * (d - 1) * (2 * B) ^ m) := by ring

/-- Decision-tree depth-`≥ 2` collapse bound (for any decision tree, after pruning repeated
queries). -/
private theorem card_filter_depth_restrict_ge_two_le {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) :
    B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ ((t.prune PartialAssignment.empty).restrict (stageTwoAssign B u)).depth).card ≤
      t.depth * (t.depth - 1) * (2 * B) ^ m :=
  (card_filter_depth_restrict_ge_two_le_of_readOnce hB _ (readOnce_prune t _)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (depth_prune_le t _)
      (Nat.sub_le_sub_right (depth_prune_le t _) 1)))

/-- Pure-`Finset` Chebyshev tail for `stageTwoFreeCount B u`: at most a `4 * B / m` fraction of
`u : Fin m → Fin (2 * B)` leave at most `m / (2 * B)` free bits. -/
private theorem card_filter_stageTwoFreeCount_le {m B : ℕ} (hB : 2 ≤ B) :
    m * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 * B * stageTwoFreeCount B u ≤ m).card ≤ 4 * B * (2 * B) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let X : Fin (2 * B) → ℤ := fun v => if v.val < 2 then (B : ℤ) - 1 else -1
  have hAfree : (Finset.univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 :=
    (card_stageTwo_buckets hB).1
  have hAnot : (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2).card = 2 * B - 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * B))))
      (fun v => v.val < 2)
    rw [Finset.card_univ, Fintype.card_fin, hAfree] at h
    omega
  have hXsum : ∑ v : Fin (2 * B), X v = 0 := by
    simp only [X, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hAfree, hAnot]
    have : ((2 * B - 2 : ℕ) : ℤ) = 2 * (B : ℤ) - 2 := by omega
    rw [this]
    ring
  have hXsq : ∑ v : Fin (2 * B), (X v) ^ 2 = 2 * (B : ℤ) * ((B : ℤ) - 1) := by
    have hsq : ∀ v : Fin (2 * B), (X v) ^ 2 = if v.val < 2 then ((B : ℤ) - 1) ^ 2 else 1 := by
      intro v
      simp only [X]
      split_ifs <;> ring
    simp only [hsq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hAfree, hAnot]
    have : ((2 * B - 2 : ℕ) : ℤ) = 2 * (B : ℤ) - 2 := by omega
    rw [this]
    ring
  have hsum_u (u : Fin m → Fin (2 * B)) :
      ∑ i : Fin m, X (u i) = (B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ) := by
    simp only [X, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun i : Fin m => (u i).val < 2).card =
        stageTwoFreeCount B u := rfl
    have hc' : (Finset.univ.filter fun i : Fin m => ¬ (u i).val < 2).card =
        m - stageTwoFreeCount B u := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun i => (u i).val < 2)
      rw [Finset.card_univ, Fintype.card_fin, hc] at h
      omega
    have hle : stageTwoFreeCount B u ≤ m := by
      simpa only [stageTwoFreeCount, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => (u i).val < 2)
    rw [hc, hc']
    have hsub : ((m - stageTwoFreeCount B u : ℕ) : ℤ) = (m : ℤ) - (stageTwoFreeCount B u : ℤ) := by
      omega
    rw [hsub]
    ring
  have hdiag (i : Fin m) :
      ∑ u : Fin m → Fin (2 * B), (X (u i)) ^ 2 = ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m := by
    let e := Equiv.piSplitAt i (fun _ : Fin m => Fin (2 * B))
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hev (v : Fin (2 * B)) (rest : (j : {j : Fin m // j ≠ i}) → Fin (2 * B)) :
        e.symm (v, rest) i = v := by
      simp only [e, Equiv.piSplitAt_symm_apply, dite_true]
    simp only [hev, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Fintype.card_subtype_compl, Fintype.card_subtype_eq, nsmul_eq_mul]
    rw [← Finset.mul_sum, hXsq]
    have hpow : (2 * (B : ℤ)) ^ m = 2 * (B : ℤ) * (2 * (B : ℤ)) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hpow]
    ring
  have hoff (i j : Fin m) (hij : i ≠ j) :
      ∑ u : Fin m → Fin (2 * B), X (u i) * X (u j) = 0 := by
    let e := Equiv.piSplitAt i (fun _ : Fin m => Fin (2 * B))
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hevi (v : Fin (2 * B)) (rest : (k : {k : Fin m // k ≠ i}) → Fin (2 * B)) :
        e.symm (v, rest) i = v := by
      simp only [e, Equiv.piSplitAt_symm_apply, dite_true]
    have hevj (v : Fin (2 * B)) (rest : (k : {k : Fin m // k ≠ i}) → Fin (2 * B)) :
        e.symm (v, rest) j = rest ⟨j, hij.symm⟩ := by
      simp only [e, Equiv.piSplitAt_symm_apply, dite_eq_right hij.symm]
    simp only [hevi, hevj, ← Finset.mul_sum, ← Finset.sum_mul, hXsum, zero_mul]
  have hvar : ∑ u : Fin m → Fin (2 * B),
      ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 =
      (m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m := by
    calc ∑ u : Fin m → Fin (2 * B), ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2
        = ∑ u : Fin m → Fin (2 * B), (∑ i : Fin m, X (u i)) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => by rw [hsum_u]
      _ = ∑ u : Fin m → Fin (2 * B), ∑ i : Fin m, ∑ j : Fin m, X (u i) * X (u j) := by
          refine Finset.sum_congr rfl fun u _ => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ u : Fin m → Fin (2 * B), X (u i) * X (u j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ u : Fin m → Fin (2 * B), (X (u i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun u _ => (sq (X (u i))).symm
          · intro j _ hji
            exact hoff i j hji.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = ∑ _i : Fin m, ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m :=
          Finset.sum_congr rfl fun i _ => hdiag i
      _ = (m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  set S := Finset.univ.filter fun u : Fin m → Fin (2 * B) => 2 * B * stageTwoFreeCount B u ≤ m
  have hcheb : (m : ℤ) ^ 2 * (S.card : ℤ) ≤
      4 * (m : ℤ) * (B : ℤ) * (2 * (B : ℤ)) ^ m := by
    calc (m : ℤ) ^ 2 * (S.card : ℤ)
        = ∑ _u ∈ S, (m : ℤ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, 4 * ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hle : 2 * B * stageTwoFreeCount B u ≤ m := (Finset.mem_filter.1 hu).2
          have hleZ : 2 * (B : ℤ) * (stageTwoFreeCount B u : ℤ) ≤ (m : ℤ) := by exact_mod_cast hle
          have hsub : (m : ℤ) ≤ 2 * ((m : ℤ) - (B : ℤ) * (stageTwoFreeCount B u : ℤ)) := by linarith
          have hmul := mul_le_mul hsub hsub (Nat.cast_nonneg m) (by linarith)
          linarith [sq (m : ℤ),
            show 4 * ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 =
              (2 * ((m : ℤ) - (B : ℤ) * (stageTwoFreeCount B u : ℤ))) *
              (2 * ((m : ℤ) - (B : ℤ) * (stageTwoFreeCount B u : ℤ))) by ring]
      _ ≤ ∑ u : Fin m → Fin (2 * B), 4 * ((B : ℤ) * (stageTwoFreeCount B u : ℤ) - (m : ℤ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun u => by positivity
      _ = 4 * ((m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m) := by
          rw [← Finset.mul_sum, hvar]
      _ ≤ 4 * (m : ℤ) * (B : ℤ) * (2 * (B : ℤ)) ^ m := by
          have : (0 : ℤ) ≤ (m : ℤ) * (2 * (B : ℤ)) ^ m := by positivity
          linarith [show 4 * (m : ℤ) * (B : ℤ) * (2 * (B : ℤ)) ^ m -
            4 * ((m : ℤ) * ((B : ℤ) - 1) * (2 * (B : ℤ)) ^ m) =
            4 * ((m : ℤ) * (2 * (B : ℤ)) ^ m) by ring]
  have hchebNat : m * (m * S.card) ≤ m * (4 * B * (2 * B) ^ m) := by
    have hZ : ((m * (m * S.card) : ℕ) : ℤ) ≤ ((m * (4 * B * (2 * B) ^ m) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.1 hZ
  exact Nat.le_of_mul_le_mul_left hchebNat hm

/-! ### 3. Complex-product Fourier bound for depth-`≤ 1` (affine) parity -/

private theorem exists_parityOn_xor_const_of_depth_le_one {k : ℕ}
    (t : DecisionTree (Fin k) Bool) (hd : t.depth ≤ 1) :
    ∃ (S : Finset (Fin k)) (c : Bool), ∀ w : BitString k, t.eval w = (parityOn S w ^^ c) := by
  cases t with
  | leaf b =>
    exact ⟨∅, b, fun w => by simp only [DecisionTree.eval_leaf, parityOn_empty, Bool.false_xor]⟩
  | node i t₀ t₁ =>
    simp only [DecisionTree.depth_node] at hd
    cases t₀ with
    | node _ _ _ => simp only [DecisionTree.depth_node] at hd; omega
    | leaf b₀ =>
      cases t₁ with
      | node _ _ _ => simp only [DecisionTree.depth_node] at hd; omega
      | leaf b₁ =>
        by_cases h : b₀ = b₁
        · subst h
          refine ⟨∅, b₀, fun w => ?_⟩
          simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, parityOn_empty, Bool.false_xor]
          cases w i <;> rfl
        · refine ⟨{i}, b₀, fun w => ?_⟩
          simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, parityOn_singleton]
          cases b₀ <;> cases b₁ <;> cases w i <;> simp_all

private theorem exists_parityOn_xor_const_of_forall_depth_le_one {k n : ℕ}
    (f : Fin n → BitString k → Bool)
    (hf : ∀ j : Fin n, ∃ t : DecisionTree (Fin k) Bool, t.Computes (f j) ∧ t.depth ≤ 1) :
    ∃ (S : Finset (Fin k)) (c : Bool), ∀ w : BitString k,
      parity n (fun j => f j w) = (parityOn S w ^^ c) := by
  choose t ht hd using hf
  have haff : ∀ j : Fin n, ∃ (S : Finset (Fin k)) (c : Bool),
      ∀ w : BitString k, f j w = (parityOn S w ^^ c) := by
    intro j
    obtain ⟨S, c, hSc⟩ := exists_parityOn_xor_const_of_depth_le_one (t j) (hd j)
    exact ⟨S, c, fun w => (ht j w).symm.trans (hSc w)⟩
  choose Sj cj hSj using haff
  have hind : ∀ A : Finset (Fin n), ∃ (S : Finset (Fin k)) (c : Bool),
      ∀ w : BitString k, parityOn A (fun j => f j w) = (parityOn S w ^^ c) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨∅, false, fun w => by simp only [parityOn_empty, Bool.xor_false]⟩
    | insert j A hj ih =>
      obtain ⟨S, c, hSc⟩ := ih
      refine ⟨symmDiff (Sj j) S, cj j ^^ c, fun w => ?_⟩
      rw [parityOn_insert hj, hSj j w, hSc w, parityOn_symmDiff]
      cases parityOn (Sj j) w <;> cases cj j <;> cases parityOn S w <;> cases c <;> rfl
  simpa only [parity] using hind Finset.univ

/-- Complex `±1` sign of a Boolean bit (`true ↦ -1`, `false ↦ 1`). -/
private def signC (b : Bool) : ℂ :=
  if b then -1 else 1

private theorem signC_xor (a b : Bool) : signC (a ^^ b) = signC a * signC b := by
  cases a <;> cases b <;> simp [signC]

private theorem signC_parityOn_prod {k : ℕ} (S : Finset (Fin k)) (w : BitString k) :
    signC (parityOn S w) = ∏ i ∈ S, signC (w i) := by
  induction S using Finset.induction_on with
  | empty => simp only [parityOn_empty, signC, Bool.false_eq_true, ↓reduceIte, Finset.prod_empty]
  | insert i S hi ih =>
    rw [parityOn_insert hi, signC_xor, Finset.prod_insert hi, ih]

private theorem signC_parityOn {k : ℕ} (S : Finset (Fin k)) (w : BitString k) :
    signC (parityOn S w) = ∏ i : Fin k, if i ∈ S then signC (w i) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : (Finset.univ.filter fun i : Fin k => i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  exact signC_parityOn_prod S w

private theorem norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private theorem norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private theorem norm_sum_full_signC_mul_pow {k : ℕ} (S : Finset (Fin k)) {ζ : ℂ}
    (hζ : ζ = Complex.I ∨ ζ = -Complex.I) :
    ‖∑ w : BitString k, signC (parityOn S w) * ζ ^ BitString.weight w‖ = (Real.sqrt 2) ^ k := by
  have hterm (w : BitString k) :
      signC (parityOn S w) * ζ ^ BitString.weight w =
        ∏ i : Fin k, (if i ∈ S then signC (w i) else 1) * ζ ^ (w i).toNat := by
    rw [signC_parityOn, BitString.weight_eq_sum_toNat, ← Finset.prod_pow_eq_pow_sum,
      Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (if i ∈ S then signC b else 1) * ζ ^ b.toNat)]
  rw [norm_prod]
  have hfac (i : Fin k) :
      ‖∑ b : Bool, (if i ∈ S then signC b else 1) * ζ ^ b.toNat‖ = Real.sqrt 2 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, signC, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false,
        pow_one, pow_zero, mul_one, neg_one_mul]
      rcases hζ with rfl | rfl
      · simpa only [neg_add_eq_sub] using norm_one_sub_I
      · simpa only [neg_neg, add_comm] using norm_one_add_I
    · simp only [hi, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, one_mul]
      rcases hζ with rfl | rfl
      · simpa only [add_comm] using norm_one_add_I
      · simpa only [neg_add_eq_sub] using norm_one_sub_I
  simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact complex-product Fourier bound for affine functions on `k` free bits with offset weight
`W₀`: `‖∑_{w : (wt w + W₀) even} (-1)^(parityOn S w) * I^(wt w + W₀)‖ ≤ (√2) ^ k`. -/
private theorem norm_sum_evenWeight_sign_I_pow_le {k : ℕ} (W₀ : ℕ) (S : Finset (Fin k)) :
    ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ ≤ (Real.sqrt 2) ^ k := by
  have htwo : (2 : ℂ) *
      ∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀) =
      Complex.I ^ W₀ * (∑ w : BitString k, signC (parityOn S w) * Complex.I ^ BitString.weight w) +
      (-Complex.I) ^ W₀ *
        (∑ w : BitString k, signC (parityOn S w) * (-Complex.I) ^ BitString.weight w) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hneg : (-Complex.I : ℂ) ^ (BitString.weight w + W₀) =
        (-1 : ℂ) ^ (BitString.weight w + W₀) * Complex.I ^ (BitString.weight w + W₀) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsplit : Complex.I ^ W₀ * (signC (parityOn S w) * Complex.I ^ BitString.weight w) +
        (-Complex.I) ^ W₀ * (signC (parityOn S w) * (-Complex.I) ^ BitString.weight w) =
        (1 + (-1 : ℂ) ^ (BitString.weight w + W₀)) *
          (signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)) := by
      have h1 : Complex.I ^ W₀ * Complex.I ^ BitString.weight w =
          Complex.I ^ (BitString.weight w + W₀) := by rw [pow_add]; ring
      have h2 : (-Complex.I : ℂ) ^ W₀ * (-Complex.I : ℂ) ^ BitString.weight w =
          (-Complex.I : ℂ) ^ (BitString.weight w + W₀) := by rw [pow_add]; ring
      calc Complex.I ^ W₀ * (signC (parityOn S w) * Complex.I ^ BitString.weight w) +
            (-Complex.I) ^ W₀ * (signC (parityOn S w) * (-Complex.I) ^ BitString.weight w)
          = signC (parityOn S w) * (Complex.I ^ W₀ * Complex.I ^ BitString.weight w) +
            signC (parityOn S w) * ((-Complex.I) ^ W₀ * (-Complex.I) ^ BitString.weight w) := by
            ring
        _ = signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀) +
            signC (parityOn S w) * ((-1 : ℂ) ^ (BitString.weight w + W₀) *
              Complex.I ^ (BitString.weight w + W₀)) := by rw [h1, h2, hneg]
        _ = (1 + (-1 : ℂ) ^ (BitString.weight w + W₀)) *
            (signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)) := by ring
    rw [hsplit]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight w + W₀) with heven | hodd
    · simp only [heven, ↓reduceIte]
      have hpow : (-1 : ℂ) ^ (BitString.weight w + W₀) = 1 :=
        (Nat.even_iff.2 heven).neg_one_pow
      rw [hpow]
      ring
    · simp only [hodd, one_ne_zero, ↓reduceIte]
      have hpow : (-1 : ℂ) ^ (BitString.weight w + W₀) = -1 :=
        (Nat.odd_iff.2 hodd).neg_one_pow
      rw [hpow]
      ring
  have hnorm_two : 2 *
      ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ ≤ 2 * (Real.sqrt 2) ^ k := by
    calc 2 * ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
            signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖
        = ‖(2 : ℂ) * ∑ w ∈ Finset.univ.filter (fun w : BitString k =>
            (BitString.weight w + W₀) % 2 = 0),
            signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ := by
          rw [norm_mul, Complex.norm_ofNat]
      _ = ‖Complex.I ^ W₀ * (∑ w : BitString k,
            signC (parityOn S w) * Complex.I ^ BitString.weight w) +
          (-Complex.I) ^ W₀ *
            (∑ w : BitString k, signC (parityOn S w) * (-Complex.I) ^ BitString.weight w)‖ := by
          rw [htwo]
      _ ≤ ‖Complex.I ^ W₀ * (∑ w : BitString k,
            signC (parityOn S w) * Complex.I ^ BitString.weight w)‖ +
          ‖(-Complex.I) ^ W₀ *
            (∑ w : BitString k, signC (parityOn S w) * (-Complex.I) ^ BitString.weight w)‖ :=
          norm_add_le _ _
      _ = (Real.sqrt 2) ^ k + (Real.sqrt 2) ^ k := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_neg, Complex.norm_I,
            one_pow, one_mul, one_mul,
            norm_sum_full_signC_mul_pow S (Or.inl rfl),
            norm_sum_full_signC_mul_pow S (Or.inr rfl)]
      _ = 2 * (Real.sqrt 2) ^ k := by ring
  linarith

private theorem card_evenOffset {k : ℕ} (hk : 1 ≤ k) (W₀ : ℕ) :
    (Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0).card =
      2 ^ (k - 1) := by
  have heq : (Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0) =
      Finset.univ.filter fun w : BitString k => parity k w = decide (W₀ % 2 = 1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, parity_eq_decide_weight]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight w) with hw | hw <;>
      rcases Nat.mod_two_eq_zero_or_one W₀ with hW | hW <;>
      simp [Nat.add_mod, hw, hW]
  rw [heq]
  cases h : decide (W₀ % 2 = 1)
  · exact card_filter_parity_eq_false hk
  · exact card_filter_parity_eq_true hk

/-- Any affine Boolean function `parityOn S w ^^ c` on `k ≥ 1` free bits with fixed-bit weight
`W₀` agrees with the parity-halving target `((weight w + W₀) / 2) % 2` on at most a
`1 / 2 + (√2)⁻¹ ^ k` fraction of the `2 ^ (k - 1)` even-weight completions. -/
theorem card_agree_affine_parityHalving_le {k : ℕ} (hk : 1 ≤ k) (W₀ : ℕ)
    (S : Finset (Fin k)) (c : Bool) :
    ((Finset.univ.filter fun w : BitString k =>
        (BitString.weight w + W₀) % 2 = 0 ∧
        (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)).card : ℝ) ≤
      (1 / 2 + (Real.sqrt 2)⁻¹ ^ k) * (2 ^ (k - 1) : ℝ) := by
  set E := Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0
  set G := E.filter fun w => (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)
  have hG_eq : G = Finset.univ.filter fun w : BitString k =>
      (BitString.weight w + W₀) % 2 = 0 ∧
      (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1) := by
    ext w
    simp only [G, E, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hG_eq]
  have hEcard : E.card = 2 ^ (k - 1) := card_evenOffset hk W₀
  have hIpow (w : BitString k) (hw : w ∈ E) :
      Complex.I ^ (BitString.weight w + W₀) =
        signC (decide (((BitString.weight w + W₀) / 2) % 2 = 1)) := by
    have hev : (BitString.weight w + W₀) % 2 = 0 := (Finset.mem_filter.1 hw).2
    have h2 : BitString.weight w + W₀ = 2 * ((BitString.weight w + W₀) / 2) := by omega
    conv_lhs => rw [h2, pow_mul, Complex.I_sq]
    rcases Nat.mod_two_eq_zero_or_one ((BitString.weight w + W₀) / 2) with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, signC, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.even_iff.2 h0).neg_one_pow
    · simp only [h1, decide_true, signC, ↓reduceIte]
      exact (Nat.odd_iff.2 h1).neg_one_pow
  have hsum_val :
      signC c * ∑ w ∈ E, signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀) =
        ((2 * (G.card : ℝ) - (E.card : ℝ) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    have hterm (w : BitString k) (hw : w ∈ E) :
        signC c * (signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)) =
          if (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)
          then (1 : ℂ) else (-1 : ℂ) := by
      rw [hIpow w hw, ← mul_assoc, mul_comm (signC c), ← signC_xor]
      cases parityOn S w ^^ c <;>
        cases decide (((BitString.weight w + W₀) / 2) % 2 = 1) <;>
        simp [signC]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
    have hcomp : (E.filter fun w =>
        ¬ (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1)).card =
        E.card - G.card := by
      have h := Finset.card_filter_add_card_filter_not (s := E)
        (fun w => (parityOn S w ^^ c) = decide (((BitString.weight w + W₀) / 2) % 2 = 1))
      exact Nat.eq_sub_of_add_eq' h
    have hGle : G.card ≤ E.card := Finset.card_filter_le _ _
    rw [hcomp]
    have hsub : ((E.card - G.card : ℕ) : ℂ) = (E.card : ℂ) - (G.card : ℂ) :=
      Nat.cast_sub hGle
    rw [hsub]
    push_cast
    ring
  have hnorm_bound : |2 * (G.card : ℝ) - (E.card : ℝ)| ≤ (Real.sqrt 2) ^ k := by
    have hsc : ‖signC c‖ = 1 := by cases c <;> simp [signC]
    calc |2 * (G.card : ℝ) - (E.card : ℝ)|
        = ‖((2 * (G.card : ℝ) - (E.card : ℝ) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖signC c * ∑ w ∈ E, signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ := by
          rw [hsum_val]
      _ = ‖∑ w ∈ E, signC (parityOn S w) * Complex.I ^ (BitString.weight w + W₀)‖ := by
          rw [norm_mul, hsc, one_mul]
      _ ≤ (Real.sqrt 2) ^ k := norm_sum_evenWeight_sign_I_pow_le W₀ S
  have hle : 2 * (G.card : ℝ) - (E.card : ℝ) ≤ (Real.sqrt 2) ^ k :=
    (le_abs_self _).trans hnorm_bound
  have hsqrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq]
      _ = Real.sqrt 2 := inv_mul_cancel_left₀ hne _
  have hpow_eq : (Real.sqrt 2)⁻¹ ^ k * (2 * (2 ^ (k - 1) : ℝ)) = (Real.sqrt 2) ^ k := by
    have h2k : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 : ℝ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [h2k, ← mul_pow, hsqrt]
  rw [hEcard, Nat.cast_pow, Nat.cast_ofNat] at hle
  linarith

/-! ### 4. Double-counting identities and Stage 1–3 combination -/

/-- Product of a two-valued function on `Fin m` equal to `a` on a `k`-element subset `S` and `b`
outside `S`. -/
private theorem prod_stageTwo_box {m : ℕ} (S : Finset (Fin m)) (k a b : ℕ) (hSc : S.card = k)
    (f : Fin m → ℕ) (hf : ∀ i, f i = if i ∈ S then a else b) :
    ∏ i : Fin m, f i = a ^ k * b ^ (m - k) := by
  simp only [hf, Finset.prod_ite, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin m => i ∈ S).card = k := by
    have : (Finset.univ.filter fun i : Fin m => i ∈ S) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [this, hSc]
  have h2 : (Finset.univ.filter fun i : Fin m => i ∉ S).card = m - k := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => i ∈ S)
    rw [Finset.card_univ, Fintype.card_fin, h1] at h
    omega
  rw [h1, h2]

/-- Exact double-counting for Stage 2: conditioned on `stageTwoFreeCount B u = k` (`1 ≤ k ≤ m`),
averaging the subcube win rate over `u` reproduces the exact global win rate on even-weight
strings. -/
private theorem stageTwo_slice_sum_eq {m B k : ℕ} (hB : 2 ≤ B) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (W₁ : ℕ) (P : BitString m → Prop) [DecidablePred P] :
    2 ^ (m - 1) *
      (∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin (2 * B) => stageTwoFreeCount B u = k),
        (Finset.univ.filter fun w : BitString m =>
          (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card) =
      2 ^ (k - 1) *
        (Finset.univ.filter fun u : Fin m → Fin (2 * B) => stageTwoFreeCount B u = k).card *
        (Finset.univ.filter fun w : BitString m =>
          (BitString.weight w + W₁) % 2 = 0 ∧ P w).card := by
  set U := Finset.univ.filter fun u : Fin m → Fin (2 * B) => stageTwoFreeCount B u = k
  set W := Finset.univ.filter fun w : BitString m => (BitString.weight w + W₁) % 2 = 0 ∧ P w
  obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
  -- Count `u ∈ U` agreeing with a fixed `w`
  have hcount_agree (w : BitString m) :
      (U.filter fun u => (stageTwoAssign B u).Agrees w).card =
        m.choose k * 2 ^ k * (B - 1) ^ (m - k) := by
    let freeSet (u : Fin m → Fin (2 * B)) : Finset (Fin m) :=
      Finset.univ.filter fun i => (u i).val < 2
    rw [Finset.card_eq_sum_card_fiberwise (f := freeSet)
      (t := (Finset.univ : Finset (Fin m)).powersetCard k) fun u hu => by
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
          (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2⟩]
    have hfiber (S : Finset (Fin m)) (hS : S ∈ (Finset.univ : Finset (Fin m)).powersetCard k) :
        ((U.filter fun u => (stageTwoAssign B u).Agrees w).filter fun u => freeSet u = S).card =
          2 ^ k * (B - 1) ^ (m - k) := by
      have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
      let box : Fin m → Finset (Fin (2 * B)) := fun i =>
        if i ∈ S then Finset.univ.filter fun v => v.val < 2
        else if w i = false then Finset.univ.filter fun v => ¬ v.val < 2 ∧ v.val ≤ B
        else Finset.univ.filter fun v => ¬ v.val < 2 ∧ ¬ v.val ≤ B
      have hset :
          ((U.filter fun u => (stageTwoAssign B u).Agrees w).filter fun u => freeSet u = S) =
          Fintype.piFinset box := by
        ext u
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨-, hagr⟩, hfs⟩ i
          by_cases hi : i ∈ S
          · simp only [box, ite_eq_left hi, Finset.mem_filter, Finset.mem_univ, true_and]
            have hi' : i ∈ freeSet u := hfs.symm ▸ hi
            exact (Finset.mem_filter.1 hi').2
          · have hnotlt : ¬ (u i).val < 2 := by
              intro hlt
              exact hi (hfs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
            simp only [box, ite_eq_right hi]
            by_cases hwi : w i = false
            · simp only [ite_eq_left hwi, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hnotlt, ?_⟩
              by_contra hgt
              have hst : stageTwoAssign B u i = some true := by
                simp only [stageTwoAssign, ite_eq_right hnotlt, ite_eq_right hgt]
              have := hagr i true hst
              rw [hwi] at this
              exact Bool.false_ne_true this
            · simp only [ite_eq_right hwi, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hnotlt, ?_⟩
              intro hle
              have hst : stageTwoAssign B u i = some false := by
                simp only [stageTwoAssign, ite_eq_right hnotlt, ite_eq_left hle]
              exact hwi (hagr i false hst)
        · intro hpi
          have hfs : freeSet u = S := by
            ext i
            simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hi := hpi i
            by_cases hiS : i ∈ S
            · simp only [box, ite_eq_left hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact iff_of_true hi hiS
            · simp only [box, ite_eq_right hiS] at hi
              split_ifs at hi <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              · exact iff_of_false hi.1 hiS
              · exact iff_of_false hi.1 hiS
          refine ⟨⟨by rw [← hScard, ← hfs]; rfl, fun i b hb => ?_⟩, hfs⟩
          have hi := hpi i
          by_cases hiS : i ∈ S
          · simp only [box, ite_eq_left hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [stageTwoAssign, ite_eq_left hi, reduceCtorEq] at hb
          · simp only [box, ite_eq_right hiS] at hi
            by_cases hwi : w i = false
            · simp only [ite_eq_left hwi, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [stageTwoAssign, ite_eq_right hi.1, ite_eq_left hi.2,
                Option.some.injEq] at hb
              rw [hwi, hb]
            · simp only [ite_eq_right hwi, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [stageTwoAssign, ite_eq_right hi.1, ite_eq_right hi.2,
                Option.some.injEq] at hb
              cases hw : w i
              · exact absurd hw hwi
              · exact hb
      rw [hset, Fintype.card_piFinset]
      refine prod_stageTwo_box S k 2 (B - 1) hScard (fun i => (box i).card) fun i => ?_
      simp only [box]
      split_ifs
      · exact hAfree
      · exact hAfalse
      · exact hAtrue
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  -- Count `U` itself
  have hcount_U : U.card = m.choose k * 2 ^ k * (2 * (B - 1)) ^ (m - k) := by
    let freeSet (u : Fin m → Fin (2 * B)) : Finset (Fin m) :=
      Finset.univ.filter fun i => (u i).val < 2
    have hcard_fib : U.card = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (U.filter fun u => freeSet u = S).card :=
      Finset.card_eq_sum_card_fiberwise (f := freeSet) (s := U)
        (t := (Finset.univ : Finset (Fin m)).powersetCard k) fun u hu =>
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hu).2⟩
    rw [hcard_fib]
    have hAnot : (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2).card = 2 * (B - 1) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * B))))
        (fun v => v.val < 2)
      rw [Finset.card_univ, Fintype.card_fin, hAfree] at h
      omega
    have hfiber (S : Finset (Fin m)) (hS : S ∈ (Finset.univ : Finset (Fin m)).powersetCard k) :
        (U.filter fun u => freeSet u = S).card = 2 ^ k * (2 * (B - 1)) ^ (m - k) := by
      have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
      let box : Fin m → Finset (Fin (2 * B)) := fun i =>
        if i ∈ S then Finset.univ.filter fun v => v.val < 2
        else Finset.univ.filter fun v => ¬ v.val < 2
      have hset : (U.filter fun u => freeSet u = S) = Fintype.piFinset box := by
        ext u
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨-, hfs⟩ i
          by_cases hi : i ∈ S
          · simp only [box, ite_eq_left hi, Finset.mem_filter, Finset.mem_univ, true_and]
            have hi' : i ∈ freeSet u := hfs.symm ▸ hi
            exact (Finset.mem_filter.1 hi').2
          · simp only [box, ite_eq_right hi, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hlt
            exact hi (hfs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        · intro hpi
          have hfs : freeSet u = S := by
            ext i
            simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hi := hpi i
            by_cases hiS : i ∈ S
            · simp only [box, ite_eq_left hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact iff_of_true hi hiS
            · simp only [box, ite_eq_right hiS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact iff_of_false hi hiS
          exact ⟨by rw [← hScard, ← hfs]; rfl, hfs⟩
      rw [hset, Fintype.card_piFinset]
      refine prod_stageTwo_box S k 2 (2 * (B - 1)) hScard (fun i => (box i).card) fun i => ?_
      simp only [box]
      split_ifs
      · exact hAfree
      · exact hAnot
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  -- Double count `(u, w) ∈ U × W` with `(stageTwoAssign B u).Agrees w`
  have hdc : ∑ u ∈ U, (Finset.univ.filter fun w : BitString m =>
        (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card =
      W.card * (m.choose k * 2 ^ k * (B - 1) ^ (m - k)) := by
    calc ∑ u ∈ U, (Finset.univ.filter fun w : BitString m =>
            (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card
        = ∑ u ∈ U, ∑ w ∈ W, if (stageTwoAssign B u).Agrees w then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext w
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
      _ = ∑ w ∈ W, ∑ u ∈ U, if (stageTwoAssign B u).Agrees w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ W, (U.filter fun u => (stageTwoAssign B u).Agrees w).card := by
          refine Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
      _ = ∑ _w ∈ W, m.choose k * 2 ^ k * (B - 1) ^ (m - k) :=
          Finset.sum_congr rfl fun w _ => hcount_agree w
      _ = W.card * (m.choose k * 2 ^ k * (B - 1) ^ (m - k)) := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [hdc, hcount_U, mul_pow]
  have hpow : 2 ^ (m - 1) = 2 ^ (k - 1) * 2 ^ (m - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  ring

/-- Exact double-counting for Stage 1: averaging the subcube win rate over
`ρ₁ ∈ PartialAssignment.withFree (Fin m) m₁` reproduces the exact global win rate. -/
private theorem stageOne_sum_eq {m m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hml : m₁ ≤ m)
    (P : BitString m → Prop) [DecidablePred P] :
    2 ^ (m - 1) *
      (∑ ρ₁ ∈ PartialAssignment.withFree (Fin m) m₁,
        (Finset.univ.filter fun x : BitString m =>
          parity m x = false ∧ ρ₁.Agrees x ∧ P x).card) =
      2 ^ (m₁ - 1) * (PartialAssignment.withFree (Fin m) m₁).card *
        (Finset.univ.filter fun x : BitString m => parity m x = false ∧ P x).card := by
  set R := PartialAssignment.withFree (Fin m) m₁
  set W := Finset.univ.filter fun x : BitString m => parity m x = false ∧ P x
  have hcount_agree (x : BitString m) :
      (R.filter fun ρ => ρ.Agrees x).card = m.choose m₁ := by
    have hpow : ((Finset.univ : Finset (Fin m)).powersetCard m₁).card = m.choose m₁ := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpow]
    refine Finset.card_nbij' PartialAssignment.free (fun S => PartialAssignment.outside S x)
      (fun ρ hρ => ?_) (fun S hS => ?_) (fun ρ hρ => ?_) (fun S _ => ?_)
    · have hρR := (Finset.mem_filter.1 hρ).1
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, PartialAssignment.mem_withFree.1 hρR⟩
    · refine Finset.mem_filter.2 ⟨PartialAssignment.mem_withFree.2 ?_, fun i b hb => ?_⟩
      · rw [PartialAssignment.free_outside]
        exact (Finset.mem_powersetCard.1 hS).2
      · simp only [PartialAssignment.outside] at hb
        split_ifs at hb
        exact Option.some.inj hb
    · have hagr := (Finset.mem_filter.1 hρ).2
      funext i
      simp only [PartialAssignment.outside]
      cases hρi : ρ i with
      | none =>
        have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hρi
        simp only [ite_eq_left hi]
      | some b =>
        have hi : i ∉ ρ.free := by simp only [PartialAssignment.mem_free, hρi, reduceCtorEq,
          not_false_eq_true]
        simp only [ite_eq_right hi, hagr i b hρi]
    · exact PartialAssignment.free_outside S x
  have hdc : ∑ ρ ∈ R, (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x).card = W.card * m.choose m₁ := by
    calc ∑ ρ ∈ R, (Finset.univ.filter fun x : BitString m =>
            parity m x = false ∧ ρ.Agrees x ∧ P x).card
        = ∑ ρ ∈ R, ∑ x ∈ W, if ρ.Agrees x then 1 else 0 := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext x
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
      _ = ∑ x ∈ W, ∑ ρ ∈ R, if ρ.Agrees x then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ W, (R.filter fun ρ => ρ.Agrees x).card := by
          refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      _ = ∑ _x ∈ W, m.choose m₁ := Finset.sum_congr rfl fun x _ => hcount_agree x
      _ = W.card * m.choose m₁ := by rw [Finset.sum_const, smul_eq_mul]
  rw [hdc, PartialAssignment.card_withFree, Fintype.card_fin]
  have hpow : 2 ^ (m - 1) = 2 ^ (m₁ - 1) * 2 ^ (m - m₁) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  ring

/-- Lifting a decision tree `t` on `Fin m` restricted by `ρ` (with `#ρ.free = m₁` and
`e : Fin m₁ ≃ ρ.free`) to a decision tree on `Fin m₁` of no greater depth. -/
private def pullBackTree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (t : DecisionTree (Fin m) Bool) : DecisionTree (Fin m₁) Bool :=
  match t with
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if h : i ∈ ρ.free then
      .node (e.symm ⟨i, h⟩) (pullBackTree ρ e t₀) (pullBackTree ρ e t₁)
    else
      cond ((ρ i).getD false) (pullBackTree ρ e t₁) (pullBackTree ρ e t₀)

private def fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : BitString m :=
  fun i => if h : i ∈ ρ.free then w (e.symm ⟨i, h⟩) else (ρ i).getD false

private theorem agrees_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : ρ.Agrees (fillFree ρ e w) := by
  intro i b hb
  have hni : i ∉ ρ.free := by
    simp only [PartialAssignment.mem_free, hb, reduceCtorEq, not_false_eq_true]
  simp only [fillFree, dite_eq_right hni, hb, Option.getD_some]

private theorem fill_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) : ρ.fill (fillFree ρ e w) = fillFree ρ e w :=
  PartialAssignment.agrees_iff_fill_eq.1 (agrees_fillFree ρ e w)

private theorem fillFree_restrict {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    {x : BitString m} (hx : ρ.Agrees x) :
    fillFree ρ e (fun j => x (e j).val) = x := by
  funext i
  by_cases hi : i ∈ ρ.free
  · simp only [fillFree, dite_eq_left hi, Equiv.apply_symm_apply]
  · simp only [fillFree, dite_eq_right hi]
    cases hρi : ρ i with
    | none => exact absurd (PartialAssignment.mem_free.2 hρi) hi
    | some b => simp only [Option.getD_some, (hx i b hρi).symm]

private theorem restrict_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) :
    (fun j : Fin m₁ => fillFree ρ e w (e j).val) = w := by
  funext j
  simp only [fillFree, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

private theorem weight_fillFree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (w : BitString m₁) :
    BitString.weight (fillFree ρ e w) =
      BitString.weight w + (Finset.univ.filter fun i : Fin m => ρ i = some true).card := by
  simp only [BitString.weight_eq_sum_toNat]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin m => i ∈ ρ.free)]
  congr 1
  · have hfree : (Finset.univ.filter fun i : Fin m => i ∈ ρ.free) = ρ.free := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfree, ← Finset.sum_attach ρ.free]
    refine Finset.sum_bij (fun a _ => e.symm a) (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => e.symm.injective h)
      (fun j _ => ⟨e j, Finset.mem_attach ρ.free (e j), e.symm_apply_apply j⟩) ?_
    intro a _
    simp only [fillFree, dite_eq_left a.property]
  · rw [Finset.card_filter,
      ← Finset.sum_subset (Finset.filter_subset (fun i : Fin m => i ∉ ρ.free) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hni : i ∉ ρ.free := (Finset.mem_filter.1 hi).2
      simp only [fillFree, dite_eq_right hni]
      cases hρ : ρ i with
      | none => exact absurd (PartialAssignment.mem_free.2 hρ) hni
      | some b => cases b <;> simp
    · intro i _ hi
      have hmem : i ∈ ρ.free := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      have hnone : ρ i = none := PartialAssignment.mem_free.1 hmem
      simp only [hnone, reduceCtorEq, ↓reduceIte]

private theorem eval_pullBackTree {m m₁ : ℕ} (ρ : PartialAssignment (Fin m)) (e : Fin m₁ ≃ ρ.free)
    (t : DecisionTree (Fin m) Bool) (w : BitString m₁) :
    (pullBackTree ρ e t).eval w = t.eval (fillFree ρ e w) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pullBackTree, DecisionTree.eval_node]
    by_cases hi : i ∈ ρ.free
    · simp only [dite_eq_left hi, DecisionTree.eval_node, fillFree, ih₀, ih₁]
    · simp only [dite_eq_right hi, fillFree]
      cases (ρ i).getD false <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]

private theorem depth_pullBackTree_le {m m₁ : ℕ} (ρ : PartialAssignment (Fin m))
    (e : Fin m₁ ≃ ρ.free) (t : DecisionTree (Fin m) Bool) :
    (pullBackTree ρ e t).depth ≤ t.depth := by
  induction t with
  | leaf b => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pullBackTree, DecisionTree.depth_node]
    by_cases hi : i ∈ ρ.free
    · simp only [dite_eq_left hi, DecisionTree.depth_node]; omega
    · simp only [dite_eq_right hi]
      cases (ρ i).getD false <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Stage 2 + Stage 3 bound on a single shallow subcube: if every output `f j : BitString m₁ → Bool`
(`j : Fin n`) has a decision tree of depth `< s`, then for `B ≥ 2`, `K ≥ 1`, `2 * B * K ≤ m₁`, the
average parity-halving win rate on `{w | (weight w + W₁) % 2 = 0}` is at most
`1 / 2 + (√2)⁻¹ ^ K + (n * s ^ 2) / B ^ 2 + 4 * B / m₁`. -/
private theorem stageTwo_shallow_subcube_bound {m₁ n s B K : ℕ}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hBK : 2 * B * K ≤ m₁) (W₁ : ℕ)
    (f : BitString m₁ → BitString n)
    (htrees : ∀ j : Fin n, ∃ t : DecisionTree (Fin m₁) Bool,
      t.Computes (fun w => f w j) ∧ t.depth < s) :
    ((Finset.univ.filter fun w : BitString m₁ =>
        (BitString.weight w + W₁) % 2 = 0 ∧
        parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)).card : ℝ) /
      (2 ^ (m₁ - 1) : ℝ) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := by
  have hm₁ : 1 ≤ m₁ := (Nat.mul_pos (by omega) hK).trans_le hBK
  choose t ht hd using htrees
  let tp : Fin n → DecisionTree (Fin m₁) Bool := fun j => (t j).prune PartialAssignment.empty
  set P : BitString m₁ → Prop :=
    fun w => parity n (f w) = decide (((BitString.weight w + W₁) / 2) % 2 = 1)
  set avg : ℝ := ((Finset.univ.filter fun w : BitString m₁ =>
    (BitString.weight w + W₁) % 2 = 0 ∧ P w).card : ℝ) / (2 ^ (m₁ - 1) : ℝ)
  have havg_le_one : avg ≤ 1 := by
    have hE := card_evenOffset hm₁ W₁
    have hle : (Finset.univ.filter fun w : BitString m₁ =>
        (BitString.weight w + W₁) % 2 = 0 ∧ P w).card ≤ 2 ^ (m₁ - 1) := by
      rw [← hE]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hw).2.1⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hle
  let subWin : (Fin m₁ → Fin (2 * B)) → ℝ := fun u =>
    if stageTwoFreeCount B u = 0 then avg
    else ((Finset.univ.filter fun w : BitString m₁ =>
      (BitString.weight w + W₁) % 2 = 0 ∧ (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ) /
      (2 ^ (stageTwoFreeCount B u - 1) : ℝ)
  have hsubWin_le_one (u : Fin m₁ → Fin (2 * B)) : subWin u ≤ 1 := by
    simp only [subWin]
    split_ifs with h0
    · exact havg_le_one
    · have hkpos : 1 ≤ stageTwoFreeCount B u := by omega
      let σ := stageTwoAssign B u
      let k := stageTwoFreeCount B u
      have hfree : σ.free.card = k := card_free_stageTwoAssign B u
      let e : Fin k ≃ σ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree])).symm
      let Wσ := (Finset.univ.filter fun i : Fin m₁ => σ i = some true).card
      have hcard_agr : (Finset.univ.filter fun w : BitString m₁ =>
          (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w).card = 2 ^ (k - 1) := by
        rw [← card_evenOffset hkpos (Wσ + W₁)]
        refine Finset.card_nbij' (fun w => fun j : Fin k => w (e j).val) (fillFree σ e)
          (fun w hw => ?_) (fun z hz => ?_) (fun w hw => ?_) (fun z _ => ?_)
        · obtain ⟨hev, hagr⟩ := (Finset.mem_filter.1 hw).2
          have hback : fillFree σ e (fun j => w (e j).val) = w := fillFree_restrict σ e hagr
          have hw' := weight_fillFree σ e (fun j => w (e j).val)
          rw [hback] at hw'
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [← Nat.add_assoc, ← hw']
          exact hev
        · have hev := (Finset.mem_filter.1 hz).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, agrees_fillFree σ e z⟩
          rw [weight_fillFree σ e z, Nat.add_assoc]
          exact hev
        · exact fillFree_restrict σ e (Finset.mem_filter.1 hw).2.2
        · exact restrict_fillFree σ e z
      rw [div_le_one (by positivity)]
      have hle : (Finset.univ.filter fun w : BitString m₁ =>
          (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧ P w).card ≤ 2 ^ (k - 1) := by
        rw [← hcard_agr]
        exact Finset.card_le_card fun w hw => by
          obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hw).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
      exact_mod_cast hle
  -- Average of `subWin u` over all `u : Fin m₁ → Fin (2 * B)` equals `avg`
  have havg_eq : ∑ u : Fin m₁ → Fin (2 * B), subWin u = ((2 * B) ^ m₁ : ℝ) * avg := by
    have hpart : ∑ u : Fin m₁ → Fin (2 * B), subWin u =
        ∑ k ∈ Finset.range (m₁ + 1),
          ∑ u ∈ Finset.univ.filter (fun u : Fin m₁ → Fin (2 * B) => stageTwoFreeCount B u = k),
            subWin u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := stageTwoFreeCount B)
        (t := Finset.range (m₁ + 1))]
      intro u _
      refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      simpa only [stageTwoFreeCount, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le (Finset.univ : Finset (Fin m₁)) (fun i => (u i).val < 2)
    rw [hpart]
    have hslice (k : ℕ) (hk : k ∈ Finset.range (m₁ + 1)) :
        ∑ u ∈ Finset.univ.filter (fun u : Fin m₁ → Fin (2 * B) => stageTwoFreeCount B u = k),
          subWin u =
          ((Finset.univ.filter fun u : Fin m₁ → Fin (2 * B) =>
            stageTwoFreeCount B u = k).card : ℝ) * avg := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine (Finset.sum_congr rfl fun u hu => ?_).trans
          (by rw [Finset.sum_const, nsmul_eq_mul])
        have h0 : stageTwoFreeCount B u = 0 := (Finset.mem_filter.1 hu).2
        simp only [subWin, ite_eq_left h0]
      · have hkm : k ≤ m₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Fin m₁ → Fin (2 * B) =>
              stageTwoFreeCount B u = k), subWin u =
            (∑ u ∈ Finset.univ.filter (fun u : Fin m₁ → Fin (2 * B) =>
              stageTwoFreeCount B u = k),
              ((Finset.univ.filter fun w : BitString m₁ =>
                (BitString.weight w + W₁) % 2 = 0 ∧
                (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ)) /
              (2 ^ (k - 1) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hku : stageTwoFreeCount B u = k := (Finset.mem_filter.1 hu).2
          have hne : stageTwoFreeCount B u ≠ 0 := by omega
          simp only [subWin, ite_eq_right hne, hku]
        rw [hcongr]
        have hnat := stageTwo_slice_sum_eq hB hkpos hkm W₁ P
        have hreal : (2 ^ (m₁ - 1) : ℝ) *
            (∑ u ∈ Finset.univ.filter (fun u : Fin m₁ → Fin (2 * B) => stageTwoFreeCount B u = k),
              ((Finset.univ.filter fun w : BitString m₁ =>
                (BitString.weight w + W₁) % 2 = 0 ∧
                (stageTwoAssign B u).Agrees w ∧ P w).card : ℝ)) =
            (2 ^ (k - 1) : ℝ) *
              ((Finset.univ.filter fun u : Fin m₁ → Fin (2 * B) =>
                stageTwoFreeCount B u = k).card : ℝ) *
              ((Finset.univ.filter fun w : BitString m₁ =>
                (BitString.weight w + W₁) % 2 = 0 ∧ P w).card : ℝ) := by
          exact_mod_cast hnat
        have h1 : (2 ^ (m₁ - 1) : ℝ) ≠ 0 := by positivity
        have h2 : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
        dsimp only [avg]
        field_simp [h1, h2]
        linarith
    rw [Finset.sum_congr rfl hslice, ← Finset.sum_mul]
    congr 1
    have hcard_sum : ∑ k ∈ Finset.range (m₁ + 1),
        (Finset.univ.filter fun u : Fin m₁ → Fin (2 * B) => stageTwoFreeCount B u = k).card =
        (2 * B) ^ m₁ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      have hall : (Finset.univ.filter fun u : Fin m₁ → Fin (2 * B) =>
          stageTwoFreeCount B u ∈ Finset.range (m₁ + 1)) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, iff_true]
        exact Nat.lt_succ_of_le (by
          simpa only [stageTwoFreeCount, Finset.card_univ, Fintype.card_fin] using
            Finset.card_filter_le (Finset.univ : Finset (Fin m₁)) (fun i => (u i).val < 2))
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcard_sum_real : ((∑ k ∈ Finset.range (m₁ + 1),
        (Finset.univ.filter fun u : Fin m₁ → Fin (2 * B) =>
          stageTwoFreeCount B u = k).card : ℕ) : ℝ) = (((2 * B) ^ m₁ : ℕ) : ℝ) :=
      congrArg Nat.cast hcard_sum
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcard_sum_real
  -- Define the bad set of `u`
  let BadFree : Finset (Fin m₁ → Fin (2 * B)) :=
    Finset.univ.filter fun u => 2 * B * stageTwoFreeCount B u ≤ m₁
  let BadDepth (j : Fin n) : Finset (Fin m₁ → Fin (2 * B)) :=
    Finset.univ.filter fun u => 2 ≤ ((tp j).restrict (stageTwoAssign B u)).depth
  let Bad : Finset (Fin m₁ → Fin (2 * B)) := BadFree ∪ Finset.univ.biUnion BadDepth
  -- For `u ∉ Bad`, apply Stage 3
  have hgood (u : Fin m₁ → Fin (2 * B)) (hu : u ∉ Bad) :
      subWin u ≤ 1 / 2 + (Real.sqrt 2)⁻¹ ^ K := by
    have hnotFree : ¬ 2 * B * stageTwoFreeCount B u ≤ m₁ := by
      intro hle
      exact hu (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩))
    have hK_le : K ≤ stageTwoFreeCount B u :=
      Nat.le_of_mul_le_mul_left (hBK.trans (Nat.le_of_not_le hnotFree)) (by omega)
    have hkpos : 1 ≤ stageTwoFreeCount B u := by omega
    have hne0 : stageTwoFreeCount B u ≠ 0 := by omega
    have hdep (j : Fin n) : ((tp j).restrict (stageTwoAssign B u)).depth ≤ 1 := by
      by_contra hgt
      exact hu (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩))
    let σ := stageTwoAssign B u
    let k := stageTwoFreeCount B u
    have hfree : σ.free.card = k := card_free_stageTwoAssign B u
    let e : Fin k ≃ σ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree])).symm
    let Wσ := (Finset.univ.filter fun i : Fin m₁ => σ i = some true).card
    have haff_trees : ∀ j : Fin n, ∃ T : DecisionTree (Fin k) Bool,
        T.Computes (fun z => f (fillFree σ e z) j) ∧ T.depth ≤ 1 := by
      intro j
      refine ⟨pullBackTree σ e ((tp j).restrict σ), fun z => ?_,
        (depth_pullBackTree_le σ e _).trans (hdep j)⟩
      rw [eval_pullBackTree, DecisionTree.eval_restrict, fill_fillFree,
        DecisionTree.eval_prune_empty, ht j]
    obtain ⟨S, c, hSc⟩ := exists_parityOn_xor_const_of_forall_depth_le_one
      (fun j z => f (fillFree σ e z) j) haff_trees
    have hcard_eq : (Finset.univ.filter fun w : BitString m₁ =>
        (BitString.weight w + W₁) % 2 = 0 ∧ σ.Agrees w ∧ P w).card =
        (Finset.univ.filter fun z : BitString k =>
          (BitString.weight z + (Wσ + W₁)) % 2 = 0 ∧
          (parityOn S z ^^ c) = decide (((BitString.weight z + (Wσ + W₁)) / 2) % 2 = 1)).card := by
      refine Finset.card_nbij' (fun w => fun j : Fin k => w (e j).val) (fillFree σ e)
        (fun w hw => ?_) (fun z hz => ?_) (fun w hw => ?_) (fun z _ => ?_)
      · obtain ⟨hev, hagr, hPw⟩ := (Finset.mem_filter.1 hw).2
        have hback : fillFree σ e (fun j => w (e j).val) = w := fillFree_restrict σ e hagr
        have hw' := weight_fillFree σ e (fun j => w (e j).val)
        rw [hback] at hw'
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← Nat.add_assoc, ← hw']; exact hev
        · rw [← hSc, hback, ← Nat.add_assoc, ← hw']
          exact hPw
      · obtain ⟨hev, hacc⟩ := (Finset.mem_filter.1 hz).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, agrees_fillFree σ e z, ?_⟩
        · rw [weight_fillFree σ e z, Nat.add_assoc]; exact hev
        · dsimp only [P]
          rw [weight_fillFree σ e z, Nat.add_assoc]
          exact (hSc z).trans hacc
      · exact fillFree_restrict σ e (Finset.mem_filter.1 hw).2.2.1
      · exact restrict_fillFree σ e z
    simp only [subWin, ite_eq_right hne0]
    rw [hcard_eq]
    have hbound := card_agree_affine_parityHalving_le hkpos (Wσ + W₁) S c
    have h2pos : (0 : ℝ) < (2 ^ (k - 1) : ℝ) := by positivity
    have hdiv : ((Finset.univ.filter fun z : BitString k =>
          (BitString.weight z + (Wσ + W₁)) % 2 = 0 ∧
          (parityOn S z ^^ c) = decide (((BitString.weight z + (Wσ + W₁)) / 2) % 2 = 1)).card : ℝ) /
        (2 ^ (k - 1) : ℝ) ≤ 1 / 2 + (Real.sqrt 2)⁻¹ ^ k := by
      rwa [div_le_iff₀ h2pos]
    refine hdiv.trans ?_
    have hle1 : (Real.sqrt 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      have : (1 : ℝ) = Real.sqrt 1 := by norm_num
      rw [this]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpow : (Real.sqrt 2)⁻¹ ^ k ≤ (Real.sqrt 2)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by positivity) hle1 hK_le
    linarith
  -- Bound `#Bad`
  have hBad_card : (Bad.card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤
      (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := by
    have hcard_le : Bad.card ≤ BadFree.card + ∑ j : Fin n, (BadDepth j).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h1 : (BadFree.card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤ 4 * (B : ℝ) / (m₁ : ℝ) := by
      have hnat := card_filter_stageTwoFreeCount_le (m := m₁) hB
      have hR : (m₁ : ℝ) * (BadFree.card : ℝ) ≤ 4 * (B : ℝ) * ((2 * B) ^ m₁ : ℝ) := by
        exact_mod_cast hnat
      have hm₁p : (0 : ℝ) < (m₁ : ℝ) := by positivity
      have hBp : (0 : ℝ) < ((2 * B) ^ m₁ : ℝ) := by positivity
      rw [div_le_div_iff₀ hBp hm₁p]
      linarith
    have h2 (j : Fin n) : ((BadDepth j).card : ℝ) / ((2 * B) ^ m₁ : ℝ) ≤
        (s ^ 2 : ℝ) / (B : ℝ) ^ 2 := by
      have hnat := card_filter_depth_restrict_ge_two_le hB (t j)
      have hts : (t j).depth * ((t j).depth - 1) ≤ s ^ 2 := by
        have hlt := hd j
        calc (t j).depth * ((t j).depth - 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
          _ = s ^ 2 := (sq s).symm
      have hnat' : B ^ 2 * (BadDepth j).card ≤ s ^ 2 * (2 * B) ^ m₁ :=
        hnat.trans (Nat.mul_le_mul_right _ hts)
      have hR : (B : ℝ) ^ 2 * ((BadDepth j).card : ℝ) ≤ (s : ℝ) ^ 2 * ((2 * B) ^ m₁ : ℝ) := by
        exact_mod_cast hnat'
      have hBp : (0 : ℝ) < ((2 * B) ^ m₁ : ℝ) := by positivity
      have hB2p : (0 : ℝ) < (B : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ hBp hB2p]
      linarith
    have hsum2 : (∑ j : Fin n, ((BadDepth j).card : ℝ)) / ((2 * B) ^ m₁ : ℝ) ≤
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      calc ∑ j : Fin n, ((BadDepth j).card : ℝ) / ((2 * B) ^ m₁ : ℝ)
          ≤ ∑ _j : Fin n, (s ^ 2 : ℝ) / (B : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => h2 j
        _ = (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hcast : (Bad.card : ℝ) ≤ (BadFree.card : ℝ) + ∑ j : Fin n, ((BadDepth j).card : ℝ) := by
      exact_mod_cast hcard_le
    calc (Bad.card : ℝ) / ((2 * B) ^ m₁ : ℝ)
        ≤ ((BadFree.card : ℝ) + ∑ j : Fin n, ((BadDepth j).card : ℝ)) / ((2 * B) ^ m₁ : ℝ) :=
          div_le_div_of_nonneg_right hcast (by positivity)
      _ = (BadFree.card : ℝ) / ((2 * B) ^ m₁ : ℝ) +
          (∑ j : Fin n, ((BadDepth j).card : ℝ)) / ((2 * B) ^ m₁ : ℝ) := add_div _ _ _
      _ ≤ 4 * (B : ℝ) / (m₁ : ℝ) + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 := add_le_add h1 hsum2
      _ = (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 + 4 * (B : ℝ) / (m₁ : ℝ) := add_comm _ _
  -- Combine good and bad `u`
  have hsum_le : ((2 * B) ^ m₁ : ℝ) * avg ≤
      (Bad.card : ℝ) + ((2 * B) ^ m₁ : ℝ) * (1 / 2 + (Real.sqrt 2)⁻¹ ^ K) := by
    rw [← havg_eq]
    have hpt (u : Fin m₁ → Fin (2 * B)) :
        subWin u ≤ (if u ∈ Bad then (1 : ℝ) else 0) + (1 / 2 + (Real.sqrt 2)⁻¹ ^ K) := by
      by_cases hu : u ∈ Bad
      · simp only [ite_eq_left hu]
        have := hsubWin_le_one u
        have : (0 : ℝ) ≤ 1 / 2 + (Real.sqrt 2)⁻¹ ^ K := by positivity
        linarith
      · simp only [ite_eq_right hu, zero_add]
        exact hgood u hu
    calc ∑ u : Fin m₁ → Fin (2 * B), subWin u
        ≤ ∑ u : Fin m₁ → Fin (2 * B),
            ((if u ∈ Bad then (1 : ℝ) else 0) + (1 / 2 + (Real.sqrt 2)⁻¹ ^ K)) :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = (Bad.card : ℝ) + ((2 * B) ^ m₁ : ℝ) * (1 / 2 + (Real.sqrt 2)⁻¹ ^ K) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
            Nat.cast_ofNat]
  have hBp : (0 : ℝ) < ((2 * B) ^ m₁ : ℝ) := by positivity
  have hdiv : avg ≤ (Bad.card : ℝ) / ((2 * B) ^ m₁ : ℝ) + (1 / 2 + (Real.sqrt 2)⁻¹ ^ K) := by
    rw [← mul_le_mul_iff_right₀ hBp, mul_add, mul_div_cancel₀ _ hBp.ne']
    linarith
  linarith

private theorem shallow_output_coord {m n s : ℕ} {ρ : PartialAssignment (Fin m)}
    (C : Cslib.Circuits.Circuit Unbounded.signature m n) (hs : 2 ≤ s)
    (hρ : ∀ k, C.program.depths k ≤ C.depth →
      Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k) (j : Fin n) :
    Shallow s ρ fun x => C.eval Unbounded.interpretation x j := by
  change Shallow s ρ fun x => C.program.trace Unbounded.interpretation x (C.outputs j)
  cases hw : C.outputs j with
  | input i => exact shallow_proj hs ρ i
  | gate k =>
    exact hρ k (by simpa only [Cslib.Circuits.Circuit.outputDepths, Function.comp_apply, hw,
      Program.wireDepths_gateWire] using C.outputDepths_le_depth j)

/-- **Core `m`-bit finite average-case ceiling for `AC⁰` on Parity Halving** (exact `C.size` and
`C.depth`, no subset-wiring overhead): any unbounded fan-in circuit `C` on `m` inputs outputting `n`
bits satisfies the explicit average-case ceiling whenever `s * (16 * s + 1) ^ C.depth ≤ m` and
`2 * B * K ≤ m / (16 * s + 1) ^ C.depth`. -/
theorem parityHalving_mbit_ac0_avg_win_le {m n s B K : ℕ}
    (C : Cslib.Circuits.Circuit Unbounded.signature m n)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ C.depth ≤ m)
    (hBK : 2 * B * K ≤ m / (16 * s + 1) ^ C.depth) :
    ((Finset.univ.filter fun w : BitString m =>
        parity m w = false ∧
        parity n (C.eval Unbounded.interpretation w) =
          decide ((BitString.weight w / 2) % 2 = 1)).card : ℝ) / (2 ^ (m - 1) : ℝ) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (C.size : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ C.depth : ℕ) : ℝ) := by
  classical
  set m₁ := m / (16 * s + 1) ^ C.depth
  have hm₁_ge_s : s ≤ m₁ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hm
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hm₁_le : m₁ ≤ m := Nat.div_le_self _ _
  set R := PartialAssignment.withFree (Fin m) m₁
  have hR_pos : 0 < R.card := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hm₁_le) (by positivity)
  set P : BitString m → Prop := fun w =>
    parity n (C.eval Unbounded.interpretation w) = decide ((BitString.weight w / 2) % 2 = 1)
  set avg : ℝ := ((Finset.univ.filter fun w : BitString m =>
    parity m w = false ∧ P w).card : ℝ) / (2 ^ (m - 1) : ℝ)
  set Bad₁ := R.filter fun ρ => ∃ k, C.program.depths k ≤ C.depth ∧
    ¬ Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k
  have hBad₁_nat : 2 ^ s * Bad₁.card ≤ C.size * R.card := by
    refine (Unbounded.two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hm
      C.depth le_rfl).trans ?_
    refine Nat.mul_le_mul_right _ ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin C.size))
        (fun k => C.program.depths k ≤ C.depth)
  have hBad₁_real : (Bad₁.card : ℝ) / (R.card : ℝ) ≤ (C.size : ℝ) / (2 : ℝ) ^ s := by
    have h1 : (2 : ℝ) ^ s * (Bad₁.card : ℝ) ≤ (C.size : ℝ) * (R.card : ℝ) := by
      exact_mod_cast hBad₁_nat
    have hRp : (0 : ℝ) < (R.card : ℝ) := by positivity
    have h2p : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    rw [div_le_div_iff₀ hRp h2p]
    linarith
  let subWin₁ : PartialAssignment (Fin m) → ℝ := fun ρ =>
    ((Finset.univ.filter fun x : BitString m => parity m x = false ∧ ρ.Agrees x ∧ P x).card : ℝ) /
      (2 ^ (m₁ - 1) : ℝ)
  have hsubWin₁_le_one (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ R) : subWin₁ ρ ≤ 1 := by
    have hfree : ρ.free.card = m₁ := PartialAssignment.mem_withFree.1 hρ
    let e : Fin m₁ ≃ ρ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree])).symm
    let Wρ := (Finset.univ.filter fun i : Fin m => ρ i = some true).card
    have hcard_agr : (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x).card = 2 ^ (m₁ - 1) := by
      rw [← card_evenOffset hm₁_pos Wρ]
      refine Finset.card_nbij' (fun x => fun j : Fin m₁ => x (e j).val) (fillFree ρ e)
        (fun x hx => ?_) (fun z hz => ?_) (fun x hx => ?_) (fun z _ => ?_)
      · obtain ⟨hpar, hagr⟩ := (Finset.mem_filter.1 hx).2
        have hback : fillFree ρ e (fun j => x (e j).val) = x := fillFree_restrict ρ e hagr
        have hw := weight_fillFree ρ e (fun j => x (e j).val)
        rw [hback] at hw
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [← hw]
        rw [parity_eq_decide_weight, decide_eq_false_iff_not] at hpar
        omega
      · have hev := (Finset.mem_filter.1 hz).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, agrees_fillFree ρ e z⟩
        rw [parity_eq_decide_weight, weight_fillFree ρ e z, decide_eq_false_iff_not]
        omega
      · exact fillFree_restrict ρ e (Finset.mem_filter.1 hx).2.2
      · exact restrict_fillFree ρ e z
    rw [div_le_one (by positivity)]
    have hle : (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x).card ≤ 2 ^ (m₁ - 1) := by
      rw [← hcard_agr]
      exact Finset.card_le_card fun x hx => by
        obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hx).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    exact_mod_cast hle
  have hgood₁ (ρ : PartialAssignment (Fin m)) (hρ : ρ ∈ R) (hnotBad : ρ ∉ Bad₁) :
      subWin₁ ρ ≤ 1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / (m₁ : ℝ) := by
    have hfree : ρ.free.card = m₁ := PartialAssignment.mem_withFree.1 hρ
    let e : Fin m₁ ≃ ρ.free := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfree])).symm
    let Wρ := (Finset.univ.filter fun i : Fin m => ρ i = some true).card
    have hgates : ∀ k, C.program.depths k ≤ C.depth →
        Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k := fun k hk => by
      by_contra hdeep
      exact hnotBad (Finset.mem_filter.2 ⟨hρ, k, hk, hdeep⟩)
    have htrees : ∀ j : Fin n, ∃ t : DecisionTree (Fin m₁) Bool,
        t.Computes (fun z => C.eval Unbounded.interpretation (fillFree ρ e z) j) ∧ t.depth < s := by
      intro j
      obtain ⟨t, ht, hdt⟩ := (shallow_output_coord C hs hgates j).exists_tree
      refine ⟨pullBackTree ρ e t, fun z => ?_, (depth_pullBackTree_le ρ e t).trans_lt hdt⟩
      rw [eval_pullBackTree, ht, fill_fillFree]
    have hcard_eq : (Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x).card =
        (Finset.univ.filter fun z : BitString m₁ =>
          (BitString.weight z + Wρ) % 2 = 0 ∧
          parity n (C.eval Unbounded.interpretation (fillFree ρ e z)) =
            decide (((BitString.weight z + Wρ) / 2) % 2 = 1)).card := by
      refine Finset.card_nbij' (fun x => fun j : Fin m₁ => x (e j).val) (fillFree ρ e)
        (fun x hx => ?_) (fun z hz => ?_) (fun x hx => ?_) (fun z _ => ?_)
      · obtain ⟨hpar, hagr, hPx⟩ := (Finset.mem_filter.1 hx).2
        have hback : fillFree ρ e (fun j => x (e j).val) = x := fillFree_restrict ρ e hagr
        have hw := weight_fillFree ρ e (fun j => x (e j).val)
        rw [hback] at hw
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hw]
          rw [parity_eq_decide_weight, decide_eq_false_iff_not] at hpar
          omega
        · rw [hback, ← hw]
          exact hPx
      · obtain ⟨hev, hacc⟩ := (Finset.mem_filter.1 hz).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, agrees_fillFree ρ e z, ?_⟩
        · rw [parity_eq_decide_weight, weight_fillFree ρ e z, decide_eq_false_iff_not]
          omega
        · dsimp only [P]
          rw [weight_fillFree ρ e z]
          exact hacc
      · exact fillFree_restrict ρ e (Finset.mem_filter.1 hx).2.2.1
      · exact restrict_fillFree ρ e z
    dsimp only [subWin₁]
    rw [hcard_eq]
    exact stageTwo_shallow_subcube_bound hB hK hBK Wρ
      (fun z => C.eval Unbounded.interpretation (fillFree ρ e z)) htrees
  have havg_eq : ∑ ρ ∈ R, subWin₁ ρ = (R.card : ℝ) * avg := by
    dsimp only [subWin₁, avg]
    rw [← Finset.sum_div]
    have hnat := stageOne_sum_eq hm₁_pos hm₁_le P
    have hR : (2 ^ (m - 1) : ℝ) * (∑ ρ ∈ R, ((Finset.univ.filter fun x : BitString m =>
        parity m x = false ∧ ρ.Agrees x ∧ P x).card : ℝ)) =
      (2 ^ (m₁ - 1) : ℝ) * (R.card : ℝ) *
        ((Finset.univ.filter fun x : BitString m => parity m x = false ∧ P x).card : ℝ) := by
      exact_mod_cast hnat
    have h1 : (2 ^ (m - 1) : ℝ) ≠ 0 := by positivity
    have h2 : (2 ^ (m₁ - 1) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    linarith
  set bound := 1 / 2 + (Real.sqrt 2)⁻¹ ^ K + (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
    4 * (B : ℝ) / (m₁ : ℝ)
  have hsum_le : (R.card : ℝ) * avg ≤ (Bad₁.card : ℝ) + (R.card : ℝ) * bound := by
    rw [← havg_eq]
    calc ∑ ρ ∈ R, subWin₁ ρ
        ≤ ∑ ρ ∈ R, ((if ρ ∈ Bad₁ then (1 : ℝ) else 0) + bound) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          by_cases hbad : ρ ∈ Bad₁
          · simp only [ite_eq_left hbad]
            have := hsubWin₁_le_one ρ hρ
            have : (0 : ℝ) ≤ bound := by positivity
            linarith
          · simp only [ite_eq_right hbad, zero_add]
            exact hgood₁ ρ hρ hbad
      _ = (Bad₁.card : ℝ) + (R.card : ℝ) * bound := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
  have hRp : (0 : ℝ) < (R.card : ℝ) := by positivity
  have hdiv : avg ≤ (Bad₁.card : ℝ) / (R.card : ℝ) + bound := by
    rw [← mul_le_mul_iff_right₀ hRp, mul_add, mul_div_cancel₀ _ hRp.ne']
    linarith
  dsimp only [avg, bound] at hdiv
  linarith

/-- **Finite average-case ceiling for `AC⁰` on Parity Halving over any subset `I ⊆ Fin n`**:
for any unbounded fan-in circuit `C` of size `C.size` and depth `C.depth`, any subset `I` of size
`m = I.card`, and parameters `s ≥ 2`, `B ≥ 2`, `K ≥ 1` with `s * (16 * s + 1) ^ (C.depth + 1) ≤ m`
and `2 * B * K ≤ m / (16 * s + 1) ^ (C.depth + 1)`, the uniform average winning probability on
`evenSupported I` is bounded explicitly. -/
theorem parityHalving_ac0_avg_win_le {n s B K : ℕ}
    (I : Finset (Fin n)) (C : Cslib.Circuits.Circuit Unbounded.signature n n)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ (C.depth + 1) ≤ I.card)
    (hBK : 2 * B * K ≤ I.card / (16 * s + 1) ^ (C.depth + 1)) :
    parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((C.size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let C' := restrictUnboundedCircuitToSubset I e C
  have hI1 : 1 ≤ I.card :=
    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))).trans_le hm
  have hd : C'.depth ≤ C.depth + 1 := depth_restrictUnboundedCircuitToSubset_le I e C
  have hsize : C'.size = C.size + 1 := size_restrictUnboundedCircuitToSubset I e C
  have hm' : s * (16 * s + 1) ^ C'.depth ≤ I.card :=
    (Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by omega) hd)).trans hm
  have hdiv_le : I.card / (16 * s + 1) ^ (C.depth + 1) ≤ I.card / (16 * s + 1) ^ C'.depth :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hd) (Nat.pow_pos (by omega))
  have hBK' : 2 * B * K ≤ I.card / (16 * s + 1) ^ C'.depth := hBK.trans hdiv_le
  have hmain := parityHalving_mbit_ac0_avg_win_le C' hs hB hK hm' hBK'
  have heval_eq : parityHalvingAvgWin I (C.eval Unbounded.interpretation) =
      ((Finset.univ.filter fun w : BitString I.card =>
        parity I.card w = false ∧
        parity n (C'.eval Unbounded.interpretation w) =
          decide ((BitString.weight w / 2) % 2 = 1)).card : ℝ) / (2 ^ (I.card - 1) : ℝ) := by
    unfold parityHalvingAvgWin
    rw [card_evenSupported hI1, card_filter_evenSupported_eq I e]
    simp only [C', eval_restrictUnboundedCircuitToSubset, Nat.cast_pow, Nat.cast_ofNat]
  rw [heval_eq]
  refine hmain.trans ?_
  rw [hsize]
  have hpos_div : 0 < I.card / (16 * s + 1) ^ (C.depth + 1) :=
    (Nat.mul_pos (by omega) hK).trans_le hBK
  have hdiv_inv : 4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ C'.depth : ℕ) : ℝ) ≤
      4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) := by
    gcongr
  linarith

/-- **Randomized / 2-round `AC⁰` convex-mixture averaging**: if every outcome `ω : Ω` selects a
subset `I ω ⊆ Fin n` of size at least `m` and an `AC⁰` circuit `C ω` of depth `≤ d` and size `≤ S`,
then any convex mixture of their Parity Halving win probabilities obeys the same finite ceiling.
This covers both 1-round randomized `AC⁰` and 2-round randomized `AC⁰` (where Round 1 selects a
monochromatic subset `I ω` of size `≥ m`). -/
theorem parityHalving_randomized_ac0_avg_win_le {Ω : Type*} [Fintype Ω] {n m d S s B K : ℕ}
    (w : Ω → ℝ) (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (I : Ω → Finset (Fin n)) (hI : ∀ ω, m ≤ (I ω).card)
    (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n)
    (hdepth : ∀ ω, (C ω).depth ≤ d) (hsize : ∀ ω, (C ω).size ≤ S)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ (d + 1) ≤ m)
    (hBK : 2 * B * K ≤ m / (16 * s + 1) ^ (d + 1)) :
    ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ) := by
  set ceiling := 1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
    (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
    4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ)
  have hpoint (ω : Ω) :
      parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤ ceiling := by
    have hd_pow : (16 * s + 1) ^ ((C ω).depth + 1) ≤ (16 * s + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hdepth ω) 1)
    have hmω : s * (16 * s + 1) ^ ((C ω).depth + 1) ≤ (I ω).card :=
      ((Nat.mul_le_mul_left s hd_pow).trans hm).trans (hI ω)
    have hdiv_le : m / (16 * s + 1) ^ (d + 1) ≤ (I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) :=
      (Nat.div_le_div_right (hI ω)).trans (Nat.div_le_div_left hd_pow (Nat.pow_pos (by omega)))
    have hBKω : 2 * B * K ≤ (I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) := hBK.trans hdiv_le
    have h1 := parityHalving_ac0_avg_win_le (I ω) (C ω) hs hB hK hmω hBKω
    have hsz : (((C ω).size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s := by
      gcongr
      exact hsize ω
    have hpos_div : 0 < m / (16 * s + 1) ^ (d + 1) :=
      (Nat.mul_pos (by omega) hK).trans_le hBK
    have hdiv_inv : 4 * (B : ℝ) / (((I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) : ℕ) : ℝ) ≤
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ) := by
      gcongr
    dsimp only [ceiling]
    linarith
  calc ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation)
      ≤ ∑ ω, w ω * ceiling :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hw_nonneg ω)
    _ = ceiling := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-! ### 5. Asymptotic `AC⁰` / randomized `AC⁰` ceiling and exact-circuit impossibility -/

private theorem exists_pow_inv_sqrt_two_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ (Real.sqrt 2)⁻¹ ^ K < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (ε⁻¹)
  refine ⟨2 * (M + 1), by omega, ?_⟩
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hpow : ((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * (M + 1)) = ((2 : ℝ) ^ (M + 1))⁻¹ := by
    rw [pow_mul, hsq, inv_pow]
  rw [hpow, inv_lt_comm₀ (by positivity) hε]
  have h2M : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
    have : M < 2 ^ (M + 1) := (Nat.lt_two_pow_self (n := M)).trans
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self M))
    exact_mod_cast this
  linarith

private theorem exists_nat_two_pow_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, (1 : ℝ) / (2 : ℝ) ^ M < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (ε⁻¹)
  refine ⟨M, ?_⟩
  rw [one_div, inv_lt_comm₀ (by positivity) hε]
  have h2M : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
  linarith

private theorem asymp_exp_le (C₀ r M t : ℕ) (ht : C₀ + r + M + 4 ≤ t) :
    C₀ + 1 + (t + 1) * r + M ≤ t ^ 2 + 2 := by
  have htr : t * (r + 1) ≤ t * t := Nat.mul_le_mul_left t (by omega)
  rw [Nat.mul_add, Nat.mul_one] at htr
  rw [Nat.add_mul, Nat.one_mul, sq]
  omega

private theorem asymp_s_le_two_sq (t u : ℕ) (ht : t ≤ 4 * u + 3) :
    t ^ 2 + 2 ≤ 2 * (4 * u + 3) ^ 2 := by
  have h1 : t ^ 2 ≤ (4 * u + 3) ^ 2 := Nat.pow_le_pow_left ht 2
  have h2 : 2 ≤ (4 * u + 3) ^ 2 :=
    Nat.le_trans (by decide : 2 ≤ 3 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
  omega

/-- **Asymptotic `AC⁰` / `RAC⁰` / 2-round `AC⁰` ceiling for Parity Halving**: for any constant
depth `d`, any polynomially bounded size function `S`, and any `ε > 0`, there exists `n₀` such that
for every `n ≥ n₀`, every subset `I ⊆ Fin n` with `2 * I.card ≥ n`, and every `AC⁰` circuit `C` of
depth `≤ d` and size `≤ S n`, `parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤ 1 / 2 + ε`
(and hence the same holds for any convex mixture / randomized / 2-round `AC⁰` protocol). -/
theorem parityHalving_ac0_asymptotic_ceiling (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Finset (Fin n)), n ≤ 2 * I.card →
      ∀ (C : Cslib.Circuits.Circuit Unbounded.signature n n), C.depth ≤ d → C.size ≤ S n →
        parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤ 1 / 2 + ε := by
  obtain ⟨K, hK1, hKlt⟩ := exists_pow_inv_sqrt_two_lt (by linarith : (0 : ℝ) < ε / 4)
  obtain ⟨M, hMlt⟩ := exists_nat_two_pow_inv_lt (by linarith : (0 : ℝ) < ε / 4)
  obtain ⟨C₀, r, hSbound⟩ := polynomiallyBounded_iff_le.1 hS
  obtain ⟨Cε, hCε⟩ := exists_nat_gt (4 / ε)
  have hpoly1 : PolynomiallyBounded fun u =>
      2 * (4 * u + 3) ^ 2 * (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1) := by fun_prop
  have hpoly2 : PolynomiallyBounded fun u =>
      32 * (Cε + 1) * ((4 * u + 3) ^ 2 + 2) ^ 2 := by fun_prop
  have hpoly3 : PolynomiallyBounded fun u =>
      16 * (K + Cε + 1) * (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1) := by fun_prop
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 hpoly1.eventually_lt_two_pow
  obtain ⟨u₂, hu₂⟩ := Filter.eventually_atTop.1 hpoly2.eventually_lt_two_pow
  obtain ⟨u₃, hu₃⟩ := Filter.eventually_atTop.1 hpoly3.eventually_lt_two_pow
  set t₀ := max (max (4 * (max u₁ (max u₂ u₃)) + 4) (C₀ + r + M + 4)) 16
  refine ⟨2 ^ t₀, fun n hn I hI C hCd hCs => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos t₀) hn
  set t := Nat.log 2 n
  have ht_ge : t₀ ≤ t := by
    simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hn
  have h2t_le : 2 ^ t ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) n
  set u := t / 4
  have hu_ge1 : u₁ ≤ u := by omega
  have hu_ge2 : u₂ ≤ u := by omega
  have hu_ge3 : u₃ ≤ u := by omega
  have ht_le_u : t ≤ 4 * u + 3 := by omega
  set s := t ^ 2 + 2
  set B := 2 ^ (3 * u)
  have hs2 : 2 ≤ s := by omega
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 3 * u := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (3 * u) := Nat.pow_le_pow_right (by omega) this
  set Q := (16 * s + 1) ^ (d + 1)
  have hs_le_u : s ≤ (4 * u + 3) ^ 2 + 2 :=
    Nat.add_le_add_right (Nat.pow_le_pow_left ht_le_u 2) 2
  have hQ_le : Q ≤ (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1) :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hs_le_u) 1) (d + 1)
  have h24u_le : 2 ^ (4 * u) ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by omega : 4 * u ≤ t)).trans h2t_le
  have hu3_lt : 16 * (K + Cε + 1) * Q < 2 ^ u :=
    (Nat.mul_le_mul_left _ hQ_le).trans_lt (hu₃ u hu_ge3)
  have hBQ_bound : 16 * (K + Cε + 1) * B * Q ≤ 2 ^ (4 * u) := by
    have h4u : 2 ^ (4 * u) = 2 ^ u * 2 ^ (3 * u) := by
      rw [← pow_add]; congr 1; omega
    rw [h4u]
    calc 16 * (K + Cε + 1) * B * Q
        = (16 * (K + Cε + 1) * Q) * B := by ring
      _ ≤ 2 ^ u * B := Nat.mul_le_mul_right B hu3_lt.le
  have h2m_ge : 2 ^ (4 * u) ≤ 2 * I.card := h24u_le.trans hI
  have hI_div_ge : 8 * (K + Cε + 1) * B ≤ I.card / Q := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]
    have h2 : 2 * (8 * (K + Cε + 1) * B * Q) ≤ 2 * I.card := by
      calc 2 * (8 * (K + Cε + 1) * B * Q) = 16 * (K + Cε + 1) * B * Q := by ring
        _ ≤ 2 ^ (4 * u) := hBQ_bound
        _ ≤ 2 * I.card := h2m_ge
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hBK : 2 * B * K ≤ I.card / Q := by
    calc 2 * B * K = (2 * K) * B := by ring
      _ ≤ (8 * (K + Cε + 1)) * B := Nat.mul_le_mul_right B (by omega)
      _ ≤ I.card / Q := hI_div_ge
  have hs_le_m : s * Q ≤ I.card := by
    have hs_le : s ≤ 2 * (4 * u + 3) ^ 2 := asymp_s_le_two_sq t u ht_le_u
    have h1 := hu₁ u hu_ge1
    have hsq : 2 * (s * Q) ≤ 2 ^ (4 * u) := by
      have h2u_le : 2 ^ u ≤ 2 ^ (4 * u - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h24 : 2 * 2 ^ (4 * u - 1) = 2 ^ (4 * u) := by
        conv_rhs => rw [show 4 * u = (4 * u - 1) + 1 by omega, pow_succ']
      calc 2 * (s * Q)
          ≤ 2 * ((2 * (4 * u + 3) ^ 2) * (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hs_le hQ_le)
        _ = 2 * (2 * (4 * u + 3) ^ 2 * (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1)) := by ring
        _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 h1.le
        _ ≤ 2 * 2 ^ (4 * u - 1) := Nat.mul_le_mul_left 2 h2u_le
        _ = 2 ^ (4 * u) := h24
    exact Nat.le_of_mul_le_mul_left (hsq.trans h2m_ge) (by omega)
  have hd_pow : (16 * s + 1) ^ (C.depth + 1) ≤ Q :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hCd 1)
  have hm_C : s * (16 * s + 1) ^ (C.depth + 1) ≤ I.card :=
    (Nat.mul_le_mul_left s hd_pow).trans hs_le_m
  have hdiv_C : I.card / Q ≤ I.card / (16 * s + 1) ^ (C.depth + 1) :=
    Nat.div_le_div_left hd_pow (Nat.pow_pos (by omega))
  have hmain := parityHalving_ac0_avg_win_le I C hs2 hB2 hK1 hm_C (hBK.trans hdiv_C)
  have hterm2 : ((C.size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s < ε / 4 := by
    have hSn : C.size + 1 ≤ (C₀ + 1) * (n + 1) ^ r := by
      have h1 : 1 ≤ (n + 1) ^ r := Nat.one_le_pow r (n + 1) (by omega)
      have h2 : C.size ≤ C₀ * (n + 1) ^ r := hCs.trans (hSbound n)
      calc C.size + 1 ≤ C₀ * (n + 1) ^ r + (n + 1) ^ r := Nat.add_le_add h2 h1
        _ = (C₀ + 1) * (n + 1) ^ r := by ring
    have hn1 : n + 1 ≤ 2 ^ (t + 1) := hn_lt
    have hC0_lt : C₀ + 1 ≤ 2 ^ (C₀ + 1) := (Nat.lt_two_pow_self (n := C₀ + 1)).le
    have hpow_le : (C.size + 1) * 2 ^ M ≤ 2 ^ s := by
      calc (C.size + 1) * 2 ^ M
          ≤ (C₀ + 1) * (n + 1) ^ r * 2 ^ M := Nat.mul_le_mul_right _ hSn
        _ ≤ 2 ^ (C₀ + 1) * (2 ^ (t + 1)) ^ r * 2 ^ M :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hC0_lt (Nat.pow_le_pow_left hn1 r))
        _ = 2 ^ (C₀ + 1 + (t + 1) * r + M) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega)
            (asymp_exp_le C₀ r M t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_ge))
    have hdiv_le : ((C.size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ (1 : ℝ) / (2 : ℝ) ^ M := by
      have hR : ((C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ s := by exact_mod_cast hpow_le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hdiv_le.trans_lt hMlt
  have hterm3 : (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 < ε / 4 := by
    have h2 : 32 * (Cε + 1) * s ^ 2 < 2 ^ u :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le_u 2)).trans_lt (hu₂ u hu_ge2)
    have hB2_eq : B ^ 2 = 2 ^ (6 * u) := by rw [← pow_mul]; congr 1; ring
    have hn_le_5u : n ≤ 2 ^ (5 * u) := by
      have : t + 1 ≤ 5 * u := by omega
      exact hn_lt.le.trans (Nat.pow_le_pow_right (by omega) this)
    have hprod : (Cε + 1) * (n * s ^ 2) ≤ B ^ 2 := by
      rw [hB2_eq]
      have h6u : 2 ^ (6 * u) = 2 ^ (5 * u) * 2 ^ u := by rw [← pow_add]; congr 1; omega
      rw [h6u]
      calc (Cε + 1) * (n * s ^ 2) = n * ((Cε + 1) * s ^ 2) := by ring
        _ ≤ 2 ^ (5 * u) * (32 * (Cε + 1) * s ^ 2) := by
            have h32 : (Cε + 1) * s ^ 2 ≤ 32 * (Cε + 1) * s ^ 2 := by
              rw [mul_assoc]
              exact Nat.le_mul_of_pos_left ((Cε + 1) * s ^ 2) (by omega)
            exact Nat.mul_le_mul hn_le_5u h32
        _ ≤ 2 ^ (5 * u) * 2 ^ u := Nat.mul_le_mul_left _ h2.le
    have hR : ((Cε : ℝ) + 1) * (n * s ^ 2 : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hprod
    have h4ε : 4 / ε < (Cε : ℝ) + 1 := by linarith
    have hlt : (4 / ε) * (n * s ^ 2 : ℝ) < (B : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) < (n * s ^ 2 : ℝ) := by positivity
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h4ε hpos) hR
    rw [div_lt_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_left hlt hε
    rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at h
    linarith
  have hterm4 : 4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) < ε / 4 := by
    have hposQ : 0 < I.card / Q :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hI_div_ge
    have h1 : 4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) ≤
        4 * (B : ℝ) / ((I.card / Q : ℕ) : ℝ) := by
      gcongr
    have h2 : 4 * (B : ℝ) / ((I.card / Q : ℕ) : ℝ) < ε / 4 := by
      have hle_nat : (Cε + 1) * (4 * B) ≤ I.card / Q := by
        have hstep : 4 * (Cε + 1) ≤ 8 * (K + Cε + 1) := by omega
        calc (Cε + 1) * (4 * B) = (4 * (Cε + 1)) * B := by ring
          _ ≤ (8 * (K + Cε + 1)) * B := Nat.mul_le_mul_right B hstep
          _ ≤ I.card / Q := hI_div_ge
      have hle' : ((Cε : ℝ) + 1) * (4 * (B : ℝ)) ≤ ((I.card / Q : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      have h4ε : 4 / ε < (Cε : ℝ) + 1 := by linarith
      have hBpos : (0 : ℝ) < 4 * (B : ℝ) := by positivity
      have hQpos : (0 : ℝ) < ((I.card / Q : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hQpos]
      have hlt : (4 / ε) * (4 * (B : ℝ)) < ((I.card / Q : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right h4ε hBpos) hle'
      have h := mul_lt_mul_of_pos_left hlt hε
      rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at h
      linarith
    exact h1.trans_lt h2
  linarith

/-- **Exact-circuit impossibility corollary**: no constant-depth, polynomially bounded `AC⁰`
circuit family solves Parity Halving with probability `1` on subsets of size `≥ n / 2` for all
sufficiently large `n`. -/
theorem parityHalving_ac0_not_exact (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Finset (Fin n)), n ≤ 2 * I.card →
      ∀ (C : Cslib.Circuits.Circuit Unbounded.signature n n), C.depth ≤ d → C.size ≤ S n →
        ∃ x ∈ evenSupported I, ¬ parityHalvingAccepts n x (C.eval Unbounded.interpretation x) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS (ε := 1 / 4) (by norm_num)
  refine ⟨max n₀ 2, fun n hn I hI C hCd hCs => ?_⟩
  have hwin := hn₀ n (le_trans (le_max_left _ _) hn) I hI C hCd hCs
  have hI1 : 1 ≤ I.card := by omega
  by_contra hall
  push Not at hall
  have hfilt : (evenSupported I).filter (fun x =>
      parityHalvingAccepts n x (C.eval Unbounded.interpretation x)) = evenSupported I :=
    Finset.filter_true_of_mem hall
  have hpos : (0 : ℝ) < ((evenSupported I).card : ℝ) := by
    rw [card_evenSupported hI1]
    positivity
  have heq1 : parityHalvingAvgWin I (C.eval Unbounded.interpretation) = 1 := by
    unfold parityHalvingAvgWin
    rw [hfilt, div_self hpos.ne']
  linarith

/-! ### 6. Shallow quantum upper bounds (`QNC⁰/qpoly` & 2-round `QNC⁰`) and separations -/

/-- Phase table `0 ↦ 1, 1 ↦ i` (the controlled-`S` phase) used by the shallow quantum Parity
Halving circuit. -/
private noncomputable def parityHalvingPhase : Fin 2 → ℂ :=
  fun a => if a = 0 then 1 else Complex.I

private theorem norm_parityHalvingPhase (a : Fin 2) : ‖parityHalvingPhase a‖ = 1 := by
  fin_cases a
  · change ‖if (0 : Fin 2) = 0 then (1 : ℂ) else Complex.I‖ = 1
    simp only [↓reduceIte, norm_one]
  · change ‖if (1 : Fin 2) = 0 then (1 : ℂ) else Complex.I‖ = 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right h10, Complex.norm_I]

/-- Depth-2, arity-`≤ 2`, input-independent coherent Round-2 circuit for `n`-bit Parity Halving
(controlled-`S` layer followed by `H` layer on the `n` data qubits). -/
noncomputable def parityHalvingRound2LayeredCircuit (n : ℕ) :
    List (List (PlacedGate (n + n * Nat.clog 2 2))) :=
  catPhaseQftLayeredCircuit 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Flattened Round-2 circuit for `n`-bit Parity Halving. -/
noncomputable abbrev parityHalvingRound2Circuit (n : ℕ) :
    Circuit (n + n * Nat.clog 2 2) :=
  (parityHalvingRound2LayeredCircuit n).flatten

/-- Extract the `n`-bit Parity Halving output string from the `n` data qubits of Round 2. -/
@[expose] def parityHalvingOutput (n : ℕ) (u : Fin (n + n * Nat.clog 2 2) → Bool) : BitString n :=
  fun i =>
    (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)

theorem parityHalvingRound2LayeredCircuit_depth (n : ℕ) :
    (parityHalvingRound2LayeredCircuit n).length = 2 :=
  catPhaseQftLayeredCircuit_depth 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

theorem parityHalvingRound2LayeredCircuit_disjoint (n : ℕ) :
    ∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L :=
  catPhaseQftLayeredCircuit_disjoint 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

theorem parityHalvingRound2LayeredCircuit_arity (n : ℕ) :
    ∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  have h := catPhaseQftLayeredCircuit_arity 2 n (by omega) parityHalvingPhase
    norm_parityHalvingPhase L hL g hg
  exact h.trans (by rw [clog_two_two])

/-- Monochromatic subset `I(z) ⊆ Fin n` of size `≥ n / 2` determined by Round-1 bond outcomes
`z : Fin (n - 1) → Fin 2`. -/
noncomputable def parityHalvingMonoSubset (n : ℕ) (z : Fin (n - 1) → Fin 2) : Finset (Fin n) :=
  let c := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose
  Finset.univ.filter fun i => prefixSum 2 n (by omega) z i = c

theorem card_parityHalvingMonoSubset (n : ℕ) (z : Fin (n - 1) → Fin 2) :
    n ≤ 2 * (parityHalvingMonoSubset n z).card := by
  unfold parityHalvingMonoSubset
  have h := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose_spec
  simpa only [Fintype.card_fin] using h

private theorem parityHalving_shiftedCat_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n → Fin 2) (c : Fin 2) (x : BitString n)
    (hx_sup : ∀ i, x i = true → s i = c) (hx_even : parity n x = false) :
    measureProb
      (Circuit.eval (parityHalvingRound2Circuit n) (tensorInputState x (shiftedCatState 2 n s)))
      (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 := by
  let b : Bool := decide ((BitString.weight x / 2) % 2 = 1)
  have hmeas := catPhaseQft_two_measure_parity n hn parityHalvingPhase norm_parityHalvingPhase
    s c x hx_sup b
  have hfilt : (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) =
      Finset.univ.filter fun u =>
        parity n (fun i => (u ∘ round2DataEmb 2 n)
          (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) = b := rfl
  rw [hfilt, show parityHalvingRound2Circuit n =
    catPhaseQftCircuit 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase from rfl, hmeas]
  have hpar0 : BitString.weight x % 2 = 0 := by
    have : decide (BitString.weight x % 2 = 1) = false := hx_even
    rw [decide_eq_false_iff_not] at this
    omega
  have hw2 : BitString.weight x = 2 * (BitString.weight x / 2) := by omega
  have hIpow : (parityHalvingPhase 1) ^ (BitString.weight x) =
      if b = true then (-1 : ℂ) else 1 := by
    have hp1 : parityHalvingPhase 1 = Complex.I := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [parityHalvingPhase, ite_eq_right h10]
    rw [hp1, hw2, pow_mul, Complex.I_sq]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight x / 2) with h0 | h1
    · have hb : b = false := by simp only [b, h0, decide_eq_false_iff_not]; omega
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Even.neg_one_pow (Nat.even_iff.2 h0)
    · have hb : b = true := by simp only [b, h1, decide_eq_true_eq]
      rw [hb]
      simp only [↓reduceIte]
      exact Odd.neg_one_pow (Nat.odd_iff.2 h1)
  have hp0 : parityHalvingPhase 0 = 1 := by simp only [parityHalvingPhase, ↓reduceIte]
  rw [hp0, one_pow, hIpow]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · norm_num
  · have h2 : (1 : ℂ) + -1 * -1 = (2 : ℂ) := by ring
    rw [h2]
    norm_num

/-- **Exact `QNC⁰/qpoly` upper bound for Parity Halving**: starting from `|x⟩ ⊗ |GHZ_n⟩`, the
single input-independent depth-2 arity-`≤ 2` coherent circuit `parityHalvingRound2LayeredCircuit n`
accepts every even-weight `x : BitString n` (`1 ≤ n`) with exact probability `1`. -/
theorem parityHalving_qnc0QPoly_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (x : BitString n) (hx_even : parity n x = false) :
    measureProb
      (Circuit.eval (parityHalvingRound2Circuit n)
        (tensorInputState x (pGHzState 2 n (by omega))))
      (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 :=
  parityHalving_shiftedCat_accepts_eq_one hn (fun _ => 0) 0 x (fun _ _ => rfl) hx_even

/-- **Exact 2-round advice-free `QNC⁰` upper bound for Parity Halving**: starting from `|0⟩`,
Round 1 (`poorMansCatLayeredCircuit 2 n`, depth `3`, arity `≤ 2`, disjoint) produces every bond
outcome `z : Fin (n - 1) → Fin 2` with exact uniform probability `2^{-(n-1)}` and normalized
post-measurement state `shiftedCatState 2 n (prefixSum 2 n (by omega) z)`; on the monochromatic
subset `parityHalvingMonoSubset n z` (size `≥ n / 2`), Round 2
(`parityHalvingRound2LayeredCircuit n`, depth `2`, arity `≤ 2`, disjoint) accepts EVERY
`x ∈ evenSupported (parityHalvingMonoSubset n z)` with exact probability `1`. -/
theorem parityHalving_twoRoundQNC0_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin 2) :
    measureProb (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
        (Finset.univ.filter fun u =>
          u ∘ catBondEmb 2 n = encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
        ((2 : ℝ) ^ (n - 1))⁻¹ ∧
      ((Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)) •
        postDataState 2 n (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
          (encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
        shiftedCatState 2 n (prefixSum 2 n (by omega) z) ∧
      n ≤ 2 * (parityHalvingMonoSubset n z).card ∧
      ∀ x ∈ evenSupported (parityHalvingMonoSubset n z),
        measureProb
          (Circuit.eval (parityHalvingRound2Circuit n)
            (tensorInputState x (shiftedCatState 2 n (prefixSum 2 n (by omega) z))))
          (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 := by
  refine ⟨poorMansCat_bondProb_eq 2 n (by omega) hn z,
    poorMansCat_postDataState 2 n (by omega) hn z,
    card_parityHalvingMonoSubset n z, fun x hx => ?_⟩
  obtain ⟨hsup, heven⟩ := (Finset.mem_filter.1 hx).2
  let c := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose
  exact parityHalving_shiftedCat_accepts_eq_one hn (prefixSum 2 n (by omega) z) c x
    (fun i hxi => (Finset.mem_filter.1 (hsup i hxi)).2) heven

/-- **Headline Separation (`QNC⁰/qpoly` vs. `AC⁰` / `RAC⁰`, Parity Halving)**: for every classical
depth `d`, polynomially bounded size `S`, and `ε > 0`, for all sufficiently large `n`:
1. The single input-independent depth-2, arity-`≤ 2`, wire-disjoint `QNC⁰/qpoly` circuit
   `parityHalvingRound2LayeredCircuit n` with unit-norm `n`-qubit advice `pGHzState 2 n` accepts
   every even-weight input `x : BitString n` with exact probability `1`;
2. Every deterministic or randomized `AC⁰` circuit of depth `≤ d` and size `≤ S n` achieves average
   winning probability at most `1 / 2 + ε` over uniform even-weight inputs. -/
theorem parityHalving_qnc0QPoly_vs_ac0 (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ((parityHalvingRound2LayeredCircuit n).length = 2 ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L) ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2) ∧
        ‖pGHzState 2 n (by omega)‖ = 1 ∧
        ∀ x ∈ evenSupported (Finset.univ : Finset (Fin n)),
          measureProb
            (Circuit.eval (parityHalvingRound2Circuit n)
              (tensorInputState x (pGHzState 2 n (by omega))))
            (Finset.univ.filter fun u =>
              parityHalvingAccepts n x (parityHalvingOutput n u)) = 1) ∧
      (∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n),
        (∀ ω, (C ω).depth ≤ d) → (∀ ω, (C ω).size ≤ S n) →
          ∑ ω, w ω * parityHalvingAvgWin (Finset.univ : Finset (Fin n))
            ((C ω).eval Unbounded.interpretation) ≤ 1 / 2 + ε) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS hε
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  refine ⟨⟨parityHalvingRound2LayeredCircuit_depth n,
    parityHalvingRound2LayeredCircuit_disjoint n,
    parityHalvingRound2LayeredCircuit_arity n,
    norm_pGHzState 2 n (by omega) hn1,
    fun x hx => parityHalving_qnc0QPoly_accepts_eq_one hn1 x (Finset.mem_filter.1 hx).2.2⟩,
    fun w hw_nn hw_sum C hCd hCs => ?_⟩
  have huniv : n ≤ 2 * (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  calc ∑ ω, w ω * parityHalvingAvgWin (Finset.univ : Finset (Fin n))
          ((C ω).eval Unbounded.interpretation)
      ≤ ∑ ω, w ω * (1 / 2 + ε) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hn₀ n hn0 Finset.univ huniv (C ω) (hCd ω) (hCs ω)) (hw_nn ω)
    _ = 1 / 2 + ε := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- **Headline Separation (2-Round Advice-Free `QNC⁰` vs. 2-Round `AC⁰` / `RAC⁰`, Parity Halving)**:
for every classical depth `d`, polynomially bounded size `S`, and `ε > 0`, for all sufficiently
large `n`:
1. The 2-round advice-free `QNC⁰` protocol starting from `|0⟩` (Round 1 depth `3`, arity `≤ 2`;
   Round 2 depth `2`, arity `≤ 2`, all layers disjoint) prepares on every bond outcome `z` (uniform
   probability `2^{-(n-1)}`) a monochromatic subset `parityHalvingMonoSubset n z` of size `≥ n / 2`
   and accepts every even-weight input supported on it with exact probability `1`;
2. Every 2-round deterministic or randomized `AC⁰` protocol (any mixture of depth-`≤ d`,
   size-`≤ S n` circuits on subsets of size `≥ n / 2`) achieves expected winning probability at
   most `1 / 2 + ε`.
-/
theorem parityHalving_twoRoundQNC0_vs_twoRoundAC0 (d : ℕ) {S : ℕ → ℕ}
    (hS : PolynomiallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ((poorMansCatLayeredCircuit 2 n (by omega)).length = 3 ∧
        (∀ L ∈ poorMansCatLayeredCircuit 2 n (by omega), IsDisjointLayer L) ∧
        (∀ L ∈ poorMansCatLayeredCircuit 2 n (by omega), ∀ g ∈ L, g.arity ≤ 2) ∧
        (parityHalvingRound2LayeredCircuit n).length = 2 ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L) ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2) ∧
        ∀ z : Fin (n - 1) → Fin 2,
          measureProb (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
              (Finset.univ.filter fun u =>
                u ∘ catBondEmb 2 n = encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
              ((2 : ℝ) ^ (n - 1))⁻¹ ∧
            ((Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)) •
              postDataState 2 n
                (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
                (encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
              shiftedCatState 2 n (prefixSum 2 n (by omega) z) ∧
            n ≤ 2 * (parityHalvingMonoSubset n z).card ∧
            ∀ x ∈ evenSupported (parityHalvingMonoSubset n z),
              measureProb
                (Circuit.eval (parityHalvingRound2Circuit n)
                  (tensorInputState x (shiftedCatState 2 n (prefixSum 2 n (by omega) z))))
                (Finset.univ.filter fun u =>
                  parityHalvingAccepts n x (parityHalvingOutput n u)) = 1) ∧
      (∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ (I : Ω → Finset (Fin n)), (∀ ω, n ≤ 2 * (I ω).card) →
        ∀ (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n),
        (∀ ω, (C ω).depth ≤ d) → (∀ ω, (C ω).size ≤ S n) →
          ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤
            1 / 2 + ε) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS hε
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  refine ⟨⟨poorMansCatLayeredCircuit_depth 2 n (by omega),
    poorMansCatLayeredCircuit_disjoint 2 n (by omega),
    fun L hL g hg => (poorMansCatLayeredCircuit_arity 2 n (by omega) L hL g hg).trans
      (by rw [clog_two_two]),
    parityHalvingRound2LayeredCircuit_depth n,
    parityHalvingRound2LayeredCircuit_disjoint n,
    parityHalvingRound2LayeredCircuit_arity n,
    fun z => parityHalving_twoRoundQNC0_accepts_eq_one hn1 z⟩,
    fun w hw_nn hw_sum I hI C hCd hCs => ?_⟩
  calc ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation)
      ≤ ∑ ω, w ω * (1 / 2 + ε) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hn₀ n hn0 (I ω) (hI ω) (C ω) (hCd ω) (hCs ω)) (hw_nn ω)
    _ = 1 / 2 + ε := by rw [← Finset.sum_mul, hw_sum, one_mul]

end Cslib.Quantum
