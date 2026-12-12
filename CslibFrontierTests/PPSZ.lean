/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.AssignSL
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Basic
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.CriticalTree
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Frozen
import CslibFrontier.Computability.Complexity.FineGrained.PPZ
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for PPZ and PPSZ core machinery

Covers PPZ random-order prefixes/swaps, `w`-implication (`1`- vs `2`-implied), AssignSL exact
probabilities on `x₀ ∨ x₁` ([Hertli, p. 7]), critical clause trees and cuts (including a
non-isolated counterexample), and frozen vs liquid variables and guess probabilities.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PPSZ

open Cslib.Logic.PL Cslib.BitString Cslib.Complexity Cslib.Complexity.PPSZ

/-! ### Shared small formulas -/

/-- `x₀ ∧ (¬x₀ ∨ x₁)`: uniquely satisfied by `x₀ = x₁ = true`. -/
private def φUnique : CNF (Fin 2) := [[(0, true)], [(0, false), (1, true)]]

private def σTrue : Fin 2 → Bool := fun _ => true

private theorem φUnique_sat : φUnique.eval σTrue = true := by decide

private theorem φUnique_len : ∀ c ∈ φUnique, c.length ≤ 2 := by decide

private theorem φUnique_unique : ∀ τ, φUnique.eval τ = true → τ = σTrue := by
  intro τ h
  have h0 : τ 0 = true := by
    have := (CNF.eval_eq_true_iff τ φUnique).mp h [(0, true)] (by simp [φUnique])
    simpa [Clause.eval, Literal.eval] using this
  have h1 : τ 1 = true := by
    have := (CNF.eval_eq_true_iff τ φUnique).mp h [(0, false), (1, true)] (by simp [φUnique])
    simpa [Clause.eval, Literal.eval, h0] using this
  funext i
  fin_cases i <;> assumption

/-- `(x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁)`: solutions have `x₀ = true` (`x₀` frozen, `x₁` liquid). -/
private def χFrozen : CNF (Fin 2) := [[(0, true), (1, true)], [(0, true), (1, false)]]

private theorem χFrozen_sat : χFrozen.eval σTrue = true := by decide

private theorem χFrozen_len : ∀ c ∈ χFrozen, c.length ≤ 2 := by decide

private theorem χFrozen_eq_true : ∀ γ : Fin 2 → Bool, χFrozen.eval γ = true → γ 0 = true := by
  decide

private theorem none_agree (σ : Fin 2 → Bool) :
    ∀ y c, (fun _ => (none : Option Bool)) y = some c → σ y = c := by
  intro y c h
  simp at h

private theorem χFrozen_not_wImplied_one : ¬WImplied χFrozen 1 (fun _ => none) 0 true := by
  rintro ⟨ψ, hψ, hlen, himp⟩
  have key : ∀ c ∈ χFrozen, ∃ σ : Fin 2 → Bool, σ 0 = false ∧ c.eval σ = true := by
    intro c hc
    simp only [χFrozen, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨![false, true], rfl, by decide⟩
    · exact ⟨![false, false], rfl, by decide⟩
  rcases ψ with _ | ⟨c, _ | ⟨d, ψ⟩⟩
  · exact absurd (himp (fun _ => false) (none_agree _) rfl) (by decide)
  · obtain ⟨σ, hσ0, hσ⟩ := key c (hψ c (List.mem_singleton_self c))
    have := himp σ (none_agree σ) (by simp [hσ])
    rw [hσ0] at this
    exact absurd this (by decide)
  · simp at hlen

/-- `x₀` on two variables: satisfied when `x₀ = true`, so `σTrue` is not isolated. -/
private def ψUnit : CNF (Fin 2) := [[(0, true)]]

/-! ### PPZ orders, prefixes, and basic PPSZ bounds -/

section BasicAndPPZ

private theorem χFrozen_wImplied_two : WImplied χFrozen 2 (fun _ => none) 0 true := by
  refine ⟨χFrozen, fun c hc => hc, le_rfl, fun σ _ h => ?_⟩
  have h1 := (CNF.eval_eq_true_iff σ χFrozen).mp h [(0, true), (1, true)] (by simp [χFrozen])
  have h2 := (CNF.eval_eq_true_iff σ χFrozen).mp h [(0, true), (1, false)] (by simp [χFrozen])
  simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false] at h1 h2
  revert h1 h2
  generalize σ 0 = a
  generalize σ 1 = b
  cases a <;> cases b <;> decide

-- PPSZ with `w = 2` sets `x₀` without guessing; with `w = 1` it must guess.
example : implied χFrozen 2 (fun _ => none) 0 = some true :=
  implied_eq_some (σ := σTrue) χFrozen_sat (none_agree _) χFrozen_wImplied_two

example : implied χFrozen 1 (fun _ => none) 0 = none := by
  unfold implied
  split_ifs with h1 h2
  · exact absurd h1 χFrozen_not_wImplied_one
  · exact absurd (h2.eq (σ := σTrue) χFrozen_sat (none_agree _)) (by decide)
  · rfl

-- PPZ and PPSZ bounds on uniquely satisfiable and unit-clause formulas.
example : (2 : ℝ) ^ (-((1 - 1 / ((2 : ℕ) : ℝ)) * (2 : ℕ))) ≤
    ((PPZ.round φUnique) fun x => some (σTrue x)).toReal :=
  PPZ.round_success (by norm_num) φUnique_sat φUnique_unique φUnique_len

example : (2 : ℝ) ^ (-((1 - 1 / ((2 : ℕ) : ℝ)) * (2 : ℕ))) ≤
    ((round φUnique 3) fun x => some (σTrue x)).toReal :=
  round_success_ppz (by norm_num) (by norm_num) φUnique_sat φUnique_unique φUnique_len

example : PPZ.round φUnique (fun x => some (σTrue x)) ≤
    round φUnique 1 (fun x => some (σTrue x)) :=
  ppz_round_apply_le le_rfl φUnique_sat

example : (1 : ℝ) ≤ ((PPZ.round ψUnit).toOuterMeasure
    {τ | ∃ σ, ψUnit.eval σ = true ∧ τ = fun x => some (σ x)}).toReal :=
  calc
    (1 : ℝ) = 2 ^ (-((1 - 1 / ((1 : ℕ) : ℝ)) * (2 : ℕ))) := by norm_num
    _ ≤ _ := PPZ.round_success_of_satisfiable le_rfl ⟨σTrue, by decide⟩ (by decide)

example : (1 : ℝ) ≤ ((round ψUnit 1).toOuterMeasure
    {τ | ∃ σ, ψUnit.eval σ = true ∧ τ = fun x => some (σ x)}).toReal :=
  calc
    (1 : ℝ) = 2 ^ (-((1 - 1 / ((1 : ℕ) : ℝ)) * (2 : ℕ))) := by norm_num
    _ ≤ _ := round_success_of_satisfiable_ppz le_rfl le_rfl ⟨σTrue, by decide⟩ (by decide)

-- Each of three variables comes last in a third of the `3! = 6` orders.
example : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) =>
    PPZ.IsLast π Finset.univ (0 : Fin 3)).card * 3 = 6 := by
  have h := PPZ.card_isLast_mul (n := 3) (S := Finset.univ) (Finset.mem_univ (0 : Fin 3))
  simpa [Nat.factorial] using h

private def π₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2

example : π₀ 0 = 2 ∧ π₀ 1 = 0 ∧ π₀ 2 = 1 := by decide
example : PPZ.prefixSet π₀ 2 = {0, 2} := by decide
example : PPZ.prefixSet π₀ 3 = insert 1 (PPZ.prefixSet π₀ 2) := PPZ.prefixSet_succ π₀ (by decide)

example : PPZ.EqOnPrefix (Equiv.swap (π₀ 1) 1 * π₀) π₀ 1 ∧
    ¬PPZ.EqOnPrefix (Equiv.swap (π₀ 1) 1 * π₀) π₀ 2 := by decide

example : PPZ.prefixSet (Equiv.swap (π₀ ⟨1, by decide⟩) 1 * π₀) 2 = {1, 2} := by
  rw [PPZ.prefixSet_swap (by decide) (by decide)]
  decide

end BasicAndPPZ

/-! ### AssignSL on `x₀ ∨ x₁` ([Hertli, p. 7]) and a frozen variable -/

section AssignSL

open Function
open Cslib.BitString.PartialAssignment (free free_update)

private def φOr : CNF (Fin 2) := [[(0, true), (1, true)]]
private def τ₀ : Fin 2 → Option Bool := fun _ => none

example : satLits φOr τ₀ = Finset.univ := by decide
example : satLits φOr (update τ₀ 0 (some false)) = {(1, true)} := by decide

private theorem assignProb_τ₀ (α : Fin 2 → Bool) :
    assignProb φOr τ₀ α = 4⁻¹ * (assignProb φOr (update τ₀ 0 (some true)) α +
      assignProb φOr (update τ₀ 0 (some false)) α + (assignProb φOr (update τ₀ 1 (some true)) α +
      assignProb φOr (update τ₀ 1 (some false)) α)) := by
  rw [assignProb_eq_sum, show satLits φOr τ₀ = Finset.univ by decide, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool,
    show (Finset.univ : Finset (Fin 2 × Bool)).card = 4 by decide]
  · norm_num
  · decide

private theorem assignProb_update (y z : Fin 2) (b : Bool) (s : ℕ) (α : Fin 2 → Bool)
    (hyz : free (update τ₀ y (some b)) = {z})
    (hs : (satLits φOr (update τ₀ y (some b))).card = s)
    (hα : IsSatExtension φOr (update (update τ₀ y (some b)) z (some (α z))) α) :
    assignProb φOr (update τ₀ y (some b)) α = (s : ℝ)⁻¹ := by
  rw [assignProb_eq_inv_mul_sum (hyz ▸ Finset.singleton_nonempty z), hyz, Finset.sum_singleton,
    hs, assignProb_of_free_eq_empty
      (by rw [free_update, hyz, Finset.erase_singleton]), ite_eq_left hα, mul_one]

private theorem x₀_true (b : Bool) : assignProb φOr (update τ₀ 0 (some true)) ![true, b] = 1 / 2 :=
  (assignProb_update 0 1 true 2 ![true, b] (by decide) (by cases b <;> decide)
    (by cases b <;> decide)).trans (by norm_num)

private theorem x₁_true (b : Bool) : assignProb φOr (update τ₀ 1 (some true)) ![b, true] = 1 / 2 :=
  (assignProb_update 1 0 true 2 ![b, true] (by decide) (by cases b <;> decide)
    (by cases b <;> decide)).trans (by norm_num)

private theorem x₀_false : assignProb φOr (update τ₀ 0 (some false)) ![false, true] = 1 :=
  (assignProb_update 0 1 false 1 ![false, true] (by decide) (by decide) (by decide)).trans
    (by norm_num)

private theorem x₁_false : assignProb φOr (update τ₀ 1 (some false)) ![true, false] = 1 :=
  (assignProb_update 1 0 false 1 ![true, false] (by decide) (by decide) (by decide)).trans
    (by norm_num)

-- Non-uniform output probabilities on `x₀ ∨ x₁` ([Hertli, p. 7]): `1/4, 3/8, 3/8, 0`.
private theorem assignProb_true_false : assignProb φOr τ₀ ![true, false] = 3 / 8 := by
  rw [assignProb_τ₀, x₀_true, x₁_false, assignProb_eq_zero, assignProb_eq_zero]
  · norm_num
  · decide
  · decide

example : assignProb φOr τ₀ ![true, true] = 1 / 4 := by
  rw [assignProb_τ₀, x₀_true, x₁_true, assignProb_eq_zero, assignProb_eq_zero]
  · norm_num
  · decide
  · decide

example : assignProb φOr τ₀ ![false, true] = 3 / 8 := by
  rw [assignProb_τ₀, x₀_false, x₁_true, assignProb_eq_zero, assignProb_eq_zero]
  · norm_num
  · decide
  · decide

example : assignProb φOr τ₀ ![false, false] = 0 := assignProb_eq_zero (by decide)

-- Observation 13 and strict instance of Lemma 16 at `(true, false)`.
example : ((satLits φOr τ₀).card : ℝ) * assignProb φOr τ₀ ![true, false] =
    assignProb φOr (update τ₀ 0 (some true)) ![true, false] +
      assignProb φOr (update τ₀ 1 (some false)) ![true, false] := by
  rw [show satLits φOr τ₀ = Finset.univ by decide, assignProb_true_false, x₀_true, x₁_false,
    show (Finset.univ : Finset (Fin 2 × Bool)).card = 4 by decide]
  norm_num

example :
    assignProb φOr τ₀ ![true, false] < assignProb φOr (update τ₀ 0 (some true)) ![true, false] := by
  rw [assignProb_true_false, x₀_true]
  norm_num

private def ψFrozen3 : CNF (Fin 3) := [[(0, true)], [(1, true), (2, true)]]

example : satLits ψFrozen3 (fun _ => none) =
    {(0, true), (1, true), (1, false), (2, true), (2, false)} := by
  decide

end AssignSL

/-! ### Critical clause trees and cuts -/

section CriticalTree

private def critLabel (p : List (Fin 2)) : Clause (Fin 2) :=
  if (0 : Fin 2) ∈ p then [(0, true)] else [(0, false), (1, true)]

private theorem critLabel_critical (h : ℕ) : IsCriticalTree φUnique σTrue h critLabel := by
  intro p hp _
  by_cases h0 : (0 : Fin 2) ∈ p
  · simp [critLabel, h0, φUnique, σTrue, Clause.eval,
      flipOn_apply_of_mem (List.mem_toFinset.mpr h0)]
  · have h1 : (1 : Fin 2) ∈ p := by
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil p hp
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
      · exact absurd hy h0
      · exact hy
    simp [critLabel, h0, φUnique, σTrue, Clause.eval,
      flipOn_apply_of_mem (List.mem_toFinset.mpr h1),
      flipOn_apply_of_notMem (show (0 : Fin 2) ∉ p.toFinset by simpa using h0)]

example : ∃ C, IsCriticalTree φUnique σTrue 5 C :=
  exists_isCriticalTree (isIsolated_of_unique φUnique_unique 5)

example : children critLabel [1] = {0} ∧ children critLabel [0, 1] = ∅ := by decide
example : ¬Cut critLabel ∅ 1 [1] ∧ Cut critLabel {0} 1 [1] := by decide

private theorem cut_two : Cut critLabel ∅ 2 [1] := by decide

example : WImplied φUnique 1 (PPZ.restrict σTrue {0}) 1 true :=
  wImplied_of_cut (k := 2) (h := 1) φUnique_sat (critLabel_critical 1) φUnique_len
    (by decide) (by decide)

example : WImplied φUnique 2 (PPZ.restrict σTrue ∅) 1 true :=
  wImplied_of_cut (k := 2) (h := 2) φUnique_sat (critLabel_critical 2) φUnique_len
    (by decide) cut_two

-- [Scheder, Lemma 3.2] read as a 3-CNF: `w = (3 - 1) ^ 3 = 8`.
example : WImplied φUnique 8 (PPZ.restrict σTrue ∅) 1 true :=
  wImplied_of_forall_descends (k := 3) (h := 2) le_rfl φUnique_sat (critLabel_critical 2)
    (fun c hc => (φUnique_len c hc).trans (by decide)) (by decide) fun s hs => by
      obtain ⟨y, hy, hyA⟩ := cut_iff_forall_descends.mp cut_two s hs
      exact ⟨y, List.mem_append_left _ hy, hyA⟩

-- Non-isolated solution `σTrue` of `ψUnit`: no global critical tree, but one rooted at `0`.
example (C : List (Fin 2) → Clause (Fin 2)) : ¬IsCriticalTree ψUnit σTrue 1 C := fun hC => by
  obtain ⟨hmem, heval⟩ := hC [1] (by simp) (by simp)
  simp only [ψUnit, List.mem_singleton] at hmem
  rw [hmem] at heval
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval] at heval
  simp [σTrue, flipOn_apply_of_notMem (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide)]
    at heval

example (h : ℕ) : IsCriticalTreeAt ψUnit σTrue 0 h fun _ => [(0, true)] := fun p hp _ =>
  ⟨by simp [ψUnit], by simp [σTrue, Clause.eval, flipOn_apply_of_mem (List.mem_toFinset.mpr hp)]⟩

end CriticalTree

/-! ### Frozen vs liquid variables and guess probabilities -/

section Frozen

open Finset

example : χFrozen.restrictBy (PPZ.restrict σTrue {1}) = [[(0, true)]] := by decide

private theorem frozen_zero : Frozen χFrozen (PPZ.restrict σTrue ∅) 0 :=
  ⟨by simp [PPZ.restrict], fun γ γ' h h' => by
    rw [χFrozen_eq_true γ h.2, χFrozen_eq_true γ' h'.2]⟩

example : ¬Frozen χFrozen (PPZ.restrict σTrue ∅) 1 := fun h => by
  have := h.2 σTrue ![true, false] (isSatExtension_restrict χFrozen_sat ∅)
    ⟨fun _ _ h => by simp [PPZ.restrict] at h, by decide⟩
  simp [σTrue] at this

private theorem wImplied_one : WImplied χFrozen 1 (PPZ.restrict σTrue {1}) 0 true := by
  refine ⟨[[(0, true), (1, false)]], by simp [χFrozen], by simp, fun γ hγ hψ => ?_⟩
  have h1 : γ 1 = true := hγ 1 true (by simp [PPZ.restrict, σTrue])
  simpa [CNF.eval, Clause.eval, Literal.eval, h1] using hψ

private theorem guessProb_zero : guessProb χFrozen 1 ∅ σTrue 0 = 1 / 2 := by
  have h := card_compl_mul_guessProb (φ := χFrozen) (w := 1) (σ := σTrue) (x := 0) (T := ∅)
    (by simp)
  have hnot : ¬WImplied χFrozen 1 (PPZ.restrict σTrue ∅) 0 (σTrue 0) := by
    rw [show PPZ.restrict σTrue ∅ = fun _ => none by funext x; simp [PPZ.restrict]]
    exact χFrozen_not_wImplied_one
  rw [show ((∅ : Finset (Fin 2))ᶜ.erase 0) = {1} by decide, sum_singleton, insert_empty_eq,
    guessProb_eq_zero_of_wImplied wImplied_one, ite_eq_right hnot,
    compl_empty, card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  linarith

-- The frozen guess bound `1 - qbar 2 1 = 1 / 2` is attained on `χFrozen`.
example : guessProb χFrozen 1 ∅ σTrue 0 ≤ 1 - qbar 2 1 ∧
    1 - qbar 2 1 = guessProb χFrozen 1 ∅ σTrue 0 :=
  ⟨guessProb_le_of_frozen χFrozen_sat frozen_zero χFrozen_len (by decide), by
    rw [guessProb_zero, qbar_one (by norm_num)]; norm_num⟩

-- A variable that is liquid initially (`¬x₀ ∨ x₁`) and freezes once `x₀ = true` is fixed.
private def χImpl : CNF (Fin 2) := [[(0, false), (1, true)]]

private theorem χImpl_sat : χImpl.eval σTrue = true := by decide

example : ¬Frozen χImpl (PPZ.restrict σTrue ∅) 1 := fun h => by
  have := h.2 σTrue (fun _ => false) (isSatExtension_restrict χImpl_sat ∅)
    ⟨fun _ _ h => by simp [PPZ.restrict] at h, by decide⟩
  simp [σTrue] at this

private theorem frozen_χImpl : Frozen χImpl (PPZ.restrict σTrue {0}) 1 := by
  have key : ∀ γ : Fin 2 → Bool, γ 0 = true → χImpl.eval γ = true → γ 1 = true := by decide
  refine ⟨by simp [PPZ.restrict], fun γ γ' h h' => ?_⟩
  have h0 : ∀ γ : Fin 2 → Bool, IsSatExtension χImpl (PPZ.restrict σTrue {0}) γ → γ 0 = true :=
    fun γ h => h.1 0 true (by simp [PPZ.restrict, σTrue])
  rw [key γ (h0 γ h) h.2, key γ' (h0 γ' h') h'.2]

example : guessProb χImpl 1 {0} σTrue 1 ≤ 1 - qbar 2 1 :=
  guessProb_le_of_frozen χImpl_sat frozen_χImpl (by decide) (by decide)

example : ¬SatLit χImpl (PPZ.restrict σTrue {0}) 1 false := fun h => by
  have hiff := (satLit_iff_of_frozen (isSatExtension_restrict χImpl_sat {0}) frozen_χImpl).1 h
  simp [σTrue] at hiff

end Frozen

end CslibFrontierTests.PPSZ
