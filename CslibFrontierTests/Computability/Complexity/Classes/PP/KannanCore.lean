/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.PP.KannanCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Tests for `PP.KannanCore`

Concrete strict-`module` tests exercising the functional counting lemma, `firstHardLanguage`,
`poly_add_le_two_pow_log_sq`, dichotomy wrappers, unary `2 ^ Kannan.arity` computability, and
`firstHardLanguage_mem_PP_of_easy_mem_PP`.
-/

open Cslib.Complexity Cslib.Complexity.KannanCore Turing.MultiTapeTM

/-- Concrete counting instance at `m = 1` with `Code = Bool` (`2 < 2 ^ 2`): some 2-bit table
disagrees with both constant 2-bit tables. -/
example : ∃ T : List Bool, T.length = 2 ∧ ∀ b : Bool, T ≠ [b, b] :=
  exists_hardTable_of_card_lt (m := 1) (Code := Bool) (Decides := fun b T => T = [b, b])
    (fun _ _ _ h₁ h₂ => List.ofFn_injective (h₁.trans h₂.symm)) (by decide)

/-- Concrete `firstHardLanguage` instance: between `[false, true]` and `[true, false]`,
`[false, true]` is lexicographically first, so `[true]` is accepted and `[false]` is rejected. -/
example :
    let Hard : ℕ → List Bool → Prop := fun _ T => T = [false, true] ∨ T = [true, false]
    [true] ∈ firstHardLanguage (fun _ => 1) Hard ∧
      [false] ∉ firstHardLanguage (fun _ => 1) Hard := by
  intro Hard
  have hfirst : IsFirstHardTable (Hard 1) [false, true] :=
    ⟨Or.inl rfl, fun _ hT' => by rcases hT' with rfl | rfl <;> decide⟩
  have hlen : ∀ T', Hard 1 T' → T'.length = 2 := by rintro T' (rfl | rfl) <;> rfl
  refine ⟨⟨[false, true], hfirst, by decide⟩, fun ⟨T, hT, hv⟩ => ?_⟩
  rw [hT.unique hlen hfirst] at hv
  exact absurd hv (by decide)

/-- Concrete quasipolynomial growth bound at `c = 1, r = 1, slack = 0, n = 2 ^ 7`. -/
example : 1 * (2 ^ 7 + 1) ^ 1 + 0 ≤ 2 ^ ((Nat.log 2 (2 ^ 7 + 2)) ^ 2) :=
  poly_add_le_two_pow_log_sq (by decide)

/-- Concrete dichotomy wrappers on a non-trivial class separation (`Set.univ ∈ PP encBits`). -/
example :
    let S : (ℕ → ℕ) → Set (Language Bool) := fun _ => {0}
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c : ℕ, L ∉ S fun n => c * (n + 1) ^ 2) ∧
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ (Set.univ : Set (Set (List Bool))) ∧
      ∀ c k : ℕ, L ∉ S fun n => c * (n + 1) ^ k) := by
  intro S
  have huniv : (Set.univ : Set (List Bool)) ∈ PP encBits := by
    simpa only [Set.compl_empty] using compl_mem_PP (P_subset_PP (empty_mem_P (enc := encBits)))
  have hne : (Set.univ : Set (List Bool)) ≠ (0 : Language Bool) := fun h =>
    absurd (h ▸ Set.mem_univ ([] : List Bool)) (Set.notMem_empty _)
  refine ⟨exists_mem_PP_notMem_of_collapse (𝒞_on := {∅}) (SizeClass := S) (k := 2)
      (fun _ _ hL => hL) (fun hPP => absurd (hPP huniv) hne),
    exists_mem_notMem_poly_of_not_subset (𝒞_big := Set.univ) (𝒞_on := {∅})
      (SizeClass := S) (fun h => absurd (h (Set.mem_univ _)) hne) (fun _ _ _ hL => hL)⟩

/-- Concrete unary computability of `2 ^ Kannan.arity 0 x.length` and non-vacuous
`firstHardLanguage_mem_PP_of_easy_mem_PP` instance (hard tables have leading bit `true`). -/
example
    (hexists : ∀ {α : Type} {enc : α ↪ List Bool} {A : Set (α × List Bool)},
      A ∈ PP (encProd enc encBits) → ∀ p : Polynomial ℕ,
      {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ A} ∈ PP enc)
    (hforall : ∀ {α : Type} {enc : α ↪ List Bool} {A : Set (α × List Bool)},
      A ∈ PP (encProd enc encBits) → ∀ p : Polynomial ℕ,
      {a | ∀ w : List Bool, w.length = p.eval (enc a).length → (a, w) ∈ A} ∈ PP enc) :
    ComputableInPolyTime (fun x : List Bool => 2 ^ Kannan.arity 0 x.length) encBits encUnary ∧
    (firstHardLanguage (Kannan.arity 0)
      (fun n T => T.length = 2 ^ Kannan.arity 0 n ∧ T.headD false = true) : Set (List Bool)) ∈
        PP encBits := by
  let Hard : ℕ → List Bool → Prop :=
    fun n T => T.length = 2 ^ Kannan.arity 0 n ∧ T.headD false = true
  let Easy : Set (List Bool × List Bool) := {p | p.2.headD false = false}
  have hEasy_P : Easy ∈ P (encProd encBits encBits) :=
    ⟨fun p => !p.2.headD false,
      ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (.snd _ _)),
      fun p => by simp [Easy]⟩
  refine ⟨computableInPolyTime_two_pow_arity 0 ComputableInPolyTime.id',
    firstHardLanguage_mem_PP_of_easy_mem_PP 0 (Hard := Hard) (Easy := Easy)
      (fun _ _ h => h.1) (P_subset_PP hEasy_P) (fun x T hlen => ?_) hexists hforall⟩
  have hhead : (T.take (2 ^ Kannan.arity 0 x.length)).headD false = T.headD false := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos (Kannan.arity 0 x.length)).ne'
    cases T with
    | nil => simp [hm] at hlen
    | cons b bs => simp [hm]
  simp only [Easy, Hard, Set.mem_ofPred_eq, hlen, true_and, hhead, Bool.not_eq_true]
