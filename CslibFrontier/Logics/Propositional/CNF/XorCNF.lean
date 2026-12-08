/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Tauto

/-!
# Hypergraph `XOR` systems as conjunctive normal form formulas

Defines the canonical `CNF` expansion `Cslib.Logic.PL.xorCNF H b` of a parity system
`(H : Fin m → Finset (Fin n), b : Fin m → Bool)` via `Cslib.Logic.PL.CNF.parityOnEq`, together
with its exact clause-length and clause-count lemmas (`length_of_mem_xorCNF`,
`CNF.length_parityOnEq`, `length_xorCNF_eq_four_mul`).

Kept strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
so it can be shared between algebraic proof-complexity (`ThreeXORSeparation`) and pure-`ℕ`
combinatorial clients.

## Main definitions

* `Cslib.Logic.PL.xorCNF`: canonical `CNF` expansion of `(H, b)` via `CNF.parityOnEq`.

## Main results

* `Cslib.Logic.PL.length_of_mem_xorCNF`: every clause of `xorCNF H b` has length `#(H e)`.
* `Cslib.Logic.PL.CNF.length_parityOnEq`: a nonempty parity equation on `B` expands to
  `2 ^ (#B - 1)` clauses.
* `Cslib.Logic.PL.length_xorCNF_eq_four_mul`: a 3-uniform `xorCNF H b` has `4 * m` clauses.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

open Finset

/-- The canonical `CNF` expansion of `(H, b)`: the concatenation of `CNF.parityOnEq (H e) (b e)`
across all `e : Fin m`. When every `#(H e) = 3`, this is a `3-CNF` of `4 * m` clauses. -/
@[expose] noncomputable def xorCNF {m n : ℕ} (H : Fin m → Finset (Fin n)) (b : Fin m → Bool) :
    CNF (Fin n) :=
  (List.finRange m).flatMap fun e => CNF.parityOnEq (H e) (b e)

/-- Every clause of `xorCNF H b` has length `#(H e)` for some equation `e`. -/
theorem length_of_mem_xorCNF {m n k : ℕ} {H : Fin m → Finset (Fin n)} (hk : ∀ e, #(H e) = k)
    (b : Fin m → Bool) {c : Clause (Fin n)} (hc : c ∈ xorCNF H b) :
    c.length = k := by
  simp only [xorCNF, List.mem_flatMap, List.mem_finRange, true_and] at hc
  obtain ⟨e, he⟩ := hc
  rw [CNF.length_of_mem_parityOnEq he, hk e]

private lemma card_parityOn_ne_eq_half {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (hB : B.Nonempty) (c : Bool) :
    2 * #{A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) ≠ c} = 2 ^ #B := by
  obtain ⟨i₀, hi₀⟩ := hB
  let flip (A : Finset ι) : Finset ι := symmDiff A {i₀}
  have hflip_inv (A : Finset ι) : flip (flip A) = A := by
    simp only [flip, symmDiff_symmDiff_cancel_right]
  have hflip_sub {A : Finset ι} (hA : A ⊆ B) : flip A ⊆ B := by
    intro x hx
    rcases mem_symmDiff.1 hx with ⟨hxA, _⟩ | ⟨hx0, _⟩
    · exact hA hxA
    · exact (mem_singleton.1 hx0) ▸ hi₀
  have hflip_par (A : Finset ι) :
      parityOn B (fun i => decide (i ∈ flip A)) = !parityOn B (fun i => decide (i ∈ A)) := by
    have hsplit : B = insert i₀ (B.erase i₀) := (insert_erase hi₀).symm
    conv_lhs => rw [hsplit, parityOn_insert (notMem_erase i₀ B)]
    conv_rhs => rw [hsplit, parityOn_insert (notMem_erase i₀ B)]
    have hrest :
        parityOn (B.erase i₀) (fun i => decide (i ∈ flip A)) =
          parityOn (B.erase i₀) (fun i => decide (i ∈ A)) := by
      refine parityOn_congr fun i hi => ?_
      have hne : i ≠ i₀ := (mem_erase.1 hi).1
      simp only [flip, mem_symmDiff, mem_singleton, hne, not_false_eq_true, and_true, false_and,
        or_false]
    have h0 : decide (i₀ ∈ flip A) = !decide (i₀ ∈ A) := by
      by_cases hmem : i₀ ∈ A <;> simp only [flip, mem_symmDiff, mem_singleton, hmem,
        not_true_eq_false, and_false, not_false_eq_true, and_true, or_false, false_or,
        decide_false, decide_true, Bool.not_true, Bool.not_false]
    rw [hrest, h0]
    cases decide (i₀ ∈ A) <;> cases parityOn (B.erase i₀) (fun i => decide (i ∈ A)) <;> rfl
  let S₁ := {A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) ≠ c}
  let S₂ := {A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) = c}
  have hcard_eq : #S₁ = #S₂ := by
    refine Finset.card_bij (fun A _ => flip A) ?_ ?_ ?_
    · intro A hA
      simp only [S₁, S₂, mem_filter, mem_powerset] at hA ⊢
      refine ⟨hflip_sub hA.1, ?_⟩
      rw [hflip_par]
      cases hc : parityOn B (fun i => decide (i ∈ A)) <;> cases c <;> simp_all
    · intro A₁ _ A₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro A hA
      refine ⟨flip A, ?_, hflip_inv A⟩
      simp only [S₁, S₂, mem_filter, mem_powerset] at hA ⊢
      refine ⟨hflip_sub hA.1, ?_⟩
      rw [hflip_par, hA.2]
      cases c <;> decide
  have hsum : #S₁ + #S₂ = #B.powerset := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext A
      simp only [S₁, S₂, mem_union, mem_filter, mem_powerset]
      tauto
    · rw [Finset.disjoint_left]
      intro A h1 h2
      exact (mem_filter.1 h1).2 (mem_filter.1 h2).2
  rw [card_powerset] at hsum
  dsimp only [S₁, S₂] at hcard_eq hsum
  omega

/-- Any nonempty parity constraint `CNF.parityOnEq B c` expands to `2 ^ (#B - 1)` clauses. -/
theorem CNF.length_parityOnEq {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (hB : B.Nonempty) (c : Bool) : (CNF.parityOnEq B c).length = 2 ^ (#B - 1) := by
  rw [CNF.parityOnEq, List.length_map, Finset.length_toList]
  have h := card_parityOn_ne_eq_half hB c
  have hpos : 1 ≤ #B := Finset.card_pos.2 hB
  have hpow : 2 ^ #B = 2 * 2 ^ (#B - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
  omega

/-- For a 3-uniform hypergraph `H`, `xorCNF H b` has exact length `4 * m`. -/
theorem length_xorCNF_eq_four_mul {m n : ℕ} {H : Fin m → Finset (Fin n)} (hk : ∀ e, #(H e) = 3)
    (b : Fin m → Bool) :
    (xorCNF H b).length = 4 * m := by
  rw [xorCNF, List.length_flatMap]
  have hmap : ((List.finRange m).map fun e => (CNF.parityOnEq (H e) (b e)).length) =
      List.replicate m 4 := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_finRange,
      List.length_replicate]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
    rw [CNF.length_parityOnEq (Finset.card_pos.1 (by rw [hk _]; decide)) (b _), hk _]
    rfl
  rw [hmap, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

end Cslib.Logic.PL
