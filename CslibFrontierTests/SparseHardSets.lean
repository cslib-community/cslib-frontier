/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Sparse
import CslibFrontier.Computability.Complexity.Classes.Sparse.BoundedTruthTable
import CslibFrontier.Computability.Complexity.Classes.Sparse.Kadin
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.Sparse.Prune
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Sparse problems, bounded truth-table tree pruning, Kadin census, and Meyer advice tally

Concrete boundary witnesses and `decide` tests across:
- `CslibFrontier.Computability.Complexity.Classes.Sparse.BoundedTruthTable` / `Prune`
- `CslibFrontier.Computability.Complexity.Classes.Sparse.Kadin`
- `CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer`
-/

namespace CslibFrontierTests.SparseHardSets

section BTTAndPrune

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Words of even length consisting only of `true`s. -/
private def evenOnes : Set (List Bool) := {w | Even w.length ∧ ∀ b ∈ w, b = true}

example : evenOnes ∈ SPARSE encBits ∧ (evenOnes : Language Bool) ∈ Circuits.Boolean.PPoly :=
  ⟨mem_SPARSE_of_unary fun _ hw => hw.2,
    Circuits.Boolean.PPoly.of_mem_SPARSE (mem_SPARSE_of_unary fun _ hw => hw.2)⟩

/-- All words are not sparse under either `encBits` or the identity encoding. -/
example : (Set.univ : Set (List Bool)) ∉ SPARSE encBits ∧
    (Set.univ : Set (List Bool)) ∉ SPARSE (Function.Embedding.refl _) := by
  refine ⟨univ_notMem_SPARSE, fun h => univ_notMem_SPARSE ?_⟩
  simpa using image_mem_SPARSE_encBits_iff.mpr h

/-- `SAT.atLeast` clause shape and lexicographic evaluation. -/
example :
    SAT.atLeast [(0, true), (1, false), (2, true)] = [[(0, true)], [(1, true), (2, true)]] ∧
    (SAT.atLeast [(0, true), (1, false), (2, true)]).eval (· == 1) = false ∧
    (SAT.atLeast [(0, false), (1, false), (2, true)]).eval (· == 1) = true ∧
    ¬([true, false, true] ≤ [false, true, false]) ∧ [false, false, true] ≤ [false, true, false] :=
  by decide

/-- The only witness of `¬x₀ ∧ x₁` is `[false, true]`, so its left set contains `[false, false]`
and `[false, true]` but not `[true, false]`. -/
example : (⟨[[(0, false)], [(1, true)]], [false, false]⟩ : LeftSATInstance) ∈ LeftSAT ∧
    (⟨[[(0, false)], [(1, true)]], [false, true]⟩ : LeftSATInstance) ∈ LeftSAT ∧
    (⟨[[(0, false)], [(1, true)]], [true, false]⟩ : LeftSATInstance) ∉ LeftSAT := by
  refine ⟨⟨rfl, (· == 1), rfl, by decide⟩, ⟨rfl, (· == 1), rfl, by decide⟩, ?_⟩
  rintro ⟨-, σ, hσ, hle⟩
  have h0 : σ 0 = false := by
    simpa [CNF.eval, Clause.eval, Literal.eval] using (List.all_eq_true.1 hσ) _ List.mem_cons_self
  have hv : CNF.vars [[((0 : ℕ), false)], [(1, true)]] = [0, 1] := rfl
  rw [hv, List.map_cons, List.map_cons, List.map_nil, h0] at hle
  revert hle
  cases σ 1 <;> decide

/-- Boundary witness for repeated variables: in `¬x₀ ∧ ¬x₀`, `φ.vars = [0, 0]`, so `SAT.verifier`
ignores the second bit and accepts `[false, true]`, while `SAT.strictVerifier` rejects it. -/
example :
    SAT.verifier ([[(0, false)], [(0, false)]], [false, true]) = true ∧
    SAT.strictVerifier ([[(0, false)], [(0, false)]], [false, true]) = false ∧
    SAT.strictVerifier ([[(0, false)], [(0, false)]], [false, false]) = true := by
  decide

/-- `SEARCH-RIGHT` with queries `n ↦ [n / 2]` at bounds `1` and `2`. -/
example : BTT.searchRight (fun n : ℕ => [n / 2]) 1 [0, 1, 2, 3, 4, 5] = [1, 5] ∧
    BTT.searchRight (fun n : ℕ => [n / 2]) 2 [0, 1, 2, 3, 4, 5] = [1, 3, 5] := by
  decide

private def hausdorff : ℕ → ℕ → Bool
  | 0, y => y ≤ 6
  | 1, y => 2 ≤ y && y ≤ 6
  | 2, y => 2 ≤ y && y ≤ 3
  | _, _ => false

private def hausdorffQueries (j y : ℕ) : List ℕ := [if hausdorff j y then 0 else y + 1]

/-- `SEARCH-RIGHT`, `SEARCH-LEFT`, and `PRUNE` on a concrete Hausdorff decomposition. -/
example : BTT.searchRightFrom (hausdorffQueries 0) 1 (List.range 8) 0 = [6, 7] ∧
    BTT.searchLeftFrom (hausdorffQueries 1) 1 (List.range 8) 6 = [2, 0] ∧
    BTT.prune hausdorffQueries 1 2 (List.range 8) = [0, 1, 2, 3, 6, 7] := by
  decide

private def parityTable (v : List Bool) : Bool := v.count true % 2 == 1

/-- Hausdorff decomposition of the parity truth table on `10` vs `11`. -/
example : BTT.Hausdorff parityTable [true, true] 1 ∧ BTT.Hausdorff parityTable [true, false] 0 ∧
    (∃ d < 2, BTT.Hausdorff parityTable [true, false] (2 * d) ∧
      ¬BTT.Hausdorff parityTable [true, false] (2 * d + 1)) ∧
    ¬∃ d < 2, BTT.Hausdorff parityTable [true, true] (2 * d) ∧
      ¬BTT.Hausdorff parityTable [true, true] (2 * d + 1) :=
  ⟨⟨[true, true], [[true, false]], by unfold BTT.StepBelow; decide, rfl, by decide, by decide⟩,
    ⟨[true, false], [], by simp, rfl, by decide, by decide⟩,
    (BTT.eq_true_iff_exists_hausdorff (by decide)).1 (by decide),
    fun h => absurd ((BTT.eq_true_iff_exists_hausdorff (by decide)).2 h) (by decide)⟩

/-- Queries that do not come from a reduction break `BTT.accepts` on `SAT`. -/
example :
    BTT.accepts (fun φ : CNF ℕ => φ.vars.length) SAT.strictVerifier
      (fun j p => [p.1.length + p.2.count true + j]) 1 0 [[(0, true)], [(1, true)]] = true ∧
    BTT.accepts (fun φ : CNF ℕ => φ.vars.length) SAT.strictVerifier
      (fun j p => [p.1.length + p.2.count true + j]) 1 0 [[(0, true)], [(1, false)]] = false ∧
    BTT.accepts (fun φ : CNF ℕ => φ.vars.length) SAT.strictVerifier
      (fun j p => [p.1.length + p.2.count true + j]) 1 0 [[(0, true)], [(0, false)]] = false := by
  decide

/-- Non-SAT verifier `{n : ℕ | 2 ≤ n}` exercising `BTT.accepts` and `WitnessTree.ofIsVerifier`. -/
private def twoTrueVerify (p : ℕ × List Bool) : Bool := decide (2 ≤ p.2.count true)

private theorem isVerifier_twoTrue :
    IsVerifier encUnary Polynomial.X twoTrueVerify {n : ℕ | 2 ≤ n} := fun n => by
  simp only [Polynomial.eval_X, encUnary_apply, List.length_replicate, twoTrueVerify,
    decide_eq_true_eq, Set.mem_ofPred_eq]
  refine ⟨fun hn => ⟨List.replicate n true, List.length_replicate .., by simpa using hn⟩, ?_⟩
  rintro ⟨w, rfl, hw⟩
  exact hw.trans (List.count_le_length ..)

private theorem computableInPolyTime_twoTrueVerify :
    ComputableInPolyTime twoTrueVerify (encProd encUnary encBits) encBool := by
  unfold twoTrueVerify
  fun_prop

private noncomputable def twoTrueTree : WitnessTree encUnary {n : ℕ | 2 ≤ n} :=
  WitnessTree.ofIsVerifier computableInPolyTime_twoTrueVerify isVerifier_twoTrue

example :
    BTT.accepts id twoTrueVerify (fun j p => if j = 0 ∧ 2 ≤ p.1 then [] else [0]) 1 1 1 = false ∧
    BTT.accepts id twoTrueVerify (fun j p => if j = 0 ∧ 2 ≤ p.1 then [] else [0]) 1 1 2 = true ∧
    BTT.accepts id twoTrueVerify (fun j p => if j = 0 ∧ 2 ≤ p.1 then [] else [0]) 1 1 3 = true := by
  decide

example : {n : ℕ | 2 ≤ n} ∈ P encUnary := by
  refine BTT.mem_P_of_leftSet_polyTimeCTTReducible twoTrueTree (B := (∅ : Set ℕ))
    (S := (∅ : Set ℕ)) (encB := encUnary) (encC := encUnary)
    (Set.finite_empty.mem_SPARSE) (.refl encUnary ∅) ?_
  refine ⟨0, fun _ => 0, fun _ => 0,
    fun p => decide (p.1.2.length = p.1.1 ∧ 2 ≤ p.1.1),
    ⟨by fun_prop, by fun_prop, by fun_prop, fun _ => le_rfl⟩, fun ⟨n, w⟩ => ?_⟩
  simp only [WitnessTree.leftSet, twoTrueTree, WitnessTree.ofIsVerifier_len,
    WitnessTree.ofIsVerifier_verify, Polynomial.eval_X, encUnary_apply, List.length_replicate,
    twoTrueVerify, decide_eq_true_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hw => ⟨?_, fun hn => ⟨List.replicate n true,
    List.length_replicate .., by simpa using hn, ?_⟩⟩
  · rintro ⟨v, rfl, hv, -⟩
    exact hv.trans (List.count_le_length ..)
  · clear hn
    induction w generalizing n with
    | nil => cases hw; exact le_rfl
    | cons b w ih =>
      cases n with
      | zero => simp at hw
      | succ n =>
        rw [List.replicate_succ, List.cons_le_cons_iff']
        cases b
        · exact .inl rfl
        · exact .inr ⟨rfl, ih n (by simpa using hw)⟩

end BTTAndPrune

section Kadin

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Binary search finds the threshold `5` of `k ≤ 5` in `[0, 10]` in four rounds. -/
example : (KadinCensus.searchStep fun k => decide (k ≤ 5))^[4] (0, 10) = (5, 5) := by
  decide

/-- Empty sparse set has census `0`: `(a, 0, false)` holds and `(a, 1, false)` does not. -/
example (G : (List Bool × List Bool) × List (List Bool) → Bool) (a : List Bool) :
    (a, 0, false) ∈ KadinCensus.language ∅ encBits 1 1 G ∧
      (a, 1, false) ∉ KadinCensus.language ∅ encBits 1 1 G := by
  rw [KadinCensus.mem_language_false_iff, KadinCensus.mem_language_false_iff]
  have h0 : KadinCensus.census (∅ : Set (List Bool)) encBits 1 a = 0 := by
    simp [KadinCensus.census, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  omega

end Kadin

section Meyer

open Cslib Cslib.Complexity Turing.MultiTapeTM

private def adv : ℕ → List Bool := fun _ => [true, false, true]

/-- Bits `0` and `2` of `adv` are in `adviceTally adv`; bit `1`, past-the-end bit `3`, and any
non-tally word containing `false` are not. -/
example : encUnary (Nat.pair 5 0) ∈ adviceTally adv ∧ encUnary (Nat.pair 5 1) ∉ adviceTally adv ∧
    encUnary (Nat.pair 5 2) ∈ adviceTally adv ∧ encUnary (Nat.pair 5 3) ∉ adviceTally adv := by
  simp only [encUnary_pair_mem_adviceTally, adv]
  decide

example : [true, false] ∉ adviceTally adv := fun h => by
  simpa using adviceTally_mem_TALLY adv _ h false (by simp)

end Meyer

end CslibFrontierTests.SparseHardSets
