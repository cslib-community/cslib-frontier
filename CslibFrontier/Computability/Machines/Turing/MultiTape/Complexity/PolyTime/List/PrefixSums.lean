/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Prefix sums, block splitting, and flattening indices

Generic list prefix sums (`Cslib.List.prefixSums`), block splitting (`Cslib.List.splitByLengths`),
block-flatten indexing via `finSigmaFinEquiv` (`Cslib.List.getElem_flatten_of_finSigmaFinEquiv`),
and a uniform polynomial-time certificate (`Turing.MultiTapeTM.ComputableInPolyTime.prefixSums`)
built over `Turing.MultiTapeTM.ComputableInPolyTime.unary_sum`. Placed beside `PolyTime.List.Range`
so unrelated list clients incur no extra dependencies.

## Main definitions & results

* `Cslib.List.prefixSums`, `Cslib.List.prefixSums_getD`, `Cslib.List.prefixSums_ofFn`.
* `Cslib.List.splitByLengths`, `Cslib.List.splitByLengths_spec`.
* `Cslib.List.getElem_flatten_of_finSigmaFinEquiv`.
* `Turing.MultiTapeTM.ComputableInPolyTime.prefixSums`.
-/

public section

namespace Cslib.List

/-- Prefix sums `[0, xs[0], xs[0] + xs[1], …]` of natural lengths. -/
@[expose] def prefixSums (xs : List ℕ) : List ℕ :=
  (List.range xs.length).map fun i => (xs.take i).sum

/-- Split a flat list into consecutive chunks of the requested lengths `lens`. -/
@[expose] def splitByLengths {β : Type*} (xs : List β) (lens : List ℕ) : List (List β) :=
  ((prefixSums lens).zip lens).map fun p => (xs.drop p.1).take p.2

/-- Reading entry `i < xs.length` of `prefixSums xs` yields `(xs.take i).sum`. -/
theorem prefixSums_getD (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (prefixSums xs).getD i 0 = (xs.take i).sum := by
  unfold prefixSums
  rw [_root_.List.getD_map_range _ _ hi]

private lemma sum_take_ofFn_eq {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    ((_root_.List.ofFn f).take i.val).sum = ∑ j : Fin i.val, f (Fin.castLE i.isLt.le j) := by
  have htake : (_root_.List.ofFn f).take i.val =
      _root_.List.ofFn fun j : Fin i.val => f (Fin.castLE i.isLt.le j) := by
    refine _root_.List.ext_getElem (by simp [i.isLt.le]) fun k hk _ => ?_
    simp only [_root_.List.length_take, _root_.List.length_ofFn,
      Nat.min_eq_left i.isLt.le] at hk
    simp [_root_.List.getElem_take, _root_.List.getElem_ofFn]
  rw [htake, _root_.List.sum_ofFn]

/-- Exact prefix-sum formula on tabulated functions `List.ofFn d`. -/
theorem prefixSums_ofFn {N : ℕ} (d : Fin N → ℕ) :
    prefixSums (_root_.List.ofFn d) =
      _root_.List.ofFn fun i : Fin N => ∑ j : Fin i.val, d (Fin.castLE i.isLt.le j) := by
  refine _root_.List.ext_getElem (by simp [prefixSums]) fun i hi _ => ?_
  have hi' : i < N := by simpa [prefixSums] using hi
  simp only [prefixSums, _root_.List.getElem_map, _root_.List.getElem_range,
    _root_.List.length_ofFn, _root_.List.getElem_ofFn]
  exact sum_take_ofFn_eq d ⟨i, hi'⟩

/-- Specification of `splitByLengths` on tabulated block lengths `List.ofFn d`. -/
theorem splitByLengths_spec {β : Type*} {N : ℕ} (sol : List β) (d : Fin N → ℕ)
    (hsol : ∑ i : Fin N, d i ≤ sol.length) (dflt : β) :
    (splitByLengths sol (_root_.List.ofFn d)).length = N ∧
      ∀ p : Fin N, ((splitByLengths sol (_root_.List.ofFn d)).getD p.val []).length = d p ∧
        ∀ r : Fin (d p), ∃ hlt : (finSigmaFinEquiv ⟨p, r⟩ : ℕ) < sol.length,
          ((splitByLengths sol (_root_.List.ofFn d)).getD p.val []).getD r.val dflt =
            sol[(finSigmaFinEquiv ⟨p, r⟩ : ℕ)] := by
  have hpref := prefixSums_ofFn d
  have hlen : (splitByLengths sol (_root_.List.ofFn d)).length = N := by
    simp [splitByLengths, hpref]
  refine ⟨hlen, fun p => ?_⟩
  have htake_le : ∑ j : Fin p.val, d (Fin.castLE p.isLt.le j) + d p ≤ ∑ i : Fin N, d i := by
    rw [← sum_take_ofFn_eq d p, ← _root_.List.sum_ofFn,
      ← _root_.List.sum_take_add_sum_drop (_root_.List.ofFn d) p.val]
    have hdrop : d p ≤ ((_root_.List.ofFn d).drop p.val).sum := by
      rw [_root_.List.drop_eq_getElem_cons (by simp [p.isLt]), _root_.List.sum_cons,
        _root_.List.getElem_ofFn]
      exact Nat.le_add_right _ _
    omega
  have hget_p : (splitByLengths sol (_root_.List.ofFn d)).getD p.val [] =
      (sol.drop (∑ j : Fin p.val, d (Fin.castLE p.isLt.le j))).take (d p) := by
    rw [_root_.List.getD_eq_getElem _ _ (hlen.symm ▸ p.isLt)]
    simp [splitByLengths, hpref]
  refine ⟨?_, fun r => ?_⟩
  · rw [hget_p, _root_.List.length_take, _root_.List.length_drop]
    omega
  have hlt : (finSigmaFinEquiv ⟨p, r⟩ : ℕ) < sol.length :=
    lt_of_lt_of_le (finSigmaFinEquiv ⟨p, r⟩).isLt hsol
  refine ⟨hlt, ?_⟩
  rw [hget_p, _root_.List.getD_take_drop _ _ r.isLt,
    show ∑ j : Fin p.val, d (Fin.castLE p.isLt.le j) + r.val = (finSigmaFinEquiv ⟨p, r⟩ : ℕ) by
      simp [finSigmaFinEquiv_apply],
    _root_.List.getD_eq_getElem _ _ hlt]

/-- Flattening block index equivalence matching `finSigmaFinEquiv`. -/
theorem getElem_flatten_of_finSigmaFinEquiv {β : Type*} {m : ℕ} {d : Fin m → ℕ}
    (ls : List (List β)) (hlen : ls.length = m) (hsub : ∀ i : Fin m, ls[i.val].length = d i)
    (k : (i : Fin m) × Fin (d i)) :
    ∃ (hlt₁ : (finSigmaFinEquiv k : ℕ) < ls.flatten.length)
      (hlt₂ : (k.2 : ℕ) < ls[k.1.val].length),
      ls.flatten[(finSigmaFinEquiv k : ℕ)] = ls[k.1.val][(k.2 : ℕ)] := by
  rcases k with ⟨i, r⟩
  have hi : i.val < ls.length := hlen.symm ▸ i.isLt
  have hr : r.val < ls[i.val].length := (hsub i).symm ▸ r.isLt
  have hmap : ls.map _root_.List.length = _root_.List.ofFn d :=
    _root_.List.ext_getElem (by simp [hlen]) fun j hj _ => by
      simpa using hsub ⟨j, by simpa [hlen] using hj⟩
  have hoff : (ls.take i.val).flatten.length + r.val = (finSigmaFinEquiv ⟨i, r⟩ : ℕ) := by
    rw [_root_.List.length_flatten, _root_.List.map_take, hmap,
      sum_take_ofFn_eq, finSigmaFinEquiv_apply]
  have hlt := _root_.List.flatMap_prefix_add_lt ls id hi hr
  have hget := _root_.List.getElem_flatMap_prefix_add ls id hi hr
  simp only [_root_.List.flatMap_id, id_eq, hoff] at hlt hget
  exact ⟨hlt, hr, hget⟩

end Cslib.List

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Uniform polynomial-time certificate for `Cslib.List.prefixSums`. -/
@[fun_prop]
theorem prefixSums {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => Cslib.List.prefixSums (xs a)) encIn (encList encUnary) := by
  unfold Cslib.List.prefixSums
  realize_ppt

end Turing.MultiTapeTM.ComputableInPolyTime
