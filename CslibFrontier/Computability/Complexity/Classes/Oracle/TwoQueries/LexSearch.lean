/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Search
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Tactic.PolyTime

/-!
# The lexicographically least witness, found with a `SAT` oracle

The search of `Cslib.Complexity.TwoQueries.srch` puts `false` first: it appends `false` to the
prefix found so far whenever the prefix with `false` still has an extension to a witness. With
answers that are right on the questions it asks, the result is therefore not only a witness
(`Cslib.Complexity.TwoQueries.srch_mem`) but the smallest one, in the sense that every prefix of it
is at most the prefix of the same length of any other witness, as binary numbers
(`Cslib.Complexity.TwoQueries.srch_lexmin`). The algorithm of [Fortnow2026, Section 5.4] finds the
last step `i*` of a chain that has an accepting certificate by a binary search followed by a prefix
search; the next layers of the formalization use this one search instead, for the smallest
complement of `i`, which gives the largest `i` and a certificate for it at once.

With the oracle `encCNF '' SAT` the search is polynomial time, and the oracle also decides whether
a witness exists (`Cslib.Complexity.TwoQueries.exists_lexmin_search`).

## Main definitions

* `Cslib.Complexity.TwoQueries.bval`: the value of a bit string, first bit most significant.

## Main results

* `Cslib.Complexity.TwoQueries.srch_lexmin`: the search finds the least witness.
* `Cslib.Complexity.TwoQueries.exists_lexmin_search`: for a polynomial-time relation with witnesses
  of polynomial length, a polynomial-time algorithm with requests to `SAT` finds out whether there
  is a witness, and finds the least one.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The value of a bit string read as a binary number, the first bit being the most significant. -/
def bval (s : Str) : ℕ := s.foldl (fun a b => 2 * a + b.toNat) 0

/-- Appending a bit `b` to `s` doubles the value of `s` and adds `b`. -/
theorem bval_append_singleton (s : Str) (b : Bool) : bval (s ++ [b]) = 2 * bval s + b.toNat := by
  simp [bval, List.foldl_append]

section Lexmin

/-- The prefix built by `k` steps of the search has length `k`. -/
private theorem length_iterate_snoc (d : Str → Bool) (k : ℕ) :
    ((fun s : Str => s ++ [!d s])^[k] []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; simp [ih]

/-- The first `m` bits of the prefix built by `k ≥ m` steps are the prefix built by `m` steps. -/
private theorem take_iterate_snoc (d : Str → Bool) {k m : ℕ} (hm : m ≤ k) :
    ((fun s : Str => s ++ [!d s])^[k] []).take m = (fun s : Str => s ++ [!d s])^[m] [] := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · rw [Function.iterate_succ_apply']
      rw [List.take_append_of_le_length (by rw [length_iterate_snoc]; omega), ih (by omega)]
    · obtain rfl : m = k + 1 := by omega
      exact List.take_of_length_le (by rw [length_iterate_snoc])

/-- The prefix search, with answers `d s = true` whenever `s ++ [false]` is a prefix of `y`, is at
most `y` at every length, and equal to it when equal in value. -/
private theorem lexmin_key (d : Str → Bool) {y : Str}
    (hd : ∀ s : Str, s.length < y.length → s ++ [false] <+: y → d s = true) :
    ∀ k ≤ y.length, bval ((fun s : Str => s ++ [!d s])^[k] []) ≤ bval (y.take k) ∧
      (bval ((fun s : Str => s ++ [!d s])^[k] []) = bval (y.take k) →
        (fun s : Str => s ++ [!d s])^[k] [] = y.take k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hsl := length_iterate_snoc d k
    rw [Function.iterate_succ_apply']
    generalize (fun s : Str => s ++ [!d s])^[k] [] = s at h1 h2 hsl ⊢
    have hk' : k < y.length := by omega
    have htk : y.take (k + 1) = y.take k ++ [y[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk']; rfl
    have hsplit : y = y.take k ++ y[k] :: y.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hk', List.take_append_drop]
    rw [htk]
    generalize y[k] = b at hsplit ⊢
    generalize y.take k = t at *
    generalize y.drop (k + 1) = rest at hsplit
    have hb1 : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [bval_append_singleton]
    by_cases hds : d s = true
    · simp only [hds, Bool.not_true, Bool.toNat_false]
      refine ⟨by omega, fun he => ?_⟩
      have hst : bval s = bval t := by omega
      have hbf : b = false := by
        cases b
        · rfl
        · simp at he; omega
      rw [h2 hst, hbf]
    · have hds' : d s = false := by simpa using hds
      simp only [hds', Bool.not_false, Bool.toNat_true]
      have hbt : bval s = bval t → b = true := by
        intro heq
        by_contra hbf
        have hbf' : b = false := by simpa using hbf
        have hst := h2 heq
        refine hds (hd s (by omega) ⟨rest, ?_⟩)
        rw [hst, ← hbf', List.append_assoc]
        exact hsplit.symm
      refine ⟨?_, fun he => ?_⟩
      · by_cases heq : bval s = bval t
        · have := hbt heq
          subst this
          simp only [Bool.toNat_true]
          omega
        · omega
      · have hst : bval s = bval t := by
          by_contra hne
          omega
        have := hbt hst
        subst this
        rw [h2 hst]

variable {α : Type} {W : Set (Str × Str)} {ℓ : Polynomial ℕ} {f : Str × Str → Str}

/-- **The search finds the least witness**: when the decision procedure answers the questions it
asks as the satisfiability of the formulas of the reduction `f` does, every prefix of the result
has a value at most that of the prefix of the same length of any witness. -/
theorem srch_lexmin (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length)
    (hf : ∀ x s, f (x, s) ∈ encCNF '' SAT ↔ (x, s) ∈ Extends W)
    {D : α → Str → Bool} {xof : α → Str} {a : α}
    (hD : ∀ s : Str, s.length < ℓ.eval (xof a).length →
      (D a (f (xof a, s ++ [false])) = true ↔ f (xof a, s ++ [false]) ∈ encCNF '' SAT))
    {y : Str} (hy : (xof a, y) ∈ W) (m : ℕ) :
    bval ((srch ℓ f D xof a).take m) ≤ bval (y.take m) := by
  have hylen : y.length = ℓ.eval (xof a).length := hℓ _ _ hy
  obtain ⟨d, hdd⟩ : ∃ d : Str → Bool, ∀ s, d s = D a (f (xof a, s ++ [false])) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ s : Str, s.length < y.length → s ++ [false] <+: y → d s = true := by
    rintro s hs ⟨rest, hrest⟩
    rw [hdd]
    refine (hD s (by omega)).mpr ((hf _ _).mpr ⟨rest, ?_⟩)
    rw [hrest]
    exact hy
  have hs : srch ℓ f D xof a = (fun s : Str => s ++ [!d s])^[y.length] [] := by
    rw [hylen, srch]
    simp only [hdd]
  rcases Nat.lt_or_ge y.length m with hm | hm
  · rw [hs, List.take_of_length_le (by rw [length_iterate_snoc]; omega),
      List.take_of_length_le hm.le]
    have := (lexmin_key d hd y.length le_rfl).1
    rwa [List.take_length] at this
  · rw [hs, take_iterate_snoc d hm]
    exact (lexmin_key d hd m hm).1

end Lexmin

section Oracle

local notation "𝒮" => (encCNF '' SAT : Set Str)

open Classical in
/-- **The least witness of a polynomial-time relation, with a `SAT` oracle.** If `W` is in `P` and
its witnesses have the length of a polynomial, a polynomial-time algorithm with requests to `SAT`
decides whether `x` has a witness, and another finds the least witness of `x` when there is one. -/
theorem exists_lexmin_search {W : Set (Str × Str)} {ℓ : Polynomial ℕ}
    (hW : W ∈ P (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length) :
    ∃ (has : Str → Bool) (find : Str → Str),
      ComputableInPolyTimeWithOracle 𝒮 has encBits encBool ∧
      ComputableInPolyTimeWithOracle 𝒮 find encBits encBits ∧
      (∀ x, has x = true ↔ ∃ y, (x, y) ∈ W) ∧
      ∀ x, (∃ y, (x, y) ∈ W) → (x, find x) ∈ W ∧
        ∀ y, (x, y) ∈ W → ∀ m, bval ((find x).take m) ≤ bval (y.take m) := by
  obtain ⟨f, N, hf, hfiff, -⟩ := exists_reduction hW hℓ
  refine ⟨fun x => decide (f (x, []) ∈ 𝒮),
    srch ℓ f (fun _ z => decide (z ∈ 𝒮)) (fun x : Str => x), ?_, ?_, fun x => ?_, fun x hex => ?_⟩
  · refine (computableInPolyTimeWithOracle_mem 𝒮).preprocess (g := fun x : Str => f (x, [])) ?_
    have := hf
    polytime
  · exact srch_cipt hf ComputableInPolyTime.id'
      ((computableInPolyTimeWithOracle_mem 𝒮).preprocess
        (ComputableInPolyTime.snd encBits encBits))
  · rw [decide_eq_true_iff, hfiff]
    change (∃ t, (x, [] ++ t) ∈ W) ↔ _
    simp only [List.nil_append]
  · have hD : ∀ s : Str, s.length < ℓ.eval (id x).length →
        ((fun (_ : Str) (z : Str) => decide (z ∈ 𝒮)) x (f (id x, s ++ [false])) = true ↔
          f (id x, s ++ [false]) ∈ 𝒮) := fun _ _ => decide_eq_true_iff
    exact ⟨srch_mem hℓ hfiff (D := fun _ z => decide (z ∈ 𝒮)) (xof := fun x : Str => x)
      (a := x) hD hex, fun y hy m => srch_lexmin hℓ hfiff hD hy m⟩

end Oracle

end Cslib.Complexity.TwoQueries
