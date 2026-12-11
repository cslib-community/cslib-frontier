/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.NatDegree

set_option linter.privateModule false

/-!
# Tests for `nat_degree`

Covers univariate constructors (including `monomial`), `nat_degree [lem, ...]` simplification,
`natDegree ≤`/`<` and `degree <` (including `d = 0` empty sums), local `let` expansion, RHS-atom
preservation, quantified and `degree <` hypotheses, cyclic-hyp termination, non-module `HSMul`,
`hi`-escape fallback, non-`ℕ` `WithBot`, and mvar isolation.
-/

open Polynomial

section
variable {R : Type*} [CommRing R]

example (a b : R) (k d : ℕ) (p q : R[X]) (hp : p.natDegree ≤ d) (hq : q.natDegree = d) :
    ((0 : R[X]) + 1 + (k : R[X]) + ((-3 : ℤ) : R[X]) + C a - C b * X ^ k +
      a • (-p) + C a * q).natDegree ≤ max k d := by nat_degree

example {S : Type*} [CommRing S] (f : R →+* S) (p q : R[X]) (dp dq : ℕ)
    (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
    ((p.map f).derivative + (p.comp q).map f + (p.comp (-X + C 1)).map f).natDegree ≤
      dp * dq + dp := by nat_degree

example (s : Finset ℕ) (f : ℕ → R) (n d : ℕ) (c : Fin n → R) (p q : R[X]) (hn : 0 < n)
    (hp : p.degree < n) (hq : q.degree < n)
    (_hsum : (∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k).natDegree ≤ d) :
    (∏ i ∈ s, (X + C (f i))).natDegree ≤ s.card ∧
      (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) ∧
      (∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k).natDegree < (Finset.range (n + 1)).card ∧
      (p + q).degree < n ∧ p.natDegree ≤ n - 1 :=
  ⟨by nat_degree, by nat_degree, by nat_degree, by nat_degree, by nat_degree⟩

-- Local `let` expansion and RHS-atom preservation (including `expandNonAtom?` `avoid` guard).
example (a : R) (k : ℕ) (s : Finset ℕ) (p : R[X]) : True := by
  let g : R[X] := C a * X ^ 3 + 1
  let q : R[X] := p + p
  have _ : g.natDegree ≤ 3 ∧ q.natDegree ≤ q.natDegree ∧ (q + 0).natDegree ≤ q.natDegree ∧
      (X * q).natDegree ≤ 1 + q.natDegree ∧ (q ^ k).natDegree ≤ k * q.natDegree ∧
      (∏ _i ∈ s, q).natDegree ≤ s.card * q.natDegree ∧
      q.degree < ((q.natDegree + 1 : ℕ) : WithBot ℕ) :=
    ⟨by nat_degree, by nat_degree, by nat_degree, by nat_degree, by nat_degree, by nat_degree,
      by nat_degree⟩
  trivial

-- Cyclic degree hypotheses are skipped via `(polyDegArg? rhs').isNone`.
example (f g : R[X] → R[X]) (p : R[X]) (d : ℕ) (_hd : (g p).natDegree ≤ d)
    (_h1 : ∀ x : R[X], (f x).natDegree ≤ (g x).natDegree)
    (_h2 : ∀ x : R[X], (g x).natDegree ≤ (f x).natDegree) :
    ((g p) ^ 2).natDegree ≤ 2 * d := by nat_degree

-- Dependent membership proof `hi` in a bound falls back safely instead of escaping scope.
example (s : Finset ℕ) (f : ℕ → R[X])
    (_hfallback : ∀ t : Finset ℕ, (∏ i ∈ t, f i).natDegree ≤ t.card)
    (_h : ∀ i (hi : i ∈ s), (f i).natDegree ≤ (if hi = hi then 1 else 2)) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by nat_degree

-- `tryCloseNatGoal`, `inAtoms`, and `lookupLocalBound?` do not assign outer metavariables.
example (p : R[X]) (_hp : p.natDegree ≤ 1) :
    ∃ q : R[X], (q.natDegree ≤ 1 → (p + 0).natDegree ≤ 1 ∧ (p ^ 2).natDegree ≤ 2) ∧ q = 0 := by
  apply Exists.intro
  · refine ⟨fun _ => ⟨by nat_degree, by nat_degree⟩, ?_⟩
    rfl

-- Non-module `HSMul` (self-action `p • q` on `R[X]`) falls back cleanly without error.
example (p q : R[X]) (_h : ∀ a b : R[X], (a • b).natDegree ≤ 2) :
    (p • q).natDegree ≤ 2 := by nat_degree

-- Wave 2: `nat_degree [lem, ...]` (global defs, rewrite lemmas, `←`) and `Polynomial.monomial`.
private noncomputable def w2Aux {R : Type*} [CommRing R] (a : R) (p : R[X]) : R[X] := C a * p + X
private noncomputable def w2Wrap {R : Type*} [CommRing R] (a : R) (p : R[X]) : R[X] :=
  w2Aux a p + 1

example (a : R) (n d : ℕ) (c : Fin n → R) (p q : R[X]) (hp : p.natDegree ≤ d)
    (heq : w2Wrap a p = q) :
    (w2Wrap a p).natDegree ≤ max d 1 ∧ q.natDegree ≤ max d 1 ∧
      (∑ i : Fin n, monomial i.val (c i)).natDegree ≤ n - 1 :=
  ⟨by nat_degree [w2Wrap, w2Aux], by nat_degree [← heq, w2Wrap, w2Aux], by nat_degree⟩

-- Single-goal closure and multi-goal isolation for `nat_degree [lem, ...]`.
set_option linter.style.multiGoal false in
example (p q : R[X]) (hp : p.natDegree ≤ 0) :
    (p.natDegree ≤ 0 ∧ (0 : R[X]).natDegree ≤ 0) ∧ (p.natDegree ≤ 0 ∧ True) ∧
      (p.natDegree ≤ 0 ∧ (q + 0).natDegree ≤ q.natDegree) := by
  refine ⟨⟨by nat_degree [hp], by nat_degree [Polynomial.natDegree_zero, le_rfl]⟩, ?_, ?_⟩
  · constructor
    nat_degree [hp]
    trivial
  · constructor
    nat_degree [hp]
    nat_degree
end

-- Non-`ℕ` `WithBot.some` and unknown `[lem]` produce expected single errors.
/-- error: nat_degree expects a `natDegree` or `degree` bound, got
  x < ↑3 -/
#guard_msgs in
example (x : WithBot ℤ) : x < WithBot.some (3 : ℤ) := by nat_degree

/-- error: Unknown identifier `noSuchNatDegreeDef` -/
#guard_msgs in
example {R : Type*} [CommRing R] (p : R[X]) : p.natDegree ≤ 0 := by nat_degree [noSuchNatDegreeDef]

/-- error: Unknown identifier `noSuchNatDegreeDef` -/
#guard_msgs in
example {R : Type*} [CommRing R] (a : R) (p : R[X]) : (w2Wrap a p).natDegree ≤ 0 := by
  nat_degree [w2Wrap, noSuchNatDegreeDef]
