/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.TotalDegree

/-! # Tests for `total_degree` -/

set_option linter.privateModule false

namespace CslibFrontierTests.TotalDegree

open MvPolynomial

variable {σ τ R S : Type*}

example [CommSemiring R] [CommSemiring S] (i : σ) (s : σ →₀ ℕ) (c : R) (k : ℕ)
    (f : σ → τ) (φ : R →+* S) (p : MvPolynomial σ R) (d : ℕ) (hp : p.totalDegree ≤ d) :
    (C c * (X i ^ k + 1) + 0 : MvPolynomial σ R).totalDegree ≤ k ∧
      (monomial s c * X i : MvPolynomial σ R).totalDegree ≤ (s.sum fun _ => id) + 1 ∧
      (map φ (rename f (c • p))).totalDegree ≤ d :=
  ⟨by total_degree, by total_degree, by total_degree⟩

example [CommSemiring R] (s : Finset σ) (c : σ → R) (e : σ → ℕ) :
    (∑ i ∈ s, C (c i) * X i : MvPolynomial σ R).totalDegree ≤ 1 ∧
      (∏ i ∈ s, (X i : MvPolynomial σ R) ^ e i).totalDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, (X i : MvPolynomial σ R)).totalDegree ≤ s.card :=
  ⟨by total_degree, by total_degree, by total_degree⟩

example [CommRing R] (f : σ → τ) (v : σ) (c : R) (u : ℤˣ) (a b : MvPolynomial σ R) (dA dB : ℕ)
    (ha : (rename f a).totalDegree ≤ dA) (hb : (rename f b).totalDegree ≤ dB) :
    (-(C c * (X v ^ 2 - 1)) : MvPolynomial σ R).totalDegree ≤ 2 ∧
      (u • (1 - X v : MvPolynomial σ R)).totalDegree ≤ 1 ∧
      ((1 - rename f a) * rename f b).totalDegree ≤ dA + dB :=
  ⟨by total_degree, by total_degree, by total_degree⟩

example [CommSemiring R] (p q : MvPolynomial σ R) (k d : ℕ) (hp : p.totalDegree ≤ d)
    (_ : q.totalDegree ≤ (p + p).totalDegree) :
    (p ^ k).totalDegree ≤ k * d ∧ (p + p).totalDegree ≤ d :=
  ⟨by total_degree, by total_degree⟩

example [CommSemiring R] (p q : MvPolynomial σ R) (s : Finset σ) (c : σ → R) (e : σ → ℕ)
    (n : ℕ) :
    ((p • q) + 0).totalDegree ≤ (p • q).totalDegree ∧
      (∏ j ∈ s, (C (c j) : MvPolynomial σ R) ^ e j).totalDegree ≤ 0 ∧
      n ≤ n ∧ (p.totalDegree ≤ 0 → True) := by
  refine ⟨by total_degree, by total_degree, ?_, fun _ => ?_⟩
  · fail_if_success total_degree
    exact le_rfl
  · fail_if_success total_degree
    trivial

example [CommSemiring R] (i j : σ) (_ : ∀ q : MvPolynomial σ R, q.totalDegree ≤ 5) :
    ∃ (p : MvPolynomial σ R),
      (p.totalDegree ≤ 5 → (X i * X j : MvPolynomial σ R).totalDegree ≤ 2) ∧ p = X j := by
  apply Exists.intro
  · constructor
    · intro _
      total_degree
    · rfl

example (n : ℕ) (p : MvPolynomial (Fin 2) ℕ) :
    letI : HSMul ℕ (MvPolynomial (Fin 2) ℕ) (MvPolynomial (Fin 2) ℕ) := ⟨fun k q => q ^ k⟩
    ((n • p) + 0).totalDegree ≤ (n • p).totalDegree := by
  total_degree

example [CommSemiring R] (p : MvPolynomial σ R) (h : ∀ q : MvPolynomial σ R, q.totalDegree ≤ 0) :
    p.totalDegree ≤ 0 := by
  total_degree

example [CommRing R] {n d k : ℕ} (i j : σ) (s : Finset σ) (f : σ → MvPolynomial τ R)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ k) (g : ℕ → MvPolynomial σ R)
    (hg : ∀ r, (g r).totalDegree ≤ r) (p : MvPolynomial σ R) (hp : p.totalDegree ≤ d) :
    (p - C (0 : R)).totalDegree ≤ d ∧
      (∏ a ∈ s, f a).totalDegree ≤ s.card * k ∧
      (∏ j : Fin n, (X j : MvPolynomial (Fin n) R)).totalDegree ≤ n ∧
      (X i : MvPolynomial σ R).totalDegree ≤ (i :: ([] : List σ)).length ∧
      (∑ j ∈ Finset.range (k + 1), (X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ j).totalDegree ≤ k ∧
      (∑ ab ∈ Finset.antidiagonal n, g ab.1 * g ab.2).totalDegree ≤ n ∧
      (p ^ k).totalDegree ≤ k * p.totalDegree := by
  refine ⟨?_, by total_degree, by total_degree, by total_degree, by total_degree,
    by total_degree, by total_degree⟩
  let q := p - C (0 : R)
  let shift (a : MvPolynomial σ R) := a - C (0 : R)
  have _ : (shift p).totalDegree ≤ d := by total_degree
  let z : MvPolynomial σ R := X j - X j
  let r := p + 0
  have _ : z.totalDegree ≤ z.totalDegree ∧ (z + 0).totalDegree ≤ z.totalDegree ∧
      (X i * z).totalDegree ≤ 1 + z.totalDegree ∧ (z ^ k).totalDegree ≤ k * z.totalDegree ∧
      (X i * r).totalDegree ≤ 1 + r.totalDegree :=
    ⟨by total_degree, by total_degree, by total_degree, by total_degree, by total_degree⟩
  change q.totalDegree ≤ d
  total_degree

example [CommSemiring R] (i j : σ) (s : Finset σ) (p : MvPolynomial σ R) (d : ℕ)
    (f g : MvPolynomial σ R → MvPolynomial σ R) (u : σ → MvPolynomial σ R) (b : {x // x ∈ s} → ℕ)
    (_ : ∀ q : MvPolynomial σ R, q.totalDegree ≤ q.totalDegree)
    (_ : ∀ q, q.totalDegree ≤ (f q).totalDegree)
    (_ : ∀ q, (f q).totalDegree ≤ (g q).totalDegree)
    (_ : ∀ q, (g q).totalDegree ≤ (f q).totalDegree)
    (_ : ∀ x (hx : x ∈ s), (u x).totalDegree ≤ b ⟨x, hx⟩)
    (hfail : False ∨ p.totalDegree ≤ d) :
    p.totalDegree ≤ d ∧ (p + 0).totalDegree ≤ p.totalDegree ∧
      (X i * ∏ x ∈ s, u x).totalDegree ≤ 1 + (∏ x ∈ s, u x).totalDegree ∧
      (X j * ∑ x ∈ s, u x).totalDegree ≤ 1 + (∑ x ∈ s, u x).totalDegree := by
  refine ⟨?_, by total_degree, by total_degree, by total_degree⟩
  fail_if_success total_degree
  exact hfail.resolve_left False.elim

example [CommSemiring R] (i j : σ) (p : MvPolynomial σ R) (d : ℕ)
    (f g : MvPolynomial σ R → MvPolynomial σ R)
    (_ : ∀ q, (f q).totalDegree ≤ q.totalDegree)
    (_ : ∀ q, (g q).totalDegree ≤ (f q).totalDegree) (_ : p.totalDegree ≤ d) :
    (f (X i + X j)).totalDegree ≤ 1 ∧ (g p).totalDegree ≤ d :=
  ⟨by total_degree, by total_degree⟩

end CslibFrontierTests.TotalDegree
