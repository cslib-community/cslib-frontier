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
    (p ^ k).totalDegree ≤ k * d ∧ (p + p).totalDegree ≤ d := by
  refine ⟨?_, by total_degree⟩
  total_degree
  exact Nat.mul_le_mul_left k hp

example [CommSemiring R] (p : MvPolynomial σ R) (n : ℕ) : n ≤ n ∧ (p.totalDegree ≤ 0 → True) := by
  refine ⟨?_, fun _ => ?_⟩
  · fail_if_success total_degree
    exact le_rfl
  · fail_if_success total_degree
    trivial

end CslibFrontierTests.TotalDegree
