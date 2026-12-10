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

private noncomputable def testLin [CommSemiring R] (i : σ) (c : R) : MvPolynomial σ R :=
  C c * X i + 1

private noncomputable def testOpaque [CommSemiring R] (p : MvPolynomial σ R) : MvPolynomial σ R :=
  p + 0

private theorem testOpaque_totalDegree_le [CommSemiring R] (p : MvPolynomial σ R) :
    (testOpaque p).totalDegree ≤ p.totalDegree := by
  total_degree [testOpaque]

private def testOpaqueNat : ℕ := 2

private theorem testOpaqueNat_ge : 1 ≤ testOpaqueNat := by decide

example [CommRing R] [DecidableEq σ] (P : σ → Prop) [DecidablePred P] (Q : Prop) [Decidable Q]
    (s : Finset σ) (i : σ) (c : σ → R) (p : MvPolynomial σ R) (a b : σ → MvPolynomial σ R)
    (f : ∀ x, P x → MvPolynomial σ R) (d k : ℕ) (hp : p.totalDegree ≤ d)
    (hf : ∀ x (hx : P x), (f x hx).totalDegree ≤ k)
    (hab : ∀ x, x ∈ s → True ∧ (a x * b x).totalDegree ≤ k)
    (g : σ → MvPolynomial σ R) (hg : ∀ x, (g x).totalDegree ≤ k) :
    (testLin i (c i)).totalDegree ≤ 1 ∧
      (if Q then (X i : MvPolynomial σ R) else 0).totalDegree ≤ 1 ∧
      (∏ x ∈ s, if P x then (X x : MvPolynomial σ R) else 1 - X x).totalDegree ≤ s.card ∧
      (∏ x ∈ s, if hx : P x then f x hx else 0).totalDegree ≤ s.card * k ∧
      (aeval g p).totalDegree ≤ d * k ∧
      (∑ x ∈ s, a x * b x).totalDegree ≤ k ∧
      (∑ m ∈ p.support, monomial m (p.coeff m)).totalDegree ≤ d := by
  let ψ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval fun x => X x + C (c x)
  have hψ : (ψ p).totalDegree ≤ d := by total_degree
  exact ⟨by total_degree [testLin], by total_degree, by total_degree, by total_degree,
    by total_degree, by total_degree, by total_degree⟩

example [CommRing R] (s : Finset σ) (i : σ) (p : MvPolynomial σ R) (d k : ℕ)
    (hp : p.totalDegree ≤ d) :
    (testOpaque p * X i).totalDegree ≤ d + 1 ∧
      (X i : MvPolynomial σ R).totalDegree ≤ testOpaqueNat ∧
      ((p.totalDegree ≤ 0 ↔ True) → p.totalDegree ≤ 0) ∧
      (p = X i → (p * X i).totalDegree ≤ 2) ∧
      ((∀ t : Finset σ, t.card ≤ k) → (∏ x ∈ s, (X x : MvPolynomial σ R)).totalDegree ≤ k) ∧
      ((∀ q : MvPolynomial σ R,
          (testOpaque q).totalDegree ≤ q.totalDegree ∧ q.totalDegree ≤ 0) →
        (testOpaque p).totalDegree ≤ 0) := by
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, fun hcard => ?_, fun _ => by total_degree⟩
  · fail_if_success (total_degree; done)
    total_degree [testOpaque_totalDegree_le]
  · fail_if_success (total_degree; done)
    total_degree [testOpaqueNat_ge]
  · fail_if_success (total_degree; done)
    total_degree [h]
  · fail_if_success (total_degree; done)
    total_degree [h]
  · fail_if_success (total_degree; done)
    total_degree [hcard s]

example [CommSemiring R] (i : σ) :
    ∃ w : ℕ, (X i : MvPolynomial σ R).totalDegree ≤ w ∧ w = 2 := by
  apply Exists.intro
  · constructor
    · total_degree
      exact Nat.le_succ 1
    · rfl

example (p : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) ℕ)) (h : p = 0) :
    letI : Algebra (MvPolynomial (Fin 1) ℕ) (MvPolynomial (Fin 1) (MvPolynomial (Fin 1) ℕ)) :=
      (eval₂Hom (C.comp C) fun _ =>
        (X 0 : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) ℕ))).toAlgebra
    (aeval (R := MvPolynomial (Fin 1) ℕ)
      (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 1) (MvPolynomial (Fin 1) ℕ))) p + 0).totalDegree ≤
      0 := by
  total_degree
  simp [h]

/--
error: total_degree expects `p.totalDegree ≤ d`, got
  n ≤ n
-/
#guard_msgs in
example (n : ℕ) : n ≤ n := by total_degree

/--
error: total_degree: nothing to decompose in
  p.totalDegree ≤ d
-/
#guard_msgs in
example [CommSemiring R] (p : MvPolynomial σ R) (d : ℕ) : p.totalDegree ≤ d := by total_degree

/--
error: total_degree: argument `42` must be a definition name or a proposition
-/
#guard_msgs in
example [CommSemiring R] (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  total_degree [42]

/--
error: total_degree: argument `Nat` must be a definition name or a proposition
-/
#guard_msgs in
example [CommSemiring R] (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  total_degree [Nat]

/--
error: total_degree: argument `h _` has unresolved metavariables
-/
#guard_msgs in
example [CommSemiring R] (i : σ) (h : ∀ n : ℕ, n ≤ n) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  total_degree [h _]

/--
error: total_degree: argument `h _` has unresolved metavariables
-/
#guard_msgs in
example [CommSemiring R] (i : σ) (h : ∀ n : ℕ, n = n) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  total_degree [h _]

/--
error: total_degree: argument `h 1 _` has unresolved metavariables
-/
#guard_msgs in
example [CommSemiring R] (i : σ) (p : MvPolynomial σ R) (h : ∀ a : ℕ, a = 1 → p = X i) :
    p.totalDegree ≤ 1 := by
  total_degree [h 1 _]

/--
error: total_degree: argument `h 1 _` has unresolved metavariables
-/
#guard_msgs in
example [CommSemiring R] (i : σ)
    (h : ∀ a : ℕ, a = 1 → ((X i : MvPolynomial σ R).totalDegree ≤ 1 ↔ True)) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  total_degree [h 1 _]

end CslibFrontierTests.TotalDegree
