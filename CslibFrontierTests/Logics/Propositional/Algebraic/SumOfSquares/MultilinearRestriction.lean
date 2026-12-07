/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.MultilinearRestriction
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Client tests for `SumOfSquares.MultilinearRestriction`

Exercises active-variable support, restricted box and Boolean axiom sets, single-variable Boolean
restriction, multilinear normal form modulo `X v ^ 2 - X v`, and wide-monomial hit-tree induction
on concrete two-variable polynomials over `ℤ`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SumOfSquares.MultilinearRestriction

open Finset MvPolynomial Cslib.Logic.PL.SOS.Psatz

/-- `boxIneqsOn` and `boolAxiomsOn` over `Finset.univ` recover `boxIneqs` and `booleanAxioms`. -/
example :
    boxIneqsOn (Finset.univ : Finset (Fin 2)) ℤ = boxIneqs (Fin 2) ℤ ∧
      boolAxiomsOn (Finset.univ : Finset (Fin 2)) ℤ = booleanAxioms (Fin 2) ℤ :=
  ⟨boxIneqsOn_univ, boolAxiomsOn_univ⟩

/-- Single-variable Boolean restriction on `X 0 * X 1 + 1` contracts variable support and agrees
with substitution at `0` and `1`. -/
example :
    let p : MvPolynomial (Fin 2) ℤ := X 0 * X 1 + 1
    restrictPoly (0 : Fin 2) false p = 1 ∧
      restrictPoly (0 : Fin 2) true p = X 1 + 1 ∧
      SupportedOn ({1} : Finset (Fin 2)) (restrictPoly (0 : Fin 2) true p) := by
  intro p
  have h0 : restrictPoly (0 : Fin 2) false p = 1 := by
    simp [p, restrictPoly_X_eq, restrictPoly_X_ne (show (1 : Fin 2) ≠ 0 by decide)]
  have h1 : restrictPoly (0 : Fin 2) true p = X 1 + 1 := by
    simp [p, restrictPoly_X_eq, restrictPoly_X_ne (show (1 : Fin 2) ≠ 0 by decide)]
  refine ⟨h0, h1, ?_⟩
  rw [h1]
  exact supportedOn_add (supportedOn_X (by simp)) (supportedOn_one _)

/-- Affine restriction identities on `2 * X 0 + X 1 - 1`. -/
example :
    let f : MvPolynomial (Fin 2) ℤ := C 2 * X 0 + X 1 - 1
    f - restrictPoly (0 : Fin 2) false f = C (f.coeff (Finsupp.single 0 1)) * X 0 ∧
      f - restrictPoly (0 : Fin 2) true f = -C (f.coeff (Finsupp.single 0 1)) * (1 - X 0) := by
  intro f
  have hdeg : f.totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])
    · exact (totalDegree_X 1).le
    · rw [totalDegree_one]; exact Nat.zero_le 1
  exact ⟨affine_sub_restrict_false hdeg 0, affine_sub_restrict_true hdeg 0⟩

/-- Multilinear normal form annihilates Boolean-axiom multiples and admits a degree-bounded
decomposition modulo `boolAxiomsOn`. -/
example :
    let p : MvPolynomial (Fin 2) ℤ := (X 1 + 1) * (X 0 ^ 2 - X 0)
    mlPoly p = 0 ∧
      ∃ L : List (MvPolynomial (Fin 2) ℤ × MvPolynomial (Fin 2) ℤ),
        (∀ q ∈ L, q.2 ∈ boolAxiomsOn (Finset.univ : Finset (Fin 2)) ℤ ∧
          (q.1 * q.2).totalDegree ≤ p.totalDegree) ∧
        (L.map fun q => q.1 * q.2).sum = p := by
  intro p
  have hml : mlPoly p = 0 := mlPoly_mul_boolAxiom (X 1 + 1) 0
  have hsupp : SupportedOn (Finset.univ : Finset (Fin 2)) p := fun _ _ => Finset.subset_univ _
  exact ⟨hml, exists_eqTerms_of_mlPoly_eq_zero hsupp hml⟩

/-- A finite decision tree of Boolean restrictions eliminating all `d`-wide monomials within
depth budget `h`. -/
private inductive WideFreeTree (V : Type*) [DecidableEq V] (d : ℕ) :
    Finset V → List (MvPolynomial V ℤ) → ℕ → Prop
  | leaf {S ps h} : wideMonoms d ps = ∅ → WideFreeTree V d S ps h
  | branch {S ps v h} : v ∈ S →
      WideFreeTree V d (S.erase v) (ps.map (restrictPoly v false)) h →
      WideFreeTree V d (S.erase v) (ps.map (restrictPoly v true)) (h + 1) →
      WideFreeTree V d S ps (h + 1)

/-- Non-vacuous invocation of `wideMonoms_hitTree_induction` on `[X 0 * X 1]` with `d = 1`,
`N₀ = 2`, `h = 1`: verifies `[X 0 * X 1]` actually has a wide monomial (`wideMonoms ≠ ∅`) and
constructs a genuine depth-`1` wide-eliminating restriction tree via induction. -/
example :
    let ps : List (MvPolynomial (Fin 2) ℤ) := [X 0 * X 1]
    (wideMonoms 1 ps).Nonempty ∧
      WideFreeTree (Fin 2) 1 Finset.univ ps 1 := by
  intro ps
  have hxy : (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hml_xy : mlMonom (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext ⟨v, hv⟩
    match v with
    | 0 => simp [mlMonom_apply, Finsupp.mem_support_iff]
    | 1 => simp [mlMonom_apply, Finsupp.mem_support_iff]
    | _ + 2 => omega
  have hmem_wide : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∈ wideMonoms 1 ps := by
    rw [mem_wideMonoms]
    refine ⟨⟨X 0 * X 1, List.mem_singleton_self _, ?_⟩, ?_⟩
    · rw [hxy, mlPoly_monomial, hml_xy, mem_support_iff, coeff_monomial, ite_eq_left rfl]
      exact one_ne_zero
    · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
      decide
  have hcard : (wideMonoms 1 ps).card * (2 - 1) ^ 1 < 2 ^ 1 := by
    have hle : (wideMonoms 1 ps).card ≤ (ps.map fun p => p.support.card).sum :=
      card_wideMonoms_le_sum_support 1 ps
    have hmon : (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support.card ≤ 1 := by
      rw [hxy]
      exact (Finset.card_le_card support_monomial_subset).trans (by simp)
    simp only [ps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hle ⊢
    omega
  refine ⟨⟨_, hmem_wide⟩, wideMonoms_hitTree_induction
    (V := Fin 2) (R := ℤ) (α := List (MvPolynomial (Fin 2) ℤ))
    (Valid := fun S xs => ∀ p ∈ xs, SupportedOn S p)
    (polys := id)
    (Goal := WideFreeTree (Fin 2) 1)
    (d := 1) (N₀ := 2) (h := 1) (S := Finset.univ) (x := ps)
    (fun hx => hx)
    (fun _ h0 => .leaf h0)
    (fun {S xs v _} hx hv =>
      ⟨xs.map (restrictPoly v false), xs.map (restrictPoly v true),
        fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact supportedOn_restrictPoly (hx p hp),
        fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact ⟨p, hp, rfl⟩,
        fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact supportedOn_restrictPoly (hx p hp),
        fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact ⟨p, hp, rfl⟩,
        fun h0 h1 => .branch hv h0 h1⟩)
    (by simp)
    (fun _ _ _ _ => Finset.subset_univ _)
    hcard⟩

end CslibFrontierTests.SumOfSquares.MultilinearRestriction
