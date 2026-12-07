/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.Unique

/-!
# Tests for unique-solution finite-domain constraint satisfaction (`UCSP`)

Strict `module`, ordinary-`import` client checks exercising `UCSP`, `UCSP.mem_iff`,
`UCSP.polyTimeReducible_USAT`, `UCSP.mem_US`, `UCSP.mem_DP`,
`UCSP.polyTimeReducible_compl_SAT_of_const`, and `UCSP.mem_coNP_of_const` on concrete `Fin 3`
(including a template with an empty relation preserved by a unary constant polymorphism) and
`Empty` domain witnesses.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.CSP.Unique

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Concrete 3-element domain `Fin 3` with a binary equality relation and an empty unary relation:
preserved by the unary constant polymorphism `0` (empty relations impose no condition), so `UCSP`
reduces to `USAT`, its complement reduces to `SAT`, and `UCSP` lies in `US`, `DP`, and `coNP`. -/
theorem witness_fin3_const_poly_with_empty_rel :
    let arity : Bool → ℕ := fun b => if b then 2 else 1
    let sem : Bool → List (Fin 3) → Bool
      | true, [a, b] => a == b
      | _, _ => false
    PolyTimeReducible (encCSP encBool encNat) encCNF (UCSP arity sem) USAT ∧
      PolyTimeReducible (encCSP encBool encNat) encCNF (UCSP arity sem)ᶜ SAT ∧
      UCSP arity sem ∈ US (encCSP encBool encNat) ∧
      UCSP arity sem ∈ DP (encCSP encBool encNat) ∧
      UCSP arity sem ∈ coNP (encCSP encBool encNat) := by
  intro arity sem
  have hpoly : CSP.HasPolymorphism arity sem (fun _ : Fin 1 → Fin 3 => 0) :=
    (CSP.hasPolymorphism_const_iff arity sem 0).mpr fun R hne => by
      cases R with
      | false =>
        obtain ⟨a, ha⟩ := hne
        simp [CSP.mem_relation_iff, arity, sem] at ha
      | true => rfl
  exact ⟨UCSP.polyTimeReducible_USAT _ _ _,
    UCSP.polyTimeReducible_compl_SAT_of_const _ _ _ 0 hpoly,
    UCSP.mem_US _ _ _, UCSP.mem_DP _ _ _, UCSP.mem_coNP_of_const _ _ _ 0 hpoly⟩

/-- Non-vacuity of `UCSP` on a 3-element domain: a binary equality constraint has 3 solutions
(hence not in `UCSP`), while pinning variable 0 to `1 : Fin 3` makes the solution unique. -/
theorem witness_fin3_unique_vs_nonunique :
    let arity : Bool → ℕ := fun b => if b then 2 else 1
    let sem : Bool → List (Fin 3) → Bool
      | true, [a, b] => a == b
      | false, [a] => a == 1
      | _, _ => false
    ([⟨true, [0, 1]⟩] : CSP Bool ℕ) ∉ UCSP arity sem ∧
      ([⟨true, [0, 1]⟩, ⟨false, [0]⟩] : CSP Bool ℕ) ∈ UCSP arity sem := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨_, σ, _, huniq⟩ := UCSP.mem_iff.mp h
    have h0 := huniq (fun _ => 0) rfl 0 (by simp [CSP.vars])
    have h1 := huniq (fun _ => 1) rfl 0 (by simp [CSP.vars])
    exact absurd (h0.trans h1.symm) (by decide)
  · refine UCSP.mem_iff.mpr ⟨by simp [CSP.WellFormed], fun _ => 1, rfl, fun τ hτ v hv => ?_⟩
    simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Constraint.eval, List.map_cons, List.map_nil, beq_iff_eq] at hτ
    simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hτ.2
    · exact hτ.1.symm.trans hτ.2
    · exact hτ.2

/-- Unconditional `UCSP.mem_US` also covers the empty domain `Empty`. -/
theorem witness_empty_domain_mem_US :
    let encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
    UCSP (D := Empty) (fun () => 1) (fun () _ => true) ∈ US (encCSP encUnit encNat) :=
  UCSP.mem_US _ _ _

end CslibFrontierTests.Computability.Complexity.Problems.CSP.Unique
