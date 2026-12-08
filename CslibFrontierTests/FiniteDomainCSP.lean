/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.EqualityContraction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool

/-!
# Finite-domain exact-arity CSP unit tests

Checked witnesses covering:
* Definitional agreement of `ExactCSPSAT Bool` with `CSPSAT`.
* Satisfiability, unsatisfiability, repeated variables, malformed-arity rejection, and empty-domain
  unsatisfiability for `ExactCSPSAT`.
* Connected-component equality contraction (`eqRepTable`) on undirected edges, transitive chains,
  and out-of-range edge endpoints.
* Finite-domain Inv–Pol (`exists_ppDefEq_of_polymorphisms`) and core witnesses (both holding and
  failing `IsCore`).
* All-arities polymorphism reduction (`polyTimeReducible_of_polymorphisms_all_arities`) on a
  source language containing an empty relation, together with the nullary-polymorphism boundary.
* Core-with-constants reduction (`polyTimeReducible_core_with_constants`) on 3-coloring (`K₃`).
-/

namespace CslibFrontierTests.FiniteDomainCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.FinCSP Turing.MultiTapeTM

/-- Binary disequality (`K₃`) constraint language on `Fin 3`. -/
private def neqArity : Unit → ℕ := fun _ ↦ 2

private def neqSem : Unit → List (Fin 3) → Bool
  | (), [a, b] => a != b
  | (), _ => false

/-- Binary equality constraint language on `Fin 3`. -/
private def eqSem : Unit → List (Fin 3) → Bool
  | (), [a, b] => a == b
  | (), _ => false

-- Shared definition check: `ExactCSPSAT Bool` agrees definitionally with `CSPSAT`.
example {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ExactCSPSAT Bool arity sem = CSPSAT arity sem :=
  rfl

-- 3-coloring of `K₃` is satisfiable; a self-loop or malformed scope is rejected.
example : [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩] ∈ ExactCSPSAT (Fin 3) neqArity neqSem := by
  refine ⟨by decide, fun v ↦ ⟨v % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  decide

example : [⟨(), [7, 7]⟩] ∉ ExactCSPSAT (Fin 3) neqArity neqSem := by
  rintro ⟨_, σ, hσ⟩
  simp [CSP.eval, Constraint.eval, neqSem] at hσ

example : [⟨(), [0]⟩] ∉ ExactCSPSAT (Fin 3) neqArity (fun _ _ ↦ true) := by
  rintro ⟨hwf, _⟩
  have h := hwf ⟨(), [0]⟩ (by simp)
  norm_num [neqArity] at h

-- Empty domain: even the empty conjunction has no assignment `ℕ → Empty`.
example : ([] : CSP Unit ℕ) ∉ ExactCSPSAT Empty neqArity (fun _ _ ↦ true) := by
  rintro ⟨_, σ, _⟩
  exact (σ 0).elim

-- Connected-component equality contraction: undirected symmetry, transitive chains, isolated
-- vertices, and out-of-range endpoints ignored.
example : eqRepTable 4 [(0, 2), (2, 1)] = [0, 0, 0, 3] := by decide
example : eqRepTable 3 [(0, 5), (5, 2)] = [0, 1, 2] := by decide

-- Finite-domain Inv–Pol: the diagonal equality relation on `Fin 3` is preserved by all operations.
example : Nonempty (PPDefEq neqArity neqSem
    ({a : Fin 2 → Fin 3 | a 0 = a 1} : Set (Fin 2 → Fin 3))) := by
  refine exists_ppDefEq_of_polymorphisms neqArity neqSem _ ⟨fun _ ↦ 0, rfl⟩ ?_
  intro k _ f _ a ha
  exact congrArg f (funext fun j ↦ ha j)

-- Core witness: `K₃` disequality on `Fin 3` is a core.
private theorem isCore_neq : IsCore neqArity neqSem := by
  intro e he
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hmem : (fun i : Fin (neqArity ()) ↦ if i.val = 0 then x else y) ∈
        CSP.relation neqArity neqSem () := by
      rw [CSP.mem_relation_iff]
      simp [neqArity, neqSem, List.ofFn_succ, hne]
    have hres := CSP.mem_relation_iff.mp (he () (fun _ i ↦ if i.val = 0 then x else y)
      (fun _ ↦ hmem))
    simp [neqArity, neqSem, List.ofFn_succ, hxy] at hres
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

-- Non-core witness: binary equality on `Fin 3` admits a constant (non-bijective) endomorphism.
example : ¬ IsCore neqArity eqSem := by
  intro hcore
  have hconst : CSP.HasPolymorphism neqArity eqSem (fun _ : Fin 1 → Fin 3 ↦ (0 : Fin 3)) := by
    intro r _ _
    cases r
    rw [CSP.mem_relation_iff]
    simp [neqArity, eqSem, List.ofFn_succ]
  have hbij := hcore (fun _ ↦ 0) hconst
  have h01 : (0 : Fin 3) = 1 := hbij.1 rfl
  exact absurd h01 (by decide)

-- Empty-relation source language for exercising `polyTimeReducible_of_polymorphisms_all_arities`:
-- `false` is the empty unary relation; `true` is binary disequality on `Fin 3`.
private def emptyAndNeqArity : Bool → ℕ
  | false => 1
  | true => 2

private def emptyAndNeqSem : Bool → List (Fin 3) → Bool
  | false, _ => false
  | true, [a, b] => a != b
  | true, _ => false

example : CSP.relation emptyAndNeqArity emptyAndNeqSem false = ∅ := by
  ext a
  simp [emptyAndNeqSem]

-- `polyTimeReducible_of_polymorphisms_all_arities` reduces `emptyAndNeq` (containing an empty
-- source relation) to `neq` because `neq` has no nullary polymorphism.
example (encUnit : Unit ↪ List Bool) :
    PolyTimeReducible (encCSP encBool encNat) (encCSP encUnit encNat)
      (ExactCSPSAT (Fin 3) emptyAndNeqArity emptyAndNeqSem)
      (ExactCSPSAT (Fin 3) neqArity neqSem) := by
  refine polyTimeReducible_of_polymorphisms_all_arities encBool encUnit
    emptyAndNeqArity emptyAndNeqSem neqArity neqSem ?_
  intro k f hf r
  cases r with
  | true => exact hf ()
  | false =>
    cases k with
    | zero =>
      exfalso
      let mat : Fin 0 → Fin (neqArity ()) → Fin 3 := fun j ↦ j.elim0
      have hbad := hf () mat (fun j ↦ j.elim0)
      rw [CSP.mem_relation_iff] at hbad
      have hconst : (fun i : Fin (neqArity ()) ↦ f (fun j ↦ mat j i)) = fun _ ↦ f Fin.elim0 :=
        funext fun _ ↦ congrArg f (funext fun j ↦ j.elim0)
      rw [hconst] at hbad
      simp [neqArity, neqSem, List.ofFn_succ] at hbad
    | succ k' =>
      intro a ha
      have h0 := CSP.mem_relation_iff.mp (ha 0)
      simp [emptyAndNeqSem] at h0

-- Contrast on the nullary boundary: every positive-arity polymorphism of `eqSem` vacuously
-- preserves the empty relation, whereas the nullary constant `0` preserves `eqSem` but not `∅`.
example : ¬ (∀ (k : ℕ) (f : (Fin k → Fin 3) → Fin 3),
    CSP.HasPolymorphism neqArity eqSem f →
    CSP.HasPolymorphism emptyAndNeqArity emptyAndNeqSem f) := by
  intro hall
  have hconst : CSP.HasPolymorphism neqArity eqSem (fun _ : Fin 0 → Fin 3 ↦ (0 : Fin 3)) := by
    intro r _ _
    cases r
    rw [CSP.mem_relation_iff]
    simp [neqArity, eqSem, List.ofFn_succ]
  have hbad := hall 0 (fun _ ↦ 0) hconst false (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  rw [CSP.mem_relation_iff] at hbad
  simp [emptyAndNeqSem] at hbad

-- Core-with-constants reduction on `K₃` (`Fin 3`).
example (encUnit : Unit ↪ List Bool) (encFin3 : Fin 3 ↪ List Bool) :
    PolyTimeReducible (encCSP (encSum encUnit encFin3) encNat) (encCSP encUnit encNat)
      (ExactCSPSAT (Fin 3) (arityWithConsts neqArity) (semWithConsts neqSem))
      (ExactCSPSAT (Fin 3) neqArity neqSem) :=
  polyTimeReducible_core_with_constants encUnit encFin3 neqArity neqSem isCore_neq

end CslibFrontierTests.FiniteDomainCSP
