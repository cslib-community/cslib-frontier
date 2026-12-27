/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import CslibFrontier.Computability.Complexity.FineGrained.CountingFiniteCSP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.EqualityContraction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness
import CslibFrontier.Logics.Polymorphism.BooleanClone

/-!
# Finite-domain CSP and exact-arity CSP tests

Consolidated unit tests for finite-domain CSP compilation, model counting, and exact-arity
reductions.
-/

set_option linter.privateModule false

/-! ## Finite-domain CSP unit tests -/
namespace Section_FiniteCSP
open Cslib.Logic.PL
open Cslib.BitString
open Cslib.Complexity
open Turing.MultiTapeTM
open SubexponentialSAT

namespace CslibFrontierTests.FiniteCSP

private def requiresTrue : CSP Unit ℕ := [⟨(), [0]⟩]

private def trueSem (_ : Unit) (xs : List Bool) : Bool := xs == [true]

example : requiresTrue.modelCountOn trueSem ∅ (fun _ => false) = 0 := by decide
example : requiresTrue.modelCountOn trueSem ∅ (fun _ => true) = 1 := by decide
example : requiresTrue.modelCountOn trueSem {0} (fun _ => false) =
    requiresTrue.modelCountOn trueSem {0} (fun _ => true) :=
  CSP.modelCountOn_eq_of_coverage _ _ (by decide) _ _

-- Bit width computation
example : CSP.bitWidth 1 = 1 := by decide
example : CSP.bitWidth 2 = 1 := by decide
example : CSP.bitWidth 3 = 2 := by decide
example : CSP.bitWidth 4 = 2 := by decide
example : CSP.bitWidth 5 = 3 := by decide
example : CSP.bitWidth 8 = 3 := by decide

-- Binary encoding round-trips
example : lowBits 2 0 = [false, false] := by decide
example : lowBits 2 1 = [true, false] := by decide
example : lowBits 2 2 = [false, true] := by decide
example : lowBits 2 3 = [true, true] := by decide
example : lsbValue [true, false] = 1 := by decide
example : lsbValue [false, true] = 2 := by decide
example : lsbValue (lowBits 3 5) = 5 := by decide

/-- Disequality semantics over `Fin q`. -/
def semNeq (q : ℕ) : Unit → List (Fin q) → Bool
  | (), [c1, c2] => c1 != c2
  | (), _ => false

/-- Triangle graph K₃ 3-coloring CSP instance. -/
def triangleCSP : CSP Unit ℕ :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩]

/-- Path graph P₃ 3-coloring CSP instance. -/
def pathCSP : CSP Unit ℕ :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩]

-- Model counts directly on finite-domain CSP
example : triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) = 6 := by decide
example : pathCSP.modelCountOn (semNeq 3) (Finset.range 3) = 12 := by decide
example : triangleCSP.modelCountOn (semNeq 2) (Finset.range 3) = 0 := by decide

-- Model counts on compiled Boolean CSP
example :
    (triangleCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3))
      (Finset.range 6) = 6 := by
  decide

example :
    (pathCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3)) (Finset.range 6) = 12 := by
  decide

example :
    (triangleCSP.toBoolean 2 3).modelCountOn (CSP.semBoolean 2 (semNeq 2))
      (Finset.range 3) = 0 := by
  decide

-- Model count equivalence theorem application
example :
    (triangleCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3)) (Finset.range 6) =
    triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) :=
  CSP.modelCountOn_toBoolean 3 3 (semNeq 3) triangleCSP (by decide)

-- Width and variable bounds
example : (triangleCSP.toBoolean 3 3).all (fun c => c.scope.length ≤ 4) = true := by decide
example : (triangleCSP.toBoolean 3 3).vars.all (fun v => decide (v < 6)) = true := by decide
example : CSP.validDeclaredCSP 4 6 (triangleCSP.toBoolean 3 3) = true := by decide

-- Satisfiability and unsatisfiability checks
example : 0 < triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) := by decide
example : triangleCSP.modelCountOn (semNeq 2) (Finset.range 3) = 0 := by decide

-- Satisfiability equivalence and variable count bound on compiled Boolean CSP
example :
    (triangleCSP.toBoolean 3 3).Satisfiable (CSP.semBoolean 3 (semNeq 3)) ↔
    triangleCSP.Satisfiable (semNeq 3) :=
  CSP.satisfiable_toBoolean 3 3 (semNeq 3) triangleCSP (by decide)

example : (triangleCSP.toBoolean 3 3).numVars ≤ 3 * CSP.bitWidth 3 :=
  CSP.numVars_toBoolean_le (by decide)

-- Polynomial-time compilation and compiled encoding length bound
example :
    ComputableInPolyTime (fun x : DeclaredCSP Unit => x.formula.toBoolean 3 x.numVars)
      (encDeclaredCSP encUnit)
      (encCSP (encSilentOption encUnit) encNat) :=
  CSP.computableInPolyTime_toBoolean encUnit 3

example :
    ComputableInPolyTime
      (fun x : DeclaredCSP Unit =>
        { numVars := x.numVars * CSP.bitWidth 3
          formula := x.formula.toBoolean 3 x.numVars : DeclaredCSP (Option Unit) })
      (encDeclaredCSP encUnit)
      (encDeclaredCSP (encSilentOption encUnit)) :=
  CSP.computableInPolyTime_toBooleanDeclared encUnit 3

example :
    PolyBounded
      (fun x : DeclaredCSP Unit => (encDeclaredCSP encUnit x).length)
      (fun x : DeclaredCSP Unit =>
        (encDeclaredCSP (encSilentOption encUnit)
          { numVars := x.numVars * CSP.bitWidth 3
            formula := x.formula.toBoolean 3 x.numVars }).length) :=
  CSP.polyBounded_length_toBooleanDeclared encUnit 3

-- Native declared-variable exact counting on `Fin 3` (graph 3-coloring)
example :
    ∃ (count : DeclaredCSP Unit → ℕ) (T S : DeclaredCSP Unit → ℕ) (A c e a b_space : ℕ),
      ComputableInOWithOutput count (encDeclaredCSP encUnit) encNat T S ∧
      (∀ x, count x = if CSP.validDeclaredCSP 2 x.numVars x.formula then
        x.formula.modelCountOn (semNeq 3) (Finset.range x.numVars) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.numVars) *
        (((encDeclaredCSP encUnit x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * ((encDeclaredCSP encUnit x).length + 1) ^ b_space) :=
  CSP.exists_declaredCounter_finiteDomain encUnit 3 2 (semNeq 3)

-- Native occurring-variable exact counting on `Fin 3`
example :
    ∃ (count : CSP Unit ℕ → ℕ) (T S : CSP Unit ℕ → ℕ) (A c e a b_space : ℕ),
      ComputableInOWithOutput count (encCSP encUnit encNat) encNat T S ∧
      (∀ F : CSP Unit ℕ, (∀ c ∈ F, c.scope.length ≤ 2) → count F = F.modelCount (semNeq 3)) ∧
      (∀ F : CSP Unit ℕ, (T F : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale F.numVars) *
        (((encCSP encUnit encNat F).length : ℝ) + 1) ^ e) + c) ∧
      (∀ F : CSP Unit ℕ, S F ≤ a * ((encCSP encUnit encNat F).length + 1) ^ b_space) :=
  CSP.exists_modelCounter_finiteDomain encUnit encNat 3 2 (semNeq 3)

-- Subexponential-time decision for bounded-arity CSP on `Fin 3`
example : DecidableInSubexpTime (CSP.KCSP 2 (semNeq 3)) (encCSP encUnit encNat) CSP.numVars :=
  CSP.decidableInSubexpTime_finiteDomainKCSP encUnit encNat 3 2 (semNeq 3)

end CslibFrontierTests.FiniteCSP
end Section_FiniteCSP

/-! ## Finite-domain exact-arity CSP unit tests -/
namespace Section_FiniteDomainCSP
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

/-! ### Non-vacuity and boundary witnesses for `FiniteDomain.Hardness` -/

/-- `K₃` with a twin fourth vertex (`3` behaves identically to `0`): non-core retracting onto a
3-element core. -/
private def twinK3Retract : Fin 4 → Fin 4
  | ⟨3, _⟩ => 0
  | x => x

private def twinK3Sem : Unit → List (Fin 4) → Bool
  | (), [a, b] => twinK3Retract a != twinK3Retract b
  | (), _ => false

private theorem twinK3Retract_idem (x : Fin 4) :
    twinK3Retract (twinK3Retract x) = twinK3Retract x := by
  revert x; decide

private theorem hasPolymorphism_twinK3Retract :
    CSP.HasPolymorphism neqArity twinK3Sem (fun x : Fin 1 → Fin 4 ↦ twinK3Retract (x 0)) := by
  intro r a ha
  cases r
  have h0 := CSP.mem_relation_iff.mp (ha 0)
  rw [CSP.mem_relation_iff, show List.ofFn (fun i ↦ twinK3Retract (a 0 i)) =
      (List.ofFn (a 0)).map twinK3Retract by rw [List.map_ofFn]; rfl]
  rcases List.length_eq_two.mp (by rw [List.length_ofFn]; rfl : (List.ofFn (a 0)).length = 2) with
    ⟨x, y, hxy⟩
  rw [hxy] at h0 ⊢
  simpa [twinK3Sem, twinK3Retract_idem] using h0

-- Non-core witness: `twinK3Sem` is not a core because `twinK3Retract` is a non-injective
-- endomorphism (`twinK3Retract 0 = twinK3Retract 3`).
example : ¬ IsCore neqArity twinK3Sem := by
  intro hcore
  have h03 : (0 : Fin 4) = 3 := (hcore twinK3Retract hasPolymorphism_twinK3Retract).1 rfl
  exact absurd h03 (by decide)

-- Explicit idempotent core retraction witness on `twinK3Sem`: `twinK3Retract` is idempotent,
-- preserves `twinK3Sem`, and its 3-element range `{0, 1, 2}` is a core.
example :
    CSP.HasPolymorphism neqArity twinK3Sem (fun x : Fin 1 → Fin 4 ↦ twinK3Retract (x 0)) ∧
    (∀ x : Fin 4, twinK3Retract (twinK3Retract x) = twinK3Retract x) ∧
    IsCore neqArity (restrictSem twinK3Sem (Set.range twinK3Retract)) := by
  refine ⟨hasPolymorphism_twinK3Retract, twinK3Retract_idem, ?_⟩
  intro e he
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨ax, hax⟩ := x.property
    obtain ⟨ay, hay⟩ := y.property
    have hne' : twinK3Retract x.val ≠ twinK3Retract y.val := by
      rw [← hax, ← hay, twinK3Retract_idem, twinK3Retract_idem]
      intro h
      exact hne (Subtype.ext (hax.symm.trans (h.trans hay)))
    have hmem : (fun i : Fin (neqArity ()) ↦ if i.val = 0 then x else y) ∈
        CSP.relation neqArity (restrictSem twinK3Sem (Set.range twinK3Retract)) () := by
      rw [CSP.mem_relation_iff]
      simp [neqArity, restrictSem, twinK3Sem, List.ofFn_succ, hne']
    have hres := CSP.mem_relation_iff.mp
      (he () (fun _ i ↦ if i.val = 0 then x else y) (fun _ ↦ hmem))
    simp [neqArity, restrictSem, twinK3Sem, List.ofFn_succ, hxy] at hres
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

-- Negative boundary witness: binary equality `eqSem` on `Fin 3` fails the projection-quotient
-- hypothesis `hproj` of `npComplete_of_proj_quotient_on_core` because any core image has size ≤ 1,
-- so no surjective map `S → Bool` exists.
example : ¬ ∃ (r : Fin 3 → Fin 3),
    CSP.HasPolymorphism neqArity eqSem (fun x : Fin 1 → Fin 3 ↦ r (x 0)) ∧
    IsCore neqArity (restrictSem eqSem (Set.range r)) ∧
    ∃ (dim : ℕ) (S : Set (Fin dim → Set.range r)) (h : S → Bool),
      Function.Surjective h := by
  rintro ⟨r, _, hcore, dim, S, h, hsurj⟩
  obtain ⟨s₀, hs₀⟩ := hsurj false
  obtain ⟨s₁, hs₁⟩ := hsurj true
  have hne : s₀ ≠ s₁ := fun heq ↦ by
    rw [heq, hs₁] at hs₀
    exact Bool.false_ne_true hs₀.symm
  have hvalNe : s₀.val ≠ s₁.val := fun heq ↦ hne (Subtype.ext heq)
  obtain ⟨i, hi⟩ : ∃ i : Fin dim, s₀.val i ≠ s₁.val i := by
    by_contra hall; push Not at hall; exact hvalNe (funext hall)
  have hconst : CSP.HasPolymorphism neqArity (restrictSem eqSem (Set.range r))
      (fun _ : Fin 1 → Set.range r ↦ s₀.val i) := by
    intro u _ _
    cases u
    rw [CSP.mem_relation_iff]
    simp [neqArity, restrictSem, eqSem, List.ofFn_succ]
  exact hi ((hcore (fun _ ↦ s₀.val i) hconst).1 rfl).symm

-- Positive witness 1: `SelfDualThreeSAT` satisfies the projection-quotient hypothesis `hproj` of
-- `npComplete_of_proj_quotient_on_core` (`r = id`, `dim = 1`, `S = Set.univ`, `h t = (t 0).val`).
private theorem not_hasSchaefer_selfDualThreeSAT :
    ¬ CSP.HasSchaeferPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem := by
  rintro (h | h | h | h | h | h)
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun _ : Fin 4 ↦ false) = true :=
      h ⟨true, true, true⟩ (fun _ ↦ ![false, true, false, false]) (fun _ ↦ by
        dsimp only [CSP.relation, Set.mem_ofPred_eq]; decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun _ : Fin 4 ↦ true) = true :=
      h ⟨true, true, true⟩ (fun _ ↦ ![false, true, false, false]) (fun _ ↦ by
        dsimp only [CSP.relation, Set.mem_ofPred_eq]; decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun i : Fin 4 ↦
          (![false, true, false, false] i) && (![false, false, true, false] i)) = true :=
      h ⟨true, true, true⟩
        (fun j ↦ if j = 0 then ![false, true, false, false] else ![false, false, true, false])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨false, false, false⟩
        (List.ofFn fun i : Fin 4 ↦
          (![false, false, true, true] i) || (![false, true, false, true] i)) = true :=
      h ⟨false, false, false⟩
        (fun j ↦ if j = 0 then ![false, false, true, true] else ![false, true, false, true])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun i : Fin 4 ↦ Cslib.majority 3 fun j : Fin 3 ↦
          match j with
          | ⟨0, _⟩ => ![false, true, false, false] i
          | ⟨1, _⟩ => ![false, false, true, false] i
          | ⟨2, _⟩ => ![false, false, false, true] i) = true :=
      h ⟨true, true, true⟩
        (fun j ↦ match j with
          | ⟨0, _⟩ => ![false, true, false, false]
          | ⟨1, _⟩ => ![false, false, true, false]
          | ⟨2, _⟩ => ![false, false, false, true])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun i : Fin 4 ↦ Cslib.parity 3 fun j : Fin 3 ↦
          match j with
          | ⟨0, _⟩ => ![false, true, true, false] i
          | ⟨1, _⟩ => ![false, true, false, true] i
          | ⟨2, _⟩ => ![false, false, true, true] i) = true :=
      h ⟨true, true, true⟩
        (fun j ↦ match j with
          | ⟨0, _⟩ => ![false, true, true, false]
          | ⟨1, _⟩ => ![false, true, false, true]
          | ⟨2, _⟩ => ![false, false, true, true])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad

private theorem isCore_selfDualThreeSAT_range_id :
    IsCore SelfDualThreeSAT.arity (restrictSem SelfDualThreeSAT.sem (Set.range id)) := by
  intro e he
  let eB : Bool → Bool := fun b ↦ (e ⟨b, ⟨b, rfl⟩⟩).val
  have heB : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem
      (fun x : Fin 1 → Bool ↦ eB (x 0)) := by
    intro s a ha
    have hres := he s (fun j i ↦ ⟨a j i, ⟨a j i, rfl⟩⟩) fun j ↦ by
      rw [CSP.mem_relation_iff]
      simpa [restrictSem, List.map_ofFn, Function.comp_def] using CSP.mem_relation_iff.mp (ha j)
    rw [CSP.mem_relation_iff] at hres ⊢
    simpa [restrictSem, List.map_ofFn, Function.comp_def, eB] using hres
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hxv : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have heq : eB false = eB true := by
      have hval := congrArg Subtype.val hxy
      rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩
      · exact absurd rfl hxv
      · exact hval
      · exact hval.symm
      · exact absurd rfl hxv
    have hconst : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem
        (fun _ : Fin 1 → Bool ↦ eB false) := by
      have hfun : (fun x : Fin 1 → Bool ↦ eB (x 0)) = (fun _ : Fin 1 → Bool ↦ eB false) := by
        funext a; cases a 0
        · rfl
        · exact heq.symm
      rwa [hfun] at heB
    cases hval : eB false
    · exact not_hasSchaefer_selfDualThreeSAT (Or.inl (hval ▸ hconst))
    · exact not_hasSchaefer_selfDualThreeSAT (Or.inr (Or.inl (hval ▸ hconst)))
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

example : NPComplete SelfDualThreeSAT.enc
    (ExactCSPSAT Bool SelfDualThreeSAT.arity SelfDualThreeSAT.sem) := by
  refine npComplete_of_proj_quotient_on_core SelfDualThreeSAT.encSign
    SelfDualThreeSAT.arity SelfDualThreeSAT.sem ?_
  refine ⟨id, fun _ ↦ isPolymorphism_projection (0 : Fin 1) _,
    isCore_selfDualThreeSAT_range_id, 1, Set.univ,
    fun _ _ _ _ _ _ ↦ Set.mem_univ _, fun t ↦ (t.val 0).val,
    fun b ↦ ⟨⟨fun _ ↦ ⟨b, ⟨b, rfl⟩⟩, Set.mem_univ _⟩, rfl⟩, ?_⟩
  intro m hm f hf
  let fB : (Fin m → Bool) → Bool := fun a ↦ (f (fun j ↦ ⟨a j, ⟨a j, rfl⟩⟩)).val
  have hfB : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem fB := by
    intro s a ha
    have hres := hf (Sum.inl s) (fun j i ↦ ⟨a j i, ⟨a j i, rfl⟩⟩) fun j ↦ by
      rw [CSP.mem_relation_iff]
      simpa [arityWithConsts, semWithConsts, restrictSem, List.map_ofFn, Function.comp_def] using
        CSP.mem_relation_iff.mp (ha j)
    rw [CSP.mem_relation_iff] at hres ⊢
    simpa [arityWithConsts, semWithConsts, restrictSem, List.map_ofFn, Function.comp_def, fB]
      using hres
  have hfFalse : fB (fun _ ↦ false) = false := by
    have hres := hf (Sum.inr ⟨false, ⟨false, rfl⟩⟩)
      (fun _ _ ↦ ⟨false, ⟨false, rfl⟩⟩) (fun _ ↦ by
        rw [CSP.mem_relation_iff]
        simp [arityWithConsts, semWithConsts, List.ofFn_succ])
    rw [CSP.mem_relation_iff] at hres
    have hEq : f (fun _ ↦ ⟨false, ⟨false, rfl⟩⟩) = ⟨false, ⟨false, rfl⟩⟩ := by
      simpa [arityWithConsts, semWithConsts, List.ofFn_succ] using hres
    exact congrArg Subtype.val hEq
  obtain ⟨idx, hproj | hneg⟩ :=
    CSP.projection_or_negation_of_not_hasSchaeferPolymorphism
      SelfDualThreeSAT.arity SelfDualThreeSAT.sem not_hasSchaefer_selfDualThreeSAT hm hfB
  · exact ⟨idx, fun xs ↦ by
      have := congrFun hproj (fun j ↦ ((xs j).val 0).val)
      simpa [applySubpow, fB] using this⟩
  · have := congrFun hneg (fun _ : Fin m ↦ false)
    rw [hfFalse] at this
    exact (Bool.false_ne_true this).elim

-- Positive witness 2: `K₃` (`neqArity`, `neqSem` on `Fin 3`) satisfies `hproj` of
-- `npComplete_of_proj_quotient_on_core`: every positive-arity idempotent polymorphism of `≠` on
-- `Fin 3` is a coordinate projection, so any surjective map `Fin 3 → Bool` yields a projection
-- quotient on `K₃`.
private theorem k3_binary_conservative {f : (Fin 2 → Fin 3) → Fin 3}
    (hneq : ∀ a b : Fin 2 → Fin 3, (∀ j, a j ≠ b j) → f a ≠ f b)
    (hidem : ∀ c : Fin 3, f (fun _ ↦ c) = c) (a b : Fin 3) :
    f ![a, b] = a ∨ f ![a, b] = b := by
  by_cases hab : a = b
  · subst hab
    have hv : (![a, a] : Fin 2 → Fin 3) = (fun _ ↦ a) :=
      funext fun j ↦ by fin_cases j <;> rfl
    exact Or.inl (by rw [hv, hidem a])
  · have hc : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by revert hab a b; decide
    obtain ⟨c, hca, hcb⟩ := hc
    have hne : f ![a, b] ≠ c := by
      rw [← hidem c]
      exact hneq ![a, b] (fun _ ↦ c) (fun j ↦ by fin_cases j <;> simp [hca.symm, hcb.symm])
    revert hne hca hcb hab; generalize f ![a, b] = v; revert a b c v; decide

private theorem k3_binary_idem_proj_left {f : (Fin 2 → Fin 3) → Fin 3}
    (hneq : ∀ a b : Fin 2 → Fin 3, (∀ j, a j ≠ b j) → f a ≠ f b)
    (hidem : ∀ c : Fin 3, f (fun _ ↦ c) = c)
    (h01 : f ![0, 1] = 0) :
    ∀ x, f x = x 0 := by
  have hdiag : ∀ c : Fin 3, f ![c, c] = c := fun c ↦ by
    have hv : (![c, c] : Fin 2 → Fin 3) = (fun _ ↦ c) :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [hv, hidem c]
  have hcons := k3_binary_conservative hneq hidem
  have hpair : ∀ a b c d : Fin 3, a ≠ c → b ≠ d → f ![a, b] ≠ f ![c, d] := fun a b c d hac hbd ↦
    hneq ![a, b] ![c, d] (fun j ↦ by fin_cases j <;> simp [hac, hbd])
  have h20 : f ![2, 0] = 2 := (hcons 2 0).resolve_right fun h ↦
    hpair 2 0 0 1 (by decide) (by decide) (h.trans h01.symm)
  have h12 : f ![1, 2] = 1 := (hcons 1 2).resolve_right fun h ↦
    hpair 1 2 2 0 (by decide) (by decide) (h.trans h20.symm)
  have h10 : f ![1, 0] = 1 := (hcons 1 0).resolve_right fun h ↦
    hpair 1 0 0 1 (by decide) (by decide) (h.trans h01.symm)
  have h21 : f ![2, 1] = 2 := (hcons 2 1).resolve_right fun h ↦
    hpair 2 1 1 2 (by decide) (by decide) (h.trans h12.symm)
  have h02 : f ![0, 2] = 0 := (hcons 0 2).resolve_right fun h ↦
    hpair 0 2 2 0 (by decide) (by decide) (h.trans h20.symm)
  intro x
  have hvec : x = ![x 0, x 1] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hvec]
  generalize x 0 = a; generalize x 1 = b
  fin_cases a <;> fin_cases b <;> simpa using (by
    first | exact hdiag _ | assumption : _)

private theorem k3_binary_idem_proj {f : (Fin 2 → Fin 3) → Fin 3}
    (hneq : ∀ a b : Fin 2 → Fin 3, (∀ j, a j ≠ b j) → f a ≠ f b)
    (hidem : ∀ c : Fin 3, f (fun _ ↦ c) = c) :
    (∀ x, f x = x 0) ∨ (∀ x, f x = x 1) := by
  rcases k3_binary_conservative hneq hidem 0 1 with h01 | h01
  · exact Or.inl (k3_binary_idem_proj_left hneq hidem h01)
  · let g : (Fin 2 → Fin 3) → Fin 3 := fun x ↦ f ![x 1, x 0]
    have hgneq : ∀ a b : Fin 2 → Fin 3, (∀ j, a j ≠ b j) → g a ≠ g b := fun a b hab ↦
      hneq ![a 1, a 0] ![b 1, b 0] (fun j ↦ by fin_cases j <;> simp [hab 0, hab 1])
    have hgidem : ∀ c : Fin 3, g (fun _ ↦ c) = c := fun c ↦ by
      have hv : (![c, c] : Fin 2 → Fin 3) = (fun _ ↦ c) :=
        funext fun j ↦ by fin_cases j <;> rfl
      simpa [g, hv] using hidem c
    have hg01 : g ![0, 1] = 0 :=
      (k3_binary_conservative hneq hidem 1 0).resolve_left fun h ↦
        hneq ![1, 0] ![0, 1] (fun j ↦ by fin_cases j <;> decide) (h.trans h01.symm)
    have hg := k3_binary_idem_proj_left hgneq hgidem hg01
    refine Or.inr fun x ↦ ?_
    have hvec : ![x 0, x 1] = x := funext fun j ↦ by fin_cases j <;> rfl
    simpa [g, hvec] using hg ![x 1, x 0]

private theorem k3_ternary_eq_proj_of_dup {f : (Fin 3 → Fin 3) → Fin 3}
    (hneq : ∀ a b : Fin 3 → Fin 3, (∀ j, a j ≠ b j) → f a ≠ f b)
    (idx : Fin 3)
    (h2 : ∀ x : Fin 3 → Fin 3, (x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2) → f x = x idx)
    (x : Fin 3 → Fin 3) : f x = x idx := by
  by_cases hdup : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2
  · exact h2 x hdup
  · push Not at hdup
    have hxInj : Function.Injective x := fun i j hij ↦ by
      by_contra hne
      fin_cases i <;> fin_cases j <;> simp_all
    have hne_other : ∀ j : Fin 3, j ≠ idx → f x ≠ x j := fun j hj ↦ by
      let y : Fin 3 → Fin 3 := fun i ↦ if i = idx then x j else x idx
      have hydup : y 0 = y 1 ∨ y 0 = y 2 ∨ y 1 = y 2 := by fin_cases idx <;> simp [y]
      have hfy : f y = x j := by rw [h2 y hydup]; simp [y]
      rw [← hfy]
      refine hneq x y fun i ↦ ?_
      by_cases hi : i = idx
      · subst hi; simp only [y, ↓reduceIte]; exact hxInj.ne hj.symm
      · simp only [y, hi, ↓reduceIte]; exact hxInj.ne hi
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hxInj (f x)
    by_cases hji : j = idx
    · exact hji ▸ hj.symm
    · exact (hne_other j hji hj.symm).elim

private theorem k3_ternary_idem_proj {f : (Fin 3 → Fin 3) → Fin 3}
    (hneq : ∀ a b : Fin 3 → Fin 3, (∀ j, a j ≠ b j) → f a ≠ f b)
    (hminor : ∀ p q : Fin 3, p ≠ q →
      ∃ k : Fin 3, ∀ x : Fin 3 → Fin 3, x p = x q → f x = x k) :
    ∃ idx : Fin 3, ∀ x, f x = x idx := by
  obtain ⟨k01, hk01⟩ := hminor 0 1 (by decide)
  obtain ⟨k02, hk02⟩ := hminor 0 2 (by decide)
  obtain ⟨k12, hk12⟩ := hminor 1 2 (by decide)
  have h01 : (∀ x : Fin 3 → Fin 3, x 0 = x 1 → f x = x 0) ∨
      (∀ x : Fin 3 → Fin 3, x 0 = x 1 → f x = x 2) := by
    fin_cases k01
    · exact Or.inl hk01
    · exact Or.inl fun x h ↦ (hk01 x h).trans h.symm
    · exact Or.inr hk01
  have h02 : (∀ x : Fin 3 → Fin 3, x 0 = x 2 → f x = x 0) ∨
      (∀ x : Fin 3 → Fin 3, x 0 = x 2 → f x = x 1) := by
    fin_cases k02
    · exact Or.inl hk02
    · exact Or.inr hk02
    · exact Or.inl fun x h ↦ (hk02 x h).trans h.symm
  have h12 : (∀ x : Fin 3 → Fin 3, x 1 = x 2 → f x = x 1) ∨
      (∀ x : Fin 3 → Fin 3, x 1 = x 2 → f x = x 0) := by
    fin_cases k12
    · exact Or.inr hk12
    · exact Or.inl hk12
    · exact Or.inl fun x h ↦ (hk12 x h).trans h.symm
  have hpair3 : ∀ a b c a' b' c' : Fin 3, a ≠ a' → b ≠ b' → c ≠ c' →
      f ![a, b, c] ≠ f ![a', b', c'] := fun a b c a' b' c' ha hb hc ↦
    hneq ![a, b, c] ![a', b', c'] (fun j ↦ by fin_cases j <;> simp [ha, hb, hc])
  rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12
  · rcases h02 with h02 | h02
    · exfalso
      have hn0 := (h12 ![2, 0, 0] rfl) ▸ hpair3 0 1 2 2 0 0 (by decide) (by decide) (by decide)
      have hn1 := (h02 ![1, 2, 1] rfl) ▸ hpair3 0 1 2 1 2 1 (by decide) (by decide) (by decide)
      have hn2 := (h01 ![2, 2, 1] rfl) ▸ hpair3 0 1 2 2 2 1 (by decide) (by decide) (by decide)
      revert hn0 hn1 hn2; generalize f ![0, 1, 2] = v; revert v; decide
    · exact ⟨1, k3_ternary_eq_proj_of_dup hneq 1 fun x hx ↦
        hx.elim (fun h ↦ (h01 x h).trans h) fun h ↦ h.elim (h02 x) (h12 x)⟩
  · rcases h02 with h02 | h02
    · exact ⟨0, k3_ternary_eq_proj_of_dup hneq 0 fun x hx ↦
        hx.elim (h01 x) fun h ↦ h.elim (h02 x) (h12 x)⟩
    · exact absurd ((h02 ![0, 1, 0] rfl).trans (h12 ![1, 2, 2] rfl).symm)
        (hpair3 0 1 0 1 2 2 (by decide) (by decide) (by decide))
  · rcases h02 with h02 | h02
    · exact ⟨2, k3_ternary_eq_proj_of_dup hneq 2 fun x hx ↦
        hx.elim (h01 x) fun h ↦
          h.elim (fun h' ↦ (h02 x h').trans h') (fun h' ↦ (h12 x h').trans h')⟩
    · exact absurd ((h01 ![0, 0, 1] rfl).trans (h02 ![2, 1, 2] rfl).symm)
        (hpair3 0 0 1 2 1 2 (by decide) (by decide) (by decide))
  · exact absurd ((h01 ![0, 0, 1] rfl).trans (h12 ![1, 2, 2] rfl).symm)
      (hpair3 0 0 1 1 2 2 (by decide) (by decide) (by decide))

private theorem k3_ge4_idem_proj {m : ℕ} {f : (Fin (m + 4) → Fin 3) → Fin 3}
    (hminor : ∀ p q : Fin (m + 4), p ≠ q →
      ∃ k : Fin (m + 4), ∀ x : Fin (m + 4) → Fin 3, x p = x q → f x = x k) :
    ∃ idx : Fin (m + 4), ∀ x, f x = x idx := by
  let δ : Fin (m + 4) → Fin (m + 4) → Fin 3 := fun a j ↦ if j = a then 1 else 0
  have hδ_one {p q k : Fin (m + 4)}
      (hk : ∀ x : Fin (m + 4) → Fin 3, x p = x q → f x = x k) (hkp : k ≠ p) (hkq : k ≠ q) :
      f (δ k) = 1 := by
    simpa [δ] using hk (δ k) (by simp [δ, hkp.symm, hkq.symm])
  have hex_idx : ∃ idx : Fin (m + 4), f (δ idx) = 1 := by
    by_contra hall
    push Not at hall
    let i0 : Fin (m + 4) := ⟨0, by omega⟩
    let i1 : Fin (m + 4) := ⟨1, by omega⟩
    let i2 : Fin (m + 4) := ⟨2, by omega⟩
    let i3 : Fin (m + 4) := ⟨3, by omega⟩
    obtain ⟨k01, hk01⟩ := hminor i0 i1 (by simp [i0, i1])
    obtain ⟨k23, hk23⟩ := hminor i2 i3 (by simp [i2, i3])
    have h01_in : k01 = i0 ∨ k01 = i1 := by
      by_contra h; push Not at h; exact hall k01 (hδ_one hk01 h.1 h.2)
    have h23_in : k23 = i2 ∨ k23 = i3 := by
      by_contra h; push Not at h; exact hall k23 (hδ_one hk23 h.1 h.2)
    let y : Fin (m + 4) → Fin 3 := fun j ↦ if j = i0 ∨ j = i1 then 1 else 0
    have hy01 : f y = 1 := by rw [hk01 y (by simp [y])]; rcases h01_in with rfl | rfl <;> simp [y]
    have hy23 : f y = 0 := by
      have hne : i2 ≠ i0 ∧ i2 ≠ i1 ∧ i3 ≠ i0 ∧ i3 ≠ i1 := by simp [i0, i1, i2, i3]
      rw [hk23 y (by simp [y, hne])]
      rcases h23_in with rfl | rfl <;> simp [y, hne]
    exact absurd (hy01.symm.trans hy23) (by decide)
  obtain ⟨idx, hidx⟩ := hex_idx
  have huniq : ∀ a : Fin (m + 4), a ≠ idx → f (δ a) ≠ 1 := fun a ha hfa ↦ by
    have hcard : 1 < (((Finset.univ : Finset (Fin (m + 4))).erase a).erase idx).card := by
      have h1 : ((Finset.univ : Finset (Fin (m + 4))).erase a).card = m + 3 := by simp
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ _⟩), h1]
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp hq
    obtain ⟨k, hk⟩ := hminor p q hpq
    have h1 := hidx ▸ hk (δ idx) (by simp [δ, hp.1, hq.1])
    have h2 := hfa ▸ hk (δ a) (by simp [δ, hp.2, hq.2])
    by_cases hki : k = idx
    · subst hki; simp [δ, ha.symm] at h2
    · simp [δ, hki] at h1
  refine ⟨idx, fun x ↦ ?_⟩
  obtain ⟨p, q, hpq, hxpq⟩ := Fintype.exists_ne_map_eq_of_card_lt x
    (by simp : Fintype.card (Fin 3) < Fintype.card (Fin (m + 4)))
  obtain ⟨k, hk⟩ := hminor p q hpq
  have hfx := hk x hxpq
  by_cases hidx_in : idx = p ∨ idx = q
  · have hk_in : k = p ∨ k = q := by
      by_contra h; push Not at h
      exact huniq k (by rintro rfl; exact hidx_in.elim h.1 h.2) (hδ_one hk h.1 h.2)
    rw [hfx]
    rcases hidx_in with rfl | rfl <;> rcases hk_in with rfl | rfl <;>
      first | rfl | exact hxpq | exact hxpq.symm
  · push Not at hidx_in
    have h1 := hidx ▸ hk (δ idx) (by simp [δ, Ne.symm hidx_in.1, Ne.symm hidx_in.2])
    have hki : k = idx := by by_contra hne; simp [δ, hne] at h1
    rwa [hki] at hfx

private theorem k3_idem_is_proj : ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → Fin 3) → Fin 3),
    (∀ a b : Fin m → Fin 3, (∀ j, a j ≠ b j) → f a ≠ f b) →
    (∀ c : Fin 3, f (fun _ ↦ c) = c) →
    ∃ idx : Fin m, ∀ x, f x = x idx := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hneq hidem
    match m with
    | 0 => omega
    | 1 =>
      refine ⟨0, fun x ↦ ?_⟩
      have hx : x = fun _ ↦ x 0 := funext fun j ↦ by rw [Subsingleton.elim j 0]
      rw [hx, hidem]
    | 2 =>
      rcases k3_binary_idem_proj hneq hidem with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    | m' + 3 =>
      have hminor : ∀ (p q : Fin (m' + 3)), p ≠ q →
          ∃ k : Fin (m' + 3), ∀ x : Fin (m' + 3) → Fin 3, x p = x q → f x = x k := by
        intro p q hpq
        obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hpq
        let g : (Fin (m' + 2) → Fin 3) → Fin 3 := fun u ↦ f (q.insertNth (u p') u)
        have hgNeq : ∀ a b : Fin (m' + 2) → Fin 3, (∀ j, a j ≠ b j) → g a ≠ g b := fun a b hab ↦
          hneq _ _ fun j ↦ q.succAboveCases (by simpa using hab p') (fun i ↦ by simpa using hab i) j
        have hgIdem : ∀ c : Fin 3, g (fun _ ↦ c) = c := fun c ↦ by
          have heq : q.insertNth c (fun _ : Fin (m' + 2) ↦ c) = fun _ ↦ c := funext fun j ↦
            q.succAboveCases (by simp) (fun i ↦ by simp) j
          simpa [g, heq] using hidem c
        obtain ⟨k', hk'⟩ := ih (m' + 2) (by omega) (by omega) g hgNeq hgIdem
        refine ⟨q.succAbove k', fun x hxpq ↦ ?_⟩
        have hrec : q.insertNth (q.removeNth x p') (q.removeNth x) = x := by
          have : q.removeNth x p' = x q := by simpa [Fin.removeNth, hp'] using hxpq
          rw [this, Fin.insertNth_self_removeNth]
        calc f x = g (q.removeNth x) := by dsimp only [g]; rw [hrec]
          _ = q.removeNth x k' := hk' (q.removeNth x)
          _ = x (q.succAbove k') := rfl
      cases m' with
      | zero => exact k3_ternary_idem_proj hneq hminor
      | succ m'' => exact k3_ge4_idem_proj hminor

example (encUnit : Unit ↪ List Bool) :
    NPComplete (encCSP encUnit encNat) (ExactCSPSAT (Fin 3) neqArity neqSem) := by
  refine npComplete_of_proj_quotient_on_core encUnit neqArity neqSem ?_
  refine ⟨id, fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, ?_, 1, Set.univ,
    fun _ _ _ _ _ _ ↦ Set.mem_univ _, fun t ↦ decide ((t.val 0).val = (0 : Fin 3)), ?_, ?_⟩
  · intro e he
    have hinj : Function.Injective e := by
      intro x y hxy
      have hsub := (isCore_neq (fun a ↦ (e ⟨a, ⟨a, rfl⟩⟩).val) fun r a ha ↦ by
        have hres := he r (fun j i ↦ ⟨a j i, ⟨a j i, rfl⟩⟩) fun j ↦ by
          rw [CSP.mem_relation_iff]
          simpa [restrictSem, List.map_ofFn, Function.comp_def] using CSP.mem_relation_iff.mp (ha j)
        rw [CSP.mem_relation_iff] at hres ⊢
        simpa [restrictSem, List.map_ofFn, Function.comp_def] using hres).1
      exact Subtype.ext (hsub (congrArg Subtype.val hxy))
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  · intro b
    cases b
    · exact ⟨⟨fun _ ↦ ⟨1, ⟨1, rfl⟩⟩, Set.mem_univ _⟩, by decide⟩
    · exact ⟨⟨fun _ ↦ ⟨0, ⟨0, rfl⟩⟩, Set.mem_univ _⟩, by decide⟩
  · intro m hm f hf
    let f3 : (Fin m → Fin 3) → Fin 3 := fun a ↦ (f (fun j ↦ ⟨a j, ⟨a j, rfl⟩⟩)).val
    have hneq : ∀ a b : Fin m → Fin 3, (∀ j, a j ≠ b j) → f3 a ≠ f3 b := by
      intro a b hab
      have hres := hf (Sum.inl ()) (fun j i ↦ if i.val = 0 then ⟨a j, ⟨a j, rfl⟩⟩
        else ⟨b j, ⟨b j, rfl⟩⟩) fun j ↦ by
        rw [CSP.mem_relation_iff]
        simp [arityWithConsts, semWithConsts, restrictSem, neqArity, neqSem, List.ofFn_succ, hab j]
      rw [CSP.mem_relation_iff] at hres
      simpa [arityWithConsts, semWithConsts, restrictSem, neqArity, neqSem, List.ofFn_succ,
        Subtype.ext_iff, f3] using hres
    have hidem : ∀ c : Fin 3, f3 (fun _ ↦ c) = c := by
      intro c
      have hres := hf (Sum.inr ⟨c, ⟨c, rfl⟩⟩) (fun _ _ ↦ ⟨c, ⟨c, rfl⟩⟩) fun _ ↦ by
        rw [CSP.mem_relation_iff]
        simp [arityWithConsts, semWithConsts, List.ofFn_succ]
      rw [CSP.mem_relation_iff] at hres
      have hEq : f (fun _ ↦ ⟨c, ⟨c, rfl⟩⟩) = ⟨c, ⟨c, rfl⟩⟩ := by
        simpa [arityWithConsts, semWithConsts, List.ofFn_succ] using hres
      exact congrArg Subtype.val hEq
    obtain ⟨idx, hidx⟩ := k3_idem_is_proj m hm f3 hneq hidem
    exact ⟨idx, fun xs ↦ by
      have hval := hidx (fun j ↦ ((xs j).val 0).val)
      have hval' : (f (fun j ↦ (xs j).val 0)).val = ((xs idx).val 0).val := by
        simpa [f3] using hval
      simp only [applySubpow, hval']⟩

end CslibFrontierTests.FiniteDomainCSP
end Section_FiniteDomainCSP
