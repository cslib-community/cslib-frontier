/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification.TermEncoding
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Problems.HornSAT
import CslibFrontier.Computability.Complexity.Problems.Unification.ValidEquivalence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Polynomial-time decision of finite unifiability

A Horn formula tests for a valid equivalence on the subterms of the two
inputs. Atoms are indexed by terms, so repeated variables denote the same node.
Two predicates on pairs of subterms record equality and strict descent.
Forward chaining propagates equality to corresponding arguments and descent
across equalities. Distinct rigid heads in a class or a strict descent back
to the same node make the formula unsatisfiable.

## Main results

* `solve_eq_true_iff` proves the Boolean decider `solve` correct.
* `computableInPolyTime_solve` and `mem_P` give a polynomial time bound in the
  binary input length, assuming polynomial-time computation of `symbolTag`
  from a numbered symbol.
-/

public section

open Cslib.TermRewriting Cslib.Logic.PL FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity.Unification

/-- A fact about two nodes of the subterm graph. -/
private structure Atom (T : Type) where
  /-- True for strict descent, false for identification. -/
  strict : Bool
  /-- The first node, a predecessor in a descent. -/
  lhs : T
  /-- The second node, a successor in a descent. -/
  rhs : T
  deriving DecidableEq

private def same {T : Type} (x y : T) : Atom T := ⟨false, x, y⟩

private def below {T : Type} (x y : T) : Atom T := ⟨true, x, y⟩

variable {L : Language.{0, _}} {α : Type} (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ)

private def compatible (x y : L.Term α) : Bool :=
  isVar x || isVar y || decide (code (root x) = code (root y))

-- Symmetry, exclusion of rigid clashes, and equality of corresponding children.
private def pairClauses (x y : L.Term α) : CNF (Atom (L.Term α)) :=
  Clause.imp [same x y] (same y x) ::
    (if compatible code x y then [] else [ [(same x y, false)] ]) ++
    ((children x).zip (children y)).map fun p => Clause.imp [same x y] (same p.1 p.2)

-- Transitivity of each relation and transport of descent across equality.
private def tripleClauses (x y z : L.Term α) : CNF (Atom (L.Term α)) :=
  [Clause.imp [same x y, same y z] (same x z),
   Clause.imp [below x y, below y z] (below x z),
   Clause.imp [below x y, same y z] (below x z)]

private def clauses (p : UnificationInstance L α) (nodes : List (L.Term α)) :
    CNF (Atom (L.Term α)) :=
  [(same p.lhs p.rhs, true)] :: nodes.flatMap fun x =>
    [ [(same x x, true)], [(below x x, false)] ] ++
    (children x).map (fun y => [(below y x, true)]) ++
    nodes.flatMap fun y => pairClauses code x y ++ nodes.flatMap fun z => tripleClauses x y z

private theorem pairClauses_eval (x y : L.Term α) (a : Atom (L.Term α) → Bool) :
    (pairClauses code x y).eval a = true ↔
    (a (same x y) → a (same y x)) ∧
    (a (same x y) → isVar x ∨ isVar y ∨ root x = root y) ∧
    (∀ p ∈ (children x).zip (children y), a (same x y) → a (same p.1 p.2)) := by
  have hc : compatible code x y = true ↔ isVar x ∨ isVar y ∨ root x = root y := by
    simp [compatible, or_assoc]
  rw [← hc]
  cases h : compatible code x y <;>
    simp [pairClauses, h, CNF.eval_map_eq_true_iff]

private theorem clauses_eval (p : UnificationInstance L α) (nodes : List (L.Term α))
    (a : Atom (L.Term α) → Bool) :
    (clauses code p nodes).eval a = true ↔ a (same p.lhs p.rhs) ∧
    ValidEquivalence nodes (fun x y => a (same x y)) (fun x y => a (below x y)) := by
  simp only [clauses, CNF.eval_cons, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    CNF.eval_append, Bool.and_eq_true, pairClauses_eval, tripleClauses, Clause.eval_imp,
    CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, and_imp,
    forall_and, and_assoc, ← Bool.not_eq_true]
  -- The remaining conjuncts are the fields of ValidEquivalence in clause order.
  grind only [ValidEquivalence]

private theorem clauses_isHorn (p : UnificationInstance L α) (nodes : List (L.Term α)) :
    (clauses code p nodes).IsHorn := by
  simp [CNF.IsHorn, clauses, pairClauses, tripleClauses, Clause.imp, Clause.impLits,
    Clause.IsHorn, Std.Sat.Literal.negate, or_imp, forall_and]

variable {T : Type} in
private enc_structure encAtom (enc : T ↪ List Bool) : Atom T where
  strict : encBool, lhs : enc, rhs : enc

/-- Decide unifiability by Horn forward chaining without constructing a substitution.

`#eval` can be very slow even on small inputs. The Horn solver repeatedly scans clauses
generated for every ordered triple of subterm occurrences. For concrete examples, use
`(Cslib.TermRewriting.unify p.lhs p.rhs).isSome`.

This construction reuses the polynomial-time bound for `HornSAT.solve` directly, avoiding
separate correctness and cost proofs for deduplicating subterms or renumbering atoms. -/
def solve (p : UnificationInstance L α) : Bool :=
  letI := (encTerm code).injective.decidableEq
  HornSAT.solve (clauses code p (nodes p))

/-- The Horn decider accepts exactly the equations admitting a finite unifier. -/
theorem solve_eq_true_iff (p : UnificationInstance L α) :
    solve code p = true ↔ p ∈ Unifiable L α := by
  let _ := (encTerm code).injective.decidableEq
  classical
  obtain ⟨hl, hr, closed⟩ := nodes_spec p
  rw [solve, HornSAT.solve_eq_true_iff, and_iff_right (clauses_isHorn code p _),
    mem_unifiable_iff_validEquivalence p _ hl hr closed]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨he, h⟩ := (clauses_eval code p _ a).mp ha
    exact ⟨_, _, h, he⟩
  · rintro ⟨e, r, h, he⟩
    let a (v : Atom (L.Term α)) := if v.strict then decide (r v.lhs v.rhs)
      else decide (e v.lhs v.rhs)
    refine ⟨a, (clauses_eval code p _ a).mpr ?_⟩
    simpa [a, same, below] using And.intro he h

variable {code} (htag : ComputableInPolyTime symbolTag (encSymbol code) encNat)
include htag

/-- Polynomial time for the Boolean decider, given polynomial-time access
to the variable tag and binary function arity. -/
@[fun_prop]
theorem computableInPolyTime_solve :
    ComputableInPolyTime (solve code) (encUnificationInstance L α code) encBool := by
  let _ := (encTerm code).injective.decidableEq
  -- The Horn certificates hold for any encoding of the atoms.
  refine (HornSAT.computableInPolyTime_solve (enc := encAtom (encTerm code))).comp
    (g := fun p => clauses code p (nodes p)) ?_
  have hc : ComputableInPolyTime code (encSymbol code) encNat := .of_eq fun _ => rfl
  fun_prop [clauses, pairClauses, tripleClauses, compatible, same, below]

/-- Finite unifiability is in P for any symbol numbering from which a machine
can distinguish variables and read binary arities in polynomial time. -/
theorem mem_P : Unifiable L α ∈ P (encUnificationInstance L α code) :=
  ⟨solve code, computableInPolyTime_solve htag, fun p => (solve_eq_true_iff code p).symm⟩

end Cslib.Complexity.Unification
