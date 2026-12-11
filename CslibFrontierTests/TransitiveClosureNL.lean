/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure.Converse
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Tactic.LogSpace

/-! Concrete `FO(TC) = NL` clients: reachability, non-reachability, positive-closure normalization,
halted-register step-formula boundaries, and direct `reflTransGen_mem_NL` boundary checks. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TransitiveClosureNL

open FirstOrder Language Turing Cslib.Turing Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Cslib.Complexity Cslib.Complexity.ConfigurationGraph Turing.MultiTapeNTM.ConfigurationGraph

private inductive Rel : ℕ → Type
  | edge : Rel 2

private abbrev G : Language where
  Functions _ := Empty
  Relations := Rel

private instance : G.IsRelational := fun _ => inferInstance

private def vocabulary : Vocabulary G where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, Rel.edge⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by rintro ⟨_, r⟩; cases r; rfl }

private def edgeBody : Operator.Formula (language G) TC.shape [] (Empty ⊕ Fin (2 * 1)) :=
  .ofFO (Relations.formula₂ ((LHom.sumInl : G →ᴸ language G).onRelation Rel.edge)
    (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))

private def reach : Operator.Formula (language G) TC.shape [] Empty :=
  TC.tc edgeBody (TC.pair ![zero G] ![max G])

private def Reach : Ordered.Query G :=
  {M | Relation.ReflTransGen (fun x y : Fin M.size => Structure.RelMap (L := G) Rel.edge ![x, y])
    ((zero G).realize (Empty.elim : Empty → Fin M.size))
    ((max G).realize (Empty.elim : Empty → Fin M.size))}

private theorem realize_reach (M : Ordered.Structure G) :
    M ∈ Reach ↔ reach.Realize (M := M) TC.interpretation ScopedEnv.empty Empty.elim := by
  have hedge : ∀ us vs : Fin 1 → Fin M.size,
      edgeBody.Realize TC.interpretation ScopedEnv.empty (Sum.elim Empty.elim (TC.pair us vs)) ↔
        Structure.RelMap (L := G) Rel.edge ![us 0, vs 0] := by
    intro us vs
    simp only [edgeBody, Operator.Formula.realize_ofFO, Formula.realize_rel₂, LHom.map_onRelation]
    rfl
  rw [reach, TC.realize_tc_pair]
  simp only [Reach, Set.mem_ofPred_eq, Matrix.cons_val_fin_one]
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (fun x : Fin M.size => fun _ : Fin 1 => x)
      (fun a b hab => (hedge _ _).mpr hab) _ _ h
  · intro h
    exact Relation.ReflTransGen.lift (fun us : Fin 1 → Fin M.size => us 0)
      (fun us vs huv => (hedge us vs).mp huv) _ _ h

private theorem realize_nonReach (M : Ordered.Structure G) :
    M ∈ Reachᶜ ↔
      reach.neg.Realize (M := M) TC.interpretation ScopedEnv.empty Empty.elim := by
  rw [Operator.Formula.realize_neg, ← realize_reach]; rfl

example : Reach.encodedLanguage vocabulary ∈ NL encStructure ∧
    Reachᶜ.encodedLanguage vocabulary ∈ NL encStructure ∧
    PosTCDefinable Reachᶜ ∧
    ¬ TC.Positive reach.neg true ∧ TC.Positive reach.neg.neg true ∧ TC.width reach = 1 :=
  ⟨PosTCDefinable.encodedLanguage_mem_NL ⟨reach, ⟨rfl, trivial⟩, realize_reach⟩ vocabulary,
    TCDefinable.encodedLanguage_mem_NL ⟨reach.neg, realize_nonReach⟩ vocabulary,
    (tcDefinable_iff_posTCDefinable vocabulary Reachᶜ).mp ⟨reach.neg, realize_nonReach⟩,
    fun h => Bool.false_ne_true h.1, ⟨rfl, trivial⟩, rfl⟩

example {k : ℕ} {State : Type} [Fintype State]
    {L : Language} {N : ℕ} [Fact (2 ≤ N)] [L.Structure (Fin N)]
    {inputFormula : Option Bool → (language L).Formula (Fin 1)}
    {lengthFormula : (language L).Formula (Fin 1)} {w : List Bool}
    (hinput : ∀ s (a : Fin N), (inputFormula s).Realize ![a] ↔ inputAt w a.val = s)
    (hlen : ∀ a : Fin N, lengthFormula.Realize ![a] ↔ w.length = a.val) (hn : w.length < N)
    (ntm : MultiTapeNTM k Bool State) (x y : Register k → Fin N)
    (hx : (x .control).val = stateCode (none : Option State)) (hxy : x ≠ y) :
    (stepFormula L inputFormula lengthFormula ntm (fun i => .var (Sum.inl i))
        (fun i => .var (Sum.inr i))).Realize (Sum.elim x x) ∧
    ¬ (stepFormula L inputFormula lengthFormula ntm (fun i => .var (Sum.inl i))
        (fun i => .var (Sum.inr i))).Realize (Sum.elim x y) := by
  refine ⟨(realize_stepFormula hinput hlen hn ntm _ _ _).mpr (.inl ⟨hx, rfl⟩), ?_⟩
  rw [realize_stepFormula hinput hlen hn]
  rintro (⟨_, h⟩ | ⟨q, _, _, _, _, hc, _⟩)
  · exact hxy (funext fun i => Fin.ext (congrFun h i).symm)
  · exact Option.some_ne_none q (stateCode_injective (hc.symm.trans hx))

/-! ### Direct `reflTransGen_mem_NL` boundary and client checks -/

/-- `reflTransGen_mem_NL` directly closes `NL` under polynomial-domain reachability; checking the
successor-step relation on `{0, …, n - 1}` yields `0`-to-`n - 1` reachability in `NL`. -/
example :
    {n : ℕ | 0 < n ∧ n - 1 < n ∧
      Relation.ReflTransGen
        (fun u v => u < n ∧ v < n ∧ (n, u, v) ∈ {p : ℕ × ℕ × ℕ | p.2.1 + 1 = p.2.2})
        0 (n - 1)} ∈ NL Turing.MultiTapeTM.encUnary :=
  reflTransGen_mem_NL .id (.const 0) (by logspace)
    (L_subset_NL ⟨fun p => decide (p.2.1 + 1 = p.2.2), by logspace, fun _ => by simp⟩)

/-- Boundary checks on `reflTransGen_mem_NL`'s target predicate: empty domain `n = 0` fails,
singleton `n = 1` holds by reflexivity (`s = t = 0`), and `n = 3` holds via `0 → 1 → 2`. -/
example :
    0 ∉ {n : ℕ | 0 < n ∧ n - 1 < n ∧
      Relation.ReflTransGen
        (fun u v => u < n ∧ v < n ∧ (n, u, v) ∈ {p : ℕ × ℕ × ℕ | p.2.1 + 1 = p.2.2})
        0 (n - 1)} ∧
    1 ∈ {n : ℕ | 0 < n ∧ n - 1 < n ∧
      Relation.ReflTransGen
        (fun u v => u < n ∧ v < n ∧ (n, u, v) ∈ {p : ℕ × ℕ × ℕ | p.2.1 + 1 = p.2.2})
        0 (n - 1)} ∧
    3 ∈ {n : ℕ | 0 < n ∧ n - 1 < n ∧
      Relation.ReflTransGen
        (fun u v => u < n ∧ v < n ∧ (n, u, v) ∈ {p : ℕ × ℕ × ℕ | p.2.1 + 1 = p.2.2})
        0 (n - 1)} :=
  ⟨fun h => Nat.not_lt_zero 0 h.1, ⟨Nat.zero_lt_one, Nat.zero_lt_one, .refl⟩,
    ⟨by decide, by decide,
      (Relation.ReflTransGen.single ⟨by decide, by decide, rfl⟩).tail
        ⟨by decide, by decide, rfl⟩⟩⟩

end CslibFrontierTests.TransitiveClosureNL
