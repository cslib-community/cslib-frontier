/-
Copyright (c) 2026 Erik Demaine, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnCNF
import Mathlib.Data.Fin.VecNotation

/-! Checked clients for local CNF clauses on the wrapped de Bruijn graph. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnCNF

open Cslib.PCP

/-- A one-bit word on the single layer. The zero successor is the vertex itself. -/
def loopAnchor : WrappedDeBruijnVertex 0 0 := (fun _ => 0, 0)

/-- `false` and `true` are required of the same self-loop vertex. -/
def loopClause : WrappedDeBruijnClause 0 0 :=
  ⟨loopAnchor, ![false, true, false]⟩

/-- A coloring of the two one-bit vertices, named by the color of word `0` and of word `1`. -/
def paint (b0 b1 : Bool) : WrappedDeBruijnVertex 0 0 → Bool :=
  fun v => if v.1 0 = 0 then b0 else b1

/-- All eight polarity patterns on the self-loop anchor. -/
def allPolarities : List (WrappedDeBruijnClause 0 0) :=
  List.ofFn fun p : Fin 8 =>
    (⟨loopAnchor, fun i => (p.val / 2 ^ i.val) % 2 = 1⟩ : WrappedDeBruijnClause 0 0)

/-- The anchor must be colored `true` in at least one local slot. -/
def oneClause : WrappedDeBruijnClause 0 0 := ⟨loopAnchor, fun _ => true⟩

-- The self-loop clause holds for every coloring: slots 0 and 1 read the same vertex.
example : ∀ b0 b1 : Bool, ∀ v,
    (wrappedDeBruijnCNFInstance [loopClause]).Valid (paint b0 b1) v := by
  intro b0 b1
  refine (eval_wrappedDeBruijnCNFOfClauses_iff [loopClause] (paint b0 b1)).2 ?_
  cases b0 <;> cases b1 <;> decide

example : ∀ b0 b1 : Bool,
    (wrappedDeBruijnCNFOfClauses [loopClause]).eval (paint b0 b1) = true := by
  decide

-- Each of the four colorings misses one polarity pattern on the self-loop anchor.
example : ∀ b0 b1 : Bool,
    ¬ ∀ v, (wrappedDeBruijnCNFInstance allPolarities).Valid (paint b0 b1) v := by
  intro b0 b1 h
  have htrue :=
    (eval_wrappedDeBruijnCNFOfClauses_iff allPolarities (paint b0 b1)).1 h
  cases b0 <;> cases b1
  · exact Bool.noConfusion (htrue.symm.trans
      (by decide : (wrappedDeBruijnCNFOfClauses allPolarities).eval (paint false false) = false))
  · exact Bool.noConfusion (htrue.symm.trans
      (by decide : (wrappedDeBruijnCNFOfClauses allPolarities).eval (paint false true) = false))
  · exact Bool.noConfusion (htrue.symm.trans
      (by decide : (wrappedDeBruijnCNFOfClauses allPolarities).eval (paint true false) = false))
  · exact Bool.noConfusion (htrue.symm.trans
      (by decide : (wrappedDeBruijnCNFOfClauses allPolarities).eval (paint true true) = false))

example : ∀ b0 b1 : Bool,
    (wrappedDeBruijnCNFOfClauses allPolarities).eval (paint b0 b1) = false := by
  decide

-- Index `1` satisfies the all-true clause. Index `0`, and every index other than `1`, does not.
example : wrappedDeBruijnCNFAccepts [oneClause] 0 [false] ![1, 0, 0] = true := by
  decide

example : wrappedDeBruijnCNFAccepts [oneClause] 0 [false] ![0, 0, 0] = false := by
  decide

example : wrappedDeBruijnCNFAccepts [oneClause] 0 [false] ![2, 2, 2] = false := by
  decide

-- A layer outside the single clock layer is not a vertex, so the callback accepts.
example : wrappedDeBruijnCNFAccepts [oneClause] 1 [false] ![0, 0, 0] = true := by
  decide

-- The other one-bit word is not the anchor, so the clause is not read there.
example : wrappedDeBruijnCNFAccepts [oneClause] 0 [true] ![0, 0, 0] = true := by
  decide

-- The self-loop tautology still holds when a color index is out of the alphabet.
example : wrappedDeBruijnCNFAccepts [loopClause] 0 [false] ![2, 0, 5] = true := by
  decide

-- No clause is imposed, so every callback answer and every CNF assignment accepts.
example : wrappedDeBruijnCNFAccepts ([] : List (WrappedDeBruijnClause 0 0)) 0 [] ![9, 9, 9] =
    true := by
  decide

example : (wrappedDeBruijnCNFOfClauses ([] : List (WrappedDeBruijnClause 0 0))).eval
    (fun _ => false) = true := by
  decide

end CslibFrontierTests.PCPWrappedDeBruijnCNF
