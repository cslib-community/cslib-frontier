/-
Copyright (c) 2026 Erik Demaine, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnAffineInput
import Mathlib.Data.Fin.VecNotation

/-! Checked clients for local CNF clauses on the wrapped de Bruijn graph.

The encoded callback is read through the public interface, without `import all`. -/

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

/-- A two-bit anchor on a graph with two layers. Width `1` is not the self-loop case. -/
def wideAnchor : WrappedDeBruijnVertex 1 1 :=
  (fun j => if j.val = 0 then 0 else 1, 0)

/-- Every local slot of `wideAnchor` requires color index `1`. -/
def wideClause : WrappedDeBruijnClause 1 1 :=
  ⟨wideAnchor, fun _ => true⟩

/-- Matching-width encoded form of `oneClause`: length `0 + 1`, layer `0`, polarity all true. -/
def encodedOne : WrappedDeBruijnEncodedClause :=
  { anchorWord := [false], anchorLayer := 0, polarity := fun _ => true }

-- `wrappedDeBruijnEncodedClauseOf` is the public bridge, and the anchor word has length `k + 1`.
example : wrappedDeBruijnEncodedClauseOf oneClause = encodedOne := rfl

example : (wrappedDeBruijnEncodedClauseOf oneClause).anchorWord.length = 0 + 1 :=
  length_wrappedDeBruijnEncodedClauseOf oneClause

example : wrappedDeBruijnEncodedClauseOf wideClause =
    { anchorWord := [false, true], anchorLayer := 0, polarity := fun _ => true } := rfl

example : (wrappedDeBruijnEncodedClauseOf wideClause).anchorWord.length = 1 + 1 :=
  length_wrappedDeBruijnEncodedClauseOf wideClause

-- Matching width `0 + 1`. Colors `![0, 0, 0]` miss every true polarity, so the clause rejects.
-- Color index `1` in slot `0` meets that polarity, so the same clause accepts.
example : wrappedDeBruijnEncodedCNFAccepts [encodedOne] 0 0 0 [false] ![0, 0, 0] = false := by
  decide

example : wrappedDeBruijnEncodedCNFAccepts [encodedOne] 0 0 0 [false] ![1, 0, 0] = true := by
  decide

-- The same rejecting payload and colors, with a clause outside the length guard. A shorter
-- word and a longer word are skipped, so the callback accepts.
example : wrappedDeBruijnEncodedCNFAccepts
    [{ anchorWord := [], anchorLayer := 0, polarity := fun _ => true }]
    0 0 0 [false] ![0, 0, 0] = true := by
  decide

example : wrappedDeBruijnEncodedCNFAccepts
    [{ anchorWord := [false, false], anchorLayer := 0, polarity := fun _ => true }]
    0 0 0 [false] ![0, 0, 0] = true := by
  decide

-- `depth + 1` is not a layer of the graph. An anchor at that layer is not this vertex, and a
-- query at that layer is outside the callback's guard. Both accept on the rejecting input.
example : wrappedDeBruijnEncodedCNFAccepts
    [{ anchorWord := [false], anchorLayer := 0 + 1, polarity := fun _ => true }]
    0 0 0 [false] ![0, 0, 0] = true := by
  decide

example : wrappedDeBruijnEncodedCNFAccepts [encodedOne] 0 0 (0 + 1) [false] ![0, 0, 0] = true := by
  decide

-- The encoded callback agrees with the typed one on clauses from the bridge, including a
-- width and layer bound that are not the self-loop.
example : wrappedDeBruijnEncodedCNFAccepts [wrappedDeBruijnEncodedClauseOf oneClause] 0 0 0
      [false] ![0, 0, 0] =
    wrappedDeBruijnCNFAccepts [oneClause] 0 [false] ![0, 0, 0] :=
  wrappedDeBruijnEncodedCNFAccepts_ofClause [oneClause] 0 [false] ![0, 0, 0]

example : wrappedDeBruijnEncodedCNFAccepts [wrappedDeBruijnEncodedClauseOf wideClause] 1 1 0
      [false, true] ![0, 0, 0] =
    wrappedDeBruijnCNFAccepts [wideClause] 0 [false, true] ![0, 0, 0] :=
  wrappedDeBruijnEncodedCNFAccepts_ofClause [wideClause] 0 [false, true] ![0, 0, 0]

example : wrappedDeBruijnEncodedCNFAccepts [wrappedDeBruijnEncodedClauseOf wideClause] 1 1 0
    [false, true] ![0, 0, 0] = false := by
  decide

example : wrappedDeBruijnEncodedCNFAccepts [wrappedDeBruijnEncodedClauseOf wideClause] 1 1 0
    [false, true] ![1, 0, 0] = true := by
  decide

end CslibFrontierTests.PCPWrappedDeBruijnCNF
