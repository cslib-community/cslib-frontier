/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Metadata.Correctness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time word-network metadata scans

The alphabet and each local tag are fixed. Natural positions are scanned by unary ranges;
branch incidence is an explicit filter, and bounded cell templates are emitted by the standard
block-list program.

## Main results

* `HWord.Metadata.computableInPolyTime_blocks`: actual graph metadata at a given word length.
-/

public section

namespace Cslib.Complexity.NCL.HWord.Metadata

open SelectorNetwork.AndOr _root_.Turing.MultiTapeTM

@[local fun_prop]
private theorem computableInPolyTime_branches (q : ℕ) :
    ComputableInPolyTime (branches q) encUnary (encList (encBranch q)) := by
  unfold branches
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range
    (ComputableInPolyTime.flatMapConst _ fun _ _ => by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_endpointRow (q : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Branch q => endpointRow p.1 p.2)
      (encProd encUnary (encBranch q)) encUnary := by
  fun_prop [endpointRow]

@[local fun_prop]
private theorem computableInPolyTime_branchName (q : ℕ) :
    ComputableInPolyTime (branchName (q := q)) (encBranch q) encUnary := by
  have : ComputableInPolyTime (fun b : Branch q =>
      (PortGraph.tagEquiv q (.inr (.inr (b.first, b.second)))).val) (encBranch q) encUnary :=
    (ComputableInPolyTime.of_finite
      (fun p : Fin q × Fin q => (PortGraph.tagEquiv q (.inr (.inr p))).val)).comp
      (g := fun b : Branch q => (b.first, b.second)) (by fun_prop)
  fun_prop [branchName, name]

@[local fun_prop]
private theorem computableInPolyTime_incident (q : ℕ) (a : Fin q) :
    ComputableInPolyTime (fun p : ℕ × ℕ => incident p.1 p.2 a)
      (encProd encUnary encUnary) (encList (encBranch q)) := by
  polytime [incident, endpointSymbol]

variable {q : ℕ} (H : Digraph (Fin q)) [DecidableRel H.Adj] (hq : 0 < q)

private theorem computableInPolyTime_boundaryNames (tag : Tag q) :
    ComputableInPolyTime (fun p : ℕ × ℕ => boundaryNames hq p.1 p.2 tag)
      (encProd encUnary encUnary) (encList encUnary) := by
  rcases tag with _ | (a | ⟨a, b⟩)
  · have := ComputableInPolyTime.mapConst
      ((List.finRange q).filter fun a => decide (a.val ≠ 0))
      (fun a _ => show ComputableInPolyTime (fun p : ℕ × ℕ => selector p.2 a)
        (encProd encUnary encUnary) encUnary by fun_prop [selector, name])
    fun_prop [boundaryNames, selector, name]
  · polytime [boundaryNames, selector, name]
  · fun_prop [boundaryNames]

private theorem computableInPolyTime_shape (tag : Tag q) :
    ComputableInPolyTime (fun p : ℕ × ℕ => shape H hq p.1 p.2 tag)
      (encProd encUnary encUnary) (Cell.encBounded (3 * q)) := by
  rcases tag with _ | (a | ⟨a, b⟩)
  · exact .const _
  · exact ((ComputableInPolyTime.sumInr encUnary (encSum encUnary encBool)).comp
      ((ComputableInPolyTime.sumInl encUnary encBool).comp (g := fun p : ℕ × ℕ =>
        min (incident p.1 p.2 a).length (3 * q)) (by fun_prop))).of_enc_eq fun _ => rfl
  · exact ((ComputableInPolyTime.sumInr encUnary (encSum encUnary encBool)).comp
      ((ComputableInPolyTime.sumInr encUnary encBool).comp (g := fun p : ℕ × ℕ =>
        decide (p.2 + 1 < p.1 ∧ ¬H.Adj a b)) (by fun_prop))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_block (tag : Tag q) :
    ComputableInPolyTime (fun p : ℕ × ℕ => block H hq p.1 p.2 tag)
      (encProd encUnary encUnary) (Program.encBlock (3 * q)) := by
  have hshape := computableInPolyTime_shape H hq tag
  have hbound := computableInPolyTime_boundaryNames hq tag
  have howned : ComputableInPolyTime (fun p : ℕ × ℕ => ownedNames p.2 tag)
      (encProd encUnary encUnary) (encList encUnary) := by
    rcases tag with _ | (a | ⟨a, b⟩) <;> dsimp only [ownedNames, selector, branchName, name] <;>
      fun_prop
  dsimp only [block, selector, name]
  refine Program.encBlock_mk_polyTime (3 * q) hshape ?_ howned (by fun_prop)
  refine encTemplateContext_mk_polyTime hbound (by fun_prop) (.const _) ?_
  split_ifs <;> fun_prop

/-- The complete actual graph metadata is polynomial-time in the unary word length. -/
theorem computableInPolyTime_blocks : ComputableInPolyTime (blocks H hq) encUnary
    (encList (Program.encBlock (3 * q))) := by
  unfold blocks
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range
    (ComputableInPolyTime.mapConst _ fun tag _ => computableInPolyTime_block H hq tag)

/-- The actual certified finite standard graph is polynomial-time in the unary word length. -/
theorem computableInPolyTime_graph : ComputableInPolyTime
    (fun n => AndOrGraph.ofFinite (Planarized.finiteGraph (n := n) H hq)) encUnary
      encAndOrGraph :=
  ((Program.computableInPolyTime_graph (3 * q)).comp
    (computableInPolyTime_blocks H hq)).of_enc_eq fun n =>
      congrArg encAndOrGraph (graph_blocks_eq (n := n) H hq).symm

/-- Unary graph length together with a word in the shared framed alphabet encoding. -/
abbrev encStateInput (q : ℕ) : (ℕ × List (Fin q)) ↪ List Bool := encProd encUnary (encWord q)

/-- Private state-position bundle for canonical direction emission: word length, word over `Fin q`,
and cell index. -/
private structure StatePosition (q : ℕ) where
  /-- Graph length `n` (unary `encUnary`). -/
  length : ℕ
  /-- Input word over `Fin q` (`encWord q`). -/
  word : List (Fin q)
  /-- Cell position index (unary `encUnary`). -/
  pos : ℕ

/-- Private flat encoding of `StatePosition q`: framed unary `length`, framed `encWord q` `word`,
then unary `pos`. -/
private enc_structure encStatePosition (q : ℕ) : StatePosition q where
  length : encUnary,
  word : (encWord q),
  pos : encUnary

@[local fun_prop]
private theorem computableInPolyTime_selectedAt (a : Fin q) :
    ComputableInPolyTime (fun p : StatePosition q => selected hq p.word p.pos a)
      (encStatePosition q) encBool := by
  fun_prop [selected]

@[local fun_prop]
private theorem computableInPolyTime_branchBit {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List (Fin q)} {b : α → Branch q}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc (encWord q))
    (hb : ComputableInPolyTime b enc (encBranch q)) :
    ComputableInPolyTime (fun x => branchBit hq (n x) (w x) (b x)) enc encBool := by
  fun_prop [branchBit, selected, endpointSymbol]

private theorem computableInPolyTime_boundaryBits (tag : Tag q) :
    ComputableInPolyTime (fun p : StatePosition q => boundaryBits hq p.length p.word p.pos tag)
      (encStatePosition q) (encList encBool) := by
  rcases tag with _ | (a | ⟨a, b⟩)
  · have := ComputableInPolyTime.mapConst
      ((List.finRange q).filter fun a => decide (a.val ≠ 0))
      fun a _ => computableInPolyTime_selectedAt hq a
    fun_prop [boundaryBits]
  · dsimp only [boundaryBits]
    fun_prop
  · dsimp only [boundaryBits]
    fun_prop

private theorem computableInPolyTime_stateBlock (tag : Tag q) :
    ComputableInPolyTime (fun p : StatePosition q => stateBlock H hq p.length p.word p.pos tag)
      (encStatePosition q) (Program.encStateBlock (3 * q)) := by
  have hshape := computableInPolyTime_shape H hq tag
  have howned : ComputableInPolyTime
      (fun p : StatePosition q => ownedBits hq p.length p.word p.pos tag)
      (encStatePosition q) (encList encBool) := by
    rcases tag with _ | (a | ⟨a, b⟩) <;> dsimp only [ownedBits] <;> fun_prop
  exact Program.encStateBlock_mk_polyTime (3 * q) (by polytime)
    (computableInPolyTime_boundaryBits hq tag) howned

/-- The canonical direction metadata is polynomial-time for an explicit length and word list. -/
private theorem computableInPolyTime_stateBlocks : ComputableInPolyTime
    (fun p : ℕ × List (Fin q) => stateBlocks H hq p.1 p.2) (encStateInput q)
      (encList (Program.encStateBlock (3 * q))) := by
  unfold stateBlocks
  exact ComputableInPolyTime.flatMapWithInput (by polytime)
    (ComputableInPolyTime.mapConst _ fun tag _ =>
      (computableInPolyTime_stateBlock H hq tag).comp'
        (g := fun ((n, w), pos) => (⟨n, w, pos⟩ : StatePosition q))
        (by polytime [encStateInput]))

/-- Canonical directions of the actual numbered graph have a standard polynomial-time emitter. -/
theorem computableInPolyTime_bits : ComputableInPolyTime
    (fun p : ℕ × List (Fin q) => Program.bits (stateBlocks H hq p.1 p.2))
      (encStateInput q) (encList encBool) :=
  (Program.computableInPolyTime_bits (3 * q)).comp (computableInPolyTime_stateBlocks H hq)

end Cslib.Complexity.NCL.HWord.Metadata
