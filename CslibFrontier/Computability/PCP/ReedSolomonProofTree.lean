/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonRowsColumns
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finiteness

/-!
# Proof trees for additive Reed–Solomon codes

The nodes use the row and column domains from [BenSassonSudan2008], §6.2,
Definitions 6.5 and 6.7. A basis family supplies an ordered basis for each
subspace. In the noncomputable setting it can be chosen using `Module.finBasis`.

A node stores values at the table addresses outside the input graph, and has a
subtree for each row and column. A leaf stores no data. Acceptance of every leaf
is a separate predicate on a word and an arbitrary tree. Every codeword admits
such a tree, giving the honest proof-tree step of Proposition 6.10. The oracle
verifier, resource bounds, and soundness are tracked in #8457.
-/

public section

namespace Cslib.PCP

open Code Module Polynomial

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- An ordered basis for each subspace visited by the additive Reed–Solomon recursion. -/
abbrev ReedSolomonBases (F : Type*) [Field F] [Algebra (ZMod 2) F] :=
  (L : Submodule (ZMod 2) F) → Basis (Fin (finrank (ZMod 2) L)) (ZMod 2) L

/-- The recursive split associated to the supplied basis of a subspace of dimension at least
seven. -/
@[expose] noncomputable def reedSolomonSplitOfSubmodule (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) : ReedSolomonSplit F :=
  reedSolomonSplitOfBasis (Subtype.val ∘ bases L) (by omega)

/-- Addresses of the combined table, the union of the enlarged rows. -/
def ReedSolomonSplit.tableAddresses (split : ReedSolomonSplit F) : Set (F × F) :=
  {a | ∃ label ∈ split.rowLabels, a.1 ∈ split.rowSpace label ∧ a.2 = split.vertical.eval label}

/-- Addresses from Definition 6.5 at which a proof supplies values. The input word supplies the
graph addresses. -/
@[expose] def ReedSolomonSplit.proofAddresses (split : ReedSolomonSplit F)
    (L : Submodule (ZMod 2) F) : Set (F × F) :=
  split.tableAddresses \ {a | a.1 ∈ L ∧ a.2 = split.vertical.eval a.1}

namespace ReedSolomonSplit

/-- Read the input word on its graph and the proof values on the other table addresses.
Outside these domains, use zero. -/
@[expose] noncomputable def combinedTable (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    (word : L → F) (proofValues : split.proofAddresses L → F) (x y : F) : F :=
  open Classical in
  if h : x ∈ L ∧ y = split.vertical.eval x then word ⟨x, h.1⟩
  else if h' : (x, y) ∈ split.tableAddresses then
    proofValues ⟨(x, y), And.intro h' h⟩
  else 0

private theorem combinedTable_eq_of_agree (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    {word : L → F} {table : F → F → F}
    (agree : ∀ z : L, table z (split.vertical.eval z) = word z)
    {x y : F} (hxy : (x, y) ∈ split.tableAddresses) :
    split.combinedTable word (fun a => table a.val.1 a.val.2) x y = table x y := by
  classical
  unfold combinedTable
  split_ifs with h
  · exact (agree ⟨x, h.1⟩).symm.trans (congrArg (table x) h.2.symm)
  · rfl

end ReedSolomonSplit

/-- The proof data for additive Reed–Solomon proximity. Internal nodes store off-graph values and
the row and column subproofs. Neither a word nor any acceptance condition is part of the data. -/
inductive AdditiveReedSolomonProofTree (bases : ReedSolomonBases F) : Submodule (ZMod 2) F → Type _
  | leaf {L : Submodule (ZMod 2) F} (hsmall : finrank (ZMod 2) L ≤ 6) :
      AdditiveReedSolomonProofTree bases L
  | node {L : Submodule (ZMod 2) F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (values : (reedSolomonSplitOfSubmodule bases L hlarge).proofAddresses L → F)
      (rows : (label : (reedSolomonSplitOfSubmodule bases L hlarge).rowLabels) →
        AdditiveReedSolomonProofTree bases
          ((reedSolomonSplitOfSubmodule bases L hlarge).rowSpace label))
      (columns : (reedSolomonSplitOfSubmodule bases L hlarge).columnLabels →
        AdditiveReedSolomonProofTree bases
          (reedSolomonSplitOfSubmodule bases L hlarge).columnSpace) :
      AdditiveReedSolomonProofTree bases L

namespace AdditiveReedSolomonProofTree

variable {bases : ReedSolomonBases F}

/-- Every path through the recursive row and column checks accepts the supplied word at its
leaf. At each internal node the subproblems read the combined input and proof table. -/
@[expose] noncomputable def AllLeavesAccept :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonProofTree bases L → (L → F) → Prop
  | L, .leaf _, word => word ∈ reedSolomon Subtype.val (Nat.card L / 8)
  | L, .node hlarge values rows columns, word =>
      let split := reedSolomonSplitOfSubmodule bases L hlarge
      let table := split.combinedTable word values
      (∀ label, (rows label).AllLeavesAccept (fun x => table x (split.vertical.eval label))) ∧
      (∀ x, (columns x).AllLeavesAccept (fun y => table x y))

variable [FiniteDimensional (ZMod 2) F]

/-- Every additive Reed–Solomon codeword has a proof tree whose leaves all accept. The tree
stores the honest table's restriction to the proof addresses. -/
theorem exists_allLeavesAccept_of_mem_reedSolomon (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ tree : AdditiveReedSolomonProofTree bases L, tree.AllLeavesAccept word := by
  by_cases hsmall : finrank (ZMod 2) L ≤ 6
  · exact ⟨.leaf hsmall, hword⟩
  have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
  let split := reedSolomonSplitOfSubmodule bases L hlarge
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv : LinearIndependent (ZMod 2) v :=
    (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hspan : Submodule.span (ZMod 2) (Set.range v) = L := by
    rw [show Set.range v = L.subtype '' Set.range (bases L) from Set.range_comp _ _,
      ← Submodule.map_span, (bases L).span_eq, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hword
  have hcard : Nat.card L = 2 ^ finrank (ZMod 2) L := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hp' : p.natDegree < 2 ^ finrank (ZMod 2) L / 8 := by
    rw [← hcard]
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero, hcard]
      exact Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 3 ≤ finrank (ZMod 2) L by omega)) (by decide)
    · exact (natDegree_lt_iff_degree_lt hp0).2 hp
  obtain ⟨table, hagree, hrow, hcol⟩ :=
    exists_additive_reedSolomon_recursive_table v hv (by omega) p hp'
  obtain ⟨_, _, _, hcolumnAddresses, hrows, hcolumns⟩ :=
    reedSolomon_row_column_domains_of_basis v hv (by omega)
  have htable {x y : F} (hxy : (x, y) ∈ split.tableAddresses) :
      split.combinedTable (fun z : L => p.eval z) (fun a => table a.val.1 a.val.2) x y =
        table x y :=
    split.combinedTable_eq_of_agree (fun z => hagree z (hspan.symm ▸ z.property)) hxy
  have rows (label : split.rowLabels) :
      ∃ tree : AdditiveReedSolomonProofTree bases (split.rowSpace label),
        tree.AllLeavesAccept (fun x => table x (split.vertical.eval label)) :=
    exists_allLeavesAccept_of_mem_reedSolomon bases _ (hrow label label.property)
  have columns (x : split.columnLabels) :
      ∃ tree : AdditiveReedSolomonProofTree bases split.columnSpace,
        tree.AllLeavesAccept (fun y => table x y) :=
    exists_allLeavesAccept_of_mem_reedSolomon bases _ (hcol x x.property)
  choose rowTree hrowTree using rows
  choose columnTree hcolumnTree using columns
  refine ⟨.node hlarge (fun a => table a.val.1 a.val.2) rowTree columnTree, ?_⟩
  rw [AllLeavesAccept]
  refine ⟨fun label => ?_, fun x => ?_⟩
  · convert hrowTree label using 1
    funext z
    exact htable ⟨label, label.property, z.property, rfl⟩
  · convert hcolumnTree x using 1
    funext y
    exact htable ((Set.ext_iff.mp (hcolumnAddresses x x.property) y).mpr y.property)
termination_by finrank (ZMod 2) L
decreasing_by
  · rw [show finrank (ZMod 2) (split.rowSpace label) = _ from hrows label]
    omega
  · rw [show finrank (ZMod 2) split.columnSpace = _ from hcolumns]
    omega

end AdditiveReedSolomonProofTree

end Cslib.PCP
