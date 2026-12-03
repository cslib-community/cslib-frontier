/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonRowsColumns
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
verifier, resource bounds, and soundness are tracked in #10719.
-/

public section

namespace Cslib.PCP

open Code Module Polynomial
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- An ordered basis for each subspace visited by the additive Reed–Solomon recursion. -/
abbrev ReedSolomonBases (F : Type*) [Field F] [Algebra (ZMod 2) F] :=
  (L : Submodule (ZMod 2) F) → Basis (Fin (finrank (ZMod 2) L)) (ZMod 2) L

/-- The recursive split associated to the supplied basis of a subspace of dimension at least
seven. -/
@[expose] noncomputable def reedSolomonSplitOfSubmodule (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) : ReedSolomonSplit F :=
  reedSolomonSplitOfBasis (Subtype.val ∘ bases L) (by omega)

private theorem span_basis_val {L : Submodule (ZMod 2) F}
    (b : Basis (Fin (finrank (ZMod 2) L)) (ZMod 2) L) :
    Submodule.span (ZMod 2) (Set.range (Subtype.val ∘ b)) = L := by
  rw [show Set.range (Subtype.val ∘ b) = L.subtype '' Set.range b from Set.range_comp _ _,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Addresses from Definition 6.5 at which a proof supplies values. The input word supplies the
graph addresses. -/
@[expose] def ReedSolomonSplit.proofAddresses (split : ReedSolomonSplit F)
    (L : Submodule (ZMod 2) F) : Set (F × F) :=
  split.tableAddresses \ {a | a.1 ∈ L ∧ a.2 = split.vertical.eval a.1}

namespace ReedSolomonSplit

/-- Route a table coordinate to the input word or to the off-graph proof. A coordinate
outside both domains has no source. -/
@[expose] noncomputable def tableSource (split : ReedSolomonSplit F) (L : Submodule (ZMod 2) F)
    (x y : F) : Option (L ⊕ split.proofAddresses L) :=
  open Classical in
  if h : x ∈ L ∧ y = split.vertical.eval x then some (.inl ⟨x, h.1⟩)
  else if h' : (x, y) ∈ split.tableAddresses then
    some (.inr ⟨(x, y), And.intro h' h⟩)
  else none

/-- Read the input word on its graph and the proof values on the other table addresses.
Outside these domains, use zero. -/
@[expose] noncomputable def combinedTable (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    (word : L → F) (proofValues : split.proofAddresses L → F) (x y : F) : F :=
  ((split.tableSource L x y).map (Sum.elim word proofValues)).getD 0

private theorem combinedTable_eq_of_agree (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    {word : L → F} {table : F → F → F}
    (agree : ∀ z : L, table z (split.vertical.eval z) = word z)
    {x y : F} (hxy : (x, y) ∈ split.tableAddresses) :
    split.combinedTable word (fun a => table a.val.1 a.val.2) x y = table x y := by
  classical
  unfold combinedTable tableSource
  split_ifs with h
  · exact (agree ⟨x, h.1⟩).symm.trans (congrArg (table x) h.2.symm)
  · rfl

end ReedSolomonSplit

private theorem card_graph_disagreements_le_table [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L)
    (f g : F → F → F) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    Nat.card {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)} ≤
      Nat.card {a : split.tableAddresses | f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} := by
  intro split
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hspan : Submodule.span (ZMod 2) (Set.range v) = L := span_basis_val (bases L)
  obtain ⟨_, hgraph, _, _, _, _⟩ := reedSolomon_row_column_domains_of_basis v hv (by omega)
  let toTable (a : {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)}) :
      {a : split.tableAddresses | f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} :=
    ⟨⟨(a.val, split.vertical.eval a.val), hgraph a.val (hspan.symm ▸ a.val.property)⟩, a.property⟩
  let : Finite F := Module.finite_of_finite (ZMod 2)
  exact Nat.card_le_card_of_injective toTable (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun a => a.val.val.1) h)))

/-- The fraction of disagreements on the input graph is at most eight times the
fraction on the whole table. This is the graph-versus-table size factor used in
[BenSassonSudan2008], §6.4, Step 2. -/
theorem graph_disagreement_fraction_le [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L)
    (f g : F → F → F) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    (Nat.card {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)} : ℝ) /
      Nat.card L ≤ 8 * ((Nat.card {a : split.tableAddresses |
        f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} : ℝ) / Nat.card split.tableAddresses) := by
  intro split
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hcard : Nat.card L = 2 ^ finrank (ZMod 2) L := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have htable : Nat.card split.tableAddresses = 8 * Nat.card L := by
    rw [hcard]
    exact natCard_reedSolomonSplitOfBasis_tableAddresses v hv (by omega)
  rw [htable, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_graph_disagreements_le_table bases L hlarge f g)) (Nat.cast_nonneg _)

omit [Field F] [Algebra (ZMod 2) F] in
open Classical in
private theorem card_disagreements_eq_hammingDist {S : Set F} (hS : S.Finite) (f g : F → F) :
    Nat.card {x : S | f x ≠ g x} =
      hammingDist (fun x : hS.toFinset => f x) (fun x : hS.toFinset => g x) := by
  let e : {x : S // f x ≠ g x} ≃ {x : hS.toFinset // f x ≠ g x} :=
    Equiv.subtypeEquiv hS.subtypeEquivToFinset (fun _ => Iff.rfl)
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hammingDist]

/-- Given a low-bidegree fit on the common grid and a low-degree fit on each enlarged row,
the input graph is close to a Reed–Solomon codeword. The bound sums the enlarged-row fit
errors and three times the two fit errors on the common columns. This is a conditional
table-to-graph step for [BenSassonSudan2008], §6.4, Steps 2 and 3. -/
theorem exists_reedSolomon_graph_of_row_fits [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L)
    (f : F → F → F) (Q : F[X][Y])
    (hcoeff : ∀ i, (Q.coeff i).degree < ↑(2 ^ (finrank (ZMod 2) L / 2) : ℕ))
    (hdegree : Q.degree < ↑(2 ^ (finrank (ZMod 2) L - finrank (ZMod 2) L / 2) / 8 : ℕ)) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    ∀ p : split.rowLabels → F[X],
      (∀ label, (p label).degree < ↑(2 ^ (finrank (ZMod 2) L / 2) : ℕ)) →
      ∃ word ∈ reedSolomon Subtype.val (Nat.card L / 8),
        Nat.card {z : L | f z (split.vertical.eval z) ≠ word z} ≤
          ∑ label : split.rowLabels,
            let y := split.vertical.eval (label : F)
            Nat.card {x : split.rowSpace label | f x y ≠ (p label).eval (x : F)} +
              3 * (Nat.card {x : split.columnLabels | f x y ≠ (p label).eval (x : F)} +
                Nat.card {x : split.columnLabels | f x y ≠ Q.evalEval (x : F) y}) := by
  classical
  intro split p hp
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hk : 5 ≤ finrank (ZMod 2) L := by omega
  obtain ⟨hinj, _, _, _, hrows, _⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  have hcols := (finrank_reedSolomonSplitOfBasis_labels v hv hk).2
  change ∀ label, finrank (ZMod 2) (split.rowSpace label) = _ at hrows
  change finrank (ZMod 2) split.columnLabels = _ at hcols
  refine ⟨fun z => Q.evalEval z (split.vertical.eval z), ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact evalEval_additiveGraph_mem_reedSolomon v hk Q hcoeff hdegree (L : Set F)
  apply (card_graph_disagreements_le_table bases L hlarge f Q.evalEval).trans
  let mismatch (a : split.tableAddresses) : Prop := f a.val.1 a.val.2 ≠ Q.evalEval a.val.1 a.val.2
  let address := split.sigmaRowsEquivTableAddresses hinj
  let rowsEquiv : {a // mismatch a} ≃
      Σ label : split.rowLabels, {x : split.rowSpace label // mismatch (address ⟨label, x⟩)} :=
    (Equiv.subtypeEquivOfSubtype address (p := mismatch)).symm.trans
      { toFun := fun ⟨⟨label, x⟩, hx⟩ => ⟨label, x, hx⟩
        invFun := fun ⟨label, x, hx⟩ => ⟨⟨label, x⟩, hx⟩
        left_inv := by
          rintro ⟨⟨label, x⟩, hx⟩
          rfl
        right_inv := by
          rintro ⟨label, x, hx⟩
          rfl }
  change Nat.card {a // mismatch a} ≤ _
  rw [Nat.card_congr rowsEquiv, Nat.card_sigma]
  apply Finset.sum_le_sum
  intro label _
  let y := split.vertical.eval (label : F)
  let hA := Set.toFinite (split.columnLabels : Set F)
  let hB := Set.toFinite (split.rowSpace label : Set F)
  have hcard (S : Submodule (ZMod 2) F) : (Set.toFinite (S : Set F)).toFinset.card =
      2 ^ finrank (ZMod 2) S := by
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
    change Nat.card S = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hAcard : hA.toFinset.card = 4 * 2 ^ (finrank (ZMod 2) L / 2) := by
    rw [hcard, hcols, pow_add, Nat.mul_comm]
    rfl
  have hBcard : hB.toFinset.card = 2 * hA.toFinset.card := by
    rw [hcard, hrows label, hAcard, pow_add]
    omega
  have hfit := hammingDist_evalEval_row_le_of_row_fit hA.toFinset hB.toFinset hAcard.ge hBcard.le
    (f · y) (p label) Q y (hp label) hcoeff
  simp only [← card_disagreements_eq_hammingDist hB (f · y) (Q.evalEval · y),
    ← card_disagreements_eq_hammingDist hB (f · y) (p label).eval,
    ← card_disagreements_eq_hammingDist hA (f · y) (p label).eval,
    ← card_disagreements_eq_hammingDist hA (f · y) (Q.evalEval · y)] at hfit
  exact hfit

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

/-- A sequence of valid row or column choices ending when the subspace dimension is at most six. -/
inductive AdditiveReedSolomonPath (bases : ReedSolomonBases F) : Submodule (ZMod 2) F → Type _
  | leaf {L : Submodule (ZMod 2) F} (hsmall : finrank (ZMod 2) L ≤ 6) :
      AdditiveReedSolomonPath bases L
  | row {L : Submodule (ZMod 2) F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (label : (reedSolomonSplitOfSubmodule bases L hlarge).rowLabels)
      (path : AdditiveReedSolomonPath bases
        ((reedSolomonSplitOfSubmodule bases L hlarge).rowSpace label)) :
      AdditiveReedSolomonPath bases L
  | column {L : Submodule (ZMod 2) F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (x : (reedSolomonSplitOfSubmodule bases L hlarge).columnLabels)
      (path : AdditiveReedSolomonPath bases
        (reedSolomonSplitOfSubmodule bases L hlarge).columnSpace) :
      AdditiveReedSolomonPath bases L

namespace AdditiveReedSolomonProofTree

variable {bases : ReedSolomonBases F}

/-- Acceptance after following the specified row and column choices. Each recursive word is
read from the combined table on just the selected row or column. -/
@[expose] noncomputable def AcceptsPath :
    {L : Submodule (ZMod 2) F} → AdditiveReedSolomonProofTree bases L →
      AdditiveReedSolomonPath bases L → (L → F) → Prop
  | L, .leaf _, _, word => word ∈ reedSolomon Subtype.val (Nat.card L / 8)
  | L, .node hlarge values rows _, .row _ label path, word =>
      let split := reedSolomonSplitOfSubmodule bases L hlarge
      (rows label).AcceptsPath path
        (fun x => split.combinedTable word values x (split.vertical.eval label))
  | L, .node hlarge values _ columns, .column _ x path, word =>
      let split := reedSolomonSplitOfSubmodule bases L hlarge
      (columns x).AcceptsPath path (fun y => split.combinedTable word values x y)
  | _, .node hlarge _ _ _, .leaf hsmall, _ => False.elim (by omega)

/-- Every valid row and column path accepts at its selected leaf. -/
@[expose] noncomputable def AllLeavesAccept {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) : Prop :=
  ∀ path, tree.AcceptsPath path word

variable [FiniteDimensional (ZMod 2) F]

/-- If every leaf accepts for an arbitrary proof tree, the input is a codeword.
This is the zero-rejection case of [BenSassonSudan2008], Lemma 6.11. -/
theorem mem_reedSolomon_of_allLeavesAccept {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) {word : L → F} (h : tree.AllLeavesAccept word) :
    word ∈ reedSolomon Subtype.val (Nat.card L / 8) := by
  induction tree with
  | leaf hsmall => exact h (.leaf hsmall)
  | @node L hlarge values rows columns ihRows ihColumns =>
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
    have hv : LinearIndependent (ZMod 2) v :=
      (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    have hrows (label : split.rowLabels) :
        (fun x : split.rowSpace label => split.combinedTable word values x
          (split.vertical.eval label)) ∈ reedSolomon Subtype.val
          (Nat.card (split.rowSpace label) / 8) :=
      ihRows label (fun path => h (.row hlarge label path))
    have hcolumns (x : split.columnLabels) :
        (fun y : split.columnSpace => split.combinedTable word values x y) ∈
          reedSolomon Subtype.val (Nat.card split.columnSpace / 8) :=
      ihColumns x (fun path => h (.column hlarge x path))
    have hgraph := mem_reedSolomon_additiveGraph_of_rows_columns v hv (by omega)
      (split.combinedTable word values) hrows hcolumns
    obtain ⟨p, hp, heval⟩ := mem_reedSolomon.mp hgraph
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    refine mem_reedSolomon.mpr ⟨p, hp, ?_⟩
    classical
    funext z
    have hz : (z : F) ∈ Submodule.span (ZMod 2) (Set.range v) :=
      (span_basis_val (bases L)).symm ▸ z.property
    have hevalZ : p.eval (z : F) = split.combinedTable word values z (split.vertical.eval z) :=
      congrFun heval ⟨z, hz⟩
    rw [hevalZ]
    unfold ReedSolomonSplit.combinedTable ReedSolomonSplit.tableSource
    rw [dite_eq_left (show (z : F) ∈ L ∧ _ from ⟨z.property, rfl⟩)]
    rfl

/-- Every additive Reed–Solomon codeword has a proof tree whose leaves all accept. The tree
stores the honest table's restriction to the proof addresses. -/
theorem exists_allLeavesAccept_of_mem_reedSolomon (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ tree : AdditiveReedSolomonProofTree bases L, tree.AllLeavesAccept word := by
  by_cases hsmall : finrank (ZMod 2) L ≤ 6
  · exact ⟨.leaf hsmall, fun _ => hword⟩
  have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
  let split := reedSolomonSplitOfSubmodule bases L hlarge
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv : LinearIndependent (ZMod 2) v :=
    (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hspan : Submodule.span (ZMod 2) (Set.range v) = L := span_basis_val (bases L)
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
  intro path
  cases path with
  | leaf hsmall => omega
  | row _ label path =>
    change (rowTree label).AcceptsPath path _
    convert hrowTree label path using 1
    funext z
    exact htable ⟨label, label.property, z.property, rfl⟩
  | column _ x path =>
    change (columnTree x).AcceptsPath path _
    convert hcolumnTree x path using 1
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
