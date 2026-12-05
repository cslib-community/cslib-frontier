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

private theorem span_basis_val {ι : Type*} {L : Submodule (ZMod 2) F}
    (b : Basis ι (ZMod 2) L) :
    Submodule.span (ZMod 2) (Set.range (Subtype.val ∘ b)) = L := by
  rw [show Set.range (Subtype.val ∘ b) = L.subtype '' Set.range b from Set.range_comp _ _,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The submodule split has distinct vertical coordinates, contains the input graph, and has
the indicated row and column fibers and dimensions. -/
theorem reedSolomon_row_column_domains_of_submodule [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let k := finrank (ZMod 2) L
    Set.InjOn split.vertical.eval split.rowLabels ∧
      (∀ z : L, ((z : F), split.vertical.eval (z : F)) ∈ split.tableAddresses) ∧
      (∀ label ∈ split.rowLabels, {x | (x, split.vertical.eval label) ∈ split.tableAddresses} =
        (split.rowSpace label : Set F)) ∧
      (∀ x ∈ split.columnLabels, {y | (x, y) ∈ split.tableAddresses} =
        (split.columnSpace : Set F)) ∧
      (∀ label, finrank (ZMod 2) (split.rowSpace label) = k / 2 + 3) ∧
      finrank (ZMod 2) split.columnSpace = k - k / 2 := by
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨hinj, hgraph, hrow, hcol, hrowDim, hcolDim⟩ :=
    reedSolomon_row_column_domains_of_basis v hv (by omega)
  exact ⟨hinj, fun z => hgraph z ((span_basis_val (bases L)).symm ▸ z.property),
    hrow, hcol, hrowDim, hcolDim⟩

/-- Both kinds of recursive slice have strictly smaller dimension than the parent subspace. -/
theorem finrank_children_lt_of_reedSolomonSplitOfSubmodule [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    (∀ label, finrank (ZMod 2) (split.rowSpace label) < finrank (ZMod 2) L) ∧
      finrank (ZMod 2) split.columnSpace < finrank (ZMod 2) L := by
  obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
    reedSolomon_row_column_domains_of_submodule bases L hlarge
  exact ⟨fun label => (hrows label).trans_lt (by omega), hcolumns.trans_lt (by omega)⟩

/-- Point counts for the full table, column labels, and recursive slices of a submodule split. -/
theorem natCard_reedSolomonSplitOfSubmodule [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let k := finrank (ZMod 2) L
    Nat.card split.tableAddresses = 8 * Nat.card L ∧
      Nat.card split.columnLabels = 4 * 2 ^ (k / 2) ∧
      (∀ label, Nat.card (split.rowSpace label) = 2 ^ (k / 2 + 3)) ∧
      Nat.card split.columnSpace = 2 ^ (k - k / 2) := by
  intro split k
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let v : Fin k → F := Subtype.val ∘ bases L
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨_, _, _, _, hrowDim, hcolDim⟩ :=
    reedSolomon_row_column_domains_of_submodule bases L hlarge
  have card (S : Submodule (ZMod 2) F) : Nat.card S = 2 ^ finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  refine ⟨?_, ?_, fun l => (card _).trans (congrArg (2 ^ ·) (hrowDim l)),
    (card _).trans (congrArg (2 ^ ·) hcolDim)⟩
  · rw [card L]
    exact natCard_reedSolomonSplitOfBasis_tableAddresses v hv (by omega)
  · have h := card_toFinset_reedSolomonSplitOfBasis_columnLabels v hv (by omega)
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq] at h
    exact h

private theorem additive_rowColumn_cutoffs_of_submodule [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    let k := finrank (ZMod 2) L
    (∀ label, Nat.card (split.rowSpace label) / 8 = 2 ^ (k / 2)) ∧
      Nat.card split.columnSpace / 8 = 2 ^ (k - k / 2) / 8 := by
  let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  exact additive_rowColumn_cutoffs v hv (by omega)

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

/-- The combined table reads the input word at a graph address. -/
theorem combinedTable_on_graph (split : ReedSolomonSplit F) {L : Submodule (ZMod 2) F}
    (word : L → F) (proofValues : split.proofAddresses L → F) (z : L) :
    split.combinedTable word proofValues z (split.vertical.eval z) = word z := by
  classical
  unfold combinedTable tableSource
  rw [dite_eq_left (show (z : F) ∈ L ∧ _ from ⟨z.property, rfl⟩)]
  rfl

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

/-- For any ordered basis of the current domain, a Reed–Solomon codeword has off-graph
proof values that make every row and column of its combined table a codeword. -/
theorem exists_proofValues_mem_reedSolomon_slices [FiniteDimensional (ZMod 2) F]
    {k : ℕ} {L : Submodule (ZMod 2) F} (b : Basis (Fin k) (ZMod 2) L) (hk : 5 ≤ k)
    {word : L → F} (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) hk
    ∃ values : split.proofAddresses L → F,
      (∀ label : split.rowLabels,
        (fun z : split.rowSpace label => split.combinedTable word values z
          (split.vertical.eval label.val)) ∈
          reedSolomon Subtype.val (Nat.card (split.rowSpace label) / 8)) ∧
      (∀ x : split.columnLabels,
        (fun y : split.columnSpace => split.combinedTable word values x y) ∈
          reedSolomon Subtype.val (Nat.card split.columnSpace / 8)) := by
  intro split
  have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hword
  have hcard : Nat.card L = 2 ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      finrank_eq_card_basis b, Fintype.card_fin]
  have hdegree : p.natDegree < 2 ^ k / 8 := by
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero]
      exact Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega))
        (by decide)
    · exact (natDegree_lt_iff_degree_lt hp0).2 (hcard ▸ hp)
  obtain ⟨table, hagree, hrow, hcol⟩ :=
    exists_additive_reedSolomon_recursive_table (Subtype.val ∘ b) hv hk p hdegree
  obtain ⟨_, _, _, hcolumnAddresses, _, _⟩ :=
    reedSolomon_row_column_domains_of_basis (Subtype.val ∘ b) hv hk
  let values : split.proofAddresses L → F := fun a => table a.val.1 a.val.2
  have htable {x y : F} (hxy : (x, y) ∈ split.tableAddresses) :
      split.combinedTable (fun z : L => p.eval z) values x y = table x y :=
    split.combinedTable_eq_of_agree (fun z => hagree z ((span_basis_val b).symm ▸ z.property)) hxy
  refine ⟨values, fun label => ?_, fun x => ?_⟩
  · convert hrow label label.property using 1
    funext z
    exact htable ⟨label, label.property, z.property, rfl⟩
  · convert hcol x x.property using 1
    funext y
    exact htable ((Set.ext_iff.mp (hcolumnAddresses x x.property) y).mpr y.property)

end ReedSolomonSplit

private theorem card_graph_disagreements_le_table [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L)
    (f g : F → F → F) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    Nat.card {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)} ≤
      Nat.card {a : split.tableAddresses | f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} := by
  intro split
  obtain ⟨_, hgraph, _, _, _, _⟩ := reedSolomon_row_column_domains_of_submodule bases L hlarge
  let toTable (a : {z : L | f z (split.vertical.eval z) ≠ g z (split.vertical.eval z)}) :
      {a : split.tableAddresses | f a.val.1 a.val.2 ≠ g a.val.1 a.val.2} :=
    ⟨⟨(a.val, split.vertical.eval a.val), hgraph a.val⟩, a.property⟩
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
  have htable : Nat.card split.tableAddresses = 8 * Nat.card L :=
    (natCard_reedSolomonSplitOfSubmodule bases L hlarge).1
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
  have hk : 5 ≤ finrank (ZMod 2) L := by omega
  obtain ⟨hinj, _, _, _, _, _⟩ := reedSolomon_row_column_domains_of_submodule bases L hlarge
  obtain ⟨_, hcols, hrows, _⟩ := natCard_reedSolomonSplitOfSubmodule bases L hlarge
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
  have hAcard : hA.toFinset.card = 4 * 2 ^ (finrank (ZMod 2) L / 2) := by
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
    exact hcols
  have hBcard : hB.toFinset.card = 2 * hA.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
    change Nat.card (split.rowSpace label) = _
    rw [hrows label, hAcard, pow_add]
    omega
  have hfit := hammingDist_evalEval_row_le_of_row_fit hA.toFinset hB.toFinset hAcard.ge hBcard.le
    (f · y) (p label) Q y (hp label) hcoeff
  simp only [← card_disagreements_eq_hammingDist hB (f · y) (Q.evalEval · y),
    ← card_disagreements_eq_hammingDist hB (f · y) (p label).eval,
    ← card_disagreements_eq_hammingDist hA (f · y) (p label).eval,
    ← card_disagreements_eq_hammingDist hA (f · y) (Q.evalEval · y)] at hfit
  exact hfit

omit [Field F] [Algebra (ZMod 2) F] in
open Classical in
private theorem sum_slice_disagreements {ι : Type*} [Fintype ι] {S : Set F}
    (hS : S.Finite) (T : Finset F) (e : ι ≃ T) (f g : F → F → F) :
    (∑ y ∈ T, ∑ x ∈ hS.toFinset, if f x y ≠ g x y then (1 : ℕ) else 0) =
      ∑ i : ι, Nat.card {x : S | f x (e i : F) ≠ g x (e i : F)} := by
  rw [← Finset.sum_attach T, Finset.attach_eq_univ, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [card_disagreements_eq_hammingDist hS (fun x => f x (e i : F)) (fun x => g x (e i : F)),
    hammingDist, Finset.univ_eq_attach,
    Finset.filter_attach (fun x => f x (e i : F) ≠ g x (e i : F)) hS.toFinset,
    Finset.card_map, Finset.card_attach, Finset.card_filter]

/-- Transfer the errors of supplied low-degree row and column fits to a Reed–Solomon fit
on the input graph. Errors are counted on each full recursive slice. This combines the
common-grid estimate with the enlarged-row argument of [BenSassonSudan2008], §6.4,
Steps 1–3. -/
theorem exists_reedSolomon_graph_of_row_column_fits [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hlarge : 7 ≤ finrank (ZMod 2) L)
    (f : F → F → F) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ∀ (p : split.rowLabels → F[X]) (q : split.columnLabels → F[X]),
      (∀ label, (p label).degree < ↑(Nat.card (split.rowSpace label) / 8)) →
      (∀ x, (q x).degree < ↑(Nat.card split.columnSpace / 8)) →
      ∃ word ∈ reedSolomon Subtype.val (Nat.card L / 8),
        Nat.card {z : L | f z (split.vertical.eval z) ≠ word z} ≤
          55 * (∑ label : split.rowLabels,
            Nat.card {x : split.rowSpace label |
              f x (split.vertical.eval label) ≠ (p label).eval (x : F)}) +
          51 * (∑ x : split.columnLabels,
            Nat.card {y : split.columnSpace | f x y ≠ (q x).eval (y : F)}) := by
  classical
  intro split p q hp hq
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite split.rowLabels
  let := Fintype.ofFinite split.columnLabels
  let k := finrank (ZMod 2) L
  obtain ⟨hinj, _, _, _, _, _⟩ := reedSolomon_row_column_domains_of_submodule bases L hlarge
  obtain ⟨_, hcolLabels, _, hcolSize⟩ := natCard_reedSolomonSplitOfSubmodule bases L hlarge
  obtain ⟨hrowCut, hcolCut⟩ := additive_rowColumn_cutoffs_of_submodule bases L hlarge
  let hA := Set.toFinite (split.columnLabels : Set F)
  let hB := Set.toFinite (split.columnSpace : Set F)
  let A := hA.toFinset
  let B := hB.toFinset
  let eA : split.columnLabels ≃ A := hA.subtypeEquivToFinset
  let eB : split.rowLabels ≃ B := (Equiv.Set.imageOfInjOn split.vertical.eval _ hinj).trans
    hB.subtypeEquivToFinset
  let rows (y : F) : F[X] := if hy : y ∈ B then p (eB.symm ⟨y, hy⟩) else 0
  let cols (x : F) : F[X] := if hx : x ∈ A then q (eA.symm ⟨x, hx⟩) else 0
  have hrows (l : split.rowLabels) : rows (split.vertical.eval l) = p l := by
    change rows (eB l : F) = p l
    simp [rows, (eB l).property]
  have hcols (x : split.columnLabels) : cols x = q x := by
    change cols (eA x : F) = q x
    simp [cols, (eA x).property]
  have hcardA : A.card = 4 * 2 ^ (k / 2) := by
    change hA.toFinset.card = _
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
    exact hcolLabels
  have hcardB : B.card = 2 ^ (k - k / 2) := by
    change hB.toFinset.card = _
    rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
    exact hcolSize
  have hpow : 8 ≤ 2 ^ (k - k / 2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ k - k / 2)
  obtain ⟨Q, hQX, hQY, hgrid⟩ := exists_bivariate_close_to_received_grid A B f rows cols
    (a := 2 ^ (k / 2)) (b := 2 ^ (k - k / 2) / 8)
    (Nat.two_pow_pos _) (by omega) hcardA.ge (by omega)
    (fun y hy => by simpa only [rows, dite_eq_left hy] using hrowCut _ ▸ hp (eB.symm ⟨y, hy⟩))
    (fun x hx => by simpa only [cols, dite_eq_left hx] using hcolCut ▸ hq (eA.symm ⟨x, hx⟩))
  have rowCount (g : F → F → F) :
      ((A ×ˢ B).filter fun z => f z.1 z.2 ≠ g z.1 z.2).card =
        ∑ l : split.rowLabels, Nat.card {x : split.columnLabels |
          f x (split.vertical.eval l) ≠ g x (split.vertical.eval l)} := by
    simp only [Finset.card_filter, Finset.sum_product_right]
    exact sum_slice_disagreements hA B eB f g
  have colCount (g : F → F → F) :
      ((A ×ˢ B).filter fun z => f z.1 z.2 ≠ g z.1 z.2).card =
        ∑ x : split.columnLabels, Nat.card {y : split.columnSpace | f x y ≠ g x y} := by
    simp only [Finset.card_filter, Finset.sum_product]
    exact sum_slice_disagreements hB A eA (fun y x => f x y) (fun y x => g x y)
  rw [rowCount Q.evalEval, rowCount (fun x y => (rows y).eval x),
    colCount (fun x y => (cols x).eval y)] at hgrid
  simp only [hrows, hcols] at hgrid
  have hcore : (∑ l : split.rowLabels, Nat.card {x : split.columnLabels |
      f x (split.vertical.eval l) ≠ (p l).eval (x : F)}) ≤
      ∑ l : split.rowLabels, Nat.card {x : split.rowSpace l |
        f x (split.vertical.eval l) ≠ (p l).eval (x : F)} := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hsub : split.columnLabels ≤ split.rowSpace l := le_sup_left
    exact Nat.card_le_card_of_injective
      (fun x => (⟨⟨x.val, hsub x.val.property⟩, x.property⟩ :
        {x : split.rowSpace l | f x (split.vertical.eval l) ≠ (p l).eval (x : F)}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x => x.val.val) h)))
  obtain ⟨word, hword, hdist⟩ := exists_reedSolomon_graph_of_row_fits bases L hlarge f Q hQX hQY p
    (fun l => hrowCut _ ▸ hp l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hdist
  refine ⟨word, hword, ?_⟩
  dsimp only [split] at hgrid hcore ⊢
  omega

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
    exact hevalZ.trans (split.combinedTable_on_graph word values z)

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
  obtain ⟨values, hrow, hcol⟩ :=
    ReedSolomonSplit.exists_proofValues_mem_reedSolomon_slices (bases L) (by omega) hword
  have rows (label : split.rowLabels) :
      ∃ tree : AdditiveReedSolomonProofTree bases (split.rowSpace label),
        tree.AllLeavesAccept (fun x => split.combinedTable word values x
          (split.vertical.eval label.val)) :=
    exists_allLeavesAccept_of_mem_reedSolomon bases _ (hrow label)
  have columns (x : split.columnLabels) :
      ∃ tree : AdditiveReedSolomonProofTree bases split.columnSpace,
        tree.AllLeavesAccept (fun y => split.combinedTable word values x y) :=
    exists_allLeavesAccept_of_mem_reedSolomon bases _ (hcol x)
  choose rowTree hrowTree using rows
  choose columnTree hcolumnTree using columns
  refine ⟨.node hlarge values rowTree columnTree, ?_⟩
  intro path
  cases path with
  | leaf hsmall => omega
  | row _ label path => exact hrowTree label path
  | column _ x path => exact hcolumnTree x path
termination_by finrank (ZMod 2) L
decreasing_by
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).1 label
  · exact (finrank_children_lt_of_reedSolomonSplitOfSubmodule bases L hlarge).2

end AdditiveReedSolomonProofTree

end Cslib.PCP
