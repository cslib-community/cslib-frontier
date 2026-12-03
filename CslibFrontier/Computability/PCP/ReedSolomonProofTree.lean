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
# Honest proof trees for additive Reed–Solomon codes

The nodes use the row and column domains from [BenSassonSudan2008], §6.2,
Definitions 6.5 and 6.7, with an ordered basis chosen for each subspace.
A node uses the combined table on the input graph and the proof addresses:
the word fixes its values on the graph, leaving only the other values as
proof data. Every selected row and column has a subtree. At dimension at
most six, the leaf checks codeword membership.

The existence theorem is the honest proof-tree step of Proposition 6.10.
-/

public section

namespace Cslib.PCP

open Code Module Polynomial

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]

local notation "splitFor[" L ", " h "]" =>
  reedSolomonSplitOfBasis (Subtype.val ∘ Module.finBasis (ZMod 2) L) (le_trans (by decide) h)

/-- A proof tree with a table at each internal node and a codeword at every leaf. The
evaluation graph of the node's subspace supplies that node's input values. -/
inductive HasAdditiveReedSolomonProofTree :
    (L : Submodule (ZMod 2) F) → (L → F) → Prop
  | leaf {L : Submodule (ZMod 2) F} {word : L → F} (hsmall : finrank (ZMod 2) L ≤ 6)
      (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
      HasAdditiveReedSolomonProofTree L word
  | node {L : Submodule (ZMod 2) F} {word : L → F} (hlarge : 7 ≤ finrank (ZMod 2) L)
      (table : F → F → F)
      (agree : let split := splitFor[L, hlarge]
        ∀ z : L, table z (split.vertical.eval z) = word z)
      (rows : let split := splitFor[L, hlarge]
        ∀ label ∈ split.rowLabels, HasAdditiveReedSolomonProofTree (split.rowSpace label)
          (fun x => table x (split.vertical.eval label)))
      (columns : let split := splitFor[L, hlarge]
        ∀ x ∈ split.columnLabels,
          HasAdditiveReedSolomonProofTree split.columnSpace (fun y => table x y)) :
      HasAdditiveReedSolomonProofTree L word

/-- Each additive Reed–Solomon codeword has an honest proof tree. Strong induction on
the subspace dimension takes the honest table's row and column words as the recursive
inputs. -/
theorem hasAdditiveReedSolomonProofTree_of_mem_reedSolomon (L : Submodule (ZMod 2) F)
    {word : L → F} (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    HasAdditiveReedSolomonProofTree L word := by
  have build (k : ℕ) (L : Submodule (ZMod 2) F) (hk : finrank (ZMod 2) L = k)
      (word : L → F) (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
      HasAdditiveReedSolomonProofTree L word := by
    induction k using Nat.strong_induction_on generalizing L with
    | ind k ih =>
      by_cases hsmall : k ≤ 6
      · exact .leaf (hk.symm ▸ hsmall) hword
      have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
      let basis := Module.finBasis (ZMod 2) L
      let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ basis
      have hv : LinearIndependent (ZMod 2) v :=
        basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
      have hspan : Submodule.span (ZMod 2) (Set.range v) = L := by
        rw [show Set.range v = L.subtype '' Set.range basis from Set.range_comp _ _,
          ← Submodule.map_span, basis.span_eq, Submodule.map_top, Submodule.range_subtype]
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
      obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
        reedSolomon_row_column_domains_of_basis v hv (by omega)
      refine .node hlarge (table := table) (agree := fun z => hagree z (hspan.symm ▸ z.property))
        ?_ ?_
      · intro split label hlabel
        refine ih _ ?_ _ rfl _ (hrow label hlabel)
        rw [hrows label]
        omega
      · intro split x hx
        refine ih _ ?_ _ rfl _ (hcol x hx)
        rw [hcolumns]
        omega
  exact build _ L rfl word hword

end Cslib.PCP
