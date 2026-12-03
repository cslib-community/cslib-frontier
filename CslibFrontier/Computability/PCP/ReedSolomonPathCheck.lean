/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree

/-!
# The additive Reed–Solomon check along a fixed path

A path specifies one row or column at each recursive call, independently of the
word and proof values. Following it checks Reed–Solomon membership at the
selected leaf. This is the fixed-choice semantics of [BenSassonSudan2008],
Definition 6.7. The randomized oracle program, resource bounds, and soundness
are tracked in #8457.
-/

public section

namespace Cslib.PCP

open Code Module Polynomial

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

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

/-- The universal acceptance predicate holds exactly when the fixed-choice check accepts
every valid path. -/
theorem allLeavesAccept_iff_forall_acceptsPath {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    tree.AllLeavesAccept word ↔ ∀ path, tree.AcceptsPath path word := by
  induction tree with
  | leaf hsmall =>
    exact ⟨fun h _ => h, fun h => h (.leaf hsmall)⟩
  | node hlarge values rows columns ihRows ihColumns =>
    rw [AllLeavesAccept]
    constructor
    · rintro ⟨hrows, hcolumns⟩ path
      cases path with
      | leaf hsmall => omega
      | row _ label path => exact (ihRows label _).mp (hrows label) path
      | column _ x path => exact (ihColumns x _).mp (hcolumns x) path
    · intro h
      exact ⟨fun label => (ihRows label _).mpr (fun path => h (.row hlarge label path)),
        fun x => (ihColumns x _).mpr (fun path => h (.column hlarge x path))⟩

end AdditiveReedSolomonProofTree

end Cslib.PCP
