/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Languages.Probabilistic.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Randomized checking of additive Reed–Solomon proof trees

The verifier selects a row or column with equal probability at each recursive
step and then chooses its label uniformly. It checks the word at the selected
leaf, following Definition 6.7 of [BenSassonSudan2008]. The honest proof trees
give perfect completeness in this distribution semantics. The encoded
verifier, resource bounds, and soundness are tracked in #10719.
-/

public section

namespace Cslib.PCP

open Code Module

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]

namespace AdditiveReedSolomonPath

/-- At each internal node, sample a fair row-or-column choice, then a uniformly random
label of that kind. The sampled path depends only on the bases and the input subspace. -/
@[expose] noncomputable def sampler (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : ProbComp (AdditiveReedSolomonPath bases L) :=
  open Classical in
  if hsmall : finrank (ZMod 2) L ≤ 6 then pure (.leaf hsmall) else
    have hlarge : 7 ≤ finrank (ZMod 2) L := by omega
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    PFunctor.FreeM.bind (ProbComp.uniform Bool) fun row =>
      if row then
        PFunctor.FreeM.bind (ProbComp.uniform split.rowLabels) fun label =>
          AdditiveReedSolomonPath.row hlarge label <$> sampler bases (split.rowSpace label)
      else
        PFunctor.FreeM.bind (ProbComp.uniform split.columnLabels) fun x =>
          AdditiveReedSolomonPath.column hlarge x <$> sampler bases split.columnSpace
termination_by finrank (ZMod 2) L
decreasing_by
  all_goals
    let v : Fin (finrank (ZMod 2) L) → F := Subtype.val ∘ bases L
    have hv : LinearIndependent (ZMod 2) v :=
      (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
      reedSolomon_row_column_domains_of_basis v hv (by omega)
  · rw [show finrank (ZMod 2) (split.rowSpace label) = _ from hrows label]
    omega
  · rw [show finrank (ZMod 2) split.columnSpace = _ from hcolumns]
    omega

/-- The law of the recursive fair-branch and uniform-label sampler. -/
@[expose] noncomputable def sample (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : PMF (AdditiveReedSolomonPath bases L) :=
  ProbComp.eval (sampler bases L)

end AdditiveReedSolomonPath

namespace AdditiveReedSolomonProofTree

/-- The randomized check's Boolean outcome for a given word and proof. -/
@[expose] noncomputable def randomCheck {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) : PMF Bool :=
  open Classical in (AdditiveReedSolomonPath.sample bases L).map
    (fun path => decide (tree.AcceptsPath path word))

/-- Perfect completeness of the distribution-level check. Every Reed–Solomon codeword
admits a tree for which the randomized check always returns true. -/
theorem exists_randomCheck_eq_pure_true_of_mem_reedSolomon
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ tree : AdditiveReedSolomonProofTree bases L, tree.randomCheck word = PMF.pure true := by
  classical
  obtain ⟨tree, hall⟩ := exists_allLeavesAccept_of_mem_reedSolomon bases L hword
  refine ⟨tree, ?_⟩
  unfold randomCheck
  have haccept : (fun path => decide (tree.AcceptsPath path word)) = Function.const _ true := by
    funext path
    exact decide_eq_true (hall path)
  rw [haccept, PMF.map_const]

end AdditiveReedSolomonProofTree

end Cslib.PCP
