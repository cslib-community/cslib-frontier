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
public import CslibFrontier.Languages.Probabilistic.QueryCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Log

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

private theorem uniform_cost {α : Type} [Fintype α] [Nonempty α] :
    OracleComp.IsCostBounded (fun q => Nat.clog 2 (q + 1)) (ProbComp.uniform α)
      (Nat.clog 2 (Fintype.card α)) := by
  unfold ProbComp.uniform
  rw [PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
  simpa only [ProbComp.unifFin, Nat.sub_add_cancel Fintype.card_pos] using
    (OracleComp.IsCostBounded.query (spec := unifSpec)
      (cost := fun q => Nat.clog 2 (q + 1)) (Fintype.card α - 1))

private theorem uniform_submodule_cost {G : Type} [Field G] [Algebra (ZMod 2) G]
    (S : Submodule (ZMod 2) G) [FiniteDimensional (ZMod 2) S] [Fintype S] :
    OracleComp.IsCostBounded (fun q => Nat.clog 2 (q + 1)) (ProbComp.uniform S)
      (finrank (ZMod 2) S) := by
  have hcard : Fintype.card S = 2 ^ finrank (ZMod 2) S := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  simpa only [hcard, Nat.clog_pow 2 _ (by decide : 1 < 2)] using (uniform_cost (α := S))

private theorem child_clog_lt {k d : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3) :
    Nat.clog 2 (d - 5) + 1 ≤ Nat.clog 2 (k - 5) := by
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (show 2 ≤ k - 5 by omega)]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) _

/-- In the finite-uniform sampling interface, charging a draw of size `q + 1` its
binary index width costs at most `k + 4 * clog₂(k - 5)` along any path, where
`k` is the input dimension. All draws are over powers of two. -/
theorem isCostBounded_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.IsCostBounded (fun q => Nat.clog 2 (q + 1)) (sampler bases L)
      (finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5)) := by
  classical
  rw [sampler]
  split
  · exact .pure _ _
  next hsmall =>
    let k := finrank (ZMod 2) L
    have hk : 7 ≤ k := by omega
    let split := reedSolomonSplitOfSubmodule bases L hk
    let : Finite G := Module.finite_of_finite (ZMod 2)
    let := Fintype.ofFinite split.rowLabels
    let := Fintype.ofFinite split.columnLabels
    let v : Fin k → G := Subtype.val ∘ bases L
    have hv : LinearIndependent (ZMod 2) v :=
      (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    obtain ⟨hrowLabels, hcolLabels⟩ := finrank_reedSolomonSplitOfBasis_labels v hv (by omega)
    obtain ⟨_, _, _, _, hrows, hcolumns⟩ :=
      reedSolomon_row_column_domains_of_basis v hv (by omega)
    let hrows' (label : G) : finrank (ZMod 2) (split.rowSpace label) = k / 2 + 3 := hrows label
    let hcolumns' : finrank (ZMod 2) split.columnSpace = k - k / 2 := hcolumns
    have hb : OracleComp.IsCostBounded (fun q => Nat.clog 2 (q + 1)) (ProbComp.uniform Bool) 1 :=
      uniform_cost
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [show k + 4 * Nat.clog 2 (k - 5) = 1 + (k + 4 * Nat.clog 2 (k - 5) - 1) by omega]
    refine hb.bind fun row => ?_
    cases row
    · simp only [Bool.false_eq_true, ite_false]
      have hc := uniform_submodule_cost split.columnLabels
      refine (hc.bind fun x => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_sampler bases split.columnSpace)).mono ?_
      rw [show finrank (ZMod 2) split.columnLabels = _ from hcolLabels, hcolumns']
      have hc := child_clog_lt hk (d := k - k / 2) (by omega)
      omega
    · simp only [ite_true]
      have hr := uniform_submodule_cost split.rowLabels
      refine (hr.bind fun label => ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_sampler bases (split.rowSpace label))).mono
        (show _ ≤ k / 2 + 3 + 4 * Nat.clog 2 (k / 2 + 3 - 5) by rw [hrows' label])).mono ?_
      rw [show finrank (ZMod 2) split.rowLabels = _ from hrowLabels]
      have hr := child_clog_lt hk (d := k / 2 + 3) le_rfl
      omega
termination_by finrank (ZMod 2) L
decreasing_by
  · rw [hcolumns']
    omega
  · rw [hrows' label]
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
