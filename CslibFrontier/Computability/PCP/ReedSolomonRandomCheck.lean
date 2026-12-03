/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonProofTree
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Foundations.Data.BitString.Basic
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

/-- Draw a label of a binary subspace using exactly its dimension in fair bits. -/
@[expose] noncomputable def uniformSubmoduleBits (S : Submodule (ZMod 2) F) [Fintype S] :
    ProbComp S :=
  let d := finrank (ZMod 2) S
  let decode : BitString d ≃ S := Fintype.equivOfCardEq (by
    rw [BitString.card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod])
  PFunctor.FreeM.map (decode ∘ BitString.ofList d) (BitString.sampleList d)

/-- Sampling fair bits and decoding them is exactly uniform on the label space. -/
theorem eval_uniformSubmoduleBits (S : Submodule (ZMod 2) F) [Fintype S] :
    ProbComp.eval (uniformSubmoduleBits S) = Probability.PMF.uniformOfFintype S := by
  unfold uniformSubmoduleBits
  rw [ProbComp.eval_freeMMap, BitString.eval_sampleList, ← PMF.map_comp,
    BitString.uniformList_ofList]
  exact Probability.PMF.uniformOfFintype_map_equiv _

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
        PFunctor.FreeM.bind (uniformSubmoduleBits split.rowLabels) fun label =>
          AdditiveReedSolomonPath.row hlarge label <$> sampler bases (split.rowSpace label)
      else
        PFunctor.FreeM.bind (uniformSubmoduleBits split.columnLabels) fun x =>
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

private theorem uniform_submodule_cost {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (cost : ℕ → ℕ) (S : Submodule (ZMod 2) G) [Fintype S] :
    OracleComp.IsCostBounded cost (uniformSubmoduleBits S) (finrank (ZMod 2) S * cost 1) := by
  rw [uniformSubmoduleBits, PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
  exact BitString.isCostBounded_sampleList cost _

private theorem child_clog_lt {k d : ℕ} (hk : 7 ≤ k) (hd : d ≤ k / 2 + 3) :
    Nat.clog 2 (d - 5) + 1 ≤ Nat.clog 2 (k - 5) := by
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (show 2 ≤ k - 5 by omega)]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) _

private theorem sampler_cost {G : Type} [Field G] [Algebra (ZMod 2) G]
    (cost : ℕ → ℕ)
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.IsCostBounded cost (sampler bases L)
      ((finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5)) * cost 1) := by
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
    have hb : OracleComp.IsCostBounded cost (ProbComp.uniform Bool) (cost 1) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query 1)
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [show k + 4 * Nat.clog 2 (k - 5) = 1 + (k + 4 * Nat.clog 2 (k - 5) - 1) by omega]
    rw [Nat.add_mul, Nat.one_mul]
    refine hb.bind fun row => ?_
    cases row
    · simp only [Bool.false_eq_true, ite_false]
      have hc := uniform_submodule_cost cost split.columnLabels
      refine (hc.bind fun x => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (sampler_cost cost bases split.columnSpace)).mono ?_
      rw [show finrank (ZMod 2) split.columnLabels = _ from hcolLabels, hcolumns']
      have hc := child_clog_lt hk (d := k - k / 2) (by omega)
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp only [ite_true]
      have hr := uniform_submodule_cost cost split.rowLabels
      refine (hr.bind fun label => ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (sampler_cost cost bases (split.rowSpace label))).mono
        (show _ ≤ (k / 2 + 3 + 4 * Nat.clog 2 (k / 2 + 3 - 5)) * cost 1 by
          rw [hrows' label])).mono ?_
      rw [show finrank (ZMod 2) split.rowLabels = _ from hrowLabels]
      have hr := child_clog_lt hk (d := k / 2 + 3) le_rfl
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
termination_by finrank (ZMod 2) L
decreasing_by
  · rw [hcolumns']
    omega
  · rw [hrows' label]
    omega

/-- The sampler makes only binary requests, each of which draws one fair bit. -/
theorem queriesSatisfy_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    OracleComp.QueriesSatisfy (· = 1) (sampler bases L) := by
  classical
  simpa only [OracleComp.QueriesSatisfy, ite_true, Nat.mul_zero] using
    sampler_cost (fun q => @ite ℕ (q = 1) (Classical.propDecidable _) 0 1) bases L

/-- Along any path the sampler draws at most `k + 4 * clog₂(k - 5)` fair bits,
where `k` is the input dimension. -/
theorem isQueryBounded_sampler {G : Type} [Field G] [Algebra (ZMod 2) G]
    [FiniteDimensional (ZMod 2) G] (bases : ReedSolomonBases G) (L : Submodule (ZMod 2) G) :
    (sampler bases L).IsQueryBounded
      (finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5)) := by
  simpa only [Nat.mul_one] using sampler_cost (fun _ => 1) bases L

/-- The law of the recursive fair-branch and uniform-label sampler. -/
@[expose] noncomputable def sample (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) : PMF (AdditiveReedSolomonPath bases L) :=
  ProbComp.eval (sampler bases L)

/-- At an internal node the fair-bit implementation agrees with the recursive
finite-uniform law of Definition 6.7. -/
theorem sample_of_large (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F)
    (hlarge : 7 ≤ finrank (ZMod 2) L) :
    let split := reedSolomonSplitOfSubmodule bases L hlarge
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    sample bases L = (Probability.PMF.uniformOfFintype Bool).bind fun row =>
      if row then
        (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
          (sample bases (split.rowSpace label)).map (.row hlarge label)
      else
        (Probability.PMF.uniformOfFintype split.columnLabels).bind fun x =>
          (sample bases split.columnSpace).map (.column hlarge x) := by
  classical
  intro split
  unfold sample
  conv_lhs => rw [sampler]
  rw [dite_eq_right (by omega : ¬finrank (ZMod 2) L ≤ 6)]
  simp only [ProbComp.eval_freeMBind, ProbComp.eval_uniform]
  congr 1
  funext row
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true, ProbComp.eval_freeMBind,
    ProbComp.eval_map, eval_uniformSubmoduleBits] <;> rfl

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
