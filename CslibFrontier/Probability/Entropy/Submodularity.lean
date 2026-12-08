/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.Shearer
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Shannon Entropy and Conditional Mutual Information Submodularity on `𝔽₂ⁿ`

This module formalizes discrete Shannon entropy and conditional mutual information submodularity
on finite product spaces and on `𝔽₂`-vector spaces (`ι → Bool` and `ι → ZMod 2`), together with a
Karchmer–Wigderson protocol-leaf coordinate-restriction bound:

1. **Strong subadditivity and interaction-information identities:** exact gap formulas for entropy
   and conditional entropy submodularity, symmetry of three-way interaction information
   `I(A; B | C) - I(A; B | C, D) = I(A; D | C) - I(A; D | C, B)`, conditioning-change bounds
   (at most `1` bit when `D` is binary), and exact criteria under which conditional mutual
   information `S ↦ I(X_S; Y | Z)` is submodular or supermodular.
2. **Coordinate-subset submodularity and Han's chain ([CoverThomas2006], Theorem 17.6.1):**
   `IsSubmodular` and `Monotone` instances for `S ↦ H(X_S)` and `S ↦ H(X_S | Z)` via
   `Cslib.Algorithms.Lean.Submodular`, exact modularity on independent products `PMF.pi p`,
   conditional-independence submodularity and product supermodularity for `S ↦ I(X_S; Y | Z)`, and
   the full monotone average-per-coordinate Han inequality chain over `powersetCard k`.
3. **`𝔽₂` quotient, linear-functional subspace, and sumset submodularity:** submodularity and
   antitonicity on the `AddSubgroup` quotient lattice, `dualProj` / `boolDualProj` subspace-lattice
   submodularity and `Module.finrank` caps on `ι → ZMod 2` and `ι → Bool`, `Matrix` row-space rank
   caps, and Madiman's sumset entropy submodularity `H(X + Y + Z) + H(X) ≤ H(X + Y) + H(X + Z)`
   and `IsSubmodular` for independent partial sums [Madiman2008].
4. **Karchmer–Wigderson protocol-leaf restriction bound ([KarchmerRazWigderson1995]):** for any
   `KWProtocol (Fin n)` solving `DiffersAt` on `A × B` and any subset `S : Finset (Fin n)`,
   leaf-conditioned `(X + Y)_S` entropy drops by the probability that the protocol outputs an index
   in `S` (giving a corresponding mutual-information lower bound); surviving coordinate entropy
   `S ↦ H(X_S | L)` is submodular and monotone directly via
   `isSubmodular_conditionalEntropy_map_restrict` and `monotone_conditionalEntropy_map_restrict`.

## Main definitions

* `Cslib.Probability.PMF.dualProj`: evaluation of `ι → ZMod 2` on linear functionals in a subspace
  `V : Submodule (ZMod 2) (ι → ZMod 2)`.
* `Cslib.Probability.PMF.boolDualProj`: `Bool`-bilinear evaluation of `ι → Bool` on a submodule
  `V : Submodule Bool (ι → Bool)`.

## Main results

* `Cslib.Probability.PMF.entropy_triple_add_eq`,
  `Cslib.Probability.PMF.entropy_triple_add_le`,
  `Cslib.Probability.PMF.conditionalEntropy_triple_add_eq`,
  `Cslib.Probability.PMF.conditionalEntropy_triple_add_le`: strong subadditivity with exact
  conditional mutual information gap.
* `Cslib.Probability.PMF.condMutualInfo_interaction_eq`,
  `Cslib.Probability.PMF.condMutualInfo_sub_condMutualInfo_cond_le`,
  `Cslib.Probability.PMF.abs_condMutualInfo_sub_cond_bool_le_one`: interaction-information symmetry
  and conditioning-bit stability.
* `Cslib.Probability.PMF.condMutualInfo_sub_condMutualInfo_eq`,
  `Cslib.Probability.PMF.condMutualInfo_add_le_of_condIndep_target`,
  `Cslib.Probability.PMF.condMutualInfo_le_add_of_condIndep_base`: exact CMI submodularity and
  supermodularity criteria.
* `Cslib.Probability.PMF.entropy_restrict_union_add_inter_eq`,
  `Cslib.Probability.PMF.isSubmodular_entropy_map_restrict`,
  `Cslib.Probability.PMF.monotone_entropy_map_restrict`,
  `Cslib.Probability.PMF.conditionalEntropy_restrict_union_add_inter_eq`,
  `Cslib.Probability.PMF.isSubmodular_conditionalEntropy_map_restrict`,
  `Cslib.Probability.PMF.monotone_conditionalEntropy_map_restrict`,
  `Cslib.Probability.PMF.condMutualInfo_restrict_union_add_inter_eq`,
  `Cslib.Probability.PMF.isSubmodular_condMutualInfo_restrict`,
  `Cslib.Probability.PMF.condMutualInfo_restrict_supermodular`,
  `Cslib.Probability.PMF.entropy_pi_restrict`,
  `Cslib.Probability.PMF.mutualInfo_pi_restrict_supermodular`,
  `Cslib.Probability.PMF.han_chain_powersetCard`: coordinate-subset Shannon submodularity,
  CMI submodularity/supermodularity, independent-product modularity, and Han's full chain.
* `Cslib.Probability.PMF.entropy_quotient_union_add_inter_eq`,
  `Cslib.Probability.PMF.entropy_quotient_submodular`,
  `Cslib.Probability.PMF.entropy_quotient_antitone`,
  `Cslib.Probability.PMF.conditionalEntropy_quotient_submodular`,
  `Cslib.Probability.PMF.entropy_map_dualProj_le_finrank`,
  `Cslib.Probability.PMF.entropy_map_dualProj_uniform`,
  `Cslib.Probability.PMF.entropy_map_dualProj_mono`,
  `Cslib.Probability.PMF.entropy_map_dualProj_submodular`,
  `Cslib.Probability.PMF.entropy_map_boolDualProj_le_finrank`,
  `Cslib.Probability.PMF.entropy_map_boolDualProj_submodular`,
  `Cslib.Probability.PMF.entropy_map_mulVecLin_le_rank`: finite-group quotient and `𝔽₂` subspace
  entropy submodularity and rank bounds.
* `Cslib.Probability.PMF.entropy_add_three_le`,
  `Cslib.Probability.PMF.isSubmodular_entropy_sum_pi`: Madiman's sumset entropy submodularity.
* `Cslib.Probability.PMF.conditionalEntropy_kwLeaf_add_restrict_le`,
  `Cslib.Probability.PMF.prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo`: KW protocol-leaf
  coordinate-subset entropy and mutual-information bounds.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Theorem 17.6.1.
* [M. Karchmer, R. Raz, A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995].
* [M. Madiman, *On the Entropy of Sums*][Madiman2008].
* [G. L. Nemhauser, L. A. Wolsey, M. L. Fisher, *An Analysis of Approximations for Maximizing
  Submodular Set Functions—I*][NemhauserWolseyFisher1978].
-/

public section

open _root_.Finset Cslib Cslib.Algorithms.Lean.Submodular Cslib.BitString Cslib.Communication
open scoped BigOperators ENNReal

namespace Cslib.Probability.PMF

variable {Ω α β γ δ τ : Type*}

private theorem entropy_map_eq_of_eq_iff [Finite α] [Finite β]
    (ν : PMF Ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    entropy (ν.map f) = entropy (ν.map g) := by
  classical
  let e : Set.range f → Set.range g := fun a => ⟨g a.property.choose, a.property.choose, rfl⟩
  have he : Function.Injective e := by
    intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
    have hg : g ha₁.choose = g ha₂.choose := congrArg Subtype.val heq
    have hf : f ha₁.choose = f ha₂.choose := (h _ _).mpr hg
    exact Subtype.ext (ha₁.choose_spec.symm.trans (hf.trans ha₂.choose_spec))
  have e1 : entropy (ν.map f) = entropy (ν.map fun ω => (⟨f ω, ω, rfl⟩ : Set.range f)) :=
    entropy_map_eq_of_comp ν (F := fun ω => (⟨f ω, ω, rfl⟩ : Set.range f)) (G := f)
      Subtype.val_injective (fun _ _ => rfl)
  have e2 : entropy (ν.map g) = entropy (ν.map fun ω => (⟨g ω, ω, rfl⟩ : Set.range g)) :=
    entropy_map_eq_of_comp ν (F := fun ω => (⟨g ω, ω, rfl⟩ : Set.range g)) (G := g)
      Subtype.val_injective (fun _ _ => rfl)
  have e3 : entropy (ν.map fun ω => (⟨g ω, ω, rfl⟩ : Set.range g)) =
      entropy (ν.map fun ω => (⟨f ω, ω, rfl⟩ : Set.range f)) :=
    entropy_map_eq_of_comp ν (F := fun ω => (⟨f ω, ω, rfl⟩ : Set.range f))
      (G := fun ω => (⟨g ω, ω, rfl⟩ : Set.range g)) he fun ω _ => Subtype.ext
        ((h ω _).mp (Exists.choose_spec (⟨ω, rfl⟩ : ∃ ω', f ω' = f ω)).symm)
  rw [e1, e2, e3]

/-! ### 1. Strong subadditivity, interaction information, and CMI submodularity -/

/-- Exact strong subadditivity identity:
`H(C, A) + H(C, B) = H(C, A, B) + H(C) + I(A; B | C)`. -/
theorem entropy_triple_add_eq [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    entropy (ν.map fun ω => (C ω, A ω)) + entropy (ν.map fun ω => (C ω, B ω)) =
      entropy (ν.map fun ω => (C ω, A ω, B ω)) + entropy (ν.map C) +
        condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) := by
  rw [condMutualInfo_map]
  ring

/-- **Strong subadditivity of discrete Shannon entropy:**
`H(C, A, B) + H(C) ≤ H(C, A) + H(C, B)`. -/
theorem entropy_triple_add_le [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    entropy (ν.map fun ω => (C ω, A ω, B ω)) + entropy (ν.map C) ≤
      entropy (ν.map fun ω => (C ω, A ω)) + entropy (ν.map fun ω => (C ω, B ω)) := by
  have h := condMutualInfo_nonneg (ν.map fun ω => (C ω, A ω, B ω))
  linarith [entropy_triple_add_eq ν C A B]

private lemma entropy_prod_assoc [Finite τ] [Finite γ] [Finite δ]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (X : Ω → δ) :
    entropy (ν.map fun ω => ((Z ω, C ω), X ω)) =
      entropy (ν.map fun ω => (Z ω, (C ω, X ω))) :=
  entropy_map_eq_of_comp ν
    (F := fun ω => (Z ω, (C ω, X ω))) (G := fun ω => ((Z ω, C ω), X ω))
    (e := (Equiv.prodAssoc τ γ δ).symm)
    (Equiv.prodAssoc τ γ δ).symm.injective (fun _ _ => rfl)

/-- Exact conditional strong subadditivity identity given side information `Z`:
`H(C, A | Z) + H(C, B | Z) = H(C, A, B | Z) + H(C | Z) + I(A; B | Z, C)`. -/
theorem conditionalEntropy_triple_add_eq [Finite τ] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, (C ω, B ω))) =
      conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω, B ω))) +
          conditionalEntropy (ν.map fun ω => (Z ω, C ω)) +
        condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) := by
  simp only [conditionalEntropy, condMutualInfo_map, PMF.map_comp, Function.comp_def]
  rw [entropy_prod_assoc ν Z C A, entropy_prod_assoc ν Z C B,
    entropy_prod_assoc ν Z C (fun ω => (A ω, B ω))]
  ring

/-- **Conditional strong subadditivity:**
`H(C, A, B | Z) + H(C | Z) ≤ H(C, A | Z) + H(C, B | Z)`. -/
theorem conditionalEntropy_triple_add_le [Finite τ] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω, B ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, C ω)) ≤
      conditionalEntropy (ν.map fun ω => (Z ω, (C ω, A ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, (C ω, B ω))) := by
  have h := condMutualInfo_nonneg (ν.map fun ω => ((Z ω, C ω), A ω, B ω))
  linarith [conditionalEntropy_triple_add_eq ν Z C A B]

/-- **Symmetry of three-way interaction information:**
`I(A; B | C) - I(A; B | C, D) = I(A; D | C) - I(A; D | C, B)`. -/
theorem condMutualInfo_interaction_eq [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → δ) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, D ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, B ω), A ω, D ω)) := by
  have h1 := condMutualInfo_map_prodMk_right_eq_add ν C A D B
  have h2 := condMutualInfo_map_prodMk_right_eq_add ν C A B D
  have hswap : condMutualInfo (ν.map fun ω => (C ω, A ω, (D ω, B ω))) =
      condMutualInfo (ν.map fun ω => (C ω, A ω, (B ω, D ω))) :=
    condMutualInfo_map_congr ν C A Prod.swap_injective (fun _ _ => rfl)
  linarith

/-- Adding a conditioning variable `D` decreases `I(A; B | C)` by at most `I(A; D | C)` and
increases it by at most `I(A; D | C, B)`. -/
theorem condMutualInfo_sub_condMutualInfo_cond_le [Finite γ] [Finite α] [Finite β] [Finite δ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → δ) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => (C ω, A ω, D ω)) ∧
    condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω)) -
        condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) ≤
      condMutualInfo (ν.map fun ω => ((C ω, B ω), A ω, D ω)) := by
  have hint := condMutualInfo_interaction_eq ν C A B D
  have h1 := condMutualInfo_nonneg (ν.map fun ω => ((C ω, B ω), A ω, D ω))
  have h2 := condMutualInfo_nonneg (ν.map fun ω => (C ω, A ω, D ω))
  exact ⟨by linarith, by linarith⟩

/-- Conditioning on a binary variable `D : Ω → Bool` shifts conditional mutual information by at
most `1` bit: `|I(A; B | C) - I(A; B | C, D)| ≤ 1`. -/
theorem abs_condMutualInfo_sub_cond_bool_le_one [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (D : Ω → Bool) :
    |condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) -
        condMutualInfo (ν.map fun ω => ((C ω, D ω), A ω, B ω))| ≤ 1 := by
  obtain ⟨hup, hdn⟩ := condMutualInfo_sub_condMutualInfo_cond_le ν C A B D
  have hb1 : condMutualInfo (ν.map fun ω => (C ω, A ω, D ω)) ≤ 1 :=
    (condMutualInfo_le_conditionalEntropy_snd _).trans (conditionalEntropy_bool_le_one _)
  have hb2 : condMutualInfo (ν.map fun ω => ((C ω, B ω), A ω, D ω)) ≤ 1 :=
    (condMutualInfo_le_conditionalEntropy_snd _).trans (conditionalEntropy_bool_le_one _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Exact CMI submodularity/supermodularity identity:**
`I((C, A); Y | Z) + I((C, B); Y | Z) - I((C, A, B); Y | Z) - I(C; Y | Z) =`
`I(A; B | Z, C) - I(A; B | (Z, C), Y)`. -/
theorem condMutualInfo_sub_condMutualInfo_eq [Finite τ] [Finite γ] [Finite α] [Finite β]
    {η : Type*} [Finite η]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (Y : Ω → η) :
    condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, B ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω, B ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, C ω, Y ω)) =
      condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) -
        condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω)) := by
  have hcA := condMutualInfo_map_prodMk_left_eq_add ν Z C A Y
  have hcB := condMutualInfo_map_prodMk_left_eq_add ν Z C B Y
  have hcAB := condMutualInfo_map_prodMk_left_eq_add ν Z C (fun ω => (A ω, B ω)) Y
  have hchain : condMutualInfo (ν.map fun ω => ((Z ω, C ω), (A ω, B ω), Y ω)) =
      condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, Y ω)) +
        condMutualInfo (ν.map fun ω => (((Z ω, C ω), A ω), B ω, Y ω)) :=
    condMutualInfo_map_prodMk_left_eq_add ν (fun ω => (Z ω, C ω)) A B Y
  have hint := condMutualInfo_interaction_eq ν (fun ω => (Z ω, C ω)) B A Y
  have hswap1 : condMutualInfo (ν.map fun ω => ((Z ω, C ω), B ω, A ω)) =
      condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) :=
    condMutualInfo_map_swap ν (fun ω => (Z ω, C ω)) B A
  have hswap2 : condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), B ω, A ω)) =
      condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω)) :=
    condMutualInfo_map_swap ν (fun ω => ((Z ω, C ω), Y ω)) B A
  linarith

/-- **Submodularity of conditional mutual information** when `A` and `B` are conditionally
independent given `(Z, C, Y)`. -/
theorem condMutualInfo_add_le_of_condIndep_target [Finite τ] [Finite γ] [Finite α] [Finite β]
    {η : Type*} [Finite η]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (Y : Ω → η)
    (hind : condMutualInfo (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω, B ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, C ω, Y ω)) ≤
      condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, B ω), Y ω)) := by
  have heq := condMutualInfo_sub_condMutualInfo_eq ν Z C A B Y
  have hnn := condMutualInfo_nonneg (ν.map fun ω => ((Z ω, C ω), A ω, B ω))
  rw [hind, sub_zero] at heq
  linarith

/-- **Supermodularity of conditional mutual information** when `A` and `B` are conditionally
independent given `(Z, C)`. -/
theorem condMutualInfo_le_add_of_condIndep_base [Finite τ] [Finite γ] [Finite α] [Finite β]
    {η : Type*} [Finite η]
    (ν : PMF Ω) (Z : Ω → τ) (C : Ω → γ) (A : Ω → α) (B : Ω → β) (Y : Ω → η)
    (hind : condMutualInfo (ν.map fun ω => ((Z ω, C ω), A ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (C ω, B ω), Y ω)) ≤
      condMutualInfo (ν.map fun ω => (Z ω, (C ω, A ω, B ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, C ω, Y ω)) := by
  have heq := condMutualInfo_sub_condMutualInfo_eq ν Z C A B Y
  have hnn := condMutualInfo_nonneg (ν.map fun ω => (((Z ω, C ω), Y ω), A ω, B ω))
  rw [hind, zero_sub] at heq
  linarith

/-! ### 2. Coordinate-subset Shannon submodularity and Han's inequality chain -/

section SubsetSubmodularity

variable {ι : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)]

omit [∀ i, Finite (κ i)] in
private lemma restrict_union_eq_iff [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, κ i) :
    (S ∪ T).restrict x = (S ∪ T).restrict y ↔
      (S ∩ T).restrict x = (S ∩ T).restrict y ∧
      (S \ T).restrict x = (S \ T).restrict y ∧
      (T \ S).restrict x = (T \ S).restrict y := by
  simp only [funext_iff, Finset.restrict, Subtype.forall, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi.1), fun i hi => h i (Or.inl hi.1),
      fun i hi => h i (Or.inr hi.1)⟩
  · rintro ⟨hI, hS, hT⟩ i (hiS | hiT)
    · by_cases hiT : i ∈ T
      · exact hI i ⟨hiS, hiT⟩
      · exact hS i ⟨hiS, hiT⟩
    · by_cases hiS : i ∈ S
      · exact hI i ⟨hiS, hiT⟩
      · exact hT i ⟨hiT, hiS⟩

omit [∀ i, Finite (κ i)] in
private lemma restrict_left_eq_iff [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, κ i) :
    S.restrict x = S.restrict y ↔
      (S ∩ T).restrict x = (S ∩ T).restrict y ∧ (S \ T).restrict x = (S \ T).restrict y := by
  simp only [funext_iff, Finset.restrict, Subtype.forall, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun i hi => h i hi.1, fun i hi => h i hi.1⟩
  · rintro ⟨hI, hS⟩ i hiS
    by_cases hiT : i ∈ T
    · exact hI i ⟨hiS, hiT⟩
    · exact hS i ⟨hiS, hiT⟩

omit [∀ i, Finite (κ i)] in
private lemma restrict_right_eq_iff [DecidableEq ι] (S T : Finset ι) (x y : ∀ i, κ i) :
    T.restrict x = T.restrict y ↔
      (S ∩ T).restrict x = (S ∩ T).restrict y ∧ (T \ S).restrict x = (T \ S).restrict y := by
  rw [Finset.inter_comm]
  exact restrict_left_eq_iff T S x y

private lemma entropy_cond_restrict_reencode [DecidableEq ι] [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) (S T : Finset ι) :
    entropy (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω))) =
      entropy (ν.map fun ω =>
        (Z ω, ((S ∩ T).restrict (X ω), (S \ T).restrict (X ω), (T \ S).restrict (X ω)))) ∧
    entropy (ν.map fun ω => (Z ω, S.restrict (X ω))) =
      entropy (ν.map fun ω => (Z ω, ((S ∩ T).restrict (X ω), (S \ T).restrict (X ω)))) ∧
    entropy (ν.map fun ω => (Z ω, T.restrict (X ω))) =
      entropy (ν.map fun ω => (Z ω, ((S ∩ T).restrict (X ω), (T \ S).restrict (X ω)))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, restrict_union_eq_iff S T]
  · refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, restrict_left_eq_iff S T]
  · refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, restrict_right_eq_iff S T]

/-- Exact coordinate-subset entropy submodularity gap:
`H(X_S) + H(X_T) - H(X_{S ∪ T}) - H(X_{S ∩ T}) = I(X_{S \ T}; X_{T \ S} | X_{S ∩ T})`. -/
theorem entropy_restrict_union_add_inter_eq [DecidableEq ι]
    (P : PMF (∀ i, κ i)) (S T : Finset ι) :
    entropy (P.map S.restrict) + entropy (P.map T.restrict) -
        entropy (P.map (S ∪ T).restrict) - entropy (P.map (S ∩ T).restrict) =
      condMutualInfo (P.map fun x =>
        ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x)) := by
  have hU : entropy (P.map (S ∪ T).restrict) =
      entropy (P.map fun x => ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x)) := by
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    simp only [Prod.mk.injEq, restrict_union_eq_iff S T]
  have hS : entropy (P.map S.restrict) =
      entropy (P.map fun x => ((S ∩ T).restrict x, (S \ T).restrict x)) := by
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    simp only [Prod.mk.injEq, restrict_left_eq_iff S T]
  have hT : entropy (P.map T.restrict) =
      entropy (P.map fun x => ((S ∩ T).restrict x, (T \ S).restrict x)) := by
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    simp only [Prod.mk.injEq, restrict_right_eq_iff S T]
  rw [condMutualInfo_map, ← hU, ← hS, ← hT]

/-- **Shannon entropy of coordinate restrictions is submodular:** `S ↦ H(X_S)` satisfies
`IsSubmodular`. -/
theorem isSubmodular_entropy_map_restrict [DecidableEq ι] (P : PMF (∀ i, κ i)) :
    IsSubmodular (fun S : Finset ι => entropy (P.map S.restrict)) := by
  intro S T
  have heq := entropy_restrict_union_add_inter_eq P S T
  have hnn := condMutualInfo_nonneg
    (P.map fun x => ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x))
  linarith

/-- **Coordinate-subset entropy is monotone:** `S ⊆ T → H(X_S) ≤ H(X_T)`. -/
theorem monotone_entropy_map_restrict (P : PMF (∀ i, κ i)) :
    Monotone (fun S : Finset ι => entropy (P.map S.restrict)) := by
  intro S T hST
  dsimp only
  have hmap : P.map S.restrict = (P.map T.restrict).map (Finset.restrict₂ hST) := by
    rw [PMF.map_comp]
    rfl
  rw [hmap]
  exact entropy_map_le _ _

/-- Exact gap for conditional coordinate-subset entropy submodularity given `Z`:
`H(X_S | Z) + H(X_T | Z) - H(X_{S ∪ T} | Z) - H(X_{S ∩ T} | Z) =`
`I(X_{S \ T}; X_{T \ S} | Z, X_{S ∩ T})`. -/
theorem conditionalEntropy_restrict_union_add_inter_eq [DecidableEq ι] [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) (S T : Finset ι) :
    conditionalEntropy (ν.map fun ω => (Z ω, S.restrict (X ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, T.restrict (X ω))) -
        conditionalEntropy (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω))) -
        conditionalEntropy (ν.map fun ω => (Z ω, (S ∩ T).restrict (X ω))) =
      condMutualInfo (ν.map fun ω =>
        ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) := by
  obtain ⟨eU, eS, eT⟩ := entropy_cond_restrict_reencode ν X Z S T
  have htriple := conditionalEntropy_triple_add_eq ν Z
    (fun ω => (S ∩ T).restrict (X ω))
    (fun ω => (S \ T).restrict (X ω))
    (fun ω => (T \ S).restrict (X ω))
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at htriple ⊢
  rw [eU, eS, eT]
  linarith

/-- **Conditional Shannon entropy of coordinate restrictions is submodular:**
`IsSubmodular (fun S : Finset ι => H(X_S | Z))`. -/
theorem isSubmodular_conditionalEntropy_map_restrict [DecidableEq ι] [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) :
    IsSubmodular (fun S : Finset ι =>
      conditionalEntropy (ν.map fun ω => (Z ω, S.restrict (X ω)))) := by
  intro S T
  have heq := conditionalEntropy_restrict_union_add_inter_eq ν X Z S T
  have hnn := condMutualInfo_nonneg (ν.map fun ω =>
    ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω)))
  linarith

/-- **Conditional coordinate-subset entropy is monotone:** `S ⊆ T → H(X_S | Z) ≤ H(X_T | Z)`. -/
theorem monotone_conditionalEntropy_map_restrict [Finite γ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Z : Ω → γ) :
    Monotone (fun S : Finset ι =>
      conditionalEntropy (ν.map fun ω => (Z ω, S.restrict (X ω)))) := by
  intro S T hST
  dsimp only
  have hcomp : (ν.map fun ω => (Z ω, S.restrict (X ω))) =
      (ν.map fun ω => (Z ω, T.restrict (X ω))).map (Prod.map id (Finset.restrict₂ hST)) := by
    rw [PMF.map_comp]
    rfl
  have hle := entropy_map_le (ν.map fun ω => (Z ω, T.restrict (X ω)))
    (Prod.map id (Finset.restrict₂ hST))
  have hfst : ((ν.map fun ω => (Z ω, T.restrict (X ω))).map
      (Prod.map id (Finset.restrict₂ hST))).map Prod.fst =
      (ν.map fun ω => (Z ω, T.restrict (X ω))).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  rw [conditionalEntropy, conditionalEntropy, hcomp, hfst]
  linarith

/-- **Exact CMI coordinate-subset submodularity/supermodularity identity:**
`I(X_S; Y | Z) + I(X_T; Y | Z) - I(X_{S ∪ T}; Y | Z) - I(X_{S ∩ T}; Y | Z) =`
`I(X_{S \ T}; X_{T \ S} | Z, X_{S ∩ T}) - I(X_{S \ T}; X_{T \ S} | (Z, Y), X_{S ∩ T})`. -/
theorem condMutualInfo_restrict_union_add_inter_eq [DecidableEq ι] [Finite γ] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (Z : Ω → γ) (S T : Finset ι) :
    condMutualInfo (ν.map fun ω => (Z ω, S.restrict (X ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, T.restrict (X ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω), Y ω)) -
        condMutualInfo (ν.map fun ω => (Z ω, (S ∩ T).restrict (X ω), Y ω)) =
      condMutualInfo (ν.map fun ω =>
          ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) -
        condMutualInfo (ν.map fun ω =>
          (((Z ω, Y ω), (S ∩ T).restrict (X ω)),
            (S \ T).restrict (X ω), (T \ S).restrict (X ω))) := by
  have hc (A : Finset ι) :
      condMutualInfo (ν.map fun ω => (Z ω, A.restrict (X ω), Y ω)) =
        conditionalEntropy (ν.map fun ω => (Z ω, A.restrict (X ω))) -
          conditionalEntropy (ν.map fun ω => ((Z ω, Y ω), A.restrict (X ω))) := by
    simp only [condMutualInfo_map, conditionalEntropy, PMF.map_comp, Function.comp_def]
    have eZAY : entropy (ν.map fun ω => (Z ω, A.restrict (X ω), Y ω)) =
        entropy (ν.map fun ω => ((Z ω, Y ω), A.restrict (X ω))) :=
      (entropy_map_eq_of_comp ν
        (F := fun ω => (Z ω, A.restrict (X ω), Y ω))
        (G := fun ω => ((Z ω, Y ω), A.restrict (X ω)))
        (e := fun (z, a, y) => ((z, y), a))
        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
          cases h
          rfl) (fun _ _ => rfl)).symm
    rw [eZAY]
    ring
  rw [hc S, hc T, hc (S ∪ T), hc (S ∩ T)]
  have h1 := conditionalEntropy_restrict_union_add_inter_eq ν X Z S T
  have h2 := conditionalEntropy_restrict_union_add_inter_eq ν X (fun ω => (Z ω, Y ω)) S T
  linarith

/-- **Submodularity of coordinate-subset conditional mutual information:** if coordinates are
conditionally independent across disjoint sets given `(Z, Y, X_{S ∩ T})`, then
`S ↦ I(X_S; Y | Z)` is submodular. -/
theorem isSubmodular_condMutualInfo_restrict [DecidableEq ι] [Finite γ] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (Z : Ω → γ)
    (hind : ∀ S T : Finset ι, condMutualInfo (ν.map fun ω =>
      (((Z ω, Y ω), (S ∩ T).restrict (X ω)),
        (S \ T).restrict (X ω), (T \ S).restrict (X ω))) = 0) :
    IsSubmodular (fun S : Finset ι =>
      condMutualInfo (ν.map fun ω => (Z ω, S.restrict (X ω), Y ω))) := by
  intro S T
  have heq := condMutualInfo_restrict_union_add_inter_eq ν X Y Z S T
  rw [hind S T, sub_zero] at heq
  have hnn := condMutualInfo_nonneg (ν.map fun ω =>
    ((Z ω, (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω)))
  linarith

/-- **Supermodularity of coordinate-subset conditional mutual information:** if `X_{S \ T}` and
`X_{T \ S}` are conditionally independent given `(Z, X_{S ∩ T})`, then
`I(X_S; Y | Z) + I(X_T; Y | Z) ≤ I(X_{S ∪ T}; Y | Z) + I(X_{S ∩ T}; Y | Z)`. -/
theorem condMutualInfo_restrict_supermodular [DecidableEq ι] [Finite γ] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (Z : Ω → γ) (S T : Finset ι)
    (hind : condMutualInfo (ν.map fun ω =>
      ((Z ω, (S ∩ T).restrict (X ω)),
        (S \ T).restrict (X ω), (T \ S).restrict (X ω))) = 0) :
    condMutualInfo (ν.map fun ω => (Z ω, S.restrict (X ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, T.restrict (X ω), Y ω)) ≤
      condMutualInfo (ν.map fun ω => (Z ω, (S ∪ T).restrict (X ω), Y ω)) +
        condMutualInfo (ν.map fun ω => (Z ω, (S ∩ T).restrict (X ω), Y ω)) := by
  have heq := condMutualInfo_restrict_union_add_inter_eq ν X Y Z S T
  rw [hind, zero_sub] at heq
  have hnn := condMutualInfo_nonneg (ν.map fun ω =>
    (((Z ω, Y ω), (S ∩ T).restrict (X ω)),
      (S \ T).restrict (X ω), (T \ S).restrict (X ω)))
  linarith

private lemma pi_map_finset_restrict [Fintype ι] (p : ∀ i, PMF (κ i)) (S : Finset ι) :
    (PMF.pi p).map S.restrict = PMF.pi fun i : ↥S => p i.val := by
  classical
  have h := pi_map_restrict (· ∈ S) p
  have hf : Subtype.fintype (· ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
  rw [hf] at h
  exact h

/-- Under an independent product distribution `PMF.pi p`, the coordinate-subset entropy is
additive: `H(X_S) = ∑ i ∈ S, H(X_i)`. -/
theorem entropy_pi_restrict [Fintype ι] (p : ∀ i, PMF (κ i)) (S : Finset ι) :
    entropy ((PMF.pi p).map S.restrict) = ∑ i ∈ S, entropy (p i) := by
  rw [pi_map_finset_restrict, entropy_pi]
  exact Finset.sum_coe_sort S fun i => entropy (p i)

private lemma condMutualInfo_map_unit [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => ((), A ω, B ω)) =
      mutualInfo (ν.map fun ω => (A ω, B ω)) := by
  rw [condMutualInfo_map, mutualInfo_map,
    entropy_map_eq_of_comp ν (F := A) (G := fun ω => ((), A ω))
      (e := ((), ·)) (Prod.mk_right_injective ()) (fun _ _ => rfl),
    entropy_map_eq_of_comp ν (F := B) (G := fun ω => ((), B ω))
      (e := ((), ·)) (Prod.mk_right_injective ()) (fun _ _ => rfl),
    entropy_map_eq_of_comp ν (F := fun ω => (A ω, B ω)) (G := fun ω => ((), A ω, B ω))
      (e := ((), ·)) (Prod.mk_right_injective ()) (fun _ _ => rfl)]
  have hz : entropy (ν.map fun _ => ()) = 0 :=
    entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ => Subsingleton.elim _ _
  rw [hz, sub_zero]

/-- For independent product coordinates `PMF.pi p`, coordinate-subset mutual information
`S ↦ I(X_S; Y)` is supermodular. -/
theorem mutualInfo_pi_restrict_supermodular [Fintype ι] [DecidableEq ι] [Finite τ]
    (ν : PMF Ω) (X : Ω → ∀ i, κ i) (Y : Ω → τ) (p : ∀ i, PMF (κ i))
    (hX : ν.map X = PMF.pi p) (S T : Finset ι) :
    mutualInfo (ν.map fun ω => (S.restrict (X ω), Y ω)) +
        mutualInfo (ν.map fun ω => (T.restrict (X ω), Y ω)) ≤
      mutualInfo (ν.map fun ω => ((S ∪ T).restrict (X ω), Y ω)) +
        mutualInfo (ν.map fun ω => ((S ∩ T).restrict (X ω), Y ω)) := by
  have hind : condMutualInfo (ν.map fun ω =>
      (((), (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) = 0 := by
    have hmap : ν.map (fun ω =>
        (((), (S ∩ T).restrict (X ω)), (S \ T).restrict (X ω), (T \ S).restrict (X ω))) =
        (PMF.pi p).map (fun x =>
          (((), (S ∩ T).restrict x), (S \ T).restrict x, (T \ S).restrict x)) := by
      rw [← hX, PMF.map_comp]
      rfl
    have heq : condMutualInfo ((PMF.pi p).map fun x =>
        (((), (S ∩ T).restrict x), (S \ T).restrict x, (T \ S).restrict x)) =
        condMutualInfo ((PMF.pi p).map fun x =>
          ((S ∩ T).restrict x, (S \ T).restrict x, (T \ S).restrict x)) :=
      condMutualInfo_map_congr_cond (PMF.pi p)
        (C := fun x => (S ∩ T).restrict x) (C' := fun x => ((), (S ∩ T).restrict x))
        (fun x => (S \ T).restrict x) (fun x => (T \ S).restrict x)
        (e := fun r => ((), r)) (fun _ _ h => congrArg Prod.snd h) (fun _ _ => rfl)
    rw [hmap, heq, ← entropy_restrict_union_add_inter_eq (PMF.pi p) S T,
      entropy_pi_restrict, entropy_pi_restrict, entropy_pi_restrict, entropy_pi_restrict]
    have hadd : ∑ i ∈ S ∪ T, entropy (p i) + ∑ i ∈ S ∩ T, entropy (p i) =
        ∑ i ∈ S, entropy (p i) + ∑ i ∈ T, entropy (p i) :=
      Finset.sum_union_inter
    linarith
  have hsup := condMutualInfo_restrict_supermodular ν X Y (fun _ => ()) S T hind
  simpa only [condMutualInfo_map_unit] using hsup

private lemma sum_powersetCard_erase [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) (k : ℕ) :
    ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j) =
      ((Fintype.card ι - k : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, f S := by
  have hsig : ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j) =
      ∑ x ∈ ((Finset.univ : Finset ι).powersetCard (k + 1)).sigma (fun T => T),
        f (x.1.erase x.2) := by
    rw [Finset.sum_sigma']
  have hbij :
      ∑ x ∈ ((Finset.univ : Finset ι).powersetCard (k + 1)).sigma (fun T => T),
          f (x.1.erase x.2) =
        ∑ y ∈ ((Finset.univ : Finset ι).powersetCard k).sigma (fun S => Finset.univ \ S),
          f y.1 := by
    refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun q => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨T, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        not_false_eq_true, and_true] at hp ⊢
      rw [Finset.card_erase_of_mem hp.2]
      omega
    · rintro ⟨S, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ] at hq ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1], Finset.mem_insert_self j S⟩
    · rintro ⟨T, j⟩ hp
      simp only [Finset.mem_sigma] at hp
      exact Sigma.ext (Finset.insert_erase hp.2) (heq_of_eq rfl)
    · rintro ⟨S, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_sdiff] at hq
      exact Sigma.ext (Finset.erase_insert hq.2.2) (heq_of_eq rfl)
  have hsig2 :
      ∑ y ∈ ((Finset.univ : Finset ι).powersetCard k).sigma (fun S => Finset.univ \ S),
          f y.1 =
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∑ _j ∈ Finset.univ \ S, f S :=
    (Finset.sum_sigma' (s := (Finset.univ : Finset ι).powersetCard k)
      (t := fun S => Finset.univ \ S) (f := fun S _ => f S)).symm
  rw [hsig, hbij, hsig2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : (Finset.univ \ S).card = Fintype.card ι - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      (Finset.mem_powersetCard.mp hS).2]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]

private lemma han_term_le [Finite ι] [DecidableEq ι] (P : PMF (∀ i, κ i)) {k : ℕ}
    {T : Finset ι} (hT : T.card = k + 1) :
    (k : ℝ) * entropy (P.map T.restrict) ≤ ∑ j ∈ T, entropy (P.map (T.erase j).restrict) := by
  let _ := Fintype.ofFinite ι
  let Q : PMF (∀ i : ↥T, κ i) := P.map T.restrict
  have hcov : ∀ i : ↥T, k ≤ (Finset.univ.filter fun j : ↥T => i ∈ Finset.univ.erase j).card := by
    intro i
    have hf : (Finset.univ.filter fun j : ↥T => i ∈ Finset.univ.erase j) =
        Finset.univ.erase i := by
      ext j
      simp [eq_comm]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe,
      hT]
    omega
  have hshearer := mul_entropy_le_sum_entropy_map_restrict Q
    (fun j : ↥T => Finset.univ.erase j) hcov
  have hcongr (j : ↥T) :
      entropy (Q.map (Finset.univ.erase j).restrict) =
        entropy (P.map (T.erase j.val).restrict) := by
    let e : ↥(Finset.univ.erase j) ≃ ↥(T.erase j.val) :=
      { toFun := fun ⟨⟨x, hxT⟩, hxj⟩ => ⟨x, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hxj).1 (Subtype.ext h), hxT⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, Finset.erase_subset _ _ hx⟩,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hmap : Q.map (Finset.univ.erase j).restrict =
        (P.map (T.erase j.val).restrict).map (fun y x => y (e x)) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hmap]
    exact entropy_map_of_injective _ fun y₁ y₂ hy => funext fun x => congrFun hy (e.symm x)
  simp_rw [hcongr] at hshearer
  rwa [← Finset.sum_coe_sort T fun j => entropy (P.map (T.erase j).restrict)]

/-- **Full Han's inequality chain ([CoverThomas2006], Theorem 17.6.1):** for `1 ≤ k` and
`k + 1 ≤ |ι|`, the average per-coordinate entropy over size-`(k + 1)` subsets is at most that
over size-`k` subsets. -/
theorem han_chain_powersetCard [Fintype ι] (P : PMF (∀ i, κ i)) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card ι) :
    (∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), entropy (P.map T.restrict)) /
        ((k + 1 : ℝ) * (Nat.choose (Fintype.card ι) (k + 1) : ℝ)) ≤
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard k, entropy (P.map S.restrict)) /
        ((k : ℝ) * (Nat.choose (Fintype.card ι) k : ℝ)) := by
  classical
  have hsum_le :
      (k : ℝ) * ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), entropy (P.map T.restrict) ≤
        ((Fintype.card ι - k : ℕ) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, entropy (P.map S.restrict) := by
    rw [Finset.mul_sum, ← sum_powersetCard_erase (fun A => entropy (P.map A.restrict)) k]
    exact Finset.sum_le_sum fun T hT => han_term_le P (Finset.mem_powersetCard.mp hT).2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk_pos : (0 : ℝ) < (Fintype.card ι - k : ℕ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - k)
  have hch_k : (0 : ℝ) < Nat.choose (Fintype.card ι) k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ Fintype.card ι)
  have hid : (k + 1 : ℝ) * (Nat.choose (Fintype.card ι) (k + 1) : ℝ) =
      ((Fintype.card ι - k : ℕ) : ℝ) * (Nat.choose (Fintype.card ι) k : ℝ) := by
    have hnat : (k + 1) * Nat.choose (Fintype.card ι) (k + 1) =
        (Fintype.card ι - k) * Nat.choose (Fintype.card ι) k := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    exact_mod_cast hnat
  rw [hid, div_le_div_iff₀ (mul_pos hnk_pos hch_k) (mul_pos hk_pos hch_k)]
  nlinarith

end SubsetSubmodularity

/-! ### 3. Finite-group quotient, `𝔽₂` linear-functional subspace, and sumset submodularity -/

section FiniteGroupAndF2

private lemma entropy_quotient_pair_eq {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) {A B : AddSubgroup G} (hAB : A ≤ B) :
    entropy (P.map fun x => (QuotientAddGroup.mk' B x, QuotientAddGroup.mk' A x)) =
      entropy (P.map (QuotientAddGroup.mk' A)) := by
  refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
  simp only [Prod.mk.injEq, and_iff_right_iff_imp]
  intro hxy
  rw [QuotientAddGroup.mk'_eq_mk'] at hxy ⊢
  rcases hxy with ⟨z, hz, rfl⟩
  exact ⟨z, hAB hz, rfl⟩

/-- Exact subgroup-quotient submodularity gap for any finite additive commutative group `G` and
subgroups `U, W : AddSubgroup G`:
`H(X mod U) + H(X mod W) - H(X mod (U ⊓ W)) - H(X mod (U ⊔ W)) =`
`I(X mod U; X mod W | X mod (U ⊔ W))`. -/
theorem entropy_quotient_union_add_inter_eq {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) (U W : AddSubgroup G) :
    entropy (P.map (QuotientAddGroup.mk' U)) + entropy (P.map (QuotientAddGroup.mk' W)) -
        entropy (P.map (QuotientAddGroup.mk' (U ⊓ W))) -
        entropy (P.map (QuotientAddGroup.mk' (U ⊔ W))) =
      condMutualInfo (P.map fun x =>
        (QuotientAddGroup.mk' (U ⊔ W) x, QuotientAddGroup.mk' U x, QuotientAddGroup.mk' W x)) := by
  have hU := entropy_quotient_pair_eq P (le_sup_left : U ≤ U ⊔ W)
  have hW := entropy_quotient_pair_eq P (le_sup_right : W ≤ U ⊔ W)
  have hUW : entropy (P.map fun x =>
      (QuotientAddGroup.mk' (U ⊔ W) x, QuotientAddGroup.mk' U x, QuotientAddGroup.mk' W x)) =
      entropy (P.map (QuotientAddGroup.mk' (U ⊓ W))) := by
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    simp only [Prod.mk.injEq, QuotientAddGroup.mk'_eq_mk']
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, w, hw, h⟩
      refine ⟨u, AddSubgroup.mem_inf.mpr ⟨hu, ?_⟩, rfl⟩
      rw [← add_left_cancel h]
      exact hw
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzU, hzW⟩ := AddSubgroup.mem_inf.mp hz
      exact ⟨⟨z, AddSubgroup.mem_sup_left hzU, rfl⟩, ⟨z, hzU, rfl⟩, ⟨z, hzW, rfl⟩⟩
  rw [condMutualInfo_map, hU, hW, hUW]

/-- **Quotient-projection submodularity** over any finite additive commutative group:
`H(X mod (U ⊓ W)) + H(X mod (U ⊔ W)) ≤ H(X mod U) + H(X mod W)`. -/
theorem entropy_quotient_submodular {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) (U W : AddSubgroup G) :
    entropy (P.map (QuotientAddGroup.mk' (U ⊓ W))) +
        entropy (P.map (QuotientAddGroup.mk' (U ⊔ W))) ≤
      entropy (P.map (QuotientAddGroup.mk' U)) + entropy (P.map (QuotientAddGroup.mk' W)) := by
  have heq := entropy_quotient_union_add_inter_eq P U W
  have hnn := condMutualInfo_nonneg (P.map fun x =>
    (QuotientAddGroup.mk' (U ⊔ W) x, QuotientAddGroup.mk' U x, QuotientAddGroup.mk' W x))
  linarith

/-- Quotient-projection entropy is antitone in the subgroup:
`U ≤ W → H(X mod W) ≤ H(X mod U)`. -/
theorem entropy_quotient_antitone {G : Type*} [AddCommGroup G] [Finite G]
    (P : PMF G) {U W : AddSubgroup G} (hUW : U ≤ W) :
    entropy (P.map (QuotientAddGroup.mk' W)) ≤ entropy (P.map (QuotientAddGroup.mk' U)) := by
  let q : G ⧸ U →+ G ⧸ W := QuotientAddGroup.map U W (AddMonoidHom.id G) hUW
  have hcomp : P.map (QuotientAddGroup.mk' W) = (P.map (QuotientAddGroup.mk' U)).map q := by
    rw [PMF.map_comp]
    exact congrArg P.map
      (funext fun x => (QuotientAddGroup.map_mk' U W (AddMonoidHom.id G) hUW x).symm)
  rw [hcomp]
  exact entropy_map_le _ _

private lemma entropy_cond_quotient_pair_eq {G : Type*} [AddCommGroup G] [Finite G] [Finite γ]
    (ν : PMF Ω) (X : Ω → G) (Z : Ω → γ) {A B : AddSubgroup G} (hAB : A ≤ B) :
    entropy (ν.map fun ω => (Z ω, (QuotientAddGroup.mk' B (X ω), QuotientAddGroup.mk' A (X ω)))) =
      entropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' A (X ω))) := by
  refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
  simp only [Prod.mk.injEq, QuotientAddGroup.mk'_eq_mk']
  exact ⟨fun ⟨hz, _, hA⟩ => ⟨hz, hA⟩,
    fun ⟨hz, z, hzA, h⟩ => ⟨hz, ⟨z, hAB hzA, h⟩, ⟨z, hzA, h⟩⟩⟩

/-- Conditional quotient-projection submodularity given side information `Z`:
`H(X mod (U ⊓ W) | Z) + H(X mod (U ⊔ W) | Z) ≤ H(X mod U | Z) + H(X mod W | Z)`. -/
theorem conditionalEntropy_quotient_submodular {G : Type*} [AddCommGroup G] [Finite G] [Finite γ]
    (ν : PMF Ω) (X : Ω → G) (Z : Ω → γ) (U W : AddSubgroup G) :
    conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' (U ⊓ W) (X ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' (U ⊔ W) (X ω))) ≤
      conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' U (X ω))) +
        conditionalEntropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' W (X ω))) := by
  have hU := entropy_cond_quotient_pair_eq ν X Z (le_sup_left : U ≤ U ⊔ W)
  have hW := entropy_cond_quotient_pair_eq ν X Z (le_sup_right : W ≤ U ⊔ W)
  have hUW : entropy (ν.map fun ω =>
      (Z ω, (QuotientAddGroup.mk' (U ⊔ W) (X ω),
        QuotientAddGroup.mk' U (X ω), QuotientAddGroup.mk' W (X ω)))) =
      entropy (ν.map fun ω => (Z ω, QuotientAddGroup.mk' (U ⊓ W) (X ω))) := by
    refine entropy_map_eq_of_eq_iff ν _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq, QuotientAddGroup.mk'_eq_mk']
    constructor
    · rintro ⟨hz, _, ⟨u, hu, h1⟩, ⟨w, hw, h2⟩⟩
      have huw : u = w := add_left_cancel (h1.trans h2.symm)
      exact ⟨hz, u, AddSubgroup.mem_inf.mpr ⟨hu, huw ▸ hw⟩, h1⟩
    · rintro ⟨hz, z, hzI, h⟩
      obtain ⟨hzU, hzW⟩ := AddSubgroup.mem_inf.mp hzI
      exact ⟨hz, ⟨z, AddSubgroup.mem_sup_left hzU, h⟩, ⟨z, hzU, h⟩, ⟨z, hzW, h⟩⟩
  have htriple := conditionalEntropy_triple_add_le ν Z
    (fun ω => QuotientAddGroup.mk' (U ⊔ W) (X ω))
    (fun ω => QuotientAddGroup.mk' U (X ω))
    (fun ω => QuotientAddGroup.mk' W (X ω))
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at htriple ⊢
  rw [hU, hW, hUW] at htriple
  exact htriple

/-- Evaluation of a vector `x : ι → ZMod 2` on linear functionals in a subspace
`V : Submodule (ZMod 2) (ι → ZMod 2)`. -/
@[expose] def dualProj {ι : Type*} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
    (x : ι → ZMod 2) : V → ZMod 2 :=
  fun v => v.val ⬝ᵥ x

/-- `Bool`-bilinear evaluation of `x : ι → Bool` on linear functionals in a `Bool`-submodule
`V : Submodule Bool (ι → Bool)`. -/
@[expose] def boolDualProj {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool))
    (x : ι → Bool) : V → Bool :=
  fun v => v.val ⬝ᵥ x

private theorem orthogonal_sup_eq {K ι : Type*} [CommRing K] [Fintype ι]
    (V W : Submodule K (ι → K)) :
    orthogonal (V ⊔ W) = orthogonal V ⊓ orthogonal W := by
  ext y
  simp only [mem_orthogonal, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx),
      fun x hx => h x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hV, hW⟩ x hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_dotProduct, hV v hv, hW w hw, add_zero]

private theorem orthogonal_inf_eq {K ι : Type*} [Field K] [Fintype ι]
    (V W : Submodule K (ι → K)) :
    orthogonal (V ⊓ W) = orthogonal V ⊔ orthogonal W := by
  have h := congrArg orthogonal (orthogonal_sup_eq (orthogonal V) (orthogonal W))
  rw [orthogonal_orthogonal, orthogonal_orthogonal, orthogonal_orthogonal] at h
  exact h.symm

private theorem entropy_dualProj_eq_quotient {ι : Type*} [Fintype ι]
    (P : PMF (ι → ZMod 2)) (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy (P.map (dualProj V)) =
      entropy (P.map (QuotientAddGroup.mk' (orthogonal V).toAddSubgroup)) := by
  refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
  rw [QuotientAddGroup.mk'_eq_mk', funext_iff]
  simp only [dualProj, Subtype.forall]
  change (∀ a ∈ V, a ⬝ᵥ x = a ⬝ᵥ y) ↔ ∃ z ∈ orthogonal V, x + z = y
  simp only [mem_orthogonal]
  constructor
  · intro h
    refine ⟨y - x, fun v hv => ?_, add_sub_cancel x y⟩
    rw [dotProduct_sub, h v hv, sub_self]
  · rintro ⟨z, hz, rfl⟩ v hv
    rw [dotProduct_add, hz v hv, add_zero]

private lemma natCard_quotient_orthogonal {ι : Type*} [Fintype ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card ((ι → ZMod 2) ⧸ (orthogonal V).toAddSubgroup) =
      2 ^ Module.finrank (ZMod 2) V := by
  have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (orthogonal V).toAddSubgroup
  have hO : Nat.card ↥(orthogonal V).toAddSubgroup =
      2 ^ Module.finrank (ZMod 2) (orthogonal V) := by
    change Nat.card ↥(orthogonal V) = 2 ^ Module.finrank (ZMod 2) (orthogonal V)
    simpa only [Nat.card_zmod] using
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := orthogonal V)
  have hG : Nat.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ι → ZMod 2)
    rwa [Nat.card_zmod, Module.finrank_fintype_fun_eq_card] at hpow
  have hpow : (2 : ℕ) ^ Fintype.card ι =
      2 ^ Module.finrank (ZMod 2) (orthogonal V) * 2 ^ Module.finrank (ZMod 2) V := by
    rw [← pow_add, finrank_orthogonal_add_finrank V]
  rw [hG, hO, hpow] at hmul
  rw [mul_comm] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul.symm

/-- **Subspace rank cap on `𝔽₂^ι`:** `H(dualProj V X) ≤ dim V`. -/
theorem entropy_map_dualProj_le_finrank {ι : Type*} [Fintype ι]
    (P : PMF (ι → ZMod 2)) (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy (P.map (dualProj V)) ≤ (Module.finrank (ZMod 2) V : ℝ) := by
  rw [entropy_dualProj_eq_quotient]
  let Q := (ι → ZMod 2) ⧸ (orthogonal V).toAddSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  have hle := @entropy_le_log_card Q _ (P.map (QuotientAddGroup.mk' (orthogonal V).toAddSubgroup))
  rw [Fintype.card_eq_nat_card, natCard_quotient_orthogonal V] at hle
  push_cast at hle
  rwa [Real.logb_two_pow] at hle

private lemma map_uniformOfFintype_quotient_mk' {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype (G ⧸ H)] :
    (PMF.uniformOfFintype G).map (QuotientAddGroup.mk' H) = PMF.uniformOfFintype (G ⧸ H) := by
  classical
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  ext q
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective H q
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  have hcond : ∀ x : G,
      (QuotientAddGroup.mk' H x₀ = QuotientAddGroup.mk' H x) ↔ x - x₀ ∈ H := fun x => by
    rw [QuotientAddGroup.mk'_eq_mk']
    exact ⟨fun ⟨z, hz, h⟩ => by
        rw [← h, add_sub_cancel_left]
        exact hz,
      fun hz => ⟨x - x₀, hz, add_sub_cancel x₀ x⟩⟩
  have hcard_filt : (Finset.univ.filter fun x : G => x - x₀ ∈ H).card = Fintype.card ↥H := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x - x₀, (Finset.mem_filter.mp hx).2⟩
        invFun := fun ⟨z, hz⟩ => ⟨x₀ + z, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [add_sub_cancel_left] using hz⟩⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (add_sub_cancel x₀ x)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (add_sub_cancel_left x₀ z) }
  simp_rw [PMF.uniformOfFintype_apply, hcond]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_filt]
  have hmul : Fintype.card (G ⧸ H) * Fintype.card ↥H = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm
  have hq0 : (Fintype.card (G ⧸ H) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ho0 : (Fintype.card ↥H : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← hmul, Nat.cast_mul, ENNReal.mul_inv (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_left_comm, ENNReal.mul_inv_cancel ho0 (ENNReal.natCast_ne_top _), mul_one]

/-- **Uniform distribution achieves exact subspace dimension on `𝔽₂^ι`:**
`H(dualProj V U_{𝔽₂^ι}) = dim V`. -/
theorem entropy_map_dualProj_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy ((PMF.uniformOfFintype (ι → ZMod 2)).map (dualProj V)) =
      (Module.finrank (ZMod 2) V : ℝ) := by
  classical
  rw [entropy_dualProj_eq_quotient]
  let Q := (ι → ZMod 2) ⧸ (orthogonal V).toAddSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Nonempty Q := ⟨QuotientAddGroup.mk 0⟩
  rw [map_uniformOfFintype_quotient_mk' (orthogonal V).toAddSubgroup, entropy_uniform,
    Fintype.card_eq_nat_card, natCard_quotient_orthogonal V]
  push_cast
  exact Real.logb_two_pow _

/-- Monotonicity of subspace dual-projection entropy on `𝔽₂^ι`:
`V ≤ W → H(dualProj V X) ≤ H(dualProj W X)`. -/
theorem entropy_map_dualProj_mono {ι : Type*} [Fintype ι] (P : PMF (ι → ZMod 2))
    {V W : Submodule (ZMod 2) (ι → ZMod 2)} (hVW : V ≤ W) :
    entropy (P.map (dualProj V)) ≤ entropy (P.map (dualProj W)) := by
  rw [entropy_dualProj_eq_quotient, entropy_dualProj_eq_quotient]
  exact entropy_quotient_antitone P
    (show (orthogonal W).toAddSubgroup ≤ (orthogonal V).toAddSubgroup from
      fun y hy => mem_orthogonal.mpr fun x hx => mem_orthogonal.mp hy x (hVW hx))

/-- **Subspace-lattice submodularity on `𝔽₂^ι`:**
`H(dualProj (V ⊔ W) X) + H(dualProj (V ⊓ W) X) ≤ H(dualProj V X) + H(dualProj W X)`. -/
theorem entropy_map_dualProj_submodular {ι : Type*} [Fintype ι] (P : PMF (ι → ZMod 2))
    (V W : Submodule (ZMod 2) (ι → ZMod 2)) :
    entropy (P.map (dualProj (V ⊔ W))) + entropy (P.map (dualProj (V ⊓ W))) ≤
      entropy (P.map (dualProj V)) + entropy (P.map (dualProj W)) := by
  rw [entropy_dualProj_eq_quotient P (V ⊔ W), entropy_dualProj_eq_quotient P (V ⊓ W),
    entropy_dualProj_eq_quotient P V, entropy_dualProj_eq_quotient P W]
  have hsup : (orthogonal (V ⊔ W)).toAddSubgroup =
      (orthogonal V).toAddSubgroup ⊓ (orthogonal W).toAddSubgroup :=
    congrArg Submodule.toAddSubgroup (orthogonal_sup_eq V W)
  have hinf : (orthogonal (V ⊓ W)).toAddSubgroup =
      (orthogonal V).toAddSubgroup ⊔ (orthogonal W).toAddSubgroup := by
    ext y
    change y ∈ orthogonal (V ⊓ W) ↔
      y ∈ (orthogonal V).toAddSubgroup ⊔ (orthogonal W).toAddSubgroup
    rw [orthogonal_inf_eq, Submodule.mem_sup, AddSubgroup.mem_sup]
    rfl
  rw [hsup, hinf]
  exact entropy_quotient_submodular P (orthogonal V).toAddSubgroup (orthogonal W).toAddSubgroup

private theorem entropy_boolDualProj_eq_dualProj {ι : Type*} [Fintype ι]
    (P : PMF (ι → Bool)) (V : Submodule Bool (ι → Bool)) :
    entropy (P.map (boolDualProj V)) =
      entropy ((P.map (toZModSpace ι)).map (dualProj (submoduleZModIso ι V))) := by
  rw [PMF.map_comp]
  refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
  simp only [funext_iff, boolDualProj, dualProj, Function.comp_apply, Subtype.forall,
    mem_submoduleZModIso]
  constructor
  · intro h z hz
    have h' := h _ hz
    have hv := toZModSpace_dotProduct ((toZModSpace ι).symm z) x
    have hw := toZModSpace_dotProduct ((toZModSpace ι).symm z) y
    rw [(toZModSpace ι).apply_symm_apply] at hv hw
    rw [hv, hw, h']
  · intro h v hv
    have hmem : toZModSpace ι v ∈ submoduleZModIso ι V :=
      toZModSpace_mem_submoduleZModIso.mpr hv
    have h' := h (toZModSpace ι v) (mem_submoduleZModIso.mp hmem)
    rw [toZModSpace_dotProduct, toZModSpace_dotProduct] at h'
    exact bitEquiv.symm.injective h'

/-- **`ι → Bool` (`𝔽₂^ι`) subspace rank cap:** `H(boolDualProj V X) ≤ dim Bool V`. -/
theorem entropy_map_boolDualProj_le_finrank {ι : Type*} [Fintype ι]
    (P : PMF (ι → Bool)) (V : Submodule Bool (ι → Bool)) :
    entropy (P.map (boolDualProj V)) ≤ (Module.finrank Bool V : ℝ) := by
  rw [entropy_boolDualProj_eq_dualProj, ← finrank_submoduleZModIso V]
  exact entropy_map_dualProj_le_finrank _ _

/-- **`ι → Bool` (`𝔽₂^ι`) subspace-lattice submodularity:**
`H(boolDualProj (V ⊔ W) X) + H(boolDualProj (V ⊓ W) X) ≤`
`H(boolDualProj V X) + H(boolDualProj W X)`. -/
theorem entropy_map_boolDualProj_submodular {ι : Type*} [Fintype ι]
    (P : PMF (ι → Bool)) (V W : Submodule Bool (ι → Bool)) :
    entropy (P.map (boolDualProj (V ⊔ W))) + entropy (P.map (boolDualProj (V ⊓ W))) ≤
      entropy (P.map (boolDualProj V)) + entropy (P.map (boolDualProj W)) := by
  rw [entropy_boolDualProj_eq_dualProj P (V ⊔ W), entropy_boolDualProj_eq_dualProj P (V ⊓ W),
    entropy_boolDualProj_eq_dualProj P V, entropy_boolDualProj_eq_dualProj P W,
    OrderIso.map_sup, OrderIso.map_inf]
  exact entropy_map_dualProj_submodular _ _ _

/-- **Matrix-rank entropy bound over `𝔽₂`:** for any `A : Matrix κ ι (ZMod 2)`,
`H(A *ᵥ X) ≤ A.rank`. -/
theorem entropy_map_mulVecLin_le_rank {κ ι : Type*} [Finite κ] [Fintype ι]
    (P : PMF (ι → ZMod 2)) (A : Matrix κ ι (ZMod 2)) :
    entropy (P.map A.mulVecLin) ≤ (A.rank : ℝ) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let V := LinearMap.range A.transpose.mulVecLin
  have heq : entropy (P.map A.mulVecLin) = entropy (P.map (dualProj V)) := by
    rw [entropy_dualProj_eq_quotient]
    refine entropy_map_eq_of_eq_iff P _ _ fun x y => ?_
    rw [QuotientAddGroup.mk'_eq_mk']
    change A.mulVecLin x = A.mulVecLin y ↔ ∃ z ∈ orthogonal V, x + z = y
    rw [orthogonal_range_transpose_mulVecLin]
    constructor
    · intro hxy
      exact ⟨y - x, by simp [LinearMap.mem_ker, map_sub, hxy], add_sub_cancel x y⟩
    · rintro ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker] at hz
      simp [map_add, hz]
  have hrank : Module.finrank (ZMod 2) V = A.rank := by
    dsimp only [V]
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  rw [heq, ← hrank]
  exact entropy_map_dualProj_le_finrank P V

private theorem entropy_add_three_triple {G : Type*} [AddCommGroup G] [Finite G]
    (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => (x + y + z, x + y, x + z)) =
      entropy p + entropy q + entropy r := by
  intro ν
  have hXYZ : entropy ν = entropy p + entropy q + entropy r := by
    have hprod : ν = p.bind fun x => (q.bind fun y => r.map (y, ·)).map (x, ·) := by
      simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hprod, entropy_prod, entropy_prod]
    ring
  have hinj : Function.Injective
      (fun t : G × G × G => (t.1 + t.2.1 + t.2.2, t.1 + t.2.1, t.1 + t.2.2)) := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hsum, h12, h13⟩
    have hz : z₁ = z₂ := by
      simpa [add_sub_cancel_left] using congrArg₂ (· - ·) hsum h12
    have hy : y₁ = y₂ := by
      have hsub := congrArg₂ (· - ·) hsum h13
      have hx1 : x₁ + y₁ + z₁ - (x₁ + z₁) = y₁ := by abel
      have hx2 : x₂ + y₂ + z₂ - (x₂ + z₂) = y₂ := by abel
      rwa [hx1, hx2] at hsub
    have hx : x₁ = x₂ := by
      simpa [hy, add_sub_cancel_right] using congrArg (· - y₁) h12
    exact Prod.ext hx (Prod.ext hy hz)
  rw [entropy_map_of_injective ν hinj, hXYZ]

private theorem entropy_add_three_pair_left {G : Type*} [AddCommGroup G] [Finite G]
    (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => (x + y + z, x + y)) =
      entropy (ν.map fun (x, y, _) => x + y) + entropy r := by
  intro ν
  have hbij : entropy (ν.map fun (x, y, z) => (x + y + z, x + y)) =
      entropy (ν.map fun (x, y, z) => (x + y, z)) := by
    refine entropy_map_eq_of_eq_iff ν _ _ fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hsum, h12⟩
      refine ⟨h12, ?_⟩
      simpa [add_sub_cancel_left] using congrArg₂ (· - ·) hsum h12
    · rintro ⟨h12, rfl⟩
      exact ⟨congrArg (· + z₁) h12, h12⟩
  have hind : ν.map (fun (x, y, z) => (x + y, z)) =
      (ν.map fun (x, y, _) => x + y).bind fun u => r.map (u, ·) := by
    simp only [ν, PMF.map_bind, PMF.bind_bind, PMF.map_comp, Function.comp_def]
    refine congrArg p.bind (funext fun x => congrArg q.bind (funext fun y => ?_))
    rw [PMF.bind_map, Function.comp_def, PMF.bind_const]
  rw [hbij, hind, entropy_prod]

private theorem entropy_add_three_pair_right {G : Type*} [AddCommGroup G] [Finite G]
    (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => (x + y + z, x + z)) =
      entropy (ν.map fun (x, _, z) => x + z) + entropy q := by
  intro ν
  have hbij : entropy (ν.map fun (x, y, z) => (x + y + z, x + z)) =
      entropy (ν.map fun (x, y, z) => (x + z, y)) := by
    refine entropy_map_eq_of_eq_iff ν _ _ fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hsum, h13⟩
      refine ⟨h13, ?_⟩
      have hsub := congrArg₂ (· - ·) hsum h13
      have hx1 : x₁ + y₁ + z₁ - (x₁ + z₁) = y₁ := by abel
      have hx2 : x₂ + y₂ + z₂ - (x₂ + z₂) = y₂ := by abel
      rwa [hx1, hx2] at hsub
    · rintro ⟨h13, rfl⟩
      have hs1 : x₁ + y₁ + z₁ = (x₁ + z₁) + y₁ := by abel
      have hs2 : x₂ + y₁ + z₂ = (x₂ + z₂) + y₁ := by abel
      rw [hs1, hs2, h13]
      exact ⟨rfl, rfl⟩
  have hind : ν.map (fun (x, y, z) => (x + z, y)) =
      (ν.map fun (x, _, z) => x + z).bind fun u => q.map (u, ·) := by
    have hlhs : ν.map (fun (x, y, z) => (x + z, y)) =
        p.bind fun x => r.bind fun z => q.map fun y => (x + z, y) := by
      simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg p.bind (funext fun x => ?_)
      exact PMF.bind_comm q r (fun y z => PMF.pure (x + z, y))
    have hmrg : ν.map (fun (x, _, z) => x + z) = p.bind fun x => r.map fun z => x + z := by
      simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
      exact congrArg p.bind (funext fun x => PMF.bind_const q _)
    rw [hlhs, hmrg, PMF.bind_bind]
    refine congrArg p.bind (funext fun x => ?_)
    rw [PMF.bind_map]
    rfl
  rw [hbij, hind, entropy_prod]

/-- **Madiman's sumset entropy submodularity** [Madiman2008] over any finite additive commutative
group: for independent `X ~ p`, `Y ~ q`, `Z ~ r`,
`H(X + Y + Z) + H(X) ≤ H(X + Y) + H(X + Z)`. -/
theorem entropy_add_three_le {G : Type*} [AddCommGroup G] [Finite G] (p q r : PMF G) :
    let ν := p.bind fun x => q.bind fun y => r.map fun z => (x, y, z)
    entropy (ν.map fun (x, y, z) => x + y + z) + entropy p ≤
      entropy (ν.map fun (x, y, _) => x + y) + entropy (ν.map fun (x, _, z) => x + z) := by
  intro ν
  have htri := entropy_triple_add_le ν
    (fun (x, y, z) => x + y + z) (fun (x, y, _) => x + y) (fun (x, _, z) => x + z)
  have eABC : (fun ω : G × G × G => ((fun (x, y, z) => x + y + z) ω,
      (fun (x, y, _) => x + y) ω, (fun (x, _, z) => x + z) ω)) =
      fun (x, y, z) => (x + y + z, x + y, x + z) := funext fun ⟨_, _, _⟩ => rfl
  have eAB : (fun ω : G × G × G => ((fun (x, y, z) => x + y + z) ω, (fun (x, y, _) => x + y) ω)) =
      fun (x, y, z) => (x + y + z, x + y) := funext fun ⟨_, _, _⟩ => rfl
  have eAC : (fun ω : G × G × G => ((fun (x, y, z) => x + y + z) ω, (fun (x, _, z) => x + z) ω)) =
      fun (x, y, z) => (x + y + z, x + z) := funext fun ⟨_, _, _⟩ => rfl
  rw [eABC, eAB, eAC] at htri
  have h123 := entropy_add_three_triple p q r
  have hAB := entropy_add_three_pair_left p q r
  have hAC := entropy_add_three_pair_right p q r
  linarith

private theorem pi_map_disjoint_restrict_prod {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] (p : ∀ i, PMF (κ i))
    {A B : Finset ι} (hdisj : Disjoint A B) :
    (PMF.pi p).map (fun x => (A.restrict x, B.restrict x)) =
      ((PMF.pi p).map A.restrict).bind fun a => ((PMF.pi p).map B.restrict).map (a, ·) := by
  classical
  let inj : ↥B → {i : ι // i ∉ A} := fun j => ⟨j.val, Finset.disjoint_right.mp hdisj j.property⟩
  have hinj : Function.Injective inj :=
    fun _ _ h => Subtype.ext (congrArg (fun x : {i : ι // i ∉ A} => x.val) h)
  let proj : (∀ i : {i // i ∉ A}, κ i) → (∀ j : ↥B, κ j) := fun b j => b (inj j)
  have hsplit := congrArg (PMF.map (Prod.map id proj))
    (pi_map_piEquivPiSubtypeProd (· ∈ A) p)
  have hL : ((PMF.pi p).map (Equiv.piEquivPiSubtypeProd (· ∈ A) κ)).map (Prod.map id proj) =
      (PMF.pi p).map (fun x => (A.restrict x, B.restrict x)) := by
    rw [PMF.map_comp]
    rfl
  have hproj : (PMF.pi fun i : {i // i ∉ A} => p i.val).map proj =
      PMF.pi fun j : ↥B => p j.val :=
    pi_map_comp_injective (fun i : {i // i ∉ A} => p i.val) hinj
  have hA : (PMF.pi p).map A.restrict =
      @PMF.pi ↥A (Subtype.fintype (· ∈ A)) _ _ (fun i => p i.val) :=
    pi_map_restrict (· ∈ A) p
  rw [hL] at hsplit
  rw [hsplit, hA, pi_map_finset_restrict p B, PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  have hcomp : ((PMF.pi fun i : {i // i ∉ A} => p i.val).map (a, ·)).map (Prod.map id proj) =
      ((PMF.pi fun i : {i // i ∉ A} => p i.val).map proj).map (a, ·) := by
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hcomp, hproj]

private theorem pi_map_disjoint_fun {ι α' β' : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] (p : ∀ i, PMF (κ i))
    {A B : Finset ι} (hdisj : Disjoint A B)
    (f : (∀ i : ↥A, κ i) → α') (g : (∀ i : ↥B, κ i) → β') :
    (PMF.pi p).map (fun x => (f (A.restrict x), g (B.restrict x))) =
      ((PMF.pi p).map fun x => f (A.restrict x)).bind fun a =>
        ((PMF.pi p).map fun x => g (B.restrict x)).map (a, ·) := by
  have h1 := congrArg (PMF.map (Prod.map f g)) (pi_map_disjoint_restrict_prod p hdisj)
  have hL : ((PMF.pi p).map fun x => (A.restrict x, B.restrict x)).map (Prod.map f g) =
      (PMF.pi p).map (fun x => (f (A.restrict x), g (B.restrict x))) := by
    rw [PMF.map_comp]
    rfl
  have hR : (((PMF.pi p).map A.restrict).bind fun a =>
      ((PMF.pi p).map B.restrict).map (a, ·)).map (Prod.map f g) =
      ((PMF.pi p).map fun x => f (A.restrict x)).bind fun a =>
        ((PMF.pi p).map fun x => g (B.restrict x)).map (a, ·) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map]
    rfl
  exact hL.symm.trans (h1.trans hR)

private theorem pi_map_tri_sum {ι G : Type*} [Fintype ι]
    [AddCommGroup G] [Finite G] (p : ι → PMF G) (A B C : Finset ι)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    let qA := (PMF.pi p).map fun x : ι → G => ∑ i ∈ A, x i
    let qB := (PMF.pi p).map fun x : ι → G => ∑ i ∈ B, x i
    let qC := (PMF.pi p).map fun x : ι → G => ∑ i ∈ C, x i
    (PMF.pi p).map (fun x : ι → G => (∑ i ∈ A, x i, ∑ i ∈ B, x i, ∑ i ∈ C, x i)) =
      qA.bind fun a => qB.bind fun b => qC.map fun c => (a, b, c) := by
  classical
  intro qA qB qC
  let fSum (S : Finset ι) (z : ↥S → G) : G := ∑ i : ↥S, z i
  have hfSum (S : Finset ι) (x : ι → G) : fSum S (S.restrict x) = ∑ i ∈ S, x i :=
    Finset.sum_coe_sort S x
  let gBC (z : ↥(B ∪ C) → G) : G × G :=
    (fSum B (fun i => z ⟨i.val, Finset.mem_union_left C i.property⟩),
     fSum C (fun i => z ⟨i.val, Finset.mem_union_right B i.property⟩))
  have h1 := pi_map_disjoint_fun p (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩) (fSum A) gBC
  have h2 := pi_map_disjoint_fun p hBC (fSum B) (fSum C)
  have hEq1 : (fun x : ι → G => (fSum A (A.restrict x), gBC ((B ∪ C).restrict x))) =
      fun x => (∑ i ∈ A, x i, ∑ i ∈ B, x i, ∑ i ∈ C, x i) :=
    funext fun x => Prod.ext (hfSum A x) (Prod.ext (hfSum B x) (hfSum C x))
  have hEqA : (fun x : ι → G => fSum A (A.restrict x)) = fun x => ∑ i ∈ A, x i :=
    funext (hfSum A)
  have hEqBC : (fun x : ι → G => gBC ((B ∪ C).restrict x)) =
      fun x => (fSum B (B.restrict x), fSum C (C.restrict x)) := rfl
  have hEqB : (fun x : ι → G => fSum B (B.restrict x)) = fun x => ∑ i ∈ B, x i :=
    funext (hfSum B)
  have hEqC : (fun x : ι → G => fSum C (C.restrict x)) = fun x => ∑ i ∈ C, x i :=
    funext (hfSum C)
  rw [hEq1, hEqA, hEqBC, h2, hEqB, hEqC] at h1
  rw [h1]
  refine congrArg qA.bind (funext fun a => ?_)
  rw [PMF.map_bind]
  refine congrArg qB.bind (funext fun b => ?_)
  rw [PMF.map_comp]
  rfl

/-- **Madiman's sumset submodularity on `Finset ι`** [Madiman2008] (for `𝔽₂ⁿ` and finite abelian
groups): for independent `Xᵢ ~ p i`, the subset-sum entropy `S ↦ H(∑ i ∈ S, Xᵢ)` is submodular. -/
theorem isSubmodular_entropy_sum_pi {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [Finite G] (p : ι → PMF G) :
    IsSubmodular (fun S : Finset ι => entropy ((PMF.pi p).map fun x => ∑ i ∈ S, x i)) := by
  intro S T
  let qC := (PMF.pi p).map fun x : ι → G => ∑ i ∈ S ∩ T, x i
  let qA := (PMF.pi p).map fun x : ι → G => ∑ i ∈ S \ T, x i
  let qB := (PMF.pi p).map fun x : ι → G => ∑ i ∈ T \ S, x i
  have htri := entropy_add_three_le qC qA qB
  have hdisj1 : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext i; simp)
  have hdisj2 : Disjoint (S ∩ T) (T \ S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext i; simp)
  have hdisj3 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (by ext i; simp)
  have hlaw : (PMF.pi p).map (fun x : ι → G =>
      (∑ i ∈ S ∩ T, x i, ∑ i ∈ S \ T, x i, ∑ i ∈ T \ S, x i)) =
      qC.bind fun c => qA.bind fun a => qB.map fun b => (c, a, b) :=
    pi_map_tri_sum p (S ∩ T) (S \ T) (T \ S) hdisj1 hdisj2 hdisj3
  have hsum_S (x : ι → G) : (∑ i ∈ S ∩ T, x i) + (∑ i ∈ S \ T, x i) = ∑ i ∈ S, x i := by
    rw [← Finset.sum_union hdisj1, Finset.union_comm, Finset.sdiff_union_inter]
  have hsum_T (x : ι → G) : (∑ i ∈ S ∩ T, x i) + (∑ i ∈ T \ S, x i) = ∑ i ∈ T, x i := by
    rw [← Finset.sum_union hdisj2, Finset.union_comm, Finset.inter_comm S T,
      Finset.sdiff_union_inter]
  have hsum_union (x : ι → G) :
      (∑ i ∈ S ∩ T, x i) + (∑ i ∈ S \ T, x i) + (∑ i ∈ T \ S, x i) = ∑ i ∈ S ∪ T, x i := by
    rw [hsum_S, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have hmap_sum (f : G × G × G → G) (S' : Finset ι)
      (hf : ∀ x : ι → G,
        f (∑ i ∈ S ∩ T, x i, ∑ i ∈ S \ T, x i, ∑ i ∈ T \ S, x i) = ∑ i ∈ S', x i) :
      (qC.bind fun c => qA.bind fun a => qB.map fun b => (c, a, b)).map f =
        (PMF.pi p).map fun x => ∑ i ∈ S', x i := by
    rw [← hlaw, PMF.map_comp]
    exact congrArg (PMF.pi p).map (funext hf)
  dsimp only at htri
  rw [hmap_sum (fun (c, a, b) => c + a + b) (S ∪ T) hsum_union,
    hmap_sum (fun (c, a, _) => c + a) S hsum_S,
    hmap_sum (fun (c, _, b) => c + b) T hsum_T] at htri
  exact htri

end FiniteGroupAndF2

/-! ### 4. Karchmer–Wigderson protocol-leaf coordinate-restriction bound -/

section KWProtocolAttachment

private lemma kwLeaf_add_restrict_map_fst {n : ℕ}
    (prot : KWProtocol (Fin n)) (μ : PMF (BitString n × BitString n)) (S : Finset (Fin n)) :
    (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))).map Prod.fst =
      μ.map fun xy => prot.leaf xy.1 xy.2 := by
  rw [PMF.map_comp]
  rfl

private lemma kwLeaf_add_restrict_fiber_le {n : ℕ}
    (prot : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hsol : prot.Solves DiffersAt A B) (μ : PMF (BitString n × BitString n))
    (hsupp : ∀ xy ∈ μ.support, xy.1 ∈ A ∧ xy.2 ∈ B) (S : Finset (Fin n))
    {l : Fin prot.leafCount}
    (hl : l ∈ (μ.map fun xy => prot.leaf xy.1 xy.2).support) :
    entropy (conditionalSnd (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) l) ≤
      (S.card : ℝ) - (if prot.leafOutput l ∈ S then 1 else 0) := by
  classical
  let J := μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))
  have hfst := kwLeaf_add_restrict_map_fst prot μ S
  change entropy (conditionalSnd J l) ≤ _
  split_ifs with hmem
  · let i0 : ↥S := ⟨prot.leafOutput l, hmem⟩
    let T : Finset (∀ i : ↥S, Bool) := Finset.univ.filter fun z => z i0 = true
    have hTcard : T.card = 2 ^ (S.card - 1) := by
      have hcard := card_filter_parityOn_eq (ι := ↥S)
        ⟨i0, Finset.mem_singleton_self i0⟩ true
      have hEq : T = Finset.univ.filter fun z : ↥S → Bool => parityOn {i0} z = true := by
        ext z
        simp [T, parityOn_singleton]
      rw [hEq, hcard, Fintype.card_coe]
    have hsub : (conditionalSnd J l).support ⊆ (T : Set (∀ i : ↥S, Bool)) := by
      intro z hz
      have hl' : l ∈ (J.map Prod.fst).support := by rwa [hfst]
      have hpair := (mem_support_conditionalSnd_iff J l hl' z).mp hz
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hpair
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hl_eq, rfl⟩
      have hrect := Protocol.leaf_eq_iff.mp hl_eq
      have hxyAB := hsupp (x, y) hxy
      have hdiff := hsol.solves_leafOutput l x ⟨hxyAB.1, hrect.1⟩ y ⟨hxyAB.2, hrect.2⟩
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and, i0]
      dsimp only [Finset.restrict]
      simp only [Pi.add_apply]
      cases hx : x (prot.leafOutput l) <;> cases hy : y (prot.leafOutput l) <;>
        simp_all [Bool.add_eq_xor]
    have hbound := entropy_le_logb_card_of_support_subset (conditionalSnd J l) hsub
    rw [hTcard] at hbound
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨prot.leafOutput l, hmem⟩
    have hlog : Real.logb 2 ((2 ^ (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      push_cast
      rw [Real.logb_two_pow, Nat.cast_sub hSpos, Nat.cast_one]
    linarith
  · have hbound := entropy_le_log_card (conditionalSnd J l)
    have hcard : Fintype.card (∀ i : ↥S, Bool) = 2 ^ S.card := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard] at hbound
    have hlog : Real.logb 2 ((2 ^ S.card : ℕ) : ℝ) = (S.card : ℝ) := by
      push_cast
      exact Real.logb_two_pow S.card
    linarith

/-- **Karchmer–Wigderson coordinate-subset leaf entropy drop on `𝔽₂ⁿ`**
[KarchmerRazWigderson1995]: for any `prot : KWProtocol (Fin n)` solving `DiffersAt` on `A × B`,
any joint distribution `μ : PMF (BitString n × BitString n)` supported in `A × B`, and any subset
`S : Finset (Fin n)`, `H((X + Y)_S | L) ≤ |S| - Pr[prot.leafOutput L ∈ S]`. -/
theorem conditionalEntropy_kwLeaf_add_restrict_le {n : ℕ}
    (prot : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hsol : prot.Solves DiffersAt A B) (μ : PMF (BitString n × BitString n))
    (hsupp : ∀ xy ∈ μ.support, xy.1 ∈ A ∧ xy.2 ∈ B) (S : Finset (Fin n)) :
    conditionalEntropy (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) ≤
      (S.card : ℝ) -
        ∑ l : Fin prot.leafCount,
          ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
            (if prot.leafOutput l ∈ S then 1 else 0) := by
  classical
  have hfst := kwLeaf_add_restrict_map_fst prot μ S
  rw [conditionalEntropy_eq_sum, hfst]
  have hterm (l : Fin prot.leafCount) :
      ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          entropy (conditionalSnd (μ.map fun xy =>
            (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) l) ≤
        ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          ((S.card : ℝ) - (if prot.leafOutput l ∈ S then 1 else 0)) := by
    by_cases hl : (μ.map fun xy => prot.leaf xy.1 xy.2) l = 0
    · simp [hl]
    · exact mul_le_mul_of_nonneg_left
        (kwLeaf_add_restrict_fiber_le prot hsol μ hsupp S hl) ENNReal.toReal_nonneg
  calc ∑ l : Fin prot.leafCount,
        ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          entropy (conditionalSnd (μ.map fun xy =>
            (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) l)
      ≤ ∑ l : Fin prot.leafCount,
          ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
            ((S.card : ℝ) - (if prot.leafOutput l ∈ S then 1 else 0)) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = (∑ l : Fin prot.leafCount, ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal) *
          (S.card : ℝ) -
          ∑ l : Fin prot.leafCount, ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
            (if prot.leafOutput l ∈ S then 1 else 0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = _ := by rw [sum_toReal, one_mul]

/-- **KW protocol information lower bound on coordinate subsets `S`:**
`Pr[prot.leafOutput L ∈ S] ≤ |S| - H((X + Y)_S) + I((X + Y)_S; L)`. -/
theorem prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo {n : ℕ}
    (prot : KWProtocol (Fin n)) {A B : Set (BitString n)}
    (hsol : prot.Solves DiffersAt A B) (μ : PMF (BitString n × BitString n))
    (hsupp : ∀ xy ∈ μ.support, xy.1 ∈ A ∧ xy.2 ∈ B) (S : Finset (Fin n)) :
    ∑ l : Fin prot.leafCount,
        ((μ.map fun xy => prot.leaf xy.1 xy.2) l).toReal *
          (if prot.leafOutput l ∈ S then 1 else 0) ≤
      (S.card : ℝ) - entropy (μ.map fun xy => S.restrict (xy.1 + xy.2)) +
        mutualInfo (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))) := by
  have hcond := conditionalEntropy_kwLeaf_add_restrict_le prot hsol μ hsupp S
  have hmi := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
    (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2)))
  have hsnd : (μ.map fun xy => (prot.leaf xy.1 xy.2, S.restrict (xy.1 + xy.2))).map Prod.snd =
      μ.map fun xy => S.restrict (xy.1 + xy.2) := by
    rw [PMF.map_comp]
    rfl
  rw [hsnd] at hmi
  linarith

end KWProtocolAttachment

end Cslib.Probability.PMF
