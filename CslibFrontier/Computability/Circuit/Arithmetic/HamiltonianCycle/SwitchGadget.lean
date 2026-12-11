/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.Graph
import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.CycleAnalysis
import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.Tour

/-!
# Characteristic-Free Reversible Switch-Gadget Reduction from Boolean Sums of Formulas to `HC`

This module assembles the characteristic-free (`[CommSemiring K]`) reversible switch-gadget
reduction step toward Valiant's all-characteristic `VNP`-completeness of `hcFamily K`
(`[Valiant1979Algebra]`, `[Burgisser2000]`): from the Boolean sum of any compiled
`GatedDAG K n m k` (and hence any arithmetic formula `F : Formula (arithSignature K) (n + m)`)
to the directed Hamiltonian cycle sum `Matrix.hamiltonianCycleSum`, with **exact
weight-preserving bijection** between valid Hamiltonian cycles and pairs `(α, S)` of a Boolean
assignment `α : Fin m → Bool` and an active `src → snk` path `S : Finset (Fin k)`.

Unlike the permanent selector gadget (which requires `2 * half = 1` to cancel spurious cycle covers
of length-`2` rosettes), every gadget here uses purely combinatorial 3-vertex reversible XOR
switches (`a ↔ b ↔ c`) and directed bypasses, so there are zero cancellations and the identity
holds identically over every commutative semiring `K` (including characteristic `2`).

## Main definitions

* `Cslib.Circuits.Arithmetic.GatedDAG.HCVertex`: vertex type of the switch-gadget graph
  (re-exported from `SwitchGadget.Graph`).
* `Cslib.Circuits.Arithmetic.GatedDAG.hcMatrix`: specialization matrix of the switch-gadget graph
  (re-exported from `SwitchGadget.Graph`).

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.hamiltonianCycleSum_hcMatrix`:
  `(hcMatrix G).hamiltonianCycleSum = ∑ α : Fin m → Bool, G.evalPoly α` over every commutative
  semiring `K`.
* `Cslib.Circuits.Arithmetic.isProjection_booleanSum_formula_hamiltonianCycleSum`:
  `booleanSum m (F.eval ...)` is a Valiant projection of
  `(genericMatrix K (22 * F.size + 3 * m + 15)).hamiltonianCycleSum` over every `[CommSemiring K]`.

## Implementation notes

The development is factored into three submodules under `SwitchGadget/`:

* `SwitchGadget.Graph`: vertex type `HCVertex`, edge table, matrix `hcMatrix`, size bound
  `card_hcVertex_le`, and shared `ValidCycle` / `chainNodes` lemmas (publicly re-exported here).
* `SwitchGadget.CycleAnalysis`: local 3-vertex XOR switch and variable-diamond forcing proving
  that every valid cycle extracts an active path and is uniquely determined by `(α, S)` (imported
  privately for the proof of `hamiltonianCycleSum_hcMatrix`).
* `SwitchGadget.Tour`: explicit tour construction `buildTourPerm` and its validity, inversion, and
  weight-product theorems (imported privately for the proof of `hamiltonianCycleSum_hcMatrix`).

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Equiv Cslib.Circuits

universe u

namespace GatedDAG

open SwitchGadget

variable {K : Type u} {n m k : ℕ}

/-- **Exact characteristic-free Hamiltonian cycle identity for the switch-gadget graph**: over
every commutative semiring `K` (including characteristic `2`), the directed Hamiltonian cycle sum
of `hcMatrix G` equals `∑ α : Fin m → Bool, G.evalPoly α`. -/
theorem hamiltonianCycleSum_hcMatrix [CommSemiring K] (G : GatedDAG K n m k) :
    (hcMatrix G).hamiltonianCycleSum = ∑ α : Fin m → Bool, G.evalPoly α := by
  classical
  -- Restrict the LHS to valid Hamiltonian cycles (any disallowed edge zeroes the cycle product).
  have hrestrict_hc :
      (hcMatrix G).hamiltonianCycleSum =
        ∑ σ : Perm (HCVertex k m (segCount G)) with ValidCycle G σ,
          ∏ x, hcMatrix G x (σ x) := by
    unfold Matrix.hamiltonianCycleSum
    symm
    refine Finset.sum_subset (fun σ hσ => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ.isCycle
    · intro σ hσ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hnot
      have hna : ¬ ∀ x, hcAllow G x (σ x) := fun hall => hnot ⟨hσ, hall⟩
      push Not at hna
      obtain ⟨x, hx⟩ := hna
      exact Finset.prod_eq_zero (Finset.mem_univ x) (hcMatrix_eq_zero_of_not_allow G hx)
  -- Restrict the RHS to active `(α, S)` pairs (inactive paths have zero weight).
  have hrestrict_rhs :
      (∑ α : Fin m → Bool, G.evalPoly α) =
        ∑ p : (Fin m → Bool) × Finset (Fin k) with G.IsActivePath p.1 p.2,
          G.pathWeight p.1 p.2 := by
    simp only [evalPoly, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro p _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact G.pathWeight_eq_zero_of_not_isActivePath p.1 hnot
  -- Match the two restricted sums via the exact weight-preserving bijection `buildTourPerm`.
  rw [hrestrict_hc, hrestrict_rhs]
  symm
  refine Finset.sum_bij (fun p _ => buildTourPerm G p.1 p.2)
    (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      buildTourPerm_valid G p.1 p.2 (Finset.mem_filter.1 hp).2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := extractAssign_buildTourPerm G p₁.1 p₁.2 (Finset.mem_filter.1 hp₁).2
      have h2 := extractAssign_buildTourPerm G p₂.1 p₂.2 (Finset.mem_filter.1 hp₂).2
      have h3 := extractActive_buildTourPerm G p₁.1 p₁.2 (Finset.mem_filter.1 hp₁).2
      have h4 := extractActive_buildTourPerm G p₂.1 p₂.2 (Finset.mem_filter.1 hp₂).2
      rw [heq] at h1 h3
      exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4))
    (fun σ hσ => by
      have hv : ValidCycle G σ := (Finset.mem_filter.1 hσ).2
      have hact : G.IsActivePath (extractAssign G σ) (extractActive G σ) :=
        validCycle_isActivePath G hv
      refine ⟨(extractAssign G σ, extractActive G σ),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hact⟩, ?_⟩
      exact validCycle_eq_of_extract_eq G (buildTourPerm_valid G _ _ hact) hv
        (extractAssign_buildTourPerm G _ _ hact) (extractActive_buildTourPerm G _ _ hact))
    (fun p hp => (prod_hcMatrix_buildTourPerm G p.1 p.2 (Finset.mem_filter.1 hp).2).symm)

end GatedDAG

/-- **Characteristic-free Valiant projection from Boolean sums of arithmetic formulas to directed
Hamiltonian cycle**: over every commutative semiring `K` (including characteristic `2`), the
Boolean sum `booleanSum m (F.eval (arithInterpretationWith K C) X)` of any arithmetic formula
`F : Formula (arithSignature K) (n + m)` is a Valiant projection of
`(genericMatrix K (22 * F.size + 3 * m + 15)).hamiltonianCycleSum`. -/
theorem isProjection_booleanSum_formula_hamiltonianCycleSum {K : Type u} [CommSemiring K]
    {n m : ℕ} (F : Formula (arithSignature K) (n + m)) :
    IsProjection (booleanSum m (F.eval (arithInterpretationWith K C) X))
      (genericMatrix K (22 * F.size + 3 * m + 15)).hamiltonianCycleSum := by
  have heq : booleanSum m (F.eval (arithInterpretationWith K C) X) =
      (GatedDAG.hcMatrix (GatedDAG.ofFormula F).dag).hamiltonianCycleSum := by
    rw [GatedDAG.hamiltonianCycleSum_hcMatrix, booleanSum]
    exact Finset.sum_congr rfl fun α _ => (GatedDAG.evalPoly_ofFormula F α).symm
  have hcard :
      Fintype.card
        (GatedDAG.HCVertex (GatedDAG.ofFormula F).numInternal m
          (GatedDAG.segCount (GatedDAG.ofFormula F).dag)) ≤
        22 * F.size + 3 * m + 15 := by
    have h1 := GatedDAG.card_hcVertex_le (GatedDAG.ofFormula F).dag
    have h2 := GatedDAG.numInternal_ofFormula_le F
    have h3 := GatedDAG.gatedEdgeCount_ofFormula_le F
    omega
  rw [heq]
  exact IsSubstMatrix.isProjection_hamiltonianCycleSum_of_le
    (GatedDAG.isSubstMatrix_hcMatrix (GatedDAG.ofFormula F).dag) .src hcard

end Cslib.Circuits.Arithmetic
