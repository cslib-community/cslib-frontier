/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Flows
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field

/-! # Vertex covers and flows in a weighted bipartite graph

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open _root_.Finset Law

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
/-- **Step 1 of Lemma 3.4**, by the max-flow min-cut theorem. If every vertex cover of the edges `F`
has weight at least `γ`,
then some law on `F` has marginals of density at most `1 / γ`. -/
theorem exists_law_on_edges [Finite X] [Finite Y] (μ : Law Y) (ν : Law X) (F : Y → X
    → Prop) {γ : ℝ} (pos : 0 < γ)
    (covers : ∀ (A₀ : Set X) (B₀ : Set Y), (∀ y x,
        F y x → x ∈ A₀ ∨ y ∈ B₀) → γ ≤ ν.pr (· ∈ A₀) + μ.pr (· ∈ B₀)) :
    ∃ Q : Law (Y × X), (∀ e ∈ Q.support, F e.1 e.2) ∧
      (∀ y, (Q.map Prod.fst).mass y ≤ γ⁻¹ * μ.mass y) ∧ ∀ x,
          (Q.map Prod.snd).mass x ≤ γ⁻¹ * ν.mass x := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  classical
  let N (y : Y) : Finset X := {x | F y x}
  -- The complement of a set `S` and the neighbors of `S` form a cover.
  have hall (S : Finset Y) : ∑ y ∈ S, μ.mass y ≤ ∑ x ∈ S.biUnion N, ν.mass x + (1 - γ) := by
    have cover : γ ≤ ν.pr (· ∈ S.biUnion N) + μ.pr fun y => ¬y ∈ S :=
      covers {x | x ∈ S.biUnion N} {y | y ∉ S} fun y x edge =>
        (em (y ∈ S)).imp_left fun hy => mem_biUnion.2 ⟨y, hy, by simpa [N] using edge⟩
    rw [pr_not, pr_mem, pr_mem] at cover
    linarith
  obtain ⟨f, nonneg, onEdges, left, right, value⟩ :=
      Flow.exists_transport_of_defect N μ.mass_nonneg ν.mass_nonneg hall
  rw [sum_mass, sub_sub_cancel] at value
  generalize total : ∑ y, ∑ x, f y x = s at value
  have hs := pos.trans_le value
  have scale {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b) : a / s ≤ γ⁻¹ * b := by
    rw [inv_mul_eq_div]
    gcongr
  refine ⟨ofMass (fun e => f e.1 e.2 / s) (fun e => div_nonneg (nonneg _ _) hs.le)
    (by
        rw [← sum_div, Fintype.sum_prod_type, total, div_self hs.ne']), fun e he =>
        ?_, fun y => ?_, fun x => ?_⟩
  · by_contra no
    exact mem_support.1 he (by rw [mass_ofMass, onEdges _ _ (by simpa [N] using no), zero_div])
  · refine le_of_eq_of_le ?_ (scale (μ.mass_nonneg y) (left y))
    rw [mass_map, pr_eq, ex_ofMass, Fintype.sum_prod_type, sum_comm, sum_div]
    simp
  · refine le_of_eq_of_le ?_ (scale (ν.mass_nonneg x) (right x))
    rw [mass_map, pr_eq, ex_ofMass, Fintype.sum_prod_type, sum_div]
    simp

end MonotoneMatching.Removal

end Cslib.CryptoNotes
