/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Contraction
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Property
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Joint
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Covers
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChainRule
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Independence
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning

/-!
# The removal lemma

Let `R` be a law on the edges `(y, x)` of a bipartite graph, and let `z` be a random variable that
lies halfway between the
two ends of an edge. If every vertex cover of the edges between `A` and `B` is large, then some law
`Q` on these edges has
marginals that are not far from those of `R`. Resampling the two ends independently given `z` keeps
the marginals, and shrinks
the relative entropy from `Q` to `R` by a constant factor, up to an additive term. So the closest
such `Q` is not far from
`R`, and `R(A × B)` cannot be tiny.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open _root_.Finset Law _root_.Real

variable {X Y Z : Type} {μ : Law Y} {C : Y → Law X} {T : Y → X → Law Z} {α β ζ : ℝ}

/-- The hypothesis of Lemma 3.4, for `y` drawn from `μ`, then `x` from `C y`, and then `z` from `T y
x`. -/
structure IsHalfway (μ : Law Y) (C : Y → Law X) (T : Y → X → Law Z) (α β ζ : ℝ) : Prop where
  /-- Given `z`, the two ends are independent. -/
  indep : ∀ z, ∃ (a : Y → ℝ) (b : X → ℝ), ∀ y x,
      μ.mass y * (C y).mass x * (T y x).mass z = a y * b x
  /-- Given `x`, the variable `z` reveals a fraction `α` of the information about `y`, and `ζ` more.
  -/
  given_x : ∃ D, IsReverse μ C D ∧ ∀ x, Contracts (D x) (fun y => T y x) α ζ
  /-- Given `y`, it reveals a fraction `β` of the information about `x`. -/
  given_y : ∀ y, Contracts (C y) (T y) β 0

/-- It is enough to find a halfway variable in each coordinate of a product. -/
theorem IsHalfway.pi {V : Type} [Fintype V] {X Y Z : V → Type} {μ : ∀ u, Law (Y u)} {C : ∀ u,
    Y u → Law (X u)}
    {T : ∀ u, Y u → X u → Law (Z u)} (h : ∀ u, IsHalfway (μ u) (C u) (T u) α β ζ) :
    IsHalfway (.pi μ) (fun y =>
        .pi fun u =>
        C u (y u)) (fun y x => .pi fun u => T u (y u) (x u)) α β (Fintype.card V * ζ) where
  indep z := by
    choose a b factors using fun u => (h u).indep (z u)
    exact ⟨fun y =>
        ∏ u, a u (y u), fun x =>
        ∏ u, b u (x u), fun y x => by simp only [mass_pi, ← prod_mul_distrib, factors]⟩
  given_x := by
    choose D reverse contracts using fun u => (h u).given_x
    exact ⟨_, .pi reverse, fun x => .pi fun u => contracts u (x u)⟩
  given_y y := by simpa only [mul_zero] using Contracts.pi fun u => (h u).given_y (y u)

/-! ## Step 2: resampling -/

theorem IsHalfway.condIndep [Finite X] [Finite Y] (h : IsHalfway μ C T α β ζ) :
    (joint (joint μ C) fun e => T e.1 e.2).CondIndep (Prod.fst ∘ Prod.fst)
      (Prod.snd ∘ Prod.fst) Prod.snd := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  classical
  refine condIndep_iff.2 fun y₀ x₀ z => ?_
  obtain ⟨a, b, factors⟩ := h.indep z
  have rectangle (B : Finset Y) (A : Finset X) :
      ((joint (joint μ C) fun e =>
          T e.1 e.2).pr fun ω =>
          ω.2 = z ∧ ω.1.1 ∈ B ∧ ω.1.2 ∈ A) = (∑ y ∈ B, a y) * ∑ x ∈ A, b x := by
    rw [pr_congr _ (F := (· ∈ (B ×ˢ A) ×ˢ ({z} : Finset Z))) fun ω =>
        by simp only [mem_product, mem_singleton, and_comm],
      pr_mem, sum_mul_sum]
    simp only [sum_product, sum_singleton, mass_joint, factors]
  have both := rectangle {y₀} {x₀}
  have neither := rectangle univ univ
  have left := rectangle {y₀} univ
  have right := rectangle univ {x₀}
  simp only [mem_singleton, mem_univ, and_true, true_and] at both neither left right
  simp only [Function.comp_apply]
  rw [both, neither, left, right]
  ring

/-- If `y` and `x` are independent given `z` under `R`, make them so under `Q` as well. The
marginals are kept, and the
relative entropy of the pair becomes at most that of `(z, y)` plus that of `(z, x)`. -/
theorem exists_resampled {Ω : Type} {Q R : Law Ω} {y : Ω → Y} {x : Ω → X} {z : Ω
    → Z} (indep : R.CondIndep y x z)
    (sub : Q.support ⊆ R.support) :
    ∃ Q' : Law (Y × X), Q'.IsCoupling (Q.map y) (Q.map x) ∧ KLAtMost Q' (R.map fun ω => (y ω, x ω))
      (klDiv (Q.map fun ω => (z ω, y ω)) (R.map fun ω => (z ω, y ω)) +
        klDiv (Q.map fun ω => (z ω, x ω)) (R.map fun ω => (z ω, x ω))) := by
  let given (Q : Law Ω) (c : Z) : Law (Y × X) :=
      ((Q.cond (z · = c)).map y).prod ((Q.cond (z · = c)).map x)
  refine ⟨(Q.map z).bind (given Q), ⟨?_, ?_⟩, ?_⟩
  · rw [bind_map, Law.bind_congr _ fun c => prod_map_fst _ _, ← bind_map, map_bind_cond]
  · rw [bind_map, Law.bind_congr _ fun c => prod_map_snd _ _, ← bind_map, map_bind_cond]
  have unchanged : (R.map z).bind (given R) = R.map fun ω => (y ω, x ω) := by
    rw [← (R.map z).bind_congr_support (g := given R) fun c hc =>
        indep c (mass_pos hc), ← bind_map, map_bind_cond]
  have subGiven (c) (hc : c ∈ (Q.map z).support) := support_cond_mono sub (E :=
      (z · = c)) (mass_pos hc)
  have bound := KLAtMost.bind (f := given Q) (g := given R) ⟨support_map_mono sub z,
      le_rfl⟩ fun c hc =>
    KLAtMost.prod ⟨support_map_mono (subGiven c hc) y, le_rfl⟩ ⟨support_map_mono (subGiven c hc) x,
        le_rfl⟩
  refine unchanged ▸ bound.mono ?_
  rw [klDiv_map_pair sub z y, klDiv_map_pair sub z x, ex_add]
  linarith [klDiv_nonneg (support_map_mono sub z)]

/-- The relative entropy of `z` together with one end of the edge. -/
theorem klDiv_with_end_le (h : ∀ y, Contracts (C y) (T y) β ζ) (hβ : 0 ≤ β) {Q : Law (Y × X)}
    (sub : Q.support ⊆ (joint μ C).support) :
    klDiv (Q.bind fun e =>
        (T e.1 e.2).map fun z =>
        (z, e.1)) ((joint μ C).bind fun e => (T e.1 e.2).map fun z => (z, e.1)) ≤
      klDiv (Q.map Prod.fst) μ + β * klDiv Q (joint μ C) + ζ := by
  obtain ⟨μ', C', rfl⟩ := exists_eq_joint Q
  obtain ⟨subFirst, subSecond⟩ := support_joint_subset sub
  have bound := KLAtMost.bind ⟨subFirst, le_rfl⟩ fun y hy =>
    KLAtMost.map ⟨support_bind_mono (subSecond y hy) fun _ _ =>
        subset_rfl, h y _ (subSecond y hy)⟩ fun z => (z, y)
  refine bound.2.trans ?_
  rw [joint_map_fst, klDiv_joint sub, ex_add, ex_const, ex_const_mul]
  linarith [mul_nonneg hβ (klDiv_nonneg subFirst)]

/-- **Step 2 of Lemma 3.4.** Resampling shrinks the relative entropy by the factor `α + β`, up to an
additive term. -/
theorem IsHalfway.resample [Finite X] [Finite Y] (h : IsHalfway μ C T α β ζ) (hα : 0 ≤ α) (hβ : 0
    ≤ β) {μ' : Law Y} {ν' : Law X}
    {Q : Law (Y × X)} (coupling : Q.IsCoupling μ' ν') (sub : Q.support ⊆ (joint μ C).support) :
    ∃ Q' : Law (Y × X), Q'.IsCoupling μ' ν' ∧
      KLAtMost Q' (joint μ C) (klDiv μ' μ + klDiv ν' (μ.bind C) + ζ + (α + β)
          * klDiv Q (joint μ C)) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨rfl, rfl⟩ := coupling
  obtain ⟨Q', coupling, close⟩ := exists_resampled (Q := joint Q fun e => T e.1 e.2) h.condIndep
    (support_bind_mono sub fun _ _ => subset_rfl)
  simp only [Function.comp_apply] at close
  rw [show Law.map _ (fun ω : (Y × X) × Z =>
      (ω.1.1, ω.1.2)) = _ from joint_map_fst (joint μ C) _] at close
  refine ⟨Q', by simpa [joint, Law.bind_pure_comp] using coupling, close.mono ?_⟩
  obtain ⟨D, reverse, contracts⟩ := h.given_x
  have withY := klDiv_with_end_le h.given_y hβ sub
  have withX := klDiv_with_end_le (μ :=
      μ.bind C) contracts hα (reverse ▸ support_map_mono sub Prod.swap)
  rw [reverse, klDiv_map_of_injective _ _ Prod.swap_injective,
      show (Q.map Prod.swap).map Prod.fst = Q.map Prod.snd from rfl]
    at withX
  exact (add_le_add withY withX).trans_eq (by ring)

/-! ## The conclusion -/

/-- An event that is certain under `Q` is not too rare under `R`. -/
theorem neg_log_pr_le_klDiv {Ω : Type} {Q R : Law Ω} (sub : Q.support ⊆ R.support) {E : Ω → Prop}
    (certain : ∀ ω ∈ Q.support, E ω) : -log (R.pr E) ≤ klDiv Q R := by
  classical
  have bound := ex_log_le_klDiv_add_log sub (u := fun ω =>
      if E ω then 1 else 0) (fun ω => by split <;> norm_num)
    fun ω hω => by simp [certain ω hω]
  rw [Q.ex_congr_support (ψ := fun _ =>
      0) fun ω hω => by simp [certain ω hω], ex_const, ← pr_eq] at bound
  linarith

/-- If a set contains with each `d` some number that is at most `c + s d`, then its infimum is at
most `c / (1 - s)`. -/
theorem mul_le_of_shrinking {S : Set ℝ} {a c s : ℝ} (nonempty : S.Nonempty) (lower : ∀ d ∈ S,
    a ≤ d) (hs : s ≤ 1)
    (shrink : ∀ d ∈ S, ∃ d' ∈ S, d' ≤ c + s * d) : (1 - s) * a ≤ c := by
  refine (mul_le_mul_of_nonneg_left (le_csInf nonempty lower) (sub_nonneg.2 hs)).trans (not_lt.1
      fun large => ?_)
  obtain ⟨d, hd, near⟩ := exists_lt_of_csInf_lt nonempty (lt_add_of_pos_right _ (sub_pos.2 large))
  obtain ⟨d', hd', small⟩ := shrink d hd
  linarith [csInf_le ⟨a, lower⟩ hd', mul_le_mul_of_nonneg_left (csInf_le ⟨a,
      lower⟩ hd) (sub_nonneg.2 hs)]

/-- If a law on the edges between `A` and `B` has marginals close to those of `R`, then `R(A × B)`
is not tiny. -/
theorem IsHalfway.neg_log_pr_le [Finite X] [Finite Y] (h : IsHalfway μ C T α β ζ) (hα : 0
    ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    {A : Set X} {B : Set Y} {Q : Law (Y × X)} (sub : Q.support ⊆ (joint μ C).support)
    (inside : ∀ e ∈ Q.support, e.2 ∈ A ∧ e.1 ∈ B) :
    (1 - (α + β)) * -log ((joint μ C).pr fun e => e.2 ∈ A ∧ e.1 ∈ B) ≤
      klDiv (Q.map Prod.fst) μ + klDiv (Q.map Prod.snd) (μ.bind C) + ζ := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine mul_le_of_shrinking
    (S := (klDiv ·
        (joint μ C)) '' {Q' |
        Q'.IsCoupling (Q.map Prod.fst) (Q.map Prod.snd) ∧ Q'.support ⊆ (joint μ C).support})
    ⟨_, Q, ⟨⟨rfl, rfl⟩, sub⟩, rfl⟩ ?_ hαβ ?_
  · -- A law with the same marginals also lives on `A × B`.
    rintro _ ⟨Q', ⟨coupling, sub'⟩, rfl⟩
    refine neg_log_pr_le_klDiv sub' fun e he => ?_
    obtain ⟨e₁, mem₁, same₁⟩ := mem_support_map.1 (coupling.1 ▸ mem_support_map.2 ⟨e, he, rfl⟩)
    obtain ⟨e₂, mem₂, same₂⟩ := mem_support_map.1 (coupling.2 ▸ mem_support_map.2 ⟨e, he, rfl⟩)
    exact ⟨same₂ ▸ (inside e₂ mem₂).1, same₁ ▸ (inside e₁ mem₁).2⟩
  · rintro _ ⟨Q', ⟨coupling, sub'⟩, rfl⟩
    obtain ⟨Q'', coupling'', close⟩ := h.resample hα hβ coupling sub'
    exact ⟨_, ⟨Q'', ⟨coupling'', close.1⟩, rfl⟩, close.2⟩

/-- **Lemma 3.4, the removal lemma.** -/
theorem IsHalfway.hasRemoval [Finite X] [Finite Y] (h : IsHalfway μ C T α β ζ) (hα : 0 ≤ α) (hβ : 0
    ≤ β) (hαβ : α + β ≤ 1) :
    HasRemoval μ C (exp (ζ / 2)) ((1 - (α + β)) / 2) := by
  intro A B
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  -- Take a lightest cover of the edges between `A` and `B`, and let `γ` be its weight.
  let F (y : Y) (x : X) : Prop := (y, x) ∈ (joint μ C).support ∧ x ∈ A ∧ y ∈ B
  obtain ⟨⟨A₀, B₀⟩, covers, lightest⟩ := Set.exists_min_image {S : Set X × Set Y |
      ∀ y x, F y x → x ∈ S.1 ∨ y ∈ S.2}
    (fun S =>
        (μ.bind C).pr (· ∈ S.1) + μ.pr (· ∈ S.2)) (Set.toFinite _) ⟨(A, B), fun _ _ edge =>
        .inl edge.2.1⟩
  refine ⟨A₀, B₀, fun y hy x hx inA inB => covers y x ⟨mem_support_joint.2 ⟨hy, hx⟩, inA, inB⟩, ?_⟩
  change _ ≤ _ * ((joint μ C).pr fun e => e.2 ∈ A ∧ e.1 ∈ B) ^ _
  dsimp only at lightest
  generalize (μ.bind C).pr (· ∈ A₀) + μ.pr (· ∈ B₀) = γ at lightest ⊢
  obtain trivial | pos := le_or_gt γ 0
  · exact trivial.trans (mul_nonneg (exp_pos _).le (rpow_nonneg (pr_nonneg _ _) _))
  obtain ⟨Q, onEdges, left, right⟩ := exists_law_on_edges μ (μ.bind C) F pos fun A₁ B₁ =>
      lightest (A₁, B₁)
  have bound := h.neg_log_pr_le hα hβ hαβ (fun e he =>
      (onEdges e he).1) fun e he => (onEdges e he).2
  obtain ⟨e, he⟩ := Q.support_nonempty
  rw [rpow_def_of_pos (pr_pos_iff.2 ⟨e, onEdges e he⟩), ← exp_add, ← log_le_iff_le_exp pos]
  linarith [klDiv_le_log_of_mass_le left, klDiv_le_log_of_mass_le right, log_inv γ]

end MonotoneMatching.Removal

end Cslib.CryptoNotes
