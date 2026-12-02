/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.MarkovChain.Conductance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Cheeger's inequality for regular graphs

The edge expansion `h(G)` of a regular graph measures combinatorially how well it is connected: it
is the least number of edges leaving a set of at most half of the vertices, per vertex of the set.
Its spectral counterpart is the gap `1 - λ₂(G)` between the two largest eigenvalues of the walk
operator (`walkEuclidean_eigenvalues_zero`, `secondEigenvalue_eq_walkEuclidean_eigenvalues_one`).
The **discrete Cheeger inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09] says that the two agree up to a square: for a
`d`-regular graph,

`d (1 - λ₂(G)) / 2 ≤ h(G) ≤ d √(2 (1 - λ₂(G)))`.

The edge expansion `h(G)` (`edgeExpansion`) is normalized as in
[Hoory, Linial and Wigderson, Definition 2.1][HooryLinialWigderson2006]: it is the minimum of
`e(S, Sᶜ) / |S|` over the nonempty sets `S` of at most half of the vertices, where `e(S, Sᶜ)` counts
the edges between `S` and its complement; [Arora and Barak, Section 21.2][AroraBarak09] divides it
by `d`. The second eigenvalue `λ₂(G)` (`secondEigenvalue`) is the supremum of the Rayleigh quotient
`𝔼 f · G.walk f / 𝔼 f²` over the nonzero functions `f` of expectation zero
(`secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero`). It lies between `-λ(G)`
and `λ(G)`, and equals the spectral expansion `λ(G)` when the walk operator is positive
semidefinite. Both are defined without spectral theory and used through their characterizations
`secondEigenvalue_le_iff` and `le_edgeExpansion_iff`; on fewer than two vertices both are `0` by
convention.

The easy half is the one-sided expander mixing lemma
`le_card_interedges_compl_of_expect_mul_walk_le`. The hard half specializes the reversible
Markov-chain Cheeger inequality
(`Cslib.Probability.MarkovChain.IsReversible.conductance_sq_div_two_le_spectralGap`) to the
reversible walk induced by the symmetric edge multiplicities `G.edgeCount` and constant vertex
weight `|D|`, whose stationary distribution is uniform, whose cut flow is `e(S, Sᶜ) / (|V| |D|)`,
and whose Dirichlet form is `𝔼 f² - 𝔼 f · G.walk f`.

Edge expansion bounds `λ₂(G)` but not `λ(G)`: a bipartite graph can be a good edge expander, yet
`-1` is an eigenvalue of its walk operator. The lazy walk `(f + G.walk f) / 2` of the lazy graph
`Cslib.RotationMap.lazy`, which stays put with probability `1 / 2`, is positive semidefinite, so
its spectral expansion is at most `1 - h(G)² / (4 d²)`
(`Cslib.RotationMap.spectralExpansion_lazy_le_one_sub_edgeExpansion_sq_div`).

## Main definitions

* `Cslib.RotationMap.secondEigenvalue`: the second eigenvalue `λ₂(G)` of the walk operator.
* `Cslib.RotationMap.edgeExpansion`: the edge expansion `h(G)`.

## Main results

* `Cslib.RotationMap.secondEigenvalue_le_iff`, `Cslib.RotationMap.le_edgeExpansion_iff`: the
  characterizations of `λ₂(G)` and `h(G)`.
* `Cslib.RotationMap.edgeExpansion_mul_card_div_three_le_card_interedges`: at least
  `h(G) |V| / 3` edges leave every set of between a third and two thirds of the vertices.
* `Cslib.RotationMap.abs_secondEigenvalue_le_spectralExpansion`: `|λ₂(G)| ≤ λ(G)`.
* `Cslib.RotationMap.spectralExpansion_eq_secondEigenvalue_of_nonneg`: `λ(G) = λ₂(G)` when the
  walk operator is positive semidefinite.
* `Cslib.RotationMap.card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion`,
  `Cslib.RotationMap.le_edgeExpansion_of_spectralExpansion_le`: the easy half of Cheeger's
  inequality.
* `Cslib.RotationMap.expect_mul_walk_le_of_mul_card_le_card_interedges_compl`: the hard half of
  Cheeger's inequality in one-sided form, from any lower bound on the edges leaving small sets.
* `Cslib.RotationMap.edgeExpansion_le_card_mul_sqrt`,
  `Cslib.RotationMap.secondEigenvalue_le_one_sub_edgeExpansion_sq_div`: the hard half of
  Cheeger's inequality.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} [Fintype V] [Fintype D] (G : RotationMap V D)

section SecondEigenvalue

/-- The **second eigenvalue** `λ₂(G)` of the walk operator: the supremum of the Rayleigh quotient
`𝔼 v, f v * G.walk f v / 𝔼 v, f v ^ 2` over the nonzero functions `f` of expectation zero, that
is over the nonzero functions orthogonal to the constants. When `V` has at most one vertex there
is no such function, and `λ₂(G) = 0` by convention. Otherwise, as the walk operator is
self-adjoint and fixes the constants, this is the largest eigenvalue of its restriction to the
functions of expectation zero (`secondEigenvalue_eq_orthogonalWalk_eigenvalues_zero`) and its
second largest eigenvalue on the full space counted with multiplicity
(`secondEigenvalue_eq_walkEuclidean_eigenvalues_one`), but nothing here depends on spectral
theory: `λ₂(G)` is used through `expect_mul_walk_le_secondEigenvalue_mul` and
`secondEigenvalue_le_iff`. -/
noncomputable def secondEigenvalue : ℝ :=
  ⨆ f : {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0}, (𝔼 v, f.val v * G.walk f.val v) / 𝔼 v, f.val v ^ 2

/-- With at least two vertices, some nonzero function has expectation zero. -/
private theorem exists_expect_eq_zero_ne_zero [Nontrivial V] :
    ∃ f : V → ℝ, 𝔼 v, f v = 0 ∧ f ≠ 0 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  refine ⟨Pi.single a 1 - Pi.single b 1, ?_, fun h ↦ ?_⟩
  · simp [expect_sub_distrib, Fintype.expect_eq_sum_div_card]
  · simpa [hab] using congrFun h a

/-- The Rayleigh quotient of a function of expectation zero is at most `λ(G)`. -/
private theorem div_le_spectralExpansion {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    (𝔼 v, f v * G.walk f v) / 𝔼 v, f v ^ 2 ≤ G.spectralExpansion :=
  div_le_of_le_mul₀ (expect_nonneg fun _ _ ↦ sq_nonneg _) G.spectralExpansion_nonneg
    ((le_abs_self _).trans (G.abs_expect_mul_walk_le hf))

/-- The Rayleigh quotients of the nonzero functions of expectation zero are bounded above. -/
private theorem bddAbove_range_div :
    BddAbove (Set.range fun f : {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0} ↦
      (𝔼 v, f.val v * G.walk f.val v) / 𝔼 v, f.val v ^ 2) :=
  ⟨G.spectralExpansion, Set.forall_mem_range.2 fun f ↦ G.div_le_spectralExpansion f.property.1⟩

/-- For `f` of expectation zero, `𝔼 v, f v * G.walk f v ≤ λ₂(G) 𝔼 f²`. -/
theorem expect_mul_walk_le_secondEigenvalue_mul {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    𝔼 v, f v * G.walk f v ≤ G.secondEigenvalue * 𝔼 v, f v ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rw [← div_le_iff₀ (Fintype.expect_sq_pos hf0)]
  exact le_ciSup G.bddAbove_range_div ⟨f, hf, hf0⟩

/-- On at least two vertices, `λ₂(G) ≤ μ` exactly when `𝔼 v, f v * G.walk f v ≤ μ 𝔼 f²` for every
function `f` of expectation zero. -/
theorem secondEigenvalue_le_iff [Nontrivial V] {μ : ℝ} :
    G.secondEigenvalue ≤ μ ↔
      ∀ f : V → ℝ, 𝔼 v, f v = 0 → 𝔼 v, f v * G.walk f v ≤ μ * 𝔼 v, f v ^ 2 := by
  refine ⟨fun h f hf ↦ (G.expect_mul_walk_le_secondEigenvalue_mul hf).trans
    (mul_le_mul_of_nonneg_right h (expect_nonneg fun _ _ ↦ sq_nonneg _)), fun h ↦ ?_⟩
  obtain ⟨f₀, hf₀⟩ := exists_expect_eq_zero_ne_zero (V := V)
  have : Nonempty {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0} := ⟨⟨f₀, hf₀⟩⟩
  exact ciSup_le fun f ↦ (div_le_iff₀ (Fintype.expect_sq_pos f.property.2)).2 (h f.val f.property.1)

/-- On at most one vertex, any function of expectation zero vanishes identically. -/
private theorem eq_zero_of_expect_eq_zero [Subsingleton V] {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    f = 0 := by
  funext v
  have : Nonempty V := ⟨v⟩
  calc f v = 𝔼 _w : V, f v := (Fintype.expect_const _).symm
    _ = 𝔼 w, f w := expect_congr rfl fun w _ ↦ congrArg f (Subsingleton.elim v w)
    _ = 0 := hf

/-- On at most one vertex, `λ₂(G) = 0` by convention. -/
theorem secondEigenvalue_eq_zero_of_subsingleton [Subsingleton V] : G.secondEigenvalue = 0 := by
  have : IsEmpty {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0} :=
    ⟨fun ⟨_, hf, hf0⟩ ↦ hf0 (eq_zero_of_expect_eq_zero hf)⟩
  exact Real.iSup_of_isEmpty _

/-- The second eigenvalue is at most the spectral expansion. -/
theorem secondEigenvalue_le_spectralExpansion : G.secondEigenvalue ≤ G.spectralExpansion :=
  Real.iSup_le (fun f ↦ G.div_le_spectralExpansion f.property.1) G.spectralExpansion_nonneg

/-- The second eigenvalue is at least minus the spectral expansion. -/
theorem neg_spectralExpansion_le_secondEigenvalue : -G.spectralExpansion ≤ G.secondEigenvalue := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [G.secondEigenvalue_eq_zero_of_subsingleton, neg_nonpos]
    exact G.spectralExpansion_nonneg
  obtain ⟨f, hf, hf0⟩ := exists_expect_eq_zero_ne_zero (V := V)
  refine le_trans ?_ (le_ciSup G.bddAbove_range_div ⟨f, hf, hf0⟩)
  rw [le_div_iff₀ (Fintype.expect_sq_pos hf0), neg_mul]
  exact neg_le_of_abs_le (G.abs_expect_mul_walk_le hf)

/-- The second eigenvalue is at most the spectral expansion in absolute value. -/
theorem abs_secondEigenvalue_le_spectralExpansion : |G.secondEigenvalue| ≤ G.spectralExpansion :=
  abs_le.2 ⟨G.neg_spectralExpansion_le_secondEigenvalue, G.secondEigenvalue_le_spectralExpansion⟩

/-- The second eigenvalue is at most one. -/
theorem secondEigenvalue_le_one : G.secondEigenvalue ≤ 1 :=
  G.secondEigenvalue_le_spectralExpansion.trans G.spectralExpansion_le_one

/-- The second eigenvalue is at least minus one. -/
theorem neg_one_le_secondEigenvalue : -1 ≤ G.secondEigenvalue :=
  (neg_le_neg G.spectralExpansion_le_one).trans G.neg_spectralExpansion_le_secondEigenvalue

/-- The correlation of any function with its image under the walk operator is at most its second
moment in absolute value. -/
theorem abs_expect_mul_walk_le_expect_sq (f : V → ℝ) :
    |𝔼 v, f v * G.walk f v| ≤ 𝔼 v, f v ^ 2 := by
  refine abs_le_of_sq_le_sq ?_ (expect_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    _ ≤ (𝔼 v, f v ^ 2) * 𝔼 v, G.walk f v ^ 2 := expect_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (𝔼 v, f v ^ 2) * 𝔼 v, f v ^ 2 :=
      mul_le_mul_of_nonneg_left (G.expect_walk_sq_le f) (expect_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := by ring

/-- The Cauchy–Schwarz inequality for a positive semidefinite walk operator. -/
private theorem sq_expect_mul_walk_le (h : ∀ f : V → ℝ, 0 ≤ 𝔼 v, f v * G.walk f v)
    (f g : V → ℝ) :
    (𝔼 v, f v * G.walk g v) ^ 2 ≤ (𝔼 v, f v * G.walk f v) * 𝔼 v, g v * G.walk g v := by
  have hgf : 𝔼 v, g v * G.walk f v = 𝔼 v, f v * G.walk g v := by
    rw [G.expect_mul_walk_comm]
    exact expect_congr rfl fun v _ ↦ mul_comm _ _
  have hd := discrim_le_zero (a := 𝔼 v, g v * G.walk g v) (b := 2 * 𝔼 v, f v * G.walk g v)
    (c := 𝔼 v, f v * G.walk f v) fun x ↦ by
    have hx := h (f + x • g)
    rw [map_add, map_smul] at hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    calc
      0 ≤ _ := hx
      _ = 𝔼 v, (f v * G.walk f v + x * (f v * G.walk g v + g v * G.walk f v) +
            x * x * (g v * G.walk g v)) := expect_congr rfl fun v _ ↦ by ring
      _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
          expect_add_distrib, hgf]
        ring
  rw [discrim] at hd
  linarith

/-- If the walk operator is positive semidefinite, `0 ≤ 𝔼 v, f v * G.walk f v` for every `f`, then
the spectral expansion is the second eigenvalue: `λ(G) = λ₂(G)`. -/
theorem spectralExpansion_eq_secondEigenvalue_of_nonneg
    (h : ∀ f : V → ℝ, 0 ≤ 𝔼 v, f v * G.walk f v) :
    G.spectralExpansion = G.secondEigenvalue := by
  refine le_antisymm ?_ G.secondEigenvalue_le_spectralExpansion
  have hlam : 0 ≤ G.secondEigenvalue := by
    rcases subsingleton_or_nontrivial V with hV | hV
    · rw [G.secondEigenvalue_eq_zero_of_subsingleton]
    obtain ⟨f, hf, hf0⟩ := exists_expect_eq_zero_ne_zero (V := V)
    exact nonneg_of_mul_nonneg_left ((h f).trans (G.expect_mul_walk_le_secondEigenvalue_mul hf))
      (Fintype.expect_sq_pos hf0)
  refine (spectralExpansion_le_iff hlam).2 fun f hf ↦ ?_
  have hW : 𝔼 v, f v * G.walk (G.walk f) v = 𝔼 v, G.walk f v ^ 2 := by
    rw [G.expect_mul_walk_comm]
    exact expect_congr rfl fun v _ ↦ (sq _).symm
  have h1 := G.expect_mul_walk_le_secondEigenvalue_mul hf
  have h2 := G.expect_mul_walk_le_secondEigenvalue_mul (G.expect_walk_eq_zero hf)
  have hcs := G.sq_expect_mul_walk_le h f (G.walk f)
  rw [hW] at hcs
  have ha : 0 ≤ 𝔼 v, G.walk f v ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha]
    positivity
  refine le_of_mul_le_mul_right ?_ ha
  calc
    _ = (𝔼 v, G.walk f v ^ 2) ^ 2 := by ring
    _ ≤ _ := hcs
    _ ≤ (G.secondEigenvalue * 𝔼 v, f v ^ 2) * (G.secondEigenvalue * 𝔼 v, G.walk f v ^ 2) :=
      mul_le_mul h1 h2 (h _) (le_trans (h f) h1)
    _ = _ := by ring

end SecondEigenvalue

section EdgeExpansion

variable [DecidableEq V]

/-- The **edge expansion** `h(G)`
[Hoory, Linial and Wigderson, Definition 2.1][HooryLinialWigderson2006]: the least ratio
`e(S, Sᶜ) / |S|` of the number `e(S, Sᶜ)` of edges leaving `S` to the size of `S`, over the nonempty
sets `S` of at most half of the vertices. It counts edges, so `0 ≤ h(G) ≤ |D|`;
[Arora and Barak, Section 21.2][AroraBarak09] divides it by the degree `|D|` instead. When `V` has
at most one vertex there is no such set, and `h(G) = 0` by convention. -/
noncomputable def edgeExpansion : ℝ :=
  ⨅ S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V},
    (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val

/-- The edge expansion is nonnegative. -/
theorem edgeExpansion_nonneg : 0 ≤ G.edgeExpansion :=
  Real.iInf_nonneg fun _ ↦ by positivity

/-- At least `h(G) |S|` edges leave every set `S` of at most half of the vertices. -/
theorem edgeExpansion_mul_card_le {S : Finset V} (hS : 2 * #S ≤ Fintype.card V) :
    G.edgeExpansion * #S ≤ #(G.interedges S Sᶜ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  have hb : BddBelow (Set.range fun S : {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} ↦
      (#(G.interedges S.val S.valᶜ) : ℝ) / #S.val) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩
  rw [← le_div_iff₀ (Nat.cast_pos.2 hne.card_pos)]
  exact ciInf_le hb ⟨S, hne, hS⟩

/-- On at least two vertices, `c ≤ h(G)` exactly when at least `c |S|` edges leave every set `S` of
at most half of the vertices. -/
theorem le_edgeExpansion_iff [Nontrivial V] {c : ℝ} :
    c ≤ G.edgeExpansion ↔
      ∀ S : Finset V, 2 * #S ≤ Fintype.card V → c * #S ≤ #(G.interedges S Sᶜ) := by
  refine ⟨fun h S hS ↦ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (G.edgeExpansion_mul_card_le hS), fun h ↦ ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have : Nonempty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
    ⟨⟨{v}, singleton_nonempty v, by rw [card_singleton, mul_one]; exact Fintype.one_lt_card⟩⟩
  exact le_ciInf fun S ↦
    (le_div_iff₀ (Nat.cast_pos.2 S.property.1.card_pos)).2 (h S.val S.property.2)

/-- On at most one vertex, `h(G) = 0` by convention. -/
theorem edgeExpansion_eq_zero_of_subsingleton [Subsingleton V] : G.edgeExpansion = 0 := by
  have : IsEmpty {S : Finset V // S.Nonempty ∧ 2 * #S ≤ Fintype.card V} :=
    ⟨fun ⟨S, hne, hS⟩ ↦ by
      have := Fintype.card_le_one_iff_subsingleton.2 ‹_›
      have := hne.card_pos
      omega⟩
  exact Real.iInf_of_isEmpty _

/-- The edge expansion is at most the degree `|D|`. -/
theorem edgeExpansion_le_card : G.edgeExpansion ≤ Fintype.card D := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [G.edgeExpansion_eq_zero_of_subsingleton]
    positivity
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h := G.edgeExpansion_mul_card_le (S := {v}) <| by
    rw [card_singleton, mul_one]
    exact Fintype.one_lt_card
  have h' := G.card_interedges_add_card_interedges_compl {v} {v}
  rw [card_singleton, Nat.cast_one, mul_one] at h
  rw [card_singleton, one_mul] at h'
  exact h.trans (Nat.cast_le.2 (by omega))

/-- At least `h(G) |V| / 3` edges leave every set of between a third and two thirds of the
vertices: the set, or its complement, has at most half and at least a third of the vertices. -/
theorem edgeExpansion_mul_card_div_three_le_card_interedges {S : Finset V}
    (h₁ : Fintype.card V ≤ 3 * #S) (h₂ : 3 * #S ≤ 2 * Fintype.card V) :
    G.edgeExpansion * Fintype.card V / 3 ≤ #(G.interedges S Sᶜ) := by
  have hc := card_add_card_compl S
  rcases le_or_gt (2 * #S) (Fintype.card V) with h | h
  · have hS : (Fintype.card V : ℝ) ≤ 3 * #S := by exact_mod_cast h₁
    have := G.edgeExpansion_mul_card_le h
    nlinarith [G.edgeExpansion_nonneg]
  · have hle : 2 * #Sᶜ ≤ Fintype.card V := by omega
    have hS : (Fintype.card V : ℝ) ≤ 3 * #Sᶜ := by exact_mod_cast (show _ ≤ _ by omega)
    have := G.edgeExpansion_mul_card_le hle
    rw [compl_compl, card_interedges_comm] at this
    nlinarith [G.edgeExpansion_nonneg]

end EdgeExpansion

section Cheeger

variable [DecidableEq V]

/-- **The easy half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09]: on at least two vertices,
`|D| (1 - λ₂(G)) / 2 ≤ h(G)`. -/
theorem card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion [Nontrivial V] :
    Fintype.card D * (1 - G.secondEigenvalue) / 2 ≤ G.edgeExpansion := by
  refine G.le_edgeExpansion_iff.2 fun S hS ↦ le_trans ?_
    (G.le_card_interedges_compl_of_expect_mul_walk_le
      (fun _ hf ↦ G.expect_mul_walk_le_secondEigenvalue_mul hf) S)
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card V : ℝ) ≤ 2 * #Sᶜ := by
    have := card_compl_add_card S
    exact_mod_cast (show Fintype.card V ≤ 2 * #Sᶜ by omega)
  have hA : 0 ≤ (1 - G.secondEigenvalue) * Fintype.card D * #S :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 G.secondEigenvalue_le_one) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos hn]
  nlinarith [mul_le_mul_of_nonneg_left hc hA]

variable {G} in
/-- By the easy half of Cheeger's inequality, a regular multigraph on at least two vertices of
spectral expansion at most `μ` has edge expansion at least `|D| (1 - μ) / 2`. -/
theorem le_edgeExpansion_of_spectralExpansion_le [Nontrivial V] {μ : ℝ}
    (hG : G.spectralExpansion ≤ μ) :
    Fintype.card D * (1 - μ) / 2 ≤ G.edgeExpansion := by
  refine le_trans ?_ G.card_mul_one_sub_secondEigenvalue_div_two_le_edgeExpansion
  have := G.secondEigenvalue_le_spectralExpansion.trans hG
  gcongr

omit [Fintype V] in
/-- Summing edge multiplicities over `A × B` counts the darts from `A` to `B`. -/
theorem sum_edgeCount_eq_card_interedges (A B : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, G.edgeCount u v = #(G.interedges A B) := by
  rw [interedges, card_filter, sum_product]
  refine sum_congr rfl fun u _ ↦ ?_
  calc ∑ v ∈ B, G.edgeCount u v
      = ∑ v ∈ B, ∑ i : D, if G.neighbor u i = v then 1 else 0 :=
        sum_congr rfl fun v _ ↦ by rw [edgeCount_eq_card_filter, card_filter]
    _ = ∑ i : D, ∑ v ∈ B, if G.neighbor u i = v then 1 else 0 := sum_comm
    _ = ∑ i : D, if G.neighbor u i ∈ B then 1 else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases h : G.neighbor u i ∈ B <;> simp [h]

/-- Weighting `f` by the edge multiplicities out of `u` equals `|D| · G.walk f u`. -/
private theorem sum_edgeCount_mul_eq (f : V → ℝ) (u : V) :
    ∑ v, (G.edgeCount u v : ℝ) * f v = Fintype.card D * G.walk f u := by
  rw [walk_apply, Fintype.card_mul_expect]
  calc ∑ v, (G.edgeCount u v : ℝ) * f v
      = ∑ v, ∑ i : D, if G.neighbor u i = v then f v else 0 := by
        refine sum_congr rfl fun v _ ↦ ?_
        rw [edgeCount_eq_card_filter, card_filter, Nat.cast_sum, sum_mul]
        simp [ite_mul]
    _ = ∑ i : D, ∑ v, if G.neighbor u i = v then f v else 0 := sum_comm
    _ = ∑ i : D, f (G.neighbor u i) := by simp

/-- The edge-multiplicity Dirichlet sum equals `|V| |D| (𝔼 f² - 𝔼 f · G.walk f)`. -/
private theorem half_sum_edgeCount_sub_sq (f : V → ℝ) :
    (1 / 2) * ∑ u, ∑ v, (G.edgeCount u v : ℝ) * (f u - f v) ^ 2 =
      Fintype.card V * Fintype.card D * (𝔼 v, f v ^ 2 - 𝔼 v, f v * G.walk f v) := by
  have hsq : ∑ u, ∑ v, (G.edgeCount u v : ℝ) * f u ^ 2 =
      Fintype.card V * Fintype.card D * 𝔼 v, f v ^ 2 := by
    simp_rw [← sum_mul, ← Nat.cast_sum, G.sum_edgeCount, ← mul_sum, ← Fintype.card_mul_expect]
    ring
  have hsq' : ∑ u, ∑ v, (G.edgeCount u v : ℝ) * f v ^ 2 =
      Fintype.card V * Fintype.card D * 𝔼 v, f v ^ 2 := by
    rw [sum_comm]
    simpa only [G.edgeCount_comm] using hsq
  have hcross : ∑ u, ∑ v, (G.edgeCount u v : ℝ) * (f u * f v) =
      Fintype.card V * Fintype.card D * 𝔼 v, f v * G.walk f v := by
    have hinner (u : V) :
        ∑ v, (G.edgeCount u v : ℝ) * (f u * f v) = Fintype.card D * (f u * G.walk f u) := by
      have h := congrArg (f u * ·) (G.sum_edgeCount_mul_eq f u)
      rw [mul_sum] at h
      convert h using 1
      · exact sum_congr rfl fun v _ ↦ by ring
      · ring
    simp_rw [hinner, ← mul_sum, ← Fintype.card_mul_expect]
    ring
  calc (1 / 2) * ∑ u, ∑ v, (G.edgeCount u v : ℝ) * (f u - f v) ^ 2
      = (1 / 2) * ∑ u, ∑ v, ((G.edgeCount u v : ℝ) * f u ^ 2 +
          (G.edgeCount u v : ℝ) * f v ^ 2 - 2 * ((G.edgeCount u v : ℝ) * (f u * f v))) := by
        congr 1; exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
    _ = (1 / 2) * ((∑ u, ∑ v, (G.edgeCount u v : ℝ) * f u ^ 2) +
          (∑ u, ∑ v, (G.edgeCount u v : ℝ) * f v ^ 2) -
          2 * ∑ u, ∑ v, (G.edgeCount u v : ℝ) * (f u * f v)) := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    _ = _ := by rw [hsq, hsq', hcross]; ring

/-- **Edge expansion bounds the second eigenvalue**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09]: if `c ≥ 0` and at least `c |S|` edges leave every set
`S` of at most half of the vertices, then `𝔼 v, f v * G.walk f v ≤ (1 - c ^ 2 / (2 |D| ^ 2)) 𝔼 f²`
for every `f` of expectation zero. This is the hard half of the discrete Cheeger inequality in
one-sided form, converse to `le_card_interedges_compl_of_expect_mul_walk_le`. -/
theorem expect_mul_walk_le_of_mul_card_le_card_interedges_compl {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : ∀ S : Finset V, 2 * #S ≤ Fintype.card V → c * #S ≤ #(G.interedges S Sᶜ))
    {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    𝔼 v, f v * G.walk f v ≤ (1 - c ^ 2 / (2 * Fintype.card D ^ 2)) * 𝔼 v, f v ^ 2 := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have hW (v : V) : G.walk f v = 0 := by rw [walk_apply, univ_eq_empty, expect_empty]
    simp only [hW, mul_zero, expect_const_zero, Fintype.card_eq_zero, Nat.cast_zero]
    rw [zero_pow two_ne_zero, mul_zero, div_zero, sub_zero, one_mul]
    exact expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [eq_zero_of_expect_eq_zero hf]
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  let cw : V → V → ℝ := fun u v ↦ (G.edgeCount u v : ℝ)
  let w : V → ℝ := fun _ ↦ (Fintype.card D : ℝ)
  have hcw_nn : ∀ u v, 0 ≤ cw u v := fun _ _ ↦ Nat.cast_nonneg _
  have hcw_symm : ∀ u v, cw u v = cw v u := fun u v ↦ congrArg Nat.cast (G.edgeCount_comm u v)
  have hw_ge : ∀ u, ∑ v, cw u v ≤ w u := fun u ↦ le_of_eq (by
    simp only [cw, w, ← Nat.cast_sum, G.sum_edgeCount])
  have hW_eq : ∑ u : V, w u = Fintype.card V * Fintype.card D := by
    simp only [w, sum_const, card_univ, nsmul_eq_mul]
  have hW : 0 < ∑ u : V, w u := by rw [hW_eq]; positivity
  let P := Cslib.Probability.MarkovChain.ofSymmetricWeights cw w hcw_nn hw_ge
  let π := Cslib.Probability.MarkovChain.stationaryOfWeights w
    (fun u ↦ (sum_nonneg fun v _ ↦ hcw_nn u v).trans (hw_ge u)) hW
  have hrev : P.IsReversible π :=
    Cslib.Probability.MarkovChain.isReversible_ofSymmetricWeights cw w hcw_nn hcw_symm hw_ge hW
  have hπ (u : V) : (π u).toReal = (Fintype.card V : ℝ)⁻¹ := by
    rw [Cslib.Probability.MarkovChain.stationaryOfWeights_apply_toReal, hW_eq]
    dsimp only [w]
    field_simp [hn.ne', hd.ne']
  have hnt : π.support.Nontrivial := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    exact ⟨a, (Cslib.Probability.MarkovChain.stationaryOfWeights_ne_zero_iff _ _ _ _).2 hd.ne',
      b, (Cslib.Probability.MarkovChain.stationaryOfWeights_ne_zero_iff _ _ _ _).2 hd.ne', hab⟩
  have hcond : c / Fintype.card D ≤ P.conductance π := by
    refine (P.le_conductance_iff hnt).2 fun A _ hA_half ↦ ?_
    have hA_mass : ∑ u ∈ A, (π u).toReal = (#A : ℝ) / Fintype.card V := by
      simp only [hπ, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hA2 : 2 * #A ≤ Fintype.card V := by
      have hR : 2 * (#A : ℝ) ≤ Fintype.card V := by
        rw [hA_mass, div_le_iff₀ hn] at hA_half
        linarith
      exact_mod_cast hR
    have hflow : P.edgeFlow π A Aᶜ =
        (#(G.interedges A Aᶜ) : ℝ) / (Fintype.card V * Fintype.card D) := by
      rw [Cslib.Probability.MarkovChain.edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _
        disjoint_compl_right, hW_eq]
      exact congrArg (· / _) (by
        dsimp only [cw]; exact_mod_cast G.sum_edgeCount_eq_card_interedges A Aᶜ)
    rw [hA_mass, hflow, div_mul_div_comm, mul_comm (Fintype.card D : ℝ)]
    exact div_le_div_of_nonneg_right (hc A hA2) (by positivity)
  have hgap : c ^ 2 / (2 * Fintype.card D ^ 2) ≤ P.spectralGap π := by
    have hsq : (c / Fintype.card D) ^ 2 / 2 ≤ P.conductance π ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg hc₀ hd.le) hcond 2) zero_le_two
    have hcheeger := hrev.conductance_sq_div_two_le_spectralGap
    have hrew : (c / Fintype.card D) ^ 2 / 2 = c ^ 2 / (2 * Fintype.card D ^ 2) := by ring
    linarith only [hsq, hcheeger, hrew]
  have hsum_f : ∑ u, (π u).toReal * f u = 0 := by
    simp_rw [hπ]
    rw [← mul_sum, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card, hf]
  have hsum_sq : ∑ u, (π u).toReal * f u ^ 2 = 𝔼 u, f u ^ 2 := by
    simp_rw [hπ]
    rw [← mul_sum, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card]
  have hdir : P.dirichletForm π f = 𝔼 v, f v ^ 2 - 𝔼 v, f v * G.walk f v := by
    rw [Cslib.Probability.MarkovChain.dirichletForm_ofSymmetricWeights, hW_eq,
      G.half_sum_edgeCount_sub_sq f, mul_div_cancel_left₀ _ (by positivity)]
  have hpoinc := P.spectralGap_mul_le_dirichletForm π f
  rw [hsum_f] at hpoinc
  simp only [sub_zero, hsum_sq, hdir] at hpoinc
  have hlb := mul_le_mul_of_nonneg_right hgap (expect_nonneg (s := univ) fun v _ ↦ sq_nonneg (f v))
  linarith only [hlb, hpoinc]

/-- **The hard half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09], as a bound on the second eigenvalue:
`λ₂(G) ≤ 1 - h(G) ^ 2 / (2 |D| ^ 2)`. -/
theorem secondEigenvalue_le_one_sub_edgeExpansion_sq_div :
    G.secondEigenvalue ≤ 1 - G.edgeExpansion ^ 2 / (2 * Fintype.card D ^ 2) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [G.secondEigenvalue_eq_zero_of_subsingleton, G.edgeExpansion_eq_zero_of_subsingleton,
      zero_pow two_ne_zero, zero_div, sub_zero]
    exact zero_le_one
  exact G.secondEigenvalue_le_iff.2 fun _ ↦
    G.expect_mul_walk_le_of_mul_card_le_card_interedges_compl G.edgeExpansion_nonneg
      fun _ ↦ G.edgeExpansion_mul_card_le

/-- **The hard half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09], squared: `h(G) ^ 2 ≤ 2 |D| ^ 2 (1 - λ₂(G))`. -/
theorem edgeExpansion_sq_le :
    G.edgeExpansion ^ 2 ≤ 2 * Fintype.card D ^ 2 * (1 - G.secondEigenvalue) := by
  rcases (Fintype.card D).eq_zero_or_pos with hD | hD
  · have h := G.edgeExpansion_le_card
    rw [hD, Nat.cast_zero] at h ⊢
    rw [le_antisymm h G.edgeExpansion_nonneg]
    simp
  have h := G.secondEigenvalue_le_one_sub_edgeExpansion_sq_div
  rw [← div_le_iff₀' (by positivity)]
  linarith

/-- **The hard half of Cheeger's inequality**
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006]
[Arora and Barak, Section 21.2][AroraBarak09]: `h(G) ≤ |D| √(2 (1 - λ₂(G)))`. -/
theorem edgeExpansion_le_card_mul_sqrt :
    G.edgeExpansion ≤ Fintype.card D * √(2 * (1 - G.secondEigenvalue)) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg (Fintype.card D)), ← Real.sqrt_mul (sq_nonneg _),
    ← mul_assoc, mul_comm (_ ^ 2 : ℝ) 2]
  exact (le_abs_self _).trans (Real.abs_le_sqrt G.edgeExpansion_sq_le)

end Cheeger

end Cslib.RotationMap
