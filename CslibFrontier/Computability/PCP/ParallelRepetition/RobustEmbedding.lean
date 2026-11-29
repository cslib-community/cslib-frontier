/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.PCP.ParallelRepetition
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fortified Bipartite Games and Robust Embeddings for Parallel Repetition

This module defines finite bipartite two-prover games, rectangular subgames, fortification,
general repeated games with uniform marginals, product embedding maps, robust embeddings, and
randomized coordinate embeddings, and proves unconditionally that full parallel repetition admits
robust embeddings via correlated sampling.

## Main definitions

* `Cslib.PCP.ParallelRepetition.SetsClose`: closeness of finite sets via
  total variation distance of their uniform distributions.
* `Cslib.PCP.ParallelRepetition.BipartiteGame`: finite two-prover
  one-round game on a bipartite multigraph, with regularity, parallel-edge count, edge-density
  expansion, rectangular subgames, fortification, and bridge to `Cslib.PCP.TwoProverGame`.
* `Cslib.PCP.ParallelRepetition.RepeatedGame`: a `k`-repeated subgame
  `H ⊆ G^k`, its size blowup, and the uniform marginals property.
* `Cslib.PCP.ParallelRepetition.EmbeddingMap` and
  `Cslib.PCP.ParallelRepetition.HasRobustEmbedding`: deterministic product
  embeddings and robust embeddings of a base game into coordinates of a repeated game.
* `Cslib.PCP.ParallelRepetition.ParallelRepetitionScheme`: general
  `k`-parallel repetition scheme on canonical finite games with size blowup.
* `Cslib.PCP.ParallelRepetition.HasImplicitEmbedding` and
  `Cslib.PCP.ParallelRepetition.HasFixedCoordImplicitEmbedding`:
  randomized coordinate embedding properties on conditioned winning events.

## Main results

* `Cslib.PCP.ParallelRepetition.dist_uniformOfFinset_of_subset` and
  `Cslib.PCP.ParallelRepetition.setsClose_iff_card_sdiff_le`: exact
  statistical distance formulas for nested finite sets.
* `Cslib.PCP.ParallelRepetition.BipartiteGame.toTwoProverGame_value_eq`:
  exact value preservation between `BipartiteGame` and `Cslib.PCP.TwoProverGame`.
* `Cslib.PCP.ParallelRepetition.holenstein_implicit_lemma`: unconditional
  fixed-coordinate randomized embedding for finite two-prover games from correlated sampling.
* `Cslib.PCP.ParallelRepetition.robustEmbedding_of_implicit_lemma`:
  derandomization from randomized coordinate embeddings to deterministic robust embeddings.
* `Cslib.PCP.ParallelRepetition.rao_main_lemma_of_implicit_lemma` and
  `Cslib.PCP.ParallelRepetition.parallel_repetition_of_rao_main_lemma`:
  single-step conditional winning probability bound and iterative exponential soundness decay.
* `Cslib.PCP.ParallelRepetition.exists_robust_embedding_fullRepeated`:
  unconditional existence of robust embeddings into the full `k`-fold parallel repetition `G^k`.
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

universe u v

/-! ### Close finite sets via total variation distance -/

/-- Two nonempty finite sets `A` and `B` are `ε`-close if their uniform distributions are within
statistical (total variation) distance `ε`. -/
@[expose] def SetsClose {α : Type*} [Fintype α] (A B : Finset α) (ε : ℝ) : Prop :=
  ∃ (hA : A.Nonempty) (hB : B.Nonempty),
    dist (Cslib.Probability.PMF.uniformOfFinset A hA)
      (Cslib.Probability.PMF.uniformOfFinset B hB) ≤ ε

/-- For nonempty finite sets with `A ⊆ B`, the statistical distance between `uniformOfFinset A`
and `uniformOfFinset B` equals `1 - |A| / |B| = |B \ A| / |B|`. -/
theorem dist_uniformOfFinset_of_subset {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ⊆ B) :
    dist (Cslib.Probability.PMF.uniformOfFinset A hA)
        (Cslib.Probability.PMF.uniformOfFinset B hB) =
      ((B \ A).card : ℝ) / B.card := by
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hle : (A.card : ℝ) ≤ B.card := Nat.cast_le.mpr (Finset.card_le_card hAB)
  have hinv : (B.card : ℝ)⁻¹ ≤ (A.card : ℝ)⁻¹ := inv_anti₀ hApos hle
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm (x : α) :
      |(Cslib.Probability.PMF.uniformOfFinset A hA x).toReal -
          (Cslib.Probability.PMF.uniformOfFinset B hB x).toReal| =
        (if x ∈ A then (A.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹ else 0) +
        (if x ∈ B \ A then (B.card : ℝ)⁻¹ else 0) := by
    simp only [Cslib.Probability.PMF.uniformOfFinset_apply]
    by_cases hxA : x ∈ A
    · have hxB : x ∈ B := hAB hxA
      have hxBA : x ∉ B \ A := by simp [hxA]
      simp only [hxA, hxB, hxBA, ite_true, ite_false, add_zero, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      exact abs_of_nonneg (sub_nonneg.mpr hinv)
    · by_cases hxB : x ∈ B
      · have hxBA : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        simp only [hxA, hxB, hxBA, ite_false, ite_true, zero_add, ENNReal.toReal_zero,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, zero_sub, abs_neg]
        exact abs_of_nonneg (inv_nonneg.mpr hBpos.le)
      · have hxBA : x ∉ B \ A := by simp [hxB]
        simp [hxA, hxB, hxBA]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hdiff : ((B \ A).card : ℝ) = (B.card : ℝ) - (A.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hAB, Nat.cast_sub (Finset.card_le_card hAB)]
  field_simp [hApos.ne', hBpos.ne']
  linarith

/-- Subset characterization of `SetsClose`: if `A ⊆ B` and `A` is nonempty, then `SetsClose A B ε`
holds iff `|(B \ A)| ≤ ε * |B|`. -/
theorem setsClose_iff_card_sdiff_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Finset α} (hA : A.Nonempty) (hAB : A ⊆ B) (ε : ℝ) :
    SetsClose A B ε ↔ ((B \ A).card : ℝ) ≤ ε * B.card := by
  have hB : B.Nonempty := hA.mono hAB
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  constructor
  · rintro ⟨_, _, hd⟩
    rw [dist_uniformOfFinset_of_subset hA hB hAB, div_le_iff₀ hBpos] at hd
    exact hd
  · intro h
    refine ⟨hA, hB, ?_⟩
    rw [dist_uniformOfFinset_of_subset hA hB hAB, div_le_iff₀ hBpos]
    exact h

/-! ### Two-prover one-round games on bipartite multigraphs -/

/-- A two-prover one-round game `G = (X, Y, E, π, Σ)` played on a bipartite (multi)graph.
Each edge index `e : E` connects question `left e : X` to question
`right e : Y` with acceptance relation `accepts e : Σ → Σ → Prop`. -/
@[ext]
structure BipartiteGame (X Y E A : Type*) where
  /-- The first prover's question endpoint of an edge. -/
  left : E → X
  /-- The second prover's question endpoint of an edge. -/
  right : E → Y
  /-- The constraint `π_e ⊆ A × A` for each edge `e : E`. -/
  accepts : E → A → A → Prop

namespace BipartiteGame

variable {X Y E A : Type*} (G : BipartiteGame X Y E A)

/-- The pair of endpoints `(left e, right e) ∈ X × Y` of an edge `e`. -/
@[expose] def endpoints (e : E) : X × Y := (G.left e, G.right e)

/-- The size `|G| = |E|` of a finite game. -/
@[expose] def size [Fintype E] : ℕ := Fintype.card E

/-- The left degree of `x : X` in the underlying bipartite graph. -/
@[expose] noncomputable def leftDeg [Fintype E] (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : E => G.left e = x).card

/-- The right degree of `y : Y` in the underlying bipartite graph. -/
@[expose] noncomputable def rightDeg [Fintype E] (y : Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : E => G.right e = y).card

/-- The underlying bipartite graph of `G` is `d`-regular. -/
@[expose] def IsRegular [Fintype E] (d : ℕ) : Prop :=
  (∀ x : X, G.leftDeg x = d) ∧ (∀ y : Y, G.rightDeg y = d)

/-- The number of parallel (duplicate-endpoint) edges in `G`: `|E| - |{(left e, right e)}|`. -/
@[expose] noncomputable def parallelEdgeCount [Fintype E] : ℕ := by
  classical
  exact Fintype.card E - (Finset.univ.image G.endpoints).card

/-- The number of edges of `G` with endpoints in `S × T`. -/
@[expose] noncomputable def rectEdgeCount [Fintype E] (S : Finset X) (T : Finset Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : E => G.left e ∈ S ∧ G.right e ∈ T).card

/-- The edge-density expansion property for rectangles `S × T` with `|S| ≥ δ|X|, |T| ≥ δ|Y|`. -/
@[expose] def HasEdgeExpansion [Fintype X] [Fintype Y] [Fintype E] (d : ℕ) (δ ε : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y),
    δ * Fintype.card X ≤ S.card → δ * Fintype.card Y ≤ T.card →
    |(G.rectEdgeCount S T : ℝ) / ((S.card : ℝ) * T.card) - (d : ℝ) / Fintype.card Y| ≤
      ε * ((d : ℝ) / Fintype.card Y)

/-- The winning probability of a deterministic strategy `(ψX, ψY)` on `G`. -/
@[expose] noncomputable def winProb [Fintype E] (ψX : X → A) (ψY : Y → A) : ℝ := by
  classical
  exact ((Finset.univ.filter fun e : E =>
    G.accepts e (ψX (G.left e)) (ψY (G.right e))).card : ℝ) / Fintype.card E

/-- The value `val(G)` of a game: maximum winning probability over deterministic strategies. -/
@[expose] noncomputable def val [Fintype E] : ℝ :=
  ⨆ (ψX : X → A) (ψY : Y → A), G.winProb ψX ψY

/-- The rectangular subgame `G_{S × T}` induced by edges with endpoints in `S × T`. -/
@[expose] def rectSubgame (S : Finset X) (T : Finset Y) :
    BipartiteGame X Y {e : E // G.left e ∈ S ∧ G.right e ∈ T} A where
  left e := G.left e.val
  right e := G.right e.val
  accepts e := G.accepts e.val

/-- **Fortified games**: `G` is
`(δ, ε)`-fortified iff every rectangular subgame `G_{S × T}` with `|S| ≥ δ|X|` and `|T| ≥ δ|Y|`
has `val(G_{S × T}) ≤ val(G) + ε`. -/
@[expose] def IsFortified [Fintype X] [Fintype Y] [Fintype E] (δ ε : ℝ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y),
    δ * Fintype.card X ≤ S.card → δ * Fintype.card Y ≤ T.card →
    let : Fintype {e : E // G.left e ∈ S ∧ G.right e ∈ T} := Fintype.ofFinite _
    (G.rectSubgame S T).val ≤ G.val + ε

/-- The `k`-fold parallel repetition `G^k`. -/
@[expose] def pow (k : ℕ) : BipartiteGame (Fin k → X) (Fin k → Y) (Fin k → E) (Fin k → A) where
  left e i := G.left (e i)
  right e i := G.right (e i)
  accepts e a b := ∀ i, G.accepts (e i) (a i) (b i)

/-! ### Basic semantic API for `BipartiteGame` -/

theorem sum_leftDeg [Fintype X] [Fintype E] : ∑ x : X, G.leftDeg x = Fintype.card E := by
  classical
  simp only [leftDeg]
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp
  · intro x _ x' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hne (hx.symm.trans hx')

theorem sum_rightDeg [Fintype Y] [Fintype E] : ∑ y : Y, G.rightDeg y = Fintype.card E := by
  classical
  simp only [rightDeg]
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp
  · intro y _ y' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hy hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    exact hne (hy.symm.trans hy')

theorem card_edges_eq_mul_of_isRegular [Fintype X] [Fintype Y] [Fintype E] {d : ℕ}
    (hreg : G.IsRegular d) :
    Fintype.card E = Fintype.card X * d ∧ Fintype.card E = Fintype.card Y * d := by
  constructor
  · rw [← G.sum_leftDeg]
    simp [hreg.1]
  · rw [← G.sum_rightDeg]
    simp [hreg.2]

theorem card_left_eq_card_right_of_isRegular [Fintype X] [Fintype Y] [Fintype E] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegular d) : Fintype.card X = Fintype.card Y := by
  have ⟨hX, hY⟩ := G.card_edges_eq_mul_of_isRegular hreg
  exact Nat.eq_of_mul_eq_mul_right hd (hX.symm.trans hY)

theorem winProb_nonneg [Fintype E] (ψX : X → A) (ψY : Y → A) : 0 ≤ G.winProb ψX ψY := by
  classical
  unfold winProb
  positivity

theorem winProb_le_one [Fintype E] (ψX : X → A) (ψY : Y → A) : G.winProb ψX ψY ≤ 1 := by
  classical
  unfold winProb
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

section FiniteVal

variable [Finite X] [Finite Y] [Fintype E] [Finite A]

omit [Finite X] in
private theorem bddAbove_winProb (ψX : X → A) : BddAbove (Set.range (G.winProb ψX)) :=
  (Set.finite_range _).bddAbove

omit [Finite Y] in
private theorem bddAbove_iSup_winProb :
    BddAbove (Set.range fun ψX : X → A => ⨆ ψY : Y → A, G.winProb ψX ψY) :=
  (Set.finite_range _).bddAbove

theorem winProb_le_val (ψX : X → A) (ψY : Y → A) : G.winProb ψX ψY ≤ G.val :=
  (le_ciSup (G.bddAbove_winProb ψX) ψY).trans (le_ciSup G.bddAbove_iSup_winProb ψX)

theorem exists_winProb_eq_val [Nonempty A] :
    ∃ (ψX : X → A) (ψY : Y → A), G.winProb ψX ψY = G.val := by
  obtain ⟨ψX, hX⟩ := exists_eq_ciSup_of_finite
    (f := fun ψX : X → A => ⨆ ψY : Y → A, G.winProb ψX ψY)
  obtain ⟨ψY, hY⟩ := exists_eq_ciSup_of_finite (f := G.winProb ψX)
  exact ⟨ψX, ψY, hY.trans hX⟩

theorem val_nonneg [Nonempty A] : 0 ≤ G.val := by
  obtain ⟨ψX, ψY, h⟩ := G.exists_winProb_eq_val
  exact h ▸ G.winProb_nonneg ψX ψY

theorem val_le_one [Nonempty A] : G.val ≤ 1 := by
  obtain ⟨ψX, ψY, h⟩ := G.exists_winProb_eq_val
  exact h ▸ G.winProb_le_one ψX ψY

end FiniteVal

/-- Cardinality of the edge type of `G.rectSubgame S T` equals `G.rectEdgeCount S T`. -/
theorem card_rectSubgame_edges [Fintype E] (S : Finset X) (T : Finset Y)
    [Fintype {e : E // G.left e ∈ S ∧ G.right e ∈ T}] :
    Fintype.card {e : E // G.left e ∈ S ∧ G.right e ∈ T} = G.rectEdgeCount S T := by
  classical
  unfold rectEdgeCount
  rw [Fintype.card_subtype]

/-- Bridge from a simple `BipartiteGame` (where constraints depend only on endpoints `(x, y)` and
`E` is nonempty) to `Cslib.PCP.TwoProverGame`. -/
@[expose] noncomputable def toTwoProverGame [Fintype E] [Nonempty E]
    (P : X → Y → A → A → Prop) : Cslib.PCP.TwoProverGame X Y A A where
  questions := (Cslib.Probability.PMF.uniformOfFintype E).map G.endpoints
  accepts := P

/-- When `G.accepts e` agrees with `P (G.left e) (G.right e)`, the winning probability on
`G.toTwoProverGame P` equals `G.winProb`. -/
theorem toTwoProverGame_winProb_eq [Fintype E] [Nonempty E]
    (P : X → Y → A → A → Prop)
    (hP : ∀ e a b, G.accepts e a b ↔ P (G.left e) (G.right e) a b)
    (ψX : X → A) (ψY : Y → A) :
    (G.toTwoProverGame P).winProb ψX ψY = G.winProb ψX ψY := by
  classical
  rw [Cslib.PCP.TwoProverGame.winProb, toTwoProverGame, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, winProb]
  congr 2
  refine congrArg Finset.card ?_
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
    Set.mem_ofPred_eq, endpoints, hP]

/-- Under the same compatibility hypothesis, `Cslib.PCP.TwoProverGame.value` equals `G.val`. -/
theorem toTwoProverGame_value_eq [Fintype E] [Nonempty E]
    (P : X → Y → A → A → Prop)
    (hP : ∀ e a b, G.accepts e a b ↔ P (G.left e) (G.right e) a b) :
    (G.toTwoProverGame P).value = G.val := by
  unfold Cslib.PCP.TwoProverGame.value val
  simp_rw [G.toTwoProverGame_winProb_eq P hP]

end BipartiteGame

/-! ### Repeated games, uniform marginals, and robust embeddings -/

/-- A `k`-repeated game `H ⊆ G^k`: a nonempty subset `edges ⊆ E^k` of `k`-tuples
of edges of the base game `G`. -/
@[ext]
structure RepeatedGame {X Y E A : Type*} (G : BipartiteGame X Y E A) (k : ℕ) where
  /-- The subset of `k`-tuples of base-game edges asked in `H`. -/
  edges : Finset (Fin k → E)
  /-- A repeated game has at least one question tuple. -/
  nonempty : edges.Nonempty

namespace RepeatedGame

variable {X Y E A : Type*} {G : BipartiteGame X Y E A} {k : ℕ} (H : RepeatedGame G k)

/-- The size `|H| = |E_H|` of a repeated game. -/
@[expose] def size : ℕ := H.edges.card

/-- The size blowup `|H| / |G|` of `H` over `G`. -/
@[expose] noncomputable def blowup [Fintype E] : ℝ := (H.edges.card : ℝ) / Fintype.card E

/-- **Uniform marginals property**: for every coordinate `j : Fin k` and every
base-game edge `e : E`, the fraction of tuples in `H` whose `j`-th coordinate equals `e` is
`1 / |E|`. -/
@[expose] def HasUniformMarginals [Fintype E] : Prop :=
  ∀ (j : Fin k) (e : E),
    let : DecidableEq E := Classical.decEq E
    ((H.edges.filter fun eb => eb j = e).card : ℝ) / H.edges.card = 1 / Fintype.card E

/-- The set of edge tuples `eb ∈ E_H` on which strategy `(ψX, ψY)` wins all coordinates in `C`. -/
@[expose] noncomputable def winsOnEdges (ψX : (Fin k → X) → (Fin k → A))
    (ψY : (Fin k → Y) → (Fin k → A)) (C : Finset (Fin k)) : Finset (Fin k → E) := by
  classical
  exact H.edges.filter fun eb =>
    ∀ j ∈ C, G.accepts (eb j) (ψX (fun i => G.left (eb i)) j) (ψY (fun i => G.right (eb i)) j)

/-- The probability `Pr_{eb ∈ E_H}[eb ∈ W_C^ψ]` that `(ψX, ψY)` wins all coordinates in `C`. -/
@[expose] noncomputable def winProbOn (ψX : (Fin k → X) → (Fin k → A))
    (ψY : (Fin k → Y) → (Fin k → A)) (C : Finset (Fin k)) : ℝ :=
  ((H.winsOnEdges ψX ψY C).card : ℝ) / H.edges.card

/-- A repeated-game question pair `(xb, yb) ∈ X^k × Y^k` belongs to the winning subgame `W_C^ψ`
when it is realized by some edge tuple `eb ∈ E_H` on which `(ψX, ψY)` wins every round in `C`. -/
@[expose] def WinsAt (ψX : (Fin k → X) → (Fin k → A)) (ψY : (Fin k → Y) → (Fin k → A))
    (C : Finset (Fin k)) (xb : Fin k → X) (yb : Fin k → Y) : Prop :=
  ∃ eb ∈ H.winsOnEdges ψX ψY C,
    (fun i => G.left (eb i)) = xb ∧ (fun i => G.right (eb i)) = yb

end RepeatedGame

/-- A product **embedding map** `Emb : X × Y → X^k × Y^k`, `Emb(x, y) = (fX x, fY y)`. -/
@[ext]
structure EmbeddingMap (X Y : Type*) (k : ℕ) where
  /-- Left-prover question map `fX : X → X^k`. -/
  fX : X → (Fin k → X)
  /-- Right-prover question map `fY : Y → Y^k`. -/
  fY : Y → (Fin k → Y)

/-- An embedding map embeds into coordinate `i : Fin k` iff `fX(x)_i = x` and `fY(y)_i = y`
for all `x, y`. -/
@[expose] def EmbeddingMap.IsCoordinateEmbedding {X Y : Type*} {k : ℕ}
    (emb : EmbeddingMap X Y k) (i : Fin k) : Prop :=
  (∀ x : X, emb.fX x i = x) ∧ (∀ y : Y, emb.fY y i = y)

/-- **Robust embedding into a repeated game**:
`G` has a `(γ, ε)`-robust embedding into a coordinate of `H ⊆ G^k` iff for
every strategy `(ψX, ψY)` for `H` and every proper subset `C ⊊ Fin k`, there exist a coordinate
`i ∉ C` and a coordinate embedding map `emb` into `i` such that whenever `Pr[W_C] ≥ γ(|C|)`, we
have `Pr_{e ∈ E}[emb(left e, right e) ∈ W_C] ≥ 1 - ε`.

Note: `C ≠ Finset.univ` is required since `[k] \ [k]` is empty. -/
@[expose] def HasRobustEmbedding {X Y E A : Type*} [Fintype E] {G : BipartiteGame X Y E A} {k : ℕ}
    (H : RepeatedGame G k) (γ : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ (ψX : (Fin k → X) → (Fin k → A)) (ψY : (Fin k → Y) → (Fin k → A))
    (C : Finset (Fin k)), C ≠ Finset.univ →
    ∃ (i : Fin k) (emb : EmbeddingMap X Y k),
      i ∉ C ∧ emb.IsCoordinateEmbedding i ∧
      (γ C.card ≤ H.winProbOn ψX ψY C →
        let : DecidablePred (fun e : E =>
          H.WinsAt ψX ψY C (emb.fX (G.left e)) (emb.fY (G.right e))) := Classical.decPred _
        1 - ε ≤ ((Finset.univ.filter fun e : E =>
          H.WinsAt ψX ψY C (emb.fX (G.left e)) (emb.fY (G.right e))).card : ℝ) /
            Fintype.card E)

/-! ### Parallel repetition schemes and size blowup -/

/-- A `k`-**parallel repetition scheme** `S = {G ↦ H ⊆ G^k}` over a finite alphabet `A`,
operating on canonical nonempty finite games
`BipartiteGame (Fin mX) (Fin mY) (Fin n) A` (`0 < n`). -/
structure ParallelRepetitionScheme (A : Type*) (k : ℕ) where
  /-- Maps each finite base game `G` with `n > 0` edges to a `k`-repeated game `H ⊆ G^k`. -/
  apply : ∀ {mX mY n : ℕ} (_ : 0 < n) (G : BipartiteGame (Fin mX) (Fin mY) (Fin n) A),
    RepeatedGame G k

namespace ParallelRepetitionScheme

variable {A : Type*} {k : ℕ} (S : ParallelRepetitionScheme A k)

/-- The scheme satisfies the uniform marginals property on all nonempty finite base games. -/
@[expose] def HasUniformMarginals : Prop :=
  ∀ {mX mY n : ℕ} (hn : 0 < n) (G : BipartiteGame (Fin mX) (Fin mY) (Fin n) A),
    (S.apply hn G).HasUniformMarginals

/-- The **size blowup** `Φ_{S, Σ}(n) := sup_{|G| = n} |S(G)| / |G|`, taken
over canonical finite base games of size `n > 0` with `mX, mY ≤ n` (every game without isolated
vertices has at most `n` left and `n` right vertices). -/
@[expose] noncomputable def sizeBlowup (n : ℕ) (hn : 0 < n) : ℝ :=
  ⨆ (mX : Fin (n + 1)) (mY : Fin (n + 1))
    (G : BipartiteGame (Fin mX.val) (Fin mY.val) (Fin n) A), (S.apply hn G).blowup

/-- Every canonical base game with `n > 0` edges and `mX, mY ≤ n` has blowup bounded by
`S.sizeBlowup n hn`. -/
theorem blowup_le_sizeBlowup [Finite A] {mX mY n : ℕ} (hn : 0 < n) (hmX : mX ≤ n) (hmY : mY ≤ n)
    (G : BipartiteGame (Fin mX) (Fin mY) (Fin n) A) :
    (S.apply hn G).blowup ≤ S.sizeBlowup n hn := by
  have hfin (a : Fin (n + 1)) (b : Fin (n + 1)) :
      Finite (BipartiteGame (Fin a.val) (Fin b.val) (Fin n) A) := by
    let e : BipartiteGame (Fin a.val) (Fin b.val) (Fin n) A ≃
        (Fin n → Fin a.val) × (Fin n → Fin b.val) × (Fin n → A → A → Prop) :=
      { toFun g := (g.left, g.right, g.accepts)
        invFun t := ⟨t.1, t.2.1, t.2.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact Finite.of_equiv _ e.symm
  have hb3 (a b : Fin (n + 1)) :
      BddAbove (Set.range fun g : BipartiteGame (Fin a.val) (Fin b.val) (Fin n) A =>
        (S.apply hn g).blowup) := by
    have := hfin a b
    exact (Set.finite_range _).bddAbove
  have hb2 (a : Fin (n + 1)) :
      BddAbove (Set.range fun b : Fin (n + 1) =>
        ⨆ g : BipartiteGame (Fin a.val) (Fin b.val) (Fin n) A, (S.apply hn g).blowup) :=
    (Set.finite_range _).bddAbove
  have hb1 :
      BddAbove (Set.range fun a : Fin (n + 1) =>
        ⨆ b : Fin (n + 1), ⨆ g : BipartiteGame (Fin a.val) (Fin b.val) (Fin n) A,
          (S.apply hn g).blowup) :=
    (Set.finite_range _).bddAbove
  let a : Fin (n + 1) := ⟨mX, Nat.lt_succ_of_le hmX⟩
  let b : Fin (n + 1) := ⟨mY, Nat.lt_succ_of_le hmY⟩
  exact ((le_ciSup (hb3 a b) G).trans (le_ciSup (hb2 a) b)).trans (le_ciSup hb1 a)

end ParallelRepetitionScheme

/-! ### Randomized coordinate embeddings -/

/-- The full `k`-fold repeated game `G^k` viewed as a `RepeatedGame G k` (`edges = Finset.univ`). -/
@[expose] def BipartiteGame.fullRepeated {X Y E A : Type*} [Fintype E] [Nonempty E]
    (G : BipartiteGame X Y E A) (k : ℕ) : RepeatedGame G k where
  edges := Finset.univ
  nonempty := Finset.univ_nonempty

/-- **Per-`r` randomized coordinate embedding**:
for a `TwoProverGame G`, strategies `(ha, hb)`, and conditioned winning event `W_C`, there exist
a distribution `ρ : PMF R` and maps `gX : R → X → (Fin k → X)`, `gY : R → Y → (Fin k → Y)` such
that:
1. for each `r ∈ R`, there exists `i ∉ C` with `gX r x i = x` and `gY r y i = y` for all `x, y`;
2. the pushforward distribution of `(gX r x, gY r y)` over `r ~ ρ`, `(x, y) ~ G.questions` is
   within statistical distance `δ` of `(G.pow k).questions` conditioned on `W_C`. -/
@[expose] def HasImplicitEmbedding {X : Type u} {Y : Type v} {A B : Type*} [Fintype X] [Fintype Y]
    (G : Cslib.PCP.TwoProverGame X Y A B) {k : ℕ}
    (ha : (Fin k → X) → Fin k → A) (hb : (Fin k → Y) → Fin k → B)
    (C : Finset (Fin k))
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support) (δ : ℝ) : Prop :=
  ∃ (R : Type (max u v)) (_ : Fintype R) (ρ : PMF R)
    (gX : R → X → (Fin k → X)) (gY : R → Y → (Fin k → Y)),
    (∀ r : R, ∃ i : Fin k, i ∉ C ∧ (∀ x, gX r x i = x) ∧ (∀ y, gY r y i = y)) ∧
    dist (ρ.bind fun r ↦ G.questions.map fun q ↦ (gX r q.1, gY r q.2))
      ((G.pow k).questions.filter (G.winsOn ha hb C) hC) ≤ δ

/-- **Fixed-coordinate randomized embedding**: a single coordinate `i ∉ C` works uniformly for all
randomness strings `r ∈ R`. -/
@[expose] def HasFixedCoordImplicitEmbedding {X : Type u} {Y : Type v} {A B : Type*}
    [Fintype X] [Fintype Y] (G : Cslib.PCP.TwoProverGame X Y A B) {k : ℕ}
    (ha : (Fin k → X) → Fin k → A) (hb : (Fin k → Y) → Fin k → B)
    (C : Finset (Fin k))
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support) (δ : ℝ) : Prop :=
  ∃ (i : Fin k) (_ : i ∉ C) (R : Type (max u v)) (_ : Fintype R) (ρ : PMF R)
    (gX : R → X → (Fin k → X)) (gY : R → Y → (Fin k → Y)),
    (∀ r x, gX r x i = x) ∧ (∀ r y, gY r y i = y) ∧
    dist (ρ.bind fun r ↦ G.questions.map fun q ↦ (gX r q.1, gY r q.2))
      ((G.pow k).questions.filter (G.winsOn ha hb C) hC) ≤ δ

theorem HasFixedCoordImplicitEmbedding.toImplicitEmbedding {X Y A B : Type*}
    [Fintype X] [Fintype Y] {G : Cslib.PCP.TwoProverGame X Y A B} {k : ℕ}
    {ha : (Fin k → X) → Fin k → A} {hb : (Fin k → Y) → Fin k → B}
    {C : Finset (Fin k)} {hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support}
    {δ : ℝ} (h : HasFixedCoordImplicitEmbedding G ha hb C hC δ) :
    HasImplicitEmbedding G ha hb C hC δ := by
  obtain ⟨i, hi, R, hR, ρ, gX, gY, hX, hY, hdist⟩ := h
  exact ⟨R, hR, ρ, gX, gY, fun r ↦ ⟨i, hi, hX r, hY r⟩, hdist⟩

/-! ### Deduction 1: Implicit Lemma implies a robust embedding -/

/-- Averaging step: any `HasImplicitEmbedding` with statistical distance `≤ δ`
yields a deterministic coordinate embedding `emb` into some `i ∉ C` landing in `W_C` with
probability at least `1 - δ` under `G.questions`. -/
theorem exists_deterministic_embedding_of_implicit {X Y A B : Type*}
    [Fintype X] [Fintype Y] {G : Cslib.PCP.TwoProverGame X Y A B} {k : ℕ}
    {ha : (Fin k → X) → Fin k → A} {hb : (Fin k → Y) → Fin k → B}
    {C : Finset (Fin k)} {hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support}
    {δ : ℝ} (himp : HasImplicitEmbedding G ha hb C hC δ) :
    ∃ (i : Fin k) (emb : EmbeddingMap X Y k),
      i ∉ C ∧ emb.IsCoordinateEmbedding i ∧
      1 - δ ≤ (G.questions.toOuterMeasure
        {q | (emb.fX q.1, emb.fY q.2) ∈
          G.winsOn ha hb C ∩ ((G.pow k).questions.support)}).toReal := by
  classical
  obtain ⟨R, hR, ρ, gX, gY, hcoord, hdist⟩ := himp
  let M : PMF ((Fin k → X) × (Fin k → Y)) :=
    ρ.bind fun r ↦ G.questions.map fun q ↦ (gX r q.1, gY r q.2)
  let Q : PMF ((Fin k → X) × (Fin k → Y)) :=
    (G.pow k).questions.filter (G.winsOn ha hb C) hC
  let E_good : Set ((Fin k → X) × (Fin k → Y)) :=
    G.winsOn ha hb C ∩ ((G.pow k).questions.support)
  -- `Q` places probability `1` on `W_C ∩ support((G.pow k).questions)`.
  have hQ_one : (Q.toOuterMeasure E_good).toReal = 1 := by
    have hsupp : Q.support ⊆ E_good := by
      intro q hq
      rw [PMF.support_filter] at hq
      exact hq
    rw [(PMF.toOuterMeasure_apply_eq_one_iff Q _).mpr hsupp, ENNReal.toReal_one]
  -- By statistical distance, `M` places probability `≥ 1 - δ` on `E_good`.
  have hM_ge : 1 - δ ≤ (M.toOuterMeasure E_good).toReal := by
    have habs := Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist M Q E_good
    rw [hQ_one] at habs
    have hlo := (abs_sub_le_iff.mp habs).2
    linarith
  -- Expand `(M.toOuterMeasure E_good).toReal` as a `ρ`-weighted average over `r : R`.
  have hM_avg : (M.toOuterMeasure E_good).toReal =
      ∑ r : R, (ρ r).toReal *
        (G.questions.toOuterMeasure {q | (gX r q.1, gY r q.2) ∈ E_good}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    simp only [M, Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    rw [Cslib.Probability.PMF.sum_map_mul, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  -- Average is `≥ 1 - δ`, so some `r* ∈ R` achieves `≥ 1 - δ`.
  have hex : ∃ r : R,
      1 - δ ≤ (G.questions.toOuterMeasure {q | (gX r q.1, gY r q.2) ∈ E_good}).toReal := by
    by_contra hall
    push Not at hall
    have hlt : ∑ r : R, (ρ r).toReal *
        (G.questions.toOuterMeasure {q | (gX r q.1, gY r q.2) ∈ E_good}).toReal <
        ∑ r : R, (ρ r).toReal * (1 - δ) := by
      obtain ⟨r0, hr0⟩ := ρ.support_nonempty
      refine Finset.sum_lt_sum
        (fun r _ ↦ mul_le_mul_of_nonneg_left (hall r).le ENNReal.toReal_nonneg)
        ⟨r0, Finset.mem_univ r0, ?_⟩
      have hr0_pos : 0 < (ρ r0).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hr0) (PMF.apply_ne_top _ _)
      exact mul_lt_mul_of_pos_left (hall r0) hr0_pos
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt
    linarith
  obtain ⟨rstar, hrstar⟩ := hex
  obtain ⟨i, hi, hX, hY⟩ := hcoord rstar
  exact ⟨i, ⟨gX rstar, gY rstar⟩, hi, ⟨hX, hY⟩, hrstar⟩

/-- Bridge lemma: for a `BipartiteGame G` whose acceptance predicate depends only on endpoints
`P (G.left e) (G.right e)`, the winning probability of `(ψX, ψY)` on `C` in `G.fullRepeated k`
equals `(G.toTwoProverGame P).winProbOn ψX ψY C`. -/
theorem fullRepeated_winProbOn_eq {X Y E A : Type*} [Finite X] [Finite Y] [Fintype E]
    [Nonempty E] (G : BipartiteGame X Y E A) (P : X → Y → A → A → Prop)
    (hP : ∀ e a b, G.accepts e a b ↔ P (G.left e) (G.right e) a b)
    {k : ℕ} (ψX : (Fin k → X) → Fin k → A) (ψY : (Fin k → Y) → Fin k → A)
    (C : Finset (Fin k)) :
    (G.fullRepeated k).winProbOn ψX ψY C = (G.toTwoProverGame P).winProbOn ψX ψY C := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have hpi : (Cslib.Probability.PMF.pi fun _ : Fin k ↦ (G.toTwoProverGame P).questions) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → E)).map (fun eb i ↦ G.endpoints (eb i)) := by
    ext q
    simp only [Cslib.Probability.PMF.pi_apply, BipartiteGame.toTwoProverGame, PMF.map_apply]
    have hprod : ∏ i : Fin k, ∑' e : E, (if q i = G.endpoints e then
        (Cslib.Probability.PMF.uniformOfFintype E e) else 0) =
        ∑' eb : Fin k → E, if q = (fun i ↦ G.endpoints (eb i)) then
          Cslib.Probability.PMF.uniformOfFintype (Fin k → E) eb else 0 := by
      simp_rw [tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun eb _ ↦ ?_
      by_cases hq : q = fun i ↦ G.endpoints (eb i)
      · rw [ite_eq_left hq]
        have hterm (i : Fin k) : (if q i = G.endpoints (eb i) then
            (Fintype.card E : ℝ≥0∞)⁻¹ else 0) = (Fintype.card E : ℝ≥0∞)⁻¹ := by
          rw [hq, ite_eq_left rfl]
        simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, ENNReal.inv_pow]
      · rw [ite_eq_right hq]
        have hex : ∃ i : Fin k, q i ≠ G.endpoints (eb i) := by
          by_contra hall; push Not at hall; exact hq (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)
    convert hprod
  rw [Cslib.PCP.TwoProverGame.winProbOn, Cslib.PCP.TwoProverGame.pow, hpi, PMF.map_comp,
    PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  unfold RepeatedGame.winProbOn RepeatedGame.winsOnEdges BipartiteGame.fullRepeated
  simp only [Finset.card_univ]
  congr 2
  refine congrArg Finset.card ?_
  ext eb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq,
    Function.comp_apply, Cslib.PCP.TwoProverGame.winsOn, BipartiteGame.toTwoProverGame,
    BipartiteGame.endpoints, hP]

/-- **Derandomization of randomized coordinate embeddings**:
if `G.toTwoProverGame P` satisfies `HasImplicitEmbedding`
with threshold `γ` and error `ε / 2` whenever `γ(|C|) ≤ Pr[W_C]`, then `G.fullRepeated k` has a
`(γ, ε / 2)`-robust embedding. -/
theorem robustEmbedding_of_implicit_lemma {X Y E A : Type*} [Fintype X] [Fintype Y] [Fintype E]
    [Nonempty E] (G : BipartiteGame X Y E A) (P : X → Y → A → A → Prop)
    (hP : ∀ e a b, G.accepts e a b ↔ P (G.left e) (G.right e) a b)
    {k : ℕ} {γ : ℕ → ℝ} {ε : ℝ}
    (hγ_pos : ∀ t < k, 0 < γ t)
    (himp : ∀ (ψX : (Fin k → X) → Fin k → A) (ψY : (Fin k → Y) → Fin k → A)
      (C : Finset (Fin k)) (_ : C ≠ Finset.univ)
      (hC : ∃ q ∈ (G.toTwoProverGame P).winsOn ψX ψY C,
        q ∈ ((G.toTwoProverGame P).pow k).questions.support),
      γ C.card ≤ (G.toTwoProverGame P).winProbOn ψX ψY C →
      HasImplicitEmbedding (G.toTwoProverGame P) ψX ψY C hC (ε / 2)) :
    HasRobustEmbedding (G.fullRepeated k) γ (ε / 2) := by
  classical
  intro ψX ψY C hCne
  by_cases hcond : γ C.card ≤ (G.fullRepeated k).winProbOn ψX ψY C
  · have hcond' : γ C.card ≤ (G.toTwoProverGame P).winProbOn ψX ψY C := by
      rwa [← fullRepeated_winProbOn_eq G P hP]
    have hCcard : C.card < k := by
      have := (Finset.card_lt_iff_ne_univ C).mpr hCne
      simpa using this
    have hprob_pos : 0 < (G.toTwoProverGame P).winProbOn ψX ψY C :=
      lt_of_lt_of_le (hγ_pos C.card hCcard) hcond'
    have hC : ∃ q ∈ (G.toTwoProverGame P).winsOn ψX ψY C,
        q ∈ ((G.toTwoProverGame P).pow k).questions.support :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hprob_pos
    obtain ⟨i, emb, hi, hcoord, hprob⟩ :=
      exists_deterministic_embedding_of_implicit (himp ψX ψY C hCne hC hcond')
    refine ⟨i, emb, hi, hcoord, fun _ ↦ ?_⟩
    rw [BipartiteGame.toTwoProverGame, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hprob
    refine hprob.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (Nat.cast_nonneg _))
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_inter_iff] at he ⊢
    obtain ⟨hwins, hsupp⟩ := he
    -- Since `(emb.fX (G.left e), emb.fY (G.right e))` lies in the support of `(G.pow k).questions`,
    -- each coordinate `j : Fin k` lies in `G.questions.support`, so there exists `eb j : E`.
    rw [Cslib.PCP.TwoProverGame.pow, PMF.mem_support_map_iff] at hsupp
    obtain ⟨q, hq_supp, hq_eq⟩ := hsupp
    have hcoord_ex (j : Fin k) : ∃ e_j : E, G.endpoints e_j = q j := by
      have hj : q j ∈ (G.toTwoProverGame P).questions.support := by
        have hnz : (Cslib.Probability.PMF.pi
            fun _ : Fin k ↦ (G.toTwoProverGame P).questions) q ≠ 0 :=
          (PMF.mem_support_iff _ _).mp hq_supp
        rw [Cslib.Probability.PMF.pi_apply] at hnz
        have hne : (G.toTwoProverGame P).questions (q j) ≠ 0 := by
          intro h0
          exact hnz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        exact (PMF.mem_support_iff _ _).mpr hne
      rw [BipartiteGame.toTwoProverGame, PMF.mem_support_map_iff] at hj
      obtain ⟨e_j, _, hej⟩ := hj
      exact ⟨e_j, hej⟩
    let eb : Fin k → E := fun j ↦ (hcoord_ex j).choose
    have hebL : (fun j ↦ G.left (eb j)) = emb.fX (G.left e) := by
      funext j
      have h1 : G.left (eb j) = (q j).1 := congrArg Prod.fst (hcoord_ex j).choose_spec
      have h2 : (q j).1 = emb.fX (G.left e) j := congrFun (congrArg Prod.fst hq_eq) j
      exact h1.trans h2
    have hebR : (fun j ↦ G.right (eb j)) = emb.fY (G.right e) := by
      funext j
      have h1 : G.right (eb j) = (q j).2 := congrArg Prod.snd (hcoord_ex j).choose_spec
      have h2 : (q j).2 = emb.fY (G.right e) j := congrFun (congrArg Prod.snd hq_eq) j
      exact h1.trans h2
    refine ⟨eb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩, hebL, hebR⟩
    rw [hebL, hebR, hP, congrFun hebL j, congrFun hebR j]
    exact hwins j hj
  · -- When `Pr[W_C] < γ(|C|)`, any coordinate `i ∉ C` and constant-fill coordinate embedding works.
    have hcompl_ne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
    obtain ⟨i, hi⟩ := hcompl_ne
    have hneX : Nonempty X := ⟨G.left (Classical.arbitrary E)⟩
    have hneY : Nonempty Y := ⟨G.right (Classical.arbitrary E)⟩
    refine ⟨i, ⟨fun x j ↦ if j = i then x else Classical.arbitrary X,
      fun y j ↦ if j = i then y else Classical.arbitrary Y⟩,
      Finset.mem_compl.mp hi, ⟨fun x ↦ by simp, fun y ↦ by simp⟩, fun h ↦ absurd h hcond⟩

/-! ### Deduction 2: Fixed-coordinate Implicit Lemma implies the single-step conditional bound -/

/-- **Single-step conditional winning bound from fixed-coordinate randomized embeddings**:
if `HasFixedCoordImplicitEmbedding G ha hb C hC (ε / 2)` holds, then there exists `i ∉ C` such
that `Pr[W_C ∧ W_i] ≤ Pr[W_C] * (val(G) + ε / 2)` (equivalently `Pr[W_i | W_C] ≤ val(G) + ε / 2`).
-/
theorem rao_main_lemma_of_implicit_lemma {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (G : Cslib.PCP.TwoProverGame X Y A B) {k : ℕ}
    (ha : (Fin k → X) → Fin k → A) (hb : (Fin k → Y) → Fin k → B)
    (C : Finset (Fin k))
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support)
    {ε : ℝ} (himp : HasFixedCoordImplicitEmbedding G ha hb C hC (ε / 2)) :
    ∃ i : Fin k, i ∉ C ∧
      G.winProbOn ha hb (insert i C) ≤ G.winProbOn ha hb C * (G.value + ε / 2) := by
  obtain ⟨i, hi, R, hR, ρ, gX, gY, hX, hY, hdist⟩ := himp
  refine ⟨i, hi, ?_⟩
  -- Build `IsEmbeddable` for `((x i, y i), (x, y))` directly from `(gX, gY)` and apply
  -- `Cslib.PCP.TwoProverGame.winProbOn_insert_le`.
  have hemb : Cslib.Probability.CorrelatedSampling.IsEmbeddable G.questions
      (((G.pow k).questions.filter (G.winsOn ha hb C) hC).map fun (x, y) ↦ ((x i, y i), (x, y)))
      (ε / 2) := by
    refine Cslib.Probability.CorrelatedSampling.IsEmbeddable.of_dist_le ρ
      (fun x r ↦ gX r x) (fun y r ↦ gY r y) ?_
    let lift : ((Fin k → X) × (Fin k → Y)) → (X × Y) × ((Fin k → X) × (Fin k → Y)) :=
      fun p ↦ ((p.1 i, p.2 i), p)
    have hmap_eq : (G.questions.bind fun xy ↦ ρ.map fun r ↦ (xy, (gX r xy.1, gY r xy.2))) =
        (ρ.bind fun r ↦ G.questions.map fun q ↦ (gX r q.1, gY r q.2)).map lift := by
      rw [PMF.map_bind]
      simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, lift, hX, hY]
      exact PMF.bind_comm _ _ _
    rw [hmap_eq]
    exact (Cslib.Probability.PMF.dist_map_le _ _ lift).trans hdist
  exact G.winProbOn_insert_le ha hb C i hC hemb

/-! ### Deduction 3: Exponential decay from the single-step conditional bound -/

/-- **Iterative parallel repetition decay from the single-step conditional bound**:
if for every `C` with `|C| < m` and `Pr[W_C] ≥ thresh` there is `i ∉ C` with
`Pr[W_{insert i C}] ≤ factor * Pr[W_C]`, then for all `m`,
`Pr[W_univ] ≤ max thresh (factor ^ m)`. -/
theorem parallel_repetition_of_rao_main_lemma {X Y A B : Type*}
    [Finite X] [Finite Y] (G : Cslib.PCP.TwoProverGame X Y A B) {k m : ℕ}
    (ha : (Fin k → X) → Fin k → A) (hb : (Fin k → Y) → Fin k → B)
    {thresh factor : ℝ} (hfactor0 : 0 ≤ factor) (hfactor1 : factor ≤ 1)
    (hstep : ∀ C : Finset (Fin k), C.card < m → thresh ≤ G.winProbOn ha hb C →
      ∃ i : Fin k, i ∉ C ∧ G.winProbOn ha hb (insert i C) ≤ factor * G.winProbOn ha hb C) :
    G.winProbOn ha hb Finset.univ ≤ max thresh (factor ^ m) := by
  have hind : ∀ r ≤ m, ∃ C : Finset (Fin k),
      C.card ≤ r ∧ G.winProbOn ha hb C ≤ max thresh (factor ^ r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨∅, le_rfl, ?_⟩
      simp
    | succ r ih =>
      intro hr
      obtain ⟨C, hCcard, hCle⟩ := ih (Nat.le_of_succ_le hr)
      by_cases hlt : G.winProbOn ha hb C < thresh
      · exact ⟨C, hCcard.trans (Nat.le_succ r), hlt.le.trans (le_max_left _ _)⟩
      · push Not at hlt
        obtain ⟨i, hi, hmul⟩ := hstep C (lt_of_le_of_lt hCcard hr) hlt
        refine ⟨insert i C, by rw [Finset.card_insert_of_notMem hi]; omega, ?_⟩
        by_cases hbase : G.winProbOn ha hb C ≤ factor ^ r
        · refine (hmul.trans ?_).trans (le_max_right _ _)
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left hbase hfactor0
        · have hC_le_t : G.winProbOn ha hb C ≤ thresh := by
            rcases le_total thresh (factor ^ r) with htf | hft
            · rw [max_eq_right htf] at hCle; exact absurd hCle hbase
            · rw [max_eq_left hft] at hCle; exact hCle
          have hC_eq : G.winProbOn ha hb C = thresh := le_antisymm hC_le_t hlt
          refine (hmul.trans ?_).trans (le_max_left _ _)
          rw [hC_eq]
          have hth0 : 0 ≤ thresh := hC_eq ▸ G.winProbOn_nonneg ha hb C
          nlinarith
  obtain ⟨C, _, hCle⟩ := hind m le_rfl
  exact (G.winProbOn_anti ha hb (Finset.subset_univ C)).trans hCle

/-! ### Unconditional Correlated-Sampling Randomized Embedding and Robust Embedding into `G^k` -/

/-- Auxiliary numeric constant comparison: `(27 / √2)² * ln 2 / 34² ≤ 1 / 4`. -/
private theorem holenstein_const_le_quarter :
    (27 / Real.sqrt 2) ^ 2 * (Real.log 2 / (34 : ℝ) ^ 2) ≤ 1 / 4 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq2]
  nlinarith

/-- **Unconditional fixed-coordinate randomized embedding** proved under
standard Lean axioms directly from `Cslib.PCP.TwoProverGame.exists_isEmbeddable_filter_questions`:
for every finite two-prover game `G : TwoProverGame X Y A B`, `C ≠ Finset.univ`, `ε > 0`, and
strategies `(ha, hb)` with
`Pr[W_C] ≥ 2 ^ (-(ε² (k - |C|) / 34²) + |C| * log₂(|A| |B|))`,
there exists a fixed-coordinate randomized embedding `HasFixedCoordImplicitEmbedding` into `W_C`
with statistical distance at most `ε / 2`. -/
theorem holenstein_implicit_lemma {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Cslib.PCP.TwoProverGame X Y A B) {k : ℕ}
    (ha : (Fin k → X) → Fin k → A) (hb : (Fin k → Y) → Fin k → B)
    (C : Finset (Fin k)) (hCne : C ≠ Finset.univ)
    {ε : ℝ} (hε : 0 < ε)
    (hprob : (2 : ℝ) ^ (-(ε ^ 2 * ((k - C.card : ℕ) : ℝ) / (34 : ℝ) ^ 2) +
        (C.card : ℝ) * Real.logb 2 (Fintype.card A * Fintype.card B)) ≤ G.winProbOn ha hb C) :
    ∃ hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support,
      HasFixedCoordImplicitEmbedding G ha hb C hC (ε / 2) := by
  classical
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ε ^ 2 * ((k - C.card : ℕ) : ℝ) / (34 : ℝ) ^ 2) +
      (C.card : ℝ) * Real.logb 2 (Fintype.card A * Fintype.card B)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hp_pos : 0 < G.winProbOn ha hb C := lt_of_lt_of_le hpow_pos hprob
  have hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow k).questions.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hp_pos
  refine ⟨hC, ?_⟩
  obtain ⟨err, hemb, hsum⟩ := G.exists_isEmbeddable_filter_questions ha hb hC
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  have hcard_compl : Cᶜ.card = k - C.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hcompl_pos : (0 : ℝ) < Cᶜ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hcard_sub : Fintype.card {i // i ∉ C} = Cᶜ.card := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hfree_ne : (Finset.univ : Finset {i // i ∉ C}).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (hcard_sub ▸ Finset.card_pos.mpr hne))
  -- Upper bound `|C| * ln(|A| |B|) + ln(1 / Pr[W_C]) ≤ (ln 2 / 34²) * ε² * |Cᶜ|`.
  have hlog_bound : (C.card : ℝ) * Real.log (Fintype.card A * Fintype.card B) +
      Real.log (1 / G.winProbOn ha hb C) ≤
      (Real.log 2 / (34 : ℝ) ^ 2) * ε ^ 2 * Cᶜ.card := by
    have hln := Real.log_le_log hpow_pos hprob
    rw [Real.log_rpow (by norm_num)] at hln
    have hlogb_mul : Real.logb 2 (Fintype.card A * Fintype.card B) * Real.log 2 =
        Real.log (Fintype.card A * Fintype.card B) := by
      rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    have hlog_inv : Real.log (1 / G.winProbOn ha hb C) = -Real.log (G.winProbOn ha hb C) := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv, hcard_compl]
    have hexpand : (-(ε ^ 2 * ((k - C.card : ℕ) : ℝ) / (34 : ℝ) ^ 2) +
        (C.card : ℝ) * Real.logb 2 (Fintype.card A * Fintype.card B)) * Real.log 2 =
        -(Real.log 2 / (34 : ℝ) ^ 2) * ε ^ 2 * ((k - C.card : ℕ) : ℝ) +
        (C.card : ℝ) * Real.log (Fintype.card A * Fintype.card B) := by
      rw [add_mul, mul_assoc, hlogb_mul]; ring
    rw [hexpand] at hln
    linarith
  -- Show the average error over `j ∉ C` is at most `ε / 2`.
  have hsum_le : ∑ j : {i // i ∉ C}, err j ≤ ∑ _j : {i // i ∉ C}, (ε / 2) := by
    rw [Finset.sum_const, Finset.card_univ, hcard_sub, nsmul_eq_mul]
    refine hsum.trans ?_
    have hinside : (Cᶜ.card : ℝ) * ((C.card : ℝ) * Real.log (Fintype.card A * Fintype.card B) +
        Real.log (1 / G.winProbOn ha hb C)) ≤
        (Real.log 2 / (34 : ℝ) ^ 2) * ε ^ 2 * (Cᶜ.card : ℝ) ^ 2 := by
      calc _ ≤ (Cᶜ.card : ℝ) * ((Real.log 2 / (34 : ℝ) ^ 2) * ε ^ 2 * Cᶜ.card) :=
            mul_le_mul_of_nonneg_left hlog_bound hcompl_pos.le
        _ = _ := by ring
    calc 27 / Real.sqrt 2 * Real.sqrt ((Cᶜ.card : ℝ) *
            ((C.card : ℝ) * Real.log (Fintype.card A * Fintype.card B) +
              Real.log (1 / G.winProbOn ha hb C)))
        ≤ 27 / Real.sqrt 2 *
            Real.sqrt ((Real.log 2 / (34 : ℝ) ^ 2) * ε ^ 2 * (Cᶜ.card : ℝ) ^ 2) := by
          gcongr
      _ = Real.sqrt ((27 / Real.sqrt 2) ^ 2 * (Real.log 2 / (34 : ℝ) ^ 2) *
            (ε * Cᶜ.card) ^ 2) := by
          conv_lhs =>
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 27 / Real.sqrt 2),
              ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; ring
      _ ≤ Real.sqrt ((1 / 4 : ℝ) * (ε * Cᶜ.card) ^ 2) := by
          gcongr
          exact holenstein_const_le_quarter
      _ = (Cᶜ.card : ℝ) * (ε / 2) := by
          rw [show (1 / 4 : ℝ) * (ε * Cᶜ.card) ^ 2 = ((Cᶜ.card : ℝ) * (ε / 2)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  obtain ⟨j, _, hj_le⟩ := Finset.exists_le_of_sum_le hfree_ne hsum_le
  -- Extract the randomized embedding at coordinate `j` and enforce exact coordinate projection
  -- `gX r x j = x`, `gY r y j = y` via data processing (`Function.update`).
  obtain ⟨R, ρ, fA, fB, hdist⟩ := (hemb j).mono hj_le
  let RF := (X → (Fin k → X)) × (Y → (Fin k → Y))
  let ρF : PMF RF := ρ.map fun r ↦
    (fun x ↦ Function.update (fA x r) j.val x, fun y ↦ Function.update (fB y r) j.val y)
  let gX' : RF → X → (Fin k → X) := fun rf x ↦ Function.update (rf.1 x) j.val x
  let gY' : RF → Y → (Fin k → Y) := fun rf y ↦ Function.update (rf.2 y) j.val y
  refine ⟨j.val, j.property, RF, inferInstance, ρF, gX', gY',
    fun _ x ↦ by simp [gX'],
    fun _ y ↦ by simp [gY'], ?_⟩
  -- Post-processing map `Φ ((x, y), (xb, yb)) = (Function.update xb j x, Function.update yb j y)`
  -- sends the target `((xb j, yb j), (xb, yb))` back to `(xb, yb)` identically!
  let Φ : (X × Y) × ((Fin k → X) × (Fin k → Y)) → (Fin k → X) × (Fin k → Y) :=
    fun w ↦ (Function.update w.2.1 j.val w.1.1, Function.update w.2.2 j.val w.1.2)
  have hL : (ρF.bind fun rf ↦ G.questions.map fun q ↦ (gX' rf q.1, gY' rf q.2)) =
      (G.questions.bind fun xy ↦ ρ.map fun r ↦ (xy, (fA xy.1 r, fB xy.2 r))).map Φ := by
    rw [PMF.map_bind]
    simp only [ρF, gX', gY', Φ, ← PMF.bind_pure_comp, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, Function.update_idem]
    exact PMF.bind_comm _ _ _
  have hR : (((G.pow k).questions.filter (G.winsOn ha hb C) hC).map
      fun (x, y) ↦ ((x j.val, y j.val), (x, y))).map Φ =
      (G.pow k).questions.filter (G.winsOn ha hb C) hC := by
    rw [PMF.map_comp]
    have hid : Φ ∘ (fun (x, y) ↦ ((x j.val, y j.val), (x, y))) = id := by
      funext ⟨x, y⟩
      simp [Φ]
    rw [hid, PMF.map_id]
  rw [hL, ← hR]
  exact (Cslib.Probability.PMF.dist_map_le _ _ Φ).trans hdist

/-- **Unconditional existence of robust embeddings into the full `k`-fold repetition `G^k`**:
every finite bipartite game `G` with endpoint-dependent constraints `P`
unconditionally has a `(γ, ε / 2)`-robust embedding into `G.fullRepeated k`, where
`γ(t) = 2 ^ (-(ε² (k - t) / 34²) + t * log₂(|A|²))`. -/
theorem exists_robust_embedding_fullRepeated {X Y E A : Type*}
    [Finite X] [Finite Y] [Fintype E] [Fintype A] [Nonempty E]
    (G : BipartiteGame X Y E A) (P : X → Y → A → A → Prop)
    (hP : ∀ e a b, G.accepts e a b ↔ P (G.left e) (G.right e) a b)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasRobustEmbedding (G.fullRepeated k)
      (fun t ↦ (2 : ℝ) ^ (-(ε ^ 2 * ((k - t : ℕ) : ℝ) / (34 : ℝ) ^ 2) +
        (t : ℝ) * Real.logb 2 (Fintype.card A * Fintype.card A)))
      (ε / 2) := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  refine robustEmbedding_of_implicit_lemma G P hP
    (fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num) _) ?_
  intro ψX ψY C hCne hC hprob
  obtain ⟨_, hfix⟩ := holenstein_implicit_lemma (G.toTwoProverGame P) ψX ψY C hCne hε hprob
  exact hfix.toImplicitEmbedding

end Cslib.PCP.ParallelRepetition
