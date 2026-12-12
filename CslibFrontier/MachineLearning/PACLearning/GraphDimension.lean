/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Graph Shattering and the Graph Dimension

This module develops graph shattering (`GraphShatters`), the graph dimension (`graphDim`,
`HasFiniteGraphDim`) [Natarajan1989; BenDavidCesaBianchiHausslerLong1995], its equivalence with the
extended VC dimension of the binary concept-graph class (`graphDim_eq_evcDim_conceptGraph`), and
the Sauer–Shelah growth bound `ncard_restriction_le_sum_choose_graphDim` in terms of `graphDim`.

## Main definitions

- `GraphShatters C W`, `graphDim C`, `HasFiniteGraphDim C`: graph shattering and graph dimension.
- `conceptGraph C`: the binary graph class `{(x, y) ↦ decide (c x = y) | c ∈ C}` on `α × β`.

## Main results

- `graphDim_eq_evcDim_conceptGraph`: `graphDim C = evcDim (conceptGraph C)`.
- `graphShatters_iff_setShatters`, `graphDim_eq_evcDim`: graph shattering and graph dimension
  reduce to ordinary VC shattering and `evcDim` on Boolean classes.
- `ncard_restriction_le_sum_choose_graphDim`: Sauer–Shelah growth bound
  `((· ∘ x) '' C).ncard ≤ ∑_{i ≤ d} C(n |β|, i)` for classes of graph dimension at most `d`.

## References

* [B. K. Natarajan, *On Learning Sets and Functions*][Natarajan1989]
* [S. Ben-David, N. Cesa-Bianchi, D. Haussler, P. M. Long, *Characterizations of Learnability for
  Classes of `{0, …, n}`-Valued Functions*][BenDavidCesaBianchiHausslerLong1995]
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*}

/-! ### Graph shattering and the graph dimension -/

/-- A concept class `C` *G-shatters* (graph-shatters) a set `W` if there is a reference labeling
`f : α → β` such that for every `B ⊆ W` some concept `c ∈ C` agrees with `f` on `B` and disagrees
with `f` at every point of `W \ B` [Natarajan1989; BenDavidCesaBianchiHausslerLong1995]. -/
@[expose] def GraphShatters (C : ConceptClass α β) (W : Set α) : Prop :=
  ∃ f : α → β, ∀ B ⊆ W, ∃ c ∈ C, (∀ x ∈ B, c x = f x) ∧ ∀ x ∈ W \ B, c x ≠ f x

/-- The *graph dimension* of `C` is the supremum in `ℕ∞` of the sizes of finite G-shattered sets. -/
noncomputable def graphDim (C : ConceptClass α β) : ℕ∞ :=
  ⨆ W : Finset α, ⨆ _ : GraphShatters C ↑W, (W.card : ℕ∞)

/-- The graph dimension is finite. -/
@[expose] def HasFiniteGraphDim (C : ConceptClass α β) : Prop := graphDim C ≠ ⊤

/-- Graph shattering passes to subsets. -/
theorem GraphShatters.subset {C : ConceptClass α β} {W V : Set α}
    (hW : GraphShatters C W) (hVW : V ⊆ W) : GraphShatters C V :=
  let ⟨f, h⟩ := hW
  ⟨f, fun B hB => let ⟨c, hc, h₀, h₁⟩ := h B (hB.trans hVW)
    ⟨c, hc, h₀, fun x hx => h₁ x ⟨hVW hx.1, hx.2⟩⟩⟩

/-- Graph shattering is monotone with respect to enlarging the concept class. -/
theorem GraphShatters.superset {C C' : ConceptClass α β} {W : Set α}
    (hW : GraphShatters C W) (hCC' : C ⊆ C') : GraphShatters C' W :=
  let ⟨f, h⟩ := hW
  ⟨f, fun B hB =>
    let ⟨c, hc, h₀, h₁⟩ := h B hB
    ⟨c, hCC' hc, h₀, h₁⟩⟩

/-- Only nonempty concept classes can G-shatter any set. -/
theorem GraphShatters.nonempty {C : ConceptClass α β} {W : Set α}
    (hW : GraphShatters C W) : C.Nonempty :=
  let ⟨_, h⟩ := hW
  let ⟨c, hc, _⟩ := h ∅ (Set.empty_subset W)
  ⟨c, hc⟩

/-- Any nonempty concept class G-shatters the empty set. -/
theorem graphShatters_empty {C : ConceptClass α β} (hC : C.Nonempty) :
    GraphShatters C ∅ :=
  let ⟨c, hc⟩ := hC
  ⟨c, fun _ hB => ⟨c, hc, fun _ hx => (hB hx).elim, fun _ hx => hx.1.elim⟩⟩

/-- Any finite G-shattered set has cardinality at most `graphDim C`. -/
theorem GraphShatters.card_le_graphDim {C : ConceptClass α β} {W : Finset α}
    (hW : GraphShatters C ↑W) : (W.card : ℕ∞) ≤ graphDim C :=
  le_iSup₂_of_le W hW le_rfl

/-- `graphDim C ≤ d` iff every finite G-shattered set has size at most `d`. -/
theorem graphDim_le_iff {C : ConceptClass α β} {d : ℕ∞} :
    graphDim C ≤ d ↔ ∀ W : Finset α, GraphShatters C ↑W → (W.card : ℕ∞) ≤ d :=
  iSup₂_le_iff

/-- A class has finite graph dimension iff the cardinalities of finite G-shattered sets are
uniformly bounded. -/
theorem hasFiniteGraphDim_iff {C : ConceptClass α β} :
    HasFiniteGraphDim C ↔ ∃ n : ℕ, ∀ W : Finset α, GraphShatters C ↑W → W.card ≤ n :=
  iSup_finset_card_ne_top_iff

/-- Every concept class on a finite domain has finite graph dimension. -/
theorem hasFiniteGraphDim_of_finite [Finite α] (C : ConceptClass α β) :
    HasFiniteGraphDim C :=
  have := Fintype.ofFinite α
  hasFiniteGraphDim_iff.mpr ⟨Fintype.card α, fun W _ => W.card_le_univ⟩

/-- A positive finite graph dimension is witnessed by a finite G-shattered set of that size. -/
theorem exists_graphShatters_card_eq {C : ConceptClass α β} {d : ℕ}
    (hd : graphDim C = d) (hpos : 0 < d) :
    ∃ W : Finset α, W.card = d ∧ GraphShatters C ↑W :=
  exists_finset_card_eq_of_iSup hd hpos

/-- Binary concept-graph class `{(x, y) ↦ decide (c x = y) | c ∈ C}` on `α × β`. -/
@[expose] def conceptGraph (C : ConceptClass α β) [DecidableEq β] :
    ConceptClass (α × β) Bool :=
  (fun c (p : α × β) => decide (c p.1 = p.2)) '' C

/-- The graph dimension of `C` equals the extended VC dimension of `conceptGraph C`. -/
theorem graphDim_eq_evcDim_conceptGraph (C : ConceptClass α β) [DecidableEq β] :
    graphDim C = evcDim (conceptGraph C) := by
  classical
  refine le_antisymm (graphDim_le_iff.mpr fun W hW => ?_) (evcDim_le_iff.mpr fun S hS => ?_)
  · obtain ⟨f, hf⟩ := hW
    let emb : α ↪ α × β := ⟨fun x => (x, f x), fun _ _ h => congrArg Prod.fst h⟩
    have hsh : SetShatters (conceptGraph C) ↑(W.map emb) := fun T hT => by
      obtain ⟨c, hc, h₀, h₁⟩ := hf {x ∈ (↑W : Set α) | (x, f x) ∈ T} fun _ hx => hx.1
      refine ⟨fun p => decide (c p.1 = p.2), ⟨c, hc, rfl⟩, Set.ext fun p => ?_⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_iff]
      refine ⟨fun ⟨hp_eq, hpS⟩ => ?_, fun hpT => ?_⟩
      · rcases mem_map.mp hpS with ⟨x, hxW, rfl⟩
        exact by_contra fun hxT => h₁ x ⟨hxW, fun h => hxT h.2⟩ hp_eq
      · rcases mem_map.mp (hT hpT) with ⟨x, hxW, rfl⟩
        exact ⟨h₀ x ⟨hxW, hpT⟩, hT hpT⟩
    simpa only [card_map] using hsh.card_le_evcDim
  · rcases S.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · simp
    · obtain ⟨_, ⟨c₀, _, rfl⟩, hcS⟩ := hS ↑S Set.Subset.rfl
      have hc_eq : ∀ p ∈ (↑S : Set (α × β)), c₀ p.1 = p.2 := fun p hp =>
        of_decide_eq_true (show p ∈ (fun p : α × β => decide (c₀ p.1 = p.2)) ⁻¹' {true} ∩ ↑S from
          hcS.symm ▸ hp).1
      have hinj : Set.InjOn Prod.fst (↑S : Set (α × β)) := fun p₁ hp₁ p₂ hp₂ hf_eq =>
        Prod.ext hf_eq ((hc_eq p₁ hp₁).symm.trans ((congrArg c₀ hf_eq).trans (hc_eq p₂ hp₂)))
      let W := S.image Prod.fst
      let f : α → β := fun x => if h : ∃ y, (x, y) ∈ S then h.choose else c₀ x
      have hf_mem : ∀ x ∈ W, (x, f x) ∈ S := fun x hx => by
        rcases mem_image.mp hx with ⟨⟨x', y⟩, hp, rfl⟩
        simpa only [f, show ∃ y', (x', y') ∈ S from ⟨y, hp⟩, ↓reduceDIte] using
          (show ∃ y', (x', y') ∈ S from ⟨y, hp⟩).choose_spec
      have hW_sh : GraphShatters C ↑W := ⟨f, fun B hB => by
        obtain ⟨_, ⟨c, hc, rfl⟩, hcT⟩ := hS {p ∈ (↑S : Set (α × β)) | p.1 ∈ B} fun _ hp => hp.1
        refine ⟨c, hc, fun x hxB => ?_, fun x hx hceq => ?_⟩
        · exact of_decide_eq_true
            (show (x, f x) ∈ (fun p : α × β => decide (c p.1 = p.2)) ⁻¹' {true} ∩ ↑S from
              hcT ▸ ⟨hf_mem x (hB hxB), hxB⟩).1
        · exact hx.2 (show (x, f x) ∈ {p ∈ (↑S : Set (α × β)) | p.1 ∈ B} from
            hcT ▸ ⟨decide_eq_true hceq, hf_mem x hx.1⟩).2⟩
      rw [← card_image_of_injOn hinj]
      exact hW_sh.card_le_graphDim

/-- With `Bool` labels, graph shattering coincides with ordinary VC shattering. -/
theorem graphShatters_iff_setShatters {C : ConceptClass α Bool} {W : Set α} :
    GraphShatters C W ↔ SetShatters C W := by
  classical
  constructor
  · rintro ⟨f, h⟩ W' hW'
    obtain ⟨c, hc, h₀, h₁⟩ := h {x ∈ W | f x = decide (x ∈ W')} fun _ hx => hx.1
    refine ⟨c, hc, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨hcx, hx⟩ => ?_, fun hx => ⟨?_, hW' hx⟩⟩ <;>
      by_cases hB : f x = decide (x ∈ W')
    · simpa [hB, hcx] using (h₀ x ⟨hx, hB⟩).symm
    · have := h₁ x ⟨hx, fun hm => hB hm.2⟩
      cases hf : f x <;> cases hd : decide (x ∈ W') <;> simp_all
    · simpa [hx] using (h₀ x ⟨hW' hx, hB⟩).trans hB
    · have := h₁ x ⟨hW' hx, fun hm => hB hm.2⟩
      cases hf : f x <;> cases hc' : c x <;> simp_all
  · intro h
    refine ⟨fun _ => true, fun B hB => ?_⟩
    obtain ⟨c, hc, hcB⟩ := h B hB
    exact ⟨c, hc, fun x hx => (show x ∈ c ⁻¹' {true} ∩ W from hcB ▸ hx).1,
      fun x hx => by simpa [hx.1] using (show x ∉ c ⁻¹' {true} ∩ W from hcB ▸ hx.2)⟩

/-- With `Bool` labels, the graph and extended VC dimensions agree. -/
theorem graphDim_eq_evcDim (C : ConceptClass α Bool) : graphDim C = evcDim C := by
  simp only [graphDim, evcDim, graphShatters_iff_setShatters]

/-- **Sauer–Shelah growth bound for graph dimension** [Natarajan1989;
BenDavidCesaBianchiHausslerLong1995]: if `graphDim C ≤ d` and `β` is finite, `C` realizes at most
`∑_{i ≤ d} C(n |β|, i)` labelings on any `n` points `x : Fin n → α`. -/
theorem ncard_restriction_le_sum_choose_graphDim [Fintype β] {C : ConceptClass α β} {d : ℕ}
    (hd : graphDim C ≤ d) {n : ℕ} (x : Fin n → α) :
    ((· ∘ x) '' C).ncard ≤ ∑ i ∈ range (d + 1), (n * Fintype.card β).choose i := by
  classical
  let e : Fin (n * Fintype.card β) ≃ Fin n × β :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin β).symm))
  let pts : Fin (n * Fintype.card β) → α × β := fun j => ((x (e j).1), (e j).2)
  let encode : (Fin n → β) → (Fin (n * Fintype.card β) → Bool) :=
    fun v j => decide (v (e j).1 = (e j).2)
  have hinj : Function.Injective encode := fun v₁ v₂ heq => funext fun i => by
    have h := congrFun heq (e.symm (i, v₁ i))
    simp only [encode, Equiv.apply_symm_apply] at h
    exact (of_decide_eq_true h.symm).symm
  have hsub : encode '' ((· ∘ x) '' C) ⊆ restriction (conceptGraph C) pts := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact mem_restriction.mpr ⟨fun p => decide (c p.1 = p.2), ⟨c, hc, rfl⟩, fun _ => rfl⟩
  have hevc : ∀ W : Finset (α × β), SetShatters (conceptGraph C) ↑W → W.card ≤ d := fun W hW =>
    Nat.cast_le.mp (hW.card_le_evcDim.trans ((graphDim_eq_evcDim_conceptGraph C).symm.le.trans hd))
  calc ((· ∘ x) '' C).ncard
      = (encode '' ((· ∘ x) '' C)).ncard := (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (restriction (conceptGraph C) pts).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ growthFunction (conceptGraph C) (n * Fintype.card β) :=
        ncard_restriction_le_growthFunction (conceptGraph C) pts
    _ ≤ ∑ i ∈ range (d + 1), (n * Fintype.card β).choose i :=
        growthFunction_le_sum_choose hevc _

end Cslib.MachineLearning.PACLearning
