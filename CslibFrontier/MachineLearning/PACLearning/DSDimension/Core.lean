/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.GraphDimension
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Pseudo-Cubes and the Daniely–Shalev-Shwartz (DS) Dimension

This module defines pseudo-cubes (`IsPseudoCube`), DS-shattering (`DSShatters`), and the
Daniely–Shalev-Shwartz dimension (`dsDim`, `HasFiniteDSDim`) [DanielyShalevShwartz2014;
BrukhimCarmonDinurMoranYehudayoff2022], proves that every pseudo-cube on `ι` has at least `2 ^ |ι|`
elements, identifies `dsDim` with `evcDim` on Boolean classes, and relates `dsDim` to `graphDim`.

## Main definitions

- `IsPseudoCube P`: a nonempty `Finset (ι → β)` closed under coordinate `i`-neighbors.
- `DSShatters C W`, `dsDim C`, `HasFiniteDSDim C`: DS-shattering and the Daniely–Shalev-Shwartz
  dimension.

## Main results

- `IsPseudoCube.image_precomp`: injective coordinate projections of pseudo-cubes are pseudo-cubes.
- `IsPseudoCube.two_pow_card_le_card`: every pseudo-cube on `ι` has at least `2 ^ |ι|` elements.
- `isPseudoCube_iff_eq_univ_of_card_eq_two`, `dsDim_eq_evcDim`: on two-element label spaces (and
  `Bool`), pseudo-cubes are full Boolean hypercubes and `dsDim C = evcDim C`.
- `DSShatters.finite`: only finite sets can be DS-shattered.
- `DSShatters.graphShatters`, `dsDim_le_graphDim`: every DS-shattered set is G-shattered, so
  `dsDim C ≤ graphDim C`.

## References

* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {α β γ ι κ : Type*}

/-! ### Pseudo-cubes and the Daniely–Shalev-Shwartz (DS) dimension -/

/-- A finite set `P` of labelings `ι → β` is a **pseudo-cube** on `ι` if it is nonempty and every
`f ∈ P` and coordinate `i : ι` admits an *`i`-neighbor* `g ∈ P` differing from `f` exclusively at
coordinate `i` [DanielyShalevShwartz2014; BrukhimCarmonDinurMoranYehudayoff2022]. -/
@[expose] def IsPseudoCube (P : Finset (ι → β)) : Prop :=
  P.Nonempty ∧ ∀ f ∈ P, ∀ i : ι, ∃ g ∈ P, g i ≠ f i ∧ ∀ j, j ≠ i → g j = f j

/-- Precomposing along an injection projects a pseudo-cube onto a smaller coordinate set. -/
theorem IsPseudoCube.image_precomp [DecidableEq (κ → β)] {P : Finset (ι → β)}
    (hP : IsPseudoCube P) {e : κ → ι} (he : Function.Injective e) :
    IsPseudoCube (P.image (· ∘ e)) := by
  rcases hP with ⟨hne, hnbr⟩
  refine ⟨hne.image _, fun h hh k => ?_⟩
  rcases mem_image.mp hh with ⟨f, hfP, rfl⟩
  obtain ⟨g, hgP, hne_k, heq⟩ := hnbr f hfP (e k)
  exact ⟨g ∘ e, mem_image_of_mem _ hgP, hne_k, fun k' hk' => heq (e k') (he.ne hk')⟩

private theorem card_pseudoCube_fin :
    ∀ {n : ℕ} {P : Finset (Fin n → β)}, IsPseudoCube P → 2 ^ n ≤ P.card
  | 0, _, ⟨hne, _⟩ => by simpa using Finset.card_pos.mpr hne
  | n + 1, P, hP => by
    classical
    let P' : Finset (Fin n → β) := P.image (· ∘ Fin.succ)
    have hfib : ∀ t ∈ P', 2 ≤ (P.filter fun f => f ∘ Fin.succ = t).card := fun t ht => by
      rcases mem_image.mp ht with ⟨f, hfP, rfl⟩
      obtain ⟨g, hgP, h0, hother⟩ := hP.2 f hfP 0
      exact Finset.one_lt_card_iff.mpr ⟨g, f,
        mem_filter.mpr ⟨hgP, funext fun j => hother j.succ (Fin.succ_ne_zero j)⟩,
        mem_filter.mpr ⟨hfP, rfl⟩, fun heq => h0 (congrFun heq 0)⟩
    calc 2 ^ (n + 1)
        = 2 * 2 ^ n := by ring
      _ ≤ 2 * P'.card :=
          Nat.mul_le_mul_left 2 (card_pseudoCube_fin (hP.image_precomp (Fin.succ_injective n)))
      _ = ∑ _t ∈ P', 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ P', (P.filter fun f => f ∘ Fin.succ = t).card := sum_le_sum hfib
      _ = P.card := (card_eq_sum_card_fiberwise fun f hf => mem_image_of_mem _ hf).symm

/-- Every pseudo-cube on a finite coordinate set `ι` has at least `2 ^ |ι|` elements. -/
theorem IsPseudoCube.two_pow_card_le_card [Fintype ι] {P : Finset (ι → β)}
    (hP : IsPseudoCube P) : 2 ^ Fintype.card ι ≤ P.card := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hPe : IsPseudoCube (P.image (· ∘ e)) := hP.image_precomp e.injective
  have hinj : Function.Injective (fun f : ι → β => f ∘ e) :=
    fun f₁ f₂ h => funext fun i => by simpa using congrFun h (e.symm i)
  calc 2 ^ Fintype.card ι
      ≤ (P.image (· ∘ e)).card := card_pseudoCube_fin hPe
    _ = P.card := card_image_of_injective P hinj

/-- Over a two-element label space, a finite family on `ι` is a pseudo-cube iff it is the entire
hypercube `Finset.univ`. -/
theorem isPseudoCube_iff_eq_univ_of_card_eq_two [DecidableEq ι] [Fintype ι] [Fintype β]
    (hβ : Fintype.card β = 2) (P : Finset (ι → β)) :
    IsPseudoCube P ↔ P = Finset.univ := by
  classical
  constructor
  · intro hP
    refine eq_univ_of_card P (le_antisymm (card_le_univ P) ?_)
    have hcard : Fintype.card (ι → β) = 2 ^ Fintype.card ι := by
      rw [Fintype.card_pi, prod_const, card_univ, hβ]
    exact hcard ▸ hP.two_pow_card_le_card
  · rintro rfl
    have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    refine ⟨univ_nonempty, fun f _ i => ?_⟩
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card β) (f i)
    exact ⟨Function.update f i b, mem_univ _, by simp [hb],
      fun _ hj => Function.update_of_ne hj b f⟩

/-- A concept class `C` *DS-shatters* a set `W` if the restriction of `C` to `W` contains a
pseudo-cube on `W` [DanielyShalevShwartz2014; BrukhimCarmonDinurMoranYehudayoff2022]. -/
@[expose] def DSShatters (C : ConceptClass α β) (W : Set α) : Prop :=
  ∃ P : Finset (W → β), (↑P : Set (W → β)) ⊆ (fun c (x : W) => c x.val) '' C ∧ IsPseudoCube P

/-- The *Daniely–Shalev-Shwartz (DS) dimension* of `C` is the supremum in `ℕ∞` of the sizes of
finite DS-shattered sets [DanielyShalevShwartz2014; BrukhimCarmonDinurMoranYehudayoff2022]. -/
noncomputable def dsDim (C : ConceptClass α β) : ℕ∞ :=
  ⨆ W : Finset α, ⨆ _ : DSShatters C ↑W, (W.card : ℕ∞)

/-- The DS dimension is finite. -/
@[expose] def HasFiniteDSDim (C : ConceptClass α β) : Prop := dsDim C ≠ ⊤

/-- Only finite sets can be DS-shattered: each coordinate of `W` requires a distinct `i`-neighbor in
the finite pseudo-cube `P`. -/
theorem DSShatters.finite {C : ConceptClass α β} {W : Set α} (hW : DSShatters C W) :
    W.Finite := by
  obtain ⟨P, _, ⟨f, hfP⟩, hnbr⟩ := hW
  choose g hgP hne heq using hnbr f hfP
  have : Finite W := Finite.of_injective (fun x : W => (⟨g x, hgP x⟩ : P)) fun x₁ x₂ h =>
    by_contra fun hx => hne x₁ ((congrFun (congrArg Subtype.val h) x₁).trans (heq x₂ x₁ hx))
  exact Set.toFinite W

/-- DS-shattering passes to subsets. -/
theorem DSShatters.subset {C : ConceptClass α β} {W V : Set α}
    (hW : DSShatters C W) (hVW : V ⊆ W) : DSShatters C V := by
  classical
  obtain ⟨P, hPsub, hP⟩ := hW
  refine ⟨P.image (· ∘ Set.inclusion hVW), fun _ hg => ?_,
    hP.image_precomp (Set.inclusion_injective hVW)⟩
  rcases mem_image.mp (mem_coe.mp hg) with ⟨_, hfP, rfl⟩
  obtain ⟨c, hc, rfl⟩ := hPsub hfP
  exact ⟨c, hc, rfl⟩

/-- DS-shattering is monotone with respect to enlarging the concept class. -/
theorem DSShatters.superset {C C' : ConceptClass α β} {W : Set α}
    (hW : DSShatters C W) (hCC' : C ⊆ C') : DSShatters C' W :=
  let ⟨P, hPsub, hP⟩ := hW
  ⟨P, hPsub.trans (Set.image_mono hCC'), hP⟩

/-- Only nonempty concept classes can DS-shatter any set. -/
theorem DSShatters.nonempty {C : ConceptClass α β} {W : Set α}
    (hW : DSShatters C W) : C.Nonempty :=
  let ⟨_, hPsub, ⟨_, hfP⟩, _⟩ := hW
  let ⟨c, hc, _⟩ := hPsub hfP
  ⟨c, hc⟩

/-- Any nonempty concept class DS-shatters the empty set. -/
theorem dsShatters_empty {C : ConceptClass α β} (hC : C.Nonempty) :
    DSShatters C ∅ :=
  let ⟨c, hc⟩ := hC
  ⟨{fun x : (∅ : Set α) => c x.val}, by simpa using ⟨c, hc, rfl⟩,
    singleton_nonempty _, fun _ _ i => i.property.elim⟩

/-- DS-shattering transfers along restrictions `e : γ → α`: if `(· ∘ e) '' C` DS-shatters `W`,
then `e` is injective on `W` and `C` DS-shatters `e '' W`. -/
theorem DSShatters.of_restrict {C : ConceptClass α β} {e : γ → α} {W : Set γ}
    (hW : DSShatters ((· ∘ e) '' C) W) : Set.InjOn e W ∧ DSShatters C (e '' W) := by
  classical
  obtain ⟨P, hPsub, ⟨f₀, hf₀⟩, hnbr⟩ := hW
  have hinj : Set.InjOn e W := fun i hi j hj hij => by_contra fun hne => by
    obtain ⟨g, hgP, hgi, hgj⟩ := hnbr f₀ hf₀ ⟨i, hi⟩
    obtain ⟨_, ⟨c₁, _, rfl⟩, hc₁⟩ := hPsub hf₀
    obtain ⟨_, ⟨c₂, _, rfl⟩, hc₂⟩ := hPsub hgP
    have hneq : (⟨j, hj⟩ : W) ≠ ⟨i, hi⟩ := fun h => hne (Subtype.mk.inj h).symm
    have h1 : c₁ (e i) = f₀ ⟨i, hi⟩ := congrFun hc₁ ⟨i, hi⟩
    have h2 : c₁ (e j) = f₀ ⟨j, hj⟩ := congrFun hc₁ ⟨j, hj⟩
    have h3 : c₂ (e i) = g ⟨i, hi⟩ := congrFun hc₂ ⟨i, hi⟩
    have h4 : c₂ (e j) = g ⟨j, hj⟩ := congrFun hc₂ ⟨j, hj⟩
    exact hgi (by rw [← h3, hij, h4, hgj ⟨j, hj⟩ hneq, ← h2, ← hij, h1])
  let eqv : W ≃ (e '' W) := Equiv.Set.imageOfInjOn e W hinj
  refine ⟨hinj, P.image (· ∘ eqv.symm), fun _ hg => ?_,
    IsPseudoCube.image_precomp ⟨⟨f₀, hf₀⟩, hnbr⟩ eqv.symm.injective⟩
  rcases mem_image.mp (mem_coe.mp hg) with ⟨_, hfP, rfl⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hPsub hfP
  exact ⟨c, hc, funext fun y => congrArg (fun z : e '' W => c z.val) (eqv.apply_symm_apply y).symm⟩

/-- Any finite DS-shattered set has cardinality at most `dsDim C`. -/
theorem DSShatters.card_le_dsDim {C : ConceptClass α β} {W : Finset α}
    (hW : DSShatters C ↑W) : (W.card : ℕ∞) ≤ dsDim C :=
  le_iSup₂_of_le W hW le_rfl

/-- `dsDim C ≤ d` iff every finite DS-shattered set has size at most `d`. -/
theorem dsDim_le_iff {C : ConceptClass α β} {d : ℕ∞} :
    dsDim C ≤ d ↔ ∀ W : Finset α, DSShatters C ↑W → (W.card : ℕ∞) ≤ d :=
  iSup₂_le_iff

/-- A class has finite DS dimension iff the cardinalities of finite DS-shattered sets are
uniformly bounded. -/
theorem hasFiniteDSDim_iff {C : ConceptClass α β} :
    HasFiniteDSDim C ↔ ∃ n : ℕ, ∀ W : Finset α, DSShatters C ↑W → W.card ≤ n :=
  iSup_finset_card_ne_top_iff

/-- Every concept class on a finite domain has finite DS dimension. -/
theorem hasFiniteDSDim_of_finite [Finite α] (C : ConceptClass α β) :
    HasFiniteDSDim C :=
  have := Fintype.ofFinite α
  hasFiniteDSDim_iff.mpr ⟨Fintype.card α, fun W _ => W.card_le_univ⟩

/-- A positive finite DS dimension is witnessed by a finite DS-shattered set of that size. -/
theorem exists_dsShatters_card_eq {C : ConceptClass α β} {d : ℕ}
    (hd : dsDim C = d) (hpos : 0 < d) :
    ∃ W : Finset α, W.card = d ∧ DSShatters C ↑W :=
  exists_finset_card_eq_of_iSup hd hpos

/-- For a finite set `W` and `Bool` labels, DS-shattering coincides with ordinary VC shattering. -/
theorem dsShatters_iff_setShatters {C : ConceptClass α Bool} {W : Finset α} :
    DSShatters C ↑W ↔ SetShatters C ↑W := by
  classical
  constructor
  · rintro ⟨P, hPsub, hP⟩ T hT
    have hPuniv : P = Finset.univ :=
      (isPseudoCube_iff_eq_univ_of_card_eq_two Fintype.card_bool P).mp hP
    obtain ⟨c, hc, hcf⟩ := hPsub (hPuniv ▸ mem_univ fun x : (↑W : Set α) => decide (x.val ∈ T))
    refine ⟨c, hc, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨hcx, hxW⟩ => by simpa [hcx] using (congrFun hcf ⟨x, hxW⟩).symm,
      fun hxT => ⟨by simpa [hxT] using (congrFun hcf ⟨x, hT hxT⟩), hT hxT⟩⟩
  · intro hsh
    refine ⟨Finset.univ, fun f _ => ?_,
      (isPseudoCube_iff_eq_univ_of_card_eq_two Fintype.card_bool _).mpr rfl⟩
    obtain ⟨c, hc, hcT⟩ :=
      hsh {x ∈ (↑W : Set α) | ∃ hx : x ∈ W, f ⟨x, hx⟩ = true} fun _ hx => hx.1
    refine ⟨c, hc, funext fun ⟨x, hxW⟩ => ?_⟩
    by_cases hfx : f ⟨x, hxW⟩ = true
    · exact (show x ∈ c ⁻¹' {true} ∩ ↑W from hcT ▸ ⟨hxW, hxW, hfx⟩).1.trans hfx.symm
    · have hnot : x ∉ c ⁻¹' {true} ∩ ↑W := fun hm =>
        let ⟨_, _, ht⟩ := hcT ▸ hm
        hfx ht
      cases hcx : c x
      · exact hcx.trans (Bool.eq_false_iff.mpr hfx).symm
      · exact (hnot ⟨hcx, hxW⟩).elim

/-- With `Bool` labels, the DS and extended VC dimensions agree. -/
theorem dsDim_eq_evcDim (C : ConceptClass α Bool) : dsDim C = evcDim C := by
  simp only [dsDim, evcDim, dsShatters_iff_setShatters]

/-- Every DS-shattered set is G-shattered: starting from any anchor `f₀ ∈ P`, walking along
coordinate neighbors one element of `W \ B` at a time produces a labeling in `P` agreeing with `f₀`
on `B` and disagreeing with `f₀` on `W \ B`. -/
theorem DSShatters.graphShatters {C : ConceptClass α β} {W : Set α}
    (hW : DSShatters C W) : GraphShatters C W := by
  classical
  have : Finite W := hW.finite.to_subtype
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨P, hPsub, ⟨f₀, hf₀⟩, hnbr⟩ := hW
  obtain ⟨c₀, _, hcf₀⟩ := hPsub hf₀
  have hwalk : ∀ D : Finset W,
      ∃ h ∈ P, (∀ x ∈ D, h x ≠ f₀ x) ∧ ∀ x ∉ D, h x = f₀ x := fun D => by
    induction D using Finset.induction with
    | empty => exact ⟨f₀, hf₀, fun _ hx => (notMem_empty _ hx).elim, fun _ _ => rfl⟩
    | insert i D hiD ih =>
      obtain ⟨h, hhP, hneD, heqD⟩ := ih
      obtain ⟨h', hh'P, h'i, h'other⟩ := hnbr h hhP i
      refine ⟨h', hh'P, fun x hx => ?_, fun x hx => ?_⟩
      · rcases mem_insert.mp hx with rfl | hxD
        · exact heqD x hiD ▸ h'i
        · exact h'other x (fun heq => hiD (heq ▸ hxD)) ▸ hneD x hxD
      · exact (h'other x (fun heq => hx (heq ▸ mem_insert_self i D))).trans
          (heqD x fun hm => hx (mem_insert_of_mem hm))
  refine ⟨c₀, fun B hB => ?_⟩
  let D : Finset W := Finset.univ.filter fun x => x.val ∉ B
  obtain ⟨h, hhP, hneD, heqD⟩ := hwalk D
  obtain ⟨c, hc, hch⟩ := hPsub hhP
  exact ⟨c, hc, fun x hxB =>
      (congrFun hch ⟨x, hB hxB⟩).trans
        ((heqD ⟨x, hB hxB⟩ (by simp [D, hxB])).trans (congrFun hcf₀ ⟨x, hB hxB⟩).symm),
    fun x hx => by
      have h1 : c x = h ⟨x, hx.1⟩ := congrFun hch ⟨x, hx.1⟩
      have h2 : c₀ x = f₀ ⟨x, hx.1⟩ := congrFun hcf₀ ⟨x, hx.1⟩
      rw [h1, h2]
      exact hneD ⟨x, hx.1⟩ (by simp [D, hx.2])⟩

/-- The Daniely–Shalev-Shwartz dimension never exceeds the graph dimension. -/
theorem dsDim_le_graphDim (C : ConceptClass α β) : dsDim C ≤ graphDim C :=
  dsDim_le_iff.mpr fun _ hW => hW.graphShatters.card_le_graphDim

end Cslib.MachineLearning.PACLearning
