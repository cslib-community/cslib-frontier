/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.EquivFin

/-!
# Basic facts about the VC dimension

The VC dimension is the supremum of shattered cardinalities in `ℕ∞`
[ShalevShwartzBenDavid2014, Definition 6.5]. The definition `evcDim` and its order bounds
come from [cslib#966](https://github.com/leanprover/cslib/pull/966) at `18e0d4fc`.
On a class of finite VC dimension, `natCast_vcDim` identifies the natural number in the
pinned cslib API with this supremum. This module also collects the `iSup`-attainment lemmas for
finite shattered sets and precomposition transfer (`SetShatters.injOn_of_comp`,
`SetShatters.image_of_comp`, `SetShatters.card_le_of_comp`).
-/

public section

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

/-- The VC dimension is the supremum of the sizes of finite shattered sets. A class
shattering arbitrarily large sets has dimension `⊤` [ShalevShwartzBenDavid2014, Definition 6.5]. -/
@[expose] noncomputable def evcDim (C : ConceptClass α Bool) : ℕ∞ :=
  ⨆ W : Finset α, ⨆ _ : SetShatters C ↑W, (W.card : ℕ∞)

/-- Every shattered finite set has cardinality at most the extended VC dimension. -/
theorem SetShatters.card_le_evcDim {C : ConceptClass α Bool} {W : Finset α}
    (hW : SetShatters C ↑W) : (W.card : ℕ∞) ≤ evcDim C :=
  le_iSup₂_of_le W hW le_rfl

/-- Bounding the VC dimension amounts to bounding every finite shattered set. -/
theorem evcDim_le_iff {C : ConceptClass α Bool} {n : ℕ∞} :
    evcDim C ≤ n ↔ ∀ W : Finset α, SetShatters C ↑W → (W.card : ℕ∞) ≤ n :=
  iSup₂_le_iff

/-- A finite set shattered by a class of finite VC dimension has at most `vcDim C` elements. -/
theorem SetShatters.card_le_vcDim {C : ConceptClass α Bool} (hC : HasFiniteVCDim C)
    {W : Finset α} (hW : SetShatters C ↑W) : W.card ≤ vcDim C :=
  le_csSup hC ⟨W, rfl, hW⟩

/-- For a finite-dimensional class the natural and extended VC dimensions agree. -/
theorem natCast_vcDim {C : ConceptClass α Bool} (hC : HasFiniteVCDim C) :
    (vcDim C : ℕ∞) = evcDim C := by
  rw [vcDim, ENat.natCast_sSup hC]
  apply le_antisymm
  · exact iSup₂_le fun _ ⟨W, h, hW⟩ => h ▸ hW.card_le_evcDim
  · exact evcDim_le_iff.mpr fun W hW => le_iSup₂_of_le W.card ⟨W, rfl, hW⟩ le_rfl

/-- The extended VC dimension is infinite precisely when shattered cardinalities are unbounded. -/
theorem evcDim_eq_top_iff {C : ConceptClass α Bool} :
    evcDim C = ⊤ ↔ ¬ HasFiniteVCDim C := by
  constructor
  · intro h hC
    exact ENat.natCast_ne_top (vcDim C) ((natCast_vcDim hC).trans h)
  · contrapose!
    intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
    exact hasFiniteVCDim_iff.mpr ⟨n, fun W hW => Nat.cast_le.mp (hn ▸ hW.card_le_evcDim)⟩

/-- Every class on a finite domain has finite VC dimension. -/
theorem hasFiniteVCDim_of_finite [Finite α] (C : ConceptClass α Bool) : HasFiniteVCDim C :=
  have := Fintype.ofFinite α
  hasFiniteVCDim_iff.mpr ⟨Fintype.card α, fun W _ => W.card_le_univ⟩

/-- Unboundedness equivalence for `⨆ W : Finset α, ⨆ _ : P W, (W.card : ℕ∞)`. -/
theorem iSup_finset_card_ne_top_iff {P : Finset α → Prop} :
    (⨆ W : Finset α, ⨆ _ : P W, (W.card : ℕ∞)) ≠ ⊤ ↔
      ∃ n : ℕ, ∀ W : Finset α, P W → W.card ≤ n :=
  ⟨fun h => let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
    ⟨n, fun W hW => Nat.cast_le.mp (hn ▸ le_iSup₂_of_le W hW le_rfl)⟩,
   fun ⟨n, hn⟩ => ne_top_of_le_ne_top (ENat.natCast_ne_top n)
    (iSup₂_le_iff.mpr fun W hW => Nat.cast_le.mpr (hn W hW))⟩

/-- A positive finite supremum of `Finset.card` over `P` is attained by some witness `W`. -/
theorem exists_finset_card_eq_of_iSup {P : Finset α → Prop} {d : ℕ}
    (hd : (⨆ W : Finset α, ⨆ _ : P W, (W.card : ℕ∞)) = d) (hpos : 0 < d) :
    ∃ W : Finset α, W.card = d ∧ P W := by
  rcases d with _ | n
  · cases hpos
  · obtain ⟨W, hlt⟩ := lt_iSup_iff.mp <|
      (show (n : ℕ∞) < (n + 1 : ℕ) by exact_mod_cast Nat.lt_succ_self n).trans_eq hd.symm
    obtain ⟨hW, hlt⟩ := lt_iSup_iff.mp hlt
    exact ⟨W, (Nat.cast_le.mp (hd ▸ le_iSup₂_of_le W hW le_rfl)).antisymm (Nat.cast_lt.mp hlt), hW⟩

/-- If `c ⁻¹' {true} ∩ W = T`, then membership of `x ∈ W` in `T` coincides with `c x = true`. -/
theorem eval_eq_bool_of_inter_eq {c : α → Bool} {W T : Set α}
    (h : c ⁻¹' {true} ∩ W = T) {x : α} (hx : x ∈ W) :
    (c x = true) ↔ x ∈ T := by
  have hmem := congrArg (x ∈ ·) h
  simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hx, and_true,
    eq_iff_iff] using hmem

/-- A class of finite VC dimension `vcDim C ≥ k ≥ 1` shatters a finite set of cardinality
`vcDim C`. -/
theorem exists_setShatters_card_eq_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) {k : ℕ} (hk : 1 ≤ k) (hvc : k ≤ vcDim C) :
    ∃ W : Finset α, W.card = vcDim C ∧ SetShatters C ↑W := by
  have hne : {n : ℕ | ∃ W : Finset α, W.card = n ∧ SetShatters C ↑W}.Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h => by
      have hle : k ≤ 0 := by simpa [vcDim, h] using hvc
      omega
  obtain ⟨W, hWcard, hW⟩ := Nat.sSup_mem hne hbdd
  exact ⟨W, hWcard, hW⟩

section Comp

variable {ι κ : Type*}

/-- If the precomposed class `{g ∘ φ | g ∈ G}` shatters `W`, then `φ` is injective on `W`: two
points of `W` with the same image receive the same label from every concept of the class, so no
concept separates them. -/
theorem SetShatters.injOn_of_comp {G : ConceptClass κ Bool} {φ : ι → κ} {W : Set ι}
    (hW : SetShatters ((fun g => g ∘ φ) '' G) W) : Set.InjOn φ W := by
  intro i hi j hj hij
  by_contra hne
  obtain ⟨_, ⟨g, -, rfl⟩, hg⟩ := hW {i} (Set.singleton_subset_iff.2 hi)
  have hgi : g (φ i) = true := by
    have : i ∈ (g ∘ φ) ⁻¹' {true} ∩ W := hg ▸ Set.mem_singleton i
    exact this.1
  have hgj : j ∈ (g ∘ φ) ⁻¹' {true} ∩ W := ⟨show g (φ j) = true from hij ▸ hgi, hj⟩
  exact hne (hg ▸ hgj : j ∈ ({i} : Set ι)).symm

/-- If the precomposed class `{g ∘ φ | g ∈ G}` shatters `W`, then `G` shatters `φ '' W`. -/
theorem SetShatters.image_of_comp {G : ConceptClass κ Bool} {φ : ι → κ} {W : Set ι}
    (hW : SetShatters ((fun g => g ∘ φ) '' G) W) : SetShatters G (φ '' W) := by
  intro V hV
  obtain ⟨_, ⟨g, hg, rfl⟩, hgW⟩ := hW (W ∩ φ ⁻¹' V) Set.inter_subset_left
  have key (i : ι) : g (φ i) = true ∧ i ∈ W ↔ i ∈ W ∧ φ i ∈ V := Set.ext_iff.1 hgW i
  refine ⟨g, hg, Set.ext fun k => ⟨?_, fun hk => ?_⟩⟩
  · rintro ⟨hgk, i, hi, rfl⟩
    exact ((key i).1 ⟨hgk, hi⟩).2
  · obtain ⟨i, hi, rfl⟩ := hV hk
    exact ⟨((key i).2 ⟨hi, hk⟩).1, i, hi, rfl⟩

/-- A bound on the finite sets shattered by `G` bounds the finite sets shattered by the precomposed
class `{g ∘ φ | g ∈ G}`. -/
theorem SetShatters.card_le_of_comp {G : ConceptClass κ Bool} {d : ℕ}
    (hG : ∀ V : Finset κ, SetShatters G ↑V → V.card ≤ d) {φ : ι → κ} {W : Finset ι}
    (hW : SetShatters ((fun g => g ∘ φ) '' G) ↑W) : W.card ≤ d := by
  classical
  rw [← Finset.card_image_of_injOn hW.injOn_of_comp]
  exact hG _ (by simpa only [Finset.coe_image] using hW.image_of_comp)

end Comp

end Cslib.MachineLearning.PACLearning
