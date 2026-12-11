/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Seed
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Option

/-!
# Five-cell nonsingular partitions in dimension three

Nonsingularity rules out facets. Volume then forces three edges and two points, and each
coordinate is free in exactly one edge. Once a point is moved to the origin, the edges
have just two possible orientations. Exchanging two coordinates identifies them.

## Main results

* `Cslib.BitString.SubcubePartition.IsPartition.eq_seedThree` identifies any such partition
  with `seedThree` up to coordinate permutations and changes of polarity.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {P : Finset (PartialAssignment (Fin 3))}

/-- Each cell fixes at least two coordinates, since fixing just one would force
a unique occurrence of one polarity. -/
private theorem free_card_le_one (hP : IsPartition P) (hs : Nonsingular P)
    {ρ : PartialAssignment (Fin 3)} (hρ : ρ ∈ P) : ρ.free.card ≤ 1 := by
  have other (i : Fin 3) : ∃ j, j ≠ i ∧ ρ j ≠ none := by
    let b := (ρ i).getD false
    obtain ⟨σ, hσ, hn⟩ := exists_mem_ne (hs i b) ρ
    obtain ⟨hp, hi⟩ := mem_filter.mp hσ
    obtain ⟨j, hj, _, h⟩ := hP.conflict hρ hp hn.symm
    refine ⟨j, ?_, hj⟩
    intro hji
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
    apply h
    rw [hji] at hc ⊢
    simp [hi, b, hc]
  obtain ⟨i, _, hi⟩ := other 0
  obtain ⟨j, hne, hj⟩ := other i
  have hfix : 1 < ρ.support.card := one_lt_card.mpr
    ⟨j, by simp [Option.isSome_iff_ne_none, hj], i, by simp [Option.isSome_iff_ne_none, hi], hne⟩
  have h := card_add_card_compl ρ.free
  rw [PartialAssignment.compl_free, Fintype.card_fin] at h
  omega

private theorem point_and_edges (hP : IsPartition P) (hs : Nonsingular P) (hc : P.card = 5) :
    (∃ x : Fin 3 → Bool, (fun i => some (x i)) ∈ P) ∧
      ∀ i, ∃ ρ ∈ P, ρ i = none ∧ ∀ j, j ≠ i → ρ j ≠ none := by
  have sum : (∑ ρ ∈ P, ρ.free.card) = 3 := by
    have hv := hP.volume
    have eq (ρ) (hρ : ρ ∈ P) : 2 ^ ρ.free.card = ρ.free.card + 1 := by
      have h := free_card_le_one hP hs hρ
      have : ρ.free.card = 0 ∨ ρ.free.card = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [sum_congr rfl eq, sum_add_distrib] at hv
    simp [hc] at hv
    omega
  constructor
  · by_contra! h
    have hpos (ρ) (hρ : ρ ∈ P) : 1 ≤ ρ.free.card := by
      by_contra! hh
      have hf := card_eq_zero.mp (show ρ.free.card = 0 by omega)
      have hex (i) : ∃ b, ρ i = some b :=
        Option.ne_none_iff_exists'.mp (fun e => by
          have : i ∈ ρ.free := PartialAssignment.mem_free.mpr e
          simp [hf] at this)
      choose x hx using hex
      exact h x (funext hx ▸ hρ)
    have hl := sum_le_sum hpos
    simp [hc, sum] at hl
  · let f (i : Fin 3) := (P.filter fun ρ => ρ i = none).card
    have hle (i) : f i ≤ 1 := by
      have h := card_eq_sum_card_fiberwise
        (s := P) (t := univ) (f := fun ρ => ρ i) (fun _ _ => mem_univ _)
      rw [Fintype.sum_option, Fintype.sum_bool] at h
      have htrue := hs i true
      have hfalse := hs i false
      unfold f
      omega
    have hsum : (∑ i, f i) = 3 := by
      simp only [f, card_filter]
      rw [sum_comm]
      simpa only [PartialAssignment.free, card_filter] using sum
    intro i
    have hpos : 0 < f i := by
      by_contra! h
      have hlt : ∑ i, f i < ∑ _ : Fin 3, (1 : ℕ) :=
        sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, by omega⟩
      simp [hsum] at hlt
    obtain ⟨ρ, hρ⟩ := card_pos.mp hpos
    obtain ⟨hr, hi⟩ := mem_filter.mp hρ
    refine ⟨ρ, hr, hi, fun j hji hj => ?_⟩
    exact (free_card_le_one hP hs hr).not_gt
      (one_lt_card.mpr ⟨j, by simp [hj], i, by simp [hi], hji⟩)

private def CompatibleOnlyIfEqual (ρ σ : PartialAssignment (Fin 3)) : Prop :=
  ρ ≠ σ → ∃ i, ρ i ≠ none ∧ σ i ≠ none ∧ ρ i ≠ σ i

private instance (ρ σ : PartialAssignment (Fin 3)) :
    Decidable (CompatibleOnlyIfEqual ρ σ) := by
  unfold CompatibleOnlyIfEqual
  infer_instance

private def edge (i : Fin 3) (a b : Bool) : PartialAssignment (Fin 3) :=
  Fin.insertNth (α := fun _ => Option Bool) i none ![some a, some b]

private def origin : PartialAssignment (Fin 3) :=
  fun _ => some false

/-- With the origin fixed, the first edge determines the orientation. If its first fixed
bit is true, exchange coordinates one and two. -/
private theorem edge_orientations : ∀ a b c d e f : Bool,
    CompatibleOnlyIfEqual (edge 0 a b) origin →
    CompatibleOnlyIfEqual (edge 1 c d) origin →
    CompatibleOnlyIfEqual (edge 2 e f) origin →
    CompatibleOnlyIfEqual (edge 0 a b) (edge 1 c d) →
    CompatibleOnlyIfEqual (edge 0 a b) (edge 2 e f) →
    CompatibleOnlyIfEqual (edge 1 c d) (edge 2 e f) →
    ∀ ρ, CompatibleOnlyIfEqual ρ origin →
      CompatibleOnlyIfEqual ρ (edge 0 a b) →
      CompatibleOnlyIfEqual ρ (edge 1 c d) →
      CompatibleOnlyIfEqual ρ (edge 2 e f) →
      ρ ∘ ((if a then Equiv.swap 1 2 else Equiv.refl _) : Equiv.Perm (Fin 3)) ∈ seedThree := by
  decide

private theorem normalized_eq_seedThree (hc : P.card = 5) (ho : origin ∈ P)
    (he : ∀ i, ∃ ρ ∈ P, ρ i = none ∧ ∀ j, j ≠ i → ρ j ≠ none)
    (hd : ∀ ρ ∈ P, ∀ σ ∈ P, CompatibleOnlyIfEqual ρ σ) :
    ∃ p : Equiv.Perm (Fin 3), ∀ ρ, ρ ∈ P ↔ ρ ∘ p ∈ seedThree := by
  have edges (i : Fin 3) : ∃ a b, edge i a b ∈ P := by
    obtain ⟨ρ, hρ, hi, hj⟩ := he i
    have shape : ∀ i : Fin 3, ∀ σ : PartialAssignment (Fin 3),
        σ i = none → (∀ j, j ≠ i → σ j ≠ none) → ∃ a b, σ = edge i a b := by decide
    obtain ⟨a, b, rfl⟩ := shape i ρ hi hj
    exact ⟨a, b, hρ⟩
  obtain ⟨a, b, h₀⟩ := edges 0
  obtain ⟨c, d, h₁⟩ := edges 1
  obtain ⟨e, f, h₂⟩ := edges 2
  let p := if a then Equiv.swap 1 2 else Equiv.refl (Fin 3)
  have subset : reindex p.symm P ⊆ seedThree := by
    intro ρ hρ
    have hr := mem_reindex.mp hρ
    have hm := edge_orientations a b c d e f
      (hd _ h₀ _ ho) (hd _ h₁ _ ho) (hd _ h₂ _ ho)
      (hd _ h₀ _ h₁) (hd _ h₀ _ h₂) (hd _ h₁ _ h₂) _
      (hd _ hr _ ho) (hd _ hr _ h₀) (hd _ hr _ h₁) (hd _ hr _ h₂)
    change ρ ∘ p.symm ∘ p ∈ seedThree at hm
    simpa using hm
  have h := eq_of_subset_of_card_le subset (by simp [hc])
  refine ⟨p, fun ρ => ?_⟩
  rw [← h, mem_reindex]
  simp [Function.comp_assoc]

private def flipBit (t : Bool) : Equiv.Perm Bool :=
  let f := fun b => b ^^ t
  have h : Function.LeftInverse f f := fun b => by simp [f]
  ⟨f, f, h, h⟩

private def flipSigns {ι : Type*} (x : ι → Bool) : Equiv.Perm (PartialAssignment ι) :=
  Equiv.piCongrRight fun i => (flipBit (x i)).optionCongr

/-- Up to flipping bits and relabelling coordinates, the unique nonsingular five-cell
partition of a three-dimensional cube consists of three edges and two antipodal points. -/
theorem IsPartition.eq_seedThree {ι : Type*} [Fintype ι] {P : Finset (PartialAssignment ι)}
    (hP : IsPartition P) (hN : Nonsingular P) (hn : Fintype.card ι = 3) (hc : P.card = 5) :
    ∃ x : ι → Bool, ∃ e : ι ≃ Fin 3, ∀ ρ, ρ ∈ P ↔
      (fun i => (ρ (e.symm i)).map (fun b => b ^^ x (e.symm i))) ∈ seedThree := by
  let e := Fintype.equivFinOfCardEq hn
  have hR := hP.reindex e
  obtain ⟨⟨x, hx⟩, he⟩ := point_and_edges hR (hN.reindex e) (by simp [hc])
  let flip := (flipSigns x).toEmbedding
  let Q := (SubcubePartition.reindex e P).map flip
  have ho : origin ∈ Q := by
    refine mem_map.mpr ⟨_, hx, ?_⟩
    funext i
    simp [flip, flipSigns, flipBit, origin]
  have hfree (i) : ∃ ρ ∈ Q, ρ i = none ∧ ∀ j, j ≠ i → ρ j ≠ none := by
    obtain ⟨ρ, hρ, hi, hj⟩ := he i
    refine ⟨_, mem_map_of_mem flip hρ, by simp [flip, flipSigns, hi], ?_⟩
    intro j hji
    simp [flip, flipSigns, hj j hji]
  have hd (ρ) (hρ : ρ ∈ Q) (σ) (hσ : σ ∈ Q) : CompatibleOnlyIfEqual ρ σ := by
    obtain ⟨ρ, hρ', rfl⟩ := mem_map.mp hρ
    obtain ⟨σ, hσ', rfl⟩ := mem_map.mp hσ
    intro hne
    obtain ⟨i, hi, hj, h⟩ := hR.conflict hρ' hσ' (fun h => hne (congrArg flip h))
    exact ⟨i, by simp [flip, flipSigns, hi], by simp [flip, flipSigns, hj],
      fun heq => h ((flipBit (x i)).optionCongr.injective heq)⟩
  obtain ⟨p, hp⟩ := normalized_eq_seedThree (by simp [Q, hc]) ho hfree hd
  refine ⟨x ∘ e, e.trans p.symm, fun ρ => ?_⟩
  have hr : flip (ρ ∘ e.symm) ∈ Q ↔ ρ ∈ P := by simp [Q, Function.comp_assoc]
  rw [← hr, hp]
  simp [flip, flipSigns, flipBit, Function.comp_def]

/-- Changing signs and relabelling the coordinates of `seedThree` preserves all three
properties of a leaf in a selector tree. -/
theorem of_eq_seedThree {ι : Type*} {P : Finset (PartialAssignment ι)}
    (x : ι → Bool) (e : ι ≃ Fin 3)
    (he : ∀ ρ, ρ ∈ P ↔
      (fun i => (ρ (e.symm i)).map (fun b => b ^^ x (e.symm i))) ∈ seedThree) :
    IsPartition P ∧ Nonsingular P ∧ P.card = 5 := by
  let f := (flipSigns x).trans (e.arrowCongr (Equiv.refl (Option Bool)))
  have hf (ρ) : ρ ∈ P ↔ f ρ ∈ seedThree := he ρ
  have hm : P.map f.toEmbedding = seedThree := by
    ext ρ
    rw [mem_map_equiv, hf, f.apply_symm_apply]
  have happ (ρ i) : f ρ (e i) = (flipBit (x i)).optionCongr (ρ i) := by
    change (flipSigns x ρ) (e.symm (e i)) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨?_, ?_, by rw [← card_map f.toEmbedding, hm, card_seedThree]⟩
  · intro y
    refine (f.existsUnique_congr ?_).mpr
      (isPartition_seedThree (fun i => y (e.symm i) ^^ x (e.symm i)))
    intro ρ
    refine and_congr (hf ρ) (e.forall_congr ?_)
    intro i
    simp only [happ, e.symm_apply_apply]
    have h : ∀ (o : Option Bool) (r t : Bool), (∀ b, o = some b → r = b) ↔
        ∀ b, (flipBit t).optionCongr o = some b → (r ^^ t) = b := by decide
    exact h _ _ _
  · intro i b
    have h := nonsingular_seedThree (e i) (b ^^ x i)
    rw [← hm, filter_map, card_map] at h
    apply h.trans_eq
    refine congrArg card (filter_congr fun ρ _ => ?_)
    change f ρ (e i) = (flipBit (x i)).optionCongr (some b) ↔ _
    rw [happ]
    exact (flipBit (x i)).optionCongr.injective.eq_iff

end Cslib.BitString.SubcubePartition
