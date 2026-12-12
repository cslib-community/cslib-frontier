/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Subcube
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Counting bad cuts: the combinatorial core of Lemma 5.2 of Impagliazzo, Paturi and Saks

This module proves the combinatorial core of Lemma 5.2 of
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997]. A set `K` of variables is ordered by a
permutation `π`; a cut `b` splits off the first `b` elements `firstIn K π b`, which are set to `β`,
while the rest of `K` is set to `¬β` and the variables outside `K` keep the default `ρ0`
(`setBy`). For a fixed set `U ⊆ K` of variables that stay free, the pair `(π, b)` is *bad*
(`Bad`) if `f` is not constant on the resulting subcube with free variables `U`.

The ordering lemma (`exists_cut_of_monotone`) shows that for every ordering at most `i = |U|`
cuts are bad when `U` is the block of `K` in positions `[b, b + i)`. Averaging over all orderings
by a reordering of positions (`reorder`) turns this into the counting bound `sum_bad_le`:
over all cuts `b ≤ |K| - i`, all `U ⊆ K` with `|U| = i` and all orderings, there are at most
`i · C(|K|, i) · n!` bad cases.

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.firstIn`: the first `c` elements of a set in a
  given ordering.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.setBy`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.Bad`: setting a block and bad cuts.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.sum_bad_le`: the counting core of Lemma 5.2.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 5, Lemma 5.2][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open BitString

variable {n : ℕ}


open Finset


/-! ### Rank in a subset -/

/-- The rank of `p` in `S`: the number of smaller elements of `S`. -/
private def rankIn (S : Finset (Fin n)) (p : Fin n) : ℕ := (S.filter (· < p)).card

private theorem rankIn_lt_rankIn {S : Finset (Fin n)} {p q : Fin n} (hp : p ∈ S) (hpq : p < q) :
    rankIn S p < rankIn S q := by
  unfold rankIn
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hpq⟩
  · have := h (mem_filter.2 ⟨hp, hpq⟩)
    simp at this

private theorem rankIn_lt_card {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ S) : rankIn S p < S.card := by
  unfold rankIn
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h hp
  simp at this

private theorem rankIn_injOn (S : Finset (Fin n)) : Set.InjOn (rankIn S) S := by
  intro p hp q hq h
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · exact absurd h (ne_of_lt (rankIn_lt_rankIn hp hpq))
  · exact hpq
  · exact absurd h.symm (ne_of_lt (rankIn_lt_rankIn hq hpq))

private theorem image_rankIn (S : Finset (Fin n)) : S.image (rankIn S) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    exact mem_range.2 (rankIn_lt_card hp)
  · rw [card_range, card_image_of_injOn (rankIn_injOn S)]

/-- The first `c` elements of `S`. -/
private def initSeg (S : Finset (Fin n))
    (c : ℕ) : Finset (Fin n) := S.filter (fun p => rankIn S p < c)

private theorem initSeg_subset (S : Finset (Fin n)) (c : ℕ) : initSeg S c ⊆ S := filter_subset _ _

private theorem card_initSeg (S : Finset (Fin n)) (c : ℕ) : (initSeg S c).card = min c S.card := by
  have h1 : (initSeg S c).image (rankIn S) = (range S.card).filter (· < c) := by
    rw [← image_rankIn S]
    ext r
    simp only [initSeg, mem_image, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hc⟩
    · rintro ⟨⟨p, hp, rfl⟩, hc⟩
      exact ⟨p, ⟨hp, hc⟩, rfl⟩
  have h2 : (range S.card).filter (· < c) = range (min c S.card) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  have h3 := card_image_of_injOn (s := initSeg S c) (fun p hp q hq h =>
    rankIn_injOn S (initSeg_subset S c hp) (initSeg_subset S c hq) h)
  rw [← h3, h1, h2, card_range]

private theorem initSeg_mono (S : Finset (Fin n)) {c c' : ℕ}
    (h : c ≤ c') : initSeg S c ⊆ initSeg S c' := by
  intro p hp
  simp only [initSeg, mem_filter] at hp ⊢
  exact ⟨hp.1, by omega⟩

/-! ### Orderings, cuts and bad cases -/

/-- The first `c` elements of `C` in the ordering `π`. -/
def firstIn (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (c : ℕ) : Finset (Fin n) :=
  C.filter (fun x => rankIn (C.map π.toEmbedding) (π x) < c)

/-- The first elements of `C` lie in `C`. -/
theorem firstIn_subset (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (c : ℕ) : firstIn C π c ⊆ C :=
  filter_subset _ _

private theorem firstIn_mono (C : Finset (Fin n)) (π : Equiv.Perm (Fin n)) {c c' : ℕ} (h : c ≤ c') :
    firstIn C π c ⊆ firstIn C π c' := by
  intro x hx
  simp only [firstIn, mem_filter] at hx ⊢
  exact ⟨hx.1, by omega⟩

/-- The elements of `K` with rank in `[b, b + i)`. -/
private def middleBlock (K : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (b i : ℕ) : Finset (Fin n) :=
  firstIn K π (b + i) \ firstIn K π b

private theorem middleBlock_subset (K : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (b i : ℕ) :
    middleBlock K π b i ⊆ K := fun _ hx => firstIn_subset K π _ (mem_sdiff.1 hx).1

section Kern

variable (f : BitString n → Bool) (β ρ0 : BitString n) (K : Finset (Fin n))

/-- Set `B` to `β`, the rest of `K` to `¬β`, and the variables outside `K` to `ρ0`. -/
@[expose] def setBy (B : Finset (Fin n)) : BitString n :=
  fun x => if x ∈ B then β x else if x ∈ K then !β x else ρ0 x

/-- After setting `B`, the function `f` is not constant on the free variables `U`. -/
@[expose] def Bad (U B : Finset (Fin n)) : Prop := ¬ ConstOn f (setBy β ρ0 K B) U

open scoped Classical in
/-- For every ordering, at most `i` cuts are bad when the middle block is free. -/
private theorem card_bad_cuts_le {h : BitString n → Bool} (hm : Monotone h)
    (hf : ∀ α, f α = h (α + β))
    (π : Equiv.Perm (Fin n)) (i : ℕ) :
    ((range (K.card - i + 1)).filter
      (fun b => Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b))).card ≤ i := by
  -- extensions agreeing with `ρ0` outside `K`
  have herw : ∀ b α, AgreesOff (middleBlock K π b i)
      (setBy β ρ0 K (firstIn K π b)) α → AgreesOff K ρ0 α := by
    intro b α hα x hx
    have hxm : x ∉ middleBlock K π b i := fun h => hx (middleBlock_subset K π b i h)
    have hxv : x ∉ firstIn K π b := fun h => hx (firstIn_subset K π b h)
    rw [hα x hxm]
    simp [setBy, hxv, hx]
  by_cases hk : ∃ α α', AgreesOff K ρ0 α ∧ AgreesOff K ρ0 α' ∧ f α ≠ f α'
  swap
  · have hnone : ∀ b, ¬ Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) := by
      intro b hs
      apply hs
      intro α α' h1 h2
      by_contra hne
      exact hk ⟨α, α', herw b α h1, herw b α' h2, hne⟩
    rw [filter_false_of_mem (fun b _ => hnone b)]
    simp
  obtain ⟨α₀, α₁, hα₀, hα₁, hne⟩ := hk
  have hKpos : 0 < K.card := by
    rcases Nat.eq_zero_or_pos K.card with h0 | h0
    · exfalso
      have hK : K = ∅ := card_eq_zero.1 h0
      subst hK
      apply hne
      have e0 : α₀ = ρ0 := funext fun x => hα₀ x (by simp)
      have e1 : α₁ = ρ0 := funext fun x => hα₁ x (by simp)
      rw [e0, e1]
    · exact h0
  let h' : BitString n → Bool := fun z => h (fun x => if x ∈ K then z x else xor (ρ0 x) (β x))
  have hm' : Monotone h' := by
    intro z z' hz
    apply hm
    intro x
    by_cases hx : x ∈ K
    · simp only [hx, ite_true]; exact hz x
    · simp only [hx, ite_false]; exact le_refl _
  -- `f α = h' (α + β)` for extensions of `ρ0`
  have hfh' : ∀ α, AgreesOff K ρ0 α → f α = h' (α + β) := by
    intro α hα
    rw [hf]
    congr 1
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, Pi.add_apply, Bool.add_eq_xor, hα x hx]
  -- `h'` depends only on `K`
  have hloc : ∀ z z', (∀ x, x ∈ K → z x = z' x) → h' z = h' z' := by
    intro z z' hzz
    change h _ = h _
    congr 1
    funext x
    by_cases hx : x ∈ K
    · simp [hx, hzz x hx]
    · simp [hx]
  have hnk' : ∃ γ γ', h' γ ≠ h' γ' :=
    ⟨(α₀ + β), (α₁ + β), by rwa [← hfh' α₀ hα₀, ← hfh' α₁ hα₁]⟩
  let Q := K.map π.toEmbedding
  let pos : Fin n → ℕ := fun x => if x ∈ K then rankIn Q (π x) else 0
  have hpos : ∀ x, pos x < K.card := by
    intro x
    by_cases hx : x ∈ K
    · have : π x ∈ Q := mem_map_of_mem _ hx
      have h2 := rankIn_lt_card this
      simp only [pos, hx, ite_true]
      rwa [card_map] at h2
    · simp only [pos, hx, ite_false]; exact hKpos
  obtain ⟨j, -, -, hA, hB⟩ := exists_cut_of_monotone hm' hnk' pos K.card hpos
  -- a bad cut satisfies `b < j ≤ b + i`
  have key : ∀ b, Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) → b < j ∧ j ≤ b + i := by
    intro b hs
    by_contra hc
    apply hs
    rcases not_and_or.1 hc with h1 | h1
    · -- `j ≤ b`: everything becomes `false`
      have hfalse : ∀ α, AgreesOff (middleBlock K π b i)
          (setBy β ρ0 K (firstIn K π b)) α → f α = false := by
        intro α hα
        rw [hfh' α (herw b α hα)]
        let z : BitString n := fun x => if x ∈ K then (α + β) x else false
        rw [hloc (α + β) z (fun x hx => by simp [z, hx])]
        apply hA
        intro x hx
        by_cases hxK : x ∈ K
        · simp only [pos, hxK, ite_true] at hx
          have hjb : j ≤ b := by omega
          have hxv : x ∈ firstIn K π b := mem_filter.2 ⟨hxK, lt_of_lt_of_le hx hjb⟩
          have hxm : x ∉ middleBlock K π b i := fun hm2 => (mem_sdiff.1 hm2).2 hxv
          have := hα x hxm
          simp only [setBy, hxv, ite_true] at this
          simp [z, hxK, Pi.add_apply, Bool.add_eq_xor, this]
        · simp [z, hxK]
      intro α α' h1' h2'
      rw [hfalse α h1', hfalse α' h2']
    · -- `b + i < j`: everything becomes `true`
      have hlt : b + i < j := by omega
      have htrue : ∀ α, AgreesOff (middleBlock K π b i)
          (setBy β ρ0 K (firstIn K π b)) α → f α = true := by
        intro α hα
        rw [hfh' α (herw b α hα)]
        let z : BitString n := fun x => if x ∈ K then (α + β) x else true
        rw [hloc (α + β) z (fun x hx => by simp [z, hx])]
        apply hB
        intro x hx
        by_cases hxK : x ∈ K
        · simp only [pos, hxK, ite_true] at hx
          have hxv : x ∉ firstIn K π (b + i) := fun hv => by
            have h5 : rankIn (K.map π.toEmbedding) (π x) < b + i := (mem_filter.1 hv).2
            have h6 : j ≤ rankIn (K.map π.toEmbedding) (π x) + 1 := hx
            omega
          have hxv' : x ∉ firstIn K π b := fun hv => hxv (firstIn_mono K π (by omega) hv)
          have hxm : x ∉ middleBlock K π b i := fun hm2 => hxv (mem_sdiff.1 hm2).1
          have := hα x hxm
          simp only [setBy, hxv', hxK, ite_false, ite_true] at this
          simp [z, hxK, Pi.add_apply, Bool.add_eq_xor, this]
        · simp [z, hxK]
      intro α α' h1' h2'
      rw [htrue α h1', htrue α' h2']
  calc ((range (K.card - i + 1)).filter
        (fun b => Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b))).card
      ≤ (Ico (j - i) j).card := by
        apply card_le_card
        intro b hb
        obtain ⟨h1, h2⟩ := key b (mem_filter.1 hb).2
        exact mem_Ico.2 ⟨by omega, h1⟩
    _ ≤ i := by rw [Nat.card_Ico]; omega

end Kern

/-! ### Permutations with prescribed parts -/

private theorem exists_perm_of_card_fiber_eq {α : Type*} [Fintype α] (srcPart dstPart : α → ℕ)
    (h : ∀ j, (univ.filter (fun x => srcPart x = j)).card =
        (univ.filter (fun x => dstPart x = j)).card) :
    ∃ τ : Equiv.Perm α, ∀ x, dstPart (τ x) = srcPart x := by
  have e : ∀ j, {x // srcPart x = j} ≃ {x // dstPart x = j} := fun j =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h j])
  refine ⟨(Equiv.sigmaFiberEquiv srcPart).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv dstPart)), fun x => ?_⟩
  exact (e (srcPart x) ⟨x, rfl⟩).property

/-- Parts of the source positions: `P` (1), the first `b` of `Q \ P` (0), the rest of `Q \ P`
(2), outside `Q` (3). -/
private def srcPart (Q P : Finset (Fin n)) (b : ℕ) (p : Fin n) : ℕ :=
  if p ∈ P then 1 else if p ∈ Q then (if rankIn (Q \ P) p < b then 0 else 2) else 3

/-- Parts of the target positions: rank in `Q` below `b` (0), in `[b, b + i)` (1), above (2),
outside `Q` (3). -/
private def dstPart (Q : Finset (Fin n)) (b i : ℕ) (q : Fin n) : ℕ :=
  if q ∈ Q then (if rankIn Q q < b then 0 else if rankIn Q q < b + i then 1 else 2) else 3

private theorem card_srcPart_eq {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card) (j : ℕ) :
    (univ.filter (fun p => srcPart Q P b p = j)).card =
        (univ.filter (fun q => dstPart Q b i q = j)).card := by
  obtain ⟨hPQ, hP, hb⟩ := h
  have hQP : (Q \ P).card = Q.card - i := by rw [card_sdiff_of_subset hPQ, hP]
  have a0 : univ.filter (fun p => srcPart Q P b p = 0) = initSeg (Q \ P) b := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg, mem_sdiff]
    simp only [srcPart]
    by_cases h1 : p ∈ P <;> by_cases h2 : p ∈ Q <;> by_cases h3 : rankIn (Q \ P) p < b <;> simp [h1,
        h2, h3]
  have a1 : univ.filter (fun p => srcPart Q P b p = 1) = P := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [srcPart]
    by_cases h1 : p ∈ P <;> by_cases h2 : p ∈ Q <;> by_cases h3 : rankIn (Q \ P) p < b <;> simp [h1,
        h2, h3]
  have a2 : univ.filter (fun p => srcPart Q P b p = 2) = (Q \ P) \ initSeg (Q \ P) b := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg, mem_sdiff]
    simp only [srcPart]
    by_cases h1 : p ∈ P <;> by_cases h2 : p ∈ Q <;> by_cases h3 : rankIn (Q \ P) p < b <;> simp [h1,
        h2, h3]
  have a3 : univ.filter (fun p => srcPart Q P b p = 3) = univ \ Q := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sdiff]
    simp only [srcPart]
    by_cases h1 : p ∈ P
    · have h2 := hPQ h1
      simp [h1, h2]
    · by_cases h2 : p ∈ Q <;> by_cases h3 : rankIn (Q \ P) p < b <;> simp [h1, h2, h3]
  have b0 : univ.filter (fun q => dstPart Q b i q = 0) = initSeg Q b := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg]
    simp only [dstPart]
    by_cases h2 : q ∈ Q <;> by_cases h3 : rankIn Q q < b <;> by_cases h4 : rankIn Q q < b + i <;>
      simp [h2, h3, h4]
  have b1 : univ.filter (fun q => dstPart Q b i q = 1) = initSeg Q (b + i) \ initSeg Q b := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg, mem_sdiff]
    simp only [dstPart]
    by_cases h2 : q ∈ Q <;> by_cases h3 : rankIn Q q < b <;> by_cases h4 : rankIn Q q < b + i <;>
      simp [h2, h3, h4]
  have b2 : univ.filter (fun q => dstPart Q b i q = 2) = Q \ initSeg Q (b + i) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, initSeg, mem_sdiff]
    simp only [dstPart]
    by_cases h2 : q ∈ Q <;> by_cases h3 : rankIn Q q < b <;> by_cases h4 : rankIn Q q < b + i <;>
      simp [h2, h3, h4]
    omega
  have b3 : univ.filter (fun q => dstPart Q b i q = 3) = univ \ Q := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sdiff]
    simp only [dstPart]
    by_cases h2 : q ∈ Q <;> by_cases h3 : rankIn Q q < b <;> by_cases h4 : rankIn Q q < b + i <;>
      simp [h2, h3, h4]
  rcases j with _ | _ | _ | _ | j
  · rw [a0, b0, card_initSeg, card_initSeg, hQP]; omega
  · rw [a1, b1, card_sdiff_of_subset (initSeg_mono Q (by omega)), card_initSeg, card_initSeg,
      hP]; omega
  · rw [a2, b2, card_sdiff_of_subset (initSeg_subset _ _),
      card_sdiff_of_subset (initSeg_subset _ _), card_initSeg, card_initSeg, hQP]
    omega
  · rw [a3, b3]
  · have ea : univ.filter (fun p => srcPart Q P b p = j + 4) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, notMem_empty, iff_false]
      simp only [srcPart]
      split_ifs <;> first | omega | exact not_false
    have eb : univ.filter (fun q => dstPart Q b i q = j + 4) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, notMem_empty, iff_false]
      simp only [dstPart]
      split_ifs <;> first | omega | exact not_false
    rw [ea, eb]

open scoped Classical in
/-- The reordering of positions that moves `P` into the middle block of `Q`. -/
private noncomputable def reorder (Q P : Finset (Fin n)) (b i : ℕ) : Equiv.Perm (Fin n) :=
  if h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card then
    Classical.choose (exists_perm_of_card_fiber_eq (srcPart Q P b) (dstPart Q b i)
        (card_srcPart_eq h))
  else 1

private theorem dstPart_reorder {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card)
    (p : Fin n) : dstPart Q b i (reorder Q P b i p) = srcPart Q P b p := by
  unfold reorder
  rw [dite_eq_left h]
  exact Classical.choose_spec
    (exists_perm_of_card_fiber_eq (srcPart Q P b) (dstPart Q b i)
        (card_srcPart_eq h)) p

private theorem reorder_mem_iff {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card)
    (p : Fin n) : reorder Q P b i p ∈ Q ↔ p ∈ Q := by
  have hs := dstPart_reorder h p
  constructor
  · intro hq
    by_contra hp
    have hpP : p ∉ P := fun h' => hp (h.1 h')
    simp only [srcPart, hpP, hp, ite_false] at hs
    simp only [dstPart, hq, ite_true] at hs
    split_ifs at hs <;> omega
  · intro hp
    by_contra hq
    simp only [dstPart, hq, ite_false] at hs
    simp only [srcPart] at hs
    split_ifs at hs <;> omega

private theorem map_reorder {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card) :
    Q.map (reorder Q P b i).toEmbedding = Q := by
  ext y
  rw [mem_map_equiv]
  have := reorder_mem_iff h ((reorder Q P b i).symm y)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

private theorem map_reorder_symm {Q P : Finset (Fin n)} {b i : ℕ}
    (h : P ⊆ Q ∧ P.card = i ∧ b + i ≤ Q.card) :
    Q.map (reorder Q P b i).symm.toEmbedding = Q := by
  ext y
  rw [mem_map_equiv, Equiv.symm_symm]
  exact reorder_mem_iff h y

section Tausch

variable (f : BitString n → Bool) (β ρ0 : BitString n) (K : Finset (Fin n))

private theorem map_perm_trans (π τ : Equiv.Perm (Fin n)) :
    K.map (π.trans τ).toEmbedding = (K.map π.toEmbedding).map τ.toEmbedding := by
  rw [map_map]; rfl

open scoped Classical in
private theorem sum_bad_eq (i b : ℕ) (hb : b + i ≤ K.card) :
    ∑ U ∈ K.powersetCard i, ∑ π : Equiv.Perm (Fin n),
      (if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0)
    = K.card.choose i * ∑ π : Equiv.Perm (Fin n),
      (if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0) := by
  let F : Finset (Fin n) → Equiv.Perm (Fin n) → ℕ :=
    fun U π => if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0
  let H : Equiv.Perm (Fin n) → ℕ :=
    fun π => if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0
  change ∑ U ∈ K.powersetCard i, ∑ π, F U π = K.card.choose i * ∑ π, H π
  rw [Finset.sum_comm]
  -- for fixed `π`: `U ↦ P = π(U)`
  have s2 : ∀ π : Equiv.Perm (Fin n), ∑ U ∈ K.powersetCard i, F U π
      = ∑ P ∈ (K.map π.toEmbedding).powersetCard i, F (P.map π.symm.toEmbedding) π := by
    intro π
    apply Finset.sum_nbij' (fun U => U.map π.toEmbedding) (fun P => P.map π.symm.toEmbedding)
    · intro U hU
      rw [mem_powersetCard] at hU ⊢
      exact ⟨map_subset_map.2 hU.1, by rw [card_map]; exact hU.2⟩
    · intro P hP
      rw [mem_powersetCard] at hP ⊢
      refine ⟨fun x hx => ?_, by rw [card_map]; exact hP.2⟩
      rw [mem_map_equiv, Equiv.symm_symm] at hx
      have := hP.1 hx
      rw [mem_map_equiv] at this
      simpa using this
    · intro U _
      rw [map_map]; ext x; simp
    · intro P _
      rw [map_map]; ext x; simp
    · intro U _
      rw [map_map]
      congr 1
      ext x; simp
  rw [Finset.sum_congr rfl (fun π _ => s2 π)]
  rw [Finset.sum_comm' (t' := univ.powersetCard i)
    (s' := fun P => univ.filter (fun π : Equiv.Perm (Fin n) => P ⊆ K.map π.toEmbedding))]
  swap
  · intro π P
    simp only [mem_univ, true_and, mem_powersetCard, mem_filter, subset_univ]
  -- for fixed `P`: reorder `π ↦ π.trans τ`
  have s4 : ∀ P ∈ univ.powersetCard i,
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => P ⊆ K.map π.toEmbedding),
        F (P.map π.symm.toEmbedding) π
      = ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => P ⊆ K.map π.toEmbedding), H π := by
    intro P hP
    rw [mem_powersetCard] at hP
    have hcond : ∀ π : Equiv.Perm (Fin n), P ⊆ K.map π.toEmbedding →
        P ⊆ K.map π.toEmbedding ∧ P.card = i ∧ b + i ≤ (K.map π.toEmbedding).card :=
      fun π hπ => ⟨hπ, hP.2, by rw [card_map]; exact hb⟩
    have hQ : ∀ π : Equiv.Perm (Fin n), P ⊆ K.map π.toEmbedding →
        K.map (π.trans (reorder (K.map π.toEmbedding) P b i)).toEmbedding = K.map π.toEmbedding :=
            by
      intro π hπ
      rw [map_perm_trans, map_reorder (hcond π hπ)]
    apply Finset.sum_nbij' (fun π => π.trans (reorder (K.map π.toEmbedding) P b i))
      (fun π' => π'.trans (reorder (K.map π'.toEmbedding) P b i).symm)
    · intro π hπ
      rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hQ π hπ.2]; exact hπ.2
    · intro π' hπ'
      rw [mem_filter] at hπ' ⊢
      refine ⟨mem_univ _, ?_⟩
      have hm : K.map (π'.trans (reorder (K.map π'.toEmbedding) P b i).symm).toEmbedding
          = K.map π'.toEmbedding := by
        rw [map_perm_trans, map_reorder_symm (hcond π' hπ'.2)]
      rw [hm]; exact hπ'.2
    · intro π hπ
      rw [mem_filter] at hπ
      rw [hQ π hπ.2]
      ext x; simp
    · intro π' hπ'
      rw [mem_filter] at hπ'
      have hm : K.map (π'.trans (reorder (K.map π'.toEmbedding) P b i).symm).toEmbedding
          = K.map π'.toEmbedding := by
        rw [map_perm_trans, map_reorder_symm (hcond π' hπ'.2)]
      rw [hm]
      ext x; simp
    · intro π hπ
      rw [mem_filter] at hπ
      have hc := hcond π hπ.2
      set Q := K.map π.toEmbedding with hQdef
      set τ := reorder Q P b i with hτ
      set U := P.map π.symm.toEmbedding with hU
      have hπ' : K.map (π.trans τ).toEmbedding = Q := hQ π hπ.2
      have hxU : ∀ x, x ∈ U ↔ π x ∈ P := by
        intro x; rw [hU, mem_map_equiv, Equiv.symm_symm]
      have hxK : ∀ x, x ∈ K ↔ π x ∈ Q := by
        intro x; rw [hQdef, mem_map_equiv]; simp
      -- characterization through the parts
      have hrk : ∀ x, x ∈ K → (dstPart Q b i (τ (π x)) = 0 ↔ rankIn Q (τ (π x)) < b) ∧
          (dstPart Q b i (τ (π x)) = 1 ↔ ¬ rankIn Q (τ (π x)) < b ∧ rankIn Q (τ (π x)) < b + i) :=
              by
        intro x hx
        have hq : τ (π x) ∈ Q := (reorder_mem_iff hc (π x)).2 ((hxK x).1 hx)
        simp only [dstPart, hq, ite_true]
        by_cases h3 : rankIn Q (τ (π x)) < b
        · simp [h3]
        · by_cases h4 : rankIn Q (τ (π x)) < b + i
          · simp [h3, h4]
          · simp [h3, h4]
      have hmitte : middleBlock K (π.trans τ) b i = U := by
        ext x
        simp only [middleBlock, firstIn, mem_sdiff, mem_filter, hπ', Equiv.trans_apply]
        constructor
        · rintro ⟨⟨hx, h1⟩, h2⟩
          have h2' : ¬ rankIn Q (τ (π x)) < b := fun h3 => h2 ⟨hx, h3⟩
          have := ((hrk x hx).2).2 ⟨h2', h1⟩
          rw [dstPart_reorder hc] at this
          rw [hxU]
          by_cases hn : π x ∈ P
          · exact hn
          · exfalso
            simp only [srcPart, hn, ite_false] at this
            split_ifs at this <;> omega
        · intro hx
          have hxK' : x ∈ K := by rw [hxK]; exact hc.1 ((hxU x).1 hx)
          have h1 : dstPart Q b i (τ (π x)) = 1 := by
            rw [dstPart_reorder hc]; simp [srcPart, (hxU x).1 hx]
          have := ((hrk x hxK').2).1 h1
          exact ⟨⟨hxK', this.2⟩, fun h3 => this.1 h3.2⟩
      have hvorn : firstIn K (π.trans τ) b = firstIn (K \ U) π b := by
        have hmap : (K \ U).map π.toEmbedding = Q \ P := by
          ext y
          simp only [mem_map_equiv, mem_sdiff, hU, Equiv.symm_symm, hQdef, Equiv.apply_symm_apply]
        ext x
        simp only [firstIn, mem_filter, hπ', hmap, Equiv.trans_apply, mem_sdiff]
        constructor
        · rintro ⟨hx, h1⟩
          have := ((hrk x hx).1).2 h1
          rw [dstPart_reorder hc] at this
          have hnP : π x ∉ P := fun h3 => by simp [srcPart, h3] at this
          refine ⟨⟨hx, fun h3 => hnP ((hxU x).1 h3)⟩, ?_⟩
          simp only [srcPart, hnP, ((hxK x).1 hx), ite_false, ite_true] at this
          split_ifs at this with h5; exact h5
        · rintro ⟨⟨hx, hnU⟩, h1⟩
          refine ⟨hx, ((hrk x hx).1).1 ?_⟩
          rw [dstPart_reorder hc]
          have hnP : π x ∉ P := fun h3 => hnU ((hxU x).2 h3)
          simp [srcPart, hnP, (hxK x).1 hx, h1]
      change (if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0) =
        (if Bad f β ρ0 K (middleBlock K (π.trans τ) b i) (firstIn K (π.trans τ) b) then 1 else 0)
      rw [hmitte, hvorn]
  rw [Finset.sum_congr rfl s4]
  rw [Finset.sum_comm' (t' := univ) (s' := fun π : Equiv.Perm (Fin n) =>
    (K.map π.toEmbedding).powersetCard i)]
  swap
  · intro P π
    simp only [mem_univ, true_and, mem_powersetCard, mem_filter, subset_univ, and_true]
    tauto
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [sum_const, card_powersetCard, card_map, smul_eq_mul]

open scoped Classical in
/-- **Core of Lemma 5.2**: over all cuts `b ≤ k - i`, all `U ⊆ K` with `|U| = i` and all orderings,
there are at most `i · C(k, i) · n!` bad cases. -/
theorem sum_bad_le {h : BitString n → Bool} (hm : Monotone h) (hf : ∀ α, f α = h (α + β)) (i : ℕ)
    (hi : i ≤ K.card) :
    ∑ b ∈ range (K.card - i + 1), ∑ U ∈ K.powersetCard i, ∑ π : Equiv.Perm (Fin n),
      (if Bad f β ρ0 K U (firstIn (K \ U) π b) then 1 else 0)
    ≤ i * K.card.choose i * n.factorial := by
  rw [Finset.sum_congr rfl (fun b hb => sum_bad_eq f β ρ0 K i b
    (by rw [mem_range] at hb; omega))]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ π : Equiv.Perm (Fin n), ∑ b ∈ range (K.card - i + 1),
      (if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0) ≤ i := by
    intro π
    rw [← card_filter]
    exact card_bad_cuts_le f β ρ0 K hm hf π i
  calc K.card.choose i * ∑ π : Equiv.Perm (Fin n), ∑ b ∈ range (K.card - i + 1),
        (if Bad f β ρ0 K (middleBlock K π b i) (firstIn K π b) then 1 else 0)
      ≤ K.card.choose i * ∑ _π : Equiv.Perm (Fin n), i :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun π _ => this π))
    _ = i * K.card.choose i * n.factorial := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]; ring

end Tausch


end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
