/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.AnySchemaPlacement
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The deletion channels on word schemata of all index sets are P-channels

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 4.1, p. 535] state, citing
their reference [59], that every SID channel is a P-channel. Module ChannelsAnySchemaDeletion
proves all conditions of Definition 3.3 except `𝒫₁` for the deletion channels `δ(m, l)` on the
instances of all word schemata. This file proves `𝒫₁`, so Theorem 4.1 for `δ(m, l)` on all word
schemata, also left-infinite and bi-infinite ones. The proofs are ours; [59] was not consulted.

Given a factorization `φ` of the input and a deletion `g` from the input onto the output, the
output factorization `φ'` has the index set of `φ`; its factor `φ'(k)` lists the letters of the
output that come from letters of `φ(k)`. Factors of `φ'` may be empty.

The output factorization is built with `AnySchema.withFactors` (module ChannelsAnySchemaPChannel).

* `FullChannel.deletionCut`: the position of the output where the letters coming from the input
  positions from `p` on start.
* `FullChannel.deletionWords`: the words read off the output between consecutive cuts.
* `AnySchema.IsPlacement.of_isDeletionOf`: these words are placed in the output where the cuts
  are.
* `FullChannel.IsDeletionOf.restrict`: a deletion restricts to corresponding sets of positions.

## Main results

* `FullChannel.hasAdmissibleFactorizations_deletion`: `δ(m, l)` satisfies `𝒫₁` on all word
  schemata, for all `m` and `l`.
* `FullChannel.isPChannel_deletion`: Theorem 4.1 for `δ(m, l)` on all word schemata: for
  `m < l`, `δ(m, l)` is a P-channel.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§3–4.
-/

public section

namespace Cslib.Language

variable {α : Type*}

namespace AnySchema

private theorem IsBlock.zero_mem_dom {β : Type*} {φ : AnySchema β} {b : Block}
    (hb : φ.IsBlock b) : 0 ∈ b.dom := by
  rcases b with ⟨s, p⟩ | s | s | c
  · exact ⟨le_rfl, by exact_mod_cast hb.1⟩
  all_goals simp [Block.dom]

end AnySchema

namespace FullChannel

open AnySchema

/-! ### Cutting the positions of a deletion -/

section Cut

variable {E : Set ℤ} {g : ℤ → ℤ}

open Classical in
/-- The first position `i ∈ E` with `p ≤ g i`, or the position after `E` if there is none. For
a deletion `g`, the positions of the output before `deletionCut E g p` are those that come from
positions of the input before `p` (`FullChannel.deletionCut_le_iff`). -/
noncomputable def deletionCut (E : Set ℤ) (g : ℤ → ℤ) (p : ℤ) : ℤ :=
  if ∃ i ∈ E, p ≤ g i then sInf {i | i ∈ E ∧ p ≤ g i} else sSup E + 1

private theorem bddBelow_cut (hg : StrictMonoOn g E) {p : ℤ} (h : ∃ i ∈ E, p ≤ g i) :
    BddBelow {i | i ∈ E ∧ p ≤ g i} := by
  obtain ⟨i₀, hi₀, -⟩ := h
  have hT : {i | i ∈ E ∧ p ≤ g i ∧ i ≤ i₀}.Finite :=
    ((Set.finite_Icc p (g i₀)).subset (by
      rintro _ ⟨i, ⟨hi, hp, hle⟩, rfl⟩
      exact ⟨hp, hg.monotoneOn hi hi₀ hle⟩)).of_finite_image (hg.injOn.mono fun _ hi => hi.1)
  refine BddBelow.mono (fun i ⟨hi, hp⟩ => ?_) (hT.bddBelow.union (bddBelow_Ici (a := i₀)))
  rcases le_total i i₀ with hle | hle
  exacts [Or.inl ⟨hi, hp, hle⟩, Or.inr hle]

private theorem bddAbove_of_not_exists (hg : StrictMonoOn g E) {p : ℤ}
    (h : ¬∃ i ∈ E, p ≤ g i) : BddAbove E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact bddAbove_empty
  push Not at h
  have hT : {i | i ∈ E ∧ i₀ ≤ i}.Finite :=
    ((Set.finite_Ico (g i₀) p).subset (by
      rintro _ ⟨i, ⟨hi, hle⟩, rfl⟩
      exact ⟨hg.monotoneOn hi₀ hi hle, h i hi⟩)).of_finite_image (hg.injOn.mono fun _ hi => hi.1)
  refine BddAbove.mono (fun i hi => ?_) (hT.bddAbove.union (bddAbove_Iic (a := i₀)))
  rcases le_total i₀ i with hle | hle
  exacts [Or.inl ⟨hi, hle⟩, Or.inr hle]

private theorem deletionCut_of_not_exists {p : ℤ} (h : ¬∃ i ∈ E, p ≤ g i) :
    deletionCut E g p = sSup E + 1 := by
  simp only [deletionCut, h, ↓reduceIte]

theorem deletionCut_spec (hg : StrictMonoOn g E) {p : ℤ}
    (h : ∃ i ∈ E, p ≤ g i) : deletionCut E g p ∈ E ∧ p ≤ g (deletionCut E g p) := by
  simp only [deletionCut, h, ↓reduceIte]
  exact Int.csInf_mem (s := {i | i ∈ E ∧ p ≤ g i}) h (bddBelow_cut hg h)

theorem deletionCut_le_iff (hg : StrictMonoOn g E) {p i : ℤ}
    (hi : i ∈ E) : deletionCut E g p ≤ i ↔ p ≤ g i := by
  by_cases h : ∃ i ∈ E, p ≤ g i
  · obtain ⟨h₁, h₂⟩ := deletionCut_spec hg h
    refine ⟨fun hle => h₂.trans (hg.monotoneOn h₁ hi hle), fun hp => ?_⟩
    simp only [deletionCut, h, ↓reduceIte]
    exact csInf_le (bddBelow_cut hg h) ⟨hi, hp⟩
  · have := le_csSup (bddAbove_of_not_exists hg h) hi
    rw [deletionCut_of_not_exists h]
    exact ⟨fun hle => by omega, fun hp => absurd ⟨i, hi, hp⟩ h⟩

theorem deletionCut_mono (hg : StrictMonoOn g E) {p q : ℤ}
    (hpq : p ≤ q) : deletionCut E g p ≤ deletionCut E g q := by
  by_cases hq : ∃ i ∈ E, q ≤ g i
  · obtain ⟨h₁, h₂⟩ := deletionCut_spec hg hq
    exact (deletionCut_le_iff hg h₁).mpr (hpq.trans h₂)
  · rw [deletionCut_of_not_exists hq]
    by_cases hp : ∃ i ∈ E, p ≤ g i
    · have := le_csSup (bddAbove_of_not_exists hg hq) (deletionCut_spec hg hp).1
      omega
    · rw [deletionCut_of_not_exists hp]

theorem mem_of_deletionCut_le (hE : E.OrdConnected) (hg : StrictMonoOn g E) {p q x : ℤ}
    (h₁ : deletionCut E g p ≤ x) (h₂ : x < deletionCut E g q) : x ∈ E := by
  have hpq : p ≤ q := le_of_not_gt fun hqp => by
    have := deletionCut_mono hg hqp.le
    omega
  by_cases hp : ∃ i ∈ E, p ≤ g i
  · have hpE := (deletionCut_spec hg hp).1
    by_cases hq : ∃ i ∈ E, q ≤ g i
    · exact hE.out hpE (deletionCut_spec hg hq).1 ⟨h₁, h₂.le⟩
    · have hs : sSup E ∈ E := Int.csSup_mem ⟨_, hpE⟩ (bddAbove_of_not_exists hg hq)
      rw [deletionCut_of_not_exists hq] at h₂
      exact hE.out hpE hs ⟨h₁, by omega⟩
  · have hq : ¬∃ i ∈ E, q ≤ g i := fun ⟨i, hi, hqi⟩ => hp ⟨i, hi, hpq.trans hqi⟩
    rw [deletionCut_of_not_exists hp] at h₁
    rw [deletionCut_of_not_exists hq] at h₂
    omega

end Cut

/-! ### Deleting from a placement -/

variable [Inhabited α]

/-- The words read off `F'` between the cuts of the words `w k`. -/
noncomputable def deletionWords (E : Set ℤ) (g : ℤ → ℤ) (w : ℤ → List α) (c : ℤ → ℤ)
    (F' : ℤ → Option α) (k : ℤ) : List α :=
  (List.range (deletionCut E g (c k + (w k).length) - deletionCut E g (c k)).toNat).map
    fun t : ℕ => (F' (deletionCut E g (c k) + t)).getD default

theorem deletionCut_add_length {E : Set ℤ} {g : ℤ → ℤ} (hg : StrictMonoOn g E)
    (w : ℤ → List α) (c : ℤ → ℤ) (F' : ℤ → Option α) (k : ℤ) :
    deletionCut E g (c k) + (deletionWords E g w c F' k).length =
      deletionCut E g (c k + (w k).length) := by
  have := deletionCut_mono hg (show c k ≤ c k + (w k).length by omega)
  simp only [deletionWords, List.length_map, List.length_range]
  omega

/-- A position `i` of the output lies in the word cut off for `w k` exactly when `g i` lies in
`w k`. -/
theorem mem_deletionWords_iff {E : Set ℤ} {g : ℤ → ℤ} (hg : StrictMonoOn g E)
    (w : ℤ → List α) (c : ℤ → ℤ) (F' : ℤ → Option α) (k : ℤ) {i : ℤ}
    (hi : i ∈ E) :
    (deletionCut E g (c k) ≤ i ∧ i < deletionCut E g (c k) + (deletionWords E g w c F' k).length)
      ↔ (c k ≤ g i ∧ g i < c k + (w k).length) := by
  rw [deletionCut_add_length hg, deletionCut_le_iff hg hi, ← not_le,
    deletionCut_le_iff hg hi, not_le]

/-- The output of a deletion from a placement of words is a placement of the words cut off at
the cuts of the input words. -/
theorem _root_.Cslib.Language.AnySchema.IsPlacement.of_isDeletionOf {w : ℤ → List α}
    {I : Set ℤ} {c : ℤ → ℤ} {F F' : ℤ → Option α} {D : Set ℤ} {g : ℤ → ℤ}
    (h : IsPlacement w I c F) (hd : IsDeletionOf D g F' F)
    (hE : {i | (F' i).isSome}.OrdConnected) :
    IsPlacement (deletionWords {i | (F' i).isSome} g w c F') I
      (fun k => deletionCut {i | (F' i).isSome} g (c k)) F' where
  ordConnected := h.ordConnected
  succ k hk hk' := by
    rw [h.succ k hk hk', deletionCut_add_length hd.1]
  get k _ t ht := by
    have hmem := mem_of_deletionCut_le hE hd.1 (p := c k) (q := c k + (w k).length)
      (x := deletionCut {i | (F' i).isSome} g (c k) + t) (by omega)
      (by have := deletionCut_add_length hd.1 w c F' k; omega)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hmem
    simp only [deletionWords, List.getElem_map, List.getElem_range, ha, Option.getD_some]
  exists_of_isSome p hp := by
    have hgp : (F (g p)).isSome := (hd.2.1 p hp).1 ▸ hp
    obtain ⟨k, hk, h₁, h₂⟩ := h.exists_of_isSome _ hgp
    exact ⟨k, hk, (mem_deletionWords_iff hd.1 w c F' k hp).mpr ⟨h₁, h₂⟩⟩

omit [Inhabited α] in
open Classical in
/-- Restricting a deletion to corresponding sets of positions. -/
theorem IsDeletionOf.restrict {D : Set ℤ} {g : ℤ → ℤ} {f' f : ℤ → Option α}
    (h : IsDeletionOf D g f' f) (P' P : ℤ → Prop)
    (hP : ∀ i, (f' i).isSome → (P' i ↔ P (g i))) :
    IsDeletionOf D g (fun i => if P' i then f' i else none)
      (fun j => if P j then f j else none) := by
  obtain ⟨hg, h₁, h₂⟩ := h
  have hs : ∀ i, (if P' i then f' i else none).isSome → P' i ∧ (f' i).isSome := fun i hi => by
    by_cases hi' : P' i
    · simp only [hi', ↓reduceIte] at hi
      exact ⟨hi', hi⟩
    · simp [hi'] at hi
  refine ⟨fun i hi j hj hij => hg (hs i hi).2 (hs j hj).2 hij, fun i hi => ?_, fun j hj hjD => ?_⟩
  · obtain ⟨hP', hi'⟩ := hs i hi
    simp only [hP', (hP i hi').mp hP', ↓reduceIte]
    exact h₁ i hi'
  · by_cases hPj : P j
    · simp only [hPj, ↓reduceIte] at hj
      obtain ⟨i, hi, rfl⟩ := h₂ _ hj hjD
      exact ⟨i, by simp only [(hP i hi).mpr hPj, ↓reduceIte]; exact hi, rfl⟩
    · simp [hPj] at hj

omit [Inhabited α] in
/-- A deletion between two placements of words gives a deletion between word schemata that place
the same words. -/
private theorem mem_outputs_deletion_of_isPlacement {m l : ℕ} {u u' : ℤ → List α} {J : Set ℤ}
    {k₀ : ℤ} (hk₀ : k₀ ∈ J) {d d' e e' : ℤ → ℤ} {G G' : ℤ → Option α} {z z' : AnySchema α}
    {t t' : ℤ}
    (h : IsPlacement u J d G) (h' : IsPlacement u' J d' G')
    (hz : IsPlacement u J e (z.toInst t)) (hz' : IsPlacement u' J e' (z'.toInst t'))
    {D : Set ℤ} (hD : IsWindowedInt m l D) {g : ℤ → ℤ} (hd : IsDeletionOf D g G' G) :
    z' ∈ (deletion m l).outputs z := by
  have e₁ : G = fun p => z.toInst 0 (p + -(d k₀ - e k₀ + t)) := funext fun p => by
    rw [h.eq_shift hz hk₀ p, toInst_eq_toInst_zero]
    congr 1
    omega
  have e₂ : G' = fun p => z'.toInst 0 (p + -(d' k₀ - e' k₀ + t')) := funext fun p => by
    rw [h'.eq_shift hz' hk₀ p, toInst_eq_toInst_zero]
    congr 1
    omega
  rw [e₁, e₂] at hd
  have := hd.shift (d' k₀ - e' k₀ + t') (d k₀ - e k₀ + t)
  simp only [add_neg_cancel_right] at this
  exact mem_outputs_deletion.mpr ⟨_, hD.preimage_add _, _, this⟩

/-! ### Condition `𝒫₁` -/

/-- **`δ(m, l)` satisfies `𝒫₁` on all word schemata** [JurgensenKonstantinidis1997, p. 523]:
the output factorization cuts the output where the deletion cuts the input. -/
theorem hasAdmissibleFactorizations_deletion (m l : ℕ) :
    (deletion m l : FullChannel α).HasAdmissibleFactorizations := by
  intro y y' hy Y _ φ hφY hφ hφy
  obtain ⟨D, hD, g, hd⟩ := mem_outputs_deletion.mp hy
  obtain ⟨c₀, t, hc₀⟩ := exists_isPlacement_flatten φ
  obtain ⟨j, hj⟩ := hφy.atTime
  rw [show φ.flatten.toInst t = y.toInst (t - j) from congrArg Subtype.val (hj t)] at hc₀
  have hc := hc₀.shift (t - j - 0)
  rw [toInst_shift] at hc
  have hE : {i | (y'.toInst 0 i).isSome}.OrdConnected := by
    simpa only [isSome_toInst] using ordConnected_inDom y' 0
  have hc' := hc.of_isDeletionOf hd hE
  set w' := deletionWords {i | (y'.toInst 0 i).isSome} g φ.get (fun k => c₀ k - (t - j - 0))
    (y'.toInst 0)
  set φ' := φ.withFactors w'
  have hI : ∀ i, φ.InDom 0 i ↔ φ'.InDom 0 i := fun i => (inDom_withFactors φ w' i).symm
  have hIset : {k | φ'.InDom 0 k} = {k | φ.InDom 0 k} := Set.ext fun i => (hI i).symm
  have hget : ∀ k, φ.InDom 0 k → φ'.get k = w' k := fun k hk => get_withFactors φ w' hk
  have hc'' : IsPlacement φ'.get {k | φ'.InDom 0 k} _ (y'.toInst 0) :=
    hIset ▸ hc'.congr fun k hk => (hget k hk).symm
  have hblock : ∀ b, φ.IsBlock b →
      (φ'.segment b).flatten ∈ (deletion m l).outputs (φ.segment b).flatten := by
    intro b hb
    obtain ⟨e, s, he⟩ := exists_isPlacement_flatten (φ.segment b)
    obtain ⟨e', s', he'⟩ := exists_isPlacement_flatten (φ'.segment b)
    rw [show {k | (φ.segment b).InDom 0 k} = b.dom from
      Set.ext fun _ => inDom_segment _ _ _] at he
    rw [show {k | (φ'.segment b).InDom 0 k} = b.dom from
      Set.ext fun _ => inDom_segment _ _ _] at he'
    refine mem_outputs_deletion_of_isPlacement hb.zero_mem_dom (hc.segment hb)
      (hc''.segment (hb.congr hI)) he he' hD (hd.restrict _ _ fun i hi => ?_)
    refine exists_congr fun k => and_congr_right fun hk => ?_
    beta_reduce
    rw [hget _ (hb.inDom hk)]
    exact mem_deletionWords_iff hd.1 φ.get (fun k => c₀ k - (t - j - 0)) (y'.toInst 0)
      (b.start + k) hi
  obtain ⟨k₀, hk₀⟩ := exists_inDom_of_ne_nil hφ
  obtain ⟨e, s, he⟩ := exists_isPlacement_flatten φ'
  have hk₀' : k₀ ∈ {k | φ'.InDom 0 k} := (hI k₀).mp hk₀
  have hequiv : φ'.flatten.toInst (s + (deletionCut {i | (y'.toInst 0 i).isSome} g
      (c₀ k₀ - (t - j - 0)) - e k₀)) = y'.toInst 0 := funext fun p => by
    rw [hc''.eq_shift he hk₀' p, toInst_eq_toInst_zero, toInst_eq_toInst_zero φ'.flatten s]
    congr 1
    omega
  refine ⟨φ', forall_withFactors φ w' fun k hk => ?_, equiv_of_toInst_eq hequiv,
    (isTimeInvariant_deletion m l).isAdmissible_iff.mpr ⟨hI, fun _ b hb => hblock b hb⟩⟩
  have := hblock (.fin k 1) ⟨one_pos, fun k' hk' => by
    rwa [show k + (k' : ℤ) = k by omega]⟩
  rw [flatten_segment_fin_one, flatten_segment_fin_one, hget k hk] at this
  exact Set.mem_iUnion₂.mpr ⟨φ.get k, hφY.get_mem hk, this⟩

/-- **Theorem 4.1 for `δ(m, l)` on all word schemata** [JurgensenKonstantinidis1997, p. 535]:
for `m < l`, the deletion channel `δ(m, l)` is a P-channel. -/
theorem isPChannel_deletion {m l : ℕ} (hml : m < l) :
    (deletion m l : FullChannel α).IsPChannel :=
  isPChannel_deletion_iff.mpr ⟨hml, hasAdmissibleFactorizations_deletion m l⟩

end FullChannel

end Cslib.Language
