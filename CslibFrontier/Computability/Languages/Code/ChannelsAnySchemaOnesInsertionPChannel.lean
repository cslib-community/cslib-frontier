/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaOnesInsertion
public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaDeletionPChannel
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# The channel `insertOnesEvenTail` is a P-channel

Module ChannelsAnySchemaOnesInsertion defines the channel `FullChannel.insertOnesEvenTail` over
`Bool`, which inserts `1`s and whose late outputs depend on the trailing `1`s, and proves all
conditions of Definition 3.3 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997,
p. 524] except `𝒫₁`. This file proves `𝒫₁` (p. 523), on all word schemata, so the channel is a
P-channel in the sense of Definition 3.3. The proofs are original.

Given a factorization `φ` of the input and the insertion `g` of the positions of the input into
those of the output, the output factorization has the index set of `φ` and cuts the output just
after the image of the last letter of each factor: the `1`s inserted between two factors belong
to the later factor, those before the first letter to the first factor and those after the last
letter to the last factor. Every factor of the output but the last thus ends with the image of a
letter, so a block of factors that does not contain the last factor ends with `0` exactly when
the corresponding block of input factors does, with no trailing `1`s; a block containing the
last factor has the trailing `1`s of the whole output. This makes the factorization admissible
at all times at which the whole output is received.

* `FullChannel.insertionCut`, `FullChannel.insertionEnd`: where the letters of the output that
  belong to the input positions from `p` on start, and where those before `q` end.
* `FullChannel.insertionWords`: the words read off the output between these cuts.
* `AnySchema.IsPlacement.of_insertion`: these words are placed in the output where the cuts are.

## Main results

* `FullChannel.hasAdmissibleFactorizations_insertOnesEvenTail`: the channel satisfies `𝒫₁`.
* `FullChannel.isPChannel_insertOnesEvenTail`: it is a P-channel (Definition 3.3).

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §3.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

private theorem AnySchema.IsBlock.zero_mem_dom {β : Type*} {φ : AnySchema β} {b : AnySchema.Block}
    (hb : φ.IsBlock b) : 0 ∈ b.dom := by
  rcases b with ⟨s, p⟩ | s | s | c
  · exact ⟨le_rfl, by exact_mod_cast hb.1⟩
  all_goals simp [AnySchema.Block.dom]

namespace FullChannel

open AnySchema

/-! ### Cutting the output of an insertion -/

section Cut

variable (E E' : Set ℤ) (g : ℤ → ℤ)

open Classical in
/-- For an insertion `g` of the positions `E` into the positions `E'`, the position of `E'`
where the letters belonging to the positions of `E` from `p` on start: just after the image of
`p - 1`, or at the first position of `E'` when `p - 1 ∉ E`. -/
noncomputable def insertionCut (p : ℤ) : ℤ :=
  if p - 1 ∈ E then g (p - 1) + 1 else sInf E'

open Classical in
/-- The position after the letters belonging to the positions of `E` before `q`:
`insertionCut q`, or the position after `E'` when `q ∉ E`. -/
noncomputable def insertionEnd (q : ℤ) : ℤ :=
  if q ∈ E then insertionCut E E' g q else sSup E' + 1

variable {E E' g}

private theorem le_of_pred_notMem (hE : E.OrdConnected) {p : ℤ} (hp : p ∈ E) (h : p - 1 ∉ E)
    {i : ℤ} (hi : i ∈ E) : p ≤ i := by
  by_contra hlt
  exact h (hE.out hi hp ⟨by omega, by omega⟩)

private theorem lt_of_notMem (hE : E.OrdConnected) {q : ℤ} (hq : q - 1 ∈ E) (h : q ∉ E)
    {i : ℤ} (hi : i ∈ E) : i < q := by
  by_contra hle
  exact h (hE.out hq hi ⟨by omega, by omega⟩)

theorem insertionCut_le_iff (hE : E.OrdConnected) (hg : StrictMonoOn g E)
    (hgE : ∀ i ∈ E, g i ∈ E') (hB : BddBelow E → BddBelow E') {p i : ℤ} (hp : p ∈ E)
    (hi : i ∈ E) : insertionCut E E' g p ≤ g i ↔ p ≤ i := by
  unfold insertionCut
  split_ifs with h
  · rw [Int.add_one_le_iff, hg.lt_iff_lt h hi]
    constructor <;> intro <;> omega
  · exact ⟨fun _ => le_of_pred_notMem hE hp h hi, fun _ =>
      csInf_le (hB ⟨p, fun _ hj => le_of_pred_notMem hE hp h hj⟩) (hgE i hi)⟩

theorem lt_insertionEnd_iff (hE : E.OrdConnected) (hg : StrictMonoOn g E)
    (hgE : ∀ i ∈ E, g i ∈ E') (hA : BddAbove E → BddAbove E') {q i : ℤ} (hq : q - 1 ∈ E)
    (hi : i ∈ E) : g i < insertionEnd E E' g q ↔ i < q := by
  unfold insertionEnd insertionCut
  split_ifs with h₁
  · rw [Int.lt_add_one_iff, hg.le_iff_le hi hq]
    constructor <;> intro <;> omega
  · exact ⟨fun _ => lt_of_notMem hE hq h₁ hi, fun _ => Int.lt_add_one_iff.mpr
      (le_csSup (hA ⟨q, fun _ hj => (lt_of_notMem hE hq h₁ hj).le⟩) (hgE i hi))⟩

end Cut

/-! ### Placing the output of an insertion -/

variable [Inhabited α]

/-- The words read off `F'` between the cuts of the words `w k`. -/
noncomputable def insertionWords (E E' : Set ℤ) (g : ℤ → ℤ) (w : ℤ → List α) (c : ℤ → ℤ)
    (F' : ℤ → Option α) (k : ℤ) : List α :=
  (List.range (insertionEnd E E' g (c k + (w k).length) - insertionCut E E' g (c k)).toNat).map
    fun t : ℕ => (F' (insertionCut E E' g (c k) + t)).getD default

section Placement

variable {w : ℤ → List α} {I : Set ℤ} {c : ℤ → ℤ} {F F' : ℤ → Option α} {D : Set ℤ}
  {g : ℤ → ℤ}

omit [Inhabited α] in
private theorem isSome_of_isPlacement (h : AnySchema.IsPlacement w I c F) {k : ℤ} (hk : k ∈ I)
    {t : ℕ} (ht : t < (w k).length) : (F (c k + t)).isSome := by
  rw [h.get k hk t ht]
  rfl

omit [Inhabited α] in
private theorem first_mem (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ [])
    {k : ℤ} (hk : k ∈ I) : (F (c k)).isSome := by
  simpa using isSome_of_isPlacement h hk (List.length_pos_iff.mpr (hw k hk))

omit [Inhabited α] in
private theorem last_mem (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ [])
    {k : ℤ} (hk : k ∈ I) : (F (c k + (w k).length - 1)).isSome := by
  have hlen := List.length_pos_iff.mpr (hw k hk)
  have := isSome_of_isPlacement h hk (t := (w k).length - 1) (by omega)
  rwa [show c k + (((w k).length - 1 : ℕ) : ℤ) = c k + (w k).length - 1 by omega] at this

omit [Inhabited α] in
private theorem mapsTo_of_isDeletionOf (hd : IsDeletionOf D g F F') :
    ∀ i ∈ {i | (F i).isSome}, g i ∈ {j | (F' j).isSome} := fun i hi => by
  have := (hd.2.1 i hi).1
  simp only [Set.mem_ofPred_eq] at hi ⊢
  rwa [← this]

theorem insertionCut_add_length (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ [])
    (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome})
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome}) {k : ℤ} (hk : k ∈ I) :
    insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k) +
        (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F' k).length =
      insertionEnd {i | (F i).isSome} {j | (F' j).isSome} g (c k + (w k).length) := by
  have hlen := List.length_pos_iff.mpr (hw k hk)
  have h₁ := (insertionCut_le_iff hE hd.1 (mapsTo_of_isDeletionOf hd) hB (first_mem h hw hk)
    (first_mem h hw hk)).mpr le_rfl
  have h₂ := (lt_insertionEnd_iff hE hd.1 (mapsTo_of_isDeletionOf hd) hA (last_mem h hw hk)
    (first_mem h hw hk)).mpr (by omega)
  simp only [insertionWords, List.length_map, List.length_range]
  omega

/-- A position `i` of the input lies in the word `w k` exactly when `g i` lies in the word cut
off for `w k`. -/
theorem mem_insertionWords_iff (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ [])
    (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome})
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome}) {k : ℤ} (hk : k ∈ I)
    {i : ℤ} (hi : (F i).isSome) :
    (insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k) ≤ g i ∧
      g i < insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k) +
        (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F' k).length) ↔
      (c k ≤ i ∧ i < c k + (w k).length) := by
  rw [insertionCut_add_length h hw hd hE hA hB hk,
    insertionCut_le_iff hE hd.1 (mapsTo_of_isDeletionOf hd) hB (first_mem h hw hk) hi,
    lt_insertionEnd_iff hE hd.1 (mapsTo_of_isDeletionOf hd) hA (last_mem h hw hk) hi]

omit [Inhabited α] in
private theorem insertionCut_mem (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ [])
    (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hE' : {j | (F' j).isSome}.OrdConnected)
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome}) {k : ℤ} (hk : k ∈ I) :
    insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k) ∈ {j | (F' j).isSome} := by
  have hgE := mapsTo_of_isDeletionOf hd
  have h₀ := first_mem h hw hk
  unfold insertionCut
  split_ifs with h'
  · exact hE'.out (hgE _ h') (hgE _ h₀) ⟨by omega, hd.1 h' h₀ (by omega)⟩
  · exact Int.csInf_mem ⟨_, hgE _ h₀⟩ (hB ⟨c k, fun _ hj => le_of_pred_notMem hE h₀ h' hj⟩)

omit [Inhabited α] in
private theorem insertionEnd_sub_one_mem (h : AnySchema.IsPlacement w I c F)
    (hw : ∀ k ∈ I, w k ≠ []) (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome}) {k : ℤ} (hk : k ∈ I) :
    insertionEnd {i | (F i).isSome} {j | (F' j).isSome} g (c k + (w k).length) - 1 ∈
      {j | (F' j).isSome} := by
  have hgE := mapsTo_of_isDeletionOf hd
  have h₁ := last_mem h hw hk
  unfold insertionEnd insertionCut
  split_ifs with h₂ h₃
  · simpa using hgE _ h₃
  · exact absurd h₁ h₃
  · simpa using Int.csSup_mem ⟨_, hgE _ h₁⟩
      (hA ⟨_, fun _ hj => (lt_of_notMem hE h₁ h₂ hj).le⟩)

/-- The output of an insertion into a placement of nonempty words is a placement of the words cut
off at the cuts `insertionCut`. -/
theorem _root_.Cslib.Language.AnySchema.IsPlacement.of_insertion
    (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ []) (hd : IsDeletionOf D g F F')
    (hE : {i | (F i).isSome}.OrdConnected) (hE' : {j | (F' j).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome})
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome})
    (hne : (∀ i, F i = none) → ∀ j, F' j = none) :
    AnySchema.IsPlacement (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F') I
      (fun k => insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k)) F' where
  ordConnected := h.ordConnected
  succ k hk hk' := by
    rw [insertionCut_add_length h hw hd hE hA hB hk, h.succ k hk hk']
    have hm : c k + (w k).length ∈ {i | (F i).isSome} := by
      rw [← h.succ k hk hk']
      exact first_mem h hw hk'
    simp only [insertionEnd, hm, ite_true]
  get k hk t ht := by
    have hlen := insertionCut_add_length (F' := F') h hw hd hE hA hB hk
    have hmem : (F' (insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k) + t)).isSome :=
      hE'.out (insertionCut_mem h hw hd hE hE' hB hk) (insertionEnd_sub_one_mem h hw hd hE hA hk)
        ⟨by omega, by omega⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hmem
    simp only [insertionWords, List.getElem_map, List.getElem_range, ha, Option.getD_some]
  exists_of_isSome j hj := by
    have hgE := mapsTo_of_isDeletionOf hd
    by_cases hex : ∃ i ∈ {i | (F i).isSome}, j ≤ g i
    · obtain ⟨hi₀, hji⟩ := deletionCut_spec hE hd.1 hex
      obtain ⟨k, hk, hk₁, hk₂⟩ := h.exists_of_isSome _ hi₀
      refine ⟨k, hk, ?_, ?_⟩
      · unfold insertionCut
        split_ifs with h'
        · have : ¬j ≤ g (c k - 1) := fun hle => by
            have := (deletionCut_le_iff hE hd.1 h').mpr hle
            omega
          omega
        · exact csInf_le (hB ⟨c k, fun _ hj' => le_of_pred_notMem hE (first_mem h hw hk) h' hj'⟩)
            hj
      · rw [insertionCut_add_length h hw hd hE hA hB hk]
        exact lt_of_le_of_lt hji
          ((lt_insertionEnd_iff hE hd.1 hgE hA (last_mem h hw hk) hi₀).mpr hk₂)
    · push Not at hex
      have hbdd : BddAbove {i | (F i).isSome} := ⟨deletionCut {i | (F i).isSome} g j,
        fun i hi => by
          by_contra hlt
          exact absurd ((deletionCut_le_iff hE hd.1 hi).mp (by omega)) (not_le.mpr (hex i hi))⟩
      have hne' : {i | (F i).isSome}.Nonempty := by
        by_contra hemp
        have := hne (fun i => Option.not_isSome_iff_eq_none.mp fun hi => hemp ⟨i, hi⟩) j
        simp [this] at hj
      have hi₁ := Int.csSup_mem hne' hbdd
      obtain ⟨k, hk, hk₁, hk₂⟩ := h.exists_of_isSome _ hi₁
      refine ⟨k, hk, ?_, ?_⟩
      · have := (insertionCut_le_iff hE hd.1 hgE hB (first_mem h hw hk) (first_mem h hw hk)).mpr
          le_rfl
        have := hd.1.monotoneOn (first_mem h hw hk) hi₁ hk₁
        have := hex _ hi₁
        omega
      · rw [insertionCut_add_length h hw hd hE hA hB hk]
        have hq : c k + (w k).length ∉ {i | (F i).isSome} := fun hq => by
          have := le_csSup hbdd hq
          omega
        simp only [insertionEnd, hq, ite_false]
        exact Int.lt_add_one_iff.mpr (le_csSup (hA hbdd) hj)

omit [Inhabited α] in
private theorem restrictTo_congr {w₁ w₂ : ℤ → List α} {J : Set ℤ} {c : ℤ → ℤ}
    {G : ℤ → Option α} (hw : ∀ k ∈ J, w₁ k = w₂ k) :
    AnySchema.IsPlacement.restrictTo w₁ J c G = AnySchema.IsPlacement.restrictTo w₂ J c G := by
  funext p
  unfold AnySchema.IsPlacement.restrictTo
  congr 1
  exact propext (exists_congr fun k => and_congr_right fun hk => by rw [hw k hk])

end Placement

/-! ### The ends of blocks -/

section Tail

variable {w : ℤ → List Bool} {I : Set ℤ} {c : ℤ → ℤ} {F F' : ℤ → Option Bool} {D : Set ℤ}
  {g : ℤ → ℤ}

omit [Inhabited α] in
private theorem add_length_le (h : AnySchema.IsPlacement w I c F) {j k : ℤ} (hj : j ∈ I)
    (hk : k ∈ I) (hjk : j ≤ k) : c j + (w j).length ≤ c k + (w k).length := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  have hj' : j + 1 ∈ I := h.ordConnected.out hj hk ⟨by omega, by omega⟩
  rw [← h.succ j hj hj']
  have := h.cut_mono hj' hk (by omega)
  omega

omit [Inhabited α] in
/-- If a block of input words ends with `0` at a position that is not the last of the input,
then the block of output words ends with its image. -/
private theorem tailTimeOk_restrictTo_of_lt (h : AnySchema.IsPlacement w I c F)
    (hw : ∀ k ∈ I, w k ≠ []) (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome})
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome}) {J : Set ℤ}
    (hJ : J.OrdConnected) (hJI : J ⊆ I) {k p : ℤ} (hkJ : k ∈ J) (hk₁ : c k ≤ p)
    (hk₂ : p < c k + (w k).length) (hpF : F p = some false) (hp1 : (F (p + 1)).isSome)
    (hlast : ∀ q, p < q → AnySchema.IsPlacement.restrictTo w J c F q = none) :
    EndsWithZeroOnes (AnySchema.IsPlacement.restrictTo
      (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F') J
      (fun k => insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k)) F') 0 := by
  have hk := hJI hkJ
  have hpE : (F p).isSome := by rw [hpF]; rfl
  have hgE := mapsTo_of_isDeletionOf hd
  have hnot : ¬∃ k' ∈ J, c k' ≤ p + 1 ∧ p + 1 < c k' + (w k').length := fun hex => by
    have := hlast (p + 1) (by omega)
    simp only [AnySchema.IsPlacement.restrictTo, ite_eq_left_of_eq_true _ _ (eq_true hex)] at this
    simp [this] at hp1
  have hq : c k + (w k).length = p + 1 := by
    by_contra hne
    exact hnot ⟨k, hkJ, by omega, by omega⟩
  refine endsWithZeroOnes_zero.mpr ⟨g p, ?_, fun r hr => ?_⟩
  · simp only [AnySchema.IsPlacement.restrictTo]
    rw [ite_eq_left_of_eq_true _ _ (eq_true
      ⟨k, hkJ, (mem_insertionWords_iff h hw hd hE hA hB hk hpE).mpr ⟨hk₁, hk₂⟩⟩),
      ← (hd.2.1 p hpE).1, hpF]
  simp only [AnySchema.IsPlacement.restrictTo]
  refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
  rintro ⟨j, hjJ, hj₁, hj₂⟩
  have hj := hJI hjJ
  have hjk : j ≤ k := by
    by_contra hlt
    have hk1 : k + 1 ∈ J := hJ.out hkJ hjJ ⟨by omega, by omega⟩
    have := h.succ k hk (hJI hk1)
    have := List.length_pos_iff.mpr (hw _ (hJI hk1))
    exact hnot ⟨k + 1, hk1, by omega, by omega⟩
  rw [insertionCut_add_length h hw hd hE hA hB hj] at hj₂
  have hle := add_length_le h hj hk hjk
  have hl := last_mem h hw hj
  have hmem : c j + (w j).length ∈ {i | (F i).isSome} :=
    hE.out hl (show p + 1 ∈ {i | (F i).isSome} from hp1) ⟨by omega, by omega⟩
  simp only [insertionEnd, hmem, ite_true, insertionCut, show c j + (w j).length - 1 ∈
    {i | (F i).isSome} from hl] at hj₂
  have := hd.1.monotoneOn hl hpE (show c j + (w j).length - 1 ≤ p by omega)
  omega

omit [Inhabited α] in
/-- If a block of input words ends with `0` at the last position of the input, then the block of
output words has the trailing `1`s of the whole output. -/
private theorem tailTimeOk_restrictTo_of_last (h : AnySchema.IsPlacement w I c F)
    (hw : ∀ k ∈ I, w k ≠ []) (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome})
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome}) {J : Set ℤ}
    (hJI : J ⊆ I) {k p : ℤ} (hkJ : k ∈ J) (hk₁ : c k ≤ p) (hk₂ : p < c k + (w k).length)
    (hpF : F p = some false) (hp1 : ¬(F (p + 1)).isSome) {k₀ : ℕ}
    (hk₀ : EndsWithZeroOnes F' k₀) :
    EndsWithZeroOnes (AnySchema.IsPlacement.restrictTo
      (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F') J
      (fun k => insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k)) F') k₀ := by
  have hk := hJI hkJ
  have hpE : (F p).isSome := by rw [hpF]; rfl
  have hgp : F' (g p) = some false := by rw [← (hd.2.1 p hpE).1, hpF]
  have hmax : ∀ q ∈ {i | (F i).isSome}, q ≤ p := fun q hq => by
    by_contra hlt
    exact hp1 (hE.out hpE hq ⟨by omega, by omega⟩)
  have hagree : ∀ r, insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k) ≤ r →
      AnySchema.IsPlacement.restrictTo
        (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F') J
        (fun k => insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k)) F' r = F' r := by
    intro r hr
    simp only [AnySchema.IsPlacement.restrictTo]
    by_cases hr' : (F' r).isSome
    · refine ite_eq_left_of_eq_true _ _ (eq_true ⟨k, hkJ, hr, ?_⟩)
      rw [insertionCut_add_length h hw hd hE hA hB hk]
      have hq : c k + (w k).length = p + 1 := by
        have := hmax _ (last_mem h hw hk)
        omega
      simp only [insertionEnd, hq, show p + 1 ∉ {i | (F i).isSome} from hp1, ite_false]
      exact Int.lt_add_one_iff.mpr (le_csSup (hA ⟨p, hmax⟩) hr')
    · rw [Option.not_isSome_iff_eq_none.mp hr']
      split_ifs <;> rfl
  obtain ⟨q₀, h₀, h₁, h₂⟩ := hk₀
  have hq₀ : g p ≤ q₀ := by
    by_contra hlt
    by_cases hle : g p ≤ q₀ + k₀
    · have := h₁ (g p - q₀ - 1).toNat (by omega)
      rw [show q₀ + 1 + ((g p - q₀ - 1).toNat : ℤ) = g p by omega, hgp] at this
      simp at this
    · rw [h₂ (g p) (by omega)] at hgp
      simp at hgp
  have hcut := (insertionCut_le_iff hE hd.1 (mapsTo_of_isDeletionOf hd) hB
    (first_mem h hw hk) hpE).mpr hk₁
  exact ⟨q₀, by rw [hagree _ (by omega)]; exact h₀,
    fun t ht => by rw [hagree _ (by omega)]; exact h₁ t ht,
    fun r hr => by rw [hagree _ (by omega)]; exact h₂ r hr⟩

omit [Inhabited α] in
/-- The timing condition passes to every block of words: the output factorization cuts just
after the images of the last letters of the input words. -/
theorem tailTimeOk_restrictTo (h : AnySchema.IsPlacement w I c F) (hw : ∀ k ∈ I, w k ≠ [])
    (hd : IsDeletionOf D g F F') (hE : {i | (F i).isSome}.OrdConnected)
    (hA : BddAbove {i | (F i).isSome} → BddAbove {j | (F' j).isSome})
    (hB : BddBelow {i | (F i).isSome} → BddBelow {j | (F' j).isSome}) {J : Set ℤ}
    (hJ : J.OrdConnected) (hJI : J ⊆ I) {d : ℤ} (hT : TailTimeOk F F' d) :
    TailTimeOk (AnySchema.IsPlacement.restrictTo w J c F)
      (AnySchema.IsPlacement.restrictTo
        (insertionWords {i | (F i).isSome} {j | (F' j).isSome} g w c F') J
        (fun k => insertionCut {i | (F i).isSome} {j | (F' j).isSome} g (c k)) F') d := by
  rcases hT with hd0 | hT
  · exact .inl hd0
  refine .inr fun p ⟨hp, hlast⟩ => ?_
  have hp' := hp
  simp only [AnySchema.IsPlacement.restrictTo] at hp'
  split_ifs at hp' with hpk
  obtain ⟨k, hkJ, hk₁, hk₂⟩ := hpk
  by_cases hp1 : (F (p + 1)).isSome
  · exact ⟨0, tailTimeOk_restrictTo_of_lt h hw hd hE hA hB hJ hJI hkJ hk₁ hk₂ hp' hp1 hlast,
      .inl rfl⟩
  · have hpE : (F p).isSome := by rw [hp']; rfl
    have hmax : ∀ q, p < q → F q = none := fun q hq => Option.not_isSome_iff_eq_none.mp
      fun hq' => hp1 (hE.out hpE hq' ⟨by omega, by omega⟩)
    obtain ⟨k₀, hk₀, hc⟩ := hT p ⟨hp', hmax⟩
    exact ⟨k₀, tailTimeOk_restrictTo_of_last h hw hd hE hA hB hJI hkJ hk₁ hk₂ hp' hp1 hk₀, hc⟩

end Tail

/-! ### Condition `𝒫₁` -/

omit [Inhabited α] in
private theorem shift_eq_toInst {u : ℤ → List α} {J : Set ℤ} {c₁ c₂ : ℤ → ℤ}
    {G : ℤ → Option α} {z : AnySchema α} {t k₀ : ℤ} (hk₀ : k₀ ∈ J)
    (h₁ : AnySchema.IsPlacement u J c₁ G) (h₂ : AnySchema.IsPlacement u J c₂ (z.toInst t)) :
    (fun i => G (i + (c₁ k₀ - c₂ k₀ + t))) = z.toInst 0 :=
  funext fun i => by
    rw [h₁.eq_shift h₂ hk₀, toInst_eq_toInst_zero]
    congr 1
    omega

/-- Blocks of the output factorization are received at all times at which the whole output is
received. -/
private theorem insertOnesEvenTail_segment {y y' : AnySchema Bool}
    {φ φ' : AnySchema (List Bool)} {c : ℤ → ℤ} {D : Set ℤ} {g : ℤ → ℤ}
    (hc : AnySchema.IsPlacement φ.get {k | φ.InDom 0 k} c (y.toInst 0))
    (hw : ∀ k ∈ {k | φ.InDom 0 k}, φ.get k ≠ []) (hd : IsDeletionOf D g (y.toInst 0) (y'.toInst 0))
    (hD : D.Finite) (hDo : ∀ j ∈ D, y'.toInst 0 j ≠ some false)
    (hE : {i | (y.toInst 0 i).isSome}.OrdConnected)
    (hA : BddAbove {i | (y.toInst 0 i).isSome} → BddAbove {j | (y'.toInst 0 j).isSome})
    (hB : BddBelow {i | (y.toInst 0 i).isSome} → BddBelow {j | (y'.toInst 0 j).isSome})
    (hc' : AnySchema.IsPlacement φ'.get {k | φ'.InDom 0 k}
      (fun k => insertionCut {i | (y.toInst 0 i).isSome} {j | (y'.toInst 0 j).isSome} g (c k))
      (y'.toInst 0)) (hI : ∀ i, φ.InDom 0 i ↔ φ'.InDom 0 i)
    (hget : ∀ k, φ.InDom 0 k → φ'.get k = insertionWords {i | (y.toInst 0 i).isSome}
      {j | (y'.toInst 0 j).isSome} g φ.get c (y'.toInst 0) k)
    {b : Block} (hb : φ.IsBlock b) {n n' : ℤ}
    (hT : TailTimeOk (y.toInst 0) (y'.toInst 0) (n' - n)) :
    insertOnesEvenTail ((φ'.segment b).flatten.atTime n') ((φ.segment b).flatten.atTime n) := by
  obtain ⟨e, s, he⟩ := exists_isPlacement_flatten (φ.segment b)
  obtain ⟨e', s', he'⟩ := exists_isPlacement_flatten (φ'.segment b)
  rw [show {k | (φ.segment b).InDom 0 k} = b.dom from
    Set.ext fun _ => inDom_segment _ _ _] at he
  rw [show {k | (φ'.segment b).InDom 0 k} = b.dom from
    Set.ext fun _ => inDom_segment _ _ _] at he'
  have hR := hc.segment hb
  have hR' := hc'.segment (hb.congr hI)
  have hdR := hd.restrict
    (fun i => ∃ k ∈ b.dom, c (b.start + k) ≤ i ∧ i < c (b.start + k) + (φ.get (b.start + k)).length)
    (fun j => ∃ k ∈ b.dom, insertionCut {i | (y.toInst 0 i).isSome}
      {j | (y'.toInst 0 j).isSome} g (c (b.start + k)) ≤ j ∧ j < insertionCut
      {i | (y.toInst 0 i).isSome} {j | (y'.toInst 0 j).isSome} g (c (b.start + k)) +
        (φ'.get (b.start + k)).length)
    fun i hi => exists_congr fun k => and_congr_right fun hk => by
      rw [hget _ (hb.inDom hk)]
      exact (mem_insertionWords_iff hc hw hd hE hA hB (hb.inDom hk) hi).symm
  have hins : InsertsOnes _ _ := ⟨D, hD, fun j hj => by
    split_ifs
    exacts [hDo j hj, by simp], g, hdR⟩
  have hT' := tailTimeOk_restrictTo (hc.reindex b.start) (fun k hk => hw _ hk) hd hE hA hB
    b.ordConnected_dom (fun k hk => hb.inDom hk) hT
  rw [restrictTo_congr (w₂ := fun k => φ'.get (b.start + k))
    (w₁ := insertionWords {i | (y.toInst 0 i).isSome} {j | (y'.toInst 0 j).isSome} g
      (fun j => φ.get (b.start + j)) (fun j => c (b.start + j)) (y'.toInst 0))
    fun k hk => (hget _ (hb.inDom hk)).symm] at hT'
  have e₁ := shift_eq_toInst hb.zero_mem_dom hR he
  have e₂ := shift_eq_toInst hb.zero_mem_dom hR' he'
  rw [insertOnesEvenTail_atTime_iff, ← e₁, ← e₂]
  refine ⟨hins.shift _ _, fun hnil => ?_, tailTimeOk_shift.mpr hT'⟩
  have hlen : 0 < ((φ.segment b).get 0).length := by
    rw [get_segment φ hb.zero_mem_dom]
    exact List.length_pos_iff.mpr (hw _ (hb.inDom hb.zero_mem_dom))
  have := he.get 0 hb.zero_mem_dom 0 hlen
  rw [toInst_eq_none_iff.mpr hnil] at this
  simp at this

/-- **`insertOnesEvenTail` satisfies `𝒫₁`** [JurgensenKonstantinidis1997, p. 523], on all word
schemata: the output factorization cuts the output just after the images of the last letters of
the input factors. -/
theorem hasAdmissibleFactorizations_insertOnesEvenTail :
    insertOnesEvenTail.HasAdmissibleFactorizations := by
  intro y y' ⟨n₀, n₀', hy₀⟩ Y hY φ hφY hφ hφy
  obtain ⟨hins, hnil, -⟩ := insertOnesEvenTail_atTime_iff.mp hy₀
  have hsame := sameIndex_iff.mp hins.sameIndex
  obtain ⟨D, hD, hDo, g, hd⟩ := hins
  obtain ⟨c₀, t, hc₀⟩ := exists_isPlacement_flatten φ
  obtain ⟨j, hj⟩ := hφy.atTime
  rw [show φ.flatten.toInst t = y.toInst (t - j) from congrArg Subtype.val (hj t)] at hc₀
  have hc := hc₀.shift (t - j - 0)
  rw [toInst_shift] at hc
  have hset : ∀ z : AnySchema Bool, {i | (z.toInst 0 i).isSome} = {i | z.InDom 0 i} :=
    fun z => Set.ext fun i => isSome_toInst z 0 i
  have hw : ∀ k ∈ {k | φ.InDom 0 k}, φ.get k ≠ [] := fun k hk h0 => hY (h0 ▸ hφY.get_mem hk)
  have hE : ∀ z : AnySchema Bool, {i | (z.toInst 0 i).isSome}.OrdConnected := fun z => by
    rw [hset]
    exact ordConnected_inDom z 0
  have hA : BddAbove {i | (y.toInst 0 i).isSome} → BddAbove {j | (y'.toInst 0 j).isSome} := by
    rw [hset, hset, bddAbove_inDom_iff, bddAbove_inDom_iff]
    exact hsame.1.mpr
  have hB : BddBelow {i | (y.toInst 0 i).isSome} → BddBelow {j | (y'.toInst 0 j).isSome} := by
    rw [hset, hset, bddBelow_inDom_iff, bddBelow_inDom_iff]
    exact hsame.2.mpr
  have hc' := hc.of_insertion hw hd (hE y) (hE y') hA hB fun h0 =>
    toInst_eq_none_iff.mpr (hnil (toInst_eq_none_iff.mp h0))
  set w' := insertionWords {i | (y.toInst 0 i).isSome} {j | (y'.toInst 0 j).isSome} g φ.get
    (fun k => c₀ k - (t - j - 0)) (y'.toInst 0)
  set φ' := φ.withFactors w'
  have hI : ∀ i, φ.InDom 0 i ↔ φ'.InDom 0 i := fun i => (inDom_withFactors φ w' i).symm
  have hget : ∀ k, φ.InDom 0 k → φ'.get k = w' k := fun k hk => get_withFactors φ w' hk
  have hc'' : AnySchema.IsPlacement φ'.get {k | φ'.InDom 0 k} _ (y'.toInst 0) :=
    (show {k | φ'.InDom 0 k} = {k | φ.InDom 0 k} from Set.ext fun i => (hI i).symm) ▸
      hc'.congr fun k hk => (hget k hk).symm
  have hblock : ∀ n n', insertOnesEvenTail (y'.atTime n') (y.atTime n) → ∀ b, φ.IsBlock b →
      insertOnesEvenTail ((φ'.segment b).flatten.atTime n') ((φ.segment b).flatten.atTime n) :=
    fun n n' hnn b hb => insertOnesEvenTail_segment hc hw hd hD hDo (hE y) hA hB hc'' hI hget hb
      (insertOnesEvenTail_atTime_iff.mp hnn).2.2
  obtain ⟨k₀, hk₀⟩ := exists_inDom_of_ne_nil hφ
  obtain ⟨e, s, he⟩ := exists_isPlacement_flatten φ'
  obtain ⟨δ, hδ⟩ : ∃ δ, (fun i => y'.toInst 0 (i + δ)) = φ'.flatten.toInst 0 :=
    ⟨_, shift_eq_toInst ((hI k₀).mp hk₀) hc'' he⟩
  refine ⟨φ', forall_withFactors φ w' fun k hk => ?_, equiv_of_toInst_eq (n := 0) (m := -δ) ?_,
    ⟨hI, fun n n' hnn b hb => hblock n n' hnn b hb⟩⟩
  · have := hblock n₀ n₀' hy₀ (.fin k 1) ⟨one_pos, fun k' hk' => by
      rwa [show k + (k' : ℤ) = k by omega]⟩
    rw [flatten_segment_fin_one, flatten_segment_fin_one, hget k hk] at this
    exact Set.mem_iUnion₂.mpr ⟨φ.get k, hφY.get_mem hk, ⟨_, _, this⟩⟩
  · rw [← hδ]
    funext i
    rw [toInst_eq_toInst_zero y' (-δ), sub_neg_eq_add]

/-- **The channel `insertOnesEvenTail` is a P-channel** in the sense of
[JurgensenKonstantinidis1997, Definition 3.3], on all word schemata. -/
theorem isPChannel_insertOnesEvenTail : insertOnesEvenTail.IsPChannel where
  isStationary := isStationary_insertOnesEvenTail
  forall_exists_output y := ⟨y, insertOnesEvenTail_self y⟩
  preservesFiniteness := preservesFiniteness_insertOnesEvenTail
  hasAdmissibleFactorizations := hasAdmissibleFactorizations_insertOnesEvenTail
  isContextIndependent := isContextIndependent_insertOnesEvenTail
  emptyToEmpty := emptyToEmpty_insertOnesEvenTail

end FullChannel

end Cslib.Language
