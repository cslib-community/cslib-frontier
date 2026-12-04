/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.InductiveInference.Effective

/-!
# Effective identification from texts without pauses

A text of this library may contain pauses (`none`). The texts of [Gold1967] have none: they
present a string at every step. [Angluin1980] may follow Gold here (not checked, tracked in
#8452). This module shows that the two notions of effective
identification by indices agree, so `effectivelyIdentifiable_iff` holds in the pause-free model as
well.

A learner that succeeds on texts with pauses succeeds on texts without them. Conversely, a learner
`M` for texts without pauses becomes pause-tolerant by filling each pause with the last string
seen and dropping the pauses before the first string: the filled sequences are initial segments
of a text without pauses for the same language, delayed by the position of the first string.
Until a string arrives, the new learner conjectures a fixed index, one of the empty language if
the family has one; the only texts for the empty language are all pauses. The filling is
primitive recursive, so the new learner is partial computable when `M` is.

## Main definitions

- `IdentifiesIndexWithoutPauses`: `IdentifiesIndex`, asked only of texts without pauses.
- `EffectivelyIdentifiableWithoutPauses`: one partial computable learner identifies each language
  of the family by an index on texts without pauses.

## Main statements

- `EffectivelyIdentifiable.withoutPauses`: effective identification on all texts gives it on texts
  without pauses.
- `EffectivelyIdentifiableWithoutPauses.effectivelyIdentifiable`: the converse.
- `effectivelyIdentifiableWithoutPauses_iff`: Angluin's characterization by uniformly r.e.
  telltales, for uniformly decidable families and texts without pauses.

## Implementation notes

The fixed index for the empty language is chosen classically. It is a constant, so the learner
stays partial computable, but the proof does not compute it from `M`.
-/

public section

open Filter Set

namespace Cslib.MachineLearning.InductiveInference

variable {α : Type*}

/-- `M` identifies `A` by an index into `L` **on texts without pauses**: the condition of
`IdentifiesIndex`, asked only of texts that present a string at every step. -/
@[expose] def IdentifiesIndexWithoutPauses (L : ℕ → Set α) (M : List (Option α) →. ℕ)
    (A : Set α) : Prop :=
  ∀ t : Text α, (∀ n, (t n).isSome) → t.content = A →
    (∀ n, (M (t.take n)).Dom) ∧ ∃ j, L j = A ∧ ∀ᶠ n in atTop, j ∈ M (t.take n)

/-- Identification on all texts gives identification on texts without pauses. -/
theorem IdentifiesIndex.withoutPauses {L : ℕ → Set α} {M : List (Option α) →. ℕ} {A : Set α}
    (h : IdentifiesIndex L M A) : IdentifiesIndexWithoutPauses L M A :=
  fun t _ ht ↦ h t ht

/-- The indexed family `L` is **effectively identifiable from texts without pauses**: one partial
computable learner identifies each `L i` by an index into `L` on every text for `L i` without
pauses. -/
@[expose] def EffectivelyIdentifiableWithoutPauses [Primcodable α] (L : ℕ → Set α) : Prop :=
  ∃ M : List (Option α) →. ℕ, Partrec M ∧ ∀ i, IdentifiesIndexWithoutPauses L M (L i)

/-- Effective identification on all texts gives it on texts without pauses. -/
theorem EffectivelyIdentifiable.withoutPauses [Primcodable α] {L : ℕ → Set α}
    (h : EffectivelyIdentifiable L) : EffectivelyIdentifiableWithoutPauses L :=
  let ⟨M, hM, hid⟩ := h
  ⟨M, hM, fun i ↦ (hid i).withoutPauses⟩

/-! ### Filling pauses -/

/-- One step of filling pauses. The state is the last string seen, if any, and the filled output
so far; a pause repeats the last string, and pauses before the first string are dropped. -/
private def fillStep (p : Option α × List α) (o : Option α) : Option α × List α :=
  (o.elim p.1 some, p.2 ++ (o.elim p.1 some).toList)

/-- The state after reading a finite sequence of presentations. -/
private def fill (σ : List (Option α)) : Option α × List α :=
  σ.foldl fillStep (none, [])

private theorem fill_append_singleton (σ : List (Option α)) (o : Option α) :
    fill (σ ++ [o]) = fillStep (fill σ) o := by
  simp only [fill, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem primrec_fill [Primcodable α] :
    Primrec (fill : List (Option α) → Option α × List α) := by
  have hl : Primrec fun q : (Option α × List α) × Option α ↦ q.2.elim q.1.1 some :=
    (Primrec.option_casesOn Primrec.snd (Primrec.fst.comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun q ↦ by cases q.2 <;> rfl
  have hlist : Primrec fun o : Option α ↦ o.toList :=
    (Primrec.option_casesOn Primrec.id (Primrec.const [])
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).of_eq fun o ↦ by
        cases o <;> rfl
  have hstep : Primrec fun q : (Option α × List α) × Option α ↦ fillStep q.1 q.2 :=
    hl.pair (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (hlist.comp hl))
  exact Primrec.list_foldl (h := fun _ q ↦ fillStep q.1 q.2) Primrec.id
    (Primrec.const (none, [])) (hstep.comp Primrec.snd).to₂

section Text

variable {t : Text α} {k : ℕ}

/-- Before the first string, the state is empty. -/
private theorem fill_take_of_le (hk : ∀ m < k, t m = none) {n : ℕ} (hn : n ≤ k) :
    fill (t.take n) = (none, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ωSequence.take_succ', fill_append_singleton, ih (by omega), hk n (by omega)]
    rfl

/-- The last string seen occurs in the sequence read. -/
private theorem exists_eq_of_fill_take {n : ℕ} {y : α} (h : (fill (t.take n)).1 = some y) :
    ∃ m < n, t m = some y := by
  induction n with
  | zero => simp [fill] at h
  | succ n ih =>
    rw [ωSequence.take_succ', fill_append_singleton] at h
    cases hn : t n with
    | none =>
      rw [hn] at h
      obtain ⟨m, hm, hy⟩ := ih h
      exact ⟨m, by omega, hy⟩
    | some x =>
      rw [hn] at h
      exact ⟨n, by omega, hn.trans h⟩

/-- After the first string, the state has a last string. -/
private theorem isSome_fill_take (hk : (t k).isSome) {n : ℕ} (hn : k < n) :
    (fill (t.take n)).1.isSome := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ωSequence.take_succ', fill_append_singleton]
    cases hn' : t n with
    | none =>
      have hkn : k ≠ n := by rintro rfl; simp [hn'] at hk
      exact ih (by omega)
    | some x => rfl

/-- The text without pauses read off the filled states: its `m`-th string is the last string
seen after position `k + m`. -/
private def filledText (t : Text α) (k : ℕ) : Text α :=
  ⟨fun m ↦ (fill (t.take (k + m + 1))).1⟩

private theorem filledText_apply (m : ℕ) :
    filledText t k m = (fill (t.take (k + m + 1))).1 :=
  rfl

private theorem isSome_filledText (hk : (t k).isSome) (m : ℕ) : (filledText t k m).isSome :=
  isSome_fill_take hk (by omega)

private theorem map_some_fill_take_add (hk0 : ∀ m < k, t m = none) (hk : (t k).isSome)
    (m : ℕ) : (fill (t.take (k + m))).2.map some = (filledText t k).take m := by
  induction m with
  | zero =>
    rw [Nat.add_zero, fill_take_of_le hk0 le_rfl]
    rfl
  | succ m ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (isSome_filledText hk m)
    have e : fill (t.take (k + (m + 1))) = fillStep (fill (t.take (k + m))) (t (k + m)) := by
      rw [← Nat.add_assoc, ωSequence.take_succ', fill_append_singleton]
    have hy' : (fillStep (fill (t.take (k + m))) (t (k + m))).1 = some y := by
      rw [← e, ← hy, filledText_apply, Nat.add_assoc]
    rw [e, ωSequence.take_succ', ← ih, hy,
      show (fillStep (fill (t.take (k + m))) (t (k + m))).2 =
        (fill (t.take (k + m))).2 ++ (fillStep (fill (t.take (k + m))) (t (k + m))).1.toList
        from rfl, hy']
    simp

/-- The filled output is an initial segment of `filledText`, delayed by `k`. -/
private theorem map_some_fill_take (hk0 : ∀ m < k, t m = none) (hk : (t k).isSome) (n : ℕ) :
    (fill (t.take n)).2.map some = (filledText t k).take (n - k) := by
  rcases le_or_gt n k with hn | hn
  · rw [fill_take_of_le hk0 hn, Nat.sub_eq_zero_of_le hn]
    rfl
  · have := map_some_fill_take_add hk0 hk (n - k)
    rwa [Nat.add_sub_cancel' hn.le] at this

private theorem content_filledText (hk0 : ∀ m < k, t m = none) :
    (filledText t k).content = t.content := by
  ext x
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := Text.mem_content.mp hx
    obtain ⟨n, -, hn⟩ := exists_eq_of_fill_take hm
    exact Text.mem_content.mpr ⟨n, hn⟩
  · intro hx
    obtain ⟨n, hn⟩ := Text.mem_content.mp hx
    refine Text.mem_content.mpr ?_
    have hkn : k ≤ n := by
      by_contra h
      simp [hk0 n (by omega)] at hn
    refine ⟨n - k, ?_⟩
    rw [filledText_apply, show k + (n - k) + 1 = n + 1 by omega, ωSequence.take_succ',
      fill_append_singleton, hn]
    rfl

end Text

variable [Primcodable α]

/-- A partial computable learner for texts without pauses gives one for all texts: fill each pause
with the last string seen, and before the first string conjecture a fixed index, one of the empty
language if there is any. -/
theorem EffectivelyIdentifiableWithoutPauses.effectivelyIdentifiable {L : ℕ → Set α}
    (h : EffectivelyIdentifiableWithoutPauses L) : EffectivelyIdentifiable L := by
  classical
  obtain ⟨M, hM, hid⟩ := h
  let j₀ : ℕ := if h₀ : ∃ j, L j = ∅ then h₀.choose else 0
  have hmap : Computable fun σ : List (Option α) ↦ (fill σ).2.map some :=
    (Primrec.list_map (Primrec.snd.comp primrec_fill)
      (Primrec.option_some.comp Primrec.snd).to₂).to_comp
  refine ⟨fun σ ↦ (fill σ).1.elim (Part.some j₀) fun _ ↦ M ((fill σ).2.map some),
    (Partrec.optionCasesOn_right (Primrec.fst.comp primrec_fill).to_comp (Computable.const j₀)
      (hM.comp (hmap.comp Computable.fst)).to₂).of_eq fun σ ↦ by cases (fill σ).1 <;> rfl,
    fun i t ht ↦ ?_⟩
  by_cases hex : ∃ n, (t n).isSome
  · have hk0 : ∀ m < Nat.find hex, t m = none := fun m hm ↦
      Option.not_isSome_iff_eq_none.mp (Nat.find_min hex hm)
    have hfill := map_some_fill_take hk0 (Nat.find_spec hex)
    obtain ⟨hdom, j, hj, hev⟩ := hid i (filledText t (Nat.find hex))
      (isSome_filledText (Nat.find_spec hex)) ((content_filledText hk0).trans ht)
    refine ⟨fun n ↦ ?_, j, hj, ?_⟩
    · change ((fill (t.take n)).1.elim (Part.some j₀) fun _ ↦ M ((fill (t.take n)).2.map some)).Dom
      cases (fill (t.take n)).1 with
      | none => exact trivial
      | some _ =>
        rw [Option.elim_some, hfill]
        exact hdom _
    · filter_upwards [(tendsto_sub_atTop_nat (Nat.find hex)).eventually hev,
        eventually_gt_atTop (Nat.find hex)] with n hn hkn
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (isSome_fill_take (Nat.find_spec hex) hkn)
      simpa only [hy, Option.elim_some, hfill] using hn
  · push Not at hex
    have hnone : ∀ n, t n = none := fun n ↦ Option.not_isSome_iff_eq_none.mp (hex n)
    have hempty : L i = ∅ := by
      rw [← ht]
      ext x
      simp [hnone]
    have h₀ : ∃ j, L j = ∅ := ⟨i, hempty⟩
    have hfill : ∀ n, fill (t.take n) = (none, []) := fun n ↦
      fill_take_of_le (fun m _ ↦ hnone m) le_rfl
    refine ⟨fun n ↦ by simp only [hfill]; exact trivial, j₀, ?_, ?_⟩
    · simp only [j₀, h₀, ↓reduceDIte]
      exact h₀.choose_spec.trans hempty.symm
    · filter_upwards with n
      simp only [hfill, Option.elim_none, Part.mem_some_iff]

/-- Effective identification by indices is the same on texts with and without pauses. -/
theorem effectivelyIdentifiableWithoutPauses_iff_effectivelyIdentifiable {L : ℕ → Set α} :
    EffectivelyIdentifiableWithoutPauses L ↔ EffectivelyIdentifiable L :=
  ⟨(·.effectivelyIdentifiable), (·.withoutPauses)⟩

/-- A step towards Angluin's characterization in a pause-free model, not presented as a verified
formalization of [Angluin1980] (primary source not checked, tracked in #8452): a uniformly
decidable family is effectively identifiable from texts without pauses exactly when its languages
have uniformly r.e. telltales. -/
theorem effectivelyIdentifiableWithoutPauses_iff {L : ℕ → Set α} (hL : UniformlyDecidable L) :
    EffectivelyIdentifiableWithoutPauses L ↔ ∃ T : ℕ → Set α,
      (REPred fun p : ℕ × α => p.2 ∈ T p.1) ∧ ∀ i, IsTelltale (range L) (L i) (T i) :=
  effectivelyIdentifiableWithoutPauses_iff_effectivelyIdentifiable.trans
    (effectivelyIdentifiable_iff hL)

end Cslib.MachineLearning.InductiveInference
