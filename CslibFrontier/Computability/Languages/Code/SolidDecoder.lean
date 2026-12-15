/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.List.Infix

/-!
# Solid codes and state-invariant decoders

Let `f : X → List Y` encode the letters of `X` by the words of a code `K = f(X)`. A
*state-invariant decoder without look-ahead* for `f` [JurgensenKonstantinidis1997,
Definition 11.1, p. 589] is a finite deterministic transducer that, started in any state, outputs
`x` after reading `f x` and outputs nothing while reading a proper prefix of `f x`. Such a decoder
recovers each codeword as soon as it has been read, whatever happened before.

This module proves **Theorem 11.3** of the chapter for finite words: for an injective `f` with a
finite source alphabet, `f(X)` is a solid code iff such a decoder exists
(`isSolid_range_iff_exists_decoder`). The decoder built for a solid code keeps, as its state,
the longest suffix of the input read so far that is a proper prefix of a codeword
(`solidDecoder`).

The chapter states the theorem also for infinite input words and assumes both alphabets have
at least two letters; neither is needed here.

## Main definitions

* `Cslib.Language.SeqTransducer`: a deterministic transducer with word outputs, with its output
  `output` and final state `state` on input words.
* `Cslib.Language.IsStateInvariantDecoder`: Definition 11.1.
* `Cslib.Language.solidDecoder`: the decoder for a solid code.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

universe u v w

/-- A deterministic transducer reading `Y` and writing words over `X`. -/
structure SeqTransducer (Y : Type u) (X : Type v) (Q : Type w) where
  /-- The transition function. -/
  step : Q → Y → Q
  /-- The output of one transition. -/
  out : Q → Y → List X

namespace SeqTransducer

variable {Y : Type u} {X : Type v} {Q : Type w} (A : SeqTransducer Y X Q)

/-- The state reached after reading a word. -/
def state : Q → List Y → Q
  | q, [] => q
  | q, y :: t => state (A.step q y) t

/-- The output written while reading a word. -/
def output : Q → List Y → List X
  | _, [] => []
  | q, y :: t => A.out q y ++ output (A.step q y) t

theorem state_append (q : Q) (s t : List Y) :
    A.state q (s ++ t) = A.state (A.state q s) t := by
  induction s generalizing q with
  | nil => rfl
  | cons y s ih => exact ih _

theorem output_append (q : Q) (s t : List Y) :
    A.output q (s ++ t) = A.output q s ++ A.output (A.state q s) t := by
  induction s generalizing q with
  | nil => rfl
  | cons y s ih =>
    simp only [List.cons_append, output, ih, List.append_assoc]
    rfl

theorem output_singleton (q : Q) (y : Y) : A.output q [y] = A.out q y := by
  simp [output]

theorem state_singleton (q : Q) (y : Y) : A.state q [y] = A.step q y :=
  rfl

end SeqTransducer

variable {X : Type v} {Y : Type u}

/-- Definition 11.1: a *state-invariant decoder without look-ahead* for `f`: from every state it
outputs `x` on reading `f x`, and nothing on reading a proper prefix of `f x`. -/
def IsStateInvariantDecoder {Q : Type w} (A : SeqTransducer Y X Q) (f : X → List Y) : Prop :=
  (∀ x q, A.output q (f x) = [x]) ∧ ∀ x q u, u <+: f x → u ≠ f x → A.output q u = []

/-- If `f` has a state-invariant decoder with some state, then `f(X)` is a solid code. -/
theorem IsStateInvariantDecoder.isSolid {Q : Type w} [Nonempty Q] {A : SeqTransducer Y X Q}
    {f : X → List Y} (hA : IsStateInvariantDecoder A f) : IsSolid (Set.range f) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨h₁, h₂⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have := h₁ x q
    rw [hx] at this
    simp [SeqTransducer.output] at this
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨v₁, v₂, hv⟩
    have hb := h₁ b q
    rw [← hv, A.output_append, A.output_append] at hb
    by_cases hv₂ : v₂ = []
    · subst hv₂
      have hpre : A.output q v₁ = [] := by
        by_cases hv₁ : v₁ = []
        · simp [hv₁, SeqTransducer.output]
        · refine h₂ b q v₁ ⟨f a, by simpa using hv⟩ fun h => ?_
          have := congrArg List.length hv
          rw [h, List.append_nil, List.length_append] at this
          have ha : f a ≠ [] := fun ha => by
            have := h₁ a q
            simp [ha, SeqTransducer.output] at this
          have := List.length_pos_of_ne_nil ha
          omega
      rw [hpre, h₁ a, List.nil_append] at hb
      simp only [SeqTransducer.output, List.append_nil, List.singleton_inj] at hb
      rw [hb]
    · have hpre : A.output q (v₁ ++ f a) = [] :=
        h₂ b q _ ⟨v₂, hv⟩ fun h => hv₂ (by simpa [h] using hv)
      rw [A.output_append, h₁ a] at hpre
      simp at hpre
  · intro u₁ u₂ u₃ _ hu₂ hu₃ ⟨a, ha⟩ ⟨b, hb⟩
    have hA := h₁ a q
    rw [ha, A.output_append, h₂ a q u₁ ⟨u₂, ha.symm⟩ (fun h => hu₂ (by simpa [h] using ha)),
      List.nil_append, h₂ b _ u₂ ⟨u₃, hb.symm⟩ (fun h => hu₃ (by simpa [h] using hb))] at hA
    simp at hA

section Construction

variable (f : X → List Y)

/-- The states of `solidDecoder f`: the empty word and the proper prefixes of codewords. -/
def DecoderState : Set (List Y) :=
  {w | w = [] ∨ ∃ x, w <+: f x ∧ w ≠ f x}

/-- A word that is a codeword or a state. -/
def IsDecoderWord (w : List Y) : Prop :=
  w ∈ Set.range f ∨ w ∈ DecoderState f

open Classical in
/-- The longest suffix of `w` that is a codeword or a state. -/
noncomputable def longestSuffix (w : List Y) : List Y :=
  w.drop (Nat.find (⟨w.length, Or.inr (Or.inl (by simp))⟩ :
    ∃ k, IsDecoderWord f (w.drop k)))

theorem longestSuffix_suffix (w : List Y) : longestSuffix f w <:+ w :=
  List.drop_suffix _ _

theorem isDecoderWord_longestSuffix (w : List Y) : IsDecoderWord f (longestSuffix f w) := by
  classical
  exact Nat.find_spec (⟨w.length, Or.inr (Or.inl (by simp))⟩ :
    ∃ k, IsDecoderWord f (w.drop k))

theorem length_le_longestSuffix {s w : List Y} (hs : s <:+ w) (hP : IsDecoderWord f s) :
    s.length ≤ (longestSuffix f w).length := by
  classical
  have hs' := List.suffix_iff_eq_drop.mp hs
  have := Nat.find_min' (⟨w.length, Or.inr (Or.inl (by simp))⟩ :
    ∃ k, IsDecoderWord f (w.drop k)) (m := w.length - s.length) (hs' ▸ hP)
  simp only [longestSuffix, List.length_drop]
  have := hs.length_le
  omega

theorem finite_decoderState [Finite X] : (DecoderState f).Finite := by
  refine ((Set.finite_singleton []).union
    (Set.finite_iUnion fun x => (f x).inits.finite_toSet)).subset ?_
  rintro w (rfl | ⟨x, hx, -⟩)
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_iUnion.mpr ⟨x, (List.mem_inits _ _).mpr hx⟩)

open Classical in
/-- The decoder of Theorem 11.3: its state is the longest suffix of the input read so far that is
a proper prefix of a codeword; when a codeword has been read, it outputs the decoded letter and
returns to the empty word. -/
noncomputable def solidDecoder : SeqTransducer Y X (DecoderState f) where
  step q y :=
    if h : longestSuffix f (q.val ++ [y]) ∈ Set.range f then ⟨[], Or.inl rfl⟩
    else ⟨longestSuffix f (q.val ++ [y]), (isDecoderWord_longestSuffix f _).resolve_left h⟩
  out q y :=
    if h : longestSuffix f (q.val ++ [y]) ∈ Set.range f then [h.choose] else []

variable {f}

theorem solidDecoder_out_of_notMem (q : DecoderState f) (y : Y)
    (h : longestSuffix f (q.val ++ [y]) ∉ Set.range f) : (solidDecoder f).out q y = [] := by
  simp [solidDecoder, h]

theorem solidDecoder_step_of_notMem (q : DecoderState f) (y : Y)
    (h : longestSuffix f (q.val ++ [y]) ∉ Set.range f) :
    ((solidDecoder f).step q y).val = longestSuffix f (q.val ++ [y]) := by
  simp [solidDecoder, h]

theorem solidDecoder_out_of_mem (q : DecoderState f) (y : Y)
    (h : longestSuffix f (q.val ++ [y]) ∈ Set.range f) : (solidDecoder f).out q y = [h.choose] := by
  simp [solidDecoder, h]

/-- While reading a proper prefix `u` of a codeword, the decoder of a solid code writes nothing
and its state ends with `u`. -/
theorem solidDecoder_prefix (hK : IsSolid (Set.range f)) {x : X} :
    ∀ u r : List Y, u ++ r = f x → r ≠ [] → ∀ q,
      (solidDecoder f).output q u = [] ∧ u <:+ ((solidDecoder f).state q u).val := by
  intro u
  induction u using List.reverseRecOn with
  | nil => exact fun _ _ _ q => ⟨rfl, List.nil_suffix⟩
  | append_singleton u y ih =>
    intro r hr hr0 q
    obtain ⟨hout, hsuf⟩ := ih (y :: r) (by simpa using hr) (List.cons_ne_nil _ _) q
    set s := (solidDecoder f).state q u
    have hP : IsDecoderWord f (u ++ [y]) :=
      Or.inr (Or.inr ⟨x, ⟨r, hr⟩, fun h => hr0 (by simpa [h] using hr)⟩)
    have hsy : u ++ [y] <:+ s.val ++ [y] := by
      obtain ⟨t, ht⟩ := hsuf
      exact ⟨t, by rw [← ht, List.append_assoc]⟩
    have hlen := length_le_longestSuffix f hsy hP
    have hcomp : u ++ [y] <:+ longestSuffix f (s.val ++ [y]) :=
      List.suffix_of_suffix_length_le hsy (longestSuffix_suffix f _) hlen
    have hnot : longestSuffix f (s.val ++ [y]) ∉ Set.range f := by
      rintro ⟨b, hb⟩
      obtain ⟨p, hp⟩ := hcomp
      by_cases hp0 : p = []
      · subst hp0
        have h1 : f b = u ++ [y] := hb.trans (by simpa using hp.symm)
        have heq := hK.2.1 _ ⟨b, rfl⟩ _ ⟨x, rfl⟩ ⟨[], r, by rw [h1]; simpa using hr⟩
        have := congrArg List.length (h1.symm.trans (heq.trans hr.symm))
        simp only [List.length_append] at this
        exact hr0 (List.eq_nil_of_length_eq_zero (by omega))
      · exact hK.2.2 p (u ++ [y]) r hp0 (by simp) hr0 ⟨b, hb.trans hp.symm⟩ ⟨x, hr.symm⟩
    refine ⟨?_, ?_⟩
    · rw [SeqTransducer.output_append, hout, SeqTransducer.output_singleton,
        solidDecoder_out_of_notMem s y hnot]
      rfl
    · rw [SeqTransducer.state_append, SeqTransducer.state_singleton,
        solidDecoder_step_of_notMem s y hnot]
      exact hcomp

/-- The decoder of a solid code outputs `x` on reading `f x`, from every state. -/
theorem solidDecoder_output (hf : Function.Injective f) (hK : IsSolid (Set.range f)) (x : X)
    (q : DecoderState f) : (solidDecoder f).output q (f x) = [x] := by
  have hne : f x ≠ [] := fun h => hK.1 ⟨x, h⟩
  obtain ⟨u, y, hu⟩ := List.eq_nil_or_concat (f x) |>.resolve_left hne
  rw [List.concat_eq_append] at hu
  obtain ⟨hout, hsuf⟩ := solidDecoder_prefix hK u [y] hu.symm (List.cons_ne_nil _ _) q
  set s := (solidDecoder f).state q u
  have hsy : f x <:+ s.val ++ [y] := by
    obtain ⟨t, ht⟩ := hsuf
    exact ⟨t, by rw [hu, ← ht, List.append_assoc]⟩
  have hlen := length_le_longestSuffix f hsy (Or.inl ⟨x, rfl⟩)
  obtain ⟨p, hp⟩ := List.suffix_of_suffix_length_le hsy (longestSuffix_suffix f _) hlen
  have hp0 : p = [] := by
    by_contra hp0
    have hlt : (f x).length < (longestSuffix f (s.val ++ [y])).length := by
      rw [← hp, List.length_append]
      have := List.length_pos_of_ne_nil hp0
      omega
    rcases isDecoderWord_longestSuffix f (s.val ++ [y]) with ⟨b, hb⟩ | h | ⟨c, hc, -⟩
    · have := hK.2.1 _ ⟨x, rfl⟩ _ ⟨b, rfl⟩ ⟨p, [], by simp [hb, hp]⟩
      rw [this, hb] at hlt
      exact lt_irrefl _ hlt
    · rw [h] at hlt
      simp at hlt
    · have hinf : f x <:+: f c := (List.IsSuffix.isInfix ⟨p, hp⟩).trans hc.isInfix
      have := hK.2.1 _ ⟨x, rfl⟩ _ ⟨c, rfl⟩ hinf
      have := hc.length_le
      rw [← ‹f x = f c›] at this
      omega
  subst hp0
  rw [List.nil_append] at hp
  rw [hu, SeqTransducer.output_append, hout, SeqTransducer.output_singleton]
  have hmem : longestSuffix f (s.val ++ [y]) ∈ Set.range f := ⟨x, hp⟩
  rw [solidDecoder_out_of_mem s y hmem, List.nil_append, List.singleton_inj]
  exact hf (hmem.choose_spec.trans hp.symm)

theorem isStateInvariantDecoder_solidDecoder (hf : Function.Injective f)
    (hK : IsSolid (Set.range f)) : IsStateInvariantDecoder (solidDecoder f) f := by
  refine ⟨fun x q => solidDecoder_output hf hK x q, fun x q u ⟨r, hr⟩ hne => ?_⟩
  exact (solidDecoder_prefix hK u r hr (fun h => hne (by simpa [h] using hr)) q).1

end Construction

/-- **Jürgensen–Konstantinidis, Theorem 11.3** (finite words): for an injective encoding `f` of a
finite alphabet, `f(X)` is a solid code iff `f` has a state-invariant decoder without look-ahead
with finitely many states. -/
theorem isSolid_range_iff_exists_decoder [Finite X] {f : X → List Y}
    (hf : Function.Injective f) :
    IsSolid (Set.range f) ↔ ∃ (Q : Type u) (_ : Finite Q) (_ : Nonempty Q)
      (A : SeqTransducer Y X Q), IsStateInvariantDecoder A f := by
  constructor
  · intro hK
    exact ⟨DecoderState f, (finite_decoderState f).to_subtype, ⟨⟨[], Or.inl rfl⟩⟩,
      solidDecoder f, isStateInvariantDecoder_solidDecoder hf hK⟩
  · rintro ⟨Q, _, _, A, hA⟩
    exact hA.isSolid

end Cslib.Language
