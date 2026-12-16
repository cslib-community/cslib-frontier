/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Total
public import CslibFrontier.Computability.Languages.ContextFreeLanguage
public import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Closure of total contextual languages under the regular operations and mirror image

The `TC` column of Figure 2 [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3]
[EhrenfeuchtPaunRozenberg1997] records closure of `TC` under union, concatenation, Kleene closure
and mirror image. Each follows from the IBS characterization (Lemma 2.2): a word of the result
that is long enough has a long enough piece from which a bounded part can be deleted, or, for the
Kleene closure, a short nonempty factor that can be deleted outright.

## Main results

* `Cslib.IsTotalContextualLanguage.add`: `TC` is closed under union.
* `Cslib.IsTotalContextualLanguage.mul`: `TC` is closed under concatenation.
* `Cslib.IsTotalContextualLanguage.kstar`: `TC` is closed under Kleene closure.
* `Cslib.IsTotalContextualLanguage.reverse`: `TC` is closed under mirror image.
* `Cslib.Language.not_isTotalContextualLanguage_inf_isRegular`,
  `Cslib.Language.not_isTotalContextualLanguage_inf`,
  `Cslib.Language.not_forall_isTotalContextualLanguage_compl`: `TC` is not closed under
  intersection with regular languages, intersection, or complement. The witness is
  `c{aⁿbaⁿbaⁿ} ∪ a*ba*ba*`, which has the IBS property because the marker `c` can be deleted,
  while its intersection with `cV*` is `c{aⁿbaⁿbaⁿ}`, which does not (compare Corollary 2.2).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The IBS property is preserved by union. -/
theorem HasInternalBoundedStep.add {L₁ L₂ : _root_.Language T} (h₁ : HasInternalBoundedStep L₁)
    (h₂ : HasInternalBoundedStep L₂) : HasInternalBoundedStep (L₁ + L₂) := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p + q, fun x hx hlen => ?_⟩
  rcases (_root_.Language.mem_add _ _ _).mp hx with hx | hx
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hy, hpos, hle⟩ := hp _ hx (by omega)
    exact ⟨x₁, u, x₂, v, x₃, rfl, (_root_.Language.mem_add _ _ _).mpr (.inl hy), hpos,
      by omega⟩
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hy, hpos, hle⟩ := hq _ hx (by omega)
    exact ⟨x₁, u, x₂, v, x₃, rfl, (_root_.Language.mem_add _ _ _).mpr (.inr hy), hpos,
      by omega⟩

/-- The IBS property is preserved by concatenation. -/
theorem HasInternalBoundedStep.mul {L₁ L₂ : _root_.Language T} (h₁ : HasInternalBoundedStep L₁)
    (h₂ : HasInternalBoundedStep L₂) : HasInternalBoundedStep (L₁ * L₂) := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p + q, fun z hz hlen => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := _root_.Language.mem_mul.mp hz
  rw [List.length_append] at hlen
  by_cases hxl : p < x.length
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hx', hpos, hle⟩ := hp x hx hxl
    exact ⟨x₁, u, x₂, v, x₃ ++ y, by simp,
      _root_.Language.mem_mul.mpr ⟨_, hx', y, hy, by simp⟩, hpos, by omega⟩
  · obtain ⟨y₁, u, y₂, v, y₃, rfl, hy', hpos, hle⟩ := hq y hy (by omega)
    exact ⟨x ++ y₁, u, y₂, v, y₃, by simp,
      _root_.Language.mem_mul.mpr ⟨x, hx, _, hy', by simp⟩, hpos, by omega⟩

/-- The IBS property is preserved by Kleene closure. -/
theorem HasInternalBoundedStep.kstar {L : _root_.Language T} (h : HasInternalBoundedStep L) :
    HasInternalBoundedStep (KStar.kstar L) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun z hz hlen => ?_⟩
  obtain ⟨l, rfl, hl⟩ := _root_.Language.mem_kstar.mp hz
  by_cases hlong : ∃ y ∈ l, p < y.length
  · obtain ⟨y, hyl, hy⟩ := hlong
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hyl
    obtain ⟨y₁, u, y₂, v, y₃, rfl, hy', hpos, hle⟩ := hp _ (hl _ hyl) hy
    refine ⟨s.flatten ++ y₁, u, y₂, v, y₃ ++ t.flatten, by simp, ?_, hpos, hle⟩
    refine _root_.Language.mem_kstar.mpr ⟨s ++ (y₁ ++ y₂ ++ y₃) :: t, by simp, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hl _ (List.mem_append_left _ hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hy'
      · exact hl _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
  · simp only [not_exists, not_and, not_lt] at hlong
    obtain ⟨y, hyl, hy⟩ : ∃ y ∈ l, y ≠ [] := by
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      rw [List.flatten_eq_nil_iff.mpr hcon] at hlen
      simp at hlen
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hyl
    refine ⟨s.flatten, y, [], [], t.flatten, by simp, ?_, ?_, ?_⟩
    · refine _root_.Language.mem_kstar.mpr ⟨s ++ t, by simp, fun w hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact hl _ (List.mem_append_left _ hw)
      · exact hl _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    · simpa using List.length_pos_iff.mpr hy
    · simpa using hlong y hyl

/-- The IBS property is preserved by mirror image. -/
theorem HasInternalBoundedStep.reverse {L : _root_.Language T} (h : HasInternalBoundedStep L) :
    HasInternalBoundedStep L.reverse := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun z hz hlen => ?_⟩
  obtain ⟨x₁, u, x₂, v, x₃, hx, hy, hpos, hle⟩ := hp z.reverse hz (by simpa using hlen)
  refine ⟨x₃.reverse, v.reverse, x₂.reverse, u.reverse, x₁.reverse, ?_, ?_, ?_, ?_⟩
  · rw [← List.reverse_reverse z, hx]
    simp
  · change (x₃.reverse ++ x₂.reverse ++ x₁.reverse).reverse ∈ L
    simpa using hy
  · simp only [List.length_append, List.length_reverse] at hpos ⊢
    omega
  · simp only [List.length_append, List.length_reverse] at hle ⊢
    omega

variable [Finite T]

/-- **Theorem 2.3** (Figure 2, union, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.add {L₁ L₂ : _root_.Language T}
    (h₁ : IsTotalContextualLanguage L₁) (h₂ : IsTotalContextualLanguage L₂) :
    IsTotalContextualLanguage (L₁ + L₂) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr
    (h₁.hasInternalBoundedStep.add h₂.hasInternalBoundedStep)

/-- **Theorem 2.3** (Figure 2, concatenation, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.mul {L₁ L₂ : _root_.Language T}
    (h₁ : IsTotalContextualLanguage L₁) (h₂ : IsTotalContextualLanguage L₂) :
    IsTotalContextualLanguage (L₁ * L₂) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr
    (h₁.hasInternalBoundedStep.mul h₂.hasInternalBoundedStep)

/-- **Theorem 2.3** (Figure 2, Kleene closure, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.kstar {L : _root_.Language T}
    (h : IsTotalContextualLanguage L) : IsTotalContextualLanguage (KStar.kstar L) :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr h.hasInternalBoundedStep.kstar

/-- **Theorem 2.3** (Figure 2, mirror image, column `TC`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsTotalContextualLanguage.reverse {L : _root_.Language T}
    (h : IsTotalContextualLanguage L) : IsTotalContextualLanguage L.reverse :=
  isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr h.hasInternalBoundedStep.reverse

/-- The language `a*ba*ba*`. -/
def Language.twoSeparators (a b : T) : _root_.Language T :=
  {w | ∃ i j k, w = List.replicate i a ++ [b] ++ List.replicate j a ++ [b] ++ List.replicate k a}

/-- The language `c{aⁿbaⁿbaⁿ | n ≥ 1}`. -/
def Language.markedThreeBlocksCore (a b c : T) : _root_.Language T :=
  {w | ∃ n, 1 ≤ n ∧ w = c :: Language.threeBlocksWord a b n}

/-- The language `c{aⁿbaⁿbaⁿ | n ≥ 1} ∪ a*ba*ba*`. -/
def Language.markedThreeBlocks (a b c : T) : _root_.Language T :=
  Language.markedThreeBlocksCore a b c + Language.twoSeparators a b

/-- The language `cV*` of words beginning with `c`. -/
def Language.headIs (c : T) : _root_.Language T :=
  {w | ∃ x t, w = x :: t ∧ x = c}

omit [Finite T] in
theorem Language.hasInternalBoundedStep_twoSeparators (a b : T) :
    HasInternalBoundedStep (Language.twoSeparators a b) := by
  refine ⟨2, fun w hw hlen => ?_⟩
  obtain ⟨i, j, k, rfl⟩ := hw
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  rcases i with _ | i
  · rcases j with _ | j
    · rcases k with _ | k
      · omega
      · exact ⟨[b, b] ++ List.replicate k a, [a], [], [], [], by simp [List.replicate_succ'],
          ⟨0, 0, k, by simp⟩, by simp, by simp⟩
    · exact ⟨[b] ++ List.replicate j a, [a], [b] ++ List.replicate k a, [], [],
        by simp [List.replicate_succ'], ⟨0, j, k, by simp⟩, by simp, by simp⟩
  · exact ⟨List.replicate i a, [a], [b] ++ List.replicate j a ++ [b] ++ List.replicate k a, [],
      [], by simp [List.replicate_succ'], ⟨i, j, k, by simp⟩, by simp, by simp⟩

omit [Finite T] in
theorem Language.hasInternalBoundedStep_markedThreeBlocks (a b c : T) :
    HasInternalBoundedStep (Language.markedThreeBlocks a b c) := by
  obtain ⟨p, hp⟩ := Language.hasInternalBoundedStep_twoSeparators a b
  refine ⟨p + 1, fun w hw hlen => ?_⟩
  rcases (_root_.Language.mem_add _ _ _).mp hw with ⟨n, -, rfl⟩ | hw
  · exact ⟨[], [c], Language.threeBlocksWord a b n, [], [], by simp,
      (_root_.Language.mem_add _ _ _).mpr (.inr ⟨n, n, n, by simp [Language.threeBlocksWord]⟩),
      by simp, by simp⟩
  · obtain ⟨x₁, u, x₂, v, x₃, rfl, hy, hpos, hle⟩ := hp _ hw (by omega)
    exact ⟨x₁, u, x₂, v, x₃, rfl, (_root_.Language.mem_add _ _ _).mpr (.inr hy), hpos,
      by omega⟩

omit [Finite T] in
theorem Language.not_hasInternalBoundedStep_markedThreeBlocks_inf_headIs {a b c : T}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ HasInternalBoundedStep (Language.markedThreeBlocks a b c ⊓ Language.headIs c) := by
  refine Language.not_hasInternalBoundedStep_of_threeBlocks hab (pre := [c])
    (L := Language.markedThreeBlocks a b c ⊓ Language.headIs c)
    (by simpa using hbc) (fun n hn => ⟨(_root_.Language.mem_add _ _ _).mpr (.inl ⟨n, hn, rfl⟩),
      c, _, rfl, rfl⟩) ?_
  rintro w ⟨hw, x, t, rfl, rfl⟩
  rcases (_root_.Language.mem_add _ _ _).mp hw with ⟨n, -, hn⟩ | ⟨i, j, k, hw⟩
  · exact ⟨n, hn⟩
  · rcases i with _ | i
    · simp only [List.replicate_zero, List.nil_append, List.cons_append, List.cons.injEq] at hw
      exact absurd hw.1.symm hbc
    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hw
      exact absurd hw.1.symm hac

/-- **Theorem 2.3** (Figure 2, intersection with regular sets, column `TC`)
[EhrenfeuchtPaunRozenberg1997]: for distinct letters `a, b, c`, the total contextual language
`c{aⁿbaⁿbaⁿ | n ≥ 1} ∪ a*ba*ba*` meets the regular language `cV*` in the language
`c{aⁿbaⁿbaⁿ | n ≥ 1}`, which is not total contextual. -/
theorem Language.not_isTotalContextualLanguage_inf_isRegular {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    IsTotalContextualLanguage (Language.markedThreeBlocks a b c) ∧
      (Language.headIs c).IsRegular ∧
      ¬ IsTotalContextualLanguage (Language.markedThreeBlocks a b c ⊓ Language.headIs c) :=
  ⟨isTotalContextualLanguage_iff_hasInternalBoundedStep.mpr
      (Language.hasInternalBoundedStep_markedThreeBlocks a b c),
    Language.IsRegular.setOf_head (· = c),
    fun h => Language.not_hasInternalBoundedStep_markedThreeBlocks_inf_headIs hab hac hbc
      h.hasInternalBoundedStep⟩

/-- **Theorem 2.3** (Figure 2, intersection, column `TC`) [EhrenfeuchtPaunRozenberg1997]: for
distinct letters `a, b, c`, `TC` is not closed under intersection. -/
theorem Language.not_isTotalContextualLanguage_inf {a b c : T} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    IsTotalContextualLanguage (Language.markedThreeBlocks a b c) ∧
      IsTotalContextualLanguage (Language.headIs c) ∧
      ¬ IsTotalContextualLanguage (Language.markedThreeBlocks a b c ⊓ Language.headIs c) := by
  obtain ⟨h₁, h₂, h₃⟩ := Language.not_isTotalContextualLanguage_inf_isRegular hab hac hbc
  exact ⟨h₁, isTotalContextualLanguage_of_isContextFree (Language.IsRegular.isContextFree h₂), h₃⟩

/-- **Theorem 2.3** (Figure 2, complement, column `TC`) [EhrenfeuchtPaunRozenberg1997]: over a
finite alphabet with three distinct letters, `TC` is not closed under complement, since it is
closed under union but not under intersection. -/
theorem Language.not_forall_isTotalContextualLanguage_compl {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ L : _root_.Language T, IsTotalContextualLanguage L → IsTotalContextualLanguage Lᶜ := by
  intro hcompl
  obtain ⟨h₁, h₂, h₃⟩ := Language.not_isTotalContextualLanguage_inf hab hac hbc
  apply h₃
  have h := hcompl _ ((hcompl _ h₁).add (hcompl _ h₂))
  convert h using 1
  ext w
  change w ∈ _ ∧ w ∈ _ ↔ ¬ (w ∈ (Language.markedThreeBlocks a b c)ᶜ + (Language.headIs c)ᶜ)
  rw [_root_.Language.mem_add]
  exact ⟨fun ⟨h₁, h₂⟩ h => h.elim (fun h => h h₁) (fun h => h h₂), fun h =>
    ⟨Classical.byContradiction fun h₁ => h (.inl h₁),
      Classical.byContradiction fun h₂ => h (.inr h₂)⟩⟩

end Cslib
