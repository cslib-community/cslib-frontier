/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
public import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# External contextual grammars with bounded choice

A contextual grammar with (external) *bounded choice* [Ehrenfeucht, Păun, and Rozenberg,
Definition 3.2] [EhrenfeuchtPaunRozenberg1997] adjoins a context to a word `x₁x₂x₃` when the pair
`(x₁, x₃)` belongs to a finite set `D` attached to the context. Its *depth* bounds the lengths of
the words in these pairs, and `ECC(k)` is the family of languages generated externally with depth
at most `k`. Here a bounded choice is expressed as a selector: the finite union of the languages
`x₁V*x₃` over the pairs `(x₁, x₃) ∈ D`.

## Main results

* `Cslib.isContextualLanguage_external_withoutChoice_iff_boundedChoice_zero`: `EC = ECC(0)`.
* `Cslib.IsContextualLanguage.boundedChoice_mono`: `ECC(k) ⊆ ECC(k')` for `k ≤ k'`.
* `Cslib.IsContextualLanguage.isRegular_of_boundedChoice`: `ECC(k) ⊆ ECC(REG)`.
* `Cslib.Language.plusUnion_mem_boundedChoice_one_not_mem_zero`: `a⁺ ∪ b⁺` is in `ECC(1)` but
  not in `ECC(0)` (Theorem 3.2, first strict inclusion).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace Language

/-- The language `pV*s` of words that start with `p` and end with `s`, the two not overlapping. -/
def prefixSuffix (p s : List T) : _root_.Language T :=
  {x | ∃ m, x = p ++ m ++ s}

theorem prefixSuffix_eq_mul (p s : List T) : prefixSuffix p s = {p} * ⊤ * {s} := by
  ext x
  simp only [prefixSuffix, _root_.Language.mem_mul]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨p ++ m, ⟨p, rfl, m, trivial, rfl⟩, s, rfl, rfl⟩
  · rintro ⟨_, ⟨_, hp, m, -, rfl⟩, _, hs, rfl⟩
    rw [show _ = p from hp, show _ = s from hs]
    exact ⟨m, rfl⟩

theorem isRegular_prefixSuffix (p s : List T) : (prefixSuffix p s).IsRegular := by
  rw [prefixSuffix_eq_mul]
  exact IsRegular.mul (IsRegular.mul (IsRegular.singleton p) IsRegular.top) (IsRegular.singleton s)

/-- The selector of a bounded choice given by a finite set `D` of pairs: the words `x₁x₂x₃` with
`(x₁, x₃) ∈ D`. -/
def boundedChoiceSelector (D : List (List T × List T)) : _root_.Language T :=
  {x | ∃ d ∈ D, x ∈ prefixSuffix d.1 d.2}

theorem isRegular_boundedChoiceSelector (D : List (List T × List T)) :
    (boundedChoiceSelector D).IsRegular := by
  induction D with
  | nil =>
    have : boundedChoiceSelector ([] : List (List T × List T)) = 0 := by
      ext x
      simp only [boundedChoiceSelector, List.not_mem_nil, false_and, exists_false]
      exact Iff.rfl
    rw [this]
    exact IsRegular.zero
  | cons d D ih =>
    have : boundedChoiceSelector (d :: D) = prefixSuffix d.1 d.2 + boundedChoiceSelector D := by
      ext x
      rw [_root_.Language.mem_add]
      simp only [boundedChoiceSelector, List.mem_cons, exists_eq_or_imp]
      exact Iff.rfl
    rw [this]
    exact (isRegular_prefixSuffix d.1 d.2).add ih

end Language

/-- A selector of bounded choice with depth at most `k` [EhrenfeuchtPaunRozenberg1997,
Definition 3.2]: given by a finite set of pairs of words of length at most `k`. -/
def IsBoundedChoiceSelector (k : ℕ) (S : _root_.Language T) : Prop :=
  ∃ D : List (List T × List T), (∀ d ∈ D, d.1.length ≤ k ∧ d.2.length ≤ k) ∧
    S = Language.boundedChoiceSelector D

theorem IsBoundedChoiceSelector.mono {k k' : ℕ} (hk : k ≤ k') {S : _root_.Language T}
    (h : IsBoundedChoiceSelector k S) : IsBoundedChoiceSelector k' S := by
  obtain ⟨D, hD, rfl⟩ := h
  exact ⟨D, fun d hd => ⟨(hD d hd).1.trans hk, (hD d hd).2.trans hk⟩, rfl⟩

theorem IsBoundedChoiceSelector.isRegular {k : ℕ} {S : _root_.Language T}
    (h : IsBoundedChoiceSelector k S) : S.IsRegular := by
  obtain ⟨D, -, rfl⟩ := h
  exact Language.isRegular_boundedChoiceSelector D

theorem isBoundedChoiceSelector_zero_top : IsBoundedChoiceSelector 0 (⊤ : _root_.Language T) :=
  ⟨[([], [])], by simp, by
    ext x
    exact ⟨fun _ => ⟨([], []), List.mem_singleton_self _, x, by simp⟩, fun _ => trivial⟩⟩

/-- A nonempty selector of depth `0` contains every word. -/
theorem IsBoundedChoiceSelector.eq_top_of_mem {S : _root_.Language T}
    (h : IsBoundedChoiceSelector 0 S) {x : List T} (hx : x ∈ S) : S = ⊤ := by
  obtain ⟨D, hD, rfl⟩ := h
  obtain ⟨d, hd, -⟩ := hx
  obtain ⟨h₁, h₂⟩ := hD d hd
  ext y
  refine ⟨fun _ => trivial, fun _ => ⟨d, hd, y, ?_⟩⟩
  rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₁),
    List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₂)]
  simp

/-- **Theorem 3.2** (`EC = ECC(0)`) [EhrenfeuchtPaunRozenberg1997]: the external contextual
languages without choice are exactly those generated with bounded choice of depth `0`. A rule of
depth `0` either applies to every word or to none, and the latter can be dropped. -/
theorem isContextualLanguage_external_withoutChoice_iff_boundedChoice_zero
    {L : _root_.Language T} :
    IsContextualLanguage .external (· = ⊤) L ↔
      IsContextualLanguage .external (IsBoundedChoiceSelector 0) L := by
  constructor
  · exact IsContextualLanguage.mono_family fun S (hS : S = ⊤) =>
      hS ▸ isBoundedChoiceSelector_zero_top
  · rintro ⟨G, hG, rfl⟩
    classical
    let G' : ContextualGrammar T :=
      ⟨G.axioms, (G.rules.filter fun r => decide (r.selector = ⊤)).map
        fun r => ContextualRule.unrestricted r.context⟩
    have hstep : G'.Step .external = G.Step .external := by
      funext u v
      apply propext
      change G'.ExternalStep u v ↔ G.ExternalStep u v
      constructor
      · rintro ⟨r', hr', -, rfl⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        obtain ⟨hr, htop⟩ := List.mem_filter.mp hr
        refine ⟨r, hr, ?_, rfl⟩
        rw [of_decide_eq_true htop]
        trivial
      · rintro ⟨r, hr, hu, rfl⟩
        have htop := (hG r hr).eq_top_of_mem hu
        exact ⟨ContextualRule.unrestricted r.context,
          List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true htop⟩, rfl⟩, trivial, rfl⟩
    refine ⟨G', fun r hr => ?_, ?_⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
      rfl
    · change {w | ∃ a ∈ G.axioms, Relation.ReflTransGen (G'.Step .external) a w} = _
      rw [hstep]
      rfl

/-- **Theorem 3.2** (`ECC(k) ⊆ ECC(k')` for `k ≤ k'`) [EhrenfeuchtPaunRozenberg1997]. -/
theorem IsContextualLanguage.boundedChoice_mono {k k' : ℕ} (hk : k ≤ k') {L : _root_.Language T}
    (h : IsContextualLanguage .external (IsBoundedChoiceSelector k) L) :
    IsContextualLanguage .external (IsBoundedChoiceSelector k') L :=
  h.mono_family fun _ hS => hS.mono hk

/-- **Theorem 3.2** (`ECC(∞) ⊆ ECC(REG)`) [EhrenfeuchtPaunRozenberg1997]: bounded choice
selectors are regular. -/
theorem IsContextualLanguage.isRegular_of_boundedChoice {m : ContextualMode} {k : ℕ}
    {L : _root_.Language T} (h : IsContextualLanguage m (IsBoundedChoiceSelector k) L) :
    IsContextualLanguage m _root_.Language.IsRegular L :=
  h.mono_family fun _ hS => hS.isRegular

namespace Language

/-- The grammar `({a, b}, {({(λ, a)}, $a), ({(λ, b)}, $b)})` of depth `1`, generating `a⁺ ∪ b⁺`:
a word ending with a letter may be prolonged by that letter. -/
def plusUnionGrammar (a b : T) : ContextualGrammar T :=
  ⟨[[a], [b]], [⟨prefixSuffix [] [a], ⟨[], [a]⟩⟩, ⟨prefixSuffix [] [b], ⟨[], [b]⟩⟩]⟩

private theorem append_mem_plusUnion {a b c : T} {x m : List T}
    (hx : x ∈ positivePower a + positivePower b) (hm : x = [] ++ m ++ [c]) :
    x ++ [c] ∈ positivePower a + positivePower b := by
  have extend {d : T} (hd : x ∈ positivePower d) : x ++ [c] ∈ positivePower d := by
    obtain ⟨n, hn⟩ := hd
    have hc := congrArg List.getLast? (hn.symm.trans hm)
    rw [List.replicate_succ', List.getLast?_concat, List.getLast?_concat] at hc
    obtain rfl := Option.some.inj hc
    exact ⟨n + 1, by rw [hn, List.replicate_succ' (n := n + 1)]⟩
  exact hx.elim (fun h => Or.inl (extend h)) (fun h => Or.inr (extend h))

theorem language_plusUnionGrammar (a b : T) :
    (plusUnionGrammar a b).language .external = (positivePower a + positivePower b) := by
  ext w
  constructor
  · intro hw
    refine (plusUnionGrammar a b).language_ind (fun u hu => ?_) (fun u v _ hstep ih => ?_) hw
    · simp only [plusUnionGrammar, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      exacts [.inl ⟨0, rfl⟩, .inr ⟨0, rfl⟩]
    · obtain ⟨r, hr, hu, rfl⟩ := hstep
      simp only [plusUnionGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨m, hm⟩ := hu
        simpa [WordContext.adjoin] using append_mem_plusUnion ih hm
      · obtain ⟨m, hm⟩ := hu
        simpa [WordContext.adjoin] using append_mem_plusUnion ih hm
  · intro hw
    have hpow : ∀ c ∈ [a, b], ∀ n, (plusUnionGrammar a b).Derives .external [c]
        (List.replicate (n + 1) c) := by
      intro c hc n
      induction n with
      | zero => exact .refl
      | succ n ih =>
        refine ih.tail ⟨⟨prefixSuffix [] [c], ⟨[], [c]⟩⟩, ?_, ⟨List.replicate n c, ?_⟩, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp [plusUnionGrammar]
        · simp [List.replicate_succ']
        · simp [WordContext.adjoin, List.replicate_succ' (n := n + 1)]
    rcases hw with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨[a], by simp [plusUnionGrammar], hpow a (by simp) n⟩
    · exact ⟨[b], by simp [plusUnionGrammar], hpow b (by simp) n⟩

/-- **Theorem 3.2** (`ECC(0) ⊊ ECC(1)`) [EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`, `a⁺ ∪ b⁺` is
generated with bounded choice of depth `1` but not of depth `0`. -/
theorem plusUnion_mem_boundedChoice_one_not_mem_zero {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (IsBoundedChoiceSelector 1) (positivePower a + positivePower b) ∧
      ¬ IsContextualLanguage .external (IsBoundedChoiceSelector 0)
        (positivePower a + positivePower b) := by
  refine ⟨⟨plusUnionGrammar a b, fun r hr => ?_, language_plusUnionGrammar a b⟩, fun h =>
    not_isContextualLanguage_withoutChoice_positivePower_add hab .external
      (isContextualLanguage_external_withoutChoice_iff_boundedChoice_zero.mpr h)⟩
  simp only [plusUnionGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨[([], [a])], by simp, by
      ext x
      exact ⟨fun h => ⟨_, List.mem_singleton_self _, h⟩,
        fun ⟨_, hd, h⟩ => by rw [List.mem_singleton.mp hd] at h; exact h⟩⟩
  · exact ⟨[([], [b])], by simp, by
      ext x
      exact ⟨fun h => ⟨_, List.mem_singleton_self _, h⟩,
        fun ⟨_, hd, h⟩ => by rw [List.mem_singleton.mp hd] at h; exact h⟩⟩

end Language

end Cslib
