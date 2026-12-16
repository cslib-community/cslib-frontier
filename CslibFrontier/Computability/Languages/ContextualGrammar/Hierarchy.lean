/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Hierarchy, length-gap, and separation results for contextual languages

Formalized directly in the Marcus contextual-grammar framework of
[Ehrenfeucht, Păun and Rozenberg][EhrenfeuchtPaunRozenberg1997] and [Marcus][Marcus1969]
(without claiming specific internal chapter theorem or section locators), this module builds on
the canonical `Cslib.ContextualGrammar` API (`ContextualGrammar`) to establish bounded-step
length growth, finite-selector collapse in external mode, and concrete generative-capacity,
separation, incomparability, and non-closure theorems over arbitrary alphabets.

## Main definitions

* `Cslib.ContextualGrammar.maxAxiomLength`, `Cslib.ContextualGrammar.maxContextLength`:
  maximum axiom and context lengths of a contextual grammar.
* `Cslib.Language.positivePower`: the language `{aⁿ | n ≥ 1}`.
* `Cslib.Language.balancedPower`: the language `{aⁿ bⁿ | n ≥ 1}`.
* `Cslib.Language.bracketedPower`: the language `{b aⁿ b | n ≥ 0}`.
* `Cslib.Language.powTwoPower`: the language `{a^(2ⁿ) | n ≥ 0}`.
* `Cslib.Language.binaryDyck`: the one-symbol Dyck language obtained by mapping Mathlib's
  `DyckWord` steps `U ↦ a`, `D ↦ b`.

## Main results

* **Bounded-step growth and finite selectors (`ECC(FIN) = FIN`):**
  * `Cslib.ContextualGrammar.exists_strict_step_of_mem_language_notMem_axioms`,
    `Cslib.ContextualGrammar.exists_mem_length_lt_and_le_add`,
    `Cslib.ContextualGrammar.exists_mem_length_between`: bounded-step length growth in both modes.
  * `Cslib.ContextualGrammar.finite_language_external_of_finite_selectors`,
    `Cslib.IsContextualLanguage.external_finite_iff`: external contextual grammars with finite
    selectors generate exactly the finite languages (`ECC(FIN) = FIN`).
* **Regularity vs. contextual families (REG vs. EC, IC, ECC, ICC(FIN)):**
  * `Cslib.Language.not_isRegular_balancedPower`,
    `Cslib.Language.isContextualLanguage_external_withoutChoice_balancedPower`,
    `Cslib.Language.isContextualLanguage_internal_finite_balancedPower`: `{aⁿ bⁿ | n ≥ 1}` is
    non-regular yet lies in `EC` and `ICC(FIN)` (so `FIN ⊂ ICC(FIN)`, contrasting with
    `ECC(FIN) = FIN`).
  * `Cslib.Language.isRegular_bracketedPower`,
    `Cslib.Language.not_isContextualLanguage_external_bracketedPower`,
    `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_bracketedPower`,
    `Cslib.Language.isContextualLanguage_internal_finite_bracketedPower`: `{b aⁿ b | n ≥ 0}` is
    regular and lies in `ICC(FIN)` yet lies outside `ECC` and `IC` (`REG ⊈ ECC`, `EC ⊂ CF`,
    `REG` incomparable with `EC`).
* **External vs. internal incomparability:**
  * `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_balancedPower`:
    `{aⁿ bⁿ | n ≥ 1} ∈ EC \ IC`.
  * `Cslib.Language.mem_binaryDyck_iff`,
    `Cslib.Language.isContextualLanguage_internal_withoutChoice_binaryDyck`,
    `Cslib.Language.not_isRegular_binaryDyck`,
    `Cslib.Language.not_isContextualLanguage_external_withoutChoice_binaryDyck`: `binaryDyck a b`
    lies in `IC \ (REG ∪ EC)`.
  * `Cslib.Language.isContextualLanguage_external_regular_positivePower_add_balancedPower`,
    `Cslib.Language.not_isContextualLanguage_internal_positivePower_add_balancedPower`:
    `a⁺ ∪ {aⁿ bⁿ | n ≥ 1} ∈ ECC(REG) \ ICC`, separating ECC(REG)/ECC from ICC(REG)/ICC.
* **Non-closure under union:**
  * `Cslib.Language.not_isContextualLanguage_withoutChoice_positivePower_add`: neither EC nor
    IC is closed under union (`a⁺` and `b⁺` lie in both, while `a⁺ ∪ b⁺` lies in neither).
  * `a⁺ ∪ {aⁿ bⁿ | n ≥ 1} ∉ ICC` shows ICC(FIN), ICC(REG), and ICC are not closed under
    union.
* **Bounded-step gap obstruction:**
  * `Cslib.Language.not_isContextualLanguage_powTwoPower`: `{a^(2ⁿ) | n ≥ 0} ∉ ECC ∪ ICC`.

## References

* [A. Ehrenfeucht, G. Păun and G. Rozenberg, *Contextual Grammars and Formal
  Languages*][EhrenfeuchtPaunRozenberg1997]
* [S. Marcus, *Contextual Grammars*][Marcus1969]
-/

public section

namespace Cslib

/-! ### Bounded-step growth and finite selectors -/

namespace ContextualGrammar

variable {T : Type*} (G : ContextualGrammar T)

/-- Maximum length of an axiom word in `G` (or `0` if `G.axioms` is empty). -/
@[expose] def maxAxiomLength : ℕ :=
  (G.axioms.map List.length).foldr max 0

/-- Maximum combined context length `|c.left| + |c.right|` among rules of `G` (or `0` if `G.rules`
is empty). -/
@[expose] def maxContextLength : ℕ :=
  (G.rules.map fun r => r.context.left.length + r.context.right.length).foldr max 0

variable {G}

/-- Every axiom word has length at most `G.maxAxiomLength`. -/
theorem length_le_maxAxiomLength {a : List T} (ha : a ∈ G.axioms) :
    a.length ≤ G.maxAxiomLength :=
  (List.foldr_map_max_le_iff List.length).mp le_rfl a ha

/-- Every rule's combined context length is at most `G.maxContextLength`. -/
theorem context_length_le_maxContextLength {r : ContextualRule T} (hr : r ∈ G.rules) :
    r.context.left.length + r.context.right.length ≤ G.maxContextLength :=
  (List.foldr_map_max_le_iff fun r : ContextualRule T =>
    r.context.left.length + r.context.right.length).mp le_rfl r hr

/-- A derivation step that preserves word length must leave the word unchanged. -/
theorem eq_of_step_length_eq {m : ContextualMode} {u v : List T}
    (h : G.Step m u v) (hlen : u.length = v.length) : u = v := by
  have hint : G.InternalStep u v := match m, h with
    | .external, h => h.internalStep
    | .internal, h => h
  obtain ⟨p, x, s, rfl, r, -, -, rfl⟩ := G.internalStep_iff.mp hint
  simp only [WordContext.adjoin, List.length_append] at hlen
  have hl : r.context.left = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hr : r.context.right = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [WordContext.adjoin, hl, hr]

/-- Every derivation step increases word length by at most `G.maxContextLength`. -/
theorem length_le_add_maxContextLength_of_step {m : ContextualMode} {u v : List T}
    (h : G.Step m u v) : v.length ≤ u.length + G.maxContextLength := by
  have hint : G.InternalStep u v := match m, h with
    | .external, h => h.internalStep
    | .internal, h => h
  obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hint
  have hle := context_length_le_maxContextLength hr
  simp only [WordContext.adjoin, List.length_append]
  omega

/-- Every word in `G.language m` that is not an axiom is obtained by a strictly length-increasing
step from a shorter word in `G.language m`. -/
theorem exists_strict_step_of_mem_language_notMem_axioms {m : ContextualMode} {w : List T}
    (hw : w ∈ G.language m) (hnot : w ∉ G.axioms) :
    ∃ w' ∈ G.language m, G.Step m w' w ∧ w'.length < w.length := by
  obtain ⟨a, ha, hder⟩ := hw
  induction hder with
  | refl => exact absurd ha hnot
  | @tail u v huv hstep ih =>
    by_cases huv_eq : u = v
    · subst huv_eq
      exact ih hnot
    · exact ⟨u, ⟨a, ha, huv⟩, hstep,
        Nat.lt_of_le_of_ne (G.length_le_of_step hstep) fun hlen =>
          huv_eq (eq_of_step_length_eq hstep hlen)⟩

private theorem exists_strict_step_of_maxAxiomLength_lt {m : ContextualMode} {w : List T}
    (hw : w ∈ G.language m) (hgt : G.maxAxiomLength < w.length) :
    ∃ w' ∈ G.language m, G.Step m w' w ∧ w'.length < w.length :=
  exists_strict_step_of_mem_language_notMem_axioms hw fun ha =>
    not_lt_of_ge (length_le_maxAxiomLength ha) hgt

/-- Bounded-step growth: every word in `G.language m` longer than all axioms has a strictly
shorter word in `G.language m` within `G.maxContextLength`. -/
theorem exists_mem_length_lt_and_le_add {m : ContextualMode} {w : List T}
    (hw : w ∈ G.language m) (hgt : G.maxAxiomLength < w.length) :
    ∃ w' ∈ G.language m, w'.length < w.length ∧ w.length ≤ w'.length + G.maxContextLength := by
  obtain ⟨w', hw', hstep, hlt⟩ := exists_strict_step_of_maxAxiomLength_lt hw hgt
  exact ⟨w', hw', hlt, length_le_add_maxContextLength_of_step hstep⟩

/-- No arbitrary length gaps: if `G.language m` contains a word longer than
`N ≥ G.maxAxiomLength`, then it contains a word of length in `(N, N + G.maxContextLength]`. -/
theorem exists_mem_length_between {m : ContextualMode} {N : ℕ}
    (hN : G.maxAxiomLength ≤ N) (hu : ∃ u ∈ G.language m, N < u.length) :
    ∃ w ∈ G.language m, N < w.length ∧ w.length ≤ N + G.maxContextLength := by
  classical
  have hex : ∃ k, ∃ u ∈ G.language m, N < k ∧ u.length = k :=
    let ⟨u, huL, huN⟩ := hu
    ⟨u.length, u, huL, huN, rfl⟩
  let k := Nat.find hex
  obtain ⟨w, hwL, hkN, hwk⟩ := Nat.find_spec hex
  obtain ⟨w', hw'L, hw'lt, hstep⟩ :=
    exists_mem_length_lt_and_le_add hwL (lt_of_le_of_lt hN (hwk ▸ hkN))
  have hw'le : w'.length ≤ N := by
    by_contra hgt
    exact Nat.find_min hex (hwk ▸ hw'lt) ⟨w', hw'L, Nat.lt_of_not_le hgt, rfl⟩
  exact ⟨w, hwL, hwk ▸ hkN, by omega⟩

/-- An external contextual grammar whose selectors are all finite generates a finite language. -/
theorem finite_language_external_of_finite_selectors
    (hfin : G.HasSelectorFamily (Set.Finite (α := List T))) :
    Set.Finite (G.language .external : Set (List T)) := by
  let S : Set (List T) :=
    {w | w ∈ G.axioms} ∪
      ⋃ r ∈ {r | r ∈ G.rules}, r.context.adjoin '' (r.selector : Set (List T))
  have hS : S.Finite :=
    G.axioms.finite_toSet.union
      (Set.Finite.biUnion G.rules.finite_toSet fun r hr => (hfin r hr).image r.context.adjoin)
  refine hS.subset fun w hw => ?_
  obtain ⟨a, ha, hder⟩ := hw
  rcases Relation.ReflTransGen.cases_tail hder with rfl | ⟨u, -, hstep⟩
  · exact .inl ha
  · obtain ⟨r, hr, hsel, rfl⟩ := hstep
    exact .inr (Set.mem_biUnion hr ⟨u, hsel, rfl⟩)

end ContextualGrammar

/-- External contextual grammars with finite selectors generate exactly the finite languages
(`ECC(FIN) = FIN`). -/
theorem IsContextualLanguage.external_finite_iff {T : Type*} {L : _root_.Language T} :
    IsContextualLanguage .external (Set.Finite (α := List T)) L ↔ Set.Finite (L : Set (List T)) :=
  ⟨fun ⟨_, hfin, hL⟩ => hL ▸ ContextualGrammar.finite_language_external_of_finite_selectors hfin,
    IsContextualLanguage.of_finite⟩

/-! ### Benchmark languages and hierarchy separations -/

namespace Language

open scoped Computability

variable {T : Type*}

/-- The language `{aⁿ | n ≥ 1}` of nonempty repetitions of a letter `a`. -/
@[expose] def positivePower (a : T) : _root_.Language T :=
  {w | ∃ n, w = List.replicate (n + 1) a}

/-- The language `{aⁿ bⁿ | n ≥ 1}` of equal nonempty powers of `a` and `b`. -/
@[expose] def balancedPower (a b : T) : _root_.Language T :=
  {w | ∃ n, w = List.replicate (n + 1) a ++ List.replicate (n + 1) b}

/-- The language `{b aⁿ b | n ≥ 0}` of repetitions of `a` bracketed by `b` at both ends. -/
@[expose] def bracketedPower (a b : T) : _root_.Language T :=
  {w | ∃ n, w = b :: List.replicate n a ++ [b]}

/-- The language `{a^(2ⁿ) | n ≥ 0}` of power-of-two repetitions of `a`. -/
@[expose] def powTwoPower (a : T) : _root_.Language T :=
  {w | ∃ n, w = List.replicate (2 ^ n) a}

/-- The one-symbol Dyck language over opening letter `a` and closing letter `b`, obtained by
mapping Mathlib's `DyckWord` steps `U ↦ a`, `D ↦ b`. -/
@[expose] def binaryDyck (a b : T) : _root_.Language T :=
  {w | ∃ d : DyckWord, w = d.toList.map fun | .U => a | .D => b}

/-- The empty word belongs to `binaryDyck a b`. -/
theorem nil_mem_binaryDyck (a b : T) : [] ∈ binaryDyck a b :=
  ⟨0, rfl⟩

/-- `binaryDyck a b` is closed under concatenation. -/
theorem append_mem_binaryDyck {a b : T} {u v : List T}
    (hu : u ∈ binaryDyck a b) (hv : v ∈ binaryDyck a b) : u ++ v ∈ binaryDyck a b := by
  obtain ⟨d₁, rfl⟩ := hu
  obtain ⟨d₂, rfl⟩ := hv
  exact ⟨d₁ + d₂, by simp [HAdd.hAdd, Add.add]⟩

/-- Every nested pair `aⁿ bⁿ` belongs to `binaryDyck a b`. -/
theorem replicate_append_replicate_mem_binaryDyck (a b : T) (n : ℕ) :
    List.replicate n a ++ List.replicate n b ∈ binaryDyck a b := by
  induction n with
  | zero => exact nil_mem_binaryDyck a b
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d.nest, ?_⟩
    simp only [DyckWord.nest, List.map_append, List.map_singleton, ← hd]
    rw [List.replicate_succ (a := a), List.replicate_succ' (a := b)]
    simp [List.append_assoc]

/-! ### Shared helpers -/

private theorem wrap_balanced (a b : T) (n : ℕ) :
    [a] ++ (List.replicate (n + 1) a ++ List.replicate (n + 1) b) ++ [b] =
      List.replicate (n + 2) a ++ List.replicate (n + 2) b := by
  rw [show n + 2 = (n + 1) + 1 from rfl, List.replicate_succ (n := n + 1) (a := a),
    List.replicate_succ' (n := n + 1) (a := b)]
  simp [List.append_assoc]

private theorem exists_pos_rule_of_infinite {G : ContextualGrammar T} {m : ContextualMode}
    (hinf : Set.Infinite (G.language m : Set (List T))) :
    ∃ r ∈ G.rules, 0 < r.context.left.length + r.context.right.length := by
  by_contra h
  push Not at h
  have hK : G.maxContextLength = 0 := Nat.eq_zero_of_le_zero <|
    (List.foldr_map_max_le_iff fun r : ContextualRule T =>
      r.context.left.length + r.context.right.length).mpr h
  refine hinf (G.axioms.finite_toSet.subset fun w hw => ?_)
  refine G.language_ind (fun _ ha => ha) (fun u v _ hstep ih => ?_) hw
  have h1 := G.length_le_of_step hstep
  have h2 := ContextualGrammar.length_le_add_maxContextLength_of_step hstep
  exact ContextualGrammar.eq_of_step_length_eq hstep (by omega) ▸ ih

private theorem insert_replicate_eq {a : T} {n : ℕ} {x₁ x₂ x₃ : List T} {c : WordContext T}
    (hx : x₁ ++ x₂ ++ x₃ = List.replicate n a) (hcl : ∀ z ∈ c.left, z = a)
    (hcr : ∀ z ∈ c.right, z = a) :
    x₁ ++ c.adjoin x₂ ++ x₃ = List.replicate (n + (c.left.length + c.right.length)) a := by
  have hlen : (x₁ ++ c.adjoin x₂ ++ x₃).length = n + (c.left.length + c.right.length) := by
    have := congrArg List.length hx
    simp only [List.length_append, List.length_replicate] at this
    simp only [WordContext.adjoin, List.length_append]
    omega
  refine List.eq_replicate_iff.mpr ⟨hlen, fun x hxmem => ?_⟩
  simp only [WordContext.adjoin, List.mem_append] at hxmem
  rcases hxmem with ((h1 | (hl | h2) | hr) | h3)
  · exact List.eq_of_mem_replicate (by rw [← hx]; simp [h1])
  · exact hcl x hl
  · exact List.eq_of_mem_replicate (by rw [← hx]; simp [h2])
  · exact hcr x hr
  · exact List.eq_of_mem_replicate (by rw [← hx]; simp [h3])

/-! ### Regularity of `positivePower` and `bracketedPower` -/

/-- The language `a⁺` is regular. -/
theorem isRegular_positivePower (a : T) : (positivePower a).IsRegular := by
  let A : _root_.Language T := {w | ∀ x ∈ w, x = a}
  have heq : positivePower a = ({[a]} : _root_.Language T) * A := by
    ext w
    rw [_root_.Language.mem_mul]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨[a], rfl, List.replicate n a, fun _ hx => (List.mem_replicate.mp hx).2,
        by rw [List.replicate_succ, List.singleton_append]⟩
    · rintro ⟨_, hx, y, hy, rfl⟩
      rw [show _ = [a] from hx]
      exact ⟨y.length, by rw [List.replicate_succ, List.singleton_append,
        ← List.eq_replicate_iff.mpr ⟨rfl, hy⟩]⟩
  rw [heq]
  exact IsRegular.mul (IsRegular.char a) (IsRegular.setOf_forall_mem (· = a))

/-- The language `a⁺` is generated without choice in either derivation mode. -/
theorem isContextualLanguage_withoutChoice_positivePower (a : T) (m : ContextualMode) :
    IsContextualLanguage m (· = ⊤) (positivePower a) := by
  let G := ContextualGrammar.withoutChoice [[a]] [⟨[a], []⟩]
  refine ⟨G, ContextualGrammar.hasSelectorFamily_withoutChoice _ _, ?_⟩
  ext w
  constructor
  · intro hw
    refine G.language_ind
      (fun u hu => ⟨0, by simpa [G, ContextualGrammar.withoutChoice] using hu⟩)
      (fun u v _ hstep ih => ?_) hw
    obtain ⟨n, hn⟩ := ih
    cases m with
    | external =>
      obtain ⟨r, hr, -, rfl⟩ := hstep
      simp only [G, ContextualGrammar.withoutChoice, List.map_singleton, List.mem_singleton] at hr
      subst hr
      exact ⟨n + 1, by simp [ContextualRule.unrestricted, WordContext.adjoin, hn,
        List.replicate_succ]⟩
    | internal =>
      obtain ⟨p, x, s, hu, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
      simp only [G, ContextualGrammar.withoutChoice, List.map_singleton, List.mem_singleton] at hr
      subst hr
      exact ⟨n + 1, by simpa [ContextualRule.unrestricted] using
        insert_replicate_eq (c := ⟨[a], []⟩) (hu.symm.trans hn) (by simp) (by simp)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨[a], List.mem_singleton_self _, ?_⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have hext : G.ExternalStep (List.replicate (n + 1) a) (List.replicate (n + 2) a) :=
        ⟨ContextualRule.unrestricted ⟨[a], []⟩, List.mem_singleton_self _, trivial,
          by simp [ContextualRule.unrestricted, WordContext.adjoin, List.replicate_succ]⟩
      cases m with
      | external => exact ih.tail hext
      | internal => exact ih.tail hext.internalStep

/-- The language `{b aⁿ b | n ≥ 0}` is regular. -/
theorem isRegular_bracketedPower (a b : T) : (bracketedPower a b).IsRegular := by
  let A : _root_.Language T := {w | ∀ x ∈ w, x = a}
  have heq : bracketedPower a b =
      ({[b]} : _root_.Language T) * (A * ({[b]} : _root_.Language T)) := by
    ext w
    simp only [_root_.Language.mem_mul]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨[b], rfl, List.replicate n a ++ [b],
        ⟨List.replicate n a, fun _ hx => (List.mem_replicate.mp hx).2, [b], rfl, rfl⟩, rfl⟩
    · rintro ⟨_, hx, _, ⟨u, hu, _, hv, rfl⟩, rfl⟩
      rw [show _ = [b] from hx, show _ = [b] from hv]
      exact ⟨u.length, by simp [← List.eq_replicate_iff.mpr ⟨rfl, hu⟩]⟩
  rw [heq]
  exact IsRegular.mul (IsRegular.char b)
    (IsRegular.mul (IsRegular.setOf_forall_mem (· = a)) (IsRegular.char b))

/-! ### `balancedPower` (`{aⁿ bⁿ | n ≥ 1}`): in `EC ∩ ICC(FIN)`, outside `REG ∪ IC` -/

/-- `{aⁿ bⁿ | n ≥ 1}` is generated by an external contextual grammar without choice (`∈ EC`). -/
theorem isContextualLanguage_external_withoutChoice_balancedPower (a b : T) :
    IsContextualLanguage .external (· = ⊤) (balancedPower a b) := by
  let G := ContextualGrammar.withoutChoice [[a, b]] [⟨[a], [b]⟩]
  refine ⟨G, ContextualGrammar.hasSelectorFamily_withoutChoice _ _, ?_⟩
  ext w
  constructor
  · intro hw
    refine G.language_ind
      (fun u hu => ⟨0, by simpa [G, ContextualGrammar.withoutChoice] using hu⟩)
      (fun u v _ hstep ih => ?_) hw
    obtain ⟨r, hr, -, rfl⟩ := hstep
    simp only [G, ContextualGrammar.withoutChoice, List.map_singleton, List.mem_singleton] at hr
    subst hr
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, wrap_balanced a b n⟩
  · rintro ⟨n, rfl⟩
    refine ⟨[a, b], List.mem_singleton_self _, ?_⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      exact ih.tail ⟨ContextualRule.unrestricted ⟨[a], [b]⟩, List.mem_singleton_self _, trivial,
        (wrap_balanced a b n).symm⟩

/-- The internal grammar `({ab}, {({ab}, a$b)})`, which generates `{aⁿ bⁿ | n ≥ 1}`. -/
@[expose] def balancedPowerGrammar (a b : T) : ContextualGrammar T :=
  ⟨[[a, b]], [⟨{[a, b]}, ⟨[a], [b]⟩⟩]⟩

/-- The grammar `balancedPowerGrammar a b` generates `{aⁿ bⁿ | n ≥ 1}` internally. -/
theorem language_balancedPowerGrammar (a b : T) :
    (balancedPowerGrammar a b).language .internal = balancedPower a b := by
  let G : ContextualGrammar T := balancedPowerGrammar a b
  have hmid (n : ℕ) : List.replicate n a ++ ([a] ++ [a, b] ++ [b]) ++ List.replicate n b =
      List.replicate (n + 2) a ++ List.replicate (n + 2) b := by
    rw [List.replicate_add (m := n) (n := 2), show n + 2 = 2 + n by omega,
      List.replicate_add (m := 2) (n := n)]
    simp [List.append_assoc]
  ext w
  constructor
  · intro hw
    refine G.language_ind (fun u hu => ⟨0, by simpa [G, balancedPowerGrammar] using hu⟩)
      (fun u v _ hstep ih => ?_) hw
    obtain ⟨p, x, s, hu, r, hr, hsel, rfl⟩ := G.internalStep_iff.mp hstep
    obtain rfl : r = ⟨{[a, b]}, ⟨[a], [b]⟩⟩ := List.mem_singleton.mp hr
    obtain rfl : x = [a, b] := hsel
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    by_cases hab : a = b
    · subst hab
      have hrep : p ++ [a, a] ++ s = List.replicate ((n + 1) + (n + 1)) a := by
        rw [← hu, hn, ← List.replicate_add]
      simpa [← List.replicate_add, show n + 1 + (n + 1) + (1 + 1) = n + 2 + (n + 2) by omega]
        using insert_replicate_eq (c := ⟨[a], [a]⟩) hrep (by simp) (by simp)
    · have hsplit : (p ++ [a]) ++ (b :: s) =
          List.replicate (n + 1) a ++ List.replicate (n + 1) b := by
        simpa [List.append_assoc] using hu.symm.trans hn
      rcases List.append_eq_append_iff.mp hsplit with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
      · cases c with
        | nil =>
          rw [List.append_nil, List.replicate_succ'] at hc1
          rw [List.nil_append, List.replicate_succ] at hc2
          rw [(List.append_cancel_right hc1).symm, (List.cons.inj hc2).2]
          exact hmid n
        | cons z zs =>
          exact absurd
            ((List.eq_of_mem_replicate (by rw [hc1]; simp)).symm.trans (List.cons.inj hc2).1.symm)
            hab
      · cases c using List.reverseRecOn with
        | nil =>
          rw [List.append_nil, List.replicate_succ'] at hc1
          rw [List.nil_append, List.replicate_succ] at hc2
          rw [List.append_cancel_right hc1, (List.cons.inj hc2).2.symm]
          exact hmid n
        | append_singleton zs z =>
          have hl := congrArg List.getLast? hc1
          simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq] at hl
          exact absurd (hl.trans (List.eq_of_mem_replicate (by rw [hc2]; simp))) hab
  · rintro ⟨n, rfl⟩
    refine ⟨[a, b], List.mem_singleton_self _, ?_⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine ih.tail (G.internalStep_iff.mpr
        ⟨List.replicate n a, [a, b], List.replicate n b, ?_,
          _, List.mem_singleton_self _, rfl, (hmid n).symm⟩)
      rw [List.replicate_succ', List.replicate_succ]
      simp [List.append_assoc]

/-- `{aⁿ bⁿ | n ≥ 1}` is generated by an internal contextual grammar with finite choice
(`∈ ICC(FIN)`). Together with `IsContextualLanguage.external_finite_iff` this shows
`ECC(FIN) = FIN ⊂ ICC(FIN)`. -/
theorem isContextualLanguage_internal_finite_balancedPower (a b : T) :
    IsContextualLanguage .internal (Set.Finite (α := List T)) (balancedPower a b) :=
  ⟨balancedPowerGrammar a b, fun _ hr =>
    (List.mem_singleton.mp hr).symm ▸ Set.finite_singleton [a, b],
    language_balancedPowerGrammar a b⟩

/-- `{aⁿ bⁿ | n ≥ 1}` is not regular when `a ≠ b`. -/
theorem not_isRegular_balancedPower {a b : T} (hab : a ≠ b) :
    ¬ (balancedPower a b).IsRegular :=
  IsRegular.not_of_distinguishing
    (fun n => List.replicate (n + 1) a) (fun n => List.replicate (n + 1) b)
    (fun k => ⟨k, rfl⟩)
    (fun k j hkj ⟨m, hm⟩ => by
      rw [List.replicate_succ (n := k) (a := b), List.replicate_succ (n := m) (a := b)] at hm
      obtain ⟨h1, h2⟩ := (List.append_cons_inj_of_notMem_prefix
        (by simp [hab.symm]) (by simp [hab.symm])).mp hm
      have hl1 := congrArg List.length h1
      have hl2 := congrArg List.length h2
      simp only [List.length_replicate] at hl1 hl2
      omega)

/-- `{aⁿ bⁿ | n ≥ 1}` cannot be generated by an internal contextual grammar without choice
(`EC ⊈ IC`). -/
theorem not_isContextualLanguage_internal_withoutChoice_balancedPower {a b : T} (hab : a ≠ b) :
    ¬ IsContextualLanguage .internal (· = ⊤) (balancedPower a b) := by
  rintro ⟨G, hno, hGL⟩
  have hinf : Set.Infinite (G.language .internal : Set (List T)) := by
    rw [hGL]
    exact Set.infinite_of_injective_forall_mem
      (f := fun n => List.replicate (n + 1) a ++ List.replicate (n + 1) b)
      (fun m n h => by
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_replicate] at hlen
        omega)
      (fun n => ⟨n, rfl⟩)
  obtain ⟨r, hr, hpos⟩ := exists_pos_rule_of_infinite hinf
  have hab_mem : [a, b] ∈ G.language .internal := hGL ▸ ⟨0, rfl⟩
  have hsel : [] ∈ r.selector := (hno r hr).symm ▸ trivial
  have hback : [a, b] ++ (r.context.left ++ r.context.right) ∈ balancedPower a b := by
    rw [← hGL]
    exact G.mem_language_of_step hab_mem
      (G.internalStep_iff.mpr ⟨[a, b], [], [], by simp, r, hr, hsel, by simp [WordContext.adjoin]⟩)
  obtain ⟨n₂, hn₂⟩ := hback
  have hlen2 := congrArg List.length hn₂
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hlen2
  have hn₂_pos : 1 ≤ n₂ := by omega
  have h1 : ([a, b] ++ (r.context.left ++ r.context.right))[1]? = some b := rfl
  have h2 : (List.replicate (n₂ + 1) a ++ List.replicate (n₂ + 1) b)[1]? = some a := by
    rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
    simp [show 1 < n₂ + 1 by omega]
  rw [hn₂] at h1
  exact hab (Option.some.inj (h2.symm.trans h1))

/-! ### `bracketedPower` (`{b aⁿ b | n ≥ 0}`): in `REG ∩ ICC(FIN)`, outside `ECC ∪ IC` -/

/-- `{b aⁿ b | n ≥ 0}` is generated by an internal contextual grammar with finite selectors
(`∈ ICC(FIN)`). -/
theorem isContextualLanguage_internal_finite_bracketedPower (a b : T) :
    IsContextualLanguage .internal (Set.Finite (α := List T)) (bracketedPower a b) := by
  let G : ContextualGrammar T := ⟨[[b, b], [b, a, b]], [⟨{[a]}, ⟨[a], []⟩⟩]⟩
  refine ⟨G, fun r hr =>
    (List.mem_singleton.mp hr).symm ▸ Set.finite_singleton [a], ?_⟩
  ext w
  constructor
  · intro hw
    refine G.language_ind (fun u hu => by
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩)
      (fun u v _ hstep ih => ?_) hw
    obtain ⟨p, x, s, hu, r, hr, hsel, rfl⟩ := G.internalStep_iff.mp hstep
    obtain rfl : r = ⟨{[a]}, ⟨[a], []⟩⟩ := List.mem_singleton.mp hr
    obtain rfl : x = [a] := hsel
    obtain ⟨n, hn⟩ := ih
    have hxb : b :: List.replicate n a ++ [b] = p ++ [a] ++ s := hn.symm.trans hu
    refine ⟨n + 1, ?_⟩
    by_cases hab : a = b
    · subst hab
      have hrep0 : p ++ [a] ++ s = List.replicate (n + 2) a := by
        rw [← hxb, List.cons_append, ← List.replicate_succ', ← List.replicate_succ]
      simpa only [WordContext.adjoin, List.append_nil, List.cons_append, List.length_singleton,
        List.length_nil, add_zero, ← List.replicate_succ', ← List.replicate_succ] using
        insert_replicate_eq (c := ⟨[a], []⟩) hrep0 (by simp) (by simp)
    · cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxb
        exact (hab hxb.1.symm).elim
      | cons y ys =>
        obtain ⟨rfl, htail⟩ : b = y ∧ List.replicate n a ++ [b] = ys ++ [a] ++ s := by
          simpa only [List.cons_append, List.cons.injEq] using hxb
        cases s using List.reverseRecOn with
        | nil =>
          have hlast : List.replicate n a = ys ∧ b = a := by simpa using htail
          exact (hab hlast.2.symm).elim
        | append_singleton zs z =>
          have ⟨hmid, hlast⟩ : List.replicate n a = ys ++ [a] ++ zs ∧ b = z := by
            simpa [← List.append_assoc] using htail
          subst hlast
          simpa only [WordContext.adjoin, List.append_nil, List.cons_append, List.append_assoc,
            List.length_singleton, List.length_nil, add_zero] using
            congrArg (fun l => b :: l ++ [b])
              (insert_replicate_eq (c := ⟨[a], []⟩) hmid.symm (by simp) (by simp))
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact G.mem_language_of_mem_axioms List.mem_cons_self
    | succ n =>
      refine ⟨[b, a, b], List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      induction n with
      | zero => exact .refl
      | succ n ih =>
        refine ih.tail (G.internalStep_iff.mpr
          ⟨[b], [a], List.replicate n a ++ [b], by simp [List.replicate_succ],
            _, List.mem_singleton_self _, rfl, by simp [WordContext.adjoin, List.replicate_succ]⟩)

/-- `{b aⁿ b | n ≥ 0}` cannot be generated by any external contextual grammar, even with
unrestricted choice (`REG ⊈ ECC`, `ICC(FIN) ⊈ ECC`). -/
theorem not_isContextualLanguage_external_bracketedPower {a b : T} (hab : a ≠ b) :
    ¬ IsContextualLanguage .external (fun _ => True) (bracketedPower a b) := by
  classical
  rintro ⟨G, -, hGL⟩
  let M := G.maxAxiomLength
  let W : List T := b :: List.replicate (M + 1) a ++ [b]
  have hW : W ∈ G.language .external := hGL ▸ ⟨M + 1, rfl⟩
  obtain ⟨w, hwL, hstep, hlt⟩ := G.exists_strict_step_of_maxAxiomLength_lt hW
    (by simp only [W, M, List.length_append, List.length_cons, List.length_replicate,
      List.length_nil]; omega)
  obtain ⟨r, -, -, hwrap⟩ := hstep
  obtain ⟨n, rfl⟩ := hGL ▸ hwL
  simp only [WordContext.adjoin] at hwrap
  have hcb := congrArg (List.count b) hwrap
  simp only [W, List.count_append, List.count_cons, List.count_nil,
    List.count_replicate, beq_self_eq_true, beq_iff_eq, hab, ↓reduceIte] at hcb
  have hcl : r.context.left = [] := by
    cases hl : r.context.left with
    | nil => rfl
    | cons x xs =>
      rw [hl] at hwrap
      have hhead := congrArg List.head? hwrap
      simp only [W, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      have : b ∈ r.context.left := by rw [hl, hhead]; exact List.mem_cons_self
      exact absurd (List.count_pos_iff.mpr this) (by omega)
  have hcr : r.context.right = [] := by
    cases hr : r.context.right using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x =>
      rw [hr] at hwrap
      have hlast := congrArg List.getLast? hwrap
      have hL : W.getLast? = some b := by
        rw [show W = (b :: List.replicate (M + 1) a) ++ [b] from rfl,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      rw [hL, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast
      have : b ∈ r.context.right := by
        rw [hr, hlast]; exact List.mem_append_right _ (List.mem_singleton_self x)
      exact absurd (List.count_pos_iff.mpr this) (by omega)
  have hlen := congrArg List.length hwrap
  simp only [hcl, hcr, List.nil_append, List.append_nil] at hlen
  omega

/-- `{b aⁿ b | n ≥ 0}` cannot be generated by an internal contextual grammar without choice
(`REG ⊈ IC`). -/
theorem not_isContextualLanguage_internal_withoutChoice_bracketedPower {a b : T} (hab : a ≠ b) :
    ¬ IsContextualLanguage .internal (· = ⊤) (bracketedPower a b) := by
  classical
  rintro ⟨G, hno, hGL⟩
  have hinf : Set.Infinite (G.language .internal : Set (List T)) := by
    rw [hGL]
    exact Set.infinite_of_injective_forall_mem
      (f := fun n => b :: List.replicate n a ++ [b])
      (fun m n h => by
        have := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_replicate,
          List.length_nil] at this
        omega)
      (fun n => ⟨n, rfl⟩)
  obtain ⟨r, hr, hpos⟩ := exists_pos_rule_of_infinite hinf
  have hbb : [b, b] ∈ G.language .internal := hGL ▸ ⟨0, rfl⟩
  have hsel : [] ∈ r.selector := (hno r hr).symm ▸ trivial
  have hfront : r.context.left ++ r.context.right ++ [b, b] ∈ bracketedPower a b := by
    rw [← hGL]
    exact G.mem_language_of_step hbb
      (G.internalStep_iff.mpr ⟨[], [], [b, b], rfl, r, hr, hsel, by simp [WordContext.adjoin]⟩)
  obtain ⟨n, hn⟩ := hfront
  have hcnt := congrArg (List.count b) hn
  simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate,
    beq_self_eq_true, hab, beq_iff_eq, ↓reduceIte] at hcnt
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < (r.context.left ++ r.context.right).length by simp; omega))
  rw [hxs] at hn
  have hhead := congrArg List.head? hn
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
  have hbmem : b ∈ r.context.left ++ r.context.right := by
    rw [hxs, ← hhead]
    exact List.mem_cons_self
  have hposb := List.count_pos_iff.mpr hbmem
  simp only [List.count_append] at hposb
  omega

/-! ### `binaryDyck` (one-symbol Dyck language): in `IC`, outside `REG ∪ EC` -/

/-- Prefix-balance characterization of `binaryDyck a b` when `a ≠ b`. -/
theorem mem_binaryDyck_iff [DecidableEq T] {a b : T} (hab : a ≠ b) {w : List T} :
    w ∈ binaryDyck a b ↔
      (∀ x ∈ w, x = a ∨ x = b) ∧ w.count a = w.count b ∧
        ∀ i, (w.take i).count b ≤ (w.take i).count a := by
  let enc : DyckStep → T | .U => a | .D => b
  have henc : Function.Injective enc := fun s₁ s₂ h => by
    cases s₁ <;> cases s₂ <;> simp [enc, hab, hab.symm] at h ⊢
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨fun x hx => ?_, ?_, fun i => ?_⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      cases s <;> simp
    · change (d.toList.map enc).count (enc .U) = (d.toList.map enc).count (enc .D)
      rw [List.count_map_of_injective d.toList enc henc .U,
        List.count_map_of_injective d.toList enc henc .D]
      exact d.count_U_eq_count_D
    · change ((d.toList.map enc).take i).count (enc .D) ≤
        ((d.toList.map enc).take i).count (enc .U)
      rw [← List.map_take, List.count_map_of_injective (d.toList.take i) enc henc .D,
        List.count_map_of_injective (d.toList.take i) enc henc .U]
      exact d.count_D_le_count_U i
  · rintro ⟨hlet, hcnt, hpref⟩
    let l : List DyckStep := w.map fun x => if x = a then .U else .D
    have hmap : l.map enc = w := by
      rw [List.map_map]
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id w)
      rcases hlet x hx with rfl | rfl
      · simp [enc]
      · simp [enc, hab.symm]
    have hcu (k : ℕ) : (l.take k).count .U = (w.take k).count a := by
      rw [show a = enc .U from rfl, ← List.count_map_of_injective _ _ henc, List.map_take, hmap]
    have hcd (k : ℕ) : (l.take k).count .D = (w.take k).count b := by
      rw [show b = enc .D from rfl, ← List.count_map_of_injective _ _ henc, List.map_take, hmap]
    refine ⟨⟨l, ?_, fun i => by rw [hcd, hcu]; exact hpref i⟩, hmap.symm⟩
    have hu := hcu l.length
    have hd := hcd l.length
    have hlen : w.length = l.length := by simp [l]
    rw [List.take_of_length_le le_rfl, List.take_of_length_le (by omega)] at hu hd
    omega

/-- Inserting a matched pair `(a, b)` around any contiguous subword preserves `binaryDyck a b`,
for arbitrary `a, b : T`. -/
theorem binaryDyck_insert_internal {a b : T} {x₁ x₂ x₃ : List T}
    (h : x₁ ++ x₂ ++ x₃ ∈ binaryDyck a b) :
    x₁ ++ [a] ++ x₂ ++ [b] ++ x₃ ∈ binaryDyck a b := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨y₁₂, y₃, h123, hy12, rfl⟩ := List.map_eq_append_iff.mp hd.symm
  obtain ⟨y₁, y₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hy12
  let d' : DyckWord :=
    ⟨y₁ ++ [DyckStep.U] ++ y₂ ++ [DyckStep.D] ++ y₃,
     by
       have hcnt := d.count_U_eq_count_D
       rw [h123] at hcnt
       simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
         reduceCtorEq, ↓reduceIte] at hcnt ⊢
       omega,
     fun i => by
       by_cases h1 : i ≤ y₁.length
       · have hL : (y₁ ++ [DyckStep.U] ++ y₂ ++ [DyckStep.D] ++ y₃).take i = y₁.take i := by
           rw [List.append_assoc, List.append_assoc, List.append_assoc,
             List.take_append_of_le_length h1]
         have hR : d.toList.take i = y₁.take i := by
           rw [h123, List.append_assoc, List.take_append_of_le_length h1]
         rw [hL, ← hR]
         exact d.count_D_le_count_U i
       · by_cases h2 : i ≤ y₁.length + 1 + y₂.length
         · have hle1 : i ≤ (y₁ ++ [DyckStep.U] ++ y₂).length := by
             simp only [List.length_append, List.length_singleton]; omega
           have hle2 : (y₁ ++ [DyckStep.U]).length ≤ i := by
             simp only [List.length_append, List.length_singleton]; omega
           have hL : (y₁ ++ [DyckStep.U] ++ y₂ ++ [DyckStep.D] ++ y₃).take i =
               y₁ ++ [DyckStep.U] ++ y₂.take (i - (y₁.length + 1)) := by
             rw [List.append_assoc (y₁ ++ [DyckStep.U] ++ y₂),
               List.take_append_of_le_length hle1, List.take_append,
               List.take_of_length_le hle2, List.length_append, List.length_singleton]
           have hR : d.toList.take (i - 1) = y₁ ++ y₂.take (i - 1 - y₁.length) := by
             rw [h123, List.take_append_of_le_length (by simp only [List.length_append]; omega),
               List.take_append, List.take_of_length_le (by omega)]
           have hle := d.count_D_le_count_U (i - 1)
           rw [hL, show i - (y₁.length + 1) = i - 1 - y₁.length by omega]
           rw [hR] at hle
           simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
             reduceCtorEq, ↓reduceIte] at hle ⊢
           omega
         · have hle3 : (y₁ ++ [DyckStep.U] ++ y₂ ++ [DyckStep.D]).length ≤ i := by
             simp only [List.length_append, List.length_singleton]; omega
           have hL : (y₁ ++ [DyckStep.U] ++ y₂ ++ [DyckStep.D] ++ y₃).take i =
               y₁ ++ [DyckStep.U] ++ y₂ ++ [DyckStep.D] ++
                 y₃.take (i - (y₁.length + 1 + y₂.length + 1)) := by
             rw [List.take_append, List.take_of_length_le hle3]
             simp only [List.length_append, List.length_singleton]
           have hR : d.toList.take (i - 2) =
               y₁ ++ y₂ ++ y₃.take (i - 2 - (y₁.length + y₂.length)) := by
             rw [h123, List.take_append,
               List.take_of_length_le (by simp only [List.length_append]; omega),
               List.length_append]
           have hle := d.count_D_le_count_U (i - 2)
           rw [hL, show i - (y₁.length + 1 + y₂.length + 1) =
             i - 2 - (y₁.length + y₂.length) by omega]
           rw [hR] at hle
           simp only [List.count_append, List.count_singleton, beq_self_eq_true, beq_iff_eq,
             reduceCtorEq, ↓reduceIte] at hle ⊢
           omega⟩
  exact ⟨d', by simp [d', List.append_assoc]⟩

/-- The one-symbol Dyck language is generated by an internal contextual grammar without choice
(`∈ IC`). -/
theorem isContextualLanguage_internal_withoutChoice_binaryDyck (a b : T) :
    IsContextualLanguage .internal (· = ⊤) (binaryDyck a b) := by
  let G := ContextualGrammar.withoutChoice [[]] [⟨[a], [b]⟩]
  let enc : DyckStep → T | .U => a | .D => b
  refine ⟨G, ContextualGrammar.hasSelectorFamily_withoutChoice _ _, ?_⟩
  ext w
  constructor
  · intro hw
    refine G.language_ind
      (fun u hu => by
        simp only [G, ContextualGrammar.withoutChoice, List.mem_singleton] at hu
        exact hu ▸ nil_mem_binaryDyck a b)
      (fun u v _ hstep ih => ?_) hw
    obtain ⟨p, x, s, hu, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
    simp only [G, ContextualGrammar.withoutChoice, List.map_singleton, List.mem_singleton] at hr
    subst hr
    simpa only [ContextualRule.unrestricted, WordContext.adjoin, List.append_assoc] using
      binaryDyck_insert_internal (hu ▸ ih)
  · rintro ⟨d, rfl⟩
    refine ⟨[], List.mem_singleton_self _, ?_⟩
    have hder : ∀ n (d : DyckWord), d.semilength = n →
        G.Derives .internal [] (d.toList.map enc) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro d hdn
        by_cases h0 : d = 0
        · subst h0; exact .refl
        · have h1 := ih d.insidePart.semilength (hdn ▸ DyckWord.semilength_insidePart_lt h0)
            d.insidePart rfl
          have h2 := ih d.outsidePart.semilength (hdn ▸ DyckWord.semilength_outsidePart_lt h0)
            d.outsidePart rfl
          have hstep : G.Derives .internal [] [a, b] :=
            Relation.ReflTransGen.single (G.internalStep_iff.mpr
              ⟨[], [], [], rfl, ContextualRule.unrestricted ⟨[a], [b]⟩,
                List.mem_singleton_self _, trivial, rfl⟩)
          have hwrap : G.Derives .internal [a, b] (a :: d.insidePart.toList.map enc ++ [b]) :=
            show Relation.ReflTransGen (PostCorrespondence.Rewrites _) _ _ by
              simpa [List.append_assoc] using
                PostCorrespondence.reflTransGen_rewrites_append_right
                  (PostCorrespondence.reflTransGen_rewrites_append_left h1 [a]) [b]
          have hcat : G.Derives .internal (a :: d.insidePart.toList.map enc ++ [b])
              (a :: d.insidePart.toList.map enc ++ [b] ++ d.outsidePart.toList.map enc) :=
            show Relation.ReflTransGen (PostCorrespondence.Rewrites _) _ _ by
              simpa [List.append_assoc] using
                PostCorrespondence.reflTransGen_rewrites_append_left h2
                  (a :: d.insidePart.toList.map enc ++ [b])
          have hdecomp : d.toList.map enc =
              a :: d.insidePart.toList.map enc ++ [b] ++ d.outsidePart.toList.map enc := by
            have hd' := congrArg (fun x : DyckWord => x.toList.map enc)
              (DyckWord.nest_insidePart_add_outsidePart h0)
            simpa [DyckWord.nest, HAdd.hAdd, Add.add, enc, List.append_assoc] using hd'.symm
          exact hdecomp ▸ (hstep.trans hwrap).trans hcat
    exact hder d.semilength d rfl

/-- The one-symbol Dyck language is not regular when `a ≠ b` (`IC ⊈ REG`). -/
theorem not_isRegular_binaryDyck {a b : T} (hab : a ≠ b) : ¬ (binaryDyck a b).IsRegular := by
  classical
  refine IsRegular.not_of_distinguishing
    (fun n => List.replicate n a) (fun n => List.replicate n b)
    (replicate_append_replicate_mem_binaryDyck a b) fun k j hkj hw => ?_
  have hcnt := ((mem_binaryDyck_iff hab).mp hw).2.1
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, beq_iff_eq,
    hab, hab.symm, ↓reduceIte, add_zero, zero_add] at hcnt
  omega

/-- The one-symbol Dyck language cannot be generated by an external contextual grammar without
choice (`IC ⊈ EC`). -/
theorem not_isContextualLanguage_external_withoutChoice_binaryDyck {a b : T} (hab : a ≠ b) :
    ¬ IsContextualLanguage .external (· = ⊤) (binaryDyck a b) := by
  classical
  rintro ⟨G, hno, hGL⟩
  let M := max G.maxAxiomLength G.maxContextLength
  let block : List T := List.replicate (M + 1) a ++ List.replicate (M + 1) b
  let W : List T := block ++ block
  have hW_mem : W ∈ G.language .external :=
    hGL ▸ append_mem_binaryDyck (replicate_append_replicate_mem_binaryDyck a b (M + 1))
      (replicate_append_replicate_mem_binaryDyck a b (M + 1))
  obtain ⟨w, hwL, hstep, hlt⟩ := G.exists_strict_step_of_maxAxiomLength_lt hW_mem
    (by simp only [W, block, List.length_append, List.length_replicate, M]; omega)
  obtain ⟨r, hr, -, hwrap⟩ := hstep
  simp only [WordContext.adjoin] at hwrap
  have hc_le : r.context.left.length + r.context.right.length ≤ M :=
    (ContextualGrammar.context_length_le_maxContextLength hr).trans (le_max_right _ _)
  have hcl_eq : r.context.left = List.replicate r.context.left.length a := by
    have ht := congrArg (List.take r.context.left.length) hwrap
    rw [List.append_assoc, List.take_left] at ht
    simp only [W, block, List.append_assoc] at ht
    rw [List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
      List.take_replicate, Nat.min_eq_left (by omega)] at ht
    exact ht.symm
  have hcr_eq : r.context.right = List.replicate r.context.right.length b := by
    have ht := congrArg (fun l => l.reverse.take r.context.right.length) hwrap
    simp only [W, block, List.reverse_append, List.reverse_replicate, List.append_assoc,
      List.take_left' (by simp : r.context.right.reverse.length = r.context.right.length)] at ht
    rw [List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
      List.take_replicate, Nat.min_eq_left (by omega)] at ht
    simpa only [List.reverse_reverse, List.reverse_replicate] using congrArg List.reverse ht.symm
  have hlr_dyck : r.context.left ++ r.context.right ∈ binaryDyck a b := by
    rw [← hGL]
    have hnil : [] ∈ G.language .external := hGL ▸ nil_mem_binaryDyck a b
    simpa [WordContext.adjoin] using G.mem_language_of_step hnil
      ⟨r, hr, (hno r hr).symm ▸ trivial, rfl⟩
  have hlr_eq_len : r.context.left.length = r.context.right.length := by
    have hcnt := ((mem_binaryDyck_iff hab).mp hlr_dyck).2.1
    rw [hcl_eq, hcr_eq] at hcnt
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, beq_iff_eq,
      hab, hab.symm, ↓reduceIte, add_zero, zero_add] at hcnt
    exact hcnt
  set p := r.context.left.length
  have hlenW := congrArg List.length hwrap
  simp only [W, block, List.length_append, List.length_replicate] at hlt hlenW
  have hp_pos : 0 < p := by omega
  have hw_take : w.take (2 * (M + 1) - p) =
      List.replicate (M + 1 - p) a ++ List.replicate (M + 1) b := by
    have h1 := congrArg (List.take (2 * (M + 1))) hwrap
    have hWtake : W.take (2 * (M + 1)) = block :=
      List.take_left' (by simp only [block, List.length_append, List.length_replicate]; omega)
    rw [hWtake, List.take_append_of_le_length (by simp only [List.length_append]; omega),
      List.take_append, List.take_of_length_le (by omega), hcl_eq, List.length_replicate] at h1
    refine List.append_cancel_left (as := List.replicate p a) ?_
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le (by omega)]
    exact h1.symm
  have hw_pref := ((mem_binaryDyck_iff hab).mp (hGL ▸ hwL)).2.2 (2 * (M + 1) - p)
  rw [hw_take] at hw_pref
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, beq_iff_eq,
    hab, hab.symm, ↓reduceIte, add_zero, zero_add] at hw_pref
  omega

/-! ### `a⁺ ∪ {aⁿ bⁿ | n ≥ 1}`: in `ECC(REG)`, outside `ICC` -/

/-- `a⁺ ∪ {aⁿ bⁿ | n ≥ 1}` is generated by an external contextual grammar with regular selectors
(`∈ ECC(REG)`). -/
theorem isContextualLanguage_external_regular_positivePower_add_balancedPower (a b : T) :
    IsContextualLanguage .external _root_.Language.IsRegular
      (positivePower a + balancedPower a b) := by
  by_cases hab : a = b
  · subst hab
    have hsum : positivePower a + balancedPower a a = positivePower a := by
      ext w
      simp only [_root_.Language.mem_add]
      refine ⟨?_, Or.inl⟩
      rintro (h | ⟨n, rfl⟩)
      · exact h
      · exact ⟨2 * n + 1, by rw [← List.replicate_add]; congr 1; omega⟩
    rw [hsum]
    exact (isContextualLanguage_withoutChoice_positivePower a .external).mono_family
      fun S (hS : S = ⊤) => hS.symm ▸ IsRegular.top
  · let G : ContextualGrammar T :=
      ⟨[[a], [a, b]],
        [⟨positivePower a, ⟨[a], []⟩⟩,
         ⟨positivePower a * positivePower b, ⟨[a], [b]⟩⟩]⟩
    refine ⟨G, fun r hr => ?_, ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact isRegular_positivePower a
      · exact IsRegular.mul (isRegular_positivePower a) (isRegular_positivePower b)
    · ext w
      constructor
      · intro hw
        refine G.language_ind (fun u hu => by
            simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact .inl ⟨0, rfl⟩
            · exact .inr ⟨0, rfl⟩)
          (fun u v _ hstep ih => ?_) hw
        obtain ⟨r, hr, hsel, rfl⟩ := hstep
        simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · obtain ⟨n, rfl⟩ := hsel
          exact .inl ⟨n + 1, by simp [WordContext.adjoin, List.replicate_succ]⟩
        · rcases ih with ⟨n, hn⟩ | ⟨n, rfl⟩
          · obtain ⟨x, ⟨_, rfl⟩, y, ⟨_, rfl⟩, hxy⟩ := _root_.Language.mem_mul.mp hsel
            have hbmem : b ∈ List.replicate (n + 1) a := by
              rw [← hn, ← hxy]
              exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
            exact absurd (List.eq_of_mem_replicate hbmem).symm hab
          · exact .inr ⟨n + 1, wrap_balanced a b n⟩
      · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
        · refine ⟨[a], List.mem_cons_self, ?_⟩
          induction n with
          | zero => exact .refl
          | succ n ih =>
            exact ih.tail ⟨_, List.mem_cons_self, ⟨n, rfl⟩,
              by simp [WordContext.adjoin, List.replicate_succ]⟩
        · refine ⟨[a, b], List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          induction n with
          | zero => exact .refl
          | succ n ih =>
            exact ih.tail ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
              ⟨List.replicate (n + 1) a, ⟨n, rfl⟩, List.replicate (n + 1) b, ⟨n, rfl⟩, rfl⟩,
              (wrap_balanced a b n).symm⟩

/-- `a⁺ ∪ {aⁿ bⁿ | n ≥ 1}` cannot be generated by any internal contextual grammar, even with
unrestricted choice (`ECC(REG) ⊈ ICC`, and `ICC(FIN)` / `ICC(REG)` / `ICC` are not closed under
union). -/
theorem not_isContextualLanguage_internal_positivePower_add_balancedPower {a b : T} (hab : a ≠ b) :
    ¬ IsContextualLanguage .internal (fun _ => True) (positivePower a + balancedPower a b) := by
  rintro ⟨G, -, hGL⟩
  let M := G.maxAxiomLength
  let W : List T := List.replicate (M + 1) a
  have hW : W ∈ G.language .internal := hGL ▸ .inl ⟨M, rfl⟩
  obtain ⟨w, -, hstep, hlt⟩ := G.exists_strict_step_of_maxAxiomLength_lt hW (by simp [W, M])
  obtain ⟨p, x, s, rfl, r, hr, hsel, hwrap⟩ := G.internalStep_iff.mp hstep
  have hcl_len : 0 < r.context.left.length + r.context.right.length := by
    have := congrArg List.length hwrap
    simp only [WordContext.adjoin, List.length_append] at this hlt
    omega
  have hall_a : ∀ z ∈ p ++ r.context.adjoin x ++ s, z = a := fun z hz =>
    List.eq_of_mem_replicate (hwrap ▸ hz)
  have hx_a : x = List.replicate x.length a :=
    List.eq_replicate_iff.mpr ⟨rfl, fun z hz => hall_a z (by simp [WordContext.adjoin, hz])⟩
  set k := x.length
  let target : List T := List.replicate (k + 1) a ++ List.replicate (k + 1) b
  have htarget : target ∈ G.language .internal := hGL ▸ .inr ⟨k, rfl⟩
  have hsplit : target = [a] ++ x ++ List.replicate (k + 1) b := by
    simp only [target, hx_a, List.replicate_succ, List.cons_append, List.nil_append]
  have hbad : [a] ++ r.context.adjoin x ++ List.replicate (k + 1) b ∈
      positivePower a + balancedPower a b := by
    rw [← hGL]
    exact G.mem_language_of_step htarget
      (G.internalStep_iff.mpr ⟨[a], x, List.replicate (k + 1) b, hsplit, r, hr, hsel, rfl⟩)
  have hleft : [a] ++ r.context.adjoin x =
      List.replicate (k + 1 + (r.context.left.length + r.context.right.length)) a := by
    refine List.eq_replicate_iff.mpr ⟨by simp [WordContext.adjoin, k]; omega, fun z hz => ?_⟩
    simp only [WordContext.adjoin, List.mem_append, List.mem_singleton] at hz
    rcases hz with rfl | ((h1 | h2) | h3)
    · rfl
    · exact hall_a z (by simp [WordContext.adjoin, h1])
    · exact hall_a z (by simp [WordContext.adjoin, h2])
    · exact hall_a z (by simp [WordContext.adjoin, h3])
  rw [hleft] at hbad
  rcases hbad with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hbmem : b ∈ List.replicate (j + 1) a := by
      rw [← hj]
      exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    exact hab (List.eq_of_mem_replicate hbmem).symm
  · rw [List.replicate_succ (n := k) (a := b), List.replicate_succ (n := j) (a := b)] at hj
    obtain ⟨h1, h2⟩ := (List.append_cons_inj_of_notMem_prefix
      (by simp [hab.symm]) (by simp [hab.symm])).mp hj
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [List.length_replicate] at hl1 hl2
    omega

/-! ### Non-closure under union for `EC` and `IC` -/

/-- Neither `EC` nor `IC` is closed under union: `a⁺` and `b⁺` belong to both, while `a⁺ ∪ b⁺`
belongs to neither when `a ≠ b`. -/
theorem not_isContextualLanguage_withoutChoice_positivePower_add {a b : T} (hab : a ≠ b)
    (m : ContextualMode) :
    ¬ IsContextualLanguage m (· = ⊤) (positivePower a + positivePower b) := by
  rintro ⟨G, hno, hGL⟩
  let M := G.maxAxiomLength
  let W : List T := List.replicate (M + 1) a
  have hW : W ∈ G.language m := hGL ▸ .inl ⟨M, rfl⟩
  obtain ⟨w, -, hstep, hlt⟩ := G.exists_strict_step_of_maxAxiomLength_lt hW (by simp [W, M])
  have hstep_int : G.InternalStep w W := by
    cases m with
    | external => exact hstep.internalStep
    | internal => exact hstep
  obtain ⟨p, x, s, rfl, r, hr, -, hwrap⟩ := G.internalStep_iff.mp hstep_int
  have hpos : 0 < r.context.left.length + r.context.right.length := by
    have := congrArg List.length hwrap
    simp only [WordContext.adjoin, List.length_append] at this hlt
    omega
  obtain ⟨z, zs, hzs⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (show 0 < (r.context.left ++ r.context.right).length by simp; omega))
  have hzin : z ∈ p ++ r.context.adjoin x ++ s := by
    have hzlr : z ∈ r.context.left ++ r.context.right := hzs ▸ List.mem_cons_self
    simp only [WordContext.adjoin, List.mem_append] at hzlr ⊢
    rcases hzlr with hl | hr'
    · exact .inl (.inr (.inl (.inl hl)))
    · exact .inl (.inr (.inr hr'))
  have ha_in_c : a ∈ r.context.left ++ r.context.right :=
    (List.eq_of_mem_replicate (hwrap ▸ hzin)) ▸ hzs ▸ List.mem_cons_self
  have hb_mem : [b] ∈ G.language m := hGL ▸ .inr ⟨0, rfl⟩
  have hext : G.ExternalStep [b] (r.context.adjoin [b]) := ⟨r, hr, (hno r hr).symm ▸ trivial, rfl⟩
  have hmixed : r.context.adjoin [b] ∈ positivePower a + positivePower b := by
    rw [← hGL]
    cases m with
    | external => exact G.mem_language_of_step hb_mem hext
    | internal => exact G.mem_language_of_step hb_mem hext.internalStep
  have ha_mem : a ∈ r.context.adjoin [b] := by
    simp only [WordContext.adjoin, List.mem_append] at ha_in_c ⊢
    rcases ha_in_c with hl | hr'
    · exact .inl (.inl hl)
    · exact .inr hr'
  have hb_in : b ∈ r.context.adjoin [b] := by simp [WordContext.adjoin]
  rcases hmixed with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hab (List.eq_of_mem_replicate (hk ▸ hb_in)).symm
  · exact hab (List.eq_of_mem_replicate (hk ▸ ha_mem))

/-! ### Bounded-step gap obstruction (`{a^(2ⁿ)} ∉ ECC ∪ ICC`) -/

/-- `{a^(2ⁿ) | n ≥ 0}` cannot be generated by any contextual grammar in either mode, even with
unrestricted choice, because contextual languages cannot have unbounded length gaps. -/
theorem not_isContextualLanguage_powTwoPower (a : T) (m : ContextualMode) :
    ¬ IsContextualLanguage m (fun _ => True) (powTwoPower a) := by
  rintro ⟨G, -, hGL⟩
  let M := G.maxAxiomLength
  let K := G.maxContextLength
  let n := M + K + 1
  have hN : M ≤ 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hu : ∃ u ∈ G.language m, 2 ^ n < u.length := by
    refine ⟨List.replicate (2 ^ (n + 1)) a, hGL ▸ ⟨n + 1, rfl⟩, ?_⟩
    simpa only [List.length_replicate] using Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
  obtain ⟨w, hwL, hgt, hle⟩ := G.exists_mem_length_between hN hu
  obtain ⟨k, rfl⟩ := hGL ▸ hwL
  rw [List.length_replicate] at hgt hle
  have hk_gt : n < k := by
    by_contra hle_nk
    have : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hle_nk)
    omega
  have h2k : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_gt
  have hKlt : K < 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  rw [Nat.pow_succ] at h2k
  omega

end Language

end Cslib
