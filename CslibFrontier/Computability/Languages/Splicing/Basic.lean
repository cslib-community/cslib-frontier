/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.Language
import Mathlib.Data.Set.Finite.Basic

/-!
# Splicing systems and H-systems on arbitrary alphabets

Formalizes the abstract formal-language theory of DNA-inspired splicing operations and H-systems
[Head1987, HeadPaunPixton1997, Pixton1996] over an arbitrary symbolic alphabet `α`.

A **Pixton splicing rule** `r : PixtonRule α` is a triple `(left, right, middle)` specifying that
two words factored as `x = x₁ ++ r.left ++ x₂` and `y = y₁ ++ r.right ++ y₂` recombine into
`z = x₁ ++ r.middle ++ y₂` [Pixton1996]. A **Păun splicing rule** `r : SplicingRule α` (written
`u₁#u₂$u₃#u₄` in [HeadPaunPixton1997]) is a quadruple `(u₁, u₂, u₃, u₄)` recombining
`x₁ ++ u₁ ++ u₂ ++ x₂` and `y₁ ++ u₃ ++ u₄ ++ y₂` into `x₁ ++ u₁ ++ u₄ ++ y₂`; it embeds without
loss into `PixtonRule α` via `r.toPixton = ⟨r.u₁ ++ r.u₂, r.u₃ ++ r.u₄, r.u₁ ++ r.u₄⟩`
(`SplicingRule.applies_iff_toPixton`). Head's original crossing rules `(c, x, d)` with `(c', x, d')`
[Head1987] are the further specialization `u₁ = c ++ x`, `u₂ = d`, `u₃ = c' ++ x`, `u₄ = d'`.

Given a set `R : Set (PixtonRule α)` of splicing rules (an H-scheme) and an initial language
`L : Language α`, `spliceStep R L` is the one-step splicing language `σ_R(L)`, `spliceIter R L n`
is the `n`-step cumulative iterate `σ_R^n(L)`, and `spliceClosure R L` is the inductively defined
iterated splicing closure `σ_R*(L)`. An **extended H-system** `ExtendedHSystem α β` pairs Păun
rules and initial axioms over `α ⊕ β` and intersects the generated language with terminal words
over `α`.

## Main definitions

* `Cslib.Language.PixtonRule`, `Cslib.Language.PixtonRule.Applies`: Pixton splicing rules and
  their ternary word-factorization relation.
* `Cslib.Language.SplicingRule`, `Cslib.Language.SplicingRule.Applies`,
  `Cslib.Language.SplicingRule.toPixton`: Păun splicing rules `u₁#u₂$u₃#u₄` and their faithful
  embedding into Pixton rules.
* `Cslib.Language.spliceStep`, `Cslib.Language.spliceIter`, `Cslib.Language.spliceClosure`:
  one-step splicing, `n`-step cumulative iteration, and iterated splicing closure.
* `Cslib.Language.ExtendedHSystem`, `Cslib.Language.ExtendedHSystem.language`: extended H-systems
  with auxiliary symbols `β` and terminal filtering to `List α`.

## Main results

* `Cslib.Language.SplicingRule.applies_iff_toPixton`: exact equivalence between Păun and embedded
  Pixton rule application.
* `Cslib.Language.spliceClosure_le`, `Cslib.Language.spliceClosure_eq_self_iff`,
  `Cslib.Language.spliceClosure_eq_iSup_spliceIter`, `Cslib.Language.spliceClosure_idem`,
  `Cslib.Language.spliceClosure_reverse`: closure-operator laws, equivalence with
  `⨆ n, spliceIter R L n`, and reversal duality.
* `Cslib.Language.mem_letters_of_mem_spliceClosure`: every letter occurring in a word of
  `spliceClosure R L` occurs in `L` or in the middle word of a rule in `R`.
* `Cslib.Language.not_eq_spliceClosure_evenReplicate`: over any alphabet with a symbol `a`,
  `{a^(2n) | n : ℕ}` cannot be generated from any finite axiom set by any set of Pixton splicing
  rules, witnessing the strictness of `H(FIN, FIN) ⊂ REG`.

## References

* [T. Head, *Formal Language Theory and DNA*][Head1987]
* [D. Pixton, *Regularity of Splicing Languages*][Pixton1996]
* [T. Head, G. Păun, and D. Pixton, *Language Theory and Molecular Genetics*][HeadPaunPixton1997]
-/

public section

universe u v

namespace Cslib.Language

/-- A Pixton splicing rule `(left, right; middle)` over alphabet `α` [Pixton1996]. It cuts two
words around occurrences of `left` and `right` and joins the prefix of the first with `middle` and
the suffix of the second. -/
@[ext]
structure PixtonRule (α : Type u) where
  /-- Factor matched in the first parent word. -/
  left : List α
  /-- Factor matched in the second parent word. -/
  right : List α
  /-- Bridge word inserted between the first prefix and second suffix. -/
  middle : List α
  deriving DecidableEq, Repr

namespace PixtonRule

variable {α : Type u}

/-- `r.Applies x y z` holds when `x = x₁ ++ r.left ++ x₂`, `y = y₁ ++ r.right ++ y₂`, and
`z = x₁ ++ r.middle ++ y₂` for some words `x₁, x₂, y₁, y₂`. -/
@[expose] def Applies (r : PixtonRule α) (x y z : List α) : Prop :=
  ∃ x₁ x₂ y₁ y₂,
    x = x₁ ++ r.left ++ x₂ ∧
    y = y₁ ++ r.right ++ y₂ ∧
    z = x₁ ++ r.middle ++ y₂

/-- The reversal of a Pixton rule, swapping the two parent sites and reversing all three words. -/
@[expose] def reverse (r : PixtonRule α) : PixtonRule α where
  left := r.right.reverse
  right := r.left.reverse
  middle := r.middle.reverse

@[simp]
theorem reverse_reverse (r : PixtonRule α) : r.reverse.reverse = r := by
  ext <;> simp [reverse]

/-- Reversing words commutes with Pixton splicing via `PixtonRule.reverse`. -/
theorem applies_reverse_iff (r : PixtonRule α) {x y z : List α} :
    r.reverse.Applies y.reverse x.reverse z.reverse ↔ r.Applies x y z := by
  constructor
  · rintro ⟨y₂', y₁', x₂', x₁', hy, hx, hz⟩
    refine ⟨x₁'.reverse, x₂'.reverse, y₁'.reverse, y₂'.reverse, ?_, ?_, ?_⟩
    · have := congrArg List.reverse hx
      simpa [reverse, List.reverse_append, List.append_assoc] using this
    · have := congrArg List.reverse hy
      simpa [reverse, List.reverse_append, List.append_assoc] using this
    · have := congrArg List.reverse hz
      simpa [reverse, List.reverse_append, List.append_assoc] using this
  · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, rfl⟩
    refine ⟨y₂.reverse, y₁.reverse, x₂.reverse, x₁.reverse, ?_, ?_, ?_⟩ <;>
      simp [reverse, List.reverse_append, List.append_assoc]

end PixtonRule

/-- A Păun splicing rule `u₁#u₂$u₃#u₄` over alphabet `α` [HeadPaunPixton1997]. It cuts a first
word `x₁ u₁ u₂ x₂` between `u₁` and `u₂` and a second word `y₁ u₃ u₄ y₂` between `u₃` and `u₄`,
producing `x₁ u₁ u₄ y₂`. -/
@[ext]
structure SplicingRule (α : Type u) where
  /-- Left prefix of the first cut site (`u₁`). -/
  u₁ : List α
  /-- Left suffix of the first cut site (`u₂`). -/
  u₂ : List α
  /-- Right prefix of the second cut site (`u₃`). -/
  u₃ : List α
  /-- Right suffix of the second cut site (`u₄`). -/
  u₄ : List α
  deriving DecidableEq, Repr

namespace SplicingRule

variable {α : Type u}

/-- `r.Applies x y z` holds when `x = x₁ ++ u₁ ++ u₂ ++ x₂`, `y = y₁ ++ u₃ ++ u₄ ++ y₂`, and
`z = x₁ ++ u₁ ++ u₄ ++ y₂`. -/
@[expose] def Applies (r : SplicingRule α) (x y z : List α) : Prop :=
  ∃ x₁ x₂ y₁ y₂,
    x = x₁ ++ r.u₁ ++ r.u₂ ++ x₂ ∧
    y = y₁ ++ r.u₃ ++ r.u₄ ++ y₂ ∧
    z = x₁ ++ r.u₁ ++ r.u₄ ++ y₂

/-- Embeds a Păun splicing rule `u₁#u₂$u₃#u₄` as the Pixton rule
`(u₁ ++ u₂, u₃ ++ u₄; u₁ ++ u₄)`. -/
@[expose] def toPixton (r : SplicingRule α) : PixtonRule α where
  left := r.u₁ ++ r.u₂
  right := r.u₃ ++ r.u₄
  middle := r.u₁ ++ r.u₄

/-- Reversal of a Păun splicing rule, sending `u₁#u₂$u₃#u₄` to `u₄ᴿ#u₃ᴿ$u₂ᴿ#u₁ᴿ`. -/
@[expose] def reverse (r : SplicingRule α) : SplicingRule α where
  u₁ := r.u₄.reverse
  u₂ := r.u₃.reverse
  u₃ := r.u₂.reverse
  u₄ := r.u₁.reverse

@[simp]
theorem toPixton_reverse (r : SplicingRule α) : r.reverse.toPixton = r.toPixton.reverse := by
  ext <;> simp [reverse, toPixton, PixtonRule.reverse, List.reverse_append]

/-- Păun splicing application is equivalent to Pixton splicing application under `toPixton`. -/
theorem applies_iff_toPixton (r : SplicingRule α) {x y z : List α} :
    r.Applies x y z ↔ r.toPixton.Applies x y z := by
  simp only [Applies, PixtonRule.Applies, toPixton, List.append_assoc]

end SplicingRule

section SplicingOperators

variable {α : Type u}

/-- One-step splicing operator `σ_R(L)` for a set of Pixton splicing rules `R`. -/
@[expose] def spliceStep (R : Set (PixtonRule α)) (L : _root_.Language α) : _root_.Language α :=
  {z | ∃ r ∈ R, ∃ x ∈ L, ∃ y ∈ L, r.Applies x y z}

theorem mem_spliceStep {R : Set (PixtonRule α)} {L : _root_.Language α} {z : List α} :
    z ∈ spliceStep R L ↔ ∃ r ∈ R, ∃ x ∈ L, ∃ y ∈ L, r.Applies x y z :=
  Iff.rfl

/-- `spliceStep` is monotone in both the rule set and the input language. -/
theorem spliceStep_mono {R₁ R₂ : Set (PixtonRule α)} {L₁ L₂ : _root_.Language α}
    (hR : R₁ ⊆ R₂) (hL : L₁ ≤ L₂) : spliceStep R₁ L₁ ≤ spliceStep R₂ L₂ := by
  rintro z ⟨r, hr, x, hx, y, hy, happ⟩
  exact ⟨r, hR hr, x, hL hx, y, hL hy, happ⟩

@[simp]
theorem spliceStep_empty_rules (L : _root_.Language α) : spliceStep ∅ L = 0 := by
  ext z
  exact ⟨fun ⟨_, hr, _⟩ => hr, fun h => False.elim h⟩

@[simp]
theorem spliceStep_zero (R : Set (PixtonRule α)) : spliceStep R 0 = 0 := by
  ext z
  exact ⟨fun ⟨_, _, _, hx, _⟩ => hx, fun h => False.elim h⟩

/-- Single-rule splicing factors as a concatenation of a left-site prefix language, the rule's
middle word, and a right-site suffix language. -/
theorem spliceStep_singleton_eq (r : PixtonRule α) (L : _root_.Language α) :
    spliceStep {r} L =
      (show _root_.Language α from {x₁ : List α | ∃ x₂, x₁ ++ r.left ++ x₂ ∈ L}) *
        ({r.middle} : _root_.Language α) *
        (show _root_.Language α from {y₂ : List α | ∃ y₁, y₁ ++ r.right ++ y₂ ∈ L}) := by
  ext z
  simp only [mem_spliceStep, Set.mem_singleton_iff, exists_eq_left, PixtonRule.Applies]
  constructor
  · rintro ⟨x, hx, y, hy, x₁, x₂, y₁, y₂, rfl, rfl, rfl⟩
    exact ⟨x₁ ++ r.middle, ⟨x₁, ⟨x₂, hx⟩, r.middle, rfl, rfl⟩, y₂, ⟨y₁, hy⟩, rfl⟩
  · rintro ⟨_, ⟨x₁, ⟨x₂, hx⟩, _, rfl, rfl⟩, y₂, ⟨y₁, hy⟩, rfl⟩
    exact ⟨x₁ ++ r.left ++ x₂, hx, y₁ ++ r.right ++ y₂, hy, x₁, x₂, y₁, y₂, rfl, rfl, rfl⟩

/-- `spliceStep R L` is the union of single-rule splicing steps over `r ∈ R`. -/
theorem spliceStep_eq_biSup (R : Set (PixtonRule α)) (L : _root_.Language α) :
    spliceStep R L = ⨆ r ∈ R, spliceStep {r} L := by
  ext z
  change z ∈ spliceStep R L ↔ z ∈ ⋃ r ∈ R, spliceStep {r} L
  simp only [spliceStep, Set.mem_iUnion, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, h⟩⟩

/-- One-step splicing commutes with language reversal. -/
theorem spliceStep_reverse (R : Set (PixtonRule α)) (L : _root_.Language α) :
    (spliceStep R L).reverse = spliceStep (PixtonRule.reverse '' R) L.reverse := by
  ext z
  simp only [Language.mem_reverse, mem_spliceStep, Set.mem_image]
  constructor
  · rintro ⟨r, hr, x, hx, y, hy, happ⟩
    refine ⟨r.reverse, ⟨r, hr, rfl⟩, y.reverse, by simpa using hy, x.reverse, by simpa using hx, ?_⟩
    simpa only [List.reverse_reverse] using
      (PixtonRule.applies_reverse_iff r (x := x) (y := y) (z := z.reverse)).2 happ
  · rintro ⟨_, ⟨r, hr, rfl⟩, y, hy, x, hx, happ⟩
    refine ⟨r, hr, x.reverse, hy_x hx, y.reverse, hy, ?_⟩
    have happ' : r.reverse.Applies y.reverse.reverse x.reverse.reverse z.reverse.reverse := by
      simpa only [List.reverse_reverse] using happ
    exact (PixtonRule.applies_reverse_iff r).1 happ'
  where
    hy_x {w : List α} (h : w ∈ L.reverse) : w.reverse ∈ L := h

/-- Cumulative `n`-step splicing iterate `σ_R^n(L)` with `σ_R^0(L) = L` and
`σ_R^(n+1)(L) = σ_R^n(L) ∪ σ_R(σ_R^n(L))` [HeadPaunPixton1997]. -/
def spliceIter (R : Set (PixtonRule α)) (L : _root_.Language α) : ℕ → _root_.Language α
  | 0 => L
  | n + 1 => spliceIter R L n + spliceStep R (spliceIter R L n)

@[simp]
theorem spliceIter_zero (R : Set (PixtonRule α)) (L : _root_.Language α) :
    spliceIter R L 0 = L := by
  rw [spliceIter]

@[simp]
theorem spliceIter_succ (R : Set (PixtonRule α)) (L : _root_.Language α) (n : ℕ) :
    spliceIter R L (n + 1) = spliceIter R L n + spliceStep R (spliceIter R L n) := by
  rw [spliceIter]

/-- The cumulative iterates `spliceIter R L` form an increasing chain in `n`. -/
theorem spliceIter_mono_nat (R : Set (PixtonRule α)) (L : _root_.Language α) :
    Monotone (spliceIter R L) :=
  monotone_nat_of_le_succ fun _ _ hw => Or.inl hw

/-- Inductive membership predicate for the iterated splicing closure `σ_R*(L)`. -/
inductive SpliceClosurePred (R : Set (PixtonRule α)) (L : _root_.Language α) : List α → Prop where
  /-- Every initial word belongs to the splicing closure. -/
  | base {w : List α} : w ∈ L → SpliceClosurePred R L w
  /-- The closure is closed under applying any rule in `R` to previously derived words. -/
  | splice {r : PixtonRule α} {x y z : List α} :
      r ∈ R → SpliceClosurePred R L x → SpliceClosurePred R L y →
      r.Applies x y z → SpliceClosurePred R L z

/-- The iterated splicing closure `σ_R*(L)` of `L` under rules `R` [HeadPaunPixton1997]. -/
@[expose] def spliceClosure (R : Set (PixtonRule α)) (L : _root_.Language α) : _root_.Language α :=
  {w | SpliceClosurePred R L w}

/-- Every initial word belongs to `spliceClosure R L`. -/
theorem subset_spliceClosure (R : Set (PixtonRule α)) (L : _root_.Language α) :
    L ≤ spliceClosure R L :=
  fun _ hw => .base hw

/-- `spliceClosure R L` is closed under one-step splicing `spliceStep R`. -/
theorem spliceStep_spliceClosure_le (R : Set (PixtonRule α)) (L : _root_.Language α) :
    spliceStep R (spliceClosure R L) ≤ spliceClosure R L := by
  rintro z ⟨r, hr, x, hx, y, hy, happ⟩
  exact .splice hr hx hy happ

/-- `spliceClosure R L` is contained in any language `M` containing `L` and closed under
`spliceStep R`. -/
theorem spliceClosure_le {R : Set (PixtonRule α)} {L M : _root_.Language α}
    (hL : L ≤ M) (hstep : spliceStep R M ≤ M) : spliceClosure R L ≤ M := by
  intro w hw
  induction hw with
  | base h => exact hL h
  | splice hr _ _ happ ihx ihy => exact hstep ⟨_, hr, _, ihx, _, ihy, happ⟩

/-- A language is a fixed point of `spliceClosure R` if and only if it is closed under
`spliceStep R`. -/
theorem spliceClosure_eq_self_iff {R : Set (PixtonRule α)} {L : _root_.Language α} :
    spliceClosure R L = L ↔ spliceStep R L ≤ L :=
  ⟨fun h => h ▸ spliceStep_spliceClosure_le R L,
    fun h => le_antisymm (spliceClosure_le le_rfl h) (subset_spliceClosure R L)⟩

/-- `spliceClosure` is monotone in both the rule set and the initial language. -/
theorem spliceClosure_mono {R₁ R₂ : Set (PixtonRule α)} {L₁ L₂ : _root_.Language α}
    (hR : R₁ ⊆ R₂) (hL : L₁ ≤ L₂) : spliceClosure R₁ L₁ ≤ spliceClosure R₂ L₂ :=
  spliceClosure_le (hL.trans (subset_spliceClosure R₂ L₂))
    ((spliceStep_mono hR le_rfl).trans (spliceStep_spliceClosure_le R₂ L₂))

/-- Iterated splicing closure is idempotent: `σ_R*(σ_R*(L)) = σ_R*(L)`. -/
@[simp]
theorem spliceClosure_idem (R : Set (PixtonRule α)) (L : _root_.Language α) :
    spliceClosure R (spliceClosure R L) = spliceClosure R L :=
  le_antisymm
    (spliceClosure_le le_rfl (spliceStep_spliceClosure_le R L))
    (subset_spliceClosure R (spliceClosure R L))

@[simp]
theorem spliceClosure_empty_rules (L : _root_.Language α) : spliceClosure ∅ L = L :=
  le_antisymm
    (spliceClosure_le le_rfl (by simp))
    (subset_spliceClosure ∅ L)

@[simp]
theorem spliceClosure_zero (R : Set (PixtonRule α)) : spliceClosure R 0 = 0 :=
  le_antisymm
    (spliceClosure_le le_rfl (by simp))
    (subset_spliceClosure R 0)

/-- The inductively defined splicing closure coincides with the union `⋃ n, σ_R^n(L)` of the
cumulative splicing iterates [HeadPaunPixton1997]. -/
theorem spliceClosure_eq_iSup_spliceIter (R : Set (PixtonRule α)) (L : _root_.Language α) :
    spliceClosure R L = ⨆ n, spliceIter R L n := by
  refine le_antisymm ?_ ?_
  · refine spliceClosure_le (fun w hw => Language.mem_iSup.2 ⟨0, hw⟩) ?_
    rintro z ⟨r, hr, x, hx, y, hy, happ⟩
    obtain ⟨m, hm⟩ := Language.mem_iSup.1 hx
    obtain ⟨n, hn⟩ := Language.mem_iSup.1 hy
    refine Language.mem_iSup.2 ⟨max m n + 1, Or.inr ⟨r, hr, x, ?_, y, ?_, happ⟩⟩
    · exact spliceIter_mono_nat R L (le_max_left m n) hm
    · exact spliceIter_mono_nat R L (le_max_right m n) hn
  · refine iSup_le fun n => ?_
    induction n with
    | zero => exact subset_spliceClosure R L
    | succ n ih =>
      refine sup_le ih ?_
      exact (spliceStep_mono Set.Subset.rfl ih).trans (spliceStep_spliceClosure_le R L)

/-- Iterated splicing closure commutes with language reversal. -/
theorem spliceClosure_reverse (R : Set (PixtonRule α)) (L : _root_.Language α) :
    (spliceClosure R L).reverse = spliceClosure (PixtonRule.reverse '' R) L.reverse := by
  have hle : ∀ (R' : Set (PixtonRule α)) (L' : _root_.Language α),
      spliceClosure (PixtonRule.reverse '' R') L'.reverse ≤ (spliceClosure R' L').reverse := by
    intro R' L'
    refine spliceClosure_le (fun w hw => subset_spliceClosure R' L' hw) ?_
    rw [← spliceStep_reverse]
    exact fun w hw => spliceStep_spliceClosure_le R' L' hw
  refine le_antisymm ?_ (hle R L)
  have hback := hle (PixtonRule.reverse '' R) L.reverse
  have hR : PixtonRule.reverse '' (PixtonRule.reverse '' R) = R := by
    ext r
    simp [Set.mem_image]
  rw [hR, Language.reverse_reverse] at hback
  intro w hw
  have hrev := hback hw
  exact List.reverse_reverse w ▸ hrev

/-- Every letter appearing in a word of `spliceClosure R L` already appears either in some initial
word of `L` or in `r.middle` for some rule `r ∈ R`. -/
theorem mem_letters_of_mem_spliceClosure {R : Set (PixtonRule α)} {L : _root_.Language α}
    {w : List α} (hw : w ∈ spliceClosure R L) {a : α} (ha : a ∈ w) :
    (∃ v ∈ L, a ∈ v) ∨ (∃ r ∈ R, a ∈ r.middle) := by
  induction hw with
  | base hv => exact Or.inl ⟨_, hv, ha⟩
  | splice hr _ _ happ ihx ihy =>
    obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, rfl⟩ := happ
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ihx (by simp [ha])
    · exact Or.inr ⟨_, hr, ha⟩
    · exact ihy (by simp [ha])

/-- The regular even-length unary language `{a^(2n) | n : ℕ}` cannot be generated as the splicing
closure of any finite initial language `A` under any (even infinite) set of Pixton splicing rules
`R`. This witnesses the strict inclusion `H(FIN, FIN) ⊂ REG` [HeadPaunPixton1997]. -/
theorem not_eq_spliceClosure_evenReplicate (a : α) (R : Set (PixtonRule α))
    {A : _root_.Language α} (hA : Set.Finite (A : Set (List α))) :
    ({w : List α | ∃ n : ℕ, w = List.replicate (2 * n) a} : _root_.Language α) ≠
      spliceClosure R A := by
  intro heq
  set E : _root_.Language α := {w : List α | ∃ n : ℕ, w = List.replicate (2 * n) a}
  have hE_inf : ¬ Set.Finite (E : Set (List α)) := by
    intro hfin
    have : Finite {w : List α // w ∈ E} := hfin.to_subtype
    have hinj : Function.Injective
        (fun n : ℕ => (⟨List.replicate (2 * n) a, ⟨n, rfl⟩⟩ : {w : List α // w ∈ E})) := by
      intro m n hmn
      have := congrArg (fun x : {w : List α // w ∈ E} => x.val.length) hmn
      simp only [List.length_replicate] at this
      omega
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  have hnot_sub : ¬ spliceClosure R A ≤ A := fun hle =>
    hE_inf (hA.subset (heq.symm ▸ hle))
  have hstep : ∃ r ∈ R, ∃ x ∈ E, ∃ y ∈ E, ∃ z, r.Applies x y z := by
    by_contra hnone
    push Not at hnone
    apply hnot_sub
    refine spliceClosure_le le_rfl ?_
    rintro z ⟨r, hr, x, hx, y, hy, happ⟩
    exact False.elim (hnone r hr x (heq ▸ subset_spliceClosure R A hx)
      y (heq ▸ subset_spliceClosure R A hy) z happ)
  obtain ⟨r, hr, _, ⟨m, rfl⟩, _, ⟨n, rfl⟩, _, ⟨x₁, x₂, y₁, y₂, hx, hy, _⟩⟩ := hstep
  have hleft : r.left = List.replicate r.left.length a :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb =>
      List.eq_of_mem_replicate (hx ▸ (by simp [hb] : b ∈ x₁ ++ r.left ++ x₂))⟩
  have hright : r.right = List.replicate r.right.length a :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb =>
      List.eq_of_mem_replicate (hy ▸ (by simp [hb] : b ∈ y₁ ++ r.right ++ y₂))⟩
  let p := r.left.length
  let q := r.right.length
  have hX : List.replicate (2 * (p + 1)) a ∈ spliceClosure R A := heq ▸ ⟨p + 1, rfl⟩
  have hY : List.replicate (2 * q) a ∈ spliceClosure R A := heq ▸ ⟨q, rfl⟩
  have hz0 : r.middle ++ List.replicate q a ∈ E := by
    rw [heq]
    refine .splice hr hX hY ⟨[], List.replicate (p + 2) a, [], List.replicate q a, ?_, ?_, by simp⟩
    · rw [hleft, List.nil_append, ← List.replicate_add]
      congr 1
      omega
    · rw [hright, List.nil_append, ← List.replicate_add]
      congr 1
      omega
  have hz1 : a :: (r.middle ++ List.replicate q a) ∈ E := by
    rw [heq]
    refine .splice hr hX hY
      ⟨[a], List.replicate (p + 1) a, [], List.replicate q a, ?_, ?_, by simp⟩
    · rw [hleft, show [a] = List.replicate 1 a from rfl, ← List.replicate_add, ← List.replicate_add]
      congr 1
      omega
    · rw [hright, List.nil_append, ← List.replicate_add]
      congr 1
      omega
  obtain ⟨k₀, hk₀⟩ := hz0
  obtain ⟨k₁, hk₁⟩ := hz1
  have hl0 := congrArg List.length hk₀
  have hl1 := congrArg List.length hk₁
  simp only [List.length_cons, List.length_replicate] at hl0 hl1
  omega

end SplicingOperators

/-- An extended H-system over terminal alphabet `α` and auxiliary alphabet `β`
[HeadPaunPixton1997]. Its rules are Păun splicing rules over `α ⊕ β`, its axioms are a language
over `α ⊕ β`, and its generated language filters the splicing closure to terminal words in
`List α`. -/
structure ExtendedHSystem (α : Type u) (β : Type v) where
  /-- Splicing rules over the combined terminal and auxiliary alphabet. -/
  rules : Set (SplicingRule (α ⊕ β))
  /-- Initial axiom language over the combined alphabet. -/
  axioms : _root_.Language (α ⊕ β)

namespace ExtendedHSystem

variable {α : Type u} {β : Type v}

/-- The full language over `α ⊕ β` generated by an extended H-system before terminal filtering. -/
@[expose] def generated (H : ExtendedHSystem α β) : _root_.Language (α ⊕ β) :=
  spliceClosure (SplicingRule.toPixton '' H.rules) H.axioms

/-- The terminal language over `α` generated by an extended H-system, consisting of all words
whose `Sum.inl`-embedding belongs to `H.generated`. -/
@[expose] def language (H : ExtendedHSystem α β) : _root_.Language α :=
  {w | w.map Sum.inl ∈ H.generated}

theorem mem_language {H : ExtendedHSystem α β} {w : List α} :
    w ∈ H.language ↔ w.map Sum.inl ∈ H.generated :=
  Iff.rfl

end ExtendedHSystem

/-! ### Checked boundary examples -/

private example :
    ({ u₁ := [false], u₂ := [true], u₃ := [true], u₄ := [false] } : SplicingRule Bool).Applies
      [false, true, false] [true, false, true] [false, false, true] :=
  ⟨[], [false], [], [true], rfl, rfl, rfl⟩

private example :
    ¬ ({ u₁ := [false], u₂ := [true], u₃ := [true], u₄ := [false] } : SplicingRule Bool).Applies
      [false, false] [true, false] [false, false] := by
  rintro ⟨x₁, x₂, _, _, hx, _, _⟩
  have hmem : true ∈ ([false, false] : List Bool) := hx ▸ (by simp)
  simp at hmem

private example :
    let r : SplicingRule Bool := ⟨[false], [true], [true], [false]⟩
    [false, false, true] ∈ spliceClosure {r.toPixton}
      ({[false, true, false], [true, false, true]} : _root_.Language Bool) := by
  intro r
  exact .splice rfl (.base (Or.inl rfl)) (.base (Or.inr rfl))
    ((SplicingRule.applies_iff_toPixton r).1 ⟨[], [false], [], [true], rfl, rfl, rfl⟩)

end Cslib.Language
