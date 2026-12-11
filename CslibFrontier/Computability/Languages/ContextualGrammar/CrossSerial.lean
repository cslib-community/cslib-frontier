/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cross-serial dependencies as an internal contextual grammar

Cross-serial dependencies of the form `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}` are a canonical
non-context-free syntactic benchmark in the application of Marcus contextual grammars to natural
languages [Marcus][Marcus1997] (see also [Ehrenfeucht, Păun and
Rozenberg][EhrenfeuchtPaunRozenberg1997]).

This module constructs a two-rule contextual grammar `Cslib.ContextualGrammar.crossSerial` over an
arbitrary alphabet `T` and four symbols `a, b, c, d : T`:

* **Axiom:** `[a, b, c, d]`.
* **Rule 1:** selector `{[a]} * ({[b]} * {[b]}∗) * {[c]}` (`a b⁺ c`) with context `(a, c)`.
* **Rule 2:** selector `{[b]} * ({[c]} * {[c]}∗) * {[d]}` (`b c⁺ d`) with context `(b, d)`.

Both selectors are regular (`hasSelectorFamily_crossSerial_isRegular`), and in internal mode the
grammar generates `Cslib.Language.crossSerial a b c d` unconditionally—without any distinctness
assumption on `a, b, c, d` (`language_crossSerial_internal`). By contrast, its external language
collapses to `{[a, b, c, d]}` whenever `b ≠ c ∨ (a ≠ b ∧ c ≠ d)`
(`language_crossSerial_external_eq_singleton_iff`), and is strictly smaller than its internal
language exactly when the four symbols are not all equal
(`language_crossSerial_external_lt_internal_iff`). Finally, the language is regular if and
only if all four symbols coincide (`Cslib.Language.isRegular_crossSerial_iff`), showing that
internal contextual grammars with regular selectors strictly go beyond regular languages.

## Main definitions

* `Cslib.Language.crossSerial`: the cross-serial dependency language
  `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}`.
* `Cslib.ContextualGrammar.crossSerial`: the two-rule regular-selector contextual grammar
  generating `Cslib.Language.crossSerial` in internal mode.

## Main results

* `Cslib.Language.reverse_crossSerial`: reversing `crossSerial a b c d` yields
  `crossSerial d c b a`.
* `Cslib.ContextualGrammar.hasSelectorFamily_crossSerial_isRegular`: every selector of
  `ContextualGrammar.crossSerial` is regular.
* `Cslib.ContextualGrammar.language_crossSerial_internal`: the internal language of
  `ContextualGrammar.crossSerial a b c d` equals `Language.crossSerial a b c d`.
* `Cslib.ContextualGrammar.isContextualLanguage_crossSerial`: `Language.crossSerial a b c d` is an
  internal contextual language with regular selectors.
* `Cslib.ContextualGrammar.language_crossSerial_reverse`: reversing the language of
  `ContextualGrammar.crossSerial a b c d` equals the language of `crossSerial d c b a` in either
  mode.
* `Cslib.ContextualGrammar.language_crossSerial_external_eq_singleton_iff`: exact characterization
  of when the external language collapses to the single axiom `[a, b, c, d]`.
* `Cslib.ContextualGrammar.language_crossSerial_external_lt_internal_iff`: exact
  characterization of strict separation between external and internal modes on `crossSerial`.
* `Cslib.Language.isRegular_crossSerial_iff`: `Language.crossSerial a b c d` is regular iff
  `a = b ∧ b = c ∧ c = d`.

## References

* [S. Marcus, *Contextual Grammars and Natural Languages*][Marcus1997]
* [A. Ehrenfeucht, G. Păun and G. Rozenberg, *Contextual Grammars and Formal
  Languages*][EhrenfeuchtPaunRozenberg1997]
-/

public section

namespace Cslib

open scoped Computability

namespace Language

variable {T : Type*}

/-- The cross-serial dependency language `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}`. -/
@[expose] def crossSerial (a b c d : T) : _root_.Language T :=
  {w | ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧
    w = List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d}

/-- Reversing `crossSerial a b c d` reverses the four symbols. -/
theorem reverse_crossSerial (a b c d : T) :
    (crossSerial a b c d).reverse = crossSerial d c b a := by
  ext w
  constructor
  · rintro ⟨n, m, hn, hm, hrev⟩
    refine ⟨m, n, hm, hn, ?_⟩
    have h := congrArg List.reverse hrev
    simpa [List.append_assoc] using h
  · rintro ⟨m, n, hm, hn, rfl⟩
    refine ⟨n, m, hn, hm, ?_⟩
    simp [List.append_assoc]

private theorem crossSerial_ne_of_first_ne {a b c d : T} (hab : a ≠ b) {j k n m : ℕ}
    (h : List.replicate j a ++ [b] ++ List.replicate k c ++ [d] =
      List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d)
    (hm : 1 ≤ m) : j ≤ k := by
  have hjn : j = n := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[j]?) h
      simp only [List.append_assoc,
        List.getElem?_append_right (by simp : (List.replicate j a).length ≤ j),
        List.length_replicate, Nat.sub_self, List.cons_append, List.getElem?_cons_zero] at hget
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hget
      exact hab hget.symm
    · have hget := congrArg (fun l => l[n]?) h
      rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
      simp only [hgt, ↓reduceIte] at hget
      rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
      simp only [show 0 < m by omega, ↓reduceIte, Option.some.injEq] at hget
      exact hab hget
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  omega

private theorem not_isRegular_of_distinguishing {L : _root_.Language T} (p z : ℕ → List T)
    (hin : ∀ k, p k ++ z k ∈ L) (hout : ∀ k j, k < j → p j ++ z k ∉ L) : ¬ L.IsRegular := by
  intro hreg
  obtain ⟨State, hfin, dfa, hlang⟩ := Cslib.Language.IsRegular.iff_dfa.mp hreg
  have _ := hfin
  obtain ⟨j, k, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => dfa.mtr dfa.start (p n))
  wlog hkj : k < j generalizing j k
  · exact this k j hne.symm heq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hkj) hne)
  have hmem := hin k
  rw [← hlang] at hmem
  change dfa.mtr dfa.start (p k ++ z k) ∈ dfa.accept at hmem
  rw [FLTS.mtr, List.foldl_append] at hmem
  have heq' : List.foldl dfa.tr dfa.start (p j) = List.foldl dfa.tr dfa.start (p k) := heq
  have hmem' : p j ++ z k ∈ L := by
    rw [← hlang]
    change dfa.mtr dfa.start (p j ++ z k) ∈ dfa.accept
    rw [FLTS.mtr, List.foldl_append, heq']
    exact hmem
  exact hout k j hkj hmem'

private theorem not_isRegular_crossSerial_of_ne_left {a b c d : T} (hab : a ≠ b) :
    ¬ (crossSerial a b c d).IsRegular :=
  not_isRegular_of_distinguishing
    (fun n => List.replicate (n + 1) a) (fun n => [b] ++ List.replicate (n + 1) c ++ [d])
    (fun k => ⟨k + 1, 1, by omega, by omega, by simp [List.append_assoc]⟩)
    (fun k j hkj ⟨n, m, _, hm, hword⟩ => by
      have hle := crossSerial_ne_of_first_ne hab (by simpa [List.append_assoc] using hword) hm
      omega)

private theorem not_isRegular_crossSerial_two {a c : T} (hac : a ≠ c) :
    ¬ (crossSerial a a c c).IsRegular :=
  not_isRegular_of_distinguishing
    (fun n => List.replicate (n + 2) a) (fun n => List.replicate (n + 2) c)
    (fun k => ⟨k + 1, 1, by omega, by omega, by simp [List.replicate_succ', List.append_assoc]⟩)
    (fun k j hkj ⟨n, m, hn, hm, hword⟩ => by
      have hword' : List.replicate (j + 2) a ++ List.replicate (k + 2) c =
          List.replicate (n + m) a ++ List.replicate (n + m) c := by
        simpa [← List.replicate_add, List.append_assoc] using hword
      have hjnm : j + 2 = n + m := by
        by_contra hne'
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · have hget := congrArg (fun l => l[j + 2]?) hword'
          rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
            List.getElem?_replicate, List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate] at hget
          simp only [show 0 < k + 2 by omega, hlt, ↓reduceIte, Option.some.injEq] at hget
          exact hac hget.symm
        · have hget := congrArg (fun l => l[n + m]?) hword'
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
            List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
            List.getElem?_replicate] at hget
          simp only [hgt, show 0 < n + m by omega, ↓reduceIte, Option.some.injEq] at hget
          exact hac hget
      have hlen := congrArg List.length hword'
      simp only [List.length_append, List.length_replicate] at hlen
      omega)

private theorem mem_kstar_pair_iff (a : T) (w : List T) :
    w ∈ ({[a, a]}∗ : _root_.Language T) ↔ ∃ k : ℕ, w = List.replicate (2 * k) a := by
  rw [_root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = [a, a] := hL x List.mem_cons_self
      rw [List.flatten_cons, hx, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)),
        List.length_cons, Nat.mul_succ, show 2 * xs.length + 2 = 2 + 2 * xs.length by omega,
        List.replicate_add]
      rfl
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [a, a], ?_, fun u hu => (List.mem_replicate.mp hu).2⟩
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ (n := r) (a := [a, a]), List.flatten_cons, ← ih, Nat.mul_succ,
        show 2 * r + 2 = 2 + 2 * r by omega, List.replicate_add]
      rfl

/-- The cross-serial dependency language `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}` is regular if and only if
all four symbols are equal. -/
theorem isRegular_crossSerial_iff (a b c d : T) :
    (crossSerial a b c d).IsRegular ↔ a = b ∧ b = c ∧ c = d := by
  constructor
  · intro hreg
    by_cases hab : a = b
    · by_cases hcd : c = d
      · by_cases hbc : b = c
        · exact ⟨hab, hbc, hcd⟩
        · subst hab hcd
          exact absurd hreg (not_isRegular_crossSerial_two hbc)
      · have hrev : (crossSerial d c b a).IsRegular := by
          rw [← reverse_crossSerial]
          exact Cslib.Language.IsRegular.reverse hreg
        exact absurd hrev (not_isRegular_crossSerial_of_ne_left (Ne.symm hcd))
    · exact absurd hreg (not_isRegular_crossSerial_of_ne_left hab)
  · rintro ⟨rfl, rfl, rfl⟩
    have heq : crossSerial a a a a = {[a, a, a, a]} * {[a, a]}∗ := by
      ext w
      rw [_root_.Language.mem_mul]
      constructor
      · rintro ⟨n, m, hn, hm, rfl⟩
        refine ⟨[a, a, a, a], rfl, List.replicate (2 * (n + m - 2)) a,
          (mem_kstar_pair_iff a _).mpr ⟨n + m - 2, rfl⟩, ?_⟩
        have htot : 4 + 2 * (n + m - 2) = n + m + n + m := by omega
        change List.replicate 4 a ++ List.replicate (2 * (n + m - 2)) a = _
        rw [← List.replicate_add, htot]
        simp only [← List.replicate_add]
      · rintro ⟨u, hu, v, hv, rfl⟩
        have hu' : u = [a, a, a, a] := hu
        subst hu'
        obtain ⟨k, rfl⟩ := (mem_kstar_pair_iff a v).mp hv
        refine ⟨k + 1, 1, by omega, by omega, ?_⟩
        have htot : 4 + 2 * k = k + 1 + 1 + (k + 1) + 1 := by omega
        change List.replicate 4 a ++ List.replicate (2 * k) a = _
        rw [← List.replicate_add, htot]
        simp only [← List.replicate_add]
    rw [heq]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.singleton _)
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _))

end Language

namespace ContextualGrammar

variable {T : Type*}

/-- The two-rule regular-selector contextual grammar for cross-serial dependencies:
axiom `[a, b, c, d]`, rule 1 with selector `a b⁺ c` and context `(a, c)`, and rule 2 with
selector `b c⁺ d` and context `(b, d)` [Marcus][Marcus1997]. -/
@[expose] def crossSerial (a b c d : T) : ContextualGrammar T where
  axioms := [[a, b, c, d]]
  rules :=
    [ ⟨{[a]} * ({[b]} * {[b]}∗) * {[c]}, ⟨[a], [c]⟩⟩,
      ⟨{[b]} * ({[c]} * {[c]}∗) * {[d]}, ⟨[b], [d]⟩⟩ ]

/-- Every rule selector of `ContextualGrammar.crossSerial` is regular. -/
theorem hasSelectorFamily_crossSerial_isRegular (a b c d : T) :
    (crossSerial a b c d).HasSelectorFamily _root_.Language.IsRegular := by
  intro r hr
  simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char _)
        (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char _)
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))))
      (Cslib.Language.IsRegular.char _)

private theorem mem_kstar_char_iff (x : T) (w : List T) :
    w ∈ ({[x]}∗ : _root_.Language T) ↔ ∃ k : ℕ, w = List.replicate k x := by
  rw [_root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons u us ih =>
      have hu : u = [x] := hL u List.mem_cons_self
      rw [List.flatten_cons, hu, List.length_cons, List.replicate_succ,
        ih (fun v hv => hL v (List.mem_cons_of_mem _ hv))]
      rfl
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [x], ?_, fun u hu => (List.mem_replicate.mp hu).2⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ (n := k) (a := [x]), List.flatten_cons, ← ih, List.replicate_succ]
      rfl

private theorem mem_selector_iff (x y z : T) (w : List T) :
    w ∈ ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T) ↔
      ∃ k : ℕ, w = [x] ++ List.replicate (k + 1) y ++ [z] := by
  constructor
  · intro hw
    rw [_root_.Language.mem_mul] at hw
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hw
    have hu₂' : u₂ = [z] := hu₂
    subst hu₂'
    rw [_root_.Language.mem_mul] at hu₁
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hu₁
    have hv₁' : v₁ = [x] := hv₁
    subst hv₁'
    rw [_root_.Language.mem_mul] at hv₂
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hv₂
    have hw₁' : w₁ = [y] := hw₁
    subst hw₁'
    obtain ⟨k, rfl⟩ := (mem_kstar_char_iff y w₂).mp hw₂
    exact ⟨k, by simp [List.replicate_succ]⟩
  · rintro ⟨k, rfl⟩
    refine _root_.Language.mem_mul.mpr ⟨[x] ++ List.replicate (k + 1) y, ?_, [z], rfl, rfl⟩
    refine _root_.Language.mem_mul.mpr ⟨[x], rfl, List.replicate (k + 1) y, ?_, rfl⟩
    refine _root_.Language.mem_mul.mpr
      ⟨[y], rfl, List.replicate k y, (mem_kstar_char_iff y _).mpr ⟨k, rfl⟩, ?_⟩
    simp [List.replicate_succ]

private def dupAt (w : List T) (i : ℕ) (x : T) : List T :=
  w.take i ++ [x] ++ w.drop i

private theorem dupAt_replicate_block (u v : List T) (n : ℕ) (x : T) {i : ℕ}
    (hlo : u.length ≤ i) (hhi : i ≤ u.length + n) :
    dupAt (u ++ List.replicate n x ++ v) i x = u ++ List.replicate (n + 1) x ++ v := by
  have hsub : i - u.length - n = 0 := by omega
  have htake : (u ++ (List.replicate n x ++ v)).take i = u ++ List.replicate (i - u.length) x := by
    rw [List.take_append, List.take_of_length_le hlo, List.take_append, List.take_replicate,
      List.length_replicate, Nat.min_eq_left (by omega), hsub, List.take_zero, List.append_nil]
  have hdrop : (u ++ (List.replicate n x ++ v)).drop i =
      List.replicate (n - (i - u.length)) x ++ v := by
    rw [List.drop_append, List.drop_eq_nil_of_le hlo, List.nil_append, List.drop_append,
      List.drop_replicate, List.length_replicate, hsub, List.drop_zero]
  unfold dupAt
  rw [List.append_assoc u (List.replicate n x) v, htake, hdrop]
  have hadd : (i - u.length) + 1 + (n - (i - u.length)) = n + 1 := by omega
  calc
    u ++ List.replicate (i - u.length) x ++ [x] ++ (List.replicate (n - (i - u.length)) x ++ v)
        = u ++ (List.replicate (i - u.length) x ++ List.replicate 1 x ++
            List.replicate (n - (i - u.length)) x) ++ v := by
          simp only [List.replicate_one, List.append_assoc]
    _ = u ++ List.replicate ((i - u.length) + 1 + (n - (i - u.length))) x ++ v := by
          rw [List.replicate_add, List.replicate_add]
    _ = u ++ List.replicate (n + 1) x ++ v := by rw [hadd]

private theorem dupAt_insert_pair (p mid s : List T) (a c : T) :
    dupAt (dupAt (p ++ [a] ++ mid ++ [c] ++ s) (p.length + 1 + mid.length) c) p.length a =
      p ++ [a, a] ++ mid ++ [c, c] ++ s := by
  have h1 : dupAt (p ++ [a] ++ mid ++ [c] ++ s) (p.length + 1 + mid.length) c =
      p ++ [a] ++ mid ++ [c, c] ++ s := by
    unfold dupAt
    have hlen : (p ++ [a] ++ mid).length = p.length + 1 + mid.length := by
      simp only [List.length_append, List.length_singleton]
    rw [List.append_assoc (p ++ [a] ++ mid), ← hlen, List.take_left, List.drop_left]
    simp [List.append_assoc]
  rw [h1]
  unfold dupAt
  rw [show p ++ [a] ++ mid ++ [c, c] ++ s = p ++ ([a] ++ mid ++ [c, c] ++ s) by
    simp [List.append_assoc], List.take_left, List.drop_left]
  simp [List.append_assoc]

private theorem getElem_four_blocks (a b c d : T) (n m t : ℕ)
    (ht : t < (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d).length) :
    (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d)[t] =
      if t < n then a else if t < n + m then b else if t < n + m + n then c else d := by
  rw [List.getElem_append]
  split_ifs with h3 h1 h2 h4
  · rw [List.getElem_append]
    simp only [List.length_append, List.length_replicate, show t < n + m by omega, ↓reduceDIte]
    rw [List.getElem_append]
    simp only [List.length_replicate, h1, ↓reduceDIte, List.getElem_replicate]
  · rw [List.getElem_append]
    simp only [List.length_append, List.length_replicate, h2, ↓reduceDIte]
    rw [List.getElem_append]
    simp only [List.length_replicate, h1, ↓reduceDIte, List.getElem_replicate]
  · rw [List.getElem_append]
    simp only [List.length_append, List.length_replicate, h2, ↓reduceDIte, List.getElem_replicate]
  · simp only [List.length_append, List.length_replicate] at h3
    omega
  · simp only [List.length_append, List.length_replicate] at h3
    omega
  · simp only [List.length_append, List.length_replicate] at h3
    omega
  · simp only [List.length_append, List.length_replicate] at h3
    omega
  · rw [List.getElem_replicate]

private theorem dupAt_step_c (a b c d : T) {n m j : ℕ} (hj0 : 0 < j)
    (hj : j < (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d).length)
    (hwj : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d)[j] = c)
    (hwj1 : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d)[j - 1]'(by omega) = b) :
    dupAt (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d) j c =
      List.replicate n a ++ List.replicate m b ++ List.replicate (n + 1) c ++
        List.replicate m d := by
  have hlen : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d).length = n + m + n + m := by
    simp only [List.length_append, List.length_replicate]
  rw [getElem_four_blocks] at hwj hwj1
  by_cases h1 : j < n
  · have hac : a = c := by simpa [h1] using hwj
    have hab : a = b := by simpa [show j - 1 < n by omega] using hwj1
    subst hac hab
    have hblk := dupAt_replicate_block [] (List.replicate m d) (n + m + n) a (i := j)
      (by simp) (by simp; omega)
    simpa [← List.replicate_add, List.append_assoc,
      show n + m + n + 1 = n + m + (n + 1) by omega] using hblk
  · by_cases h2 : j < n + m
    · have hbc : b = c := by simpa [h1, h2] using hwj
      subst hbc
      have hblk := dupAt_replicate_block (List.replicate n a) (List.replicate m d) (m + n) b
        (i := j) (by simp; omega) (by simp; omega)
      simpa [← List.replicate_add, List.append_assoc,
        show m + n + 1 = m + (n + 1) by omega] using hblk
    · by_cases h3 : j < n + m + n
      · have hblk := dupAt_replicate_block (List.replicate n a ++ List.replicate m b)
          (List.replicate m d) n c (i := j) (by simp; omega) (by simp; omega)
        simpa [List.append_assoc] using hblk
      · have hdc : d = c := by simpa [h1, h2, h3] using hwj
        subst hdc
        have hblk := dupAt_replicate_block (List.replicate n a ++ List.replicate m b) [] (n + m) d
          (i := j) (by simp; omega) (by simp; omega)
        simpa [← List.replicate_add, List.append_assoc,
          show n + m + 1 = (n + 1) + m by omega] using hblk

private theorem dupAt_step_a (a b c d : T) {n m i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j < (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d).length)
    (hwi : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d)[i]'(by omega) = a)
    (hwi1 : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d)[i + 1]'(by omega) = b)
    (hwj : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d)[j] = c) :
    dupAt (List.replicate n a ++ List.replicate m b ++ List.replicate (n + 1) c ++
      List.replicate m d) i a =
      List.replicate (n + 1) a ++ List.replicate m b ++ List.replicate (n + 1) c ++
        List.replicate m d := by
  have hlen : (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++
      List.replicate m d).length = n + m + n + m := by
    simp only [List.length_append, List.length_replicate]
  rw [getElem_four_blocks] at hwi hwi1 hwj
  by_cases h1 : i < n
  · have hblk := dupAt_replicate_block []
      (List.replicate m b ++ List.replicate (n + 1) c ++ List.replicate m d) n a (i := i)
      (by simp) (by simp; omega)
    simpa [List.append_assoc] using hblk
  · by_cases h2 : i < n + m
    · have hba : b = a := by simpa [h1, h2] using hwi
      subst hba
      have hblk := dupAt_replicate_block []
        (List.replicate (n + 1) c ++ List.replicate m d) (n + m) b (i := i)
        (by simp) (by simp; omega)
      simpa [← List.replicate_add, List.append_assoc,
        show n + m + 1 = (n + 1) + m by omega] using hblk
    · by_cases h3 : i < n + m + n
      · have hca : c = a := by simpa [h1, h2, h3] using hwi
        subst hca
        by_cases h3' : i + 1 < n + m + n
        · have hcb : c = b := by
            simpa [show ¬ i + 1 < n by omega, show ¬ i + 1 < n + m by omega, h3'] using hwi1
          subst hcb
          have hblk := dupAt_replicate_block [] (List.replicate m d) (n + m + (n + 1)) c (i := i)
            (by simp) (by simp; omega)
          simpa [← List.replicate_add, List.append_assoc,
            show n + m + (n + 1) + 1 = (n + 1) + m + (n + 1) by omega] using hblk
        · have hdb : d = b := by
            simpa [show ¬ i + 1 < n by omega, show ¬ i + 1 < n + m by omega, h3'] using hwi1
          have hdc : d = c := by
            simpa [show ¬ j < n by omega, show ¬ j < n + m by omega,
              show ¬ j < n + m + n by omega] using hwj
          subst hdb hdc
          have hblk := dupAt_replicate_block [] [] (n + m + (n + 1) + m) d (i := i)
            (by simp) (by simp; omega)
          simpa [← List.replicate_add, List.append_assoc,
            show n + m + (n + 1) + m + 1 = (n + 1) + m + (n + 1) + m by omega] using hblk
      · have hda : d = a := by simpa [h1, h2, h3] using hwi
        have hdb : d = b := by
          simpa [show ¬ i + 1 < n by omega, show ¬ i + 1 < n + m by omega,
            show ¬ i + 1 < n + m + n by omega] using hwi1
        have hdc : d = c := by
          simpa [show ¬ j < n by omega, show ¬ j < n + m by omega,
            show ¬ j < n + m + n by omega] using hwj
        subst hda hdb hdc
        have hblk := dupAt_replicate_block [] [] (n + m + (n + 1) + m) d (i := i)
          (by simp) (by simp; omega)
        simpa [← List.replicate_add, List.append_assoc,
          show n + m + (n + 1) + m + 1 = (n + 1) + m + (n + 1) + m by omega] using hblk

private theorem crossSerial_rule1_closed {a b c d : T} {p s : List T} {k n m : ℕ}
    (heq : p ++ [a] ++ List.replicate (k + 1) b ++ [c] ++ s =
      List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d) :
    p ++ [a, a] ++ List.replicate (k + 1) b ++ [c, c] ++ s =
      List.replicate (n + 1) a ++ List.replicate m b ++ List.replicate (n + 1) c ++
        List.replicate m d := by
  let w := List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d
  let i := p.length
  let j := p.length + 1 + (k + 1)
  have hj : j < w.length := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
    change p.length + 1 + (k + 1) <
      (List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d).length
    simp only [List.length_append, List.length_replicate]
    omega
  have hwi : w[i]'(by omega) = a := by
    have hget : w[i]? = some a := by
      dsimp only [w, i]
      rw [← heq]
      simp [List.append_assoc]
    simpa [List.getElem?_eq_getElem (by omega : i < w.length)] using hget
  have hwi1 : w[i + 1]'(by omega) = b := by
    have hget : w[i + 1]? = some b := by
      dsimp only [w, i]
      rw [← heq]
      simp [List.replicate_succ, List.append_assoc]
    simpa [List.getElem?_eq_getElem (by omega : i + 1 < w.length)] using hget
  have hwj1 : w[j - 1]'(by omega) = b := by
    have hget : w[j - 1]? = some b := by
      dsimp only [w, j]
      rw [← heq]
      have hsplit : p ++ [a] ++ List.replicate (k + 1) b ++ [c] ++ s =
          (p ++ [a] ++ List.replicate k b) ++ ([b] ++ [c] ++ s) := by
        rw [List.replicate_succ']
        simp [List.append_assoc]
      rw [hsplit]
      have hlen : (p ++ [a] ++ List.replicate k b).length = p.length + 1 + (k + 1) - 1 := by
        simp only [List.length_append, List.length_singleton, List.length_replicate]
        omega
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp
    simpa [List.getElem?_eq_getElem (by omega : j - 1 < w.length)] using hget
  have hwj : w[j] = c := by
    have hget : w[j]? = some c := by
      dsimp only [w, j]
      rw [← heq]
      have hlen : (p ++ [a] ++ List.replicate (k + 1) b).length = p.length + 1 + (k + 1) := by
        simp only [List.length_append, List.length_singleton, List.length_replicate]
      rw [List.append_assoc (p ++ [a] ++ List.replicate (k + 1) b),
        List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp
    simpa [List.getElem?_eq_getElem hj] using hget
  calc
    p ++ [a, a] ++ List.replicate (k + 1) b ++ [c, c] ++ s
        = dupAt (dupAt (p ++ [a] ++ List.replicate (k + 1) b ++ [c] ++ s) j c) i a := by
          simpa only [i, j, List.length_replicate] using
            (dupAt_insert_pair p (List.replicate (k + 1) b) s a c).symm
    _ = dupAt (dupAt w j c) i a := by rw [heq]
    _ = dupAt (List.replicate n a ++ List.replicate m b ++ List.replicate (n + 1) c ++
          List.replicate m d) i a := by
          rw [dupAt_step_c a b c d (by omega) hj hwj hwj1]
    _ = List.replicate (n + 1) a ++ List.replicate m b ++ List.replicate (n + 1) c ++
          List.replicate m d :=
          dupAt_step_a a b c d (by omega) hj hwi hwi1 hwj

/-- The internal language of `ContextualGrammar.crossSerial a b c d` equals
`Language.crossSerial a b c d`, with no distinctness hypotheses on `a, b, c, d`. -/
theorem language_crossSerial_internal (a b c d : T) :
    (crossSerial a b c d).language .internal = Cslib.Language.crossSerial a b c d := by
  ext w
  constructor
  · intro hw
    refine (crossSerial a b c d).language_ind (fun ax hax => ?_) (fun u v _ hstep ih => ?_) hw
    · simp only [crossSerial, List.mem_singleton] at hax
      exact ⟨1, 1, Nat.le_refl 1, Nat.le_refl 1, by simp [hax]⟩
    · obtain ⟨n, m, hn, hm, rfl⟩ := ih
      obtain ⟨p, x, s, hu, r, hr, hsel, rfl⟩ := (crossSerial a b c d).internalStep_iff.mp hstep
      simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨k, rfl⟩ := (mem_selector_iff a b c x).mp hsel
        refine ⟨n + 1, m, by omega, hm, ?_⟩
        have hstep1 := crossSerial_rule1_closed (by simpa [List.append_assoc] using hu.symm)
        simpa [WordContext.adjoin, List.append_assoc] using hstep1
      · obtain ⟨k, rfl⟩ := (mem_selector_iff b c d x).mp hsel
        refine ⟨n, m + 1, hn, by omega, ?_⟩
        have hrev : s.reverse ++ [d] ++ List.replicate (k + 1) c ++ [b] ++ p.reverse =
            List.replicate m d ++ List.replicate n c ++ List.replicate m b ++
              List.replicate n a := by
          have h := congrArg List.reverse hu.symm
          simpa [List.append_assoc] using h
        have hclosed := crossSerial_rule1_closed hrev
        have hback := congrArg List.reverse hclosed
        simpa [WordContext.adjoin, List.append_assoc] using hback
  · rintro ⟨n, m, hn, hm, rfl⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hn hm
    have hstepN : ∀ r : ℕ,
        List.replicate (r + 1) a ++ [b] ++ List.replicate (r + 1) c ++ [d] ∈
          (crossSerial a b c d).language .internal := by
      intro r
      induction r with
      | zero => exact mem_language_of_mem_axioms (crossSerial a b c d) (by simp [crossSerial])
      | succ r ih =>
        refine mem_language_of_step (crossSerial a b c d) ih
          ((crossSerial a b c d).internalStep_iff.mpr
            ⟨List.replicate r a, [a, b, c], List.replicate r c ++ [d], ?_,
              ⟨{[a]} * ({[b]} * {[b]}∗) * {[c]}, ⟨[a], [c]⟩⟩, by simp [crossSerial],
              (mem_selector_iff a b c _).mpr ⟨0, rfl⟩, ?_⟩)
        · rw [List.replicate_succ' (a := a), List.replicate_succ (a := c)]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
        · rw [List.replicate_succ' (n := r + 1) (a := a), List.replicate_succ' (n := r) (a := a),
            List.replicate_succ (n := r + 1) (a := c), List.replicate_succ (n := r) (a := c)]
          simp only [WordContext.adjoin, List.cons_append, List.nil_append, List.append_assoc]
    induction m' with
    | zero => simpa using hstepN n'
    | succ r ih =>
      refine mem_language_of_step (crossSerial a b c d) ih
        ((crossSerial a b c d).internalStep_iff.mpr
          ⟨List.replicate (n' + 1) a ++ List.replicate r b,
            [b] ++ List.replicate (n' + 1) c ++ [d], List.replicate r d, ?_,
            ⟨{[b]} * ({[c]} * {[c]}∗) * {[d]}, ⟨[b], [d]⟩⟩, by simp [crossSerial],
            (mem_selector_iff b c d _).mpr ⟨n', rfl⟩, ?_⟩)
      · rw [List.replicate_succ' (a := b), List.replicate_succ (a := d)]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      · rw [List.replicate_succ' (n := r + 1) (a := b), List.replicate_succ' (n := r) (a := b),
          List.replicate_succ (n := r + 1) (a := d), List.replicate_succ (n := r) (a := d)]
        simp only [WordContext.adjoin, List.cons_append, List.nil_append, List.append_assoc]

/-- Reversing the language of `ContextualGrammar.crossSerial a b c d` yields the language of
`ContextualGrammar.crossSerial d c b a`, in either derivation mode. -/
theorem language_crossSerial_reverse (a b c d : T) (m : ContextualMode) :
    ((crossSerial a b c d).language m).reverse = (crossSerial d c b a).language m := by
  rw [← language_reverse]
  have hrev_sel : ∀ (x y z : T) (u : List T),
      u ∈ ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T).reverse ↔
        u ∈ ({[z]} * ({[y]} * {[y]}∗) * {[x]} : _root_.Language T) := by
    intro x y z u
    change u.reverse ∈ ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T) ↔ _
    rw [mem_selector_iff, mem_selector_iff]
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · have h := congrArg List.reverse hk
      simpa [List.append_assoc] using h
    · have h := congrArg List.reverse hk
      simpa [List.append_assoc] using h
  have hstep_ext : ∀ u v, (crossSerial a b c d).reverse.ExternalStep u v ↔
      (crossSerial d c b a).ExternalStep u v := by
    intro u v
    constructor <;> rintro ⟨r, hr, hsel, rfl⟩
    · simp only [ContextualGrammar.reverse, crossSerial, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨{[c]} * ({[b]} * {[b]}∗) * {[a]}, ⟨[c], [a]⟩⟩, by simp [crossSerial],
          (hrev_sel a b c u).mp hsel, rfl⟩
      · exact ⟨⟨{[d]} * ({[c]} * {[c]}∗) * {[b]}, ⟨[d], [b]⟩⟩, by simp [crossSerial],
          (hrev_sel b c d u).mp hsel, rfl⟩
    · simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨(⟨{[b]} * ({[c]} * {[c]}∗) * {[d]}, ⟨[b], [d]⟩⟩ : ContextualRule T).reverse,
          by simp [ContextualGrammar.reverse, crossSerial], (hrev_sel b c d u).mpr hsel, rfl⟩
      · exact ⟨(⟨{[a]} * ({[b]} * {[b]}∗) * {[c]}, ⟨[a], [c]⟩⟩ : ContextualRule T).reverse,
          by simp [ContextualGrammar.reverse, crossSerial], (hrev_sel a b c u).mpr hsel, rfl⟩
  have hstep : ∀ u v, (crossSerial a b c d).reverse.Step m u v ↔
      (crossSerial d c b a).Step m u v := by
    cases m with
    | external => exact hstep_ext
    | internal =>
      intro u v
      simp only [Step, InternalStep, PostCorrespondence.Rewrites, hstep_ext]
  ext w
  constructor <;> rintro ⟨ax, hax, hder⟩
  · refine ⟨ax, by simpa [ContextualGrammar.reverse, crossSerial] using hax,
      Relation.ReflTransGen.mono (fun _ _ h => (hstep _ _).mp h) _ _ hder⟩
  · refine ⟨ax, by simpa [ContextualGrammar.reverse, crossSerial] using hax,
      Relation.ReflTransGen.mono (fun _ _ h => (hstep _ _).mpr h) _ _ hder⟩

/-- `Language.crossSerial a b c d` is an internal contextual language with regular selectors. -/
theorem isContextualLanguage_crossSerial (a b c d : T) :
    IsContextualLanguage .internal _root_.Language.IsRegular (Cslib.Language.crossSerial a b c d) :=
  ⟨crossSerial a b c d, hasSelectorFamily_crossSerial_isRegular a b c d,
    language_crossSerial_internal a b c d⟩

private theorem crossSerial_axiom_externalStep_iff (a b c d : T) :
    (∃ v, (crossSerial a b c d).ExternalStep [a, b, c, d] v) ↔ b = c ∧ (a = b ∨ c = d) := by
  constructor
  · rintro ⟨v, r, hr, hsel, -⟩
    simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨k, hk⟩ := (mem_selector_iff a b c [a, b, c, d]).mp hsel
      have hlen := congrArg List.length hk
      simp only [List.length_cons, List.length_nil, List.length_append,
        List.length_replicate] at hlen
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.cons.injEq, and_true, true_and] at hk
      exact ⟨hk.1.symm, Or.inr hk.2.symm⟩
    · obtain ⟨k, hk⟩ := (mem_selector_iff b c d [a, b, c, d]).mp hsel
      have hlen := congrArg List.length hk
      simp only [List.length_cons, List.length_nil, List.length_append,
        List.length_replicate] at hlen
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.cons.injEq, and_true] at hk
      exact ⟨hk.2, Or.inl hk.1⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨[a, a, a, a, d, d], ⟨{[a]} * ({[a]} * {[a]}∗) * {[d]}, ⟨[a], [d]⟩⟩,
        by simp [crossSerial], (mem_selector_iff a a d _).mpr ⟨1, rfl⟩, rfl⟩
    · refine ⟨[a, a, b, b, b, b], ⟨{[a]} * ({[b]} * {[b]}∗) * {[b]}, ⟨[a], [b]⟩⟩,
        by simp [crossSerial], (mem_selector_iff a b b _).mpr ⟨1, rfl⟩, rfl⟩

/-- The external language of `ContextualGrammar.crossSerial a b c d` collapses to the single axiom
`{[a, b, c, d]}` if and only if `b ≠ c ∨ (a ≠ b ∧ c ≠ d)`. -/
theorem language_crossSerial_external_eq_singleton_iff (a b c d : T) :
    (crossSerial a b c d).language .external = {[a, b, c, d]} ↔ b ≠ c ∨ (a ≠ b ∧ c ≠ d) := by
  have hnot : (b ≠ c ∨ (a ≠ b ∧ c ≠ d)) ↔ ¬ (b = c ∧ (a = b ∨ c = d)) := by tauto
  rw [hnot, ← crossSerial_axiom_externalStep_iff]
  constructor
  · rintro heq ⟨v, hstep⟩
    have hv : v ∈ ({[a, b, c, d]} : _root_.Language T) := by
      rw [← heq]
      exact mem_language_of_step (crossSerial a b c d)
        (mem_language_of_mem_axioms (crossSerial a b c d) (by simp [crossSerial])) hstep
    have hveq : v = [a, b, c, d] := hv
    obtain ⟨r, hr, -, hvr⟩ := hstep
    simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      · have hlen := congrArg List.length (hveq.symm.trans hvr)
        simp [WordContext.adjoin] at hlen
  · intro hno
    ext w
    constructor
    · intro hw
      refine (crossSerial a b c d).language_ind (fun ax hax => ?_) (fun u v _ hstep ih => ?_) hw
      · simpa [crossSerial] using hax
      · have hu : u = [a, b, c, d] := ih
        subst hu
        exact absurd ⟨v, hstep⟩ hno
    · intro hw
      have hweq : w = [a, b, c, d] := hw
      subst hweq
      exact mem_language_of_mem_axioms (crossSerial a b c d) (by simp [crossSerial])

private theorem crossSerial_external_eq_of_aaad {a d : T} (had : a ≠ d) :
    (crossSerial a a a d).language .external = {[a, a, a, d], [a, a, a, a, d, d]} := by
  ext w
  constructor
  · intro hw
    refine (crossSerial a a a d).language_ind (fun ax hax => ?_) (fun u v _ hstep ih => ?_) hw
    · simp only [crossSerial, List.mem_singleton] at hax
      exact Or.inl hax
    · obtain ⟨r, hr, hsel, rfl⟩ := hstep
      simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases ih with rfl | rfl
      · rcases hr with rfl | rfl
        · obtain ⟨k, hk⟩ := (mem_selector_iff a a a _).mp hsel
          have hlast := congrArg List.getLast? hk
          simp only [List.getLast?_cons_cons, List.getLast?_singleton,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []), Option.some.injEq] at hlast
          exact absurd hlast.symm had
        · exact Or.inr rfl
      · rcases hr with rfl | rfl
        · obtain ⟨k, hk⟩ := (mem_selector_iff a a a _).mp hsel
          have hlast := congrArg List.getLast? hk
          simp only [List.getLast?_cons_cons, List.getLast?_singleton,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []), Option.some.injEq] at hlast
          exact absurd hlast.symm had
        · obtain ⟨k, hk⟩ := (mem_selector_iff a a d _).mp hsel
          have hlen := congrArg List.length hk
          simp only [List.length_cons, List.length_nil, List.length_append,
            List.length_replicate] at hlen
          have hk3 : k = 3 := by omega
          subst hk3
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
            List.cons.injEq, and_true, true_and] at hk
          exact absurd hk.symm had
  · rintro (rfl | rfl)
    · exact mem_language_of_mem_axioms (crossSerial a a a d) (by simp [crossSerial])
    · exact mem_language_of_step (crossSerial a a a d)
        (mem_language_of_mem_axioms (crossSerial a a a d) (by simp [crossSerial]))
        ⟨⟨{[a]} * ({[a]} * {[a]}∗) * {[d]}, ⟨[a], [d]⟩⟩, by simp [crossSerial],
          (mem_selector_iff a a d _).mpr ⟨1, rfl⟩, rfl⟩

/-- On `ContextualGrammar.crossSerial a b c d`, external mode generates a strictly smaller
language than internal mode if and only if the four symbols are not all equal. -/
theorem language_crossSerial_external_lt_internal_iff (a b c d : T) :
    (crossSerial a b c d).language .external < (crossSerial a b c d).language .internal ↔
      ¬ (a = b ∧ b = c ∧ c = d) := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨_, hnot⟩ ⟨rfl, rfl, rfl⟩
    apply hnot
    rw [language_crossSerial_internal]
    rintro w ⟨n, m, hn, hm, rfl⟩
    have hpow : ∀ k : ℕ,
        List.replicate (2 * k + 4) a ∈ (crossSerial a a a a).language .external := by
      intro k
      induction k with
      | zero => exact mem_language_of_mem_axioms (crossSerial a a a a) (by simp [crossSerial])
      | succ k ih =>
        refine mem_language_of_step (crossSerial a a a a) ih
          ⟨⟨{[a]} * ({[a]} * {[a]}∗) * {[a]}, ⟨[a], [a]⟩⟩, by simp [crossSerial],
            (mem_selector_iff a a a _).mpr ⟨2 * k + 1, by
              rw [show 2 * k + 4 = 1 + (2 * k + 1 + 1) + 1 by omega]
              simp only [List.replicate_add, List.replicate_one]⟩,
            by rw [show 2 * (k + 1) + 4 = 1 + (2 * k + 4) + 1 by omega]
               simp only [WordContext.adjoin, List.replicate_add, List.replicate_one]⟩
    have hw_eq : List.replicate n a ++ List.replicate m a ++
        List.replicate n a ++ List.replicate m a = List.replicate (2 * (n + m - 2) + 4) a := by
      simp only [← List.replicate_add, show n + m + n + m = 2 * (n + m - 2) + 4 by omega]
    rw [hw_eq]
    exact hpow (n + m - 2)
  · intro hne
    refine ⟨external_language_le_internal (crossSerial a b c d), fun hsub => ?_⟩
    by_cases hsing : b ≠ c ∨ (a ≠ b ∧ c ≠ d)
    · have hext := (language_crossSerial_external_eq_singleton_iff a b c d).mpr hsing
      have hmem : [a, a, b, c, c, d] ∈ (crossSerial a b c d).language .internal := by
        rw [language_crossSerial_internal]
        exact ⟨2, 1, by omega, by omega, rfl⟩
      have hbad : [a, a, b, c, c, d] ∈ ({[a, b, c, d]} : _root_.Language T) := hext ▸ hsub hmem
      have hlen := congrArg List.length hbad
      simp at hlen
    · have hbc : b = c := by tauto
      subst hbc
      have hor : a = b ∨ b = d := by tauto
      have hnot_aaad : ∀ {x y : T}, x ≠ y →
          ¬ (crossSerial x x x y).language .internal ≤
              (crossSerial x x x y).language .external := by
        intro x y hxy hle
        have hmem : [x, x, x, x, x, y] ∈ (crossSerial x x x y).language .internal := by
          rw [language_crossSerial_internal]
          exact ⟨2, 1, by omega, by omega, rfl⟩
        have hbad : [x, x, x, x, x, y] ∈ ({[x, x, x, y], [x, x, x, x, y, y]} : _root_.Language T) :=
          crossSerial_external_eq_of_aaad hxy ▸ hle hmem
        change [x, x, x, x, x, y] = [x, x, x, y] ∨ [x, x, x, x, x, y] = [x, x, x, x, y, y] at hbad
        rcases hbad with h1 | h2
        · have hlen := congrArg List.length h1
          simp at hlen
        · simp only [List.cons.injEq, and_true, true_and] at h2
          exact hxy h2
      rcases hor with rfl | rfl
      · exact hnot_aaad (fun h => hne ⟨rfl, rfl, h⟩) hsub
      · refine hnot_aaad (fun h => hne ⟨h.symm, rfl, rfl⟩) fun w hw => ?_
        rw [← language_crossSerial_reverse a b b b] at hw ⊢
        exact hsub hw

end ContextualGrammar

end Cslib
