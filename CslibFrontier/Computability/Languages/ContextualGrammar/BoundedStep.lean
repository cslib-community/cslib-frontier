/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Mathlib.Computability.DFA
import Mathlib.Data.Set.Finite.List
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The external bounded step property and other necessary conditions

A language `L` has the *external bounded step* (EBS) property [Ehrenfeucht, Păun, and Rozenberg,
Section 2.4][EhrenfeuchtPaunRozenberg1997] if there is a constant `p` such that every `x ∈ L`
with `|x| > p` is `x = uyv` for some `y ∈ L` and `0 < |uv| ≤ p`.

## Main results

* `Cslib.IsContextualLanguage.hasExternalBoundedStep`: every external contextual language with
  choice has the EBS property.
* `Cslib.isContextualLanguage_external_iff_hasExternalBoundedStep`: over a finite alphabet, a
  language is an external contextual language with arbitrary choice (`ECC`) iff it has the EBS
  property (Lemma 2.1).
* `Cslib.Language.not_isContextualLanguage_external_abPlusA`,
  `Cslib.Language.not_isContextualLanguage_external_twoB`: `ab⁺a ∉ ECC` (Corollary 2.2) and
  `a*ba*ba* ∉ ECC` (Corollary 2.5).
* `Cslib.IsContextualLanguage.internal_pumping`,
  `Cslib.Language.not_isContextualLanguage_internal_anbncn`: pumping for internal contextual
  languages with choice (Lemma 2.4), and `{aⁿbⁿcⁿ} ∉ ICC` (Corollary 2.4).
* `Cslib.IsContextualLanguage.external_pumping`: pumping for external contextual languages
  without choice (Lemma 2.5).
* `Cslib.isContextualLanguage_internal_of_isRegular`: `REG ⊆ ICC` (Lemma 2.10), via
  `Cslib.exists_rightSided_internal_of_isRegular` (only right contexts `$v` are used).
* `Cslib.Language.not_isContextualLanguage_withoutChoice_twoOrMultipleOfThree`: the regular
  one-letter language `{a²} ∪ {a³ⁿ | n ≥ 1}` is not in `EC ∪ IC`.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

/-- The *external bounded step* property of a language. -/
def HasExternalBoundedStep (L : Language T) : Prop :=
  ∃ p : ℕ, ∀ x ∈ L, p < x.length →
    ∃ y ∈ L, ∃ u v : List T, x = u ++ y ++ v ∧ 0 < (u ++ v).length ∧ (u ++ v).length ≤ p

/-- **Lemma 2.1, "only if" part** [EhrenfeuchtPaunRozenberg1997]: every external contextual
language with choice has the EBS property. -/
theorem IsContextualLanguage.hasExternalBoundedStep {F : Language T → Prop} {L : Language T}
    (h : IsContextualLanguage .external F L) : HasExternalBoundedStep L := by
  obtain ⟨G, -, rfl⟩ := h
  set p := (G.axioms.map List.length).sum +
    (G.rules.map fun r => (r.context.left ++ r.context.right).length).sum with hp
  refine ⟨p, fun x hx => ?_⟩
  refine G.language_ind (P := fun x => p < x.length → ∃ y ∈ G.language .external,
    ∃ u v : List T, x = u ++ y ++ v ∧ 0 < (u ++ v).length ∧ (u ++ v).length ≤ p) ?_ ?_ hx
  · intro a ha hlen
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u v hu hstep ih hlen
    obtain ⟨r, hr, -, rfl⟩ := hstep
    have hc := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : ContextualRule T =>
        (r.context.left ++ r.context.right).length) hr)
    by_cases he : (r.context.left ++ r.context.right).length = 0
    · obtain ⟨hl, hr'⟩ : r.context.left = [] ∧ r.context.right = [] := by simpa using he
      have hv : r.context.adjoin u = u := by simp [WordContext.adjoin, hl, hr']
      rw [hv] at hlen ⊢
      exact ih hlen
    · exact ⟨u, hu, r.context.left, r.context.right, rfl, by omega, by omega⟩

/-- **Lemma 2.1** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, a language is an
external contextual language with arbitrary choice iff it has the EBS property. -/
theorem isContextualLanguage_external_iff_hasExternalBoundedStep [Finite T] {L : Language T} :
    IsContextualLanguage .external (fun _ => True) L ↔ HasExternalBoundedStep L := by
  classical
  refine ⟨IsContextualLanguage.hasExternalBoundedStep, fun ⟨p, hp⟩ => ?_⟩
  -- Axioms: the words of `L` of length at most `p`.
  have hB : {x : List T | x ∈ L ∧ x.length ≤ p}.Finite :=
    (Set.finite_coe_iff.mp (List.finite_length_le T p)).subset fun _ hx => hx.2
  -- Contexts: all `u$v` with `0 < |uv| ≤ p`.
  have hC : {c : WordContext T | 0 < (c.left ++ c.right).length ∧
      (c.left ++ c.right).length ≤ p}.Finite := by
    have : Finite {l : List T | l.length ≤ p} := (List.finite_length_le T p).to_subtype
    let f : {c : WordContext T | 0 < (c.left ++ c.right).length ∧
        (c.left ++ c.right).length ≤ p} →
        {l : List T | l.length ≤ p} × {l : List T | l.length ≤ p} := fun c =>
      (⟨c.val.left, by
          have := c.property.2
          simp only [List.length_append] at this
          change _ ≤ p
          omega⟩,
        ⟨c.val.right, by
          have := c.property.2
          simp only [List.length_append] at this
          change _ ≤ p
          omega⟩)
    have hinj : Function.Injective f := by
      rintro ⟨⟨l₁, r₁⟩, _⟩ ⟨⟨l₂, r₂⟩, _⟩ h
      simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have := Finite.of_injective f hinj
    exact Set.toFinite _
  let G : ContextualGrammar T :=
    ⟨hB.toFinset.toList, hC.toFinset.toList.map fun c => ⟨{x | c.adjoin x ∈ L}, c⟩⟩
  refine ⟨G, fun _ _ => trivial, ?_⟩
  ext x
  constructor
  · intro hx
    refine G.language_ind (fun a ha => ?_) (fun u v _ hstep _ => ?_) hx
    · simp only [G, Finset.mem_toList, Set.Finite.mem_toFinset] at ha
      exact ha.1
    · obtain ⟨r, hr, hu, rfl⟩ := hstep
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
      exact hu
  · intro hx
    induction hlen : x.length using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases hxp : x.length ≤ p
      · exact G.mem_language_of_mem_axioms
          (by simp only [G, Finset.mem_toList, Set.Finite.mem_toFinset]; exact ⟨hx, hxp⟩)
      · obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp x hx (by omega)
        have hyl : y.length < n := by
          rw [← hlen]
          simp only [List.length_append] at hpos ⊢
          omega
        have hyG := ih _ hyl y hy rfl
        refine G.mem_language_of_step hyG ⟨⟨{x | (⟨u, v⟩ : WordContext T).adjoin x ∈ L}, ⟨u, v⟩⟩,
          List.mem_map.mpr ⟨⟨u, v⟩, ?_, rfl⟩, ?_, rfl⟩
        · simp only [Finset.mem_toList, Set.Finite.mem_toFinset]
          exact ⟨hpos, hle⟩
        · exact hx

namespace Language

/-- If every word of `L` contains `c` equally often, and `L` contains arbitrarily long words
beginning and ending with `c`, then `L` lacks the EBS property. -/
theorem not_hasExternalBoundedStep_of_count [DecidableEq T] {L : _root_.Language T} {c : T}
    {k : ℕ} (hcount : ∀ y ∈ L, y.count c = k)
    (hlong : ∀ N, ∃ x ∈ L, N < x.length ∧ x.head? = some c ∧ x.getLast? = some c) :
    ¬ HasExternalBoundedStep L := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx, hlen, hhead, hlast⟩ := hlong p
  obtain ⟨y, hy, u, v, rfl, hpos, -⟩ := hp x hx hlen
  have hc := hcount _ hx
  rw [List.count_append, List.count_append, hcount y hy] at hc
  have hu : u = [] := by
    rcases u with _ | ⟨d, u⟩
    · rfl
    · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp only [List.count_cons_self] at hc
      omega
  have hv : v = [] := by
    by_contra hv
    rw [List.getLast?_append_of_ne_nil _ hv] at hlast
    have := List.count_pos_iff.mpr (List.mem_of_getLast? hlast)
    omega
  subst hu hv
  simp at hpos

/-- `ab⁺a`, for letters `a ≠ b`. -/
def abPlusA (a b : T) : _root_.Language T := {w | ∃ n, w = a :: List.replicate (n + 1) b ++ [a]}

/-- `a*ba*ba*`. -/
def twoB (a b : T) : _root_.Language T :=
  {w | ∃ i j k, w = List.replicate i a ++ b :: List.replicate j a ++ b :: List.replicate k a}

/-- **Corollary 2.2** [EhrenfeuchtPaunRozenberg1997]: `ab⁺a` is not an external contextual
language with choice (it lacks the EBS property). -/
theorem not_isContextualLanguage_external_abPlusA {F : _root_.Language T → Prop} {a b : T}
    (hab : a ≠ b) : ¬ IsContextualLanguage .external F (abPlusA a b) := by
  classical
  intro h
  refine not_hasExternalBoundedStep_of_count (c := a) (k := 2) ?_ ?_ h.hasExternalBoundedStep
  · rintro _ ⟨n, rfl⟩
    simp [List.count_replicate, Ne.symm hab]
  · intro N
    refine ⟨_, ⟨N, rfl⟩, by simp only [List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]; omega, rfl, ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

/-- **Corollary 2.5** [EhrenfeuchtPaunRozenberg1997]: `a*ba*ba*` is not an external contextual
language with choice. The Handbook derives this from Lemma 2.6; we use the EBS property. -/
theorem not_isContextualLanguage_external_twoB {F : _root_.Language T → Prop} {a b : T}
    (hab : a ≠ b) : ¬ IsContextualLanguage .external F (twoB a b) := by
  classical
  intro h
  refine not_hasExternalBoundedStep_of_count (c := b) (k := 2) ?_ ?_ h.hasExternalBoundedStep
  · rintro _ ⟨i, j, k, rfl⟩
    simp [List.count_replicate, hab]
  · intro N
    refine ⟨b :: List.replicate N a ++ [b], ⟨0, N, 0, by simp⟩, by
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
      omega, rfl, ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

/-- In a contextual grammar, every generated word is an axiom, or contains every letter of some
nonempty context of a rule. -/
theorem _root_.Cslib.ContextualGrammar.mem_axioms_or_exists_context (G : ContextualGrammar T)
    {m : ContextualMode} {w : List T} (hw : w ∈ G.language m) :
    w ∈ G.axioms ∨ ∃ r ∈ G.rules, r.context.left ++ r.context.right ≠ [] ∧
      ∀ d ∈ r.context.left ++ r.context.right, d ∈ w := by
  refine G.language_ind (P := fun w => w ∈ G.axioms ∨ ∃ r ∈ G.rules,
    r.context.left ++ r.context.right ≠ [] ∧ ∀ d ∈ r.context.left ++ r.context.right, d ∈ w)
    (fun a ha => .inl ha) (fun u v _ hstep ih => ?_) hw
  have key : ∀ r ∈ G.rules, ∀ p x s, u = p ++ x ++ s → v = p ++ r.context.adjoin x ++ s →
      (v ∈ G.axioms ∨ ∃ r ∈ G.rules, r.context.left ++ r.context.right ≠ [] ∧
        ∀ d ∈ r.context.left ++ r.context.right, d ∈ v) := by
    intro r hr p x s hu hv
    by_cases he : r.context.left ++ r.context.right = []
    · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
      have : v = u := by rw [hv, hu]; simp [WordContext.adjoin, hl, hr']
      rw [this]
      exact ih
    · refine .inr ⟨r, hr, he, fun d hd => ?_⟩
      rw [hv]
      rcases List.mem_append.mp hd with hd | hd <;> simp [WordContext.adjoin, hd]
  cases m with
  | external =>
    obtain ⟨r, hr, -, rfl⟩ := hstep
    exact key r hr [] u [] (by simp) (by simp)
  | internal =>
    obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := G.internalStep_iff.mp hstep
    exact key r hr p x s rfl rfl

end Language

/-- **Lemma 2.4** [EhrenfeuchtPaunRozenberg1997]: internal contextual languages with choice have
a pumping property: there is `p` such that every `z ∈ L` with `|z| > p` is `z = uvwxy` with
`0 < |vx| ≤ p` and `uvⁱwxⁱy ∈ L` for all `i ≥ 0`. -/
theorem IsContextualLanguage.internal_pumping {F : Language T → Prop} {L : Language T}
    (h : IsContextualLanguage .internal F L) :
    ∃ p : ℕ, ∀ z ∈ L, p < z.length → ∃ u v w x y : List T, z = u ++ v ++ w ++ x ++ y ∧
      0 < (v ++ x).length ∧ (v ++ x).length ≤ p ∧
      ∀ i : ℕ, u ++ (List.replicate i v).flatten ++ w ++ (List.replicate i x).flatten ++ y ∈ L := by
  obtain ⟨G, -, rfl⟩ := h
  set p := (G.axioms.map List.length).sum +
    (G.rules.map fun r => (r.context.left ++ r.context.right).length).sum with hp
  refine ⟨p, fun z hz => ?_⟩
  refine G.language_ind (P := fun z => p < z.length → ∃ u v w x y : List T,
    z = u ++ v ++ w ++ x ++ y ∧ 0 < (v ++ x).length ∧ (v ++ x).length ≤ p ∧
      ∀ i : ℕ, u ++ (List.replicate i v).flatten ++ w ++ (List.replicate i x).flatten ++ y ∈
        G.language .internal) ?_ ?_ hz
  · intro a ha hlen
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u₀ v₀ hu₀ hstep ih hlen
    obtain ⟨pre, x₂, suf, rfl, r, hr, hsel, rfl⟩ := G.internalStep_iff.mp hstep
    have hc := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : ContextualRule T =>
        (r.context.left ++ r.context.right).length) hr)
    by_cases he : r.context.left ++ r.context.right = []
    · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
      have hv : pre ++ r.context.adjoin x₂ ++ suf = pre ++ x₂ ++ suf := by
        simp [WordContext.adjoin, hl, hr']
      rw [hv] at hlen ⊢
      exact ih hlen
    · refine ⟨pre, r.context.left, x₂, r.context.right, suf,
        by simp [WordContext.adjoin, List.append_assoc], List.length_pos_iff.mpr he,
        by omega, fun i => ?_⟩
      induction i with
      | zero => simpa using hu₀
      | succ i ih' =>
        have hstep' : G.Step .internal
            (pre ++ (List.replicate i r.context.left).flatten ++ x₂ ++
              (List.replicate i r.context.right).flatten ++ suf)
            (pre ++ (List.replicate i r.context.left).flatten ++ r.context.adjoin x₂ ++
              (List.replicate i r.context.right).flatten ++ suf) :=
          G.internalStep_iff.mpr ⟨pre ++ (List.replicate i r.context.left).flatten, x₂,
            (List.replicate i r.context.right).flatten ++ suf, by simp [List.append_assoc], r,
            hr, hsel, by simp [List.append_assoc]⟩
        have hmem := G.mem_language_of_step ih' hstep'
        have hL : (List.replicate (i + 1) r.context.left).flatten =
            (List.replicate i r.context.left).flatten ++ r.context.left := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        have hR : (List.replicate (i + 1) r.context.right).flatten =
            r.context.right ++ (List.replicate i r.context.right).flatten := by
          rw [List.replicate_succ, List.flatten_cons]
        rw [hL, hR]
        convert hmem using 1
        simp [WordContext.adjoin, List.append_assoc]

/-- **Lemma 2.5** [EhrenfeuchtPaunRozenberg1997]: external contextual languages without choice
have a pumping property: there is `p` such that every `z ∈ L` with `|z| > p` is `z = uyv` with
`0 < |uv| ≤ p` and `uⁱyvⁱ ∈ L` for all `i ≥ 0`. -/
theorem IsContextualLanguage.external_pumping {L : Language T}
    (h : IsContextualLanguage .external (· = ⊤) L) :
    ∃ p : ℕ, ∀ z ∈ L, p < z.length → ∃ u y v : List T, z = u ++ y ++ v ∧
      0 < (u ++ v).length ∧ (u ++ v).length ≤ p ∧
      ∀ i : ℕ, (List.replicate i u).flatten ++ y ++ (List.replicate i v).flatten ∈ L := by
  obtain ⟨G, hG, rfl⟩ := h
  set p := (G.axioms.map List.length).sum +
    (G.rules.map fun r => (r.context.left ++ r.context.right).length).sum with hp
  refine ⟨p, fun z hz => ?_⟩
  refine G.language_ind (P := fun z => p < z.length → ∃ u y v : List T, z = u ++ y ++ v ∧
      0 < (u ++ v).length ∧ (u ++ v).length ≤ p ∧
      ∀ i : ℕ, (List.replicate i u).flatten ++ y ++ (List.replicate i v).flatten ∈
        G.language .external) ?_ ?_ hz
  · intro a ha hlen
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u₀ v₀ hu₀ hstep ih hlen
    obtain ⟨r, hr, -, rfl⟩ := hstep
    have hc := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : ContextualRule T =>
        (r.context.left ++ r.context.right).length) hr)
    by_cases he : r.context.left ++ r.context.right = []
    · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
      have hv : r.context.adjoin u₀ = u₀ := by simp [WordContext.adjoin, hl, hr']
      rw [hv] at hlen ⊢
      exact ih hlen
    · refine ⟨r.context.left, u₀, r.context.right, rfl, List.length_pos_iff.mpr he, by omega,
        fun i => ?_⟩
      induction i with
      | zero => simpa using hu₀
      | succ i ih' =>
        have hmem := G.mem_language_of_step (m := .external) ih' ⟨r, hr, by rw [hG r hr]; trivial,
          rfl⟩
        have hL : (List.replicate (i + 1) r.context.left).flatten =
            r.context.left ++ (List.replicate i r.context.left).flatten := by
          rw [List.replicate_succ, List.flatten_cons]
        have hR : (List.replicate (i + 1) r.context.right).flatten =
            (List.replicate i r.context.right).flatten ++ r.context.right := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        rw [hL, hR]
        convert hmem using 1
        simp [WordContext.adjoin, List.append_assoc]

/-- **Lemma 2.10** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, every regular language
is generated by an internal contextual grammar with choice and right contexts only (the Handbook's
remark after the proof, `REG ⊆ rICC`). As in the Handbook, the contexts are `$v` with
`1 ≤ |v| ≤ n₀` (the number of transition maps of a DFA), and `$v` may be adjoined to `w` when `w`
and `wv` induce the same transition map. -/
theorem exists_rightSided_internal_of_isRegular [Finite T] {L : Language T}
    (hL : _root_.Language.IsRegular L) :
    ∃ G : ContextualGrammar T, (∀ r ∈ G.rules, r.context.left = []) ∧
      G.language .internal = L := by
  classical
  obtain ⟨σ, hσ, M, rfl⟩ := hL
  -- The transition map of a word.
  let tr : List T → σ → σ := fun w q => M.evalFrom q w
  have tr_mem : ∀ u x x' v, tr x = tr x' →
      (u ++ x ++ v ∈ M.accepts ↔ u ++ x' ++ v ∈ M.accepts) := by
    intro u x x' v h
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    have := congrFun h (M.evalFrom M.start u)
    simp only [tr] at this
    rw [this]
  set n := Fintype.card (σ → σ) with hn
  have hB : {x : List T | x ∈ M.accepts ∧ x.length ≤ n}.Finite :=
    (Set.finite_coe_iff.mp (List.finite_length_le T n)).subset fun _ hx => hx.2
  have hC : {v : List T | 0 < v.length ∧ v.length ≤ n}.Finite :=
    (Set.finite_coe_iff.mp (List.finite_length_le T n)).subset fun _ hv => hv.2
  let G : ContextualGrammar T :=
    ⟨hB.toFinset.toList, hC.toFinset.toList.map fun v => ⟨{x | tr x = tr (x ++ v)}, ⟨[], v⟩⟩⟩
  refine ⟨G, fun r hr => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr; rfl, ?_⟩
  ext x
  constructor
  · intro hx
    refine G.language_ind (fun a ha => ?_) (fun u w hu hstep ih => ?_) hx
    · simp only [G, Finset.mem_toList, Set.Finite.mem_toFinset] at ha
      exact ha.1
    · obtain ⟨p, y, s, rfl, r, hr, hy, rfl⟩ := G.internalStep_iff.mp hstep
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      have := (tr_mem p y (y ++ v) s hy).mp ih
      simpa [WordContext.adjoin, List.append_assoc] using this
  · intro hx
    induction hlen : x.length using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      by_cases hxn : x.length ≤ n
      · exact G.mem_language_of_mem_axioms
          (by simp only [G, Finset.mem_toList, Set.Finite.mem_toFinset]; exact ⟨hx, hxn⟩)
      -- Two prefixes of length at most `n` induce the same transition map.
      obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (n + 1) => tr (x.take i)) (by simp [hn])
      wlog hlt : i < j generalizing i j
      · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      have hi : (i : ℕ) < j := hlt
      have hj : (j : ℕ) ≤ x.length := by have := j.isLt; omega
      set u₁ := x.take i
      set u₃ := (x.take j).drop i
      set rest := x.drop j
      have h1 : x.take j = u₁ ++ u₃ := by
        conv_lhs => rw [← List.take_append_drop i (x.take j)]
        rw [List.take_take, min_eq_left hi.le]
      have hsplit : x = u₁ ++ u₃ ++ rest := by
        rw [← h1]
        exact (List.take_append_drop j x).symm
      have hu₃ : u₃.length = j - i := by
        simp only [u₃, List.length_drop, List.length_take, min_eq_left hj]
      have hsel : tr u₁ = tr (u₁ ++ u₃) := by rw [← h1]; exact hij
      have hx' : [] ++ u₁ ++ rest ∈ M.accepts := by
        rw [hsplit] at hx
        exact (tr_mem [] (u₁ ++ u₃) u₁ rest hsel.symm).mp (by simpa using hx)
      have hlen' : ([] ++ u₁ ++ rest).length < m := by
        rw [← hlen, hsplit]
        simp only [List.nil_append, List.length_append]
        omega
      have hmem := ih _ hlen' _ hx' rfl
      have hstep : G.Step .internal ([] ++ u₁ ++ rest) x :=
        G.internalStep_iff.mpr ⟨[], u₁, rest, rfl, ⟨{x | tr x = tr (x ++ u₃)}, ⟨[], u₃⟩⟩,
          List.mem_map.mpr ⟨u₃, by
            simp only [Finset.mem_toList, Set.Finite.mem_toFinset]
            have := j.isLt
            exact ⟨by omega, by omega⟩, rfl⟩, hsel, by
            rw [hsplit]
            simp [WordContext.adjoin]⟩
      exact G.mem_language_of_step hmem hstep

/-- **Lemma 2.10** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, every regular language
is an internal contextual language with choice. -/
theorem isContextualLanguage_internal_of_isRegular [Finite T] {L : Language T}
    (hL : _root_.Language.IsRegular L) : IsContextualLanguage .internal (fun _ => True) L := by
  obtain ⟨G, -, hG⟩ := exists_rightSided_internal_of_isRegular hL
  exact ⟨G, fun _ _ => trivial, hG⟩

namespace Language

/-- **Corollary 2.4** [EhrenfeuchtPaunRozenberg1997]: for distinct letters, `{aⁿbⁿcⁿ | n ≥ 1}` is
not an internal contextual language with choice. -/
theorem not_isContextualLanguage_internal_anbncn {F : _root_.Language T → Prop} {a b c : T}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ IsContextualLanguage .internal F {w | ∃ n, w = List.replicate (n + 1) a ++
      List.replicate (n + 1) b ++ List.replicate (n + 1) c} := by
  classical
  intro h
  obtain ⟨p, hp⟩ := h.internal_pumping
  obtain ⟨u, v, w, x, y, hz, hpos, -, hi⟩ :=
    hp (List.replicate (p + 1) a ++ List.replicate (p + 1) b ++ List.replicate (p + 1) c)
      ⟨p, rfl⟩ (by simp only [List.length_append, List.length_replicate]; omega)
  obtain ⟨n₀, e₀⟩ := hi 0
  obtain ⟨n₂, e₂⟩ := hi 2
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at e₀
  have r₂ : ∀ l : List T, (List.replicate 2 l).flatten = l ++ l := fun l => by
    simp [List.replicate_succ]
  rw [r₂, r₂] at e₂
  -- Each of `a, b, c` occurs equally often in `v ++ x`, and at least once.
  have hcount : ∀ d, d = a ∨ d = b ∨ d = c → (v ++ x).count d = p - n₀ := by
    intro d hd
    have cnt : ∀ n, (List.replicate (n + 1) a ++ List.replicate (n + 1) b ++
        List.replicate (n + 1) c).count d = n + 1 := by
      intro n
      rcases hd with rfl | rfl | rfl <;>
        simp [List.count_replicate, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    have h1 := congrArg (List.count d) hz
    have h2 := congrArg (List.count d) e₀
    rw [cnt] at h1 h2
    simp only [List.count_append] at h1 h2 ⊢
    omega
  have hk : 0 < p - n₀ := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    have hez : e ∈ List.replicate (p + 1) a ++ List.replicate (p + 1) b ++
        List.replicate (p + 1) c := by
      rw [hz]
      rcases List.mem_append.mp he with h | h <;> simp [h]
    have hd : e = a ∨ e = b ∨ e = c := by
      simp only [List.mem_append, List.mem_replicate] at hez
      rcases hez with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ <;> simp [h]
    rw [← hcount e hd]
    exact List.count_pos_iff.mpr he
  have hmem : ∀ d, d = a ∨ d = b ∨ d = c → d ∈ v ∨ d ∈ x := fun d hd =>
    List.mem_append.mp (List.count_pos_iff.mp (by rw [hcount d hd]; exact hk))
  -- In a word of the language, letters appear in the order `a`, `b`, `c`.
  let rk : T → ℕ := fun d => if d = a then 0 else if d = b then 1 else 2
  have hsorted : (List.replicate (n₂ + 1) a ++ List.replicate (n₂ + 1) b ++
      List.replicate (n₂ + 1) c).Pairwise (fun s t => rk s ≤ rk t) := by
    simp [List.pairwise_append, List.pairwise_replicate, rk, hab.symm, hac.symm, hbc.symm]
  rw [← e₂] at hsorted
  have hpure : ∀ l : List T, (l ++ l).Pairwise (fun s t => rk s ≤ rk t) →
      ∀ s ∈ l, ∀ t ∈ l, rk s = rk t := by
    intro l hl s hs t ht
    have := (List.pairwise_append.mp hl).2.2
    exact le_antisymm (this s hs t ht) (this t ht s hs)
  have hv := hpure v (hsorted.sublist (List.IsInfix.sublist
    ⟨u, w ++ (x ++ x) ++ y, by simp only [List.append_assoc]⟩))
  have hx := hpure x (hsorted.sublist (List.IsInfix.sublist
    ⟨u ++ (v ++ v) ++ w, y, by simp only [List.append_assoc]⟩))
  have rka : rk a = 0 := by simp [rk]
  have rkb : rk b = 1 := by simp [rk, hab.symm]
  have rkc : rk c = 2 := by simp [rk, hac.symm, hbc.symm]
  rcases hmem a (.inl rfl) with ha | ha <;> rcases hmem b (.inr (.inl rfl)) with hb | hb <;>
    rcases hmem c (.inr (.inr rfl)) with hc | hc
  · have := hv _ ha _ hb; omega
  · have := hv _ ha _ hb; omega
  · have := hv _ ha _ hc; omega
  · have := hx _ hb _ hc; omega
  · have := hv _ hb _ hc; omega
  · have := hx _ ha _ hc; omega
  · have := hx _ ha _ hb; omega
  · have := hx _ ha _ hb; omega

/-- `{a²} ∪ {a³ⁿ | n ≥ 1}`. -/
def twoOrMultipleOfThree (a : T) : _root_.Language T :=
  {w | w = List.replicate 2 a ∨ ∃ n, w = List.replicate (3 * (n + 1)) a}

/-- From **Section 2.5** [EhrenfeuchtPaunRozenberg1997]: the regular one-letter language
`{a²} ∪ {a³ⁿ | n ≥ 1}` is neither an external nor an internal contextual language without
choice. -/
theorem not_isContextualLanguage_withoutChoice_twoOrMultipleOfThree (m : ContextualMode)
    (a : T) : ¬ IsContextualLanguage m (· = ⊤) (twoOrMultipleOfThree a) := by
  rintro ⟨G, hG, hL⟩
  set N := (G.axioms.map List.length).sum with hN
  have hlong : List.replicate (3 * (N + 1)) a ∈ G.language m := by rw [hL]; exact .inr ⟨N, rfl⟩
  rcases G.mem_axioms_or_exists_context hlong with hax | ⟨r, hr, hne, hctx⟩
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hax)
    simp only [List.length_replicate] at this
    omega
  set k := (r.context.left ++ r.context.right).length with hk
  have hkpos : 0 < k := List.length_pos_iff.mpr hne
  -- Adjoining the context of `r` to `aʲ` gives `aʲ⁺ᵏ`.
  have hadj : ∀ j, List.replicate j a ∈ G.language m →
      List.replicate (j + k) a ∈ G.language m := by
    intro j hj
    have hstep : G.Step m (List.replicate j a) (r.context.adjoin (List.replicate j a)) := by
      have hext : G.ExternalStep (List.replicate j a) (r.context.adjoin (List.replicate j a)) :=
        ⟨r, hr, by rw [hG r hr]; trivial, rfl⟩
      cases m
      exacts [hext, hext.internalStep]
    have heq : r.context.adjoin (List.replicate j a) = List.replicate (j + k) a := by
      refine List.eq_replicate_iff.mpr ⟨?_, fun d hd => ?_⟩
      · simp only [WordContext.adjoin, List.length_append, List.length_replicate, hk]
        omega
      · simp only [WordContext.adjoin, List.mem_append, List.mem_replicate] at hd
        rcases hd with (hd | ⟨-, hd⟩) | hd
        · exact List.eq_of_mem_replicate (hctx d (List.mem_append_left _ hd))
        · exact hd
        · exact List.eq_of_mem_replicate (hctx d (List.mem_append_right _ hd))
    rw [← heq]
    exact G.mem_language_of_step hj hstep
  have len : ∀ j, List.replicate j a ∈ G.language m → j = 2 ∨ ∃ n, j = 3 * (n + 1) := by
    intro j hj
    rw [hL] at hj
    rcases hj with hj | ⟨n, hj⟩
    · exact .inl (by simpa using congrArg List.length hj)
    · exact .inr ⟨n, by simpa using congrArg List.length hj⟩
  have h3 := len _ (hadj _ hlong)
  have h2 := len _ (hadj 2 (by rw [hL]; exact .inl rfl))
  omega

end Language

end Cslib
