/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.Code.RegularDecision

/-!
# Deciding prefix, suffix and infix codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes of prefix codes, suffix codes and infix codes as decidable for regular languages. This
module proves these three entries: for a finite DFA `M` over a finite alphabet, it is decidable
whether `M.accepts` is prefix-free, suffix-free or infix-free.

Each property fails exactly when some pattern of states can be reached, so the decision
procedures quantify over the finitely many states and use decidable reachability
(`DFA.ReachesFrom`). For instance, `M.accepts` is prefix-free exactly when no accepting state
that can be reached from the start state can reach an accepting state again through a nonempty
word (`isPrefixFree_accepts_iff`). Suffix and infix conditions run two copies of `M` in parallel
(`DFA.evalFrom_inter_self`).

## Main definitions

* `DFA.ReachesFrom M p P`: some word leads `M` from `p` to a state satisfying `P`.

## Main results

* `DFA.instDecidableReachesFrom`: reachability in a finite DFA is decidable.
* `Cslib.Language.isPrefixFree_accepts_iff`, `Cslib.Language.isSuffixFree_accepts_iff`,
  `Cslib.Language.isInfixFree_accepts_iff`: automaton characterizations.
* `Cslib.Language.instDecidableIsPrefixFreeAccepts`,
  `Cslib.Language.instDecidableIsSuffixFreeAccepts`,
  `Cslib.Language.instDecidableIsInfixFreeAccepts`: the three decidability results.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace DFA

variable {α : Type*} {σ : Type*} (M : DFA α σ)

/-- Some word leads `M` from the state `p` to a state satisfying `P`. -/
def ReachesFrom (p : σ) (P : σ → Prop) : Prop :=
  ∃ w : List α, P (M.evalFrom p w)

theorem reachesFrom_iff {p : σ} {P : σ → Prop} :
    M.ReachesFrom p P ↔ ∃ w : List α, P (M.evalFrom p w) :=
  Iff.rfl

/-- Reachability in a finite DFA over a finite alphabet is decidable. -/
instance instDecidableReachesFrom [Fintype α] [Fintype σ] [DecidableEq σ] (p : σ)
    (P : σ → Prop) [DecidablePred P] : Decidable (M.ReachesFrom p P) :=
  decidable_of_iff (∃ w, w ∈ (DFA.mk M.step p {s | P s}).accepts) Iff.rfl

/-- Two copies of `M` run in parallel. -/
theorem evalFrom_inter_self (p q : σ) (w : List α) :
    (M.inter M).evalFrom (p, q) w = (M.evalFrom p w, M.evalFrom q w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons a w ih => simp only [evalFrom_cons, inter_step, ih]

end DFA

namespace Cslib.Language

open InformationTheory DFA

variable {α : Type*} {σ : Type*} (M : DFA α σ)

private theorem eval_append' (x y : List α) : M.eval (x ++ y) = M.evalFrom (M.eval x) y :=
  M.evalFrom_of_append _ _ _

/-- `M.accepts` is prefix-free iff no accepting state reachable from the start state reaches an
accepting state through a nonempty word. -/
theorem isPrefixFree_accepts_iff :
    IsPrefixFree M.accepts ↔ ∀ q : σ, M.ReachesFrom M.start (· = q) → q ∈ M.accept →
      ∀ a : α, ¬ M.ReachesFrom (M.step q a) (· ∈ M.accept) := by
  constructor
  · rintro h _ ⟨u, rfl⟩ hu a ⟨v, hv⟩
    have hy : u ++ a :: v ∈ M.accepts := by
      rw [mem_accepts, eval_append']
      exact hv
    have := congrArg List.length (h u hu _ hy (List.prefix_append _ _))
    simp at this
  · rintro h x hx y hy ⟨t, rfl⟩
    rcases t with _ | ⟨a, v⟩
    · simp
    · replace hy : M.eval (x ++ a :: v) ∈ M.accept := hy
      rw [eval_append'] at hy
      exact (h _ ⟨x, rfl⟩ hx a ⟨v, hy⟩).elim

/-- `M.accepts` is suffix-free iff no state `p` reachable through a nonempty word has a word that
leads both the start state and `p` to accepting states. -/
theorem isSuffixFree_accepts_iff :
    IsSuffixFree M.accepts ↔ ∀ a : α, ∀ p : σ, M.ReachesFrom (M.step M.start a) (· = p) →
      ¬ (M.inter M).ReachesFrom (M.start, p) (fun s => s.1 ∈ M.accept ∧ s.2 ∈ M.accept) := by
  constructor
  · rintro h a _ ⟨u, rfl⟩ ⟨x, hx⟩
    rw [evalFrom_inter_self] at hx
    have hy : (a :: u) ++ x ∈ M.accepts := by
      rw [mem_accepts, eval_append']
      exact hx.2
    have := congrArg List.length (h x hx.1 _ hy (List.suffix_append _ _))
    simp at this
    omega
  · rintro h x hx y hy ⟨t, rfl⟩
    rcases t with _ | ⟨a, u⟩
    · simp
    · replace hy : M.eval (a :: u ++ x) ∈ M.accept := hy
      rw [eval_append'] at hy
      refine (h a _ ⟨u, rfl⟩ ⟨x, ?_⟩).elim
      rw [evalFrom_inter_self]
      exact ⟨hx, hy⟩

/-- `M.accepts` is infix-free iff there are no states `p` and `r` and words `s, x, t` with
`s` or `t` nonempty such that `s` leads from the start state to `p`, `x` leads the start state
to an accepting state and `p` to `r`, and `t` leads `r` to an accepting state. -/
theorem isInfixFree_accepts_iff :
    IsInfixFree M.accepts ↔
      (∀ a : α, ∀ p r : σ, M.ReachesFrom (M.step M.start a) (· = p) →
        (M.inter M).ReachesFrom (M.start, p) (fun s => s.1 ∈ M.accept ∧ s.2 = r) →
        ¬ M.ReachesFrom r (· ∈ M.accept)) ∧
      (∀ p r : σ, M.ReachesFrom M.start (· = p) →
        (M.inter M).ReachesFrom (M.start, p) (fun s => s.1 ∈ M.accept ∧ s.2 = r) →
        ∀ a : α, ¬ M.ReachesFrom (M.step r a) (· ∈ M.accept)) := by
  constructor
  · intro h
    have key : ∀ s x t : List α, x ∈ M.accepts → s ++ x ++ t ∈ M.accepts →
        s = [] ∧ t = [] := by
      intro s x t hx hy
      have := congrArg List.length (h x hx _ hy ⟨s, t, rfl⟩)
      simp only [List.length_append] at this
      exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    refine ⟨?_, ?_⟩
    · rintro a _ _ ⟨s, rfl⟩ ⟨x, hx⟩ ⟨t, ht⟩
      rw [evalFrom_inter_self] at hx
      obtain ⟨hx, rfl⟩ := hx
      have hy : (a :: s) ++ x ++ t ∈ M.accepts := by
        rw [mem_accepts, eval_append', eval_append']
        exact ht
      exact List.cons_ne_nil _ _ (key _ _ _ hx hy).1
    · rintro _ _ ⟨s, rfl⟩ ⟨x, hx⟩ a ⟨t, ht⟩
      rw [evalFrom_inter_self] at hx
      obtain ⟨hx, rfl⟩ := hx
      have hy : s ++ x ++ a :: t ∈ M.accepts := by
        rw [mem_accepts, eval_append', eval_append']
        exact ht
      exact List.cons_ne_nil _ _ (key _ _ _ hx hy).2
  · rintro ⟨hA, hB⟩ x hx y hy ⟨s, t, rfl⟩
    replace hy : M.eval (s ++ x ++ t) ∈ M.accept := hy
    rw [eval_append', eval_append'] at hy
    rcases s with _ | ⟨a, s⟩
    · rcases t with _ | ⟨a, t⟩
      · simp
      · refine (hB _ _ ⟨[], rfl⟩ ⟨x, ?_⟩ a ⟨t, hy⟩).elim
        rw [evalFrom_inter_self]
        exact ⟨hx, rfl⟩
    · refine (hA a _ _ ⟨s, rfl⟩ ⟨x, ?_⟩ ⟨t, hy⟩).elim
      rw [evalFrom_inter_self]
      exact ⟨hx, rfl⟩

variable [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred (· ∈ M.accept)]

/-- Jürgensen–Konstantinidis, Table 9.1: it is decidable whether a regular language is a prefix
code (prefix-free). -/
instance instDecidableIsPrefixFreeAccepts : Decidable (IsPrefixFree M.accepts) :=
  decidable_of_iff _ (isPrefixFree_accepts_iff M).symm

/-- Jürgensen–Konstantinidis, Table 9.1: it is decidable whether a regular language is a suffix
code (suffix-free). -/
instance instDecidableIsSuffixFreeAccepts : Decidable (IsSuffixFree M.accepts) :=
  decidable_of_iff _ (isSuffixFree_accepts_iff M).symm

/-- Jürgensen–Konstantinidis, Table 9.1: it is decidable whether a regular language is an infix
code (infix-free). -/
instance instDecidableIsInfixFreeAccepts : Decidable (IsInfixFree M.accepts) :=
  -- The conjunction is too large for instance search to split on its own.
  @decidable_of_iff _ _ (isInfixFree_accepts_iff M).symm
    (instDecidableAnd (dp := inferInstance) (dq := inferInstance))

end Cslib.Language
