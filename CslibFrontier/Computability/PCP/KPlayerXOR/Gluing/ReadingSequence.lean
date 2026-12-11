/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Order.PiLex
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Abel

/-!
# Free-Group Reading Sequences, Stack Invariants, and Lexicographic Descent

This pure free-group module formalizes the left-to-right stack reduction of signed words of length
`N` and the associated lexicographic reading sequences ([Braverman and Minzer, §3.2 Definition 3.2
and Lemmas 3.3–3.4][BravermanMinzer2026]), with zero dependence on complex numbers, `PMF`, or XOR
game definitions.

## Main definitions

* `Cslib.PCP.GeneralizedXORGame.stackAt`: stack of uncancelled index positions after reading the
  first `r` letters of a signed word.
* `Cslib.PCP.GeneralizedXORGame.readingSeq`: lexicographic profile of stack heights in
  `Lex (Fin (N + 1) → Fin (N + 1))`.
* `Cslib.PCP.GeneralizedXORGame.popPartner`, `.partnerIdx`: pop-partner position matched by the
  stack reduction at step `r`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.stackAt_end_eq_nil`: a word reducing to `1` in `FreeGroup α`
  empties its stack at `r = N`.
* `Cslib.PCP.GeneralizedXORGame.sum_glued_targets_eq`: replacing push targets by `0` and pop
  targets by `t_r - t_a` preserves the total signed sum in any additive commutative group.
* `Cslib.PCP.GeneralizedXORGame.freeGroup_partner_eq_one`: partner-reindexed words reduce to `1`
  in `FreeGroup β`.
* `Cslib.PCP.GeneralizedXORGame.readingSeq_partner_lt`: strict lexicographic descent for
  partner-reindexed words with strictly smaller reading sequence.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP.GeneralizedXORGame

open Finset

/-! ### Stack evolution and reading sequences -/

/-- Single stack step when reading a letter `(word r, sign r)` from left to right. -/
private def pushPop {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (st : List (Fin N)) (r : Fin N) : List (Fin N) :=
  match st with
  | [] => [r]
  | a :: rest =>
    if word a = word r ∧ sign a = !sign r then rest
    else r :: a :: rest

/-- The stack of uncancelled index positions after reading the first `r` letters (`r ≤ N`). -/
def stackAt {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) : (r : ℕ) → r ≤ N → List (Fin N)
  | 0, _ => []
  | r + 1, hr => pushPop word sign (stackAt word sign r (Nat.le_of_succ_le hr)) ⟨r, hr⟩

/-- Stack height after reading `r` letters is at most `r`. -/
theorem stackAt_length_le {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N), (stackAt word sign r hr).length ≤ r
  | 0, _ => le_rfl
  | r + 1, hr => by
    dsimp only [stackAt, pushPop]
    have ih := stackAt_length_le word sign r (Nat.le_of_succ_le hr)
    cases hst : stackAt word sign r (Nat.le_of_succ_le hr) with
    | nil => simp
    | cons a rest =>
      rw [hst] at ih
      dsimp only [List.length_cons] at ih ⊢
      split_ifs <;> simp <;> omega

/-- The **reading sequence** of `(word, sign)` ([BravermanMinzer2026]):
tracks the reduced-word length `(stackAt word sign r).length` for `r = 0, …, N`, ordered
lexicographically in `Lex (Fin (N + 1) → Fin (N + 1))`. -/
@[expose] def readingSeq {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) : Lex (Fin (N + 1) → Fin (N + 1)) :=
  toLex fun r : Fin (N + 1) =>
    ⟨(stackAt word sign r.val (Nat.lt_succ_iff.mp r.isLt)).length,
      Nat.lt_succ_of_le ((stackAt_length_le word sign r.val _).trans (Nat.lt_succ_iff.mp r.isLt))⟩

/-- Partner position of step `r : Fin N`: if step `r` pops index `a` from the stack, returns
`some a`; if step `r` pushes, returns `none`. -/
def popPartner {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (r : Fin N) : Option (Fin N) :=
  match stackAt word sign r.val (Nat.le_of_lt r.isLt) with
  | [] => none
  | a :: _ =>
    if word a = word r ∧ sign a = !sign r then some a else none

/-- Index paired with step `r`: its popped partner `a` when `popPartner = some a`, or `r` itself
when step `r` pushes. -/
@[expose] def partnerIdx {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (r : Fin N) : Fin N :=
  (popPartner word sign r).getD r

/-! ### Reusable stack-step and free-group cancellation helpers -/

private theorem finRange_take_succ {N r : ℕ} (hr : r < N) :
    (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [⟨r, hr⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega)]
  simp

private theorem freeGroup_cancel_pair {α : Type*} (x : α) {b₁ b₂ : Bool} (hb : b₁ = !b₂) :
    FreeGroup.mk [(x, b₁)] * FreeGroup.mk [(x, b₂)] = 1 := by
  classical
  rw [FreeGroup.mul_mk, hb]
  exact FreeGroup.reduce.exact (by simp [FreeGroup.reduce])

private theorem popPartner_some_spec {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) {r a : Fin N}
    (hpop : popPartner word sign r = some a) :
    ∃ rest, stackAt word sign r.val (Nat.le_of_lt r.isLt) = a :: rest ∧
      word a = word r ∧ sign a = !sign r ∧ stackAt word sign (r.val + 1) r.isLt = rest := by
  dsimp only [popPartner] at hpop
  cases hst : stackAt word sign r.val (Nat.le_of_lt r.isLt) with
  | nil => rw [hst] at hpop; exact nomatch hpop
  | cons a' rest =>
    rw [hst] at hpop
    dsimp only at hpop
    by_cases hc : word a' = word r ∧ sign a' = !sign r
    · rw [ite_eq_left hc] at hpop
      have ha : a' = a := Option.some.inj hpop
      subst ha
      refine ⟨rest, rfl, hc.1, hc.2, ?_⟩
      dsimp only [stackAt, pushPop]
      rw [hst]
      dsimp only
      exact ite_eq_left hc
    · rw [ite_eq_right hc] at hpop
      exact nomatch hpop

private theorem stackAt_succ_of_popPartner_none {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) {r : Fin N}
    (hpop : popPartner word sign r = none) :
    stackAt word sign (r.val + 1) r.isLt = r :: stackAt word sign r.val (Nat.le_of_lt r.isLt) := by
  dsimp only [popPartner] at hpop
  dsimp only [stackAt, pushPop]
  cases hst : stackAt word sign r.val (Nat.le_of_lt r.isLt) with
  | nil => rfl
  | cons a rest =>
    rw [hst] at hpop
    dsimp only at hpop ⊢
    by_cases hc : word a = word r ∧ sign a = !sign r
    · rw [ite_eq_left hc] at hpop; exact nomatch hpop
    · exact ite_eq_right hc

private theorem stackAt_length_pred_le_succ {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (r : Fin N) :
    (stackAt word sign r.val (Nat.le_of_lt r.isLt)).length ≤
      (stackAt word sign (r.val + 1) r.isLt).length + 1 := by
  cases hpop : popPartner word sign r with
  | none =>
    rw [stackAt_succ_of_popPartner_none word sign hpop]
    simp only [List.length_cons]
    omega
  | some a =>
    obtain ⟨rest, hst, -, -, hnext⟩ := popPartner_some_spec word sign hpop
    rw [hst, hnext]
    simp

private theorem stackAt_mem_lt {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) :
    ∀ (s : ℕ) (hs : s ≤ N), ∀ k ∈ stackAt word sign s hs, k.val < s
  | 0, _, _, hk => nomatch hk
  | s + 1, hs, k, hk => by
    have ih := stackAt_mem_lt word sign s (Nat.le_of_succ_le hs)
    cases hpop : popPartner word sign ⟨s, hs⟩ with
    | none =>
      rw [stackAt_succ_of_popPartner_none word sign hpop] at hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact Nat.lt_succ_self s
      · exact Nat.lt_succ_of_lt (ih k hk')
    | some a =>
      obtain ⟨rest, hst, -, -, hnext⟩ := popPartner_some_spec word sign hpop
      rw [hnext] at hk
      exact Nat.lt_succ_of_lt (ih k (hst ▸ List.mem_cons_of_mem a hk))

/-! ### Free-group invariants, target sums, and lexicographic descent -/

/-- Stack invariant in `FreeGroup α`: the reversed stack is always reduced and evaluates to the
prefix product of the first `r` letters. -/
private theorem stackAt_freeGroup_inv {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N),
      FreeGroup.IsReduced ((stackAt word sign r hr).reverse.map fun k => (word k, sign k)) ∧
      FreeGroup.mk ((stackAt word sign r hr).reverse.map fun k => (word k, sign k)) =
        FreeGroup.mk (((List.finRange N).take r).map fun k => (word k, sign k))
  | 0, _ => ⟨by simp [stackAt, FreeGroup.IsReduced], by simp [stackAt]⟩
  | r + 1, hr => by
    obtain ⟨hred, hmk⟩ := stackAt_freeGroup_inv word sign r (Nat.le_of_succ_le hr)
    have hmk_next :
        FreeGroup.mk (((List.finRange N).take (r + 1)).map fun k => (word k, sign k)) =
        FreeGroup.mk ((stackAt word sign r (Nat.le_of_succ_le hr)).reverse.map
          fun k => (word k, sign k)) *
        FreeGroup.mk [(word ⟨r, hr⟩, sign ⟨r, hr⟩)] := by
      rw [finRange_take_succ hr, List.map_append, List.map_singleton, ← FreeGroup.mul_mk, hmk]
    dsimp only [stackAt, pushPop]
    cases hst : stackAt word sign r (Nat.le_of_succ_le hr) with
    | nil =>
      rw [hst] at hmk_next
      refine ⟨by simp [FreeGroup.IsReduced], ?_⟩
      simpa only [List.reverse_nil, List.map_nil, List.reverse_singleton, List.map_singleton,
        ← FreeGroup.one_eq_mk, one_mul] using hmk_next.symm
    | cons a rest =>
      rw [hst] at hred hmk_next
      dsimp only
      split_ifs with hcancel
      · obtain ⟨hw, hs⟩ := hcancel
        rw [List.reverse_cons, List.map_append, List.map_singleton] at hred hmk_next
        refine ⟨(List.isChain_append.mp hred).1, ?_⟩
        rw [hmk_next, ← FreeGroup.mul_mk, mul_assoc, hw, freeGroup_cancel_pair _ hs, mul_one]
      · refine ⟨?_, ?_⟩
        · rw [List.reverse_cons, List.map_append, List.map_singleton,
            FreeGroup.IsReduced, List.isChain_append]
          refine ⟨hred, List.isChain_singleton _, fun x hx y hy => ?_⟩
          rw [(Option.mem_some_iff.mp hy).symm]
          have hlast : ((a :: rest).reverse.map fun k => (word k, sign k)).getLast? =
              some (word a, sign a) := by
            rw [List.reverse_cons, List.map_append, List.map_singleton,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rfl
          rw [hlast] at hx
          rw [(Option.mem_some_iff.mp hx).symm]
          intro hw_eq
          by_contra hs_ne
          exact hcancel ⟨hw_eq, Bool.eq_not_of_ne hs_ne⟩
        · rw [hmk_next, List.reverse_cons, List.map_append, List.map_singleton, ← FreeGroup.mul_mk]

/-- When a free-group word reduces to `1`, the final stack at `r = N` is empty. -/
theorem stackAt_end_eq_nil {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool)
    (h1 : FreeGroup.mk (List.ofFn fun r : Fin N => (word r, sign r)) = 1) :
    stackAt word sign N le_rfl = [] := by
  obtain ⟨hred, hmk⟩ := stackAt_freeGroup_inv word sign N le_rfl
  have htake : ((List.finRange N).take N).map (fun k => (word k, sign k)) =
      List.ofFn fun r : Fin N => (word r, sign r) := by
    rw [List.take_of_length_le (by simp), List.ofFn_eq_map]
  rw [htake, h1] at hmk
  have htoWord : FreeGroup.toWord (FreeGroup.mk
      ((stackAt word sign N le_rfl).reverse.map fun k => (word k, sign k))) = [] := by
    rw [hmk, FreeGroup.toWord_one]
  rw [FreeGroup.toWord_mk, hred.reduce_eq] at htoWord
  exact List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp htoWord)

/-- Two words with the same sign vector and identical reading-sequence prefix up to `r` produce
the exact same stack at step `r`. -/
theorem stackAt_eq_of_length_eq {α β : Type*} [DecidableEq α] [DecidableEq β] {N : ℕ}
    (w₁ : Fin N → α) (w₂ : Fin N → β) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N),
      (∀ (s : ℕ) (hs : s ≤ r),
        (stackAt w₁ sign s (hs.trans hr)).length = (stackAt w₂ sign s (hs.trans hr)).length) →
      stackAt w₁ sign r hr = stackAt w₂ sign r hr
  | 0, _, _ => rfl
  | r + 1, hr, hlen => by
    have hprev : stackAt w₁ sign r (Nat.le_of_succ_le hr) =
        stackAt w₂ sign r (Nat.le_of_succ_le hr) :=
      stackAt_eq_of_length_eq w₁ w₂ sign r (Nat.le_of_succ_le hr)
        fun s hs => hlen s (Nat.le_succ_of_le hs)
    have hcur := hlen (r + 1) le_rfl
    dsimp only [stackAt, pushPop] at hcur ⊢
    rw [hprev] at hcur ⊢
    cases hst : stackAt w₂ sign r (Nat.le_of_succ_le hr) with
    | nil => rfl
    | cons a rest =>
      rw [hst] at hcur
      dsimp only at hcur ⊢
      by_cases h1 : w₁ a = w₁ ⟨r, hr⟩ ∧ sign a = !sign ⟨r, hr⟩ <;>
        by_cases h2 : w₂ a = w₂ ⟨r, hr⟩ ∧ sign a = !sign ⟨r, hr⟩
      · rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_left h1, ite_eq_right h2] at hcur; simp only [List.length_cons] at hcur; omega
      · rw [ite_eq_right h1, ite_eq_left h2] at hcur; simp only [List.length_cons] at hcur; omega
      · rw [ite_eq_right h1, ite_eq_right h2]

/-- Same word prefix up to `r` yields the same stack at step `r`. -/
private theorem stackAt_eq_of_word_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (w₁ w₂ : Fin N → α) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N),
      (∀ k : Fin N, k.val < r → w₁ k = w₂ k) →
      stackAt w₁ sign r hr = stackAt w₂ sign r hr
  | 0, _, _ => rfl
  | r + 1, hr, hw => by
    have hprev := stackAt_eq_of_word_eq w₁ w₂ sign r (Nat.le_of_succ_le hr)
      (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    dsimp only [stackAt, pushPop]
    rw [hprev]
    cases hst : stackAt w₂ sign r (Nat.le_of_succ_le hr) with
    | nil => rfl
    | cons a rest =>
      dsimp only
      have ha_lt : a.val < r :=
        stackAt_mem_lt w₂ sign r (Nat.le_of_succ_le hr) a (hst ▸ List.mem_cons_self)
      rw [hw a (Nat.lt_succ_of_lt ha_lt), hw ⟨r, hr⟩ (Nat.lt_succ_self r)]

/-- Stack invariant for target sums in any additive commutative group: replacing push targets by
`0` and pop targets by `t_r - t_a` preserves the total signed target sum once the stack empties
at `r = N`. -/
theorem sum_glued_targets_eq {α G : Type*} [DecidableEq α] [AddCommGroup G] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (t : Fin N → G)
    (h1 : stackAt word sign N le_rfl = []) :
    (∑ r : Fin N,
      let dt := match popPartner word sign r with
        | some a => t r - t a
        | none => 0
      if sign r then dt else -dt) =
    ∑ r : Fin N, if sign r then t r else -t r := by
  let sval (k : Fin N) : G := if sign k then t k else -t k
  let gval (k : Fin N) : G :=
    let dt := match popPartner word sign k with
      | some a => t k - t a
      | none => 0
    if sign k then dt else -dt
  have hinv : ∀ (r : ℕ) (hr : r ≤ N),
      (((List.finRange N).take r).map gval).sum +
        ((stackAt word sign r hr).map sval).sum =
      (((List.finRange N).take r).map sval).sum := by
    intro r
    induction r with
    | zero => intro _; simp [stackAt]
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      rw [finRange_take_succ hr, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      cases hpop : popPartner word sign ⟨r, hr⟩ with
      | none =>
        have hg0 : gval ⟨r, hr⟩ = 0 := by dsimp only [gval]; rw [hpop]; split_ifs <;> simp
        rw [stackAt_succ_of_popPartner_none word sign hpop, List.map_cons, List.sum_cons, hg0,
          add_zero, ← hprev]
        abel
      | some a =>
        obtain ⟨rest, hst, -, hs, hnext⟩ := popPartner_some_spec word sign hpop
        rw [hst, List.map_cons, List.sum_cons] at hprev
        have hgpop : gval ⟨r, hr⟩ = sval ⟨r, hr⟩ + sval a := by
          dsimp only [gval, sval]; rw [hpop]
          cases hsr : sign ⟨r, hr⟩ <;> simp [hs, hsr] <;> abel
        rw [hnext, hgpop, ← hprev]
        abel
  have hN := hinv N le_rfl
  rw [h1, List.map_nil, List.sum_nil, add_zero, List.take_of_length_le (by simp)] at hN
  have hsum_eq (f : Fin N → G) : ∑ r : Fin N, f r = ((List.finRange N).map f).sum := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [hsum_eq gval, hsum_eq sval]
  exact hN

/-- Stack invariant in `FreeGroup β`: replacing each letter `r` by `g (partnerIdx r)` yields a
word that reduces to `1` in `FreeGroup β` once `stackAt N = []`. -/
theorem freeGroup_partner_eq_one {α β : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (g : Fin N → β)
    (h1 : stackAt word sign N le_rfl = []) :
    FreeGroup.mk (List.ofFn fun r : Fin N => (g (partnerIdx word sign r), sign r)) = 1 := by
  have hinv : ∀ (r : ℕ) (hr : r ≤ N),
      FreeGroup.mk (((List.finRange N).take r).map fun k => (g (partnerIdx word sign k), sign k)) =
        FreeGroup.mk ((stackAt word sign r hr).reverse.map fun k => (g k, sign k)) := by
    intro r
    induction r with
    | zero => intro _; simp [stackAt]
    | succ r ih =>
      intro hr
      rw [finRange_take_succ hr, List.map_append, List.map_singleton, ← FreeGroup.mul_mk,
        ih (Nat.le_of_succ_le hr)]
      cases hpop : popPartner word sign ⟨r, hr⟩ with
      | none =>
        rw [stackAt_succ_of_popPartner_none word sign hpop, List.reverse_cons, List.map_append,
          List.map_singleton, ← FreeGroup.mul_mk, partnerIdx, hpop, Option.getD_none]
      | some a =>
        obtain ⟨rest, hst, -, hs, hnext⟩ := popPartner_some_spec word sign hpop
        rw [hst, hnext, partnerIdx, hpop, Option.getD_some, List.reverse_cons, List.map_append,
          List.map_singleton, ← FreeGroup.mul_mk, mul_assoc, freeGroup_cancel_pair (g a) hs,
          mul_one]
  have hN := hinv N le_rfl
  rw [h1, List.reverse_nil, List.map_nil, ← FreeGroup.one_eq_mk,
    List.take_of_length_le (by simp), ← List.ofFn_eq_map] at hN
  exact hN

/-- If two words `w₁` and `w₂` have identical stacks at steps `r` and `r + 1`, and `w₂` pops `a`
at step `r`, then `w₁ a = w₁ r`. -/
theorem word_eq_of_popPartner {N : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]
    (w₁ : Fin N → A) (w₂ : Fin N → B) (sign : Fin N → Bool) (r a : Fin N)
    (hpop : popPartner w₂ sign r = some a)
    (hst_r : stackAt w₁ sign r.val (Nat.le_of_lt r.isLt) =
        stackAt w₂ sign r.val (Nat.le_of_lt r.isLt))
    (hst_r1 : stackAt w₁ sign (r.val + 1) r.isLt = stackAt w₂ sign (r.val + 1) r.isLt) :
    w₁ a = w₁ r := by
  obtain ⟨rest, hst, -, -, hnext⟩ := popPartner_some_spec w₂ sign hpop
  cases hpop1 : popPartner w₁ sign r with
  | none =>
    have hbad := congrArg List.length
      ((stackAt_succ_of_popPartner_none w₁ sign hpop1).symm.trans (hst_r1.trans hnext))
    rw [hst_r, hst] at hbad
    simp only [List.length_cons] at hbad
    omega
  | some a₁ =>
    obtain ⟨rest₁, hst₁, hw₁, -, -⟩ := popPartner_some_spec w₁ sign hpop1
    rw [hst_r, hst] at hst₁
    exact (List.cons.inj hst₁).1 ▸ hw₁

/-- Right-copy lexicographic descent ([BravermanMinzer2026]): if `readingSeq wⱼ sign` is
strictly smaller than `readingSeq wStar sign`, then the partner-reindexed word
`r ↦ wⱼ (partnerIdx wStar sign r)` also has reading sequence strictly smaller than `wStar`. -/
theorem readingSeq_partner_lt {A B : Type*} [DecidableEq A] [DecidableEq B] {N : ℕ}
    (wStar : Fin N → A) (wJ : Fin N → B) (sign : Fin N → Bool)
    (hlt : readingSeq wJ sign < readingSeq wStar sign) :
    readingSeq (fun r => wJ (partnerIdx wStar sign r)) sign < readingSeq wStar sign := by
  obtain ⟨m, hm_eq, hm_lt⟩ := hlt
  have hprefix (k : Fin N) (hk : k.val < m.val) : wJ (partnerIdx wStar sign k) = wJ k := by
    cases hpop : popPartner wStar sign k with
    | none => dsimp only [partnerIdx]; rw [hpop]; rfl
    | some a =>
      dsimp only [partnerIdx]
      rw [hpop]
      have hk1_lt_m : k.val + 1 < m.val := by
        rcases (Nat.succ_le_of_lt hk).eq_or_lt with heq | hlt'
        · exfalso
          have hlen_k : (stackAt wJ sign k.val (Nat.le_of_lt k.isLt)).length =
              (stackAt wStar sign k.val (Nat.le_of_lt k.isLt)).length :=
            congrArg Fin.val (hm_eq ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ (Fin.mk_lt_mk.mpr hk))
          have hlen_m : (stackAt wJ sign (k.val + 1) k.isLt).length <
              (stackAt wStar sign (k.val + 1) k.isLt).length := by
            rw [show m = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ from Fin.ext heq.symm] at hm_lt
            exact Fin.mk_lt_mk.mp hm_lt
          obtain ⟨rest, hst, -, -, hnext⟩ := popPartner_some_spec wStar sign hpop
          have hstep := stackAt_length_pred_le_succ wJ sign k
          rw [hlen_k, hst, List.length_cons] at hstep
          rw [hnext] at hlen_m
          omega
        · exact hlt'
      have hst_k := stackAt_eq_of_length_eq wJ wStar sign k.val (Nat.le_of_lt k.isLt) fun s hs =>
        congrArg Fin.val (hm_eq ⟨s, Nat.lt_succ_of_le (hs.trans (Nat.le_of_lt k.isLt))⟩
          (Fin.mk_lt_mk.mpr (lt_of_le_of_lt hs hk)))
      have hst_k1 := stackAt_eq_of_length_eq wJ wStar sign (k.val + 1) k.isLt fun s hs =>
        congrArg Fin.val (hm_eq ⟨s, Nat.lt_succ_of_le (hs.trans k.isLt)⟩
          (Fin.mk_lt_mk.mpr (lt_of_le_of_lt hs hk1_lt_m)))
      exact word_eq_of_popPartner wJ wStar sign k a hpop hst_k hst_k1
  refine ⟨m, fun s hs => ?_, ?_⟩
  · have hst_eq := stackAt_eq_of_word_eq (fun r => wJ (partnerIdx wStar sign r)) wJ sign s.val
      (Nat.lt_succ_iff.mp s.isLt) (fun k hk => hprefix k (lt_trans hk (Fin.mk_lt_mk.mp hs)))
    exact (Fin.ext (congrArg List.length hst_eq)).trans (hm_eq s hs)
  · have hst_eq := stackAt_eq_of_word_eq (fun r => wJ (partnerIdx wStar sign r)) wJ sign m.val
      (Nat.lt_succ_iff.mp m.isLt) (fun k hk => hprefix k hk)
    have h1 : ofLex (readingSeq (fun r => wJ (partnerIdx wStar sign r)) sign) m =
        ofLex (readingSeq wJ sign) m := Fin.ext (congrArg List.length hst_eq)
    change ofLex (readingSeq (fun r => wJ (partnerIdx wStar sign r)) sign) m <
      ofLex (readingSeq wStar sign) m
    rw [h1]
    exact hm_lt

end Cslib.PCP.GeneralizedXORGame
