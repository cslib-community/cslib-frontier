/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds
import CslibFrontier.Computability.Communication.Lifting.OrderedHalves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simulating comparisons by halving public rows

One split costs two bits. If one half holds too few private rows, Alice keeps its
complement and retries the comparison. Otherwise Bob chooses the half where the
comparison has a fixed answer. Only the second case consumes a comparison.
This original argument separates the protocol construction from the later choice
of suitable sets of private representatives.

## Main result

* `exists_comparison_split` gives a bit protocol and a list of exceptional row sets.
  The list is fixed before the private rows and the column are chosen.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {X Y Z : Type*} [DecidableEq X]

private def sufficient (S U : Finset X) (j c : ℕ) (L : Finset (Finset X)) : Prop :=
  0 < (S ∩ U).card ∧ ∀ T ∈ L,
    ((S ∩ T).card : ℝ) < (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c * (S ∩ U).card

private def realizes (S U : Finset X) (j : ℕ) (p : RealProtocol X Y Z) (y : Y) (z : Z) : Prop :=
  ∃ T : Finset X, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧ 0 < (S ∩ T).card ∧
    ∀ x ∈ T, p.run x y = z

private theorem realizes_step {S U V : Finset X} {j : ℕ}
    {p p' : RealProtocol X Y Z} {y : Y} {z : Z} (hs : V ⊆ U) (hc : 2 * V.card = U.card)
    (he : ∀ x ∈ V, p.run x y = p'.run x y)
    (h : realizes S V j p' y z) : realizes S U (j + 1) p y z := by
  obtain ⟨T, hT, hcard, hpos, hrun⟩ := h
  refine ⟨T, hT.trans hs, ?_, hpos, fun x hx => (he x (hT hx)).trans (hrun x hx)⟩
  rw [← hc, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left _ hcard

private theorem sufficient_step {S U V : Finset X} {j c c' : ℕ} {L L' : Finset (Finset X)}
    (h : sufficient S U (j + 1) c L) (hL : L' ⊆ L)
    (hV : (31 / 32 : ℝ) * (1 / 32 : ℝ) ^ c * (S ∩ U).card ≤
      (1 / 32 : ℝ) ^ c' * (S ∩ V).card) : sufficient S V j c' L' := by
  have hs : 0 < ((S ∩ U).card : ℝ) := Nat.cast_pos.mpr h.1
  refine ⟨?_, fun T hT => (h.2 T (hL hT)).trans_le ?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hV
    exact hV.not_gt (by positivity)
  · rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    rw [mul_assoc] at hV
    exact mul_le_mul_of_nonneg_left hV (by positivity)

private theorem exception_count {A B C D : Finset (Finset X)} {j c : ℕ}
    (ha : (A.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ (c + 1))
    (hb : (B.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ (c + 1))
    (hc : (C.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c)
    (hd : (D.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c) :
    ((A ∪ B ∪ (C ∪ D)).card : ℝ) ≤ (9 / 4 : ℝ) ^ (j + 1) * 16 ^ (c + 1) := by
  have h := (card_union_le (A ∪ B) (C ∪ D)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le C D))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, pow_succ, pow_succ _ c]
  rw [pow_succ] at ha hb
  have hpos : 0 ≤ (9 / 4 : ℝ) ^ j * 16 ^ c := by positivity
  linarith

private theorem sufficient_retry {S U V : Finset X} {j c : ℕ} {L L' : Finset (Finset X)}
    (h : sufficient S U (j + 1) c L) (hL : L' ⊆ L)
    (hV : (31 / 32 : ℝ) * (S ∩ U).card ≤ (S ∩ V).card) : sufficient S V j c L' := by
  apply sufficient_step h hL
  rw [mul_comm (31 / 32 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hV (by positivity)

private theorem sufficient_advance {S U V : Finset X} {j c : ℕ} {L L' : Finset (Finset X)}
    (h : sufficient S U (j + 1) (c + 1) L) (hL : L' ⊆ L)
    (hV : (1 / 32 : ℝ) * (S ∩ U).card ≤ (S ∩ V).card) : sufficient S V j c L' := by
  apply sufficient_step h hL
  rw [pow_succ, mul_comm (31 / 32 : ℝ), mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [show 0 ≤ ((S ∩ U).card : ℝ) from Nat.cast_nonneg _]

private noncomputable def splitProtocol (U A B : Finset X) (a : X → ℝ) (b : Y → ℝ)
    (retryA retryB advanceA advanceB : Protocol (Finset X) Y Z) :
    Protocol (Finset X) Y Z :=
  let small (S V : Finset X) := ((S ∩ V).card : ℝ) < (1 / 32 : ℝ) * (S ∩ U).card
  .alice (fun S => decide (small S A ∨ small S B))
    (.bob (fun y => decide (∀ x ∈ A, a x < b y)) advanceB advanceA)
    (.alice (fun S => decide (small S A)) retryA retryB)

private theorem run_split {j c : ℕ} {U A B : Finset X}
    {a : X → ℝ} {b : Y → ℝ} {p₀ p₁ : RealProtocol X Y Z}
    {r₀ r₁ q₀ q₁ : Protocol (Finset X) Y Z} {L₀ L₁ M₀ M₁ : Finset (Finset X)}
    (hab : A ∪ B = U) (hsum : ∀ S, (S ∩ A).card + (S ∩ B).card = (S ∩ U).card)
    (ha : 2 * A.card = U.card) (hb : 2 * B.card = U.card)
    (hord : ∀ x ∈ A, ∀ x' ∈ B, a x ≤ a x')
    (hr₀ : ∀ S, sufficient S A j (c + 1) L₀ → ∀ y,
      realizes S A j (.query a b p₀ p₁) y (r₀.run S y))
    (hr₁ : ∀ S, sufficient S B j (c + 1) L₁ → ∀ y,
      realizes S B j (.query a b p₀ p₁) y (r₁.run S y))
    (hq₀ : ∀ S, sufficient S A j c M₀ → ∀ y, realizes S A j p₀ y (q₀.run S y))
    (hq₁ : ∀ S, sufficient S B j c M₁ → ∀ y, realizes S B j p₁ y (q₁.run S y))
    (S : Finset X) (hS : sufficient S U (j + 1) (c + 1) (L₀ ∪ L₁ ∪ (M₀ ∪ M₁))) (y : Y) :
    realizes S U (j + 1) (.query a b p₀ p₁) y
      ((splitProtocol U A B a b r₀ r₁ q₀ q₁).run S y) := by
  have hA : A ⊆ U := hab ▸ subset_union_left
  have hB : B ⊆ U := hab ▸ subset_union_right
  have heq : ((S ∩ A).card : ℝ) + (S ∩ B).card = (S ∩ U).card := by
    exact_mod_cast hsum S
  simp only [splitProtocol, Protocol.run_alice, Protocol.run_bob, Bool.cond_decide]
  split
  · rename_i hsmall
    split
    · rename_i hs
      apply realizes_step hB hb (fun _ _ => rfl)
      exact hr₁ S (sufficient_retry hS (subset_union_right.trans subset_union_left)
        (by linarith)) y
    · rename_i hs
      have ht := hsmall.resolve_left hs
      apply realizes_step hA ha (fun _ _ => rfl)
      exact hr₀ S (sufficient_retry hS (subset_union_left.trans subset_union_left)
        (by linarith)) y
  · rename_i hlarge
    obtain ⟨h₀, h₁⟩ := not_or.mp hlarge
    split
    · rename_i hlt
      apply realizes_step hA ha (p' := p₀)
      · intro x hx
        rw [RealProtocol.run, ite_eq_left (hlt x hx)]
      exact hq₀ S (sufficient_advance hS (subset_union_left.trans subset_union_right)
        (le_of_not_gt h₀)) y
    · rename_i hge
      push Not at hge
      obtain ⟨w, hw, hw'⟩ := hge
      apply realizes_step hB hb (p' := p₁)
      · intro x hx
        rw [RealProtocol.run, ite_eq_right (not_lt.mpr (hw'.trans (hord w hw x hx)))]
      exact hq₁ S (sufficient_advance hS (subset_union_right.trans subset_union_right)
        (le_of_not_gt h₁)) y

private theorem split_aux (j : ℕ) (p : RealProtocol X Y Z) {c : ℕ}
    (hc : p.depth ≤ c) (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L : Finset (Finset X)) (q : Protocol (Finset X) Y Z),
      (L.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X, sufficient S U j c L → ∀ y, realizes S U j p y (q.run S y) := by
  induction j generalizing p c U with
  | zero =>
    obtain ⟨z⟩ : Nonempty Z := by
      clear hc
      induction p with
      | output z => exact ⟨z⟩
      | query _ _ _ _ ih _ => exact ih
    refine ⟨{U}, .output z, ?_, ?_, by simp, ?_⟩
    · simpa using (one_le_pow₀ (n := c) (by norm_num : (1 : ℝ) ≤ 16))
    · simp
    · intro S hs y
      have hbad := hs.2 U (mem_singleton_self _)
      rw [pow_zero, one_mul] at hbad
      exact False.elim (hbad.not_ge (mul_le_of_le_one_left (Nat.cast_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num))))
  | succ j ih =>
    cases p with
    | output z =>
      refine ⟨∅, .output z, ?_, by simp, by simp, ?_⟩
      · rw [card_empty, Nat.cast_zero]
        positivity
      · intro S hs y
        exact ⟨U, Subset.rfl, Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)), hs.1,
          fun _ _ => rfl⟩
    | query a b p₀ p₁ =>
      have hdep := hc
      rw [RealProtocol.depth] at hdep
      cases c with
      | zero => omega
      | succ c =>
        rw [pow_succ'] at hU
        obtain ⟨A, B, hab, hsum, ha, hb, hord⟩ :=
          exists_ordered_halves U (dvd_trans (dvd_mul_right _ _) hU) a
        have hdA : 2 ^ j ∣ A.card :=
          Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (ha.symm ▸ hU)
        have hdB : 2 ^ j ∣ B.card :=
          Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hb.symm ▸ hU)
        obtain ⟨L₀, r₀, hl₀, hl₀', hr₀, hr₀'⟩ := ih _ hc A hdA
        obtain ⟨L₁, r₁, hl₁, hl₁', hr₁, hr₁'⟩ := ih _ hc B hdB
        obtain ⟨M₀, q₀, hm₀, hm₀', hq₀, hq₀'⟩ := ih p₀ (c := c) (by omega) A hdA
        obtain ⟨M₁, q₁, hm₁, hm₁', hq₁, hq₁'⟩ := ih p₁ (c := c) (by omega) B hdB
        refine ⟨L₀ ∪ L₁ ∪ (M₀ ∪ M₁), splitProtocol U A B a b r₀ r₁ q₀ q₁,
          exception_count hl₀ hl₁ hm₀ hm₁, ?_, ?_,
          run_split hab hsum ha hb hord hr₀' hr₁' hq₀' hq₁'⟩
        · intro T hT
          rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          simp only [mem_union] at hT
          rcases hT with (h | h) | (h | h)
          · rw [hl₀' T h, ha]
          · rw [hl₁' T h, hb]
          · rw [hm₀' T h, ha]
          · rw [hm₁' T h, hb]
        · simp only [splitProtocol, Protocol.depth_alice, Protocol.depth_bob]
          omega

/-- For a real protocol of depth at most `c`, `j` halvings suffice on every private
set `S` whose intersections with the listed exceptional sets are small. The bit protocol
simulates the output uniformly over a public row set `T` of relative size at least
`2^(-j)` meeting `S`. This works for every column with the same list. -/
theorem exists_comparison_split (p : RealProtocol X Y Z) {c j : ℕ} (hc : p.depth ≤ c)
    (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L : Finset (Finset X)) (q : Protocol (Finset X) Y Z),
      (L.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X, S ⊆ U → 0 < S.card →
        (∀ T ∈ L, ((S ∩ T).card : ℝ) < (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c * S.card) →
        ∀ y, ∃ T : Finset X, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧ 0 < (S ∩ T).card ∧
          ∀ x ∈ T, p.run x y = q.run S y := by
  obtain ⟨L, q, hL, hT, hq, h⟩ := split_aux j p hc U hU
  refine ⟨L, q, hL, hT, hq, fun S hs hp he => h S ?_⟩
  rw [sufficient, inter_eq_left.mpr hs]
  exact ⟨hp, he⟩

end Cslib.Communication.Lifting
