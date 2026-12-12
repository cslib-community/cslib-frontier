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
comparison has a fixed answer on at least half of his current columns. Only the
second case consumes a comparison or discards any columns.
This original argument separates the protocol construction from the later choice
of suitable sets of private representatives.

## Main results

* `exists_dense_comparison_split` gives a bit protocol producing the same answer
  as the real protocol on a rectangle. The public list of possible row sets
  and the exceptional sets are fixed before either private input is chosen.
* `exists_tight_comparison_split` uses a smaller threshold for falling back to a
  retry. It gives a smaller exponential rate in the number of row halvings at
  the cost of a larger factor per comparison.
* `exists_comparison_split` gives a bit protocol and a list of exceptional row sets.
  The list is fixed before the private rows and the column are chosen.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {X Y Z : Type*} [DecidableEq X]

private def sufficient (ε : ℝ) (S U : Finset X) (j c : ℕ) (L : Finset (Finset X)) : Prop :=
  0 < (S ∩ U).card ∧ ∀ T ∈ L,
    ((S ∩ T).card : ℝ) < (1 - ε) ^ j * ε ^ c * (S ∩ U).card

private def realizes (ε : ℝ) (S U : Finset X) (j c : ℕ) (H : Finset (Finset X))
    (p : RealProtocol X Y Z) (V : Finset Y) (z : Z) : Prop :=
  ∃ T ∈ H, ∃ W : Finset Y, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧
    W ⊆ V ∧ V.card ≤ W.card * 2 ^ c ∧
    (1 - ε) ^ j * ε ^ c * (S ∩ U).card ≤ ((S ∩ T).card : ℝ) ∧
    ∀ x ∈ T, ∀ y ∈ W, p.run x y = z

private def simulates (ε : ℝ) (U : Finset X) (j c : ℕ) (L H : Finset (Finset X))
    (p : RealProtocol X Y Z) (q : Protocol (Finset X) (Finset Y) Z) : Prop :=
  ∀ S, sufficient ε S U j c L → ∀ V, realizes ε S U j c H p V (q.run S V)

private theorem realizes_step {ε : ℝ} (hε : 0 < ε) (hε' : 0 < 1 - ε)
    {S U A : Finset X} {j c c' d : ℕ}
    {L H L' H' : Finset (Finset X)} {p p' : RealProtocol X Y Z}
    {q : Protocol (Finset X) (Finset Y) Z} {V V' : Finset Y}
    (hS : sufficient ε S U (j + 1) c L) (h : simulates ε A j c' L' H' p' q)
    (hL : L' ⊆ L) (hH : H' ⊆ H) (hs : A ⊆ U) (ha : 2 * A.card = U.card)
    (hd : c' + d = c) (hv : V' ⊆ V) (hV : V.card ≤ V'.card * 2 ^ d)
    (hA : (1 - ε) * ε ^ c * (S ∩ U).card ≤ ε ^ c' * (S ∩ A).card)
    (he : ∀ x ∈ A, ∀ y ∈ V', p.run x y = p'.run x y) :
    realizes ε S U (j + 1) c H p V (q.run S V') := by
  have hbound : (1 - ε) ^ (j + 1) * ε ^ c * (S ∩ U).card ≤
      (1 - ε) ^ j * ε ^ c' * (S ∩ A).card := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    rw [mul_assoc] at hA
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hpos : 0 < (S ∩ A).card := by
    have hsu : 0 < ((S ∩ U).card : ℝ) := Nat.cast_pos.mpr hS.1
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hA
    exact hA.not_gt (by positivity)
  obtain ⟨T, ht, W, hT, hcard, hW, hw, hm, hrun⟩ :=
    h S ⟨hpos, fun T hT => (hS.2 T (hL hT)).trans_le hbound⟩ V'
  refine ⟨T, hH ht, W, hT.trans hs, ?_, hW.trans hv, ?_, hbound.trans hm,
    fun x hx y hy => (he x (hT hx) y (hW hy)).trans (hrun x hx y hy)⟩
  · rw [← ha, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ hcard
  · rw [← hd, pow_add, ← Nat.mul_assoc]
    exact hV.trans (Nat.mul_le_mul_right _ hw)

-- Each split has two retry branches and two branches consuming a comparison.
-- Thus R^j B₀^c bounds the exception count when 2 B₀ + 2 ≤ R B₀.
private theorem exception_count {R B₀ : ℝ} (hR : 0 < R) (hB₀ : 1 ≤ B₀)
    (hcount : 2 * B₀ + 2 ≤ R * B₀) {A B C D : Finset (Finset X)} {j c : ℕ}
    (ha : (A.card : ℝ) ≤ R ^ j * B₀ ^ (c + 1))
    (hb : (B.card : ℝ) ≤ R ^ j * B₀ ^ (c + 1))
    (hc : (C.card : ℝ) ≤ R ^ j * B₀ ^ c)
    (hd : (D.card : ℝ) ≤ R ^ j * B₀ ^ c) :
    ((A ∪ B ∪ (C ∪ D)).card : ℝ) ≤ R ^ (j + 1) * B₀ ^ (c + 1) := by
  have h := (card_union_le (A ∪ B) (C ∪ D)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le C D))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, pow_succ, pow_succ _ c]
  rw [pow_succ] at ha hb
  have hpos : 0 ≤ R ^ j * B₀ ^ c := by positivity
  linarith only [ha, hb, hc, hd, mul_le_mul_of_nonneg_left hcount hpos]

private noncomputable def splitProtocol (ε : ℝ) (U A B : Finset X) (a : X → ℝ) (b : Y → ℝ)
    (retryA retryB advanceA advanceB : Protocol (Finset X) (Finset Y) Z) :
    Protocol (Finset X) (Finset Y) Z :=
  let small (S V : Finset X) := ((S ∩ V).card : ℝ) < ε * (S ∩ U).card
  let left (y : Y) := ∀ x ∈ A, a x < b y
  .alice (fun S => decide (small S A ∨ small S B))
    (.bob (fun V => decide (V.card ≤ (V.filter left).card * 2))
      (advanceB.comap id (fun V => V.filter fun y => ¬ left y))
      (advanceA.comap id (fun V => V.filter left)))
    (.alice (fun S => decide (small S A)) retryA retryB)

private theorem run_split {ε : ℝ} (hε : 0 < ε) (hε' : 0 < 1 - ε)
    {j c : ℕ} {U A B : Finset X}
    {a : X → ℝ} {b : Y → ℝ} {p₀ p₁ : RealProtocol X Y Z}
    {r₀ r₁ q₀ q₁ : Protocol (Finset X) (Finset Y) Z}
    {L₀ L₁ M₀ M₁ H₀ H₁ G₀ G₁ : Finset (Finset X)}
    (hab : A ∪ B = U) (hsum : ∀ S, (S ∩ A).card + (S ∩ B).card = (S ∩ U).card)
    (ha : 2 * A.card = U.card) (hb : 2 * B.card = U.card)
    (hord : ∀ x ∈ A, ∀ x' ∈ B, a x ≤ a x')
    (hr₀ : simulates ε A j (c + 1) L₀ H₀ (.query a b p₀ p₁) r₀)
    (hr₁ : simulates ε B j (c + 1) L₁ H₁ (.query a b p₀ p₁) r₁)
    (hq₀ : simulates ε A j c M₀ G₀ p₀ q₀) (hq₁ : simulates ε B j c M₁ G₁ p₁ q₁) :
    simulates ε U (j + 1) (c + 1) (L₀ ∪ L₁ ∪ (M₀ ∪ M₁)) (H₀ ∪ H₁ ∪ (G₀ ∪ G₁))
      (.query a b p₀ p₁) (splitProtocol ε U A B a b r₀ r₁ q₀ q₁) := by
  intro S hS V
  have hA : A ⊆ U := hab ▸ subset_union_left
  have hB : B ⊆ U := hab ▸ subset_union_right
  have heq : ((S ∩ A).card : ℝ) + (S ∩ B).card = (S ∩ U).card := by
    exact_mod_cast hsum S
  simp only [splitProtocol, Protocol.run_alice, Protocol.run_bob, Bool.cond_decide,
    Protocol.run_comap, id_eq]
  split
  · rename_i hsmall
    have retry (D : Finset X) (hd : (1 - ε) * (S ∩ U).card ≤ (S ∩ D).card) :
        (1 - ε) * ε ^ (c + 1) * (S ∩ U).card ≤
          ε ^ (c + 1) * (S ∩ D).card := by
      rw [mul_comm (1 - ε), mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    split
    · rename_i hs
      exact realizes_step hε hε' (d := 0) hS hr₁ (subset_union_right.trans subset_union_left)
        (subset_union_right.trans subset_union_left) hB hb rfl Subset.rfl (by simp)
        (retry B (by linarith)) (fun _ _ _ _ => rfl)
    · rename_i hs
      have ht := hsmall.resolve_left hs
      exact realizes_step hε hε' (d := 0) hS hr₀ (subset_union_left.trans subset_union_left)
        (subset_union_left.trans subset_union_left) hA ha rfl Subset.rfl (by simp)
        (retry A (by linarith)) (fun _ _ _ _ => rfl)
  · rename_i hlarge
    obtain ⟨h₀, h₁⟩ := not_or.mp hlarge
    have advance (D : Finset X) (hd : ε * (S ∩ U).card ≤ (S ∩ D).card) :
        (1 - ε) * ε ^ (c + 1) * (S ∩ U).card ≤
          ε ^ c * (S ∩ D).card := by
      rw [pow_succ, mul_comm (1 - ε), mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ hε.le)) hε.le).trans hd
    split
    · rename_i hlt
      refine realizes_step hε hε' (d := 1) hS hq₀ (subset_union_left.trans subset_union_right)
        (subset_union_left.trans subset_union_right) hA ha rfl (filter_subset _ _) hlt
        (advance A (le_of_not_gt h₀)) ?_
      intro x hx y hy
      rw [RealProtocol.run, ite_eq_left ((mem_filter.mp hy).2 x hx)]
    · rename_i hge
      refine realizes_step hε hε' (d := 1) hS hq₁ (subset_union_right.trans subset_union_right)
        (subset_union_right.trans subset_union_right) hB hb rfl (filter_subset _ _) ?_
        (advance B (le_of_not_gt h₁)) ?_
      · have hsumV := card_filter_add_card_filter_not (s := V) (fun y => ∀ x ∈ A, a x < b y)
        rw [pow_one]
        omega
      · intro x hx y hy
        have hn := (mem_filter.mp hy).2
        push Not at hn
        obtain ⟨w, hw, hw'⟩ := hn
        rw [RealProtocol.run, ite_eq_right (not_lt.mpr (hw'.trans (hord w hw x hx)))]

private theorem split_aux {ε R B₀ : ℝ} (hε : 0 < ε) (hε' : 0 < 1 - ε)
    (hR : 0 < R) (hB₀ : 1 ≤ B₀) (hcount : 2 * B₀ + 2 ≤ R * B₀)
    (j : ℕ) (p : RealProtocol X Y Z) {c : ℕ}
    (hc : p.depth ≤ c) (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L H : Finset (Finset X)) (q : Protocol (Finset X) (Finset Y) Z),
      (L.card : ℝ) ≤ R ^ j * B₀ ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧
      H.card ≤ 4 ^ j ∧ q.depth ≤ 2 * j ∧ simulates ε U j c L H p q := by
  induction j generalizing p c U with
  | zero =>
    obtain ⟨z⟩ : Nonempty Z := by
      clear hc
      induction p with
      | output z => exact ⟨z⟩
      | query _ _ _ _ ih _ => exact ih
    refine ⟨{U}, ∅, .output z, ?_, ?_, by simp, by simp, ?_⟩
    · simpa using (one_le_pow₀ (n := c) hB₀)
    · simp
    · intro S hs y
      have hbad := hs.2 U (mem_singleton_self _)
      rw [pow_zero, one_mul] at hbad
      exact False.elim (hbad.not_ge (mul_le_of_le_one_left (Nat.cast_nonneg _)
        (pow_le_one₀ hε.le (by linarith))))
  | succ j ih =>
    cases p with
    | output z =>
      refine ⟨∅, {U}, .output z, ?_, by simp, ?_, by simp, ?_⟩
      · rw [card_empty, Nat.cast_zero]
        positivity
      · rw [card_singleton]
        exact Nat.pow_pos (by decide)
      · intro S _ V
        refine ⟨U, mem_singleton_self _, V, Subset.rfl,
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)), Subset.rfl,
          Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)), ?_, fun _ _ _ _ => rfl⟩
        apply mul_le_of_le_one_left (Nat.cast_nonneg _)
        exact (mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ hε'.le (sub_le_self _ hε.le))).trans
          (pow_le_one₀ hε.le (by linarith))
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
        obtain ⟨L₀, H₀, r₀, hl₀, hl₀', hh₀, hr₀, hr₀'⟩ := ih _ hc A hdA
        obtain ⟨L₁, H₁, r₁, hl₁, hl₁', hh₁, hr₁, hr₁'⟩ := ih _ hc B hdB
        obtain ⟨M₀, G₀, q₀, hm₀, hm₀', hg₀, hq₀, hq₀'⟩ := ih p₀ (c := c) (by omega) A hdA
        obtain ⟨M₁, G₁, q₁, hm₁, hm₁', hg₁, hq₁, hq₁'⟩ := ih p₁ (c := c) (by omega) B hdB
        refine ⟨L₀ ∪ L₁ ∪ (M₀ ∪ M₁), H₀ ∪ H₁ ∪ (G₀ ∪ G₁),
          splitProtocol ε U A B a b r₀ r₁ q₀ q₁,
          exception_count hR hB₀ hcount hl₀ hl₁ hm₀ hm₁, ?_, ?_, ?_,
          run_split hε hε' hab hsum ha hb hord hr₀' hr₁' hq₀' hq₁'⟩
        · intro T hT
          rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          simp only [mem_union] at hT
          rcases hT with (h | h) | (h | h)
          · rw [hl₀' T h, ha]
          · rw [hl₁' T h, hb]
          · rw [hm₀' T h, ha]
          · rw [hm₁' T h, hb]
        · have hc' := (card_union_le (H₀ ∪ H₁) (G₀ ∪ G₁)).trans
            (Nat.add_le_add (card_union_le H₀ H₁) (card_union_le G₀ G₁))
          rw [pow_succ]
          omega
        · simp only [splitProtocol, Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_comap]
          omega

private theorem exists_split_of_bounds {ε R B₀ : ℝ} (hε : 0 < ε) (hε' : 0 < 1 - ε)
    (hR : 0 < R) (hB₀ : 1 ≤ B₀) (hcount : 2 * B₀ + 2 ≤ R * B₀)
    (p : RealProtocol X Y Z) {c j : ℕ} (hc : p.depth ≤ c)
    (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L H : Finset (Finset X)) (q : Protocol (Finset X) (Finset Y) Z),
      (L.card : ℝ) ≤ R ^ j * B₀ ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ H.card ≤ 4 ^ j ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X, S ⊆ U → 0 < S.card →
        (∀ T ∈ L, ((S ∩ T).card : ℝ) < (1 - ε) ^ j * ε ^ c * S.card) →
        ∀ V : Finset Y, 0 < V.card →
          ∃ T ∈ H, ∃ W : Finset Y, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧
            W ⊆ V ∧ V.card ≤ W.card * 2 ^ c ∧
            (1 - ε) ^ j * ε ^ c * S.card ≤ ((S ∩ T).card : ℝ) ∧
            ∀ x ∈ T, ∀ y ∈ W, p.run x y = q.run S V := by
  obtain ⟨L, H, q, hL, hT, hH, hq, h⟩ :=
    split_aux hε hε' hR hB₀ hcount j p hc U hU
  refine ⟨L, H, q, hL, hT, hH, hq, fun S hs hp he V _ => ?_⟩
  have hS : sufficient ε S U j c L := by
    rw [sufficient, inter_eq_left.mpr hs]
    exact ⟨hp, he⟩
  simpa only [realizes, inter_eq_left.mpr hs] using h S hS V

/-- After at most `j` row halvings, the bit protocol agrees with `p` on a rectangle
`T × W`. For every private row set `S` avoiding the exceptions in `L`, the row set
`T` retains at least a fraction `(31/32)^j (1/32)^c` of `S`. The column set `W`
retains at least a fraction `2^(-c)` of the private column set `V`. The list `H`
of possible row sets is fixed independently of both inputs. -/
theorem exists_dense_comparison_split (p : RealProtocol X Y Z) {c j : ℕ} (hc : p.depth ≤ c)
    (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L H : Finset (Finset X)) (q : Protocol (Finset X) (Finset Y) Z),
      (L.card : ℝ) ≤ (9 / 4 : ℝ) ^ j * 16 ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ H.card ≤ 4 ^ j ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X, S ⊆ U → 0 < S.card →
        (∀ T ∈ L, ((S ∩ T).card : ℝ) < (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c * S.card) →
        ∀ V : Finset Y, 0 < V.card →
          ∃ T ∈ H, ∃ W : Finset Y, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧
            W ⊆ V ∧ V.card ≤ W.card * 2 ^ c ∧
            (31 / 32 : ℝ) ^ j * (1 / 32 : ℝ) ^ c * S.card ≤ ((S ∩ T).card : ℝ) ∧
            ∀ x ∈ T, ∀ y ∈ W, p.run x y = q.run S V := by
  rw [show (31 / 32 : ℝ) = 1 - 1 / 32 by norm_num]
  exact exists_split_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) p hc U hU

/-- The two retry branches and two advance branches per split give the exception
bound `(33/16)^j 32^c`. With retry threshold `1/128` the private row fraction is
at least `(127/128)^j (1/128)^c` and the column fraction is at least `2^(-c)`. -/
theorem exists_tight_comparison_split (p : RealProtocol X Y Z) {c j : ℕ} (hc : p.depth ≤ c)
    (U : Finset X) (hU : 2 ^ j ∣ U.card) :
    ∃ (L H : Finset (Finset X)) (q : Protocol (Finset X) (Finset Y) Z),
      (L.card : ℝ) ≤ (33 / 16 : ℝ) ^ j * 32 ^ c ∧
      (∀ T ∈ L, T.card * 2 ^ j = U.card) ∧ H.card ≤ 4 ^ j ∧ q.depth ≤ 2 * j ∧
      ∀ S : Finset X, S ⊆ U → 0 < S.card →
        (∀ T ∈ L, ((S ∩ T).card : ℝ) < (127 / 128 : ℝ) ^ j * (1 / 128 : ℝ) ^ c * S.card) →
        ∀ V : Finset Y, 0 < V.card →
          ∃ T ∈ H, ∃ W : Finset Y, T ⊆ U ∧ U.card ≤ T.card * 2 ^ j ∧
            W ⊆ V ∧ V.card ≤ W.card * 2 ^ c ∧
            (127 / 128 : ℝ) ^ j * (1 / 128 : ℝ) ^ c * S.card ≤ ((S ∩ T).card : ℝ) ∧
            ∀ x ∈ T, ∀ y ∈ W, p.run x y = q.run S V := by
  rw [show (127 / 128 : ℝ) = 1 - 1 / 128 by norm_num]
  exact exists_split_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) p hc U hU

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
  obtain ⟨L, H, q, hL, hT, _, hq, h⟩ := exists_dense_comparison_split p hc U hU
  refine ⟨L, q.comap id (fun y => {y}), hL, hT, by simpa using hq, ?_⟩
  intro S hs hp he y
  obtain ⟨T, _, W, ht, hcard, hw, hsize, hm, hrun⟩ := h S hs hp he {y} (by simp)
  have hwpos : 0 < W.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul, card_singleton] at hsize
    omega
  obtain ⟨w, hw'⟩ := card_pos.mp hwpos
  have hy : w = y := mem_singleton.mp (hw hw')
  subst w
  refine ⟨T, ht, hcard, ?_, fun x hx => ?_⟩
  · exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  · simpa using hrun x hx y hw'

end Cslib.Communication.Lifting
