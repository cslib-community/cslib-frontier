/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Flows
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-! # Matchings in bipartite graphs, and balanced orientations

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace Bipartite
variable {L R E : Type*}

/-- Hall's theorem, for a matching that covers a given set `A`. -/
theorem exists_injOn [DecidableEq R] [Nonempty R] (N : L → Finset R) (A : Finset L) (h : ∀ S ⊆ A,
    #S ≤ #(S.biUnion N)) :
    ∃ f : L → R, Set.InjOn f A ∧ ∀ i ∈ A, f i ∈ N i := by
  classical
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i : A =>
      N i).1 fun S => by
    have := h (S.image Subtype.val) (image_subset_iff.2 fun i _ => i.property)
    rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at this
  refine ⟨fun i =>
      if hi : i ∈ A then f ⟨i, hi⟩ else Classical.arbitrary R,
      fun i (hi : i ∈ A) j (hj : j ∈ A) e => ?_,
    fun i hi => by simpa [hi] using hf ⟨i, hi⟩⟩
  simpa [hi, hj, inj.eq_iff] using e

/-- Hall's theorem with a defect: a matching covers all but `d` elements of `A`. -/
theorem exists_injOn_of_defect [DecidableEq R] [Nonempty R] (N : L
    → Finset R) (A : Finset L) (d : ℕ)
    (h : ∀ S ⊆ A, #S ≤ #(S.biUnion N) + d) : ∃ B ⊆ A, #A ≤ #B + d ∧ ∃ f : L → R,
        Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ N i := by
  classical
  have : Nonempty (R ⊕ ℕ) := ⟨.inr 0⟩
  obtain ⟨f, inj, hf⟩ := exists_injOn (fun i => (N i).disjSum (range d)) A fun S hS => by
    obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · simp
    refine (h S hS).trans (le_trans (by
        simp) (card_le_card (s := (S.biUnion N).disjSum (range d)) ?_))
    rintro (j | j)
    · simp
    · simp only [inr_mem_disjSum, mem_range, mem_biUnion, exists_and_right]
      exact fun hj => ⟨⟨i, hi⟩, hj⟩
  have left (i) : ∃ j, (∃ j, f i = .inl j) → f i = .inl j := by
    by_cases h : ∃ j, f i = .inl j
    exacts [h.imp fun _ e _ => e, ⟨Classical.arbitrary R, fun e => (h e).elim⟩]
  choose g hg using left
  refine ⟨{i ∈ A |
      ∃ j, f i = .inl j}, filter_subset _ _, ?_, g, fun i hi j hj e => ?_, fun i hi => ?_⟩
  · rw [← card_filter_add_card_filter_not (s := A) fun i => ∃ j, f i = .inl j]
    refine Nat.add_le_add_left ((card_le_card_of_injOn (t := (range d).image .inr) f (fun i hi =>
        ?_)
      (inj.mono fun i hi => (mem_filter.1 hi).1)).trans (card_image_le.trans_eq (card_range d))) _
    obtain ⟨hi, no⟩ := mem_filter.1 hi
    have := hf i hi
    cases e : f i <;> simp_all
  · obtain ⟨hi, ei⟩ := mem_filter.1 hi
    obtain ⟨hj, ej⟩ := mem_filter.1 hj
    exact inj hi hj (by rw [hg i ei, hg j ej, e])
  · obtain ⟨hi, ei⟩ := mem_filter.1 hi
    simpa [hg i ei] using hf i hi

/-- A matching covers the left side if the left degrees are at least `d > 0` and the right degrees
at most `d`. In particular
a regular bipartite multigraph has a perfect matching. -/
theorem exists_matching_of_regular [Finite L] [Fintype E] [DecidableEq L] [DecidableEq R] (left : E
    → L) (right : E → R)
    {d : ℕ} (hd : 0 < d) (hL : ∀ i, d ≤ #{e | left e = i}) (hR : ∀ j, #{e | right e = j} ≤ d) :
    ∃ m : L → E, (∀ i, left (m i) = i) ∧ Function.Injective fun i => right (m i) := by
  have := Fintype.ofFinite L
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i =>
      image right {e | left e = i}).1 fun S =>
    Nat.le_of_mul_le_mul_right (c := d) (calc
      #S * d = ∑ _i ∈ S, d := by simp
      _ ≤ ∑ i ∈ S, #{e | left e = i} := sum_le_sum fun i _ => hL i
      _ ≤ ∑ j ∈ S.biUnion fun i => image right {e | left e = i}, #{e | right e = j} := by
        simp only [card_filter]
        rw [sum_comm, sum_comm (t := univ (α := E))]
        refine sum_le_sum fun e _ => ?_
        rw [sum_ite_eq, sum_ite_eq]
        split_ifs with h₁ h₂ <;>
            first | omega | exact (h₂ (mem_biUnion.2 ⟨_, h₁, mem_image_of_mem _ (by simp)⟩)).elim
      _ ≤ _ := (sum_le_sum fun j _ => hR j).trans (by simp)) hd
  choose m h₁ h₂ using fun i => mem_image.1 (hf i)
  exact ⟨m, fun i => (mem_filter.1 (h₁ i)).2, by simpa only [h₂]⟩

/-- The Mendelsohn–Dulmage theorem: from a matching `f` that covers `A` and a matching `g` that
covers `B`, one can select a
matching that covers both. -/
theorem mendelsohn_dulmage {A : Set L} {B : Set R} {f : L → R} {g : R
    → L} (hf : A.InjOn f) (hg : B.InjOn g) :
    ∃ M : L → R → Prop, (∀ a b, M a b → a ∈ A ∧ f a = b ∨ b ∈ B ∧ g b = a) ∧
      (∀ a b a' b', M a b → M a' b' → (a = a' ↔ b = b')) ∧ (∀ a ∈ A, ∃ b, M a b) ∧ ∀ b ∈ B, ∃ a,
          M a b := by
  -- A set `X` uses `f`, what it misses of `B` uses `g`, and what that misses of `A` must be `X`
  -- again.
  let Φ (X : L → Prop) (a : L) : Prop := a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b
  have mono {X Y : L → Prop} (h : ∀ a, X a → Y a) (a) (ha : Φ X a) : Φ Y a :=
    ⟨ha.1, fun b hb e => (ha.2 b hb e).imp fun _ => And.imp_left (h _)⟩
  obtain ⟨X, hX⟩ : ∃ X : L → Prop, ∀ a, X a ↔ a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b := by
    let X (a : L) : Prop := ∃ Y : L → Prop, (∀ a, Y a → Φ Y a) ∧ Y a
    have up (a) : X a → Φ X a := fun ⟨Y, hY, ha⟩ => mono (fun _ h => ⟨Y, hY, h⟩) a (hY a ha)
    exact ⟨X, fun a => ⟨up a, fun h => ⟨Φ X, mono up, h⟩⟩⟩
  refine ⟨fun a b => X a ∧ f a = b ∨ (b ∈ B ∧ ¬∃ a', X a' ∧ f a' = b) ∧ g b = a,
    fun a b =>
        Or.imp (And.imp_left fun h =>
        ((hX a).1 h).1) (And.imp_left And.left), ?_, fun a ha => ?_, fun b hb => ?_⟩
  · rintro a b a' b' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩)
    · exact ⟨congrArg f, hf ((hX _).1 h).1 ((hX _).1 h').1⟩
    · exact iff_of_false (fun e => h'.2 (((hX _).1 h).2 _ h'.1 e.symm)) fun e => h'.2 ⟨_, h, e⟩
    · exact iff_of_false (fun e => h.2 (((hX _).1 h').2 _ h.1 e)) fun e => h.2 ⟨_, h', e.symm⟩
    · exact ⟨hg h.1 h'.1, congrArg g⟩
  · by_contra no
    exact no ⟨f a, .inl ⟨(hX a).2 ⟨ha, fun b hb e =>
        by_contra fun h => no ⟨b, .inr ⟨⟨hb, h⟩, e⟩⟩⟩, rfl⟩⟩
  · by_cases h : ∃ a', X a' ∧ f a' = b
    exacts [h.imp fun _ => .inl, ⟨g b, .inr ⟨⟨hb, h⟩, rfl⟩⟩]

end Bipartite

open _root_.Function _root_.Function.Involutive in
/-- The union of two perfect matchings is bipartite. -/
theorem Function.Involutive.exists_coloring {P : Type*} [Finite P] {φ ψ : P
    → P} (hφ : φ.Involutive) (hψ : ψ.Involutive)
    (nφ : ∀ p, φ p ≠ p) (nψ : ∀ p, ψ p ≠ p) : ∃ c : P → Bool, ∀ p,
        c (φ p) = (!c p) ∧ c (ψ p) = !c p := by
  -- The points `p` and `φ p` lie in different orbits of `σ`, and the color says which of the two
  -- orbits comes first.
  let σ := φ ∘ ψ
  have inj : σ.Injective := hφ.injective.comp hψ.injective
  have far (k : ℕ) : (∀ p, σ^[k] p ≠ φ p) ∧ ∀ p, σ^[k + 1] p ≠ φ p := by
    induction k with
    | zero => exact ⟨fun p => (nφ p).symm, fun p => hφ.injective.ne (nψ p)⟩
    | succ k ih =>
      refine ⟨ih.2, fun p e => ih.1 (σ p) (inj ?_)⟩
      rw [iterate_succ_apply', iterate_succ_apply] at e
      rw [e]; simp only [σ, comp, hφ _, hψ _]
  let orbits : Setoid P := ⟨fun p q =>
      ∃ a b, σ^[a] p = σ^[b] q, fun _ => ⟨0, 0, rfl⟩, fun ⟨a, b, e⟩ => ⟨b, a, e.symm⟩,
    fun ⟨a, b, e⟩ ⟨c, d, e'⟩ => ⟨c + a, b + d, by
      rw [iterate_add_apply, iterate_add_apply, e, ← e', ← iterate_add_apply, ← iterate_add_apply,
          add_comm]⟩⟩
  obtain ⟨n, ⟨number⟩⟩ := Finite.exists_equiv_fin (Quotient orbits)
  obtain ⟨o, ho⟩ : ∃ o : P → Fin n, ∀ p q, o p = o q ↔ ∃ a b, σ^[a] p = σ^[b] q :=
    ⟨fun p => number (Quotient.mk _ p), fun p q => number.injective.eq_iff.trans Quotient.eq⟩
  have step (p) : o (φ (ψ p)) = o p := (ho _ _).2 ⟨0, 1, rfl⟩
  refine ⟨fun p => o p < o (φ p), fun p => ?_⟩
  have ne : o p ≠ o (φ p) := fun e => by
    obtain ⟨a, b, e⟩ := (ho _ _).1 e
    obtain h |
        h := le_total a b <;>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h <;> rw [iterate_add_apply] at e
    · exact (far k).1 (φ p) (by rw [hφ]; exact (inj.iterate _ e).symm)
    · exact (far k).1 p (inj.iterate _ e)
  simp only [hφ p, step, ← step (ψ p), hψ p, and_self]
  grind

/-- Euler: if all degrees are even, some edges can be reversed so that every vertex has as many
edges in as out. -/
theorem Flow.exists_balanced_orientation {V E : Type*} [Finite V] [DecidableEq V] [Fintype E] (tail
    head : E → V)
    (h : ∀ v, Even (#{e | tail e = v} + #{e | head e = v})) : ∃ flip : E → Bool, ∀ v,
      #{e |
          (if flip e then head e else tail e) = v} = #{e |
          (if flip e then tail e else head e) = v} := by
  have := Fintype.ofFinite V
  have half (v) : ∃ b : ℤ, netOut tail head (fun _ => 1) v = 2 * b := by
    obtain ⟨k, hk⟩ := h v
    exact ⟨k - #{e | head e = v}, by simp only [netOut, sum_const, nsmul_eq_mul, mul_one]; omega⟩
  choose b hb using half
  have sum (S) := sum_netOut tail head (fun _ => (1 : ℤ)) S
  simp only [hb, ← mul_sum, capacity, sum_const, nsmul_eq_mul, mul_one] at sum
  obtain ⟨f, hf, hn⟩ := exists_feasible tail head (l := fun _ =>
      0) (u := fun _ => 1) (b := b) (by simp)
    (by simpa using sum univ) fun S => by
      have := sum S
      simp only [capacity, sum_const, nsmul_eq_mul, mul_one, mul_zero]; omega
  refine ⟨fun e => f e = 1, fun v => Nat.cast_injective (R := ℤ) (sub_eq_zero.1 ?_)⟩
  rw [← sub_eq_zero.2 (hb v), ← hn v]
  simp only [netOut, card_filter, sum_filter, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  obtain h | h : f e = 0 ∨ f e = 1 := by have := hf e; omega
  all_goals by_cases h₁ : tail e = v <;> by_cases h₂ : head e = v <;> simp [h, h₁, h₂]

end Cslib.CryptoNotes
