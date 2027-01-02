/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachineMap
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowerSpan

/-!
# Reachable states of a linear state machine

The states that a linear state machine reaches from a state `s` in `l` steps form a translate of
the row span of the matrix with blocks `B, BP, …, BP ^ (l - 1)`. By the Cayley–Hamilton theorem the
span stops growing at `l = m`, the number of state coordinates. So the machine is irreducible
exactly when the matrix with `m` blocks has rank `m`, and then any two states are joined by a path
of every length `l ≥ m`. In general the states reachable from zero form an irreducible machine with
the same response.

## Main definitions

* `Cslib.Code.LinearStateMachine.reachMatrix`: the matrix with blocks `B P ^ t` for `t < l`.
* `Cslib.Code.LinearStateMachine.Irreducible`: any two states are joined by a path.
* `Cslib.Code.LinearStateMachine.reachable`: the row span of the matrix with `m` blocks.

## Main results

* `Cslib.Code.LinearStateMachine.exists_state_eq_iff`: the states joined by a path of length `l`.
* `Cslib.Code.LinearStateMachine.forall_exists_state_eq_iff` and
  `Cslib.Code.LinearStateMachine.irreducible_iff_rank`: the rank criteria.
* `Cslib.Code.LinearStateMachine.Irreducible.exists_state_eq`: paths of every length `l ≥ m`.
* `Cslib.Code.LinearStateMachine.mem_reachable_iff`: the states reachable from zero.
* `Cslib.Code.LinearStateMachine.exists_irreducible_isHom`: the irreducible machine on these states.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 14.9–14.11, pp. 505–506][Roth2006]
-/

public section

open Matrix Finset Submodule

namespace Cslib.Code

namespace LinearStateMachine

variable {F : Type*} {k n m : ℕ}

section

variable [Semiring F] (G : LinearStateMachine F k n m)

/-- The matrix `Γ_l` of [Roth2006], Problem 14.9, p. 505. Its row `(t, i)` is row `i` of
`B P ^ t`. -/
@[expose] def reachMatrix (l : ℕ) : Matrix (Fin l × Fin k) (Fin m) F :=
  Matrix.of fun p => (G.B * G.P ^ (p.1 : ℕ)) p.2

/-- There is a path between any two states, as in [Roth2006], §14.1.1, p. 454. -/
@[expose] def Irreducible : Prop :=
  ∀ s s' : Fin m → F, ∃ u l, G.state s u l = s'

/-- The image of an irreducible machine under a surjective map of the states is irreducible. -/
theorem Irreducible.of_isHom {m' : ℕ} {G : LinearStateMachine F k n m}
    {H : LinearStateMachine F k n m'} {Z : Matrix (Fin m) (Fin m') F} (h : G.Irreducible)
    (hmap : G.IsHom H Z 1) (hZ : Function.Surjective (· ᵥ* Z)) : H.Irreducible := by
  intro r r'
  obtain ⟨s, rfl⟩ := hZ r
  obtain ⟨s', rfl⟩ := hZ r'
  obtain ⟨u, l, hu⟩ := h s s'
  refine ⟨u, l, ?_⟩
  simpa only [vecMul_one, hu] using hmap.state_vecMul s u l

/-- The state after `l` steps: the tag sent `t + 1` steps earlier contributes through
`B P ^ t`. -/
theorem state_eq_sum (s : Fin m → F) (u : ℕ → Fin k → F) (l : ℕ) :
    G.state s u l = s ᵥ* G.P ^ l + ∑ t ∈ range l, u (l - 1 - t) ᵥ* (G.B * G.P ^ t) := by
  induction l with
  | zero => simp [state]
  | succ l ih =>
    rw [state, nextState, ih, add_vecMul, vecMul_vecMul, ← pow_succ, sum_vecMul,
      sum_range_succ', add_assoc]
    simp only [vecMul_vecMul, Matrix.mul_assoc, ← pow_succ, pow_zero, Matrix.mul_one,
      Nat.add_sub_cancel, Nat.sub_zero]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [show l - (t + 1) = l - 1 - t by omega]

/-- A zero stream of tags moves the state by powers of `P`. -/
theorem state_zero_right (s : Fin m → F) (l : ℕ) : G.state s 0 l = s ᵥ* G.P ^ l := by
  simp [state_eq_sum]

private theorem vecMul_reachMatrix (l : ℕ) (x : Fin l × Fin k → F) :
    x ᵥ* G.reachMatrix l = ∑ t : Fin l, (fun i => x (t, i)) ᵥ* (G.B * G.P ^ (t : ℕ)) := by
  funext j
  simp [vecMul, dotProduct, reachMatrix, Fintype.sum_prod_type]

end

section

variable [CommRing F] (G : LinearStateMachine F k n m)

private theorem mem_span_reachMatrix {l : ℕ} {v : Fin m → F} :
    v ∈ span F (Set.range (G.reachMatrix l).row) ↔
      ∃ w : ℕ → Fin k → F, ∑ t ∈ range l, w t ᵥ* (G.B * G.P ^ t) = v := by
  rw [← range_vecMulLinear]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun t i => if ht : t < l then x (⟨t, ht⟩, i) else 0, ?_⟩
    rw [vecMulLinear_apply, vecMul_reachMatrix, sum_range]
    simp
  · rintro ⟨w, rfl⟩
    exact ⟨fun p => w p.1 p.2, by rw [vecMulLinear_apply, vecMul_reachMatrix, sum_range]⟩

/-- [Roth2006], Problem 14.9, part 1, p. 505. A path of length `l` leads from `s` to `s'` exactly
when `s' - s P ^ l` is a combination of the rows of `B P ^ t` for `t < l`. -/
theorem exists_state_eq_iff {l : ℕ} {s s' : Fin m → F} :
    (∃ u, G.state s u l = s') ↔
      s' - s ᵥ* G.P ^ l ∈ span F (Set.range (G.reachMatrix l).row) := by
  rw [mem_span_reachMatrix]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun t => u (l - 1 - t), by rw [state_eq_sum, add_sub_cancel_left]⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun t => w (l - 1 - t), ?_⟩
    rw [state_eq_sum, ← eq_sub_iff_add_eq', ← hw]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.mp ht
    rw [show l - 1 - (l - 1 - t) = t by omega]

/-- The states reachable from zero, as the row span of the matrix with `m` blocks. See
`mem_reachable_iff`. -/
@[expose] def reachable : Submodule F (Fin m → F) :=
  span F (Set.range (G.reachMatrix m).row)

/-- [Roth2006], Problem 14.9, part 3, p. 505. No power of `P` beyond `m` adds to the row span. -/
theorem span_reachMatrix_le (l : ℕ) :
    span F (Set.range (G.reachMatrix l).row) ≤ G.reachable := by
  rw [span_le]
  rintro _ ⟨⟨t, i⟩, rfl⟩
  obtain ⟨c, hc⟩ := Cslib.ForMathlib.Matrix.exists_pow_eq_sum_smul G.P (t : ℕ)
  have h : (G.reachMatrix l).row (t, i) = ∑ j ∈ range m, c j • (G.B * G.P ^ j) i := by
    change (G.B * G.P ^ (t : ℕ)) i = _
    rw [hc, Matrix.mul_sum]
    funext a
    simp [Matrix.sum_apply, Finset.sum_apply]
  rw [h]
  refine sum_mem fun j hj => smul_mem _ _ (subset_span ?_)
  exact ⟨(⟨j, mem_range.mp hj⟩, i), rfl⟩

/-- From `m` blocks on the row span is constant. -/
theorem span_reachMatrix {l : ℕ} (hl : m ≤ l) :
    span F (Set.range (G.reachMatrix l).row) = G.reachable := by
  refine le_antisymm (G.span_reachMatrix_le l) (span_mono ?_)
  rintro _ ⟨⟨t, i⟩, rfl⟩
  exact ⟨(⟨t, t.isLt.trans_le hl⟩, i), rfl⟩

/-- [Roth2006], Problem 14.11, parts 1 and 2, p. 505. The states reachable from zero form the
row span of the matrix with `m` blocks, and each is reached by paths of every length `l ≥ m`. -/
theorem exists_state_zero_eq_iff {l : ℕ} (hl : m ≤ l) {s : Fin m → F} :
    (∃ u, G.state 0 u l = s) ↔ s ∈ G.reachable := by
  rw [exists_state_eq_iff, zero_vecMul, sub_zero, G.span_reachMatrix hl]

/-- [Roth2006], Problem 14.11, part 1, p. 505. -/
theorem mem_reachable_iff {s : Fin m → F} : s ∈ G.reachable ↔ ∃ u l, G.state 0 u l = s := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (G.exists_state_zero_eq_iff le_rfl).mpr h
    exact ⟨u, m, hu⟩
  · rintro ⟨u, l, h⟩
    have := G.exists_state_eq_iff.mp ⟨u, h⟩
    rw [zero_vecMul, sub_zero] at this
    exact G.span_reachMatrix_le l this

/-- Edges do not leave the set of states reachable from zero, so it is a sink. -/
theorem nextState_mem_reachable {s : Fin m → F} (hs : s ∈ G.reachable) (a : Fin k → F) :
    G.nextState s a ∈ G.reachable := by
  rw [mem_reachable_iff] at hs ⊢
  obtain ⟨u, l, rfl⟩ := hs
  refine ⟨fun t => if t < l then u t else a, l + 1, ?_⟩
  rw [state, G.state_congr (v := u) fun t ht => ite_eq_left ht, ite_eq_right (lt_irrefl l)]

private theorem vecMul_pow_mem_reachable {s : Fin m → F} (hs : s ∈ G.reachable) (l : ℕ) :
    s ᵥ* G.P ^ l ∈ G.reachable := by
  induction l with
  | zero => simpa using hs
  | succ l ih =>
    rw [pow_succ, ← vecMul_vecMul]
    simpa [nextState] using G.nextState_mem_reachable ih 0

/-- [Roth2006], Problem 14.11, parts 3 and 4, p. 506. Any two states reachable from zero are joined
by a path of every length `l ≥ m`. The case `s' = 0` is part 3. With `nextState_mem_reachable`, the
zero state lies in an irreducible sink. -/
theorem exists_state_eq_of_mem {l : ℕ} (hl : m ≤ l) {s s' : Fin m → F} (hs : s ∈ G.reachable)
    (hs' : s' ∈ G.reachable) : ∃ u, G.state s u l = s' := by
  rw [exists_state_eq_iff, G.span_reachMatrix hl]
  exact sub_mem hs' (G.vecMul_pow_mem_reachable hs l)

variable {G}

theorem irreducible_iff_reachable : G.Irreducible ↔ G.reachable = ⊤ := by
  constructor
  · intro h
    exact eq_top_iff'.mpr fun s => G.mem_reachable_iff.mpr (h 0 s)
  · intro h s s'
    obtain ⟨u, hu⟩ := G.exists_state_eq_of_mem le_rfl (s := s) (s' := s') (h ▸ mem_top)
      (h ▸ mem_top)
    exact ⟨u, m, hu⟩

/-- [Roth2006], Problem 14.10, p. 505. In an irreducible machine any two states are joined by a path
of every length `l ≥ m`. In particular there are cycles of the coprime lengths `m + 1` and `m + 2`,
so the period is one, and every `l ≥ m` is a back-length. -/
theorem Irreducible.exists_state_eq (h : G.Irreducible) {l : ℕ} (hl : m ≤ l) (s s' : Fin m → F) :
    ∃ u, G.state s u l = s' :=
  G.exists_state_eq_of_mem hl (irreducible_iff_reachable.mp h ▸ mem_top)
    (irreducible_iff_reachable.mp h ▸ mem_top)

end

variable [Field F] {G : LinearStateMachine F k n m}

private theorem span_row_eq_top_iff {ι : Type*} [Finite ι] (A : Matrix ι (Fin m) F) :
    span F (Set.range A.row) = ⊤ ↔ A.rank = m := by
  rw [← finrank_span_range_row]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]
  · intro h
    exact eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm)

/-- [Roth2006], Problem 14.9, part 2, p. 505. Paths of length `l` lead from `s` to every state
exactly when the matrix with `l` blocks has rank `m`. This does not depend on `s`. -/
theorem forall_exists_state_eq_iff {l : ℕ} (s : Fin m → F) :
    (∀ s', ∃ u, G.state s u l = s') ↔ (G.reachMatrix l).rank = m := by
  simp only [exists_state_eq_iff]
  rw [← span_row_eq_top_iff, eq_top_iff']
  exact ⟨fun h v => by simpa using h (v + s ᵥ* G.P ^ l), fun h _ => h _⟩

/-- [Roth2006], Problem 14.9, part 4, p. 505. -/
theorem irreducible_iff_rank : G.Irreducible ↔ (G.reachMatrix m).rank = m := by
  rw [irreducible_iff_reachable, reachable, span_row_eq_top_iff]

/-- [Roth2006], Problem 14.11, part 5, p. 506. The states reachable from zero form an irreducible
machine of their own, with one state coordinate for each dimension. The matrix `X` embeds its states
in those of `G`. Paths from zero and their labels are the same, so the response is the same by
`IsHom.response_eq_of_one`. -/
theorem exists_irreducible_isHom (G : LinearStateMachine F k n m) :
    ∃ (H : LinearStateMachine F k n (Module.finrank F G.reachable))
      (X : Matrix (Fin (Module.finrank F G.reachable)) (Fin m) F),
      H.IsHom G X 1 ∧ Function.Injective (· ᵥ* X) ∧ Set.range (· ᵥ* X) = G.reachable ∧
        H.Irreducible := by
  let b := Module.finBasis F G.reachable
  let X : Matrix (Fin (Module.finrank F G.reachable)) (Fin m) F := Matrix.of fun i => (b i).val
  have hspan : span F (Set.range X.row) = G.reachable := by
    have := congrArg (map G.reachable.subtype) b.span_eq
    rw [map_span, ← Set.range_comp, map_subtype_top] at this
    exact this
  have hrank : X.rank = Fintype.card (Fin (Module.finrank F G.reachable)) := by
    rw [← finrank_span_range_row, hspan, Fintype.card_fin]
  obtain ⟨Y, hY⟩ := exists_mul_eq_one_of_rank_eq_card hrank
  have hinj : Function.Injective (· ᵥ* X) := fun r r' h => by
    have := congrArg (· ᵥ* Y) h
    simpa only [vecMul_vecMul, hY, vecMul_one] using this
  have hrange : Set.range (· ᵥ* X) = (G.reachable : Set (Fin m → F)) := by
    exact (congrArg SetLike.coe (range_vecMulLinear X)).trans (congrArg SetLike.coe hspan)
  have hmem {s : Fin m → F} : s ∈ G.reachable ↔ ∃ r, r ᵥ* X = s := (Set.ext_iff.mp hrange s).symm
  have hfix {s : Fin m → F} (hs : s ∈ G.reachable) : s ᵥ* (Y * X) = s := by
    obtain ⟨r, rfl⟩ := hmem.mp hs
    simp only [vecMul_vecMul, ← Matrix.mul_assoc, hY, Matrix.one_mul]
  have hrow (i) : Pi.single i 1 ᵥ* X ∈ G.reachable := hmem.mpr ⟨_, rfl⟩
  have hmap : (⟨X * G.P * Y, G.B * Y, X * G.Q, G.D⟩ :
      LinearStateMachine F k n (Module.finrank F G.reachable)).IsHom G X 1 := by
    refine ⟨ext_of_single_vecMul fun i => ?_, ext_of_single_vecMul fun i => ?_, rfl,
      (Matrix.one_mul _).symm⟩
    · have := G.nextState_mem_reachable (hrow i) 0
      rw [nextState, zero_vecMul, add_zero, vecMul_vecMul] at this
      rw [Matrix.mul_assoc _ Y X, ← vecMul_vecMul _ (X * G.P), hfix this]
    · have := G.nextState_mem_reachable (zero_mem _) (Pi.single i 1)
      rw [nextState, zero_vecMul, zero_add] at this
      rw [Matrix.mul_assoc, ← vecMul_vecMul, hfix this, Matrix.one_mul]
  refine ⟨_, X, hmap, hinj, hrange, fun r r' => ?_⟩
  obtain ⟨u, hu⟩ := G.exists_state_eq_of_mem le_rfl (s := r ᵥ* X) (s' := r' ᵥ* X)
    (hmem.mpr ⟨_, rfl⟩) (hmem.mpr ⟨_, rfl⟩)
  refine ⟨u, m, hinj ?_⟩
  simpa only [vecMul_one, hu] using (hmap.state_vecMul r u m).symm

end LinearStateMachine

end Cslib.Code
