/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.OneWayLiveness.Basic
public import CslibFrontier.Computability.Automata.TwoWayDA.Halting
public import CslibFrontier.Foundations.LinearAlgebra.LinearRelation
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Minimal

/-!
# From a deterministic automaton to a linear cover of one-way liveness

This is the first half of the short proof of [AnthropicCryptoNotes2026SakodaSipser].

1. *A deterministic automaton is a system of linear equations.* Label every configuration of a
   two-way deterministic automaton on a word with a bit, so that each configuration has the label
   of its successor and accepting configurations have the label `0`. The initial configuration can
   have the label `1` exactly when the word is not accepted (Lemma 3.1). Read two cells at a time,
   these equations form a `LinearSystem` over `𝔽₂` whose vectors, at every cut of the tape, are the
   `2 s` labels of the two adjacent cells (Definition 3.2).
2. *Equations for liveness form a linear cover.* If a system of equations is solvable exactly on
   the words that are not live, the relations `R_w` of the words lift the Boolean matrices of the
   words: products lift products, every elementary matrix has a lift, and a larger relation lifts
   a smaller matrix (Definition 3.4 and Proposition 3.5).
3. *Two ways to move an edge without increasing its loss*: conjugating by lifts of permutations at
   an idempotent lift of `I` with minimal fixed space (Lemma 4.3), and ignoring lanes (Lemma 5.2).

## Main definitions

* `Cslib.Automata.OneWayLiveness.LinearSystem`: equations on the vectors at the cuts of `⊢ w ⊣`.
* `Cslib.Automata.TwoWayHaltingDA.equations`: the equations of an automaton, on `2 s` bits.
* `Cslib.Automata.OneWayLiveness.LinearCover`: lifts of the elementary matrices to linear
  relations.

## Main results

* `Cslib.Automata.TwoWayHaltingDA.notMem_language_iff`: a word is rejected if and only if a
  consistent labeling puts `1` on the initial configuration (Lemma 3.1).
* `Cslib.Automata.TwoWayHaltingDA.solvable_equations`: the equations of an automaton are solvable
  exactly on the rejected words.
* `Cslib.Automata.OneWayLiveness.LinearSystem.cover`: equations for liveness give a linear cover
  (Proposition 3.5).
* `Cslib.Automata.OneWayLiveness.LinearCover.MinimalLift.exists_conj` (Lemma 4.3) and
  `Cslib.Automata.OneWayLiveness.LinearCover.IdempotentLift.exists_restriction` (Lemma 5.2).

## References

* [Anthropic, *crypto-notes*, note 000166][AnthropicCryptoNotes2026SakodaSipser], Sections 3,
  4.2 and 5.1; ported from the note's files `Labeling.lean`, `Equations.lean` and `Cover.lean`.
-/

public section

namespace Cslib.Automata

open OneWayLiveness OneWayLiveness.BoolMatrix LinearAlgebra LinearAlgebra.LinearRelation Module
open TwoWayDA (TapeSymbol tape)

namespace OneWayLiveness

/-- A system of equations in which each letter and each endmarker imposes homogeneous linear
equations on the vectors at its two ends. A set of equations is given by its space of solutions.
Those of the left endmarker also involve one scalar, which the system asks to be `1`. This is a
*system of linear equations* in the sense of Section 6 of the note. -/
structure LinearSystem (F α V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  /-- The equations of `⊢`, on the given scalar and the vector after `⊢`. -/
  leftEnd : Submodule F (F × V)
  /-- The equations of a letter, on the vectors before and after it. -/
  letter : α → Submodule F (V × V)
  /-- The equations of `⊣`, on the vector before it. -/
  rightEnd : Submodule F V

namespace LinearSystem

variable {F α V H : Type*} [Field F] [AddCommGroup V] [Module F V] (S : LinearSystem F α V)

/-- The equations of `⊢ w ⊣` have a solution in which the given scalar is `1`. Here `ξ i` is the
vector that stands after the first `i` letters. -/
def Solvable (w : List α) : Prop :=
  ∃ ξ : ℕ → V, (1, ξ 0) ∈ S.leftEnd ∧ (∀ i (_ : i < w.length), (ξ i, ξ (i + 1)) ∈ S.letter w[i]) ∧
    ξ w.length ∈ S.rightEnd

/-- The relation `R_w`: which vectors at the left end of `w` go with which at its right end
(Definition 3.2). -/
def relation (w : List α) : LinearRelation F V := (w.map fun a => ⟨S.letter a⟩).prod

theorem relation_append (w w' : List α) :
    S.relation (w ++ w') = S.relation w * S.relation w' := by
  simp only [relation, List.map_append, List.prod_append]

private theorem mem_relation_iff (w : List α) (ξ η : V) :
    (ξ, η) ∈ S.relation w ↔ ∃ p : ℕ → V, p 0 = ξ ∧
      (∀ i (_ : i < w.length), (p i, p (i + 1)) ∈ S.letter w[i]) ∧ p w.length = η := by
  induction w generalizing ξ with
  | nil =>
    simp only [relation, List.map_nil, List.prod_nil, LinearRelation.mem_one, List.length_nil,
      Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
    exact ⟨fun h => ⟨fun _ => ξ, rfl, h⟩, fun ⟨_, hu, hv⟩ => hu.symm.trans hv⟩
  | cons a w ih =>
    have hcons : S.relation (a :: w) = ⟨S.letter a⟩ * S.relation w := by
      simp only [relation, List.map_cons, List.prod_cons]
    rw [hcons, LinearRelation.mem_mul]
    simp only [ih]
    constructor
    · rintro ⟨_, first, p, rfl, rest, last⟩
      refine ⟨fun | 0 => ξ | i + 1 => p i, rfl, ?_, last⟩
      rintro (_ | i) hi
      exacts [first, rest i (Nat.lt_of_succ_lt_succ hi)]
    · rintro ⟨p, rfl, path, last⟩
      exact ⟨p 1, path 0 (Nat.succ_pos _), fun i => p (i + 1), rfl,
        fun i hi => path (i + 1) (Nat.succ_lt_succ hi), last⟩

theorem solvable_iff (w : List α) :
    S.Solvable w ↔ ∃ ξ η, (1, ξ) ∈ S.leftEnd ∧ (ξ, η) ∈ S.relation w ∧ η ∈ S.rightEnd := by
  simp only [mem_relation_iff]
  exact ⟨fun ⟨p, hS, path, hT⟩ => ⟨_, _, hS, ⟨p, rfl, path, rfl⟩, hT⟩,
    fun ⟨_, _, hS, ⟨p, hu, path, hv⟩, hT⟩ => ⟨p, hu ▸ hS, path, hv ▸ hT⟩⟩

variable {S} in
/-- If `R_w ⊆ R_w'`, then `w'` can replace `w` in any solution (Lemma 3.3). -/
theorem Solvable.replace {t w w' t' : List α} (h : S.Solvable (t ++ w ++ t'))
    (le : S.relation w ≤ S.relation w') : S.Solvable (t ++ w' ++ t') := by
  rw [solvable_iff, relation_append, relation_append] at h ⊢
  obtain ⟨ξ, η, left, hmid, right⟩ := h
  obtain ⟨η', hx, after⟩ := LinearRelation.mem_mul.1 hmid
  obtain ⟨ξ', before, middle⟩ := LinearRelation.mem_mul.1 hx
  exact ⟨ξ, η, left,
    LinearRelation.mem_mul.2 ⟨η', LinearRelation.mem_mul.2 ⟨ξ', before, le middle⟩, after⟩, right⟩

end LinearSystem

/-! ## Linear covers -/

/-- A linear cover of the elementary matrices on the lanes `H` by linear relations on `V`
(Definition 3.4). The note's homomorphism `φ : S → B_H` is given by its graph: `Lifts x A` says
that `x` lies in `S` and `φ x = A`. By the last condition, `x` determines `A`. -/
structure LinearCover (F V H : Type*) [Field F] [AddCommGroup V] [Module F V] where
  /-- `x` is a lift of `A`. -/
  Lifts : LinearRelation F V → BoolMatrix H → Prop
  /-- Products of lifts lift products. -/
  lifts_mul {x y A B} : Lifts x A → Lifts y B → Lifts (x * y) (A * B)
  /-- Every elementary matrix has a lift. -/
  exists_lift {A} : A ∈ elementary H → ∃ x, Lifts x A
  /-- A larger relation lifts a smaller matrix. -/
  reverses {x y A B} : Lifts x A → Lifts y B → x ≤ y → B ⊆ A

namespace LinearSystem

variable {F α V : Type*} [Field F] [AddCommGroup V] [Module F V] (S : LinearSystem F α V)

/-- If every elementary matrix is the product of a word and the system is solvable on exactly the
words that are not live, then the relations of the words form a linear cover, with `R_w` a lift of
the product of `w` (Proposition 3.5, proved for any system of equations as Section 6 of the note
remarks). -/
def cover {H : Type*} [Finite H] (layer : α → BoolMatrix H)
    (spelled : ∀ A ∈ elementary H, ∃ w : List α, (w.map layer).prod = A)
    (hS : ∀ w, S.Solvable w ↔ (w.map layer).prod = ∅) : LinearCover F V H where
  Lifts x A := ∃ w, S.relation w = x ∧ (w.map layer).prod = A
  lifts_mul := by
    rintro _ _ _ _ ⟨w, rfl, rfl⟩ ⟨w', rfl, rfl⟩
    exact ⟨w ++ w', S.relation_append w w', by simp only [List.map_append, List.prod_append]⟩
  exists_lift hA := have ⟨w, hw⟩ := spelled _ hA; ⟨_, w, rfl, hw⟩
  reverses := by
    rintro _ _ _ _ ⟨w, rfl, rfl⟩ ⟨w', rfl, rfl⟩ le ⟨u, v⟩
    -- Between a prefix that keeps only the lane `u` and a suffix that keeps only `v`, a word is
    -- live exactly when it joins them.
    obtain ⟨t, ht⟩ := spelled _ (diagonal_mem_elementary {u})
    obtain ⟨t', ht'⟩ := spelled _ (diagonal_mem_elementary {v})
    have test (w : List α) : S.Solvable (t ++ w ++ t') ↔ (u, v) ∉ (w.map layer).prod := by
      rw [hS, ← not_iff_not, ← ne_eq, ne_empty_iff]
      simp only [List.map_append, List.prod_append, ht, ht', BoolMatrix.mem_mul, mem_diagonal,
        Set.mem_singleton_iff, not_not]
      exact ⟨by grind, fun h => ⟨u, v, v, ⟨u, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩⟩
    rw [← not_imp_not, ← test, ← test]
    exact fun h => h.replace le

end LinearSystem

namespace LinearCover

variable {F V H : Type*} [Field F] [AddCommGroup V] [Module F V] {C : LinearCover F V H}
  {a e q q' x y : LinearRelation F V} {A B Q Q' : BoolMatrix H}

theorem Lifts.unique (hA : C.Lifts x A) (hB : C.Lifts x B) : A = B :=
  (C.reverses hB hA le_rfl).antisymm (C.reverses hA hB le_rfl)

theorem Lifts.mul (hx : C.Lifts x A) (hy : C.Lifts y B) : C.Lifts (x * y) (A * B) :=
  C.lifts_mul hx hy

theorem Lifts.pow_mul (hx : C.Lifts x A) (hy : C.Lifts y B) :
    ∀ m : ℕ, C.Lifts (x ^ m * y) (A ^ m * B)
  | 0 => by simpa only [pow_zero, one_mul] using hy
  | m + 1 => by simpa only [pow_succ', mul_assoc] using hx.mul (hx.pow_mul hy m)

variable (C) in
/-- `e` is an idempotent lift of `A`. -/
structure IdempotentLift (e : LinearRelation F V) (A : BoolMatrix H) : Prop where
  idempotent : IsIdempotentElem e
  lifts : C.Lifts e A

theorem IdempotentLift.sandwich (hq : C.IdempotentLift q Q) (hx : C.Lifts x A) :
    C.Lifts (q * x * q) (Q * A * Q) :=
  (hq.lifts.mul hx).mul hq.lifts

/-- A lift of an idempotent matrix has a positive power that is an idempotent lift of it. -/
theorem Lifts.exists_idempotent [Finite V] (hx : C.Lifts x A) (hA : IsIdempotentElem A) :
    ∃ m, C.IdempotentLift (x ^ (m + 1)) A := by
  obtain ⟨k, hk, idem⟩ := Cslib.exists_idempotent_pow x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨m, idem, ?_⟩
  simpa only [zero_add, ← pow_succ, hA.pow_succ_eq] using hx.pow_mul hx m

/-! ### Permuting the lanes -/

variable (C) in
/-- `e` is an idempotent lift of `I` with minimal fixed space. -/
structure MinimalLift (e : LinearRelation F V) : Prop extends C.IdempotentLift e 1 where
  minimal : ∀ e', C.IdempotentLift e' 1 → fix e' ≤ fix e → fix e' = fix e

theorem IdempotentLift.exists_minimal [Finite V] (he : C.IdempotentLift e 1) :
    ∃ e', C.MinimalLift e' ∧ fix e' ≤ fix e := by
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun X : Submodule F V => (X : Set V)) SetLike.coe_injective
  obtain ⟨e', ⟨he', le⟩, least⟩ := exists_minimalFor_of_wellFoundedLT
    (fun x => C.IdempotentLift x 1 ∧ fix x ≤ fix e) fix ⟨e, he, le_rfl⟩
  exact ⟨e', ⟨he', fun x hx h => h.antisymm (least ⟨hx, h.trans le⟩ h)⟩, le⟩

/-- At a lift of `I` with minimal fixed space, permuting the lanes does not increase the loss
(Lemma 4.3). -/
theorem MinimalLift.exists_conj [Finite V] [FiniteDimensional F V] (he : C.MinimalLift e)
    (ha : C.Lifts a A) (G : Equiv.Perm H) :
    ∃ b, C.Lifts b (perm G⁻¹ * A * perm G) ∧ loss e b ≤ loss e a := by
  obtain ⟨g₀, hg₀⟩ := C.exists_lift (perm_mem_elementary G)
  obtain ⟨y₀, hy₀⟩ := C.exists_lift (perm_mem_elementary G⁻¹)
  have inverse : perm G⁻¹ * perm G = 1 := by rw [← perm_mul, mul_inv_cancel, perm_one]
  let g := e * g₀ * e
  let y := e * y₀ * e
  have hg : C.Lifts g (perm G) := by
    simpa only [mul_one, one_mul] using he.sandwich hg₀
  have hy : C.Lifts y (perm G⁻¹) := by
    simpa only [mul_one, one_mul] using he.sandwich hy₀
  -- A lift `g'` of the inverse, such that `g' g` is idempotent.
  obtain ⟨k, hk, hm⟩ := Cslib.exists_idempotent_pow (y * g)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let g' := (y * g) ^ m * y
  have hg' : C.Lifts g' (perm G⁻¹) := by
    simpa only [inverse, one_pow, one_mul] using (hy.mul hg).pow_mul hy m
  have g'g : g' * g = (y * g) ^ (m + 1) := (mul_assoc _ y g).trans (pow_succ _ m).symm
  -- By minimality, permuting and undoing loses nothing.
  have same : fix (g' * g) = fix e := by
    refine he.minimal _ ⟨g'g ▸ hm, inverse ▸ hg'.mul hg⟩ ?_
    rw [g'g]
    simpa only [g, y, mul_assoc] using fix_sandwich_pow_le he.idempotent (y₀ * e * e * g₀) m
  have below : fix (g * g') ≤ fix e := by
    simpa only [g', g, y, mul_assoc] using
      fix_sandwich_le he.idempotent (g₀ * e * (y * g) ^ m * e * y₀)
  refine ⟨g' * a * g, (hg'.mul ha).mul hg, ?_⟩
  calc loss e (g' * a * g) ≤ loss (g' * g) (g' * a * g) := codim_mono_left same.ge
    _ ≤ loss (g * g') a := loss_conj_le g' a g
    _ ≤ loss e a := codim_mono_left below

/-- If one edge has loss `c`, then at a suitable lift of `I` every edge can be made with loss at
most `c`. -/
theorem IdempotentLift.exists_all_edges [Finite V] [FiniteDimensional F V] {u₀ v₀ : H}
    (he : C.IdempotentLift e 1) (h₀ : u₀ ≠ v₀) (ha : C.Lifts a (addEdge u₀ v₀)) :
    ∃ e', C.IdempotentLift e' 1 ∧
      ∀ u v, u ≠ v → ∃ b, C.Lifts b (addEdge u v) ∧ loss e' b ≤ loss e a := by
  obtain ⟨e', he', le⟩ := he.exists_minimal
  refine ⟨e', he'.toIdempotentLift, fun u v huv => ?_⟩
  obtain ⟨G, hG⟩ := exists_conj_addEdge h₀ huv
  obtain ⟨b, hb, hloss⟩ := he'.exists_conj ha G
  exact ⟨b, hG ▸ hb, hloss.trans (codim_mono_left le)⟩

/-! ### Passing to fewer lanes

Here `Q` is an idempotent matrix that is the identity on a set `S` of lanes. A matrix `A` on those
lanes is represented by `Q A Q`. -/

variable [Finite H] {S : Set H}

variable (C) in
/-- The cover for the lanes in `S`, in which the lifts of `A` are the lifts of `Q A Q`. -/
def restrict (hmem : Q ∈ elementary H) (hQ : IsIdempotentElem Q) (hS : Q.restrict S = 1) :
    LinearCover F V S where
  Lifts x A := C.Lifts x (Q * A.extend * Q)
  lifts_mul hx hy := sandwich_mul_sandwich hQ hS _ _ ▸ hx.mul hy
  exists_lift hA := C.exists_lift (mul_mem (mul_mem hmem (extend_mem_elementary hA)) hmem)
  reverses {x y A B} hx hy hxy := by
    have : (Q * B.extend * Q).restrict S ⊆ (Q * A.extend * Q).restrict S :=
      fun ⟨_, _⟩ h => mem_restrict.2 (C.reverses hx hy hxy (mem_restrict.1 h))
    simpa only [restrict_mul_extend_mul, hS, one_mul, mul_one] using this

/-- In a step from `Q` to `Q'`, where `Q` is the identity on `S`, the other lanes may be ignored
with no increase in the loss (Lemma 5.2). -/
theorem IdempotentLift.exists_restriction [Finite V] [FiniteDimensional F V]
    (hq : C.IdempotentLift q Q) (hq' : C.Lifts q' Q') (hmem : Q ∈ elementary H)
    (hS : Q.restrict S = 1) (hQ' : Q * Q' * Q = Q') :
    ∃ (C' : LinearCover F V S) (f b : LinearRelation F V),
      C'.IdempotentLift f 1 ∧ C'.Lifts b (Q'.restrict S) ∧ loss f b ≤ loss q q' := by
  have square : C.Lifts q (Q * Q) := hq.idempotent.eq ▸ hq.lifts.mul hq.lifts
  have hQ : IsIdempotentElem Q := square.unique hq.lifts
  let C' := C.restrict hmem hQ hS
  obtain ⟨x, hx⟩ := C.exists_lift (extend_mem_elementary (one_mem (elementary S)))
  obtain ⟨m, hf⟩ := Lifts.exists_idempotent (C := C') (hq.sandwich hx) .one
  let f := (q * x * q) ^ (m + 1)
  refine ⟨C', f, f * q' * f, hf, ?_, ?_⟩
  · have := C.lifts_mul (C.lifts_mul hf.lifts hq') hf.lifts
    rwa [sandwich_mul_mul_sandwich, hQ', one_mul, mul_one] at this
  · calc loss f (f * q' * f) ≤ loss f q' :=
          codim_anti_right fun _ ⟨hf, hq'⟩ => mem_fix_mul (mem_fix_mul hf hq') hf
      _ ≤ loss q q' := codim_mono_left (fix_sandwich_pow_le hq.idempotent x m)

end LinearCover

end OneWayLiveness

/-! ## The equations of a deterministic automaton -/

namespace TwoWayHaltingDA

variable {Symbol K : Type*} (M : TwoWayHaltingDA K Symbol)

/-- Equations (3.1) of the note for one cell that holds `σ`. Here `μ 0 p` is the label of the
state `p` on this cell, and `μ (-1)` and `μ 1` are the labels on its neighbors. -/
def cellEquations (σ : TapeSymbol Symbol) : Submodule (ZMod 2) (SignType → K → ZMod 2) where
  carrier := {μ | (∀ p r m, M.tr p σ = .go r m → μ .zero p = μ m r) ∧
    ∀ p, M.tr p σ = .accept → μ .zero p = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' hμ hν := ⟨fun p r d h => by simp only [Pi.add_apply, hμ.1 p r d h, hν.1 p r d h],
    fun p h => by simp only [Pi.add_apply, hμ.2 p h, hν.2 p h, add_zero]⟩
  smul_mem' c _ hμ := ⟨fun p r d h => by simp only [Pi.smul_apply, hμ.1 p r d h],
    fun p h => by simp only [Pi.smul_apply, hμ.2 p h, smul_zero]⟩

/-- A labeling of the configurations is consistent if it satisfies the equations of every cell. -/
def Consistent (w : List Symbol) (label : ℕ → K → ZMod 2) : Prop :=
  ∀ i ≤ w.length + 1, (fun m : SignType => label (moveHead m i)) ∈ M.cellEquations (tape w i)

/-- A word is rejected if and only if a consistent labeling puts `1` on the initial configuration
(Lemma 3.1). Determinism gives the converse: label with `1` exactly the configurations that do not
lead to acceptance. -/
theorem notMem_language_iff (w : List Symbol) :
    w ∉ Acceptor.language M ↔ ∃ label, M.Consistent w label ∧ label 0 M.start = 1 := by
  classical
  rw [Acceptor.mem_language, accepts_iff]
  constructor
  · -- Put a `1` on exactly the configurations that do not lead to acceptance.
    refine fun rejected => ⟨fun i p => if M.AcceptsFrom w p i then 0 else 1,
      fun i _ => ⟨?_, ?_⟩, ite_eq_right rejected⟩
    · exact fun p r d h => if_congr (show M.AcceptsFrom w p (moveHead .zero i) ↔ _ by
        rw [moveHead_zero, acceptsFrom_iff, h]) rfl rfl
    · exact fun p h => ite_eq_left (.accept (by rwa [moveHead_zero]))
  · -- The label is `0` all along an accepting computation.
    rintro ⟨label, consistent, one⟩ accepted
    have zero {p i} (h : M.AcceptsFrom w p i) (hi : i ≤ w.length + 1) : label i p = 0 := by
      induction h with
      | accept h => exact (consistent _ hi).2 _ h
      | @go p _ r _ h _ ih =>
        exact ((consistent _ hi).1 _ _ _ h).trans
          (ih (moveHead_le hi fun last right => M.tr_rightEnd p r (last ▸ right ▸ h)))
    exact one_ne_zero (one.symm.trans (zero accepted (Nat.zero_le _)))

/-- The labels of two adjacent cells: the vector at a cut of the tape. -/
abbrev Cut (K : Type*) := (K → ZMod 2) × (K → ZMod 2)

theorem finrank_cut [Fintype K] : Module.finrank (ZMod 2) (Cut K) = 2 * Fintype.card K := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]

/-- The vector at the left end of a cell. -/
private def leftCut : (SignType → K → ZMod 2) →ₗ[ZMod 2] Cut K := .prod (.proj .neg) (.proj .zero)

/-- The vector at the right end of a cell. -/
private def rightCut : (SignType → K → ZMod 2) →ₗ[ZMod 2] Cut K := .prod (.proj .zero) (.proj .pos)

/-- The label of the initial state on a cell. -/
private def startLabel : (SignType → K → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj M.start ∘ₗ LinearMap.proj (φ := fun _ => K → ZMod 2) SignType.zero

/-- The equations of the automaton (Definition 3.2 of the note): those of a cell relate the vectors
at its two ends, and the given bit at the left end is the label of the initial configuration. -/
def equations : LinearSystem (ZMod 2) Symbol (Cut K) where
  leftEnd := (M.cellEquations .leftEnd).map (M.startLabel.prod rightCut)
  letter a := (M.cellEquations (.sym a)).map (leftCut.prod rightCut)
  rightEnd := (M.cellEquations .rightEnd).map leftCut

variable {M} in
/-- The equations of an endmarker do not involve the labels beyond it. -/
private theorem mem_cellEquations_of_agree {σ : TapeSymbol Symbol} {μ ν : SignType → K → ZMod 2}
    (h : μ ∈ M.cellEquations σ) (left : σ ≠ .leftEnd → ν .neg = μ .neg)
    (stay : ν .zero = μ .zero) (right : σ ≠ .rightEnd → ν .pos = μ .pos) :
    ν ∈ M.cellEquations σ := by
  refine ⟨fun p r d step => ?_, stay ▸ h.2⟩
  rw [stay, h.1 p r d step]
  match d with
  | .neg => rw [left fun e => M.tr_leftEnd p r (e ▸ step)]
  | .zero => rw [stay]
  | .pos => rw [right fun e => M.tr_rightEnd p r (e ▸ step)]

/-- The equations of an automaton are solvable on exactly the words that it does not accept,
because their solutions are the consistent labelings, read two cells at a time. -/
theorem solvable_equations (w : List Symbol) :
    M.equations.Solvable w ↔ w ∉ Acceptor.language M := by
  rw [notMem_language_iff]
  constructor
  · rintro ⟨ξ, first, letters, last⟩
    let label : ℕ → K → ZMod 2 | 0 => (ξ 0).1 | i + 1 => (ξ i).2
    have cuts : ∀ i ≤ w.length, ξ i = (label i, label (i + 1))
      | 0, _ => rfl
      | i + 1, hi => by
        obtain ⟨μ, -, hμ⟩ := letters i hi
        exact Prod.ext ((congrArg (·.2.1) hμ).symm.trans (congrArg (·.1.2) hμ)) rfl
    obtain ⟨μ, hμ, ends⟩ := first
    refine ⟨label, ?_, (congrFun (congrArg (·.2.1) ends) M.start).symm.trans (congrArg (·.1) ends)⟩
    rintro (_ | i) hi
    · exact mem_cellEquations_of_agree hμ (absurd rfl) (congrArg (·.2.1) ends.symm)
        fun _ => congrArg (·.2.2) ends.symm
    obtain hi | rfl := (Nat.le_of_succ_le_succ hi).lt_or_eq
    · obtain ⟨μ, hμ, ends⟩ := letters i hi
      rw [cuts i hi.le] at ends
      rw [TwoWayDA.tape_succ_lt w hi]
      exact mem_cellEquations_of_agree hμ (fun _ => congrArg (·.1.1) ends.symm)
        (congrArg (·.1.2) ends.symm) fun _ => congrArg (·.2.2) ends.symm
    · obtain ⟨μ, hμ, ends⟩ := last
      rw [cuts _ le_rfl] at ends
      rw [TwoWayDA.tape_last]
      exact mem_cellEquations_of_agree hμ (fun _ => congrArg (·.1) ends.symm)
        (congrArg (·.2) ends.symm) (absurd rfl)
  · rintro ⟨label, consistent, one⟩
    refine ⟨fun i => (label i, label (i + 1)), ?_, fun i hi => ?_, ?_⟩
    · exact ⟨_, consistent 0 (Nat.zero_le _), Prod.ext one rfl⟩
    · exact ⟨_, TwoWayDA.tape_succ_lt w hi ▸ consistent (i + 1) (Nat.le_succ_of_le hi), rfl⟩
    · exact ⟨_, TwoWayDA.tape_last w ▸ consistent (w.length + 1) le_rfl, rfl⟩

end TwoWayHaltingDA

end Cslib.Automata
