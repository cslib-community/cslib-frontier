/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.GameShape

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Public-coin Arthur–Merlin games with a fixed pattern of moves

The Arthur–Merlin games of [Babai][Babai1985] and [Babai and Moran][BabaiMoran1988]
[Arora and Barak, Section 8.2][AroraBarak09] with any fixed pattern of moves, built on the unified
extensive-form bit-block game model in
`CslibFrontier.Computability.Complexity.Classes.GameShape`. A move is `GamePlayer.verifier`
(Arthur sends fresh random bits) or `GamePlayer.prover` (Merlin sends a message). A polynomial
shape `List (GamePlayer × Polynomial ℕ)` evaluates to a `GameShape` at the length `n` of the
encoded instance (`Cslib.Complexity.GameShape.evalShape`). The verifier reads the whole transcript,
the messages concatenated in order.

The value of a game is counted exactly via `Cslib.Complexity.GameShape.evalNat`, as for `MA` and
`AM` (`Cslib.Complexity.MA`, `Cslib.Complexity.AM`). Divided by `2 ^ B`, where `B` is the number
of Arthur's bits (`Cslib.Complexity.GameShape.verifierBits`), it is the acceptance probability
against an optimal Merlin (`Cslib.Complexity.GameShape.evalRat true`). A problem `A` is in
`AMGameClass enc π` when some polynomial shape with move pattern `π` and some polynomial-time
verifier have count at least two thirds of `2 ^ B` on members and at most one third on non-members
(`Cslib.Complexity.IsAMGameVerifier`). The alternating patterns give `AM[k]` and `MA[k]`
(`Cslib.Complexity.AMk`, `Cslib.Complexity.MAk`).

## Main definitions

* `Cslib.Complexity.IsAMGameVerifier`, `Cslib.Complexity.AMGameClass`.
* `Cslib.Complexity.AMk`, `Cslib.Complexity.MAk`: `AM[k]` and `MA[k]`.

## Main results

* `Cslib.Complexity.isAMGameVerifier_iff_value`: normalized rational game-value characterization.
* `Cslib.Complexity.AMGameClass_nil`, `Cslib.Complexity.AMGameClass_arthur`,
  `Cslib.Complexity.AMGameClass_merlin`: the patterns `[]`, `A`, `M` give `P`, `BPP`, `NP`
  (`Cslib.Complexity.AMk_zero`, `Cslib.Complexity.MAk_zero`, `Cslib.Complexity.AMk_one`,
  `Cslib.Complexity.MAk_one`).
* `Cslib.Complexity.AMGameClass_arthur_merlin`: the pattern `A M` gives `AM`
  (`Cslib.Complexity.AMk_two`).
* `Cslib.Complexity.AMGameClass_merlin_arthur`: the pattern `M A` gives `MA`
  (`Cslib.Complexity.MAk_two`).
* `Cslib.Complexity.mem_AMGameClass_cons_merlin`: existential quantification over polynomially long
  words prepends a Merlin move.
* `Cslib.Complexity.AMGameClass_insert`, `Cslib.Complexity.AMGameClass_merge`,
  `Cslib.Complexity.AMGameClass_mono`: inserting a move, or merging two consecutive moves of the
  same player, does not shrink the class. So game classes are monotone along sublists of patterns.

The round collapse `AM[k] = AM` is in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.RoundCollapse`, and parallel repetition
and error reduction in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.Repetition`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

/-- `V` is a game verifier for `A` with the polynomial shape `G`, evaluated at the length `n` of
the encoded instance: on a member an optimal Merlin makes `V (a, t)` accept for at least two thirds
of Arthur's random strings, and on a non-member for at most one third of them, whatever Merlin
sends. -/
def IsAMGameVerifier (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ))
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ verifierBits (evalShape G (enc a).length) ≤
      3 * evalNat (evalShape G (enc a).length) fun t => (V (a, t)).toNat) ∧
    (a ∉ A → 3 * evalNat (evalShape G (enc a).length) (fun t => (V (a, t)).toNat) ≤
      2 ^ verifierBits (evalShape G (enc a).length))

/-- The problems with polynomial-time public-coin game verifiers whose moves follow the pattern
`π`, with polynomially long messages, with respect to the encoding `enc` of instances
[Babai and Moran][BabaiMoran1988]. -/
def AMGameClass (enc : α ↪ List Bool) (π : List GamePlayer) : Set (Set α) :=
  {A | ∃ (G : List (GamePlayer × Polynomial ℕ)) (V : α × List Bool → Bool),
    G.map Prod.fst = π ∧ ComputableInPolyTime V (encProd enc encBits) encBool ∧
      IsAMGameVerifier enc G V A}

/-- `AM[k]`: `k` alternating moves, Arthur (verifier) first. -/
def AMk (enc : α ↪ List Bool) (k : ℕ) : Set (Set α) :=
  AMGameClass enc (GamePlayer.alternating .verifier k)

/-- `MA[k]`: `k` alternating moves, Merlin (prover) first. -/
def MAk (enc : α ↪ List Bool) (k : ℕ) : Set (Set α) :=
  AMGameClass enc (GamePlayer.alternating .prover k)

theorem isAMGameVerifier_iff_value {enc : α ↪ List Bool} {G : List (GamePlayer × Polynomial ℕ)}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifier enc G V A ↔ ∀ a,
      (a ∈ A → 2 ≤ 3 * evalRat true (evalShape G (enc a).length)
        (fun t => ((V (a, t)).toNat : ℚ))) ∧
      (a ∉ A → 3 * evalRat true (evalShape G (enc a).length)
        (fun t => ((V (a, t)).toNat : ℚ)) ≤ 1) := by
  refine forall_congr' fun a => ?_
  have hpos : (0 : ℚ) < 2 ^ verifierBits (evalShape G (enc a).length) := by positivity
  refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · rw [← Nat.cast_le (α := ℚ)]
    push_cast
    rw [evalNat_eq_two_pow_mul_evalRat, mul_comm (2 : ℚ), mul_left_comm (3 : ℚ),
      mul_le_mul_iff_right₀ hpos]
  · rw [← Nat.cast_le (α := ℚ)]
    push_cast
    rw [evalNat_eq_two_pow_mul_evalRat, mul_left_comm (3 : ℚ), mul_le_iff_le_one_right hpos]

theorem AMGameClass_insert {enc : α ↪ List Bool} (σ τ : List GamePlayer) (x : GamePlayer) :
    AMGameClass enc (σ ++ τ) ⊆ AMGameClass enc (σ ++ x :: τ) := by
  rintro A ⟨G, V, hG, hV, hA⟩
  obtain ⟨Gσ, Gτ, rfl, hσ, hτ⟩ := List.map_eq_append_iff.1 hG
  refine ⟨Gσ ++ (x, 0) :: Gτ, V, by simp [hσ, hτ], hV, ?_⟩
  rw [isAMGameVerifier_iff_value] at hA ⊢
  intro a
  simpa only [evalShape_append, evalShape_cons, Polynomial.eval_zero, evalRat_insert_zero] using
    hA a

theorem AMGameClass_merge {enc : α ↪ List Bool} (σ τ : List GamePlayer) (x : GamePlayer) :
    AMGameClass enc (σ ++ x :: x :: τ) ⊆ AMGameClass enc (σ ++ x :: τ) := by
  rintro A ⟨G, V, hG, hV, hA⟩
  obtain ⟨Gσ, G', rfl, hσ, h'⟩ := List.map_eq_append_iff.1 hG
  obtain ⟨⟨x₁, p₁⟩, G'', rfl, rfl, h''⟩ := List.map_eq_cons_iff.1 h'
  obtain ⟨⟨x₂, p₂⟩, Gτ, rfl, rfl, hτ⟩ := List.map_eq_cons_iff.1 h''
  refine ⟨Gσ ++ (x₂, p₁ + p₂) :: Gτ, V, by simp [hσ, hτ], hV, ?_⟩
  rw [isAMGameVerifier_iff_value] at hA ⊢
  intro a
  cases x₂
  · simpa only [evalShape_append, evalShape_cons, Polynomial.eval_add, evalRat_merge_verifier] using
      hA a
  · simpa only [evalShape_append, evalShape_cons, Polynomial.eval_add, evalRat_merge_prover] using
      hA a

/-- Game classes grow along sublists of move patterns, inside any fixed prefix. -/
private theorem AMGameClass_mono_sublist_append {enc : α ↪ List Bool} {l₁ l₂ : List GamePlayer}
    (h : List.Sublist l₁ l₂) (σ : List GamePlayer) :
    AMGameClass enc (σ ++ l₁) ⊆ AMGameClass enc (σ ++ l₂) := by
  induction h generalizing σ with
  | slnil => exact le_rfl
  | cons x _ ih => exact (ih σ).trans (AMGameClass_insert σ _ x)
  | cons_cons x _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using ih (σ ++ [x])

/-- **Padding**: game classes are monotone in the move pattern under `List.Sublist`. -/
theorem AMGameClass_mono {enc : α ↪ List Bool} {π₁ π₂ : List GamePlayer} (h : List.Sublist π₁ π₂) :
    AMGameClass enc π₁ ⊆ AMGameClass enc π₂ :=
  AMGameClass_mono_sublist_append h []

private theorem sum_toNat_eq_card {ι : Type} [Fintype ι] (f : ι → Bool) :
    ∑ i, (f i).toNat = #{i | f i = true} := by
  rw [card_filter]
  exact sum_congr rfl fun i _ => by cases f i <;> rfl

private theorem sup_toNat_eq {ι : Type} [Fintype ι] (f : ι → Bool) :
    (univ.sup fun i => (f i).toNat) = (decide (∃ i, f i = true)).toNat := by
  by_cases h : ∃ i, f i = true
  · obtain ⟨i, hi⟩ := h
    rw [decide_eq_true ⟨i, hi⟩]
    exact le_antisymm (Finset.sup_le fun j _ => Bool.toNat_le (f j))
      (by simpa [hi] using Finset.le_sup (f := fun i => (f i).toNat) (mem_univ i))
  · simp only [not_exists, Bool.not_eq_true] at h
    simp [h]

private theorem map_fst_eq_singleton {G : List (GamePlayer × Polynomial ℕ)} {x : GamePlayer}
    (h : G.map Prod.fst = [x]) : ∃ p : Polynomial ℕ, G = [(x, p)] := by
  match G, h with
  | [(_, p)], rfl => exact ⟨p, rfl⟩

private theorem map_fst_eq_pair {G : List (GamePlayer × Polynomial ℕ)} {x y : GamePlayer}
    (h : G.map Prod.fst = [x, y]) : ∃ p q : Polynomial ℕ, G = [(x, p), (y, q)] := by
  match G, h with
  | [(_, p), (_, q)], rfl => exact ⟨p, q, rfl⟩

/-- A zero-move game verifier is a deterministic decider on the empty transcript. -/
theorem isAMGameVerifier_nil_iff {enc : α ↪ List Bool} {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifier enc [] V A ↔ ∀ a, a ∈ A ↔ V (a, []) = true := by
  refine forall_congr' fun a => ?_
  simp only [evalShape, List.map_nil, verifierBits_nil, pow_zero, mul_one, evalNat_nil]
  by_cases ha : a ∈ A <;> cases V (a, []) <;> simp [ha]

/-- A single-move Arthur (verifier) game verifier is a bounded-error decider. -/
theorem isAMGameVerifier_arthur_iff {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifier enc [(.verifier, p)] V A ↔ DecidesWithBoundedError enc p V A := by
  refine forall_congr' fun a => ?_
  simp only [evalShape, List.map_cons, List.map_nil, evalNat_verifier, evalNat_nil, List.append_nil,
    sum_toNat_eq_card, verifierBits_verifier, verifierBits_nil, add_zero]
  exact and_congr (imp_congr_right fun _ => boundedErrorAt_true_iff.symm)
    (imp_congr_right fun _ => boundedErrorAt_false_iff.symm)

/-- A single-move Merlin (prover) game verifier is an `NP` verifier. -/
theorem isAMGameVerifier_merlin_iff {enc : α ↪ List Bool} {q : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifier enc [(.prover, q)] V A ↔ IsVerifier enc q V A := by
  refine forall_congr' fun a => ?_
  simp only [evalShape, List.map_cons, List.map_nil, evalNat_prover, evalNat_nil, List.append_nil,
    sup_toNat_eq, verifierBits_prover, verifierBits_nil, pow_zero, mul_one]
  have hex : (∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn y) = true) ↔
      ∃ w : List Bool, w.length = q.eval (enc a).length ∧ V (a, w) = true :=
    ⟨fun ⟨y, hy⟩ => ⟨List.ofFn y, List.length_ofFn, hy⟩,
      fun ⟨w, hw, hVw⟩ => ⟨BitString.ofList _ w, by rwa [BitString.ofFn_ofList hw]⟩⟩
  by_cases ha : a ∈ A <;>
    by_cases hy : ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn y) = true <;>
    simp [ha, hy, ← hex]

theorem isAMGameVerifier_arthur_merlin_iff {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifier enc [(.verifier, p), (.prover, q)] V A ↔
      IsArthurMerlinVerifier enc p q V A := by
  refine forall_congr' fun a => ?_
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset
    (Fin (p.eval (enc a).length) → Bool))) fun r =>
      ∃ y : Fin (q.eval (enc a).length) → Bool, V (a, List.ofFn r ++ List.ofFn y) = true
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, not_exists,
    Bool.not_eq_true] at hsum
  simp only [evalShape, List.map_cons, List.map_nil, evalNat_verifier, evalNat_prover, evalNat_nil,
    List.append_nil, sup_toNat_eq, sum_toNat_eq_card, decide_eq_true_eq, verifierBits_verifier,
    verifierBits_prover, verifierBits_nil, add_zero]
  exact and_congr_right fun _ => imp_congr_right fun _ => by omega

theorem isAMGameVerifier_merlin_arthur_iff {enc : α ↪ List Bool} {q p : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifier enc [(.prover, q), (.verifier, p)] V A ↔
      IsMerlinArthurVerifier enc q p V A := by
  refine forall_congr' fun a => ?_
  set f : (Fin (q.eval (enc a).length) → Bool) → ℕ := fun y =>
    #{r : Fin (p.eval (enc a).length) → Bool | V (a, List.ofFn y ++ List.ofFn r) = true}
  have hsum (y : Fin (q.eval (enc a).length) → Bool) :
      f y + #{r : Fin (p.eval (enc a).length) → Bool | V (a, List.ofFn y ++ List.ofFn r) = false} =
        2 ^ p.eval (enc a).length := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Bool.not_eq_true] using card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (p.eval (enc a).length) → Bool))) fun r =>
        V (a, List.ofFn y ++ List.ofFn r) = true
  simp only [evalShape, List.map_cons, List.map_nil, evalNat_verifier, evalNat_prover, evalNat_nil,
    List.append_nil, sum_toNat_eq_card, verifierBits_prover, verifierBits_verifier,
    verifierBits_nil, add_zero, BoundedErrorAt]
  refine and_congr (imp_congr_right fun _ => ⟨fun h => ?_, fun ⟨y, hy⟩ => ?_⟩)
    (imp_congr_right fun _ => ⟨fun h y => ?_, fun h => ?_⟩)
  · obtain ⟨y, -, hy⟩ := exists_mem_eq_sup univ univ_nonempty f
    exact ⟨y, by rwa [hy] at h⟩
  · exact hy.trans (Nat.mul_le_mul_left 3 (Finset.le_sup (f := f) (mem_univ y)))
  · linarith [hsum y, (Nat.mul_le_mul_left 3 (Finset.le_sup (f := f) (mem_univ y))).trans h]
  · obtain ⟨y, -, hy⟩ := exists_mem_eq_sup univ univ_nonempty f
    linarith [hy, h y, hsum y]

/-- **The empty game `[]` is `P`.** -/
theorem AMGameClass_nil {enc : α ↪ List Bool} : AMGameClass enc [] = P enc := by
  ext A
  refine ⟨fun ⟨G, V, hG, hV, hA⟩ => ?_, fun ⟨f, hf, hA⟩ =>
    ⟨[], fun x => f x.1, rfl, hf.comp (.fst enc encBits), isAMGameVerifier_nil_iff.2 hA⟩⟩
  rw [List.map_eq_nil_iff.1 hG] at hA
  exact ⟨fun a => V (a, []), by fun_prop, isAMGameVerifier_nil_iff.1 hA⟩

/-- **The game `A` is `BPP`.** -/
theorem AMGameClass_arthur {enc : α ↪ List Bool} : AMGameClass enc [.verifier] = BPP enc := by
  ext A
  refine ⟨fun ⟨G, V, hG, hV, hA⟩ => ?_, fun ⟨p, V, hV, hA⟩ =>
    ⟨[(.verifier, p)], V, rfl, hV, isAMGameVerifier_arthur_iff.2 hA⟩⟩
  obtain ⟨p, rfl⟩ := map_fst_eq_singleton hG
  exact ⟨p, V, hV, isAMGameVerifier_arthur_iff.1 hA⟩

/-- **The game `M` is `NP`.** -/
theorem AMGameClass_merlin {enc : α ↪ List Bool} : AMGameClass enc [.prover] = NP enc := by
  ext A
  refine ⟨fun ⟨G, V, hG, hV, hA⟩ => ?_, fun ⟨q, V, hV, hA⟩ =>
    ⟨[(.prover, q)], V, rfl, hV, isAMGameVerifier_merlin_iff.2 hA⟩⟩
  obtain ⟨q, rfl⟩ := map_fst_eq_singleton hG
  exact ⟨q, V, hV, isAMGameVerifier_merlin_iff.1 hA⟩

/-- **The game `A M` is `AM`.** -/
theorem AMGameClass_arthur_merlin {enc : α ↪ List Bool} :
    AMGameClass enc [.verifier, .prover] = AM enc := by
  ext A
  refine ⟨fun ⟨G, V, hG, hV, hA⟩ => ?_, fun ⟨p, q, V, hV, hA⟩ =>
    ⟨[(.verifier, p), (.prover, q)], V, rfl, hV, isAMGameVerifier_arthur_merlin_iff.2 hA⟩⟩
  obtain ⟨p, q, rfl⟩ := map_fst_eq_pair hG
  exact ⟨p, q, V, hV, isAMGameVerifier_arthur_merlin_iff.1 hA⟩

/-- **The game `M A` is `MA`.** -/
theorem AMGameClass_merlin_arthur {enc : α ↪ List Bool} :
    AMGameClass enc [.prover, .verifier] = MA enc := by
  ext A
  refine ⟨fun ⟨G, V, hG, hV, hA⟩ => ?_, fun ⟨q, p, V, hV, hA⟩ =>
    ⟨[(.prover, q), (.verifier, p)], V, rfl, hV, isAMGameVerifier_merlin_arthur_iff.2 hA⟩⟩
  obtain ⟨q, p, rfl⟩ := map_fst_eq_pair hG
  exact ⟨q, p, V, hV, isAMGameVerifier_merlin_arthur_iff.1 hA⟩

theorem AMk_zero {enc : α ↪ List Bool} : AMk enc 0 = P enc := AMGameClass_nil

theorem MAk_zero {enc : α ↪ List Bool} : MAk enc 0 = P enc := AMGameClass_nil

theorem AMk_one {enc : α ↪ List Bool} : AMk enc 1 = BPP enc := AMGameClass_arthur

theorem MAk_one {enc : α ↪ List Bool} : MAk enc 1 = NP enc := AMGameClass_merlin

theorem AMk_two {enc : α ↪ List Bool} : AMk enc 2 = AM enc := AMGameClass_arthur_merlin

theorem MAk_two {enc : α ↪ List Bool} : MAk enc 2 = MA enc := AMGameClass_merlin_arthur

/-- Prepending a polynomially bounded existential quantifier over words prepends a Merlin move
to a public-coin game. -/
theorem mem_AMGameClass_cons_merlin {enc : α ↪ List Bool} {B : Set (α × List Bool)}
    {π : List GamePlayer} (hB : B ∈ AMGameClass (encProd enc encBits) π) (p : Polynomial ℕ) :
    {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B} ∈
      AMGameClass enc (.prover :: π) := by
  obtain ⟨G, VB, hG, hVB, hB'⟩ := hB
  set L : Polynomial ℕ := 2 * Polynomial.X + 1 + p with hLdef
  have hL (a : α) (y : Fin (p.eval (enc a).length) → Bool) :
      (encProd enc encBits (a, List.ofFn y)).length = L.eval (enc a).length := by
    simp only [length_encProd, encBits_apply, List.length_ofFn, hLdef, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  have hp : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
      (encProd enc encBits) encUnary :=
    ((ComputableInPolyTime.unary_eval p).comp (.encoding_length enc)).comp (.fst _ _)
  refine ⟨(.prover, p) :: G.map (fun x => (x.1, x.2.comp L)),
    fun x => VB ((x.1, x.2.take (p.eval (enc x.1).length)),
      x.2.drop (p.eval (enc x.1).length)), ?_, ?_, fun a => ?_⟩
  · simp [Function.comp_def, hG]
  · exact hVB.comp (((ComputableInPolyTime.fst _ _).prod
      (.bitsTakeWithInput (.snd _ _) hp)).prod (.bitsDropWithInput (.snd _ _) hp))
  · have heval : evalShape (G.map fun x => (x.1, x.2.comp L)) (enc a).length =
        evalShape G (L.eval (enc a).length) := by
      simp [evalShape, List.map_map, Function.comp_def, Polynomial.eval_comp]
    simp only [evalShape_cons, heval, verifierBits_prover, evalNat_prover,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    set f : (Fin (p.eval (enc a).length) → Bool) → ℕ := fun y =>
      evalNat (evalShape G (L.eval (enc a).length)) fun t => (VB ((a, List.ofFn y), t)).toNat
    refine ⟨fun ⟨w, hw, hwB⟩ => ?_, fun ha => ?_⟩
    · let y := BitString.ofList (p.eval (enc a).length) w
      exact (hL a y ▸ (hB' (a, List.ofFn y)).1 (by rwa [BitString.ofFn_ofList hw])).trans
        (Nat.mul_le_mul_left 3 (Finset.le_sup (f := f) (mem_univ y)))
    · obtain ⟨y, -, hy⟩ := exists_mem_eq_sup univ univ_nonempty f
      rw [hy]
      simpa only [hL a y] using
        (hB' (a, List.ofFn y)).2 fun h => ha ⟨List.ofFn y, List.length_ofFn, h⟩

end Cslib.Complexity
