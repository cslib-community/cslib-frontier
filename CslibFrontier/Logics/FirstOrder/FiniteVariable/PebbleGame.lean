/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.GenPebbleGame
import CslibFrontier.Foundations.Order.AntitoneSwap

/-!
# Pebble games

The `k`-pebble game on two `L`-structures `M` and `N` is played with `k` pairs of pebbles. In each
round Spoiler picks a pebble index `i`, places the `M`-pebble or the `N`-pebble of pair `i` on an
element of that structure (lifting it first if it was already placed), and Duplicator places the
other pebble of pair `i` in the other structure. Duplicator wins a play when, after every round,
the placed pairs define a partial isomorphism. Unlike the Ehrenfeucht–Fraïssé game, pebbles are
reused, and the game may continue for any number of rounds, even forever.

This file instantiates the generalized-quantifier pebble game of
`CslibFrontier.Logics.FirstOrder.FiniteVariable.GenPebbleGame` at
`FiniteVariable.ExistentialQuant` (whose one-round step is the back-and-forth total surjective
correspondence `(∀ c, ∃ d, R c d) ∧ (∀ d, ∃ c, R c d)`), obtaining `PebbleWins`,
`IsPebbleBackAndForth`, and `PebbleWinsForever` together with their structural laws, finite-model
saturation, and soundness for `FO^k`. The converse needs finitely many relation symbols and is
proved in `CslibFrontier.Logics.FirstOrder.FiniteVariable.Hintikka`.

## Main definitions

* `Cslib.Logic.FO.PebbleWins`: Duplicator wins the `n`-round `k`-pebble game from a position.
* `Cslib.Logic.FO.IsPebbleBackAndForth`: invariants that Duplicator can maintain forever.
* `Cslib.Logic.FO.PebbleWinsForever`: Duplicator wins the infinite `k`-pebble game.

## Main results

* `Cslib.Logic.FO.PebbleWins.mono`, `Cslib.Logic.FO.PebbleWins.of_subset`,
  `Cslib.Logic.FO.pebbleWins_congr`, `Cslib.Logic.FO.partialIsoOn_comp_equiv_iff`: monotonicity in
  the number of rounds and in the placed pebbles, independence of unplaced pebbles, and pebble
  reindexing.
* `Cslib.Logic.FO.PebbleWins.refl`, `Cslib.Logic.FO.PebbleWins.symm`,
  `Cslib.Logic.FO.PebbleWins.trans`, `FirstOrder.Language.Equiv.pebbleWins`: the
  equivalence-relation laws and invariance under isomorphism.
* `Cslib.Logic.FO.IsPebbleBackAndForth.pebbleWinsForever`: a back-and-forth invariant wins the
  infinite game.
* `Cslib.Logic.FO.PebbleWinsForever.pebbleWins`,
  `Cslib.Logic.FO.pebbleWinsForever_iff_forall_pebbleWins`: the infinite game is won exactly when
  every finite game is, on finite structures.
* `Cslib.Logic.FO.PebbleWins.realize_iff`, `Cslib.Logic.FO.PebbleWinsForever.realize_iff`: the
  easy direction of the pebble-game characterization of `FO^k`.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 11.2, Definition 11.4
  and the remark before Proposition 11.8.
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Definition 6.2.
-/

public section

universe u v w w' w''

open FirstOrder Language Structure

namespace Cslib.Logic.FO

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
  [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}

/-! ### Existential back-and-forth step instance -/

instance : QuantGameStep FiniteVariable.ExistentialQuant M N where
  Step R := (∀ c : M, ∃ d : N, R c d) ∧ (∀ d : N, ∃ c : M, R c d)
  step_mono hR h :=
    ⟨fun c => (h.1 c).imp fun d => hR c d, fun d => (h.2 d).imp fun c => hR c d⟩
  step_of_equiv f h :=
    ⟨fun c => ⟨f c, h c⟩,
      fun d => ⟨f.symm d, by simpa only [Equiv.apply_symm_apply] using h (f.symm d)⟩⟩
  eval_iff_of_step q hstep ih := by
    cases q
    simp only [FiniteVariable.ExistentialQuant.eval_ex]
    exact ⟨fun ⟨c, hc⟩ => let ⟨d, hd⟩ := hstep.1 c; ⟨d, (ih hd).1 hc⟩,
      fun ⟨d, hd⟩ => let ⟨c, hc⟩ := hstep.2 d; ⟨c, (ih hc).2 hd⟩⟩

instance : QuantGameSymm FiniteVariable.ExistentialQuant M N where
  step_symm h := ⟨h.2, h.1⟩

instance : QuantGameTrans FiniteVariable.ExistentialQuant M N P where
  step_trans h₁ h₂ hcomp :=
    ⟨fun c => (h₁.1 c).elim fun d hd => (h₂.1 d).imp fun e he => hcomp c d e hd he,
      fun e => (h₂.2 e).elim fun d hd => (h₁.2 d).imp fun c hc => hcomp c d e hc hd⟩

instance [Finite M] [Finite N] : QuantGameCompact FiniteVariable.ExistentialQuant M N where
  step_iInf_of_antitone hanti h :=
    ⟨fun c => (Finite.forall_exists_iff_exists_forall_of_antitone fun d => hanti c d).1
        fun n => (h n).1 c,
      fun d => (Finite.forall_exists_iff_exists_forall_of_antitone fun c => hanti c d).1
        fun n => (h n).2 d⟩

/-! ### The `k`-pebble game -/

/-- Duplicator wins the `n`-round `k`-pebble game from the position `(S, a, b)`, where `S` is the
set of placed pebble indices and `a`, `b` give their positions in `M` and `N`: the placed pebbles
define a partial isomorphism and, if a round remains, for every pebble index `i` and every
placement of the `M`-pebble (or `N`-pebble) of pair `i`, Duplicator can place the other pebble of
pair `i` so that she wins the remaining rounds.

The values of `a` and `b` outside `S` do not matter (`pebbleWins_congr`). Since positions are
total assignments `Fin k → M` and `Fin k → N`, a position exists only when `k = 0` or both
structures are nonempty: for `k > 0` and empty `M` or `N` the statement is vacuous, and results
about games starting with no pebbles placed (`S = ∅`) say nothing about empty structures. -/
abbrev PebbleWins (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (n : ℕ) (S : Set (Fin k)) (a : Fin k → M) (b : Fin k → N) : Prop :=
  GenPebbleWins FiniteVariable.ExistentialQuant L n S a b

theorem pebbleWins_zero {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    PebbleWins L 0 S a b ↔ PartialIsoOn L S a b :=
  genPebbleWins_zero

theorem pebbleWins_succ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    PebbleWins L (n + 1) S a b ↔ PartialIsoOn L S a b ∧
      (∀ i (c : M), ∃ d : N,
        PebbleWins L n (insert i S) (Function.update a i c) (Function.update b i d)) ∧
      (∀ i (d : N), ∃ c : M,
        PebbleWins L n (insert i S) (Function.update a i c) (Function.update b i d)) :=
  genPebbleWins_succ.trans (and_congr_right fun _ => forall_and)

theorem PebbleWins.partialIsoOn {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWins L n S a b) : PartialIsoOn L S a b :=
  GenPebbleWins.partialIsoOn h

theorem PebbleWins.forth {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWins L (n + 1) S a b) (i : Fin k) (c : M) :
    ∃ d : N, PebbleWins L n (insert i S) (Function.update a i c) (Function.update b i d) :=
  (GenPebbleWins.step h i).1 c

theorem PebbleWins.back {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWins L (n + 1) S a b) (i : Fin k) (d : N) :
    ∃ c : M, PebbleWins L n (insert i S) (Function.update a i c) (Function.update b i d) :=
  (GenPebbleWins.step h i).2 d

/-! ### Basic properties of the game -/

/-- Winning a game implies winning every shorter game. -/
theorem PebbleWins.mono {m n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (hmn : m ≤ n) (h : PebbleWins L n S a b) : PebbleWins L m S a b :=
  GenPebbleWins.mono hmn h

/-- Lifting placed pebbles keeps the position winning. -/
theorem PebbleWins.of_subset {n : ℕ} {S T : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (hST : S ⊆ T) (h : PebbleWins L n T a b) : PebbleWins L n S a b :=
  GenPebbleWins.of_subset hST h

/-- Winning depends only on the positions of the placed pebbles. -/
theorem pebbleWins_congr {n : ℕ} {S : Set (Fin k)} {a a' : Fin k → M} {b b' : Fin k → N}
    (ha : Set.EqOn a a' S) (hb : Set.EqOn b b' S) (h : PebbleWins L n S a b) :
    PebbleWins L n S a' b' :=
  genPebbleWins_congr ha hb h

theorem PebbleWins.refl (n : ℕ) (S : Set (Fin k)) (a : Fin k → M) : PebbleWins L n S a a :=
  GenPebbleWins.refl n S a

theorem PebbleWins.symm {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWins L n S a b) : PebbleWins L n S b a :=
  GenPebbleWins.symm h

theorem PebbleWins.trans {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    {c : Fin k → P} (h₁ : PebbleWins L n S a b) (h₂ : PebbleWins L n S b c) :
    PebbleWins L n S a c :=
  GenPebbleWins.trans h₁ h₂

/-! ### Back-and-forth invariants and the infinite game -/

/-- A back-and-forth invariant for the `k`-pebble game: a set of positions, each a partial
isomorphism on its placed pebbles, such that every move of Spoiler from a position in the set has
an answer leading back into the set. -/
abbrev IsPebbleBackAndForth (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop) : Prop :=
  IsGenPebbleBackAndForth FiniteVariable.ExistentialQuant L I

/-- Every move of Spoiler in `M` has an answer in `N` staying in the invariant. -/
theorem IsPebbleBackAndForth.forth {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop}
    (hI : IsPebbleBackAndForth L I) {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : I S a b) (i : Fin k) (c : M) :
    ∃ d : N, I (insert i S) (Function.update a i c) (Function.update b i d) :=
  (hI.step h i).1 c

/-- Every move of Spoiler in `N` has an answer in `M` staying in the invariant. -/
theorem IsPebbleBackAndForth.back {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop}
    (hI : IsPebbleBackAndForth L I) {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : I S a b) (i : Fin k) (d : N) :
    ∃ c : M, I (insert i S) (Function.update a i c) (Function.update b i d) :=
  (hI.step h i).2 d

/-- Every position of a back-and-forth invariant is won by Duplicator in every finite game. -/
theorem IsPebbleBackAndForth.pebbleWins {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop}
    (hI : IsPebbleBackAndForth L I) {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : I S a b) : PebbleWins L n S a b :=
  IsGenPebbleBackAndForth.genPebbleWins hI h

/-- Duplicator wins the `k`-pebble game that continues forever from the position `(S, a, b)`:
the position belongs to a back-and-forth invariant. As for `PebbleWins`, the statement is vacuous
for `k > 0` when `M` or `N` is empty. -/
abbrev PebbleWinsForever (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (S : Set (Fin k)) (a : Fin k → M) (b : Fin k → N) : Prop :=
  GenPebbleWinsForever FiniteVariable.ExistentialQuant L S a b

/-- Unfolds `PebbleWinsForever` into existence of a `k`-pebble back-and-forth invariant. -/
theorem pebbleWinsForever_iff_exists_isPebbleBackAndForth {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} :
    PebbleWinsForever L S a b ↔
      ∃ I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop,
        IsPebbleBackAndForth L I ∧ I S a b :=
  genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth

/-- Every position of a back-and-forth invariant is won by Duplicator in the infinite game. -/
theorem IsPebbleBackAndForth.pebbleWinsForever
    {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop} (hI : IsPebbleBackAndForth L I)
    {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} (h : I S a b) :
    PebbleWinsForever L S a b :=
  IsGenPebbleBackAndForth.genPebbleWinsForever hI h

/-- Winning the infinite game implies winning every finite game. -/
theorem PebbleWinsForever.pebbleWins {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWinsForever L S a b) (n : ℕ) : PebbleWins L n S a b :=
  GenPebbleWinsForever.genPebbleWins h n

/-- **The infinite pebble game on finite structures.** On finite structures, Duplicator wins the
`k`-pebble game that continues forever exactly when she wins the `n`-round game for every `n`
[Libkin2004] (remark before Proposition 11.8). On infinite structures only the forward
implication holds in general. -/
theorem pebbleWinsForever_iff_forall_pebbleWins [Finite M] [Finite N] {S : Set (Fin k)}
    {a : Fin k → M} {b : Fin k → N} : PebbleWinsForever L S a b ↔ ∀ n, PebbleWins L n S a b :=
  genPebbleWinsForever_iff_forall_genPebbleWins

/-- Duplicator wins the infinite game between a structure and an isomorphic copy, from a position
and its image. -/
theorem _root_.FirstOrder.Language.Equiv.pebbleWinsForever (e : M ≃[L] N) (S : Set (Fin k))
    (a : Fin k → M) : PebbleWinsForever L S a (e ∘ a) :=
  e.genPebbleWinsForever FiniteVariable.ExistentialQuant S a

/-- Duplicator wins every finite game between a structure and an isomorphic copy, from a position
and its image. -/
theorem _root_.FirstOrder.Language.Equiv.pebbleWins (e : M ≃[L] N) (n : ℕ) (S : Set (Fin k))
    (a : Fin k → M) : PebbleWins L n S a (e ∘ a) :=
  e.genPebbleWins FiniteVariable.ExistentialQuant n S a

/-! ### The easy direction of the pebble-game characterization of `FO^k` -/

/-- **Pebble games, easy direction.** If Duplicator wins the `n`-round `k`-pebble game from
`(S, a, b)`, then `a` and `b` satisfy the same `k`-variable formulas of quantifier rank at most `n`
whose free variables are placed pebbles. No finiteness assumption is needed. -/
theorem PebbleWins.realize_iff {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWins L n S a b) {φ : FiniteVariable.Formula L k} (hr : φ.quantifierRank ≤ n)
    (hS : ↑φ.freeVars ⊆ S) : φ.Realize a ↔ φ.Realize b :=
  GenPebbleWins.realize_iff h hr hS

/-- **Infinite pebble games, easy direction.** If Duplicator wins the infinite `k`-pebble game
from `(S, a, b)`, then `a` and `b` satisfy the same `k`-variable formulas whose free variables are
placed pebbles. -/
theorem PebbleWinsForever.realize_iff {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : PebbleWinsForever L S a b) {φ : FiniteVariable.Formula L k} (hS : ↑φ.freeVars ⊆ S) :
    φ.Realize a ↔ φ.Realize b :=
  GenPebbleWinsForever.realize_iff h hS

end Cslib.Logic.FO
