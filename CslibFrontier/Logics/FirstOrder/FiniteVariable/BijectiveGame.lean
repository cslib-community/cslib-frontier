/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Counting
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame
import CslibFrontier.Foundations.Order.AntitoneSwap

/-!
# Bijective pebble games

Hella's bijective `k`-pebble game is the game for the counting logic `C^k`. Each round has two
parts: Spoiler picks a pebble index `i`, Duplicator answers with a bijection `f : M ≃ N`, and then
Spoiler places the `M`-pebble of pair `i` on any `c`, which puts the `N`-pebble of pair `i` on
`f c`. Duplicator wins a play when, after every round, the placed pairs define a partial
isomorphism. Because she answers with a bijection, Duplicator commits to one answer for every
point Spoiler may choose and must use every element of `N` exactly once.

Spoiler picks the pebble before Duplicator picks the bijection. This is Hella's order
([Hella1996]), and Duplicator can use the choice. If she had to commit to one bijection for every
pebble, the game would be strictly harder for her and would no longer characterize `C^k`. On the
cycle `C₆` and two disjoint triangles, which agree on `C²`, Spoiler would then win in three rounds:
he puts the two pebbles on vertices at distance two in `C₆`, which a bijection fixed in advance
sends to different triangles, and then moves one of them to their common neighbor.

This file instantiates the generalized-quantifier pebble game of
`CslibFrontier.Logics.FirstOrder.FiniteVariable.GenPebbleGame` at
`FiniteVariable.CountingQuant` (whose one-round step is `∃ f : M ≃ N, ∀ c, R c (f c)`), obtaining
`BijPebbleWins`, `IsBijPebbleBackAndForth`, and `BijPebbleWinsForever` together with their
structural laws, finite-model saturation, monotonicity to `PebbleWins`, and soundness for `C^k`.
The converse, for finite structures, is in
`CslibFrontier.Logics.FirstOrder.FiniteVariable.CountingHintikka`.

## Main definitions

* `Cslib.Logic.FO.BijPebbleWins`: Duplicator wins the `n`-round bijective `k`-pebble game.
* `Cslib.Logic.FO.IsBijPebbleBackAndForth`: invariants that Duplicator can maintain forever.
* `Cslib.Logic.FO.BijPebbleWinsForever`: Duplicator wins the infinite bijective `k`-pebble game.

## Main results

* `Cslib.Logic.FO.BijPebbleWins.mono`, `Cslib.Logic.FO.BijPebbleWins.of_subset`,
  `Cslib.Logic.FO.bijPebbleWins_congr`, `Cslib.Logic.FO.bijPebbleWins_comp_equiv_iff`: monotonicity,
  independence of unplaced pebbles, and pebble reindexing.
* `Cslib.Logic.FO.BijPebbleWins.refl`, `Cslib.Logic.FO.BijPebbleWins.symm`,
  `Cslib.Logic.FO.BijPebbleWins.trans`, `FirstOrder.Language.Equiv.bijPebbleWins`: the
  equivalence-relation laws and invariance under isomorphism.
* `Cslib.Logic.FO.BijPebbleWins.pebbleWins`: the bijective game is harder for Duplicator.
* `Cslib.Logic.FO.bijPebbleWinsForever_iff_forall_bijPebbleWins`: when `M` is finite, the
  infinite game is won exactly when every finite game is.
* `Cslib.Logic.FO.BijPebbleWins.realize_iff`, `Cslib.Logic.FO.BijPebbleWinsForever.realize_iff`:
  the easy direction of the game characterization of `C^k`.

## References

* [L. Hella, *Logical hierarchies in PTIME*][Hella1996] (unverified locator).
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Section 12.4 (unverified locator).
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 4.1, for the equivalent game in which Spoiler and
  Duplicator exchange sets of equal size.
-/

public section

universe u v w w' w''

open FirstOrder Language Structure

namespace Cslib.Logic.FO

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
  [L.Structure M] [L.Structure N] [L.Structure P] {k : ℕ}

/-! ### Bijective step instance -/

instance : QuantGameStep FiniteVariable.CountingQuant M N where
  Step R := ∃ f : M ≃ N, ∀ c, R c (f c)
  step_mono hR := Exists.imp fun f hf c => hR c (f c) (hf c)
  step_of_equiv f h := ⟨f, h⟩
  eval_iff_of_step q := fun ⟨f, hf⟩ ih =>
    FiniteVariable.CountingQuant.eval_iff_of_equiv q f fun c => ih (hf c)

instance : QuantGameSymm FiniteVariable.CountingQuant M N where
  step_symm := fun ⟨f, hf⟩ =>
    ⟨f.symm, fun d => by simpa only [Equiv.apply_symm_apply] using hf (f.symm d)⟩

instance : QuantGameTrans FiniteVariable.CountingQuant M N P where
  step_trans := fun ⟨f, hf⟩ ⟨g, hg⟩ hcomp =>
    ⟨f.trans g, fun c => hcomp c (f c) (g (f c)) (hf c) (hg (f c))⟩

instance [Finite M] : QuantGameCompact FiniteVariable.CountingQuant M N where
  step_iInf_of_antitone {R} hanti h := by
    obtain ⟨f, hf⟩ := (Finite.forall_exists_iff_exists_forall_of_antitone
      (p := fun (f : M ≃ N) n => ∀ c, R n c (f c))
      fun f _ _ hmn hf c => hanti c (f c) hmn (hf c)).1 h
    exact ⟨f, fun c n => hf n c⟩

private theorem step_existential_of_counting {R : M → N → Prop}
    (h : QuantGameStep.Step (Q := FiniteVariable.CountingQuant) R) :
    QuantGameStep.Step (Q := FiniteVariable.ExistentialQuant) R :=
  let ⟨f, hf⟩ := h
  QuantGameStep.step_of_equiv f hf

/-! ### The bijective `k`-pebble game -/

/-- Duplicator wins the `n`-round bijective `k`-pebble game from the position `(S, a, b)`: the
placed pebbles define a partial isomorphism and, if a round remains, for every pebble index `i`
chosen by Spoiler there is a bijection `f : M ≃ N` such that, wherever Spoiler places the
`M`-pebble of pair `i`, say on `c`, the position with the `N`-pebble of pair `i` on `f c` is won
for the remaining rounds.

Spoiler picks the pebble index before Duplicator picks the bijection, which lets the bijection
depend on the index (see the module docstring). As for `PebbleWins`,
positions are total assignments, so the statement is vacuous for `k > 0` when `M` or `N` is
empty. -/
abbrev BijPebbleWins (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (n : ℕ) (S : Set (Fin k)) (a : Fin k → M) (b : Fin k → N) : Prop :=
  GenPebbleWins FiniteVariable.CountingQuant L n S a b

theorem bijPebbleWins_zero {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    BijPebbleWins L 0 S a b ↔ PartialIsoOn L S a b :=
  genPebbleWins_zero

theorem bijPebbleWins_succ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    BijPebbleWins L (n + 1) S a b ↔ PartialIsoOn L S a b ∧
      ∀ i, ∃ f : M ≃ N, ∀ c,
        BijPebbleWins L n (insert i S) (Function.update a i c) (Function.update b i (f c)) :=
  genPebbleWins_succ

theorem BijPebbleWins.partialIsoOn {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L n S a b) : PartialIsoOn L S a b :=
  GenPebbleWins.partialIsoOn h

/-- Duplicator's answer to Spoiler's choice of the pebble index `i`. -/
theorem BijPebbleWins.move {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L (n + 1) S a b) (i : Fin k) :
    ∃ f : M ≃ N, ∀ c,
      BijPebbleWins L n (insert i S) (Function.update a i c) (Function.update b i (f c)) :=
  GenPebbleWins.step h i

/-- If Duplicator wins a bijective game with at least one round, with at least one pebble, the
structures are in bijection. -/
theorem BijPebbleWins.nonempty_equiv {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L (n + 1) S a b) (i : Fin k) : Nonempty (M ≃ N) :=
  let ⟨f, _⟩ := h.move i
  ⟨f⟩

/-! ### Basic properties of the game -/

/-- Winning a game implies winning every shorter game. -/
theorem BijPebbleWins.mono {m n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (hmn : m ≤ n) (h : BijPebbleWins L n S a b) : BijPebbleWins L m S a b :=
  GenPebbleWins.mono hmn h

/-- Lifting placed pebbles keeps the position winning. -/
theorem BijPebbleWins.of_subset {n : ℕ} {S T : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (hST : S ⊆ T) (h : BijPebbleWins L n T a b) : BijPebbleWins L n S a b :=
  GenPebbleWins.of_subset hST h

/-- Winning depends only on the positions of the placed pebbles. -/
theorem bijPebbleWins_congr {n : ℕ} {S : Set (Fin k)} {a a' : Fin k → M} {b b' : Fin k → N}
    (ha : Set.EqOn a a' S) (hb : Set.EqOn b b' S) (h : BijPebbleWins L n S a b) :
    BijPebbleWins L n S a' b' :=
  genPebbleWins_congr ha hb h

/-- Reindexing pebble names along a bijection preserves winning positions of the bijective game. -/
theorem bijPebbleWins_comp_equiv_iff {k' : ℕ} (σ : Fin k' ≃ Fin k)
    {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} :
    BijPebbleWins L n (σ ⁻¹' S) (a ∘ σ) (b ∘ σ) ↔ BijPebbleWins L n S a b :=
  genPebbleWins_comp_equiv_iff σ

theorem BijPebbleWins.refl (n : ℕ) (S : Set (Fin k)) (a : Fin k → M) : BijPebbleWins L n S a a :=
  GenPebbleWins.refl n S a

theorem BijPebbleWins.symm {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L n S a b) : BijPebbleWins L n S b a :=
  GenPebbleWins.symm h

theorem BijPebbleWins.trans {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    {c : Fin k → P} (h₁ : BijPebbleWins L n S a b) (h₂ : BijPebbleWins L n S b c) :
    BijPebbleWins L n S a c :=
  GenPebbleWins.trans h₁ h₂

/-- **The bijective game is harder for Duplicator.** A winning position of the bijective game
wins the ordinary pebble game with the same number of rounds: Duplicator answers a move `c` in `M`
by `f c` and a move `d` in `N` by `f.symm d`. -/
theorem BijPebbleWins.pebbleWins {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L n S a b) : PebbleWins L n S a b :=
  GenPebbleWins.of_step_imp step_existential_of_counting h

/-! ### Back-and-forth invariants and the infinite game -/

/-- A back-and-forth invariant for the bijective `k`-pebble game: a set of positions, each a
partial isomorphism on its placed pebbles, such that for every pebble index some bijection keeps
every move inside the set. -/
abbrev IsBijPebbleBackAndForth (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop) : Prop :=
  IsGenPebbleBackAndForth FiniteVariable.CountingQuant L I

/-- For every pebble index, some bijection keeps every move inside the invariant. -/
theorem IsBijPebbleBackAndForth.move {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop}
    (hI : IsBijPebbleBackAndForth L I) {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : I S a b) (i : Fin k) :
    ∃ f : M ≃ N, ∀ c, I (insert i S) (Function.update a i c) (Function.update b i (f c)) :=
  hI.step h i

/-- Every position of a back-and-forth invariant is won by Duplicator in every finite game. -/
theorem IsBijPebbleBackAndForth.bijPebbleWins
    {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop} (hI : IsBijPebbleBackAndForth L I)
    {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} (h : I S a b) :
    BijPebbleWins L n S a b :=
  IsGenPebbleBackAndForth.genPebbleWins hI h

/-- Duplicator wins the bijective `k`-pebble game that continues forever from `(S, a, b)`: the
position belongs to a back-and-forth invariant. As for `BijPebbleWins`, the statement is vacuous
for `k > 0` when `M` or `N` is empty. -/
abbrev BijPebbleWinsForever (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ}
    (S : Set (Fin k)) (a : Fin k → M) (b : Fin k → N) : Prop :=
  GenPebbleWinsForever FiniteVariable.CountingQuant L S a b

/-- Unfolds `BijPebbleWinsForever` into existence of a bijective `k`-pebble back-and-forth
invariant. -/
theorem bijPebbleWinsForever_iff_exists_isBijPebbleBackAndForth {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} :
    BijPebbleWinsForever L S a b ↔
      ∃ I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop,
        IsBijPebbleBackAndForth L I ∧ I S a b :=
  genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth

/-- Every position of a back-and-forth invariant is won by Duplicator in the infinite game. -/
theorem IsBijPebbleBackAndForth.bijPebbleWinsForever
    {I : Set (Fin k) → (Fin k → M) → (Fin k → N) → Prop} (hI : IsBijPebbleBackAndForth L I)
    {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N} (h : I S a b) :
    BijPebbleWinsForever L S a b :=
  IsGenPebbleBackAndForth.genPebbleWinsForever hI h

/-- Winning the infinite game implies winning every finite game. -/
theorem BijPebbleWinsForever.bijPebbleWins {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWinsForever L S a b) (n : ℕ) : BijPebbleWins L n S a b :=
  GenPebbleWinsForever.genPebbleWins h n

/-- Winning the infinite bijective game implies winning the infinite pebble game. -/
theorem BijPebbleWinsForever.pebbleWinsForever {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} (h : BijPebbleWinsForever L S a b) : PebbleWinsForever L S a b :=
  GenPebbleWinsForever.of_step_imp h step_existential_of_counting

/-- **The infinite bijective game on finite structures.** When `M` is finite, Duplicator wins the
bijective `k`-pebble game that continues forever exactly when she wins the `n`-round game for every
`n`. Finiteness of `N` is not needed: there are only finitely many bijections `M ≃ N` either way. -/
theorem bijPebbleWinsForever_iff_forall_bijPebbleWins [Finite M] {S : Set (Fin k)}
    {a : Fin k → M} {b : Fin k → N} :
    BijPebbleWinsForever L S a b ↔ ∀ n, BijPebbleWins L n S a b :=
  genPebbleWinsForever_iff_forall_genPebbleWins

/-- Duplicator wins the infinite bijective game between a structure and an isomorphic copy, from a
position and its image. -/
theorem _root_.FirstOrder.Language.Equiv.bijPebbleWinsForever (e : M ≃[L] N) (S : Set (Fin k))
    (a : Fin k → M) : BijPebbleWinsForever L S a (e ∘ a) :=
  e.genPebbleWinsForever FiniteVariable.CountingQuant S a

/-- Duplicator wins every finite bijective game between a structure and an isomorphic copy, from a
position and its image. -/
theorem _root_.FirstOrder.Language.Equiv.bijPebbleWins (e : M ≃[L] N) (n : ℕ) (S : Set (Fin k))
    (a : Fin k → M) : BijPebbleWins L n S a (e ∘ a) :=
  e.genPebbleWins FiniteVariable.CountingQuant n S a

/-! ### The easy direction of the game characterization of `C^k` -/

/-- **Bijective pebble games, easy direction.** If Duplicator wins the `n`-round bijective
`k`-pebble game from `(S, a, b)`, then `a` and `b` satisfy the same `k`-variable counting formulas
of quantifier rank at most `n` whose free variables are placed pebbles. No finiteness assumption
is needed: the bijection of each round carries the witnesses of a counting quantifier in `M` onto
those in `N`. -/
theorem BijPebbleWins.realize_iff {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L n S a b) {φ : FiniteVariable.CountingFormula L k}
    (hr : φ.quantifierRank ≤ n) (hS : ↑φ.freeVars ⊆ S) : φ.Realize a ↔ φ.Realize b :=
  GenPebbleWins.realize_iff h hr hS

/-- **Infinite bijective pebble games, easy direction.** If Duplicator wins the infinite bijective
`k`-pebble game from `(S, a, b)`, then `a` and `b` satisfy the same `k`-variable counting formulas
whose free variables are placed pebbles. -/
theorem BijPebbleWinsForever.realize_iff {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWinsForever L S a b) {φ : FiniteVariable.CountingFormula L k}
    (hS : ↑φ.freeVars ⊆ S) : φ.Realize a ↔ φ.Realize b :=
  GenPebbleWinsForever.realize_iff h hS

end Cslib.Logic.FO
