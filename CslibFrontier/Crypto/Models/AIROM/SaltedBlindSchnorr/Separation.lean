/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Attack and Salted Separation for Blind Schnorr

Without a per-key public salt (`Salt = Unit`), a computationally unbounded offline preprocessing
adversary knowing `H` stores the function `pk |-> H ((), (pk, 0, m0))` in `S` advice bits whenever
`|G -> F| <= 2 ^ S`. Online, given `pk = sk * g`, it unconditionally recovers a discrete logarithm
`sk'` with `sk' * g = pk` via `Function.invFun` (`recoverDlog`, using no efficient discrete-log
algorithm) and outputs the valid one-more forgery `[(m0, (0, c * sk'))]` using zero online
random-oracle queries (`T = 0`) and zero blind-signing queries, winning `blindSchnorrGame` with
exact probability `1` (for all `q`, with no non-degeneracy hypothesis on `g`).

In contrast, over `ZMod 5` with `M = BitString 8`, `S = 12`, `q = 1`, `T = 0`, and
`Salt = BitString 12`, every (even computationally unbounded) `(12, 0)`-`AI-ROM` adversary wins
`blindSchnorrGame` with probability strictly below `1 / 2`. Because
`unsaltedBlindSchnorrForgeAdversary` performs unbounded discrete-log recovery, this separation is
purely information-theoretic in `AI-ROM` rather than an efficient preprocessing attack against
unsalted Blind Schnorr.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.unsaltedBlindSchnorrForgeAdversary`: zero-RO-query
  unsalted preprocessing one-more forger (`noncomputable`).

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.isQueryBounded_unsaltedBlindSchnorrForgeAdversary`: makes
  zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.succProbability_unsaltedBlindSchnorrForgeAdversary_eq_one`:
  exact probability-`1` unsalted one-more forgery whenever `|G -> F| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.salted_vs_unsalted_blindSchnorr_separation`: concrete
  `ZMod 5` separation (`= 1` unsalted vs `< 1 / 2` salted at `S = 12, q = 1, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open Cslib.Probability Cslib.ProbOracleComp

private noncomputable def recoverDlog (F : Type) {G : Type} [Zero F] [SMul F G] (g pk : G) : F :=
  @Function.invFun F G ⟨0⟩ (fun k : F => k • g) pk

private theorem recoverDlog_smul {F G : Type} [Zero F] [SMul F G] (g : G) (sk : F) :
    recoverDlog F g (sk • g) • g = sk • g :=
  @Function.invFun_eq F G ⟨0⟩ (fun k : F => k • g) (sk • g) ⟨sk, rfl⟩

/-- Computationally unbounded, zero-RO-query preprocessing forger (`noncomputable`) against unsalted
(`Salt = Unit`) Blind Schnorr: whenever `|G -> F| <= 2 ^ S`, `preprocess H` encodes
`pk |-> H ((), (pk, 0, m0))` into `S` advice bits, and `online` unconditionally recovers a discrete
logarithm `sk'` with `sk' * g = pk` via `Function.invFun` (`recoverDlog`) to output
`[(m0, (0, c * sk'))]` with zero signing and zero random-oracle queries (not an efficient attack).
-/
public noncomputable def unsaltedBlindSchnorrForgeAdversary {F G M State : Type}
    [Mul F] [Zero F] [Zero G] [SMul F G] [Fintype G] [DecidableEq G] [Fintype F] [Nonempty F]
    (g : G) (m₀ : M) {S : ℕ} (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    BlindSchnorrAdversary G Unit M F State S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (G → F) hS fun pk => H ((), (pk, 0, m₀))
  online σ ch :=
    let tbl : G → F := Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS) σ
    pure (.forge [(m₀, ⟨0, tbl ch.pk * recoverDlog F g ch.pk⟩)])

/-- `unsaltedBlindSchnorrForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedBlindSchnorrForgeAdversary {F G M State : Type}
    [Mul F] [Zero F] [Zero G] [SMul F G] [Fintype G] [DecidableEq G] [Fintype F] [Nonempty F]
    (g : G) (m₀ : M) {S : ℕ} (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    (unsaltedBlindSchnorrForgeAdversary (State := State) g m₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Information-Theoretic Unsalted Blind Schnorr Forgery Break.** Without salt (`Salt = Unit`),
whenever `|G -> F| <= 2 ^ S`, the computationally unbounded `noncomputable` preprocessing adversary
`unsaltedBlindSchnorrForgeAdversary` wins `blindSchnorrGame` with exact probability `1` for every
session budget `q`. -/
public theorem succProbability_unsaltedBlindSchnorrForgeAdversary_eq_one
    {F G M State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M]
    (g : G) (q : ℕ) (m₀ : M) {S : ℕ} (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    Game.succProbability (blindSchnorrGame (Salt := Unit) g q
      (unsaltedBlindSchnorrForgeAdversary (State := State) g m₀ hS)) = 1 := by
  have hgame : blindSchnorrGame (Salt := Unit) g q
      (unsaltedBlindSchnorrForgeAdversary (State := State) g m₀ hS) = PMF.pure true := by
    unfold blindSchnorrGame airomGame blindSchnorrExp unsaltedBlindSchnorrForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ =>
      ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
      ?_).trans (PMF.bind_const _ _)
    rw [blindSchnorrLoop]
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS)
        (BitString.fintypeEncodingOfCardLe (G → F) hS fun pk => H ((), (pk, 0, m₀))) =
        fun pk => H ((), (pk, 0, m₀)) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G → F) hS).injective _
    have hver : (H ((), ((sk : F) • g, 0, m₀)) * recoverDlog F g ((sk : F) • g)) • g =
        0 + H ((), ((sk : F) • g, 0, m₀)) • ((sk : F) • g) := by
      rw [mul_smul, recoverDlog_smul, zero_add]
    simp only [pure_bind, List.length_singleton, List.map_cons, List.map_nil,
      List.nodup_singleton, and_self, ↓reduceIte, run_blindSchnorrVerifyAll, hinv,
      Fin.forall_fin_one, Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, hver,
      decide_true, ProbComp.eval_pure]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Information-Theoretic Salted vs. Unsalted Blind Schnorr Separation Witness.** Over `ZMod 5`
with `M = BitString 8`, `S = 12`, `q = 1`, and `T = 0` online random-oracle queries: the
computationally unbounded (`Function.invFun` discrete-log recovery) preprocessing adversary
`unsaltedBlindSchnorrForgeAdversary` breaks unsalted (`Salt = Unit`) Blind Schnorr with exact
probability `1`, whereas every (even unbounded) `(12, 0)`-`AI-ROM` adversary against salted Blind
Schnorr with `Salt = BitString 12` wins with probability strictly below `1 / 2`. -/
public theorem salted_vs_unsalted_blindSchnorr_separation :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∃ (hS : Fintype.card (ZMod 5 → ZMod 5) ≤ 2 ^ 12),
      (unsaltedBlindSchnorrForgeAdversary (F := ZMod 5) (G := ZMod 5) (M := BitString 8)
        (State := Unit) (1 : ZMod 5) (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (blindSchnorrGame (Salt := Unit) (1 : ZMod 5) 1
        (unsaltedBlindSchnorrForgeAdversary (F := ZMod 5) (G := ZMod 5) (M := BitString 8)
          (State := Unit) (1 : ZMod 5) (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : BlindSchnorrAdversary (ZMod 5) (BitString 12) (BitString 8) (ZMod 5) State 12),
      A.IsQueryBounded 0 →
      (Game.succProbability (blindSchnorrGame (1 : ZMod 5) 1 A) : ℝ) < 1 / 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · have hS : Fintype.card (ZMod 5 → ZMod 5) ≤ 2 ^ 12 := by
      simp only [Fintype.card_fun, ZMod.card]
      norm_num
    exact ⟨hS,
      isQueryBounded_unsaltedBlindSchnorrForgeAdversary (1 : ZMod 5) (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedBlindSchnorrForgeAdversary_eq_one (1 : ZMod 5) 1
        (fun _ : Fin 8 => false) hS⟩
  · intro State A hA
    have h := airom_blindSchnorr_zero_ro_le_two (S := 12) (q := 1) (P := 32) (slack := 4)
      (1 : ZMod 5) one_ne_zero A hA (by norm_num) (by norm_num)
    refine lt_of_le_of_lt h ?_
    simp only [BitString, Fintype.card_fun, ZMod.card, Fintype.card_fin, Real.rpow_neg zero_le_two]
    norm_num

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
