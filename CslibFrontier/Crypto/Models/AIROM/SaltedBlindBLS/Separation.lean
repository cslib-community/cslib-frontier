/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Attack, Salted Separation, and Winning Witnesses for Blind BLS

Without a per-key public salt (`Salt = Unit`), a computationally unbounded offline preprocessing
adversary knowing `H` stores `H ((), m0) : G0` in `S` advice bits whenever `|G0| <= 2 ^ S`.
Online, given `pk1 = sk * g1`, it unconditionally recovers a discrete logarithm `sk'` with
`sk' * g1 = pk1` via `Function.invFun` (`recoverDlog`, using no efficient discrete-log algorithm)
and outputs the valid one-more forgery `[(m0, sk' * H ((), m0))]` using zero online random-oracle
queries (`T = 0`) and zero blind-signing queries, winning `blindBlsGame` with exact probability `1`
(for all `q`, without assuming injectivity of `k |-> k * g1` or `sigma |-> pair sigma g1`).

In contrast, over `ZMod 17` with `M = BitString 8`, `S = 5`, `q = 1`, `T = 0`, and
`Salt = BitString 12`, every (even computationally unbounded) `(5, 0)`-`AI-ROM` adversary wins
`blindBlsGame` with probability strictly below `1 / 4`. Because `unsaltedBlindBlsForgeAdversary`
performs unbounded discrete-log recovery, this separation is purely information-theoretic in
`AI-ROM` rather than an efficient preprocessing attack against unsalted Blind BLS.

Also includes closed positive winning witnesses for `blindBlsOmCdhGame` and `blindBlsCdhGame`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindBLS.unsaltedBlindBlsForgeAdversary`: zero-RO-query unsalted
  preprocessing one-more forger.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindBLS.isQueryBounded_unsaltedBlindBlsForgeAdversary`: makes zero
  online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.succProbability_unsaltedBlindBlsForgeAdversary_eq_one`:
  exact probability-`1` unsalted one-more forgery whenever `|G0| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.salted_vs_unsalted_blindBls_separation`: concrete `ZMod 17`
  separation (`= 1` unsalted vs `< 1 / 4` salted at `S = 5, q = 1, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS

open Cslib.Probability Cslib.ProbOracleComp

private noncomputable def recoverDlog (F : Type) {G₁ : Type} [Zero F] [SMul F G₁] (g₁ pk : G₁) :
    F :=
  @Function.invFun F G₁ ⟨0⟩ (fun k : F => k • g₁) pk

private theorem recoverDlog_smul {F G₁ : Type} [Zero F] [SMul F G₁] (g₁ : G₁) (sk : F) :
    recoverDlog F g₁ (sk • g₁) • g₁ = sk • g₁ :=
  @Function.invFun_eq F G₁ ⟨0⟩ (fun k : F => k • g₁) (sk • g₁) ⟨sk, rfl⟩

/-- Computationally unbounded, zero-RO-query preprocessing forger (`noncomputable`) against unsalted
(`Salt = Unit`) Blind BLS: whenever `|G0| <= 2 ^ S`, `preprocess H` encodes `H ((), m0)` into `S`
advice bits, and `online` unconditionally recovers a discrete logarithm `sk'` with `sk' * g1 = pk1`
via `Function.invFun` (`recoverDlog`) to output `[(m0, sk' * H ((), m0))]` with zero blind-signing
and zero random-oracle queries (not an efficient attack). -/
public noncomputable def unsaltedBlindBlsForgeAdversary {F G₀ G₁ M State : Type}
    [Zero F] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    BlindBlsAdversary G₀ G₁ Unit M State S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), m0))
  online σ c :=
    let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
    pure (.forge [(m0, recoverDlog F g₁ c.pk₁ • h0)])

/-- `unsaltedBlindBlsForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedBlindBlsForgeAdversary {F G₀ G₁ M State : Type}
    [Zero F] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedBlindBlsForgeAdversary (F := F) (State := State) g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Information-Theoretic Unsalted Blind BLS Forgery Break.** Without salt (`Salt = Unit`),
whenever `|G0| <= 2 ^ S`, the computationally unbounded `noncomputable` preprocessing adversary
`unsaltedBlindBlsForgeAdversary` (using `Function.invFun` discrete-log recovery) wins
`blindBlsGame` with exact probability `1` for every blind-signing query budget `q`. -/
public theorem succProbability_unsaltedBlindBlsForgeAdversary_eq_one
    {F G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (q : ℕ) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    Game.succProbability (blindBlsGame (Salt := Unit) pair g₀ g₁ q
      (unsaltedBlindBlsForgeAdversary (F := F) (State := State) g₁ m0 hS)) = 1 := by
  have hgame : blindBlsGame (Salt := Unit) pair g₀ g₁ q
      (unsaltedBlindBlsForgeAdversary (F := F) (State := State) g₁ m0 hS) = PMF.pure true := by
    unfold blindBlsGame airomGame blindBlsExp unsaltedBlindBlsForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ =>
      ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
      ?_).trans (PMF.bind_const _ _)
    rw [blindBlsLoop]
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
        (BitString.fintypeEncodingOfCardLe G₀ hS (H ((), m0))) = H ((), m0) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
    have hpair : pair (recoverDlog F g₁ ((sk : F) • g₁) • H ((), m0)) g₁ =
        pair (H ((), m0)) ((sk : F) • g₁) := by
      rw [LinearMap.map_smul₂, ← map_smul, recoverDlog_smul]
    simp only [run_bind, run_pure, pure_bind, List.length_singleton, List.map_cons, List.map_nil,
      List.nodup_singleton, and_self, ↓reduceIte, blindBlsVerifyAll, run_query, hinv, hpair,
      ProbComp.eval_pure]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Information-Theoretic Salted vs. Unsalted Blind BLS Separation Witness.** Over `ZMod 17`
with `M = BitString 8`, `S = 5`, `q = 1` blind-signing query, and `T = 0` online random-oracle
queries: the computationally unbounded (`Function.invFun` discrete-log recovery) preprocessing
adversary `unsaltedBlindBlsForgeAdversary` breaks unsalted (`Salt = Unit`) Blind BLS with exact
probability `1`, whereas every (even unbounded) `(5, 0)`-`AI-ROM` adversary against salted Blind BLS
with `Salt = BitString 12` wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_blindBls_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      (unsaltedBlindBlsForgeAdversary (F := ZMod 17) (G₀ := ZMod 17) (M := BitString 8)
        (State := Unit) (1 : ZMod 17) (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (blindBlsGame (Salt := Unit) pair (1 : ZMod 17) (1 : ZMod 17) 1
        (unsaltedBlindBlsForgeAdversary (F := ZMod 17) (G₀ := ZMod 17) (M := BitString 8)
          (State := Unit) (1 : ZMod 17) (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : BlindBlsAdversary (ZMod 17) (ZMod 17) (BitString 12) (BitString 8) State 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (blindBlsGame pair (1 : ZMod 17) (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro pair
  constructor
  · have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by
      rw [ZMod.card 17]
      norm_num
    exact ⟨hS,
      isQueryBounded_unsaltedBlindBlsForgeAdversary (1 : ZMod 17) (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedBlindBlsForgeAdversary_eq_one pair (1 : ZMod 17) (1 : ZMod 17) 1
        (fun _ : Fin 8 => false) hS⟩
  · intro State A hA
    have hinj : Function.Injective fun σ : ZMod 17 => pair σ (1 : ZMod 17) := fun x y h => by
      simpa [pair] using h
    have h := airom_blindBls_zero_ro_le_two (S := 5) (q := 1) (P := 18) (slack := 4)
      pair (1 : ZMod 17) (1 : ZMod 17) hinj A hA (by norm_num) (by norm_num)
    refine lt_of_le_of_lt h ?_
    simp only [BitString, Fintype.card_fun, ZMod.card, Fintype.card_fin, Real.rpow_neg zero_le_two]
    norm_num

/-! ### Closed Winning Witnesses for Target Games -/

/-- Closed positive winning witness for `blindBlsOmCdhGame` on `ZMod 257`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BitString 8 × Unit) (ZMod 257) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    (0 : ℝ) < (Game.succProbability (blindBlsOmCdhGame (State := Unit) (ZMod 257)
      (1 : ZMod 257) (1 : ZMod 257) 1 O fun _ => pure (.forge [((), 0)])) : ℝ) := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O
  rw [succProbability_blindBlsOmCdhGame_const (ZMod 257), ZMod.card 257]
  norm_num

/-- Closed positive winning witness for `blindBlsCdhGame` on `ZMod 257`. -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BitString 8 × Unit) (ZMod 257) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    (0 : ℝ) < (Game.succProbability (blindBlsCdhGame (State := Unit) (ZMod 257)
      (1 : ZMod 257) (1 : ZMod 257) 1 O fun _ => pure (.forge [((), 0)])) : ℝ) := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O
  rw [succProbability_blindBlsCdhGame_const (ZMod 257) Nat.one_pos, ZMod.card 257]
  norm_num

end Cslib.Crypto.AIROM.SaltedBlindBLS
