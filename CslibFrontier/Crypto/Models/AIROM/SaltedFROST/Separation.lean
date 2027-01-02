/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Forgery Attack and Salted Separation for FROST

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` on `Unit x FrostROInput Party G M` can store the challenge lookup table
`fun pk => H ((), .sig pk 0 m0)` in `S` advice bits whenever `|G -> F| <= 2 ^ S`. Online, given the
Feldman commitment vector `C` (with `pk = C 0 = sk * g`), the unbounded online adversary recovers
some `sk'` with `sk' * g = pk`, reads `c = H ((), .sig pk 0 m0)` from its advice string, and outputs
the valid forgery `(m0, ((), 0, c * sk'))` using zero online random-oracle queries (`T = 0`) and
zero signing queries, succeeding with exact probability `1`.

In contrast, for the concrete 2-out-of-3 (degree `t = 1`, quorum size `2`, `k = 3` parties,
`I = {0}`) salted FROST scheme over `ZMod 17` with `Salt = BitString 80`, `M = Unit`, `S = 70`,
`q = 1`, and `T = 0`, every `(70, 0)`-`AI-ROM` adversary achieves forgery probability strictly
below `1 / 4`, by the unconditional zero-query bound `bfrom_frost_zero_le` and the search
presampling theorem `airom_to_bfrom_search_two_of_le` (no DLog assumption is involved).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.unsaltedFrostForgeAdversary`: zero-RO-query adaptive `EUF-CMA`
  preprocessing forger against unsalted (`Salt = Unit`) FROST.
* `Cslib.Crypto.AIROM.SaltedFROST.unsaltedFrostKoaForgeAdversary`: zero-RO-query key-only
  (`EUF-KOA`) preprocessing forger against unsalted (`Salt = Unit`) FROST.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_unsaltedFrostForgeAdversary`,
  `isQueryBounded_unsaltedFrostKoaForgeAdversary`: zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedFROST.succProbability_unsaltedFrostForgeAdversary_eq_one`,
  `succProbability_unsaltedFrostKoaForgeAdversary_eq_one`: exact probability-`1` forgery without
  salt whenever `|G -> F| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedFROST.salted_vs_unsalted_frost_separation`: concrete 2-out-of-3
  `ZMod 17` separation witness (`= 1` unsalted vs `< 1 / 4` salted at `S = 70, q = 1, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

private noncomputable def recoverDlog (F : Type) {G : Type} [Zero F] [SMul F G] (g pk : G) : F :=
  @Function.invFun F G ⟨0⟩ (fun k : F => k • g) pk

private theorem recoverDlog_smul {F G : Type} [Zero F] [SMul F G] (g : G) (sk : F) :
    recoverDlog F g (sk • g) • g = sk • g :=
  @Function.invFun_eq F G ⟨0⟩ (fun k : F => k • g) (sk • g) ⟨sk, rfl⟩

/-- Zero-RO-query adaptive `EUF-CMA` preprocessing adversary against unsalted (`Salt = Unit`) FROST:
whenever `|G -> F| <= 2 ^ S`, stores `fun pk => H ((), .sig pk 0 m0)` in `S` advice bits and outputs
a valid forgery `(m0, ((), 0, c * sk'))` with zero online RO queries and zero signing queries. -/
public noncomputable def unsaltedFrostForgeAdversary {F Party G M State : Type}
    [Field F] [Fintype F] [Fintype Party] [AddCommGroup G] [Module F G] [Fintype G]
    [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    SaltedFrostAdversary F Party G Unit M State params I S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (G → F) hS (fun pk => H ((), .sig pk 0 m0))
  online σ ch :=
    open scoped Classical in
    let tbl : G → F := Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS) σ
    let pk := ch.commit 0
    pure (.forge m0 ⟨(), 0, tbl pk * recoverDlog F g pk⟩)

/-- Zero-RO-query key-only (`EUF-KOA`) preprocessing adversary against unsalted (`Salt = Unit`)
FROST. -/
public noncomputable def unsaltedFrostKoaForgeAdversary {F Party G M : Type}
    [Field F] [Fintype F] [Fintype Party] [AddCommGroup G] [Module F G] [Fintype G]
    [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    SaltedFrostKoaAdversary F Party G Unit M params I S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (G → F) hS (fun pk => H ((), .sig pk 0 m0))
  online σ ch :=
    open scoped Classical in
    let tbl : G → F := Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS) σ
    let pk := ch.commit 0
    pure (m0, ⟨(), 0, tbl pk * recoverDlog F g pk⟩)

/-- `unsaltedFrostForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedFrostForgeAdversary {F Party G M State : Type}
    [Field F] [Fintype F] [Fintype Party] [AddCommGroup G] [Module F G] [Fintype G]
    [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    (unsaltedFrostForgeAdversary (State := State) params I g m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedFrostKoaForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedFrostKoaForgeAdversary {F Party G M : Type}
    [Field F] [Fintype F] [Fintype Party] [AddCommGroup G] [Module F G] [Fintype G]
    [DecidableEq G]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    (unsaltedFrostKoaForgeAdversary params I g m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted FROST `EUF-CMA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G -> F| <= 2 ^ S`, `unsaltedFrostForgeAdversary` forges with exact probability `1` using zero
online random-oracle queries and zero signing queries. -/
public theorem succProbability_unsaltedFrostForgeAdversary_eq_one
    {F Party G M State : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    Game.succProbability (frostGame (Salt := Unit) params I g q
      (unsaltedFrostForgeAdversary (State := State) params I g m0 hS)) = 1 := by
  have hgame : frostGame (Salt := Unit) params I g q
      (unsaltedFrostForgeAdversary (State := State) params I g m0 hS) = PMF.pure true := by
    unfold frostGame airomGame frostExp unsaltedFrostForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    rw [frostLoop]
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS)
        (BitString.fintypeEncodingOfCardLe (G → F) hS (fun pk => H ((), .sig pk 0 m0))) =
        fun pk => H ((), .sig pk 0 m0) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G → F) hS).injective _
    simp only [run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure,
      Shamir.Feldman.commit_zero, hinv, mul_smul, recoverDlog_smul, zero_add]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted FROST `EUF-KOA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G -> F| <= 2 ^ S`, `unsaltedFrostKoaForgeAdversary` forges with exact probability `1` using zero
online random-oracle queries. -/
public theorem succProbability_unsaltedFrostKoaForgeAdversary_eq_one
    {F Party G M : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    Game.succProbability (frostKoaGame (Salt := Unit) params I g
      (unsaltedFrostKoaForgeAdversary params I g m0 hS)) = 1 := by
  have hgame : frostKoaGame (Salt := Unit) params I g
      (unsaltedFrostKoaForgeAdversary params I g m0 hS) = PMF.pure true := by
    unfold frostKoaGame airomGame frostKoaExp unsaltedFrostKoaForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS)
        (BitString.fintypeEncodingOfCardLe (G → F) hS (fun pk => H ((), .sig pk 0 m0))) =
        fun pk => H ((), .sig pk 0 m0) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G → F) hS).injective _
    simp only [Shamir.Feldman.commit_zero, hinv, mul_smul, recoverDlog_smul, zero_add]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted FROST Separation Witness.** For the concrete 2-out-of-3 (degree `t = 1`,
quorum size `2`, `k = 3` parties, corrupt coalition `I = {0}`) FROST scheme over `ZMod 17` with
`M = Unit`, `S = 70`, `q = 1`, and `T = 0` online random-oracle queries: unsalted (`Salt = Unit`)
FROST is forged with exact probability `1` by `unsaltedFrostForgeAdversary`, whereas every
`(70, 0)`-`AI-ROM` adversary against salted FROST with `Salt = BitString 80` has forgery
probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_frost_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    (∃ (A : SaltedFrostAdversary (ZMod 17) (Fin 3) (ZMod 17) Unit Unit Unit params I 70),
      A.IsQueryBounded 0 ∧
      Game.succProbability (frostGame params I (1 : ZMod 17) 1 A) = 1) ∧
    (∀ (A : SaltedFrostAdversary (ZMod 17) (Fin 3) (ZMod 17) (BitString 80) Unit Unit params I 70),
      A.IsQueryBounded 0 →
      (Game.succProbability (frostGame params I (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro params I
  have hS : Fintype.card (ZMod 17 → ZMod 17) ≤ 2 ^ 70 := by
    rw [Fintype.card_fun, ZMod.card]
    norm_num
  refine ⟨⟨unsaltedFrostForgeAdversary params I (1 : ZMod 17) () hS,
    isQueryBounded_unsaltedFrostForgeAdversary params I (1 : ZMod 17) () hS,
    succProbability_unsaltedFrostForgeAdversary_eq_one params I (1 : ZMod 17) 1 () hS⟩,
    fun A hA => ?_⟩
  have h := airom_to_bfrom_search_two_of_le (P := 370) (slack := 4)
    (frostExp params I (1 : ZMod 17) 1) (fun _ hB => isQueryBounded_frostExp params I _ hB) A hA
    (by norm_num) (by norm_num [Fintype.card_fin]) fun O σ =>
      bfrom_frost_zero_le params I (one_ne_zero : (1 : ZMod 17) ≠ 0) O (hA.online_bounded σ)
  have hSalt : Fintype.card (BitString 80) = 2 ^ 80 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, ZMod.card, h2pow] at h
  norm_num at h
  exact h.trans_lt (by norm_num)

end Cslib.Crypto.AIROM.SaltedFROST
