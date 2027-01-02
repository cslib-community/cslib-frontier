/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.ZMod.Units -- shake: keep

/-!
# Unsalted Preprocessing Forgery Attack and Salted Separation for Aggregate Signatures

Without a public salt (`Salt = Unit`), an offline preprocessing adversary knowing the random oracle
`H : Unit x SaltedAggEntry G1 M -> G0` can encode the key-indexed hash table
`u |-> H ((), (u * g1, m0))` (of type `F* -> G0`) in `S` advice bits whenever `|F* -> G0| <= 2 ^ S`.
Online, given challenge public key `pk = sk * g1`, the unbounded online stage recovers a unit `u`
with `u * g1 = pk` and outputs the valid forgery `[(pk, m0)]` with signature `((), u * table u)`
using zero random-oracle queries (`T = 0`) and zero signing queries, succeeding with exact
probability `1` for every `1 <= maxAgg` (without assuming injectivity of `k |-> k * g1` or
`sigma |-> pair sigma g1`).

In contrast, for the concrete aggregate signature scheme over `ZMod 11` with `M = BitString 4`,
`S = 35`, `q = 1`, `maxAgg = 2`, and `T = 0`, adding `Salt = BitString 16` forces every
`(35, 0)`-`AI-ROM` adversary's forgery probability strictly below `1 / 4`. (This separation relies
on the unbounded online stage `recoverUnitDlog` via `Function.invFun` and `T = 0` over `ZMod 11`;
computational-efficiency security remains open, tracked in #25914.)

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAggregateSig.unsaltedAggForgeAdversary`: zero-RO-query adaptive
  aggregate `EUF-CMA` preprocessing forger against unsalted (`Salt = Unit`) aggregate signatures.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.unsaltedAggKoaForgeAdversary`: zero-RO-query key-only
  (`EUF-KOA`) preprocessing forger against unsalted (`Salt = Unit`) aggregate signatures.

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_unsaltedAggForgeAdversary`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.isQueryBounded_unsaltedAggKoaForgeAdversary`: both
  preprocessing forgers make zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_unsaltedAggForgeAdversary_eq_one`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.succProbability_unsaltedAggKoaForgeAdversary_eq_one`:
  exact probability-`1` forgery without salt whenever `|F* -> G0| <= 2 ^ S` and `1 <= maxAgg`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.salted_vs_unsalted_aggregate_sig_separation`: concrete
  `ZMod 11` separation witness (`= 1` unsalted vs `< 1 / 4` salted at `S = 35`, `q = 1`,
  `maxAgg = 2`, `T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.ProbOracleComp

private noncomputable def recoverUnitDlog (F : Type) {G₁ : Type} [Monoid F] [SMul F G₁]
    (g₁ pk : G₁) : Fˣ :=
  @Function.invFun Fˣ G₁ ⟨1⟩ (fun u : Fˣ => (u : F) • g₁) pk

private theorem recoverUnitDlog_smul {F G₁ : Type} [Monoid F] [SMul F G₁] (g₁ : G₁) (sk : Fˣ) :
    (recoverUnitDlog F g₁ ((sk : F) • g₁) : F) • g₁ = (sk : F) • g₁ :=
  @Function.invFun_eq Fˣ G₁ ⟨1⟩ (fun u : Fˣ => (u : F) • g₁) ((sk : F) • g₁) ⟨sk, rfl⟩

/-- Zero-RO-query adaptive aggregate `EUF-CMA` preprocessing adversary against unsalted
(`Salt = Unit`) aggregate signatures: whenever `|F* -> G0| <= 2 ^ S`, `preprocess H` encodes
`u |-> H ((), (u * g1, m0))` into `S` advice bits, and `online` outputs the valid forgery
`([(c.pk, m0)], ((), u * table u))` using zero RO queries and zero signing queries. -/
public noncomputable def unsaltedAggForgeAdversary {F G₀ G₁ M State : Type}
    [Monoid F] [Fintype Fˣ] [DecidableEq Fˣ] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card (Fˣ → G₀) ≤ 2 ^ S) :
    SaltedAggAdversary G₁ Unit M G₀ State S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS fun u : Fˣ => H ((), ⟨(u : F) • g₁, m0⟩)
  online σ c :=
    open scoped Classical in
    let tbl : Fˣ → G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS) σ
    let u : Fˣ := recoverUnitDlog F g₁ c.pk
    pure (.forge [⟨c.pk, m0⟩] ⟨(), (u : F) • tbl u⟩)

/-- Zero-RO-query key-only (`EUF-KOA`) preprocessing adversary against unsalted (`Salt = Unit`)
aggregate signatures. -/
public noncomputable def unsaltedAggKoaForgeAdversary {F G₀ G₁ M : Type}
    [Monoid F] [Fintype Fˣ] [DecidableEq Fˣ] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card (Fˣ → G₀) ≤ 2 ^ S) :
    SaltedAggKoaAdversary G₁ Unit M G₀ S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS fun u : Fˣ => H ((), ⟨(u : F) • g₁, m0⟩)
  online σ c :=
    open scoped Classical in
    let tbl : Fˣ → G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS) σ
    let u : Fˣ := recoverUnitDlog F g₁ c.pk
    pure ([⟨c.pk, m0⟩], ⟨(), (u : F) • tbl u⟩)

/-- `unsaltedAggForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedAggForgeAdversary {F G₀ G₁ M State : Type}
    [Monoid F] [Fintype Fˣ] [DecidableEq Fˣ] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card (Fˣ → G₀) ≤ 2 ^ S) :
    (unsaltedAggForgeAdversary (State := State) g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedAggKoaForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedAggKoaForgeAdversary {F G₀ G₁ M : Type}
    [Monoid F] [Fintype Fˣ] [DecidableEq Fˣ] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card (Fˣ → G₀) ≤ 2 ^ S) :
    (unsaltedAggKoaForgeAdversary g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Aggregate `EUF-CMA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|F* -> G0| <= 2 ^ S` and `1 <= maxAgg`, `unsaltedAggForgeAdversary` forges with exact probability
`1` using zero online random-oracle queries and zero signing queries. -/
public theorem succProbability_unsaltedAggForgeAdversary_eq_one
    {F G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) {maxAgg : ℕ} (hmax : 1 ≤ maxAgg) (q : ℕ) (m0 : M)
    {S : ℕ} (hS : Fintype.card (Fˣ → G₀) ≤ 2 ^ S) :
    Game.succProbability (saltedAggGame (Salt := Unit) pair g₁ maxAgg q
      (unsaltedAggForgeAdversary (State := State) g₁ m0 hS)) = 1 := by
  have hgame : saltedAggGame (Salt := Unit) pair g₁ maxAgg q
      (unsaltedAggForgeAdversary (State := State) g₁ m0 hS) = PMF.pure true := by
    unfold saltedAggGame airomGame saltedAggExp unsaltedAggForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedAggLoop]
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS)
        (BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS
          fun u : Fˣ => H ((), ⟨(u : F) • g₁, m0⟩)) =
        fun u : Fˣ => H ((), ⟨(u : F) • g₁, m0⟩) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (Fˣ → G₀) hS).injective _
    have hu : (recoverUnitDlog F g₁ ((sk : F) • g₁) : F) • g₁ = (sk : F) • g₁ :=
      recoverUnitDlog_smul g₁ sk
    have hpair : pair ((recoverUnitDlog F g₁ ((sk : F) • g₁) : F) •
        H ((), ⟨(recoverUnitDlog F g₁ ((sk : F) • g₁) : F) • g₁, m0⟩)) g₁ =
        pair (H ((), ⟨(sk : F) • g₁, m0⟩)) ((sk : F) • g₁) := by
      rw [hu, LinearMap.map_smul₂, ← map_smul, hu]
    simp only [pure_bind]
    have hcond : ([⟨(sk : F) • g₁, m0⟩] : List (SaltedAggEntry G₁ M)).length ≤ maxAgg ∧
        ([⟨(sk : F) • g₁, m0⟩] : List (SaltedAggEntry G₁ M)).Nodup ∧
        True ∧
        (saltedAggFindTarget ((sk : F) • g₁) [] [⟨(sk : F) • g₁, m0⟩]).isSome :=
      ⟨by simpa using hmax, List.nodup_singleton _, trivial, by simp [saltedAggFindTarget]⟩
    rw [ite_eq_left hcond]
    simp only [saltedAggQueryList, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hinv, hpair,
      decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted Aggregate `EUF-KOA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|F* -> G0| <= 2 ^ S` and `1 <= maxAgg`, `unsaltedAggKoaForgeAdversary` forges with exact
probability `1` using zero online random-oracle queries. -/
public theorem succProbability_unsaltedAggKoaForgeAdversary_eq_one
    {F G₀ G₁ Gₜ M : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) {maxAgg : ℕ} (hmax : 1 ≤ maxAgg) (m0 : M)
    {S : ℕ} (hS : Fintype.card (Fˣ → G₀) ≤ 2 ^ S) :
    Game.succProbability (saltedAggKoaGame (Salt := Unit) pair g₁ maxAgg
      (unsaltedAggKoaForgeAdversary g₁ m0 hS)) = 1 := by
  have hEq : saltedAggKoaGame (Salt := Unit) pair g₁ maxAgg
      (unsaltedAggKoaForgeAdversary g₁ m0 hS) =
      saltedAggGame (Salt := Unit) pair g₁ maxAgg 0
        (unsaltedAggForgeAdversary (State := Unit) g₁ m0 hS) := by
    unfold saltedAggKoaGame saltedAggGame saltedAggKoaExp saltedAggKoaToCma airomGame
      unsaltedAggKoaForgeAdversary unsaltedAggForgeAdversary
    simp only [pure_bind]
  rw [hEq]
  exact succProbability_unsaltedAggForgeAdversary_eq_one pair g₁ hmax 0 m0 hS

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Aggregate Signature Separation Witness.** For the concrete aggregate
signature scheme over `ZMod 11` with `M = BitString 4`, `S = 35`, `q = 1`, `maxAgg = 2`, and
`T = 0` online random-oracle queries: unsalted (`Salt = Unit`) aggregate signing is forged with
exact probability `1` by `unsaltedAggForgeAdversary`, whereas every `(35, 0)`-`AI-ROM` adversary
against salted aggregate signing with `Salt = BitString 16` has forgery probability strictly below
`1 / 4`. -/
public theorem salted_vs_unsalted_aggregate_sig_separation :
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 11) (ZMod 11)
    (∃ (hS : Fintype.card ((ZMod 11)ˣ → ZMod 11) ≤ 2 ^ 35),
      (unsaltedAggForgeAdversary (M := BitString 4) (State := Unit) (1 : ZMod 11)
        (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedAggGame (F := ZMod 11) (Salt := Unit) pair (1 : ZMod 11) 2 1
        (unsaltedAggForgeAdversary (M := BitString 4) (State := Unit) (1 : ZMod 11)
          (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : SaltedAggAdversary (ZMod 11) (BitString 16) (BitString 4) (ZMod 11) State 35),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedAggGame (F := ZMod 11) pair (1 : ZMod 11) 2 1 A) : ℝ) <
        1 / 4) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro pair
  constructor
  · have hS : Fintype.card ((ZMod 11)ˣ → ZMod 11) ≤ 2 ^ 35 := by
      rw [Fintype.card_fun, ZMod.card 11, ZMod.card_units_eq_totient]
      norm_num [Nat.totient_prime (Fact.out : Nat.Prime 11)]
    exact ⟨hS, isQueryBounded_unsaltedAggForgeAdversary (1 : ZMod 11) (fun _ : Fin 4 => false) hS,
      succProbability_unsaltedAggForgeAdversary_eq_one (F := ZMod 11) pair (1 : ZMod 11) (by decide)
        1 (fun _ : Fin 4 => false) hS⟩
  · intro State A hA
    have hbij : Function.Bijective fun k : ZMod 11 => k • (1 : ZMod 11) := by simp [smul_eq_mul]
    have hinj : Function.Injective fun σ : ZMod 11 => pair σ (1 : ZMod 11) := fun _ _ h => by
      simpa [pair] using h
    have hpsi : ∀ pk : ZMod 11, pair (LinearMap.id (R := ZMod 11) pk) (1 : ZMod 11) =
        pair (1 : ZMod 11) pk :=
      fun pk => by simp [pair]
    have h := airom_saltedAgg_le_two_of_cdh_le (F := ZMod 11) (S := 35) (maxAgg := 2) (q := 1)
      (T := 0) (P := 120) (slack := 5) (eps_cdh := 0) (1 : ZMod 11) hbij LinearMap.id pair
      (1 : ZMod 11) hinj hpsi A hA (by norm_num) (by norm_num) fun O σ => by
        simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hZ : Fintype.card (ZMod 11) = 11 := ZMod.card 11
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hZ, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM.SaltedAggregateSig
