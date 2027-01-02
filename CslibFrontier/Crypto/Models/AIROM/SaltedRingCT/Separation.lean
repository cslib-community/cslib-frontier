/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Anon
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonSimCore
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unsalted Preprocessing Break, Salted Separation, and Non-Vacuity Witnesses for Salted RingCT

Without a public salt (`Salt = Unit`), an offline preprocessing adversary storing the two group
elements `(H_p((), g), H_c((), tx0, hp, 0, 0, 0))` in `S` advice bits (whenever `|G| * |G| <= 2^S`)
breaks `ringCTBalanceGame` with exact probability `1` using zero online random-oracle queries,
even though `ringCTBalanceSideCond` enforces nonzero ring public keys (`pk = g != 0`) and strict
value inflation (`1 != 0 + 0`).

With `Salt = BitString 16`, `G = ZMod 17`, `n = 1`, `k = 1`, `S = 10`, and `T = 0`, every
`(10, 0)`-`AI-ROM` adversary wins `ringCTBalanceGame` with probability strictly below `1 / 4`.

Also provides closed winning/distinguishing witnesses for every public security game
(`ringCTBalanceExp`, `ringCTBalanceGame`, `ringCTSpendExp`, `ringCTSpendGame`,
`ringCTBalanceDlogGame`, `ringCTSpendDlogGame`, `ringCTAnonExp`, `ringCTAnonGame`,
`ringCTDDHGame`).
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Unsalted Preprocessing Balance-Inflation Attack -/

private noncomputable def recoverDlogZ {q : ℕ} {G : Type} [SMul (ZMod q) G]
    (g target : G) : ZMod q :=
  @Function.invFun (ZMod q) G ⟨0⟩ (fun x : ZMod q => x • g) target

private theorem recoverDlogZ_smul {q : ℕ} {G : Type} [SMul (ZMod q) G]
    (g : G) (x : ZMod q) : recoverDlogZ (q := q) g (x • g) • g = x • g :=
  @Function.invFun_eq (ZMod q) G ⟨0⟩ (fun y : ZMod q => y • g) (x • g) ⟨x, rfl⟩

/-- Fixed unbalanced single-input transaction with nonzero public key `g`, input commitment `g`
(opening `(1, 0)`), and zero output commitments and fee (opening `(0, 0)`). -/
private def inflTx {q : ℕ} {G M : Type} [Zero G] (g : G) (m0 : M) : RingCTTx G M q 1 1 :=
  ⟨fun _ => ⟨g, g⟩, fun _ => 0, 0, m0⟩

/-- Zero-RO-query preprocessing adversary breaking unsalted (`Salt = Unit`) `ringCTBalanceGame`
whenever `|G * G| <= 2 ^ S`, storing `H((), .inl g)` and `H((), .inr <tx0, hp, 0, 0, 0>)`. -/
public noncomputable def unsaltedBalanceForgeAdversary {q : ℕ} {G M : Type}
    [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Nonempty G]
    (g : G) (e : G ≃ ZMod q) (m0 : M) {S : ℕ} (hS : Fintype.card (G × G) ≤ 2 ^ S) :
    RingCTBalanceAdversary Unit G M q 1 1 S where
  preprocess H :=
    let hp : G := H ((), .inl g)
    let raw : G := H ((), .inr ⟨inflTx g m0, hp, 0, 0, 0⟩)
    BitString.fintypeEncodingOfCardLe (G × G) hS (hp, raw)
  online σ c :=
    open scoped Classical in
    let pair : G × G := Function.invFun (BitString.fintypeEncodingOfCardLe (G × G) hS) σ
    let c0 : ZMod q := e pair.2
    let α' : ZMod q := recoverDlogZ g c.2
    let sig : RingCTSig Unit G q 1 :=
      ⟨(), pair.1, c0, fun _ => -c0, fun _ => -c0 * α'⁻¹⟩
    pure ⟨inflTx g m0, sig, fun _ => (1, 0), fun _ => (0, 0)⟩

/-- `unsaltedBalanceForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedBalanceForgeAdversary {q : ℕ} {G M : Type}
    [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Nonempty G]
    (g : G) (e : G ≃ ZMod q) (m0 : M) {S : ℕ} (hS : Fintype.card (G × G) ≤ 2 ^ S) :
    (unsaltedBalanceForgeAdversary g e m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted Balance-Inflation Break.** Without salt (`Salt = Unit`), whenever `g != 0` and
`|G * G| <= 2 ^ S`, `unsaltedBalanceForgeAdversary` wins `ringCTBalanceGame` with exact
probability `1` using zero online random-oracle queries. -/
public theorem succProbability_unsaltedBalanceForgeAdversary_eq_one {q : ℕ} {G M : Type}
    [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [Nonempty G]
    [DecidableEq G] [Fintype M] [DecidableEq M]
    {g : G} (hg : g ≠ 0) (e : G ≃ ZMod q) (m0 : M) {S : ℕ}
    (hS : Fintype.card (G × G) ≤ 2 ^ S) :
    Game.succProbability
      (ringCTBalanceGame (Salt := Unit) (n := 1) (k := 1) g e
        (unsaltedBalanceForgeAdversary g e m0 hS)) = 1 := by
  have hgame : ringCTBalanceGame (Salt := Unit) (n := 1) (k := 1) g e
      (unsaltedBalanceForgeAdversary g e m0 hS) = PMF.pure true := by
    unfold ringCTBalanceGame airomGame ringCTBalanceExp unsaltedBalanceForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨⟩ := u
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (G × G) hS).injective
      (H ((), .inl g), H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩))
    have hα' : recoverDlogZ g ((α : ZMod q) • g) = (α : ZMod q) :=
      smul_injective_of_ne_zero hg (recoverDlogZ_smul g (α : ZMod q))
    have hside : ringCTBalanceSideCond g ((α : ZMod q) • g)
        ⟨inflTx g m0,
          ⟨(), H ((), .inl g), e (H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩)),
            fun _ => -e (H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩)),
            fun _ => -e (H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩)) * (α : ZMod q)⁻¹⟩,
          fun _ => (1, 0), fun _ => (0, 0)⟩ = true := by
      simp [ringCTBalanceSideCond, inflTx, pedersenCommit, hg]
    have hstep : mlsagVerify g ((α : ZMod q) • g) (hashToPoint H) (hashToChal e H) ()
        (inflTx g m0)
        ⟨(), H ((), .inl g), e (H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩)),
          fun _ => -e (H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩)),
          fun _ => -e (H ((), .inr ⟨inflTx g m0, H ((), .inl g), 0, 0, 0⟩)) * (α : ZMod q)⁻¹⟩ =
        true := by
      simp only [mlsagVerify, mlsagWalk, mlsagStep, inflTx, totalOutComm, Fin.sum_univ_one,
        hashToPoint, hashToChal, zero_smul, add_zero, sub_zero, neg_smul, neg_add_cancel,
        ← mul_smul, mul_assoc, inv_mul_cancel₀ α.ne_zero, mul_one,
        decide_eq_true_eq, true_and]
    simp only [hinv, hα', hside, ↓reduceIte, run_mlsagVerifyProg, ProbComp.eval_pure, hstep]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete `ZMod 17` Salted-vs-Unsalted Separation -/

private theorem prime_17 : Nat.Prime 17 := by decide

/-- **Salted vs. Unsalted RingCT Balance Separation.** On `G = ZMod 17` with `g = 1`, `n = 1`,
`k = 1`, `M = Unit`, `S = 10` advice bits, and `T = 0` online random-oracle queries:
unsalted (`Salt = Unit`) balance-inflation unforgeability is broken with probability `1` by
`unsaltedBalanceForgeAdversary`, whereas every `(10, 0)`-`AI-ROM` adversary against salted RingCT
with `Salt = BitString 16` wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_ringCT_separation :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    (∃ hS : Fintype.card (ZMod 17 × ZMod 17) ≤ 2 ^ 10,
      (unsaltedBalanceForgeAdversary (q := 17) (M := Unit) (1 : ZMod 17) (Equiv.refl _) ()
        hS).IsQueryBounded 0 ∧
      Game.succProbability (ringCTBalanceGame (Salt := Unit) (n := 1) (k := 1)
        (1 : ZMod 17) (Equiv.refl _)
        (unsaltedBalanceForgeAdversary (q := 17) (M := Unit) (1 : ZMod 17) (Equiv.refl _) ()
          hS)) = 1) ∧
    (∀ A : RingCTBalanceAdversary (BitString 16) (ZMod 17) Unit 17 1 1 10,
      A.IsQueryBounded 0 →
      (Game.succProbability (ringCTBalanceGame (1 : ZMod 17) (Equiv.refl _) A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  constructor
  · have hS : Fintype.card (ZMod 17 × ZMod 17) ≤ 2 ^ 10 := by
      simp [Fintype.card_prod, ZMod.card]
    exact ⟨hS, isQueryBounded_unsaltedBalanceForgeAdversary _ _ _ hS,
      succProbability_unsaltedBalanceForgeAdversary_eq_one one_ne_zero _ _ hS⟩
  · intro A hA
    have h := airom_ringCTBalance_le_two_of_dlog_le (q := 17) (n := 1) (k := 1)
      (S := 10) (T := 0) (P := 28) (slack := 4) (eps_dlog := 0)
      (1 : ZMod 17) one_ne_zero (Equiv.refl _) A hA (by norm_num) (by norm_num)
      fun O σ => by simp
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have h2 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2] at h
    norm_num at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Closed Winning/Distinguishing Witnesses for Every Security Game -/

private theorem succProb_pos_of_true_mem_support {g : Game} (h : true ∈ g.support) :
    0 < (Game.succProbability g : ℝ) := by
  rw [Game.coe_succProbability]
  exact ENNReal.toReal_pos ((PMF.mem_support_iff g true).mp h) (PMF.apply_ne_top g true)

private theorem mem_support_unif {α : Type} [Fintype α] [Nonempty α] (x : α) :
    x ∈ (PMF.uniformOfFintype α).support := by
  rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem recoverDlogZ_one_17 (x : ZMod 17) :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    recoverDlogZ (1 : ZMod 17) x = x := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  simpa only [smul_eq_mul, mul_one] using
    smul_injective_of_ne_zero (one_ne_zero (α := ZMod 17)) (recoverDlogZ_smul (q := 17) 1 x)

private theorem mem_support_unifOracle {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (H : D → R) : H ∈ (uniformOracle D R).support := by
  rw [PMF.mem_support_iff, show uniformOracle D R = PMF.uniformOfFintype (D → R) from rfl,
    PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem mem_support_empty_bfo {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [Zero R] (H : D → R) :
    H ∈ (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle D R 0).toPMF.support := by
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle]
  exact mem_support_unifOracle H

private theorem fixCoins_query_pure {Query α : Type} {spec : Query → Type}
    (q : Query) (k : spec q → α)
    (ω : Coins (ProbOracleComp.query (spec := spec) q >>= fun y => pure (k y))) :
    fixCoins (ProbOracleComp.query (spec := spec) q >>= fun y => pure (k y)) ω =
      (OracleComp.query q >>= fun y => pure (k y)) := by
  change fixCoins (PFunctor.FreeM.liftBind (.inr q) fun y => .pure (k y)) ω =
    PFunctor.FreeM.liftBind q fun y => .pure (k y)
  rfl

private theorem ringCTMemoRun_query_pure {q n k : ℕ} {Salt G M β : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hpSlice : G → G)
    (ctx : RingCTChalInput G M q n k) (f : G → β) :
    ringCTMemoRun e a H0 hpSlice (OracleComp.query (a, .inr ctx) >>= fun y => pure (f y)) =
      (OracleComp.query (spec := fun _ : RingCTChalInput G M q n k => ZMod q) ctx >>= fun c =>
        pure (f (e.symm c), [(ctx, c)])) := by
  unfold ringCTMemoRun
  change (ringCTMemoHandler e a H0 hpSlice (a, .inr ctx) [] >>= fun s => pure (f s.1, s.2)) =
    (OracleComp.query (spec := fun _ : RingCTChalInput G M q n k => ZMod q) ctx >>= fun c =>
      pure (f (e.symm c), [(ctx, c)]))
  simp [ringCTMemoHandler]

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain Unit (ZMod 17) Unit 17 1 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    let B : RingCTBalanceOnline Unit (ZMod 17) Unit 17 1 1 := fun _ =>
      pure ⟨inflTx (1 : ZMod 17) (),
        ⟨(), 0, 0, fun _ => 0, fun _ => 0⟩,
        fun _ => (1, 0), fun _ => (0, 0)⟩
    0 < (Game.succProbability (bfromGame O
      (ringCTBalanceExp (1 : ZMod 17) (Equiv.refl _)) B) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  intro _ O B
  refine succProb_pos_of_true_mem_support ?_
  rw [bfromGame_eq]
  simp only [evalAgainstOracle, ringCTBalanceExp, B, run_bind, run_sample, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff]
  refine ⟨fun _ => 0, mem_support_empty_bfo _, (), mem_support_unif _, 1, mem_support_unif _, ?_⟩
  have hside : ringCTBalanceSideCond (q := 17) (1 : ZMod 17) ((1 : ZMod 17) • (1 : ZMod 17))
      ⟨inflTx (1 : ZMod 17) (), ⟨(), 0, 0, fun _ => 0, fun _ => 0⟩,
        fun _ => (1, 0), fun _ => (0, 0)⟩ = true := by
    simp [ringCTBalanceSideCond, inflTx, pedersenCommit]
  simp only [Units.val_one, hside, ↓reduceIte, run_mlsagVerifyProg, ProbComp.eval_pure,
    PMF.mem_support_pure_iff]
  simp [mlsagVerify, mlsagWalk, mlsagStep, hashToChal]

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let A : RingCTSpendAdversary Unit (ZMod 17) Unit 17 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c =>
          pure ⟨⟨fun i => ⟨c.pks i, 0⟩, fun _ => 0, 0, ()⟩,
            ⟨c.salt, 0, 0, fun _ => 0, fun _ => 0⟩⟩ }
    0 < (Game.succProbability
      (ringCTSpendGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) A) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  intro _ A
  refine succProb_pos_of_true_mem_support ?_
  unfold ringCTSpendGame airomGame
  simp only [ringCTSpendExp, A, run_bind, run_sample, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff]
  refine ⟨fun _ => 0, mem_support_unifOracle _, (), mem_support_unif _,
    fun _ => 1, mem_support_unif _, ?_⟩
  simp [ringCTSpendSideCond, run_mlsagVerifyProg, ProbComp.eval_pure, mlsagVerify, mlsagWalk,
    mlsagStep, hashToChal]

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain Unit (ZMod 17) Unit 17 1 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    let B : RingCTSpendOnline Unit (ZMod 17) Unit 17 1 1 := fun c =>
      pure ⟨⟨fun i => ⟨c.pks i, 0⟩, fun _ => 0, 0, ()⟩,
        ⟨c.salt, 0, 0, fun _ => 0, fun _ => 0⟩⟩
    0 < (Game.succProbability (bfromGame O
      (ringCTSpendExp (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _)) B) : ℝ) := by
  have : Fact (Nat.Prime 17) := ⟨prime_17⟩
  intro _ O B
  refine succProb_pos_of_true_mem_support ?_
  rw [bfromGame_eq]
  simp only [evalAgainstOracle, ringCTSpendExp, B, run_bind, run_sample, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff]
  refine ⟨fun _ => 0, mem_support_empty_bfo _, (), mem_support_unif _,
    fun _ => 1, mem_support_unif _, ?_⟩
  simp [ringCTSpendSideCond, run_mlsagVerifyProg, ProbComp.eval_pure, mlsagVerify, mlsagWalk,
    mlsagStep, hashToChal]

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain Unit (ZMod 17) Unit 17 1 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    let B : RingCTBalanceOnline Unit (ZMod 17) Unit 17 1 1 := fun c => do
      let raw ← ProbOracleComp.query ((), .inr ⟨inflTx (1 : ZMod 17) (), 0, 0, 0, 0⟩)
      let c0 := (Equiv.refl (ZMod 17)) raw
      pure ⟨inflTx (1 : ZMod 17) (),
        ⟨(), 0, c0, fun _ => -c0, fun _ => -c0 * (recoverDlogZ (1 : ZMod 17) c.2)⁻¹⟩,
        fun _ => (1, 0), fun _ => (0, 0)⟩
    0 < (Game.succProbability
      (ringCTBalanceDlogGame (1 : ZMod 17) (Equiv.refl _) 1 O B) : ℝ) := by
  intro _ O B
  refine succProb_pos_of_true_mem_support ?_
  unfold ringCTBalanceDlogGame
  obtain ⟨ω, hω⟩ := (coinLaw (B ((), (1 : ZMod 17) • (1 : ZMod 17)))).support_nonempty
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨(), mem_support_unif _, 1, mem_support_unif _, fun _ => 0, mem_support_empty_bfo _,
    fun _ => 0, mem_support_unif _, ω, ?_, (0, 0), mem_support_unif _, ?_⟩
  · simpa only [Units.val_one] using hω
  · have hfix : fixCoins (B ((), (1 : ZMod 17) • (1 : ZMod 17))) ω =
        (OracleComp.query ((), .inr ⟨inflTx (1 : ZMod 17) (), 0, 0, 0, 0⟩) >>= fun raw =>
          pure ⟨inflTx (1 : ZMod 17) (),
            ⟨(), 0, raw, fun _ => -raw, fun _ => -raw⟩,
            fun _ => (1, 0), fun _ => (0, 0)⟩) := by
      rw [show fixCoins (B ((), (1 : ZMod 17) • (1 : ZMod 17))) ω = _ from
        fixCoins_query_pure _ _ ω]
      simp only [Equiv.refl_apply, smul_eq_mul, mul_one, recoverDlogZ_one_17, inv_one]
    simp only [Probability.Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨_, ⟨fun _ => (0 : ZMod 17), mem_support_unif _,
      fun _ => (1 : ZMod 17), mem_support_unif _, rfl⟩, ?_⟩
    have hprog : ringCTForkProg (1 : ZMod 17) ((1 : ZMod 17) • (1 : ZMod 17))
        (Equiv.refl (ZMod 17)) (fun o => (o.tx, o.sig))
        (ringCTBalanceSideCond (1 : ZMod 17) ((1 : ZMod 17) • (1 : ZMod 17)))
        0 0 () (fun _ => 0) (fun _ => 0) (fixCoins (B ((), (1 : ZMod 17) • (1 : ZMod 17))) ω) =
        (OracleComp.query (spec := fun _ : RingCTChalInput (ZMod 17) Unit 17 1 1 => ZMod 17)
          ⟨inflTx (1 : ZMod 17) (), 0, 0, 0, 0⟩ >>= fun c =>
            pure (some 0,
              ⟨inflTx (1 : ZMod 17) (), ⟨(), 0, c, fun _ => -c, fun _ => -c⟩,
                fun _ => (1, 0), fun _ => (0, 0)⟩,
              [(⟨inflTx (1 : ZMod 17) (), 0, 0, 0, 0⟩, c)])) := by
      rw [ringCTForkProg, hfix, ringCTMemoRun_query_pure, bind_assoc]
      congr 1
      funext c
      simp [ringCTBalanceSideCond, ringCTForkIndex, ringCTStepCtx, ringCTFindPos, tblToHc,
        mlsagWalk, mlsagStep, inflTx, pedersenCommit, totalOutComm]
    simp only [Units.val_one, Probability.Forking.onTapes, Probability.Forking.splice,
      OracleComp.forkingAlgorithm, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
      OracleComp.validIndex, hprog, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero,
      List.headD_cons, List.tail_cons, Option.bind, Fin.isValue, Fin.val_zero,
      mlsagExtractScalar, extractBalanceDlog, tblToHc, inflTx, Fin.sum_univ_one]
    simp [mlsagWalk]

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain Unit (ZMod 17) Unit 17 1 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    let B : RingCTSpendOnline Unit (ZMod 17) Unit 17 1 1 := fun c => do
      let x0 := recoverDlogZ (1 : ZMod 17) (c.pks 0)
      let tx0 : RingCTTx (ZMod 17) Unit 17 1 1 := ⟨fun _ => ⟨c.pks 0, 0⟩, fun _ => 0, 0, ()⟩
      let c0 ← ProbOracleComp.query ((), .inr ⟨tx0, 0, 0, 0, 0⟩)
      pure ⟨tx0, ⟨(), 0, c0, fun _ => -c0 * x0, fun _ => 0⟩⟩
    0 < (Game.succProbability
      (ringCTSpendDlogGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) 1 O B) : ℝ) := by
  intro _ O B
  refine succProb_pos_of_true_mem_support ?_
  unfold ringCTSpendDlogGame
  obtain ⟨ω, hω⟩ :=
    (coinLaw (B ⟨(), fun _ => (1 : ZMod 17) • ((1 : ZMod 17) • 1)⟩)).support_nonempty
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨(), mem_support_unif _, 1, mem_support_unif _, fun _ => 1, mem_support_unif _,
    fun _ => 0, mem_support_empty_bfo _, fun _ => 0, mem_support_unif _,
    ω, ?_, (0, 0), mem_support_unif _, ?_⟩
  · simpa only [Units.val_one] using hω
  · have hfix : fixCoins (B ⟨(), fun _ => (1 : ZMod 17) • ((1 : ZMod 17) • (1 : ZMod 17))⟩) ω =
        let tx0 : RingCTTx (ZMod 17) Unit 17 1 1 := ⟨fun _ => ⟨1, 0⟩, fun _ => 0, 0, ()⟩
        (OracleComp.query ((), .inr ⟨tx0, 0, 0, 0, 0⟩) >>= fun c0 =>
          pure ⟨tx0, ⟨(), 0, c0, fun _ => -c0, fun _ => 0⟩⟩) := by
      rw [show fixCoins (B ⟨(), fun _ => (1 : ZMod 17) • ((1 : ZMod 17) • (1 : ZMod 17))⟩) ω = _
        from fixCoins_query_pure _ _ ω]
      simp only [smul_eq_mul, mul_one, recoverDlogZ_one_17]
    simp only [Probability.Forking.fork, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨_, ⟨fun _ => (0 : ZMod 17), mem_support_unif _,
      fun _ => (1 : ZMod 17), mem_support_unif _, rfl⟩, ?_⟩
    let tx0 : RingCTTx (ZMod 17) Unit 17 1 1 := ⟨fun _ => ⟨1, 0⟩, fun _ => 0, 0, ()⟩
    have hprog : ringCTForkProg (1 : ZMod 17) (1 : ZMod 17)
        (Equiv.refl (ZMod 17)) (fun o => (o.tx, o.sig))
        (ringCTSpendSideCond (fun _ => (1 : ZMod 17) • ((1 : ZMod 17) • (1 : ZMod 17))))
        0 0 () (fun _ => 0) (fun _ => 0)
        (fixCoins (B ⟨(), fun _ => (1 : ZMod 17) • ((1 : ZMod 17) • (1 : ZMod 17))⟩) ω) =
        (OracleComp.query (spec := fun _ : RingCTChalInput (ZMod 17) Unit 17 1 1 => ZMod 17)
          ⟨tx0, 0, 0, 0, 0⟩ >>= fun c0 =>
            pure (some 0,
              ⟨tx0, ⟨(), 0, c0, fun _ => -c0, fun _ => 0⟩⟩,
              [(⟨tx0, 0, 0, 0, 0⟩, c0)])) := by
      rw [ringCTForkProg, hfix, ringCTMemoRun_query_pure, bind_assoc]
      congr 1
      funext c0
      simp [tx0, ringCTSpendSideCond, ringCTForkIndex, ringCTStepCtx, ringCTFindPos, tblToHc,
        mlsagWalk, mlsagStep, totalOutComm]
    simp only [Units.val_one, Probability.Forking.onTapes, Probability.Forking.splice,
      OracleComp.forkingAlgorithm, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
      OracleComp.validIndex, hprog, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero,
      List.headD_cons, List.tail_cons, Option.bind, Fin.isValue, Fin.val_zero,
      mlsagExtractScalar, tblToHc]
    simp [tx0, mlsagWalk]

private noncomputable def anonAttackOnline :
    RingCTAnonOnline Unit (ZMod 17) Unit (ZMod 17) 17 2 1 := fun c =>
  match c.reply with
  | none =>
    pure (.sign ⟨0, 1, fun _ => 0, fun _ => 0, 0, (), 0, 0⟩
      (recoverDlogZ (1 : ZMod 17) (c.pks 0)))
  | some (st, σ) => do
    let hp0 ← ProbOracleComp.query (c.salt, .inl (c.pks 0))
    pure (.guess (decide (σ.keyImage = st • hp0)))

private theorem anonAttack_game_false_eq_pure :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let A : RingCTAnonAdversary Unit (ZMod 17) Unit (ZMod 17) 17 2 1 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => anonAttackOnline }
    ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false A = PMF.pure true := by
  intro _ A
  unfold ringCTAnonGame airomGame ringCTAnonExp
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [A, anonAttackOnline, run_bind, run_sample, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨⟩ := u
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
    (PMF.bind_const _ _)
  have hv : ringCTAnonReqValid (1 : ZMod 17) (1 : ZMod 17)
      (⟨0, 1, fun _ => 0, fun _ => 0, 0, (), 0, 0⟩ : RingCTAnonReq (ZMod 17) Unit 17 2 1) =
      true := by simp [ringCTAnonReqValid, totalOutComm]
  simp only [hv, ↓reduceIte, Bool.false_eq_true, run_bind, ProbComp.eval_bind,
    Internal.eval_mlsagSignOracle_eq, mlsagSign, recoverDlogZ_one_17, run_query, run_pure,
    pure_bind, ProbComp.eval_pure, hashToPoint, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    decide_true, PMF.bind_const, smul_eq_mul, mul_one]

private theorem anonAttack_advantage_pos :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let A : RingCTAnonAdversary Unit (ZMod 17) Unit (ZMod 17) 17 2 1 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => anonAttackOnline }
    0 < (Game.advantage
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false A)
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) true A) : ℝ) := by
  intro _ A
  have hf : (Game.succProbability
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false A) : ℝ) = 1 := by
    rw [anonAttack_game_false_eq_pure]
    simp [Game.succProbability]
  have hmem_false : false ∈
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) true A).support := by
    unfold ringCTAnonGame airomGame ringCTAnonExp
    let H : RingCTDomain Unit (ZMod 17) Unit 17 2 1 → ZMod 17 := fun d =>
      match d.2 with | .inl pk => pk | .inr _ => 0
    let x : Fin 2 → ZMod 17 := ![1, 0]
    have hv : ringCTAnonReqValid (1 : ZMod 17) (1 : ZMod 17)
        (⟨0, 1, fun _ => 0, fun _ => 0, 0, (), 0, 0⟩ : RingCTAnonReq (ZMod 17) Unit 17 2 1) =
        true := by simp [ringCTAnonReqValid, totalOutComm]
    simp only [A, anonAttackOnline, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      hv, ↓reduceIte, Internal.eval_mlsagSignOracle_eq, mlsagSign, recoverDlogZ_one_17, run_query,
      hashToPoint, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, smul_eq_mul, mul_one]
    exact ⟨H, mem_support_unifOracle _, (), mem_support_unif _, x, mem_support_unif _,
      0, mem_support_unif _, 0, mem_support_unif _, fun _ => 0, mem_support_unif _,
      fun _ => 0, mem_support_unif _, by simp [H, x]⟩
  have hlt : (Game.succProbability
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) true A) : ℝ) < 1 := by
    let g := ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) true A
    rw [Game.coe_succProbability]
    have hne : g false ≠ 0 := (PMF.mem_support_iff g false).mp hmem_false
    have hsum : g true + g false = 1 := by simpa [tsum_bool] using g.tsum_coe
    have h1 := ENNReal.toReal_add (PMF.apply_ne_top g true) (PMF.apply_ne_top g false)
    rw [hsum, ENNReal.toReal_one] at h1
    linarith [ENNReal.toReal_pos hne (PMF.apply_ne_top g false)]
  rw [Game.coe_advantage, hf, abs_of_pos (by linarith)]
  linarith

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let A : RingCTAnonAdversary Unit (ZMod 17) Unit (ZMod 17) 17 2 1 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => anonAttackOnline }
    0 < (Game.advantage
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false A)
      (ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) true A) : ℝ) :=
  anonAttack_advantage_pos

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain Unit (ZMod 17) Unit 17 2 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    0 < (Game.advantage
      (bfromGame O (ringCTAnonExp (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false)
        anonAttackOnline)
      (bfromGame O (ringCTAnonExp (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) true)
        anonAttackOnline) : ℝ) := by
  intro _ O
  let A : RingCTAnonAdversary Unit (ZMod 17) Unit (ZMod 17) 17 2 1 0 :=
    { preprocess := fun _ => Fin.elim0, online := fun _ => anonAttackOnline }
  have heq (side : Bool) :
      bfromGame O (ringCTAnonExp (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) side)
        anonAttackOnline =
      ringCTAnonGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) side A := by
    rw [bfromGame_eq, ringCTAnonGame, airomGame,
      BitFixingOracle.toPMF_empty_eq_uniformOracle]
    rfl
  rw [heq false, heq true]
  exact anonAttack_advantage_pos

private example :
    have : Fact (Nat.Prime 17) := ⟨prime_17⟩
    let O : BitFixingOracle (RingCTDomain Unit (ZMod 17) Unit 17 2 1) (ZMod 17) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    0 < (Game.advantage
      (ringCTDDHGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false false O anonAttackOnline)
      (ringCTDDHGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false true O anonAttackOnline) :
        ℝ) := by
  intro _ O
  have hddh_eq (ds : Bool) :
      (ringCTDDHGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false ds O anonAttackOnline) =
      (PMF.uniformOfFintype (Fin 2)).bind fun πStar =>
        if πStar = 0 then
          if ds then
            (PMF.uniformOfFintype (ZMod 17)).bind fun x0 =>
            (PMF.uniformOfFintype (ZMod 17)).bind fun bPt =>
            (PMF.uniformOfFintype (ZMod 17)).map fun C => decide (C = x0 * bPt)
          else PMF.pure true
        else PMF.pure false := by
    unfold ringCTDDHGame
    have hvalid : ringCTAnonReqValid (1 : ZMod 17) (1 : ZMod 17)
        (⟨0, 1, fun _ => 0, fun _ => 0, 0, (), 0, 0⟩ : RingCTAnonReq (ZMod 17) Unit 17 2 1) =
        true := by simp [ringCTAnonReqValid, totalOutComm]
    simp only [O, Finset.image_empty, Finset.notMem_empty, ↓reduceIte, anonAttackOnline,
      run_pure, ProbComp.eval_pure, Bool.false_eq_true, Internal.runSimAnon, run_bind, run_query,
      pure_bind, combineSlice_inl, PMF.bind_const, Fin.isValue, smul_eq_mul, mul_one,
      recoverDlogZ_one_17]
    have hunit : PMF.uniformOfFintype Unit = PMF.pure () := by
      ext u
      obtain ⟨⟩ := u
      simp [PMF.uniformOfFintype_apply]
    rw [hunit, PMF.pure_bind, PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun πStar => ?_)
    by_cases h0 : πStar = 0
    · subst h0
      simp only [↓reduceIte, Function.update_self, PMF.monad_bind_eq_bind, PMF.pure_bind,
        hvalid, Bool.true_and, decide_true, PMF.bind_const]
      cases ds
      · simp
      · simp only [↓reduceIte]
        rw [show (PMF.uniformOfFintype (Fin 2 → ZMod 17)).bind (fun x =>
            (PMF.uniformOfFintype (ZMod 17)).bind fun bPt =>
            (PMF.uniformOfFintype (ZMod 17)).bind fun C =>
            PMF.pure (decide (C = x 0 * bPt))) =
            (PMF.uniformOfFintype (ZMod 17)).bind (fun x0 =>
            (PMF.uniformOfFintype (ZMod 17)).bind fun bPt =>
            (PMF.uniformOfFintype (ZMod 17)).map fun C => decide (C = x0 * bPt)) by
          rw [← Probability.PMF.pi_map_eval (fun _ : Fin 2 => PMF.uniformOfFintype (ZMod 17)) 0,
            Probability.PMF.pi_uniformOfFintype, PMF.bind_map]
          rfl]
    · simp [h0, Ne.symm h0, PMF.bind_const]
  have hf : ((ringCTDDHGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false false O
      anonAttackOnline) true).toReal = 1 / 2 := by
    rw [hddh_eq false]
    simp [Fin.sum_univ_two]
  have ht : ((ringCTDDHGame (1 : ZMod 17) (1 : ZMod 17) (Equiv.refl _) false true O
      anonAttackOnline) true).toReal = 1 / 34 := by
    rw [hddh_eq true]
    simp [Fin.sum_univ_two, ZMod.card]
    norm_num
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hf, ht]
  norm_num

end Cslib.Crypto.AIROM.SaltedRingCT
