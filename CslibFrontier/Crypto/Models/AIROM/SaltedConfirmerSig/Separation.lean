/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDefs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.ForgeBounds
import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisBounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Attacks and Salted Separation for Designated-Confirmer Signatures

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` can store the single group element `(H ((), .msg m0)).1 : G0` in `S` advice bits
whenever `|G0| <= 2 ^ S`. Online, using zero random-oracle queries (`T = 0`) and zero signing
queries:

* `unsaltedConfirmerForgeAdversary`: recovers a scalar `sk'` with `sk' * g1 = pkS` and outputs the
  valid forgery `(m0, ((), 0, sk' * h0))` with exact probability `1` (even without assuming
  injectivity of `k |-> k * g1` or `sigma |-> pair sigma g1`).
* `unsaltedConfirmerInvisRealIdealAdversary`: recovers `(skS, skC)` from `(pkS, pkC)` and tests
  `sig.masked - skC * sig.ephem = skS * h0`, achieving exact real-vs-random invisibility advantage
  `1 - 1 / |G0|` whenever `k |-> k * g1` is injective.
* `unsaltedConfirmerInvisLRAdversary`: tests the same relation for `m0 != m1`, achieving exact
  left-vs-right invisibility advantage `1 - 1 / |G0|` whenever `k |-> k * g1` is injective.

In contrast, for the concrete `ZMod 17` scheme with `Salt = BitString 14`, `M = BitString 8`,
`S = 5`, `q = 1`, and `T = 0`, every `(5, 0)`-`AI-ROM` adversary achieves unforgeability success
probability `< 1 / 4`, real-vs-random invisibility advantage `< 1 / 4`, and left-vs-right
invisibility advantage `< 1 / 4` simultaneously.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.unsaltedConfirmerForgeAdversary`: zero-RO-query unsalted
  malicious-confirmer preprocessing forger.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.unsaltedConfirmerInvisRealIdealAdversary`: zero-RO-query
  unsalted real-vs-random invisibility distinguisher.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.unsaltedConfirmerInvisLRAdversary`: zero-RO-query
  unsalted left-vs-right invisibility distinguisher.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.succProbability_unsaltedConfirmerForgeAdversary_eq_one`:
  exact probability-`1` unsalted forgery break.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.advantage_unsaltedConfirmerInvisRealIdealAdversary_eq`:
  exact `1 - 1 / |G0|` unsalted real-vs-random invisibility break.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.advantage_unsaltedConfirmerInvisLRAdversary_eq`: exact
  `1 - 1 / |G0|` unsalted left-vs-right invisibility break.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.salted_vs_unsalted_confirmer_sig_separation`: concrete
  3-way `ZMod 17` separation witness (`= 1` / `= 16 / 17` unsalted vs `< 1 / 4` salted at
  `S = 5, q = 1, T = 0, Salt = BitString 14`).
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

private noncomputable def recoverScalar (F : Type) {G : Type} [Zero F] [SMul F G] (g pk : G) : F :=
  @Function.invFun F G ⟨0⟩ (fun k : F => k • g) pk

private theorem recoverScalar_smul {F G : Type} [Zero F] [SMul F G] (g : G) (sk : F) :
    recoverScalar F g (sk • g) • g = sk • g :=
  @Function.invFun_eq F G ⟨0⟩ (fun k : F => k • g) (sk • g) ⟨sk, rfl⟩

private theorem recoverScalar_smul_comm {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g : G) (sk r : F) : recoverScalar F g (sk • g) • (r • g) = r • (sk • g) := by
  rw [smul_comm, recoverScalar_smul]

private theorem recoverScalar_smul_eq {F G : Type} [Zero F] [SMul F G] {g : G}
    (hg : Function.Injective fun k : F => k • g) (sk : F) : recoverScalar F g (sk • g) = sk :=
  hg (recoverScalar_smul g sk)

private theorem advantage_eq_one_sub_inv_card {G₀ : Type} [Fintype G₀] [Nonempty G₀]
    {g₁ g₂ : Game} (h₁ : g₁ = PMF.pure true) (h₂ : g₂ true = (Fintype.card G₀ : ℝ≥0∞)⁻¹) :
    (Game.advantage g₁ g₂ : ℝ) = 1 - 1 / (Fintype.card G₀ : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, h₁, h₂,
    PMF.pure_apply_self, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
    abs_of_nonneg]
  have h1 : (1 : ℝ) ≤ (Fintype.card G₀ : ℝ) := by exact_mod_cast Fintype.card_pos (α := G₀)
  have hinv_le : (Fintype.card G₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

/-- Zero-RO-query adaptive malicious-confirmer preprocessing forger against unsalted
(`Salt = Unit`) designated-confirmer signatures whenever `|G0| <= 2 ^ S`. -/
public noncomputable def unsaltedConfirmerForgeAdversary {F G₀ G₁ Gₜ M State : Type}
    [Zero F] [Zero G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    ConfirmerForgeAdversary F G₀ G₁ Gₜ Unit M State S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), ConfirmerRoTag.msg m0)).1
  online σ c :=
    open scoped Classical in
    let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
    pure (.forge m0 ⟨(), 0, recoverScalar F g₁ c.pkS • h0⟩)

/-- Zero-RO-query real-vs-random invisibility preprocessing distinguisher against unsalted
(`Salt = Unit`) designated-confirmer signatures whenever `|G0| <= 2 ^ S`. -/
public noncomputable def unsaltedConfirmerInvisRealIdealAdversary {F G₀ G₁ Gₜ M State : Type}
    [Zero F] [Sub G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    (g₀ : G₀) (g₁ : G₁) (m0 : M) (st0 : State) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    ConfirmerInvisAdversary F G₀ G₁ Gₜ Unit M State M S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), ConfirmerRoTag.msg m0)).1
  online σ c :=
    open scoped Classical in
    match c.reply with
    | .start => pure (.challenge m0 st0)
    | .signReply _ _ => pure (.finish false)
    | .challengeReply _ sig =>
      let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
      let skC' : F := recoverScalar F g₀ c.pkC
      let skS' : F := recoverScalar F g₁ c.pkS
      pure (.finish (decide (sig.masked - skC' • sig.ephem = skS' • h0)))

/-- Zero-RO-query left-vs-right invisibility preprocessing distinguisher against unsalted
(`Salt = Unit`) designated-confirmer signatures whenever `|G0| <= 2 ^ S`. -/
public noncomputable def unsaltedConfirmerInvisLRAdversary {F G₀ G₁ Gₜ M State : Type}
    [Zero F] [Sub G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    (g₀ : G₀) (g₁ : G₁) (m0 m1 : M) (st0 : State) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    ConfirmerInvisAdversary F G₀ G₁ Gₜ Unit M State (ConfirmerMsgPair M) S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), ConfirmerRoTag.msg m0)).1
  online σ c :=
    open scoped Classical in
    match c.reply with
    | .start => pure (.challenge ⟨m0, m1⟩ st0)
    | .signReply _ _ => pure (.finish false)
    | .challengeReply _ sig =>
      let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
      let skC' : F := recoverScalar F g₀ c.pkC
      let skS' : F := recoverScalar F g₁ c.pkS
      pure (.finish (decide (sig.masked - skC' • sig.ephem = skS' • h0)))

/-- `unsaltedConfirmerForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedConfirmerForgeAdversary {F G₀ G₁ Gₜ M State : Type}
    [Zero F] [Zero G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (g₁ : G₁) (m0 : M) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedConfirmerForgeAdversary (F := F) (Gₜ := Gₜ) (State := State) g₁ m0 hS).IsQueryBounded
      0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedConfirmerInvisRealIdealAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedConfirmerInvisRealIdealAdversary
    {F G₀ G₁ Gₜ M State : Type}
    [Zero F] [Sub G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    (g₀ : G₀) (g₁ : G₁) (m0 : M) (st0 : State) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedConfirmerInvisRealIdealAdversary (F := F) (Gₜ := Gₜ) g₀ g₁ m0 st0 hS).IsQueryBounded
      0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    unfold unsaltedConfirmerInvisRealIdealAdversary
    dsimp only
    cases c.reply <;> exact .pure _ 0

/-- `unsaltedConfirmerInvisLRAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedConfirmerInvisLRAdversary
    {F G₀ G₁ Gₜ M State : Type}
    [Zero F] [Sub G₀] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    (g₀ : G₀) (g₁ : G₁) (m0 m1 : M) (st0 : State) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedConfirmerInvisLRAdversary (F := F) (Gₜ := Gₜ) g₀ g₁ m0 m1 st0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    unfold unsaltedConfirmerInvisLRAdversary
    dsimp only
    cases c.reply <;> exact .pure _ 0

/-- **Unsalted Malicious-Confirmer Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S`, `unsaltedConfirmerForgeAdversary` forges with exact probability `1` using zero
online random-oracle queries and zero signing queries (with no injectivity assumption on `g1` or
`pair`). -/
public theorem succProbability_unsaltedConfirmerForgeAdversary_eq_one
    {F G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    Game.succProbability (saltedConfirmerForgeGame (Salt := Unit) g₀ pair g₁ q
      (unsaltedConfirmerForgeAdversary (State := State) g₁ m0 hS)) = 1 := by
  have hgame : saltedConfirmerForgeGame (Salt := Unit) g₀ pair g₁ q
      (unsaltedConfirmerForgeAdversary (State := State) g₁ m0 hS) = PMF.pure true := by
    unfold saltedConfirmerForgeGame airomGame saltedConfirmerForgeExp saltedConfirmerForgeLoop
      unsaltedConfirmerForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skS _ =>
      ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skC _ =>
      ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
      ?_).trans (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
        (BitString.fintypeEncodingOfCardLe G₀ hS (H ((), ConfirmerRoTag.msg m0)).1) =
        (H ((), ConfirmerRoTag.msg m0)).1 :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
    have hpair : pair (recoverScalar F g₁ ((skS : F) • g₁) • (H ((), ConfirmerRoTag.msg m0)).1) g₁ =
        pair (H ((), ConfirmerRoTag.msg m0)).1 ((skS : F) • g₁) := by
      rw [LinearMap.map_smul₂, ← map_smul, recoverScalar_smul]
    simp only [hinv, smul_zero, sub_zero, hpair, List.not_mem_nil, not_false_eq_true, true_and,
      decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted Real-vs-Random Invisibility Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S` and `k |-> k * g1` is injective, `unsaltedConfirmerInvisRealIdealAdversary`
achieves exact real-vs-random invisibility advantage `1 - 1 / |G0|` using zero online RO queries.
-/
public theorem advantage_unsaltedConfirmerInvisRealIdealAdversary_eq
    {F G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (g₀ : G₀) (g₁ : G₁) (hg₁ : Function.Injective fun k : F => k • g₁) (q : ℕ) (m0 : M)
    (st0 : State) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (Game.advantage (saltedConfirmerInvisRealGame (Salt := Unit) g₀ g₁ q
        (unsaltedConfirmerInvisRealIdealAdversary (F := F) (Gₜ := Gₜ) g₀ g₁ m0 st0 hS))
      (saltedConfirmerInvisIdealGame (Salt := Unit) g₀ g₁ q
        (unsaltedConfirmerInvisRealIdealAdversary (F := F) (Gₜ := Gₜ) g₀ g₁ m0 st0 hS)) : ℝ) =
      1 - 1 / (Fintype.card G₀ : ℝ) := by
  have hinv (x : G₀) : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
      (BitString.fintypeEncodingOfCardLe G₀ hS x) = x :=
    Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
  have hunit (a : Unit) : a = () := rfl
  refine advantage_eq_one_sub_inv_card (G₀ := G₀) ?_ ?_
  · unfold saltedConfirmerInvisRealGame airomGame saltedConfirmerInvisRealExp
      saltedConfirmerInvisSelExp saltedConfirmerInvisRealLoop
      unsaltedConfirmerInvisRealIdealAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, decide_true, ↓reduceIte, hinv,
      recoverScalar_smul_comm, recoverScalar_smul_eq hg₁, hunit, id_eq, add_sub_cancel_right,
      PMF.bind_const]
  · unfold saltedConfirmerInvisIdealGame airomGame saltedConfirmerInvisIdealExp
      saltedConfirmerInvisIdealSelExp saltedConfirmerInvisIdealLoop
      unsaltedConfirmerInvisRealIdealAdversary
    simp only [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, decide_true,
      ↓reduceIte, hinv, recoverScalar_smul_comm, recoverScalar_smul_eq hg₁]
    have hinner (c d : G₀) :
        ((PMF.uniformOfFintype G₀).bind fun v => PMF.pure (decide (v - c = d))) true =
          (Fintype.card G₀ : ℝ≥0∞)⁻¹ := by
      simpa only [sub_eq_iff_eq_add, eq_comm (a := d + c)] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (d + c)
    exact Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ => hinner _ _

/-- **Unsalted Left-vs-Right Invisibility Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S`, `m0 != m1`, and `k |-> k * g1` is injective, `unsaltedConfirmerInvisLRAdversary`
achieves exact left-vs-right invisibility advantage `1 - 1 / |G0|` using zero online RO queries. -/
public theorem advantage_unsaltedConfirmerInvisLRAdversary_eq
    {F G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (g₀ : G₀) (g₁ : G₁) (hg₁ : Function.Injective fun k : F => k • g₁) (q : ℕ) {m0 m1 : M}
    (hm : m0 ≠ m1) (st0 : State) {S : ℕ} (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (Game.advantage (saltedConfirmerInvisLRGame (Salt := Unit) g₀ g₁ false q
        (unsaltedConfirmerInvisLRAdversary (F := F) (Gₜ := Gₜ) g₀ g₁ m0 m1 st0 hS))
      (saltedConfirmerInvisLRGame (Salt := Unit) g₀ g₁ true q
        (unsaltedConfirmerInvisLRAdversary (F := F) (Gₜ := Gₜ) g₀ g₁ m0 m1 st0 hS)) : ℝ) =
      1 - 1 / (Fintype.card G₀ : ℝ) := by
  have hinv (x : G₀) : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
      (BitString.fintypeEncodingOfCardLe G₀ hS x) = x :=
    Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
  have hunit (a : Unit) : a = () := rfl
  refine advantage_eq_one_sub_inv_card (G₀ := G₀) ?_ ?_
  · unfold saltedConfirmerInvisLRGame airomGame saltedConfirmerInvisLRExp
      saltedConfirmerInvisSelExp saltedConfirmerInvisRealLoop unsaltedConfirmerInvisLRAdversary
    simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, run_query, run_pure,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true,
      and_self, decide_true, hinv, recoverScalar_smul_comm, recoverScalar_smul_eq hg₁, hunit,
      add_sub_cancel_right, PMF.bind_const]
  · unfold saltedConfirmerInvisLRGame airomGame saltedConfirmerInvisLRExp
      saltedConfirmerInvisSelExp saltedConfirmerInvisRealLoop unsaltedConfirmerInvisLRAdversary
    have hsmul_iff (skS : Fˣ) (x y : G₀) : ((skS : F) • x = (skS : F) • y) ↔ x = y :=
      ⟨fun h => by
          have := congrArg ((skS : F)⁻¹ • ·) h
          simpa [← mul_smul, inv_mul_cancel₀ skS.ne_zero] using this,
        fun h => congrArg ((skS : F) • ·) h⟩
    simp only [↓reduceIte, run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, List.not_mem_nil, not_false_eq_true, and_self,
      decide_true, hinv, recoverScalar_smul_comm, recoverScalar_smul_eq hg₁, hunit,
      add_sub_cancel_right, hsmul_iff, PMF.bind_const]
    have hne : ((), ConfirmerRoTag.msg (G₀ := G₀) (G₁ := G₁) (Gₜ := Gₜ) m0) ≠
        ((), ConfirmerRoTag.msg m1) := fun h => by
      have := (Prod.mk.inj h).2
      cases this
      exact hm rfl
    rw [uniformOracle, Probability.PMF.bind_uniformOfFintype_pi_pair hne
      (fun p0 p1 : ConfirmerRoOut G₀ F => PMF.pure (decide (p1.1 = p0.1)))]
    have hprod (c : G₀) :
        ((PMF.uniformOfFintype (ConfirmerRoOut G₀ F)).bind fun p =>
          PMF.pure (decide (p.1 = c))) true = (Fintype.card G₀ : ℝ≥0∞)⁻¹ := by
      rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def]
      rw [show (fun a : G₀ => (PMF.uniformOfFintype F).bind fun _ => PMF.pure (decide (a = c))) =
          fun a => PMF.pure (decide (a = c)) from funext fun _ => PMF.bind_const _ _]
      simpa only [eq_comm (a := c)] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true c
    exact Probability.PMF.bind_apply_of_forall _ fun _ => hprod _

/-! ### Concrete 3-Way Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Designated-Confirmer Signature Separation Witness.** Over `ZMod 17` with
`M = BitString 8`, `S = 5`, `q = 1`, and `T = 0` online random-oracle queries:
1. Without salt (`Salt = Unit`), zero-RO-query preprocessing adversaries break unforgeability with
   exact probability `1`, real-vs-random invisibility with exact advantage `16 / 17`, and
   left-vs-right invisibility with exact advantage `16 / 17`.
2. With per-key public salt `Salt = BitString 14`, every `(5, 0)`-`AI-ROM` adversary has
   malicious-confirmer forgery probability `< 1 / 4`, real-vs-random invisibility advantage
   `< 1 / 4`, and left-vs-right invisibility advantage `< 1 / 4`. -/
public theorem salted_vs_unsalted_confirmer_sig_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    let m0 : BitString 8 := fun _ => false
    let m1 : BitString 8 := fun _ => true
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      Game.succProbability (saltedConfirmerForgeGame (Salt := Unit) (1 : ZMod 17) pair (1 : ZMod 17)
        1 (unsaltedConfirmerForgeAdversary (F := ZMod 17) (Gₜ := ZMod 17) (State := Unit)
          (1 : ZMod 17) m0 hS)) = 1 ∧
      (Game.advantage (saltedConfirmerInvisRealGame (Salt := Unit) (1 : ZMod 17) (1 : ZMod 17) 1
          (unsaltedConfirmerInvisRealIdealAdversary (F := ZMod 17) (Gₜ := ZMod 17) (1 : ZMod 17)
            (1 : ZMod 17) m0 () hS))
        (saltedConfirmerInvisIdealGame (Salt := Unit) (1 : ZMod 17) (1 : ZMod 17) 1
          (unsaltedConfirmerInvisRealIdealAdversary (F := ZMod 17) (Gₜ := ZMod 17) (1 : ZMod 17)
            (1 : ZMod 17) m0 () hS)) : ℝ) =
        16 / 17 ∧
      (Game.advantage (saltedConfirmerInvisLRGame (Salt := Unit) (1 : ZMod 17) (1 : ZMod 17) false 1
          (unsaltedConfirmerInvisLRAdversary (F := ZMod 17) (Gₜ := ZMod 17) (1 : ZMod 17)
            (1 : ZMod 17) m0 m1 () hS))
        (saltedConfirmerInvisLRGame (Salt := Unit) (1 : ZMod 17) (1 : ZMod 17) true 1
          (unsaltedConfirmerInvisLRAdversary (F := ZMod 17) (Gₜ := ZMod 17) (1 : ZMod 17)
            (1 : ZMod 17) m0 m1 () hS)) : ℝ) =
        16 / 17) ∧
    (∀ {State : Type}
      (A : ConfirmerForgeAdversary (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) (BitString 14)
        (BitString 8) State 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedConfirmerForgeGame (1 : ZMod 17) pair (1 : ZMod 17) 1 A) : ℝ) <
        1 / 4) ∧
    (∀ {State : Type}
      (A : ConfirmerInvisAdversary (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) (BitString 14)
        (BitString 8) State (BitString 8) 5),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedConfirmerInvisRealGame (1 : ZMod 17) (1 : ZMod 17) 1 A)
        (saltedConfirmerInvisIdealGame (1 : ZMod 17) (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : ConfirmerInvisAdversary (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) (BitString 14)
        (BitString 8) State (ConfirmerMsgPair (BitString 8)) 5),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedConfirmerInvisLRGame (1 : ZMod 17) (1 : ZMod 17) false 1 A)
        (saltedConfirmerInvisLRGame (1 : ZMod 17) (1 : ZMod 17) true 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro pair m0 m1
  have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by
    rw [ZMod.card 17]
    norm_num
  have hg₁ : Function.Injective fun k : ZMod 17 => k • (1 : ZMod 17) := fun x y h => by
    simpa [smul_eq_mul] using h
  have hSalt : Fintype.card (BitString 14) = 2 ^ 14 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hbound : (512 : ℝ) / (Fintype.card (BitString 14) : ℝ) +
      2 * Real.log 2 * ((5 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (512 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ)) < 1 / 4 := by
    rw [hSalt, h2pow]
    push_cast
    linarith
  refine ⟨⟨hS, succProbability_unsaltedConfirmerForgeAdversary_eq_one (1 : ZMod 17) pair
      (1 : ZMod 17) 1 m0 hS, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [advantage_unsaltedConfirmerInvisRealIdealAdversary_eq (1 : ZMod 17) (1 : ZMod 17) hg₁ 1 m0
      () hS, ZMod.card 17]
    norm_num
  · have hm : m0 ≠ m1 := fun h => by
      have := congrFun h 0
      simp [m0, m1] at this
    rw [advantage_unsaltedConfirmerInvisLRAdversary_eq (1 : ZMod 17) (1 : ZMod 17) hg₁ 1 hm () hS,
      ZMod.card 17]
    norm_num
  · intro State A hA
    have hpair : Function.Injective fun σ : ZMod 17 => pair σ (1 : ZMod 17) := fun x y h => by
      simpa [pair] using h
    have h := airom_saltedConfirmerForge_zeroQuery_le (S := 5) (q := 1) (P := 18) (1 : ZMod 17)
      hpair A hA (slack := 4) (by norm_num) (by norm_num)
    rw [hSalt, ZMod.card 17, h2pow] at h
    linarith
  · exact fun A hA =>
      (airom_saltedConfirmerInvisRealIdeal_zeroQuery_le (S := 5) (q := 1) (P := 512) (1 : ZMod 17)
        (1 : ZMod 17) A hA (by decide) (slack := 4) (by norm_num)).trans_lt hbound
  · exact fun A hA =>
      (airom_saltedConfirmerInvisLR_zeroQuery_le (S := 5) (q := 1) (P := 512) (1 : ZMod 17)
        (1 : ZMod 17) A hA (by decide) (slack := 4) (by norm_num)).trans_lt hbound

end Cslib.Crypto.AIROM.SaltedConfirmerSig
