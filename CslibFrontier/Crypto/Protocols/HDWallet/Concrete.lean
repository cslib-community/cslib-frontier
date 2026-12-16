/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.HDWallet
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security, Finite-Control Transfers, and Separations for HD Key Derivation

Complements `CslibFrontier.Crypto.Protocols.HDWallet` with:

1. **Query-model hardened lower bounds and separations (`HardenedROM`)**:
   - Unconditional `0`-query hardened prediction bounds `≤ 1 / q`
     (`succProbability_hardenedPredict_zeroQuery_le`,
     `succProbability_hardenedSiblingPredict_zeroQuery_le`).
   - Explicit `= 1 / q` `0`-query witnesses (`constPkHardAdv`, collapsing to `= 1` at `q = 1`),
     `Game.SuccWithin` refutations (`not_hardenedPredict_zeroQuery_succWithin_of_lt`,
     `not_hardenedPredict_succWithin_of_lt`), and `1`-query unbounded-time discrete-log breaks
     (`dlogHardAdv`, `not_hardenedPredict_succWithin_withinQueries`).
2. **Concrete multi-child PRF runtime compilation and finite-control transfer**:
   - Adversary-independent halting oracle runtime compilation
     (`exists_computesOracleInTime_hdToPRFDistinguisher`), `(Game.WithinTimeAndQueries, εPRF)` to
     `WithinDistinguisherControl` concrete transfer
     (`hdRealChildren_controlWithin_of_prfWithinTimeAndQueries`), concrete-to-asymptotic recovery
     (`hdRealChildren_indistinguishable_of_prfWithinTimeAndQueries`), and `Game.WithinQueries`
     transfer (`hdRealChildren_advantage_le_of_prfWithinQueries`).
3. **Word-level multi-child PPT breaks and separations**:
   - Total polynomial-time decoders `decHDChildWord` and `decHDMultiChildSample`.
   - `hdZeroChainCodeDist`: breaking zero-chain-code / degenerate PRF families with exact advantage
     `1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹`, refuting `WithinDistinguisherControl` and asymptotic
     `ComputationallyIndistinguishable`.
   - `hdTweakLenZeroDist`: breaking insufficient tweak width `tweakLen n = 0` for every PRF family
     with exact advantage `1 - (F.order (desc n) : ℝ≥0)⁻¹`, refuting `WithinDistinguisherControl`
     and asymptotic `ComputationallyIndistinguishable`.

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.constPkHardAdv`,
  `Cslib.Crypto.Protocols.HDWallet.dlogHardAdv`.
* `Cslib.Crypto.Protocols.HDWallet.decHDChildWord`,
  `Cslib.Crypto.Protocols.HDWallet.decHDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.hdZeroChainCodeDist`,
  `Cslib.Crypto.Protocols.HDWallet.hdTweakLenZeroDist`.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_zeroQuery_le`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedSiblingPredict_zeroQuery_le`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_constPkHardAdv_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_zeroQuery_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_dlogHardAdv_eq_one`,
  `Cslib.Crypto.Protocols.HDWallet.not_hardenedPredict_succWithin_withinQueries`.
* `Cslib.Crypto.Protocols.HDWallet.exists_computesOracleInTime_hdToPRFDistinguisher`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren_controlWithin_of_prfWithinTimeAndQueries`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren_indistinguishable_of_prfWithinTimeAndQueries`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren_advantage_le_of_prfWithinQueries`.
* `Cslib.Crypto.Protocols.HDWallet.advantage_hdZeroChainCodeDist_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_controlWithin_zeroChainCode`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_indistinguishable_zeroChainCode`,
  `Cslib.Crypto.Protocols.HDWallet.advantage_hdTweakLenZeroDist_eq`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_controlWithin_tweakLenZero`,
  `Cslib.Crypto.Protocols.HDWallet.not_hdRealChildren_indistinguishable_tweakLenZero`.

## References

* Original concrete security, finite-control transfers, and separation witnesses extending
  `CslibFrontier.Crypto.Protocols.HDWallet`.
-/

public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Hardened ROM Concrete Bounds and Query Separations -/

section HardenedSharpness

private theorem eval_runLog_zeroQuery_log_nil {Query R α : Type}
    {A : ProbOracleComp (fun _ : Query => R) α} (hA : A.IsQueryBounded 0) (O : Query → ProbComp R)
    {a : α} {log : List (Query × R)} (hmem : (a, log) ∈ (ProbComp.eval (A.runLog O)).support) :
    log = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hA.length_runLog_le O (a, log) hmem))

private theorem succProbability_hitGame_zeroQuery {q : ℕ} {C Idx α : Type} [NeZero q]
    [Finite C] [Finite Idx] [Nonempty C]
    (adv : (HardQuery q C Idx → TweakOut q C) →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) α)
    (h0 : ∀ H, (adv H).IsQueryBounded 0) (target : HardQuery q C Idx) (game : ProbComp Bool)
    (hgame : ∀ [Fintype C] [Fintype Idx],
      open Classical in
      ProbComp.eval game = (PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)).bind
        fun H => (ProbComp.eval ((adv H).runLog fun r => pure (H r))).bind
          fun ⟨_, log⟩ => PMF.pure (decide (target ∈ log.map Prod.fst))) :
    Game.succProbability (ProbComp.eval game) = 0 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Idx := Fintype.ofFinite Idx
  rw [Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_zero, PMF.apply_eq_zero_iff]
  intro hb
  rw [hgame] at hb
  supp_cases hb with ⟨H, _, hH⟩
  rcases hH with ⟨hlog, heq⟩
  have hnil := eval_runLog_zeroQuery_log_nil (h0 H) (fun r => pure (H r)) hlog
  simp [hnil] at heq

/-- Any `0`-query adversary has hit probability `0` in `hardenedPredictHitGame`. -/
theorem succProbability_hardenedPredictHitGame_zeroQuery {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : (adv (toExtPubKey g xprv) i).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i adv)) = 0 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_hitGame_zeroQuery (fun _ => adv (toExtPubKey g xprv) i) (fun _ => h0)
    ⟨xprv.sk, xprv.chainCode, i⟩ (hardenedPredictHitGame g xprv i adv)
    fun [Fintype C] [Fintype Idx] => ?_
  simp only [hardenedPredictHitGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- **Unconditional `0`-query hardened unpredictability bound:** without querying the hardened
oracle, any adversary (of unbounded local runtime) predicts `(toExtPubKey g (ckdPrivHardened H xprv
i)).pk` with probability at most `1 / q`. -/
theorem succProbability_hardenedPredict_zeroQuery_le {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : (adv (toExtPubKey g xprv) i).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) ≤ 1 / q := by
  simpa only [succProbability_hardenedPredictHitGame_zeroQuery g xprv i adv h0, zero_add] using
    succProbability_hardenedPredict_le_hit g hg xprv i adv

/-- Any `0`-query sibling-key adversary has hit probability `0` in `hardenedSiblingPredictHitGame`.
-/
theorem succProbability_hardenedSiblingPredictHitGame_zeroQuery {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] (g : G) (xprv : ExtPrivKey q C) (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : ∀ childI, (adv (toExtPubKey g xprv) i j childI).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictHitGame g xprv i j adv)) = 0 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_hitGame_zeroQuery
    (fun H => adv (toExtPubKey g xprv) i j
      (ckdPrivHardened (fun sk cc idx => H ⟨sk, cc, idx⟩) xprv i))
    (fun _ => h0 _) ⟨xprv.sk, xprv.chainCode, j⟩
    (hardenedSiblingPredictHitGame g xprv i j adv)
    fun [Fintype C] [Fintype Idx] => ?_
  simp only [hardenedSiblingPredictHitGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- Even with a leaked hardened sibling `ckdPrivHardened H xprv i` (`i ≠ j`), any `0`-query
adversary succeeds in `hardenedSiblingPredictGame` with probability at most `1 / q`. -/
theorem succProbability_hardenedSiblingPredict_zeroQuery_le {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) {i j : Idx} (hne : i ≠ j)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G)
    (h0 : ∀ childI, (adv (toExtPubKey g xprv) i j childI).IsQueryBounded 0) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j adv)) ≤ 1 / q := by
  simpa only [succProbability_hardenedSiblingPredictHitGame_zeroQuery g xprv i j adv h0,
    zero_add] using succProbability_hardenedSiblingPredict_le_hit g hg xprv hne adv

/-- Explicit `0`-query witness returning `xpub.pk`, matching the `1 / q` hardened prediction bound
with exact equality (and collapsing to `1` when `q = 1`). -/
@[expose] def constPkHardAdv {q : ℕ} {G C Idx : Type} :
    ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
  fun xpub _ => pure xpub.pk

/-- `constPkHardAdv` makes `0` external queries. -/
theorem isQueryBounded_constPkHardAdv {q : ℕ} {G C Idx : Type} (xpub : ExtPubKey G C) (i : Idx) :
    (constPkHardAdv (q := q) xpub i).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

private theorem tweakOut_delta_zero_prob {q : ℕ} {G C : Type} [NeZero q] [SMul (ZMod q) G]
    [Fintype C] [Nonempty C] (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (sk : ZMod q) :
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
      PMF.pure (decide (sk • g = (sk + v.delta) • g))) true = (q : ℝ≥0∞)⁻¹ := by
  classical
  have hiff (v : TweakOut q C) : (sk • g = (sk + v.delta) • g) ↔ v.delta = 0 :=
    ⟨fun h => by
      have h1 : sk + v.delta = sk + 0 := by simpa using (hg h).symm
      exact add_left_cancel h1,
     fun h => by simp [h]⟩
  have hdelta : (PMF.uniformOfFintype (TweakOut q C)).map TweakOut.delta =
      PMF.uniformOfFintype (ZMod q) := by
    let e : TweakOut q C ≃ ZMod q × C :=
      { toFun := fun v => (v.delta, v.chainCode)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun (_, _) => rfl }
    rw [← PMF.uniformOfFintype_prod_map_fst (α := ZMod q) (β := C)]
    relabel_uniform e
  have hrew : ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide (sk • g = (sk + v.delta) • g))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun d => PMF.pure (decide (d = 0)) := by
    rw [← hdelta, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure (decide_eq_decide.mpr (hiff v)))
  rw [hrew, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]

private theorem succProbability_constPk_eval_eq {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (k : Idx) (game : ProbComp Bool)
    (hgame : ∀ [Fintype C] [Fintype Idx] [Nonempty C] [DecidableEq (HardQuery q C Idx)],
      open Classical in
      ProbComp.eval game =
        (PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)).bind fun H =>
          PMF.pure (decide (xprv.sk • g =
            (xprv.sk + (H ⟨xprv.sk, xprv.chainCode, k⟩).delta) • g))) :
    Game.succProbability (ProbComp.eval game) = 1 / q := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Idx := Fintype.ofFinite Idx
  let : Nonempty C := ⟨xprv.chainCode⟩
  rw [Game.succProbability_eq_iff_apply_true_eq]
  have hsub : ProbComp.eval game =
      (PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        PMF.pure (decide (xprv.sk • g = (xprv.sk + v.delta) • g)) := by
    rw [← PMF.uniformOfFintype_pi_map_eval
      (π := fun _ : HardQuery q C Idx => TweakOut q C) ⟨xprv.sk, xprv.chainCode, k⟩,
      PMF.bind_map]
    exact hgame
  rw [hsub, tweakOut_delta_zero_prob g hg xprv.sk, one_div,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne q)), ENNReal.coe_natCast]

/-- **Sharp `0`-query bound (`= 1 / q`):** `constPkHardAdv` achieves exact success probability
`1 / q` in `hardenedPredictGame` (collapsing to `1` when `q = 1`). -/
theorem succProbability_hardenedPredict_constPkHardAdv_eq {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i constPkHardAdv)) =
      1 / q := by
  refine succProbability_constPk_eval_eq g hg xprv i _ fun [Fintype C] [Fintype Idx] _ _ => ?_
  simp only [hardenedPredictGame, constPkHardAdv, toExtPubKey, ckdPrivHardened,
    ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- `constPkHardAdv` also achieves exact success probability `1 / q` in
`hardenedSiblingPredictGame`. -/
theorem succProbability_hardenedSiblingPredict_constPkHardAdv_eq {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i j : Idx) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j
        fun xpub _ _ _ => constPkHardAdv xpub j)) = 1 / q := by
  refine succProbability_constPk_eval_eq g hg xprv j _ fun [Fintype C] [Fintype Idx] _ _ => ?_
  simp only [hardenedSiblingPredictGame, constPkHardAdv, toExtPubKey, ckdPrivHardened,
    ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- Concrete `0`-query `Game.SuccWithin` refutation: no `IsQueryBounded 0` hardened prediction
bound can stay strictly below `1 / q`. -/
theorem not_hardenedPredict_zeroQuery_succWithin_of_lt {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx) {ε : ℕ → ℕ → ℝ≥0} {n Q : ℕ}
    (hlt : ε n Q < 1 / (q : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound) ε := by
  refine Game.SuccWithin.not_of_lt n Q (fun _ => constPkHardAdv)
    (fun _ xpub idx => (isQueryBounded_constPkHardAdv xpub idx).mono (Nat.zero_le Q)) ?_
  simpa only [succProbability_hardenedPredict_constPkHardAdv_eq g hg xprv i] using hlt

/-- Refutes any `Game.SuccWithin` hardened prediction bound strictly below `1 / q` for an
abstract admissibility predicate `Within` whenever `Within n r` admits `constPkHardAdv` (`hw`). -/
theorem not_hardenedPredict_succWithin_of_lt {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] {Resource : Type*}
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    (Within : ℕ → Resource →
      (ℕ → ExtPubKey G C → Idx →
        ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r fun _ => constPkHardAdv) (hlt : ε n r < 1 / (q : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (fun _ => constPkHardAdv) hw
    (hlt.trans_eq (succProbability_hardenedPredict_constPkHardAdv_eq g hg xprv i).symm)

/-- Explicit `1`-query unbounded-time discrete-log adversary in the query ROM: finds a scalar `s`
with `s • g = xpub.pk`, queries `H ⟨s, xpub.chainCode, idx⟩`, and outputs `(s + out.delta) • g`.
-/
@[expose] noncomputable def dlogHardAdv {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G] (g : G) :
    ExtPubKey G C → Idx → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G :=
  fun xpub idx =>
    open Classical in
    let s := Classical.epsilon (fun sk : ZMod q => sk • g = xpub.pk)
    do
      let out ← ProbOracleComp.query ⟨s, xpub.chainCode, idx⟩
      return (s + out.delta) • g

/-- `dlogHardAdv g` makes at most `1` external oracle query. -/
theorem isQueryBounded_dlogHardAdv {q : ℕ} {G C Idx : Type} [SMul (ZMod q) G] (g : G)
    (xpub : ExtPubKey G C) (i : Idx) :
    (dlogHardAdv (q := q) (C := C) g xpub i).IsQueryBounded 1 := by
  simpa only [dlogHardAdv, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem epsilon_smul_eq {q : ℕ} {G : Type} [SMul (ZMod q) G]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g) (sk : ZMod q) :
    open Classical in Classical.epsilon (fun s : ZMod q => s • g = sk • g) = sk := by
  classical
  exact hg (Classical.epsilon_spec (p := fun s : ZMod q => s • g = sk • g) ⟨sk, rfl⟩)

/-- Under injective scalar multiplication, `dlogHardAdv g` hits `⟨xprv.sk, xprv.chainCode, i⟩`
with probability `1` in a single query. -/
theorem succProbability_hardenedPredictHitGame_dlogHardAdv_eq_one {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i (dlogHardAdv g))) =
      1 := by
  classical
  rw [Game.succProbability_eq_one_iff]
  have hs := epsilon_smul_eq g hg xprv.sk
  simp only [hardenedPredictHitGame, dlogHardAdv, toExtPubKey, hs, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, map_pure, bind_pure_comp, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, List.nil_append, ProbComp.eval_uniform, ProbComp.eval_map]
  rw [show (fun a : HardQuery q C Idx → TweakOut q C =>
      decide (∃ x, (HardQuery.mk xprv.sk xprv.chainCode i, x) ∈
        [(HardQuery.mk xprv.sk xprv.chainCode i, a (HardQuery.mk xprv.sk xprv.chainCode i))])) =
      fun _ => true from
    funext fun _ => decide_eq_true ⟨_, List.mem_singleton.mpr rfl⟩]
  exact PMF.map_const _ true

private theorem succProbability_dlogHardAdv_eq_one {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx] [Nonempty C]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (k : Idx) (game : ProbComp Bool)
    (hgame : ∀ [Fintype C] [Fintype Idx] [DecidableEq (HardQuery q C Idx)],
      open Classical in
      ProbComp.eval game = (PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)).bind
        fun H => (ProbComp.eval ((dlogHardAdv g (toExtPubKey g xprv) k).runLog
          fun r => pure (H r))).bind fun a =>
            PMF.pure (decide (a.1 =
              (toExtPubKey g (ckdPrivHardened (fun s c idx => H ⟨s, c, idx⟩) xprv k)).pk))) :
    Game.succProbability (ProbComp.eval game) = 1 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let : Fintype Idx := Fintype.ofFinite Idx
  rw [Game.succProbability_eq_one_iff, hgame]
  have hs := epsilon_smul_eq g hg xprv.sk
  simp only [dlogHardAdv, toExtPubKey, ckdPrivHardened, hs, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, map_pure, bind_pure_comp, ProbComp.eval_pure, PMF.pure_bind,
    decide_true]
  exact PMF.bind_const _ (PMF.pure true)

/-- **Unbounded-time `1`-query break (`= 1`):** `dlogHardAdv g` wins `hardenedPredictGame` with
exact probability `1` for every `q ≥ 1`. -/
theorem succProbability_hardenedPredict_dlogHardAdv_eq_one {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i (dlogHardAdv g))) = 1 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_dlogHardAdv_eq_one g hg xprv i _ fun [Fintype C] [Fintype Idx] _ => ?_
  simp only [hardenedPredictGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- `dlogHardAdv g` also breaks `hardenedSiblingPredictGame` in `1` query with probability `1`. -/
theorem succProbability_hardenedSiblingPredict_dlogHardAdv_eq_one {q : ℕ} {G C Idx : Type}
    [NeZero q] [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i j : Idx) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j
      fun xpub _ _ _ => dlogHardAdv g xpub j)) = 1 := by
  let : Nonempty C := ⟨xprv.chainCode⟩
  refine succProbability_dlogHardAdv_eq_one g hg xprv j _ fun [Fintype C] [Fintype Idx] _ => ?_
  simp only [hardenedSiblingPredictGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  exact congrArg₂ PMF.bind
    (congrArg₂ (@PMF.uniformOfFintype _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) rfl

/-- Query-only ROM bounds allowing `1 ≤ Q` queries cannot give `< 1` hardened prediction
security without a computational discrete-log assumption: `dlogHardAdv g` refutes every `< 1`
bound. -/
theorem not_hardenedPredict_succWithin_withinQueries {q : ℕ} {G C Idx : Type} [NeZero q]
    [SMul (ZMod q) G] [Finite C] [Finite Idx]
    (g : G) (hg : Function.Injective fun s : ZMod q => s • g)
    (xprv : ExtPrivKey q C) (i : Idx)
    {ε : ℕ → ℕ → ℝ≥0} {n Q : ℕ} (hQ : 1 ≤ Q) (hlt : ε n Q < 1) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → ExtPubKey G C → Idx →
          ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) G) m =>
          ProbComp.eval (hardenedPredictGame g xprv i (A m)))
        (fun _ bound A => ∀ m xpub idx, (A m xpub idx).IsQueryBounded bound) ε := by
  refine Game.SuccWithin.not_of_lt n Q (fun _ => dlogHardAdv g)
    (fun _ xpub idx => (isQueryBounded_dlogHardAdv g xpub idx).mono hQ) ?_
  simpa only [succProbability_hardenedPredict_dlogHardAdv_eq_one g hg xprv i] using hlt

end HardenedSharpness

/-! ### 2. Multi-Child PRF Concrete Bounds, Time Compilation, and Finite-Control Transfer -/

section MultiChildConcrete

/-- Modular tweak-rounding error term `(numChildren : ℝ≥0) * (order / 2 ^ tweakLen)` for
`hdRealChildren` vs `hdIdealChildren`. -/
noncomputable abbrev hdMultiChildRoundingError (numChildren order tweakLen : ℕ) : ℝ≥0 :=
  (numChildren : ℝ≥0) * ((order : ℝ≥0) / 2 ^ tweakLen)

/-- Total concrete `ℝ≥0` distinguishing error between `hdRealChildren` and `hdIdealChildren` under
concrete PRF advantage `εPRF`. -/
noncomputable abbrev hdMultiChildError (numChildren order tweakLen : ℕ) (εPRF : ℝ≥0) :
    ℝ≥0 :=
  εPRF + hdMultiChildRoundingError numChildren order tweakLen

private theorem exists_prefix_computesOracleInTime_hdToPRFDistinguisher
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
      encUnary (encList encBits)) :
    ∃ (prefixProg : ℕ → FunctionOracleComp Unit (ℕ × List Bool))
      (tp outBound : ℕ → ℕ),
      PolynomiallyBounded tp ∧ Monotone tp ∧ PolynomiallyBounded outBound ∧
        ComputesOracleInTimeOn (Operation := Unit) encUnary (encProd encUnary encBits) tp
          prefixProg ∧
        (∀ n (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' p,
          (p, s') ∈ (ProbOracleComp.runWith oracle (prefixProg n) s).support →
            p.1 = n ∧ (encProd encUnary encBits p).length ≤ outBound n) ∧
        (∀ (A : Crypto.Distinguisher) (n : ℕ) (aux : List Bool),
          hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n aux = do
            let p ← prefixProg n
            ProbOracleComp.sample (A p.1 p.2)) := by
  obtain ⟨prefixProg, hprefPPT, _, hp1, hdecomp⟩ := exists_hdToPRFPrefix_isOraclePPTOn F desc bound
    tweakLen ccLen idxLen ℓ indices hdesc hbound htweak hcc hidx
  obtain ⟨tp₀, htp₀, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hprefPPT
  obtain ⟨c, d, hle⟩ := htp₀.exists_le
  let tp : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have htp : PolynomiallyBounded tp := by
    dsimp only [tp]
    fun_prop
  have hmono : Monotone tp := fun a b hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have hcomp' : ComputesOracleInTimeOn (Operation := Unit) encUnary (encProd encUnary encBits) tp
      prefixProg :=
    hcomp.mono fun n => by simpa only [tp, encUnary_apply, List.length_replicate] using hle n
  refine ⟨prefixProg, tp, tp, htp, hmono, htp, hcomp', fun n State oracle s s' p hp =>
    ⟨hp1 n State oracle s s' p hp, hcomp'.length_le n oracle s s' hp⟩, hdecomp⟩

private theorem computesOracleInTime_hdToPRF_of_prefix
    {F : PrimeOrderGroupFamily} {desc : ℕ → F.Desc} {bound tweakLen ccLen idxLen ℓ : ℕ → ℕ}
    {indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)}
    {prefixProg : ℕ → FunctionOracleComp Unit (ℕ × List Bool)}
    {tp outBound : ℕ → ℕ} (htp : PolynomiallyBounded tp) (hmono : Monotone tp)
    (hcomp : ComputesOracleInTimeOn (Operation := Unit) encUnary (encProd encUnary encBits) tp
      prefixProg)
    (hlen : ∀ n (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s s' p,
      (p, s') ∈ (ProbOracleComp.runWith oracle (prefixProg n) s).support →
        p.1 = n ∧ (encProd encUnary encBits p).length ≤ outBound n)
    (hdecomp : ∀ (A : Crypto.Distinguisher) (n : ℕ) (aux : List Bool),
      hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n aux = do
        let p ← prefixProg n
        ProbOracleComp.sample (A p.1 p.2)) :
    ∃ overhead : ℕ → ℕ, PolynomiallyBounded overhead ∧
      ∀ (A : Crypto.Distinguisher) (tA : ℕ × List Bool → ℕ) (T' : ℕ → ℕ),
        ComputesInTimeOn (encProd encUnary encBits) encBool tA (fun x => A x.1 x.2) →
        (∀ n (p : ℕ × List Bool), p.1 = n → (encProd encUnary encBits p).length ≤ outBound n →
          tA p ≤ T' n) →
        ComputesOracleInTime encBool (fun n m => overhead (n + m) + T' n)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  have hfst : ComputableInPolyTime (fun x : ℕ × List Bool => x.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  obtain ⟨tf, _, htf, _, hcompF⟩ := hfst.exists_bounds
  obtain ⟨cf, df, hlef⟩ := polynomiallyBounded_iff_le.mp htf
  let overhead : ℕ → ℕ := fun u => 2 * (2 * (cf * (2 * u + 4) ^ df) + tp u + 4) + 4
  have hover : PolynomiallyBounded overhead := by
    dsimp only [overhead]
    fun_prop
  refine ⟨overhead, hover, fun A tA T' hA hT' => ?_⟩
  have hfstT := hcomp.preprocess hcompF
  have hcomb := hfstT.bind_sample_right hA (t₂' := fun x : ℕ × List Bool => T' x.1)
    fun x State oracle s s' p hp => by
      have hpx := hlen x.1 State oracle s s' p hp
      exact hT' x.1 p hpx.1 hpx.2
  refine (hcomb.mono fun x => ?_).congr fun x State oracle s => ?_
  · have hlenX : (encProd encUnary encBits x).length + 1 ≤ 2 * (x.1 + x.2.length) + 4 := by enc_len
    have htfX := (hlef _).trans (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left hlenX df))
    have htpX := hmono (Nat.le_add_right x.1 x.2.length)
    dsimp only [overhead]
    omega
  · exact congrArg (fun p => ProbOracleComp.runWith oracle p s) (hdecomp A x.1 x.2).symm

/-- **Adversary-independent halting runtime compilation:** extracts polynomially bounded
`overhead` and `outBound` (depending only on `F, desc, bound, tweakLen, ccLen, idxLen, ℓ, indices`)
so that every halting closed distinguisher `A` compiles to a halting `hdToPRFDistinguisher`
realization within `overhead (n + m) + stepEnvelope (TA n) (outBound n)`. -/
theorem exists_computesOracleInTime_hdToPRFDistinguisher
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
      encUnary (encList encBits)) :
    ∃ overhead outBound : ℕ → ℕ,
      PolynomiallyBounded overhead ∧ PolynomiallyBounded outBound ∧
        ∀ (A : Crypto.Distinguisher) (TA : ℕ → ℕ → ℕ), ComputesInTime encBool TA A →
          ComputesOracleInTime encBool
            (fun n m => overhead (n + m) + stepEnvelope (TA n) (outBound n))
            (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  obtain ⟨prefixProg, tp, outBound, htp, hmono, hout, hcomp, hlen, hdecomp⟩ :=
    exists_prefix_computesOracleInTime_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ
      indices hdesc hbound htweak hcc hidx
  obtain ⟨overhead, hover, hcompile⟩ :=
    computesOracleInTime_hdToPRF_of_prefix htp hmono hcomp hlen hdecomp
  refine ⟨overhead, outBound, hover, hout, fun A TA hA =>
    hcompile A (fun x => TA x.1 x.2.length) (fun n => stepEnvelope (TA n) (outBound n)) hA.on
      fun n p hp1 hplen => ?_⟩
  have hp2 : p.2.length ≤ outBound n :=
    (Turing.MultiTapeTM.length_le_encProd_right encUnary encBits p).trans hplen
  rw [hp1]
  exact le_stepEnvelope (TA n) hp2

/-- **Concrete finite-control multi-child transfer:** lifts any concrete PRF bound `εPRF` against
`Game.WithinTimeAndQueries encBool` into a concrete `WithinDistinguisherControl` bound between
`hdRealChildren` and `hdIdealChildren`, with adversary-independent polynomially bounded
`overhead` and `outBound`. -/
theorem hdRealChildren_controlWithin_of_prfWithinTimeAndQueries
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_pt : ComputableInPolyTime bound encUnary encUnary)
    (htweak_pt : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc_pt : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx_pt : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hbound : ∀ n (x : F.Carrier (desc n)), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ n key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n) :
    ∃ overhead outBound : ℕ → ℕ,
      PolynomiallyBounded overhead ∧ PolynomiallyBounded outBound ∧
        ∀ {εPRF : ℕ → ℕ × ℕ → ℝ≥0},
          Game.IndistinguishableWithin
            (fun D m => ProbComp.eval
              (prfRealGame (fun k => (2 * bound k + 1) + idxLen k) family D m))
            (fun D m => ProbComp.eval
              (prfIdealGame (fun k => (2 * bound k + 1) + idxLen k)
                (fun k => tweakLen k + ccLen k) D m))
            (Game.WithinTimeAndQueries encBool) εPRF →
          Game.IndistinguishableWithin
            (fun A n => distinguishingGame
              (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
            (fun A n => distinguishingGame
              (hdIdealChildren F desc ccLen ℓ n) (A n))
            WithinDistinguisherControl
            (fun n B => hdMultiChildError (ℓ n) (F.order (desc n)) (tweakLen n)
              (εPRF n (overhead n + stepEnvelope B.profile (outBound n), ℓ n))) := by
  obtain ⟨prefixProg, tp, outBound, htp, hmono, hout, hcomp, hlenPref, hdecomp⟩ :=
    exists_prefix_computesOracleInTime_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ
      indices hdesc hbound_pt htweak_pt hcc_pt hidx_pt
  obtain ⟨overhead, hover, hcompile⟩ :=
    computesOracleInTime_hdToPRF_of_prefix htp hmono hcomp hlenPref hdecomp
  refine ⟨overhead, outBound, hover, hout, fun {εPRF} hPRF n B A hW => ?_⟩
  have hOracleTime := hcompile A (fun x => B.profile (encProd encUnary encBits x).length)
    (fun m => stepEnvelope B.profile (outBound m)) hW.computesInTimeOn
    fun _ _ _ hplen => le_stepEnvelope B.profile hplen
  have hWithin : Game.WithinTimeAndQueries encBool n
      (overhead n + stepEnvelope B.profile (outBound n), ℓ n)
      (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) :=
    ⟨Game.withinOracleTime_iff.mpr ⟨_, by simp, hOracleTime⟩,
      isQueryBounded_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n []⟩
  have hAdv := advantage_hdMultiChild_le F desc bound tweakLen ccLen idxLen ℓ family indices A n
    (hbound n) (hlen n)
  exact hAdv.trans (add_le_add (hPRF n _ _ hWithin) le_rfl)

/-- **Concrete-to-asymptotic recovery:** if `family` meets concrete
`Game.WithinTimeAndQueries encBool` PRF security whose error surface is negligible along all
polynomial `(T, Q)` schedules, and `hdMultiChildRoundingError` is negligible, then
`hdRealChildren` and `hdIdealChildren` are `ComputationallyIndistinguishable`. -/
theorem hdRealChildren_indistinguishable_of_prfWithinTimeAndQueries
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_pt : ComputableInPolyTime bound encUnary encUnary)
    (htweak_pt : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc_pt : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx_pt : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hbound : ∀ n (x : F.Carrier (desc n)), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ n key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n)
    {εPRF : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D m => ProbComp.eval
        (prfRealGame (fun k => (2 * bound k + 1) + idxLen k) family D m))
      (fun D m => ProbComp.eval
        (prfIdealGame (fun k => (2 * bound k + 1) + idxLen k)
          (fun k => tweakLen k + ccLen k) D m))
      (Game.WithinTimeAndQueries encBool) εPRF)
    (hnegPRF : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => εPRF n (T n, Q n))
    (hnegRound : Negligible fun n =>
      hdMultiChildRoundingError (ℓ n) (F.order (desc n)) (tweakLen n)) :
    ComputationallyIndistinguishable
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
      (hdIdealChildren F desc ccLen ℓ) := by
  obtain ⟨_, e, _, ⟨c, hc⟩⟩ := hidx_pt.exists_degree
  have hℓ : PolynomiallyBounded ℓ := polynomiallyBounded_iff_le.mpr ⟨c, e, fun n => by
    have hlenL : ℓ n ≤ (encList encBits
        (List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))).length := by
      simpa only [List.length_ofFn] using
        length_le_length_encList encBits
          (List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i))
    have hc' := hc n
    simp only [encUnary_apply, List.length_replicate] at hc'
    exact hlenL.trans hc'⟩
  obtain ⟨overhead, outBound, hover, hout, htrans⟩ :=
    hdRealChildren_controlWithin_of_prfWithinTimeAndQueries F desc bound tweakLen ccLen idxLen ℓ
      family indices hdesc hbound_pt htweak_pt hcc_pt hidx_pt hbound hlen
  refine indistinguishable_of_controlWithin (htrans hPRF) fun B hB => ?_
  have hT : PolynomiallyBounded fun n => overhead n + stepEnvelope B.profile (outBound n) :=
    hover.add ((polynomiallyBounded_stepEnvelope hB).comp hout)
  exact (hnegPRF _ _ hT hℓ).add hnegRound

/-- **Concrete query-bounded multi-child transfer:** if `family` achieves concrete
`Game.WithinQueries` PRF advantage `εPRF`, then any distinguisher `A` (regardless of runtime) has
advantage at most `hdMultiChildError (ℓ n) (F.order (desc n)) (tweakLen n) (εPRF n (ℓ n))`. -/
theorem hdRealChildren_advantage_le_of_prfWithinQueries
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query, key.length = n →
      query.length = (2 * bound n + 1) + idxLen n →
      (family key query).length ≤ tweakLen n + ccLen n)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D m => ProbComp.eval
        (prfRealGame (fun k => (2 * bound k + 1) + idxLen k) family D m))
      (fun D m => ProbComp.eval
        (prfIdealGame (fun k => (2 * bound k + 1) + idxLen k)
          (fun k => tweakLen k + ccLen k) D m))
      Game.WithinQueries εPRF) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
      hdMultiChildError (ℓ n) (F.order (desc n)) (tweakLen n) (εPRF n (ℓ n)) := by
  have hAdv := advantage_hdMultiChild_le F desc bound tweakLen ccLen idxLen ℓ family indices A n
    hbound hlen
  have hQ : Game.WithinQueries n (ℓ n)
      (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) :=
    isQueryBounded_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A n []
  exact hAdv.trans (add_le_add (hPRF n (ℓ n) _ hQ) le_rfl)

end MultiChildConcrete

/-! ### 3. Word-Level Multi-Child Concrete Breaks and Separations -/

section WordSeparations

/-- Total polynomial-time decoder for `encHDChildWord`. -/
def decHDChildWord : Decoder encHDChildWord :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.pkWord, c.chainCode))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Total polynomial-time decoder for `encHDMultiChildSample`. -/
def decHDMultiChildSample : Decoder encHDMultiChildSample :=
  (Decoder.pair Decoder.bits (Decoder.list decHDChildWord)).map
    (fun p => ⟨p.1, p.2⟩) (fun s => (s.parentPk, s.children))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

private theorem isPPT_decodeTest (pred : ℕ → HDMultiChildSample → Bool)
    (hpred : ComputableInPolyTime (fun p : ℕ × HDMultiChildSample => pred p.1 p.2)
      (encProd encUnary encHDMultiChildSample) encBool) :
    IsPPT encBool (fun n w => pure (pred n (decHDMultiChildSample.decode w))) := by
  have hdec : ComputableInPolyTime decHDMultiChildSample.decode encBits encHDMultiChildSample :=
    decHDMultiChildSample.computableInPolyTime
  realize_ppt

/-- Concrete PPT word distinguisher testing whether the first child's chain code is all-zero
(`List.replicate (ccLen n) false`). Breaks zero-chain-code / constant PRF families. -/
@[expose] def hdZeroChainCodeDist (ccLen : ℕ → ℕ) : Crypto.Distinguisher := fun n w =>
  pure (let s := decHDMultiChildSample.decode w
    decide (0 < s.children.length ∧
      (s.children.headD ⟨[], []⟩).chainCode = List.replicate (ccLen n) false))

/-- `hdZeroChainCodeDist ccLen` is uniform strict PPT whenever `ccLen` is unary-polytime. -/
theorem isPPT_hdZeroChainCodeDist {ccLen : ℕ → ℕ}
    (hcc : ComputableInPolyTime ccLen encUnary encUnary) :
    IsPPT encBool (hdZeroChainCodeDist ccLen) := by
  refine isPPT_decodeTest
    (fun n s => decide (0 < s.children.length ∧
      (s.children.headD ⟨[], []⟩).chainCode = List.replicate (ccLen n) false)) ?_
  have hrep : ComputableInPolyTime (fun n => List.replicate (ccLen n) false) encUnary encBits := by
    realize_ppt
  have hhead : ComputableInPolyTime (fun l : List HDChildWord => l.headD ⟨[], []⟩)
      (encList encHDChildWord) encHDChildWord :=
    ComputableInPolyTime.headD (encA := encHDChildWord) ⟨[], []⟩
  realize_ppt

private theorem headD_ofFn_pos {α : Type*} (d : α) {k : ℕ} (hk : 1 ≤ k) (f : Fin k → α) :
    (List.ofFn f).headD d = f ⟨0, hk⟩ := by
  rcases k with _ | m
  · omega
  · simp [List.ofFn_succ]

private theorem distinguishingGame_hdRealChildren_pure_true (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) (D : List Bool → ProbComp Bool)
    (hD : ∀ (skNat : ℕ) (cc : List Bool), cc.length = n →
      let d := desc n
      let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
      let xpub : ExtPubKey (F.Carrier d) (List Bool) := ⟨pk, cc⟩
      let children := List.ofFn fun i : Fin (ℓ n) =>
        let ch := ckdPub (F.generator d) (hdPRFTweak F (bound n) (tweakLen n) family d) xpub
          (List.ofFn (indices n i))
        HDChildWord.mk (F.encode d ch.pk) ch.chainCode
      ProbComp.eval (D (encHDMultiChildSample ⟨F.encode d pk, children⟩)) = PMF.pure true) :
    distinguishingGame (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) D =
      PMF.pure true := by
  rw [distinguishingGame_eq_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw => ?_
  supp_cases hw [hdRealChildren] with ⟨skNat, -, cc, hcc, rfl⟩
  rw [BitString.eval_sampleList] at hcc
  exact hD skNat cc (BitString.length_of_mem_support_uniformList hcc)

private theorem distinguishingGame_hdIdealChildren_head_eq (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (ccLen ℓ : ℕ → ℕ) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (D : List Bool → ProbComp Bool) (single : ℕ → HDChildWord → PMF Bool) (p : ℝ≥0∞)
    (hfactor : ∀ (skNat : ℕ) (children : Fin (ℓ n) → HDChildWord),
      ProbComp.eval (D (encHDMultiChildSample
        ⟨F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)),
          List.ofFn children⟩)) = single skNat (children ⟨0, hℓ⟩))
    (hsingle : ∀ skNat : ℕ,
      (((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
        (BitString.uniformList (ccLen n)).map fun randCC =>
          HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC).bind
        (single skNat)) true = p) :
    (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) D) true = p := by
  rw [distinguishingGame_eq_bind, hdIdealChildren]
  change (PMF.bind (PMF.bind _ _) _) true = _
  rw [PMF.bind_bind]
  have hconst : ∀ skNat : ℕ,
      ((PMF.iid
        ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
          (BitString.uniformList (ccLen n)).map fun randCC =>
            HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC) (ℓ n)).map
        fun children => encHDMultiChildSample
          ⟨F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)),
            List.ofFn children⟩).bind
        (fun w => ProbComp.eval (D w)) true = p := by
    intro skNat
    rw [PMF.bind_map]
    have hf : ((fun w => ProbComp.eval (D w)) ∘ fun children : Fin (ℓ n) → HDChildWord =>
        encHDMultiChildSample
          ⟨F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)),
            List.ofFn children⟩) =
        single skNat ∘ fun children => children ⟨0, hℓ⟩ :=
      funext fun children => hfactor skNat children
    rw [hf, ← PMF.bind_map, Probability.PMF.iid_map_eval _ ⟨0, hℓ⟩]
    exact hsingle skNat
  simp only [PMF.bind_apply, hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem advantage_pure_true_ideal_prob {gReal gIdeal : Game} {p : ℝ≥0}
    (hreal : gReal = PMF.pure true) (hideal : gIdeal true = (p : ℝ≥0∞)) (hp : p ≤ 1) :
    Game.advantage gReal gIdeal = 1 - p := by
  have hs1 : gReal.succProbability = 1 := Game.succProbability_eq_one_iff.mpr hreal
  have hs2 : gIdeal.succProbability = p :=
    Game.succProbability_eq_iff_apply_true_eq.mpr hideal
  rw [Game.advantage, hs1, hs2, NNReal.nnDist_eq, tsub_eq_zero_of_le hp, max_eq_left zero_le]

/-- Exact concrete distinguishing advantage of `hdZeroChainCodeDist ccLen` against any `family`
whose `tweakLen`-dropped child-0 output is all-zero (`1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹`). -/
theorem advantage_hdZeroChainCodeDist_eq (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (hzero : ∀ key query, key.length = n →
      (family key query).drop (tweakLen n) = List.replicate (ccLen n) false) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
        (hdZeroChainCodeDist ccLen n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdZeroChainCodeDist ccLen n)) =
      1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹ := by
  refine advantage_pure_true_ideal_prob ?_ ?_
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))
  · refine distinguishingGame_hdRealChildren_pure_true F desc bound tweakLen idxLen ℓ family
      indices n (hdZeroChainCodeDist ccLen n) fun skNat cc hccLen => ?_
    simp only [hdZeroChainCodeDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
      headD_ofFn_pos _ hℓ, ckdPub, hdPRFTweak, hzero cc _ hccLen, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨lt_of_lt_of_le Nat.zero_lt_one hℓ, trivial⟩)
  · refine distinguishingGame_hdIdealChildren_head_eq F desc ccLen ℓ n hℓ
      (hdZeroChainCodeDist ccLen n)
      (fun _ c => PMF.pure (decide (c.chainCode = List.replicate (ccLen n) false)))
      (((2 : ℝ≥0) ^ ccLen n)⁻¹ : ℝ≥0) (fun skNat children => ?_) (fun skNat => ?_)
    · simp only [hdZeroChainCodeDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
        headD_ofFn_pos _ hℓ, ProbComp.eval_pure, lt_of_lt_of_le Nat.zero_lt_one hℓ, true_and]
    · have hdropCC : ∀ a : ZMod (F.order (desc n)),
          ((PMF.map (fun randCC =>
              HDChildWord.mk (F.encode (desc n) (a • F.generator (desc n))) randCC)
            (BitString.uniformList (ccLen n))).bind fun c =>
              PMF.pure (decide (c.chainCode = List.replicate (ccLen n) false))) =
          (BitString.uniformList (ccLen n)).map fun randCC =>
            decide (randCC = List.replicate (ccLen n) false) := fun a => by
        rw [PMF.bind_map]
        rfl
      rw [PMF.bind_bind]
      simp_rw [hdropCC]
      rw [PMF.bind_const, BitString.uniformList, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply]
      have hpre : ((fun x => decide (List.ofFn x = List.replicate (ccLen n) false)) ⁻¹' {true}) =
          {fun _ : Fin (ccLen n) => false} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
        exact ⟨fun h => funext fun i => by simpa using congrArg (fun l : List Bool => l[i.val]?) h,
          fun h => by simp [h]⟩
      change (PMF.uniformOfFintype (BitString (ccLen n))).toOuterMeasure _ = _
      dsimp only [Function.comp_def]
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rfl

/-- Concrete `WithinDistinguisherControl` refutation under a zero-chain-code / degenerate PRF. -/
theorem not_hdRealChildren_controlWithin_zeroChainCode (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ} (hℓ : 1 ≤ ℓ n)
    (hzero : ∀ key query, key.length = n →
      (family key query).drop (tweakLen n) = List.replicate (ccLen n) false)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < 1 - ((2 : ℝ≥0) ^ ccLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => distinguishingGame
          (hdRealChildren F desc bound tweakLen idxLen ℓ family indices m) (A m))
        (fun A m => distinguishingGame (hdIdealChildren F desc ccLen ℓ m) (A m))
        WithinDistinguisherControl ε := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_hdZeroChainCodeDist hcc)
  intro hsec
  exact absurd
    ((advantage_hdZeroChainCodeDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n hℓ
      hzero).symm.trans_le (hsec n B₀ (hdZeroChainCodeDist ccLen) (hw n)))
    (not_le.mpr (hε B₀ hB₀))

/-- Asymptotic `ComputationallyIndistinguishable` refutation under zero-chain-code / degenerate
PRF outputs whenever `1 ≤ ℓ n` and `1 ≤ ccLen n` hold frequently. -/
theorem not_hdRealChildren_indistinguishable_zeroChainCode (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hzero : ∀ n key query, key.length = n →
      (family key query).drop (tweakLen n) = List.replicate (ccLen n) false)
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ 1 ≤ ccLen n) :
    ¬ ComputationallyIndistinguishable
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
        (hdIdealChildren F desc ccLen ℓ) := by
  intro hsec
  have hneg := hsec (hdZeroChainCodeDist ccLen) (isPPT_hdZeroChainCodeDist hcc)
  refine not_negligible_of_frequently_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) ?_ hneg
  refine hfreq.mono fun n ⟨hℓ, hccPos⟩ => ?_
  rw [advantage_hdZeroChainCodeDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n hℓ
    (hzero n)]
  have h2pow : (2 : ℝ≥0) ≤ 2 ^ ccLen n := by
    calc (2 : ℝ≥0) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ccLen n := pow_le_pow_right₀ (by norm_num) hccPos
  have hinv : ((2 : ℝ≥0) ^ ccLen n)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num) h2pow
  exact le_tsub_of_add_le_left
    ((add_le_add_left hinv (1 / 2)).trans_eq (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

/-- Explicit PPT distinguisher checking whether the first child public key equals the parent
public key (`s.children[0].pkWord = s.parentPk`). Breaks `tweakLen n = 0` for **every** PRF
family with exact advantage `1 - (F.order (desc n) : ℝ≥0)⁻¹`. -/
@[expose] def hdTweakLenZeroDist : Crypto.Distinguisher := fun _ w =>
  pure (let s := decHDMultiChildSample.decode w
    decide (0 < s.children.length ∧ (s.children.headD ⟨[], []⟩).pkWord = s.parentPk))

/-- `hdTweakLenZeroDist` is uniform strict PPT. -/
theorem isPPT_hdTweakLenZeroDist : IsPPT encBool hdTweakLenZeroDist := by
  refine isPPT_decodeTest
    (fun _ s => decide (0 < s.children.length ∧ (s.children.headD ⟨[], []⟩).pkWord = s.parentPk)) ?_
  have hhead : ComputableInPolyTime (fun l : List HDChildWord => l.headD ⟨[], []⟩)
      (encList encHDChildWord) encHDChildWord :=
    ComputableInPolyTime.headD (encA := encHDChildWord) ⟨[], []⟩
  realize_ppt

/-- **Exact `tweakLen = 0` break for EVERY `family`:** when `tweakLen n = 0` and `1 ≤ ℓ n`,
`hdPRFTweak` adds `0` tweak modulo `F.order (desc n)`, so `hdTweakLenZeroDist` achieves exact
advantage `1 - (F.order (desc n) : ℝ≥0)⁻¹` against every PRF `family`. -/
theorem advantage_hdTweakLenZeroDist_eq (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ)
    (htweak : tweakLen n = 0) (hℓ : 1 ≤ ℓ n) :
    Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n)
        (hdTweakLenZeroDist n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (hdTweakLenZeroDist n)) =
      1 - (F.order (desc n) : ℝ≥0)⁻¹ := by
  have : NeZero (F.order (desc n)) := ⟨(F.prime_order (desc n)).ne_zero⟩
  refine advantage_pure_true_ideal_prob ?_ ?_
    (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order (desc n)).one_lt.le))
  · refine distinguishingGame_hdRealChildren_pure_true F desc bound tweakLen idxLen ℓ family
      indices n (hdTweakLenZeroDist n) fun skNat _ _ => ?_
    simp only [hdTweakLenZeroDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
      headD_ofFn_pos _ hℓ, ckdPub, hdPRFTweak, htweak, List.take_zero, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true
      ⟨lt_of_lt_of_le Nat.zero_lt_one hℓ, by simp [Cslib.BitString.binaryValue]⟩)
  · refine distinguishingGame_hdIdealChildren_head_eq F desc ccLen ℓ n hℓ (hdTweakLenZeroDist n)
      (fun skNat c => PMF.pure (decide (c.pkWord =
        F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n)))))
      ((F.order (desc n) : ℝ≥0)⁻¹ : ℝ≥0) (fun skNat children => ?_) (fun skNat => ?_)
    · simp only [hdTweakLenZeroDist, decHDMultiChildSample.decode_enc, List.length_ofFn,
        headD_ofFn_pos _ hℓ, ProbComp.eval_pure, lt_of_lt_of_le Nat.zero_lt_one hℓ, true_and]
    · have hdrop : ((PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
          ((BitString.uniformList (ccLen n)).map fun randCC =>
            HDChildWord.mk (F.encode (desc n) (u • F.generator (desc n))) randCC).bind fun c =>
            PMF.pure (decide (c.pkWord =
              F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n))))) =
          (PMF.uniformOfFintype (ZMod (F.order (desc n)))).bind fun u =>
            PMF.pure (decide (u = (skNat : ZMod (F.order (desc n))))) := by
        refine congrArg (PMF.bind _) (funext fun u => ?_)
        rw [PMF.bind_map]
        change ((BitString.uniformList (ccLen n)).bind fun _ =>
          PMF.pure (decide (F.encode (desc n) (u • F.generator (desc n)) =
            F.encode (desc n) ((skNat : ZMod (F.order (desc n))) • F.generator (desc n))))) = _
        rw [PMF.bind_const]
        exact congrArg PMF.pure (decide_eq_decide.mpr
          ⟨fun h => F.smul_generator_injective (desc n) (F.encode_injective (desc n) h),
           fun h => by rw [h]⟩)
      rw [PMF.bind_bind, hdrop, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply,
        ZMod.card, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order (desc n)).ne_zero),
        ENNReal.coe_natCast]

/-- Concrete `WithinDistinguisherControl` refutation when `tweakLen n = 0` for any PRF `family`.
-/
theorem not_hdRealChildren_controlWithin_tweakLenZero (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ} (htweak : tweakLen n = 0) (hℓ : 1 ≤ ℓ n)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < 1 - (F.order (desc n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => distinguishingGame
          (hdRealChildren F desc bound tweakLen idxLen ℓ family indices m) (A m))
        (fun A m => distinguishingGame (hdIdealChildren F desc ccLen ℓ m) (A m))
        WithinDistinguisherControl ε := by
  obtain ⟨B₀, hB₀, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_hdTweakLenZeroDist
  intro hsec
  exact absurd
    ((advantage_hdTweakLenZeroDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n
      htweak hℓ).symm.trans_le (hsec n B₀ hdTweakLenZeroDist (hw n)))
    (not_le.mpr (hε B₀ hB₀))

/-- Asymptotic `ComputationallyIndistinguishable` refutation when `tweakLen n = 0` and `1 ≤ ℓ n`
hold frequently, valid for **every** PRF `family`. -/
theorem not_hdRealChildren_indistinguishable_tweakLenZero (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hfreq : ∃ᶠ n in Filter.atTop, tweakLen n = 0 ∧ 1 ≤ ℓ n) :
    ¬ ComputationallyIndistinguishable
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
        (hdIdealChildren F desc ccLen ℓ) := by
  intro hsec
  have hneg := hsec hdTweakLenZeroDist isPPT_hdTweakLenZeroDist
  refine not_negligible_of_frequently_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) ?_ hneg
  refine hfreq.mono fun n ⟨htweak, hℓ⟩ => ?_
  rw [advantage_hdTweakLenZeroDist_eq F desc bound tweakLen ccLen idxLen ℓ family indices n
    htweak hℓ]
  have hord : (2 : ℝ≥0) ≤ F.order (desc n) := by
    exact_mod_cast (F.prime_order (desc n)).two_le
  have hinv : (F.order (desc n) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num) hord
  exact le_tsub_of_add_le_left
    ((add_le_add_left hinv (1 / 2)).trans_eq (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

end WordSeparations

end Cslib.Crypto.Protocols.HDWallet
