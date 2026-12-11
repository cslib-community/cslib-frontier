/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Commitment-Leak Separation for `UCVSS`

This module proves the sharp `1 / 2` UC separation between `vssProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`) and `fvssHiding`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`) in the statistical, call-bounded,
static-corruption, pull-only UC execution model (`ConcreteCalls.lean`, `#6043`, `#11047`):

* **Originality:** The concrete `4`-call distinguisher and `1 / 2` separation theorems below are
  new formalizations in this library for the call-bounded UC framework (`ConcreteCalls`),
  complementing `[Canetti2020]`, `[Shamir1979]`, and Feldman's VSS scheme in `[BonehShoup2023]`
  (Section 22.5.2). Call budgets count external oracle queries and private random samples only;
  local computation and message sizes remain unbounded.

## Model and scope

* **Statistical, call-bounded port model (`#6043`, `#11047`).** Participants have unbounded local
  computation; computational polynomial-time execution remains open in `#6043` and `#11047`.
  Corruptions `C : Finset (Fin n)` are static, party counts `n` and single-session structure are
  fixed, and message delivery is pull-only.
* **Sharp `1 / 2` separation against `fvssHiding`:** because `vssProtocol` publicly broadcasts
  Feldman commitment `s • g` on `commitBcast` during `stepDealer`, the `4`-call environment
  `commitLeakEnv` distinguishes `vssProtocol` from `(fvssHiding, S)` with exact advantage `1 / 2`
  for every simulator `S`, refuting `Game.IndistinguishableWithin`, `UC.EmulatesDummyWithin`,
  `UC.RealizesWithin`, and `UC.Realizes` of `fvssHiding`.
* **Relation to `fvssCommitted` and early-open limitation (`#11047`):** positive UC emulation of
  `vssProtocol` therefore targets `fvssCommitted` rather than `fvssHiding`. Note that
  `fvssCommitted` in `CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean` flips
  `honestOpen := true` (unlocking `openedSecret` and `.deliverOpen`) on the **first single honest
  `.openReq`** after `.deliverDeal` without tracking a threshold `t` in the functionality itself,
  giving full `(n, t)`-threshold privacy during dealing and at maximal corruption `C.card = t`, and
  strictly weaker partial-reconstruction privacy when `C.card < t`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv`,
  `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakTest`: `4`-call Feldman commitment-leakage
  distinguisher against `fvssHiding`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.UCVSS.ucWithinCalls_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.commitLeakEnv_polyBounded`: constant `4`-call budgets for
  `commitLeakEnv` and `commitLeakTest`.
* `Cslib.Crypto.Protocols.UC.UCVSS.succProbability_vssProtocol_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.succProbability_fvssHiding_commitLeakTest`,
  `Cslib.Crypto.Protocols.UC.UCVSS.advantage_vssProtocol_fvssHiding_commitLeakTest`: exact `1`
  vs. `1 / 2` success probabilities and sharp `1 / 2` distinguishing advantage for any simulator.
* `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_indistinguishableWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_emulatesDummyWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizesWithin_fvssHiding`,
  `Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_realizes_fvssHiding`: concrete and asymptotic
  impossibility of realizing `fvssHiding` when `g ≠ 0`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Sharp `1 / 2` separation between `vssProtocol` and `fvssHiding` -/

section HidingImpossibility

/-- Post-deal query suffix of `commitLeakEnv` checking `C_vec 0 = g`. -/
private def commitLeakPredProg (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) :
    ProbOracleComp (execSpec n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))) Bool := do
  let _ ← queryAdv (.inr (.inl .stepDealer))
  let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
  return match res with
    | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
    | _ => false

/-- Four-call UC distinguisher against `fvssHiding` (`C = ∅`): samples a uniform coin `b`, deals
`if b then 1 else 0` to `dealer`, activates `stepDealer`, reads the Feldman commitment vector on
`commitB .poll`, and guesses whether `C_vec 0 = g` matches `b`. -/
@[expose] def commitLeakEnv (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [DecidableEq G]
    (t : ℕ) (g : G) :
    Environment n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) := fun _ _ => do
  let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (k.val = 0)
  let _ ← queryParty dealer (.deal (if b then 1 else 0))
  let _ ← queryAdv (.inr (.inl .stepDealer))
  let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
  let pred : Bool := match res with
    | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
    | _ => false
  return decide (pred = b)

/-- Concrete `UCTest` bundling `C = ∅`, `commitLeakEnv`, and empty auxiliary input. -/
@[expose] def commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [DecidableEq G]
    (t : ℕ) (g : G) :
    UCTest n (VSSInput F) (VSSOutput F)
      (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) where
  corrupted := ∅
  env := commitLeakEnv n dealer F G t g
  aux := []

private theorem isCostBounded_commitLeakEnv {n : ℕ} {F G : Type} {t : ℕ}
    (cost : (ℕ ⊕ Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)) → ℕ)
    (h1 : ∀ x, cost x ≤ 1) [Field F] [DecidableEq G] (dealer : Fin n) (g : G) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsCostBounded cost (commitLeakEnv n dealer F G t g κ z) 4 := by
  have hq (q : ℕ ⊕ Fin n × VSSInput F ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)) :
      OracleComp.IsCostBounded (spec := probOracleSpec (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)))) cost (OracleComp.query q) 1 :=
    (OracleComp.IsCostBounded.query q).mono (h1 q)
  dsimp only [commitLeakEnv, queryParty, queryAdv, ProbOracleComp.sample, ProbComp.unifFin,
    ProbOracleComp.query]
  rw [OracleComp.substitute_query]
  exact (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `commitLeakEnv` makes at most `4` calls (`1` sample and `3` queries). -/
theorem commitLeakEnv_isQueryBounded (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (commitLeakEnv n dealer F G t g κ z) 4 :=
  isCostBounded_commitLeakEnv (fun _ => 1) (fun _ => le_rfl) dealer g κ z

/-- `commitLeakTest` satisfies `ucWithinCalls κ 4` for every `κ`. -/
theorem ucWithinCalls_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) (κ : ℕ) :
    ucWithinCalls κ 4 (commitLeakTest n dealer F G t g) :=
  commitLeakEnv_isQueryBounded n dealer F G t g κ []

/-- `commitLeakEnv` has constant polynomial budget `Polynomial.C 4`. -/
theorem commitLeakEnv_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G) :
    (commitLeakEnv n dealer F G t g).PolyBounded (Polynomial.C 4) := fun κ z => by
  rw [Polynomial.eval_C]
  exact isCostBounded_commitLeakEnv _ (fun x => by cases x <;> decide) dealer g κ z

private theorem commitBcast_sendSharesNet {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (σ : Fin n → F) (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (sendSharesNet dealer codec σ ps stN).commitBcast = stN.commitBcast := by
  induction ps generalizing stN with
  | nil => rfl
  | cons p ps ih =>
    simp only [sendSharesNet, List.foldl_cons] at ih ⊢
    exact (ih _).trans (by simp [VSSNetState.onInput])

private theorem stepRouted_commitB_poll {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n)) (stN : VSSNetState n F G t) :
    VSSNetState.stepRouted dealer codec C (.inr (.commitB .poll)) stN =
      (.inr (.commitR (.status stN.commitBcast.submitted stN.commitBcast.outcome
        stN.commitBcast.delivered)), stN) := by
  simp [VSSNetState.stepRouted, routedPure, VSSNetState.onBackdoor, BroadcastState.onBackdoor]

private theorem eval_vssProtocol_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) :
    ucDummyGame (vssProtocol n dealer F G params g codec)
      (commitLeakTest n dealer F G params.threshold g) κ = PMF.pure true := by
  let stN₀ := VSSNetState.init n dealer F G params.threshold κ ∅
  let P := corruptRouter (∅ : Finset (Fin n)) (vssProtocol n dealer F G params g codec κ ∅)
  let s₀ : P.State := (({} : VSSHybridState n F G params), stN₀)
  dsimp only [ucDummyGame, ucGame, commitLeakTest]
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    show P.init = (pure s₀ : ProbComp P.State) from rfl, ProbComp.eval_pure, PMF.pure_bind]
  dsimp only [commitLeakEnv]
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  drop_uniform with k
  set b : Bool := decide (k.val = 0)
  set s : F := if b then 1 else 0
  let st₁ : P.State := (({ dealerInput := some s } : VSSHybridState n F G params), stN₀)
  let st₂ (r : Shamir.Randomness params) : P.State :=
    stepDealerWithRand dealer params g codec r s { dealerInput := some s } stN₀
  have hp1 : Machine.closeEval (P.runFrom (queryParty dealer (.deal s)) s₀) =
      PMF.pure (none, st₁) := by
    rw [queryParty, Machine.runFrom_query]
    exact (closeEval_real_party dealer params g codec κ ∅ dealer (.deal s) {} stN₀).trans
      (by simp [st₁]; rfl)
  have hp2 : Machine.closeEval (P.runFrom (queryAdv (.inr (.inl .stepDealer))) st₁) =
      PMF.map (fun r => (Sum.inr (Sum.inl VSSHybridNetR.ack), st₂ r))
        (ProbComp.uniform (Shamir.Randomness params)).eval := by
    rw [queryAdv, Machine.runFrom_query]
    exact (closeEval_real_stepDealer dealer params g codec κ ∅
      ({ dealerInput := some s } : VSSHybridState n F G params) stN₀).trans
      (by simp [st₂]; rfl)
  have hp3 (r : Shamir.Randomness params) : Machine.closeEval
      (P.runFrom (queryAdv (.inr (.inr (.inr (.commitB .poll))))) (st₂ r)) =
      PMF.pure (.inr (.inr (.inr (.commitR
        (.status (some (Shamir.Feldman.commit params g r s)) none ∅)))), st₂ r) := by
    rw [queryAdv, Machine.runFrom_query]
    refine (closeEval_real_subNet dealer params g codec κ ∅ (.inr (.commitB .poll))
      (st₂ r).1 (st₂ r).2).trans ?_
    dsimp only [st₂, stepDealerWithRand]
    rw [stepRouted_commitB_poll]
    simp [commitBcast_sendSharesNet, VSSNetState.onInput, BroadcastState.onInput, VSSNetState.init,
      stN₀]
    rfl
  have hres (r : Shamir.Randomness params) :
      decide (decide (Shamir.Feldman.commit params g r s 0 = g) = b) = true := by
    change decide (decide ((s • g) = g) = b) = true
    cases hb : b <;> simp [s, hb, zero_smul, one_smul, hg.symm]
  rw [Machine.runFrom_bind, Machine.closeEval_bind, hp1, PMF.pure_bind,
    Machine.runFrom_bind, Machine.closeEval_bind, hp2, PMF.bind_map, PMF.map_bind]
  drop_uniform with r
  dsimp only [Function.comp_def]
  rw [Machine.runFrom_bind, Machine.closeEval_bind, hp3 r, PMF.pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  exact congrArg PMF.pure (hres r)

/-- On `vssProtocol` with `g ≠ 0` and `C = ∅`, `commitLeakTest` succeeds with probability `1`. -/
theorem succProbability_vssProtocol_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) :
    Game.succProbability
        (ucDummyGame (vssProtocol n dealer F G params g codec)
          (commitLeakTest n dealer F G params.threshold g) κ) = 1 := by
  simp [eval_vssProtocol_commitLeakTest n dealer F G params hg codec κ, Game.succProbability]

private theorem queriesSatisfy_commitLeakPredProg (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) (sS : (S κ ∅).State) :
    ProbOracleComp.QueriesSatisfy (NoHonestOpenReq ∅)
      (Prod.fst <$> (liftAdversary (S κ ∅)).runFrom (commitLeakPredProg n F G t g) sS) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (queriesSatisfy_liftAdversary_runFrom (S κ ∅) (Q := NoHonestOpenReq ∅)
      (fun ⟨i, x⟩ h => by cases x <;> trivial) (fun _ => trivial)
      (commitLeakPredProg n F G t g) ?_ sS)
  dsimp only [ProbOracleComp.QueriesSatisfy, commitLeakPredProg, queryAdv, ProbOracleComp.query]
  refine (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
    (OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono le_rfl).mono le_rfl <;>
    exact (OracleComp.IsCostBounded.query _).mono
      (by split_ifs with h <;> first | exact le_rfl | exact False.elim (h trivial))

private theorem closeEval_exec_liftAdversary_map_fst (n : ℕ) (In Out NQ NR AQ AR : Type)
    (π : Protocol n In Out NQ NR) (A : ExecAdversary n In Out NQ NR AQ AR)
    (κ : ℕ) (C : Finset (Fin n)) (program : ProbOracleComp (execSpec n In Out AQ AR) Bool)
    (sA : (A κ C).State) (sP : (corruptRouter C (π κ C)).State) :
    (Machine.closeEval ((execMachine π A κ C).runFrom program
        ((sA : (liftAdversary (A κ C)).State), sP))).map Prod.fst =
      Machine.closeEval (Prod.fst <$> (corruptRouter C (π κ C)).runFrom
        (Prod.fst <$> (liftAdversary (A κ C)).runFrom program sA) sP) := by
  let LA := @liftAdversary n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) AQ AR (A κ C)
  let sSA : LA.State := sA
  have h1 : (Prod.fst : Bool × (LA.State × (corruptRouter C (π κ C)).State) → Bool) <$>
      (LA.comp (corruptRouter C (π κ C))).runFrom program (sSA, sP) =
      Prod.fst <$> (corruptRouter C (π κ C)).runFrom (Prod.fst <$> LA.runFrom program sSA) sP := by
    rw [Machine.runFrom_comp, Functor.map_map, Machine.runFrom_map, Functor.map_map]
    exact congrArg (· <$> (corruptRouter C (π κ C)).runFrom (LA.runFrom program sSA) sP)
      (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  rw [← Machine.closeEval_map]
  exact congrArg Machine.closeEval h1

private theorem commitLeakPredProg_decide (n : ℕ) (F G : Type) [DecidableEq G]
    (t : ℕ) (g : G) (b : Bool) :
    (do let _ ← queryAdv (n := n) (In := VSSInput F) (Out := VSSOutput F)
          (.inr (.inl VSSHybridNetQ.stepDealer))
        let res ← queryAdv (.inr (.inr (.inr (VSSNetBackQ.commitB .poll))))
        return decide ((match res with
          | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
          | _ => false) = b)) =
      (do let pred ← commitLeakPredProg n F G t g; return decide (pred = b)) := by
  simp [commitLeakPredProg]

private theorem eval_fvssHiding_commitLeakEnv_branch (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) (sS : (S κ ∅).State) (k : Fin 2) :
    let M := execMachine (fvssHiding n dealer F).toProtocol S κ ∅
    let P := corruptRouter (∅ : Finset (Fin n)) ((fvssHiding n dealer F).toProtocol κ ∅)
    let st (s : F) : P.State :=
      (VSSState.onInput dealer dealer (.deal s) { corrupt := ∅ }).2
    let x₀ : P.State := { corrupt := ∅ }
    let mkSt (sS : (S κ ∅).State) (x : P.State) : M.State := (sS, x)
    let μ (sS : (S κ ∅).State) : PMF Bool :=
      (Machine.closeEval (M.runFrom (commitLeakPredProg n F G t g) (mkSt sS (st 0)))).map Prod.fst
    (Machine.closeEval (M.runFrom (do
      let b : Bool := decide (k.val = 0)
      let _ ← queryParty dealer (.deal (if b then 1 else 0))
      let _ ← queryAdv (.inr (.inl .stepDealer))
      let res ← queryAdv (.inr (.inr (.inr (.commitB .poll))))
      let pred : Bool := match res with
        | .inr (.inr (.inr (.commitR (.status (some C_vec) _ _)))) => decide (C_vec 0 = g)
        | _ => false
      return decide (pred = b)) (mkSt sS x₀))).map Prod.fst =
      (μ sS).map fun pred => decide (pred = decide (k.val = 0)) := by
  intro M P st x₀ mkSt μ
  have hdeal1 :
      (Machine.closeEval (M.runFrom (commitLeakPredProg n F G t g) (mkSt sS (st 1)))).map
        Prod.fst = μ sS := by
    rw [closeEval_exec_liftAdversary_map_fst (π := (fvssHiding n dealer F).toProtocol)
      (A := S) (sP := st 1), fvss_deal_privacy dealer (fun (_ : F) => ()) κ ∅ (s₁ := 1)
      (s₂ := 0) rfl _ (queriesSatisfy_commitLeakPredProg n F G t g S κ sS),
      ← closeEval_exec_liftAdversary_map_fst (π := (fvssHiding n dealer F).toProtocol)
      (A := S) (sP := st 0)]
  have hq : Machine.closeEval (M.runFrom
      (queryParty dealer (.deal (if decide (k.val = 0) then (1 : F) else 0))) (mkSt sS x₀)) =
      PMF.pure (none, mkSt sS (st (if decide (k.val = 0) then (1 : F) else 0))) := by
    rw [queryParty, Machine.runFrom_query]
    have hstep := execMachine_handle_inl_of_notMem (fvssHiding n dealer F).toProtocol S κ ∅
      (Finset.notMem_empty dealer) (VSSInput.deal (if decide (k.val = 0) then (1 : F) else 0))
      (mkSt sS x₀)
    dsimp only [M]
    rw [hstep, Machine.closeEval_map]
    simp only [P, mkSt, x₀, st, fvssHiding, fvss, IdealFunctionality.toProtocol,
      VSSState.onInput, StateT.run, ProbOracleComp.sample_pure, Machine.closeEval_pure,
      PMF.pure_map, Option.isNone_none, and_self, ↓reduceIte, Fin.val_eq_zero_iff]
  rw [Machine.runFrom_bind, Machine.closeEval_bind, hq, PMF.map_bind, PMF.pure_bind]
  uc_norm [commitLeakPredProg_decide]
  rw [show (fun x : Bool × M.State => PMF.pure (decide (x.1 = decide (k.val = 0)))) =
    (PMF.pure ∘ (fun pred => decide (pred = decide (k.val = 0))) ∘ Prod.fst) from rfl,
    PMF.bind_pure_comp, ← PMF.map_comp]
  by_cases hk : k.val = 0 <;> simp [hk, μ, hdeal1]

private theorem eval_fvssHiding_commitLeakEnv (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    ∃ μ : (S κ ∅).State → PMF Bool,
      ucGame (fvssHiding n dealer F).toProtocol S (commitLeakTest n dealer F G t g) κ =
        (S κ ∅).init.eval.bind fun sS =>
          (μ sS).bind fun pred =>
            (ProbComp.unifFin 1).eval.map fun k => decide (pred = decide (k.val = 0)) := by
  let M := execMachine (fvssHiding n dealer F).toProtocol S κ ∅
  let P := corruptRouter (∅ : Finset (Fin n)) ((fvssHiding n dealer F).toProtocol κ ∅)
  let st (s : F) : P.State := (VSSState.onInput dealer dealer (.deal s) { corrupt := ∅ }).2
  let x₀ : P.State := { corrupt := ∅ }
  let mkSt (sS : (S κ ∅).State) (x : P.State) : M.State := (sS, x)
  let μ (sS : (S κ ∅).State) : PMF Bool :=
    (Machine.closeEval (M.runFrom (commitLeakPredProg n F G t g) (mkSt sS (st 0)))).map Prod.fst
  refine ⟨μ, ?_⟩
  have hMinit : M.init.eval = ((S κ ∅).init.eval).map (fun sS => mkSt sS x₀) := by
    simp only [M, P, mkSt, x₀, execMachine, Machine.comp, fvssHiding, fvss,
      IdealFunctionality.toProtocol, corruptRouter, liftAdversary, Machine.liftRight,
      ProbComp.eval_bind, pure_bind, ProbComp.eval_pure]
    rfl
  dsimp only [ucGame, commitLeakTest, commitLeakEnv, exec]
  rw [Machine.eval_run_eq_bind_closeEval]
  change M.init.eval.bind (fun s => (Machine.closeEval (M.runFrom _ s)).map Prod.fst) = _
  rw [hMinit, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sS => ?_)
  dsimp only [Function.comp_def]
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  trans ((ProbComp.unifFin 1).eval.bind fun k =>
      (μ sS).map (fun pred => decide (pred = decide (k.val = 0))))
  · refine congrArg (PMF.bind (ProbComp.unifFin 1).eval) (funext fun k => ?_)
    exact eval_fvssHiding_commitLeakEnv_branch n dealer F G t g S κ sS k
  · pmf_swap

/-- Against `fvssHiding` with `C = ∅`, EVERY simulator `S` succeeds in `commitLeakTest` with
probability `1 / 2`. -/
theorem succProbability_fvssHiding_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [DecidableEq G] (t : ℕ) (g : G)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    Game.succProbability
        (ucGame (fvssHiding n dealer F).toProtocol S
          (commitLeakTest n dealer F G t g) κ) = 1 / 2 := by
  obtain ⟨μ, heval⟩ := eval_fvssHiding_commitLeakEnv n dealer F G t g S κ
  have hunif (pred : Bool) :
      ((ProbComp.unifFin 1).eval.map (fun k : Fin 2 =>
        decide (pred = decide (k.val = 0)))) true = (1 : ENNReal) / 2 := by
    rw [PMF.map_apply, ProbComp.eval_unifFin, tsum_fintype, Fin.sum_univ_two]
    cases pred <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [← NNReal.coe_inj, Game.coe_succProbability, heval, PMF.bind_apply]
  have hsum : (∑' sS, (S κ ∅).init.eval sS * ((μ sS).bind fun pred =>
      (ProbComp.unifFin 1).eval.map (fun k => decide (pred = decide (k.val = 0)))) true) =
      (1 : ENNReal) / 2 := by
    simp_rw [PMF.bind_apply, hunif]
    simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hsum]
  norm_num

/-- `commitLeakTest` achieves distinguishing advantage `1 / 2` between `vssProtocol` and
`(fvssHiding, S)` for EVERY simulator `S` when `g ≠ 0`. -/
theorem advantage_vssProtocol_fvssHiding_commitLeakTest (n : ℕ) (dealer : Fin n) (F G : Type)
    [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (vssProtocol n dealer F G params g codec)
          (commitLeakTest n dealer F G params.threshold g) κ)
        (ucGame (fvssHiding n dealer F).toProtocol S
          (commitLeakTest n dealer F G params.threshold g) κ) = 1 / 2 := by
  rw [← NNReal.coe_inj, Game.coe_advantage,
    succProbability_vssProtocol_commitLeakTest n dealer F G params hg codec κ,
    succProbability_fvssHiding_commitLeakTest n dealer F G params.threshold g S κ]
  norm_num

/-- `vssProtocol` is not concretely indistinguishable from `(fvssHiding, S)` under `ucWithinCalls`
for any error bound `< 1 / 2` at `qZ = 4` (for ANY simulator `S`, even without query bounds). -/
theorem not_vssProtocol_indistinguishableWithin_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (S : Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F))
      (RoutedNetR (VSSOutput F) (VSSBackR n F Unit)))
    (ε : ℕ → ℕ → ℝ≥0) (κ : ℕ) (hgap : ε κ 4 < 1 / 2) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (vssProtocol n dealer F G params g codec))
        (ucGame (fvssHiding n dealer F).toProtocol S) ucWithinCalls ε := by
  intro h
  have hle := h κ 4 (commitLeakTest n dealer F G params.threshold g)
    (ucWithinCalls_commitLeakTest n dealer F G params.threshold g κ)
  rw [advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete impossibility against the dummy adversary: `vssProtocol` does not emulate
`fvssHiding` within any `(pD, ε)` with `ε 4 κ < 1 / 2`. -/
theorem not_vssProtocol_emulatesDummyWithin_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε (Polynomial.C 4) κ < 1 / 2) :
    ¬ EmulatesDummyWithin (vssProtocol n dealer F G params g codec)
        (fvssHiding n dealer F).toProtocol pD ε := by
  rintro ⟨S, _, hadv⟩
  have hle := hadv ∅ (commitLeakEnv n dealer F G params.threshold g) (Polynomial.C 4)
    (commitLeakEnv_polyBounded n dealer F G params.threshold g) κ []
  have heq : advantage (vssProtocol n dealer F G params g codec)
      (fvssHiding n dealer F).toProtocol (dummyAdversary n _ _) S ∅
      (commitLeakEnv n dealer F G params.threshold g) κ [] = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ
  rw [heq] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete impossibility of realizing `fvssHiding`: `vssProtocol` does not UC-realize
`fvssHiding` within any `(gBound, ε)` having `ε 1 (Polynomial.C 4) κ < 1 / 2`. -/
theorem not_vssProtocol_realizesWithin_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F)
    (gBound : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ε 1 (Polynomial.C 4) κ < 1 / 2) :
    ¬ RealizesWithin (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F) gBound ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_vssProtocol_emulatesDummyWithin_fvssHiding n dealer F G params hg codec pD (ε 1) κ hgap hd

/-- Asymptotic impossibility of realizing `fvssHiding` (for every `n ≥ 1`, `dealer : Fin n`, and
nonzero `g ≠ 0`). -/
theorem not_vssProtocol_realizes_fvssHiding (n : ℕ) (dealer : Fin n)
    (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G]
    (params : Shamir.Params F (Fin n)) {g : G} (hg : g ≠ 0) (codec : ShareCodec F) :
    ¬ Realizes (vssProtocol n dealer F G params g codec) (fvssHiding n dealer F) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim (Polynomial.C 4)
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  obtain ⟨κ, hκ⟩ :=
    ((by simpa using hν_neg 0 : Filter.Tendsto ν Filter.atTop (nhds 0)).eventually_lt_const
      hhalf).exists
  have hle := hν ∅ (commitLeakEnv n dealer F G params.threshold g)
    (commitLeakEnv_polyBounded n dealer F G params.threshold g) κ []
  have heq : advantage (vssProtocol n dealer F G params g codec)
      (fvssHiding n dealer F).toProtocol (dummyAdversary n _ _) S ∅
      (commitLeakEnv n dealer F G params.threshold g) κ [] = 1 / 2 :=
    advantage_vssProtocol_fvssHiding_commitLeakTest n dealer F G params hg codec S κ
  rw [heq] at hle
  exact not_lt_of_ge hle hκ

end HidingImpossibility

end Cslib.Crypto.Protocols.UC.UCVSS
