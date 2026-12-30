/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeMultiParty
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeMultiParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Boundary Realizations and Fuel Thresholds for the Multi-Party Randomized SFE Hybrids

Outer-scheduling reductions, exact boundary realizations, and exact `UC.TypedPush` fuel thresholds
for `randSFEProtocolOfBC`, `randSFEProtocolOfHCom2`, and `randSFEProtocolOfHCom2OT`, using the
budgets and outer-query reductions of `.Budgets`.

## Model and scope

Original library infrastructure supporting `#1212` and `#5285` in the fixed-`n`, single-session,
static-corruption, pull-bridge model of `RandSFE.TypedPushPolyTimeMultiParty`, with no hardness
assumptions. Every timeout gap is a scheduler timeout, not a protocol attack.

* **Outer scheduling.** An environment over the scheduling queries `AuthGMWNetQ n` alone runs over
  any of the bit-OT, `OfHCom2`, and `OfHCom2OT` networks through `randSFEOuterEnv`. For every
  corruption set (including `Finset.univ` and `n = 0`), the ideal executions with
  `randSFESimOfHCom2` and `randSFESimOfHCom2OT` have the output distribution of the one with
  `randSFESimOfBitOT`, over every ideal protocol. `randSFESimOfBC` is excluded, because its relay
  issues additional `.query` and `.queryOpen` polls.
* **Exact boundaries.** `randSFEProtocolOfHCom2` realizes `fsfeRandCircuitFamily` exactly at `∅` and
  `Finset.univ` for every `n`, and `randSFEProtocolOfHCom2OT` at `Finset.univ` and for `n ≤ 1`.
* **Full-corruption threshold.** At `Finset.univ` the local simulator answers the coin-sharing port
  without an ideal query, so `repeatPushProbeEnv` completes at ideal fuel `2 * bZ + 1` but real fuel
  `4 * bZ + 1`, for every subprotocol composed into `randSFEHybrid` (hence all three protocols).
* **Honest threshold.** `randSFEOuterHonestEnv` drives the 18-query honest run of the 1-bit identity
  function (`n = 1`, `wIn = 1`, `wRand = 0`, `wOut = 1`, `Cset = ∅`) with exact real threshold `68`
  vs. `69` and ideal completion from `101` on. Since `pairCount 1 = 0` and `wRand = 0`, it exercises
  neither pairwise commitments or OTs, nor tape XORing, nor AND-gate sacrifice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFEOuterEnv`: outer-scheduling environments over a hybrid network.
* `Cslib.Crypto.Protocols.UC.randSFEOuterReply`: the matching reply projection.
* `Cslib.Crypto.Protocols.UC.randSFEOuterHonestEnv`: 18-query single-party honest environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_randSFESimOfHCom2_outerEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_randSFESimOfHCom2OT_outerEnv`: ideal-execution transfer from
  `randSFESimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfHCom2_eq_of_empty_or_univ`,
  `Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfHCom2OT_eq_of_univ_or_le_one`: exact realizations.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFECompose_univ_probe_threshold`: exact
  real and ideal thresholds under full corruption.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFEOuterEnv_honest`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfHCom2_honest_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfHCom2OT_honest_threshold`: call
  budget, completion, and exact real threshold of the honest run.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  AuthGMWWordState

/-! ### Outer-scheduling environments -/

/-- Read the reply of an outer `AuthGMWNetQ` query off the routed real network (`.ack` on every
other port). -/
@[expose] def randSFEOuterReply {SR : Type} :
    RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SR))) → AuthGMWNetR
  | .inr (.inr (.inr (.inr (.inr (.inl r))))) => r
  | _ => .ack

/-- Run an environment that only schedules outer `AuthGMWNetQ` queries over the routed real network
of a multi-party randomized SFE protocol. -/
@[expose] def randSFEOuterEnv {n m : ℕ} {SQ : Fin m → Type} {SR : Type}
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (AuthGMWNetQ n)
      AuthGMWNetR) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ m (AuthGMWNetQ n) SQ))))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SR)))) := fun κ z =>
  ProbOracleComp.simulate (fun
    | .inl p => queryParty p.1 p.2
    | .inr nq => randSFEOuterReply <$> queryAdv (randSFEOuterQ nq)) (Z κ z)

private theorem map_map_congr {ι α β γ δ : Type} {I : ι → Type} (X : ProbOracleComp I α)
    {f : β → γ} {g : α → β} {h : δ → γ} {k : α → δ} (e : ∀ x, f (g x) = h (k x)) :
    f <$> g <$> X = h <$> k <$> X := by
  simp only [Functor.map_map, e]

section Transfer

variable {n : ℕ} {In Out NQ NR AQ AR : Type} {P : Machine OracleSpec.empty
  (protocolSpec n In Out NQ NR)} {A : Machine (netSpec NQ NR) (netSpec AQ AR)}

private theorem runFrom_exec_party (p : Fin n × In) (s : ((liftAdversary A).comp P).State) :
    ((liftAdversary (In := In) (Out := Out) (n := n) A).comp P).runFrom (queryParty p.1 p.2) s =
      (fun y => (y.1, (s.1, y.2))) <$> (P.handle (.inl p)).run s.2 := by
  refine (Machine.runFrom_query _ _ s).trans ?_
  change Equiv.prodAssoc _ _ _ <$> P.runFrom
    ((StateT.lift (ProbOracleComp.query (.inl p))).run s.1) s.2 = _
  simp only [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
    Functor.map_map]
  rfl

private theorem runFrom_exec_outer {R : Type} (f : AR → R) (q : AQ)
    (s : ((liftAdversary A).comp P).State) :
    ((liftAdversary (In := In) (Out := Out) (n := n) A).comp P).runFrom (f <$> queryAdv q) s =
      (fun x => (x.1.1, (x.1.2, x.2))) <$> P.runFrom
        (liftNet ((fun y => (f y.1, y.2)) <$> (A.handle q).run s.1)) s.2 := by
  rw [Machine.runFrom_map]
  refine (congrArg (Prod.map f id <$> ·) (Machine.runFrom_query _ (.inr q) s)).trans ?_
  rw [liftNet, Machine.liftRightProgram_map, Machine.runFrom_map, Functor.map_map]
  exact Functor.map_map _ _ _

private theorem runFrom_liftNet_map {α β : Type} (g : α → β)
    (p : ProbOracleComp (netSpec NQ NR) α) (s : P.State) :
    P.runFrom (liftNet (In := In) (Out := Out) (n := n) (g <$> p)) s =
      (fun x => (g x.1, x.2)) <$> P.runFrom (liftNet p) s := by
  rw [liftNet, Machine.liftRightProgram_map, Machine.runFrom_map]
  rfl

end Transfer

section Init

variable {ιI ιJ ιE₁ ιE₂ : Type} {I : ιI → Type} {J : ιJ → Type} {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type}

private theorem eval_init_comp (A : Machine J E₁) (P : Machine I J) : (A.comp P).init.eval =
    P.init.eval.bind fun sP => A.init.eval.bind fun sA => PMF.pure (sA, sP) :=
  (ProbComp.eval_bind _ _).trans (congrArg _ (funext fun _ =>
    (ProbComp.eval_bind _ _).trans (congrArg _ (funext fun _ => ProbComp.eval_pure _))))

private theorem init_comp_map_fst {A₁ : Machine J E₁} {A₂ : Machine J E₂} (P : Machine I J)
    {r : A₂.State → A₁.State} (h : A₂.init.eval.map r = A₁.init.eval) :
    (A₂.comp P).init.eval.map (Prod.map r id) = (A₁.comp P).init.eval := by
  refine (congrArg (PMF.map _) (eval_init_comp A₂ P)).trans (Eq.trans ?_ (eval_init_comp A₁ P).symm)
  refine (PMF.map_bind _ _ _).trans (congrArg _ (funext fun sP => ?_))
  rw [← h, PMF.bind_map]
  exact (PMF.map_bind _ _ _).trans (congrArg _ (funext fun _ => PMF.pure_map _ _))

private theorem init_comp_map_snd (A : Machine J E₁) (P : Machine I J) :
    (A.comp P).init.eval.map Prod.snd = P.init.eval := by
  refine (congrArg (PMF.map _) (eval_init_comp A P)).trans ((PMF.map_bind _ _ _).trans ?_)
  refine (congrArg _ (funext fun sP => ?_)).trans (PMF.bind_pure _)
  exact (PMF.map_bind _ _ _).trans ((congrArg _ (funext fun _ => PMF.pure_map _ _)).trans
    (PMF.bind_const _ (PMF.pure sP)))

end Init

private theorem eval_run_outerEnv {n m : ℕ} {NQ NR : Type} {SQ₁ SQ₂ : Fin m → Type} {SR₁ SR₂ : Type}
    {P : Machine OracleSpec.empty (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NQ NR)}
    {A₁ : Machine (netSpec NQ NR) (netSpec _ _)} {A₂ : Machine (netSpec NQ NR) (netSpec _ _)}
    (rep : A₂.State → A₁.State) (hinit : A₂.init.eval.map rep = A₁.init.eval)
    (hstep : ∀ nq s, (fun y => (randSFEOuterReply y.1, y.2)) <$>
        (A₁.handle (randSFEOuterQ (n := n) (SubQ := SQ₁) nq)).run (rep s) =
      Prod.map id rep <$> (fun y => (randSFEOuterReply y.1, y.2)) <$>
        (A₂.handle (randSFEOuterQ (SubQ := SQ₂) nq)).run s)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (AuthGMWNetQ n) AuthGMWNetR)
    (κ : ℕ) (z : List Bool) :
    (((liftAdversary A₁).comp P).run (randSFEOuterEnv (SR := SR₁) Z κ z)).eval =
      (((liftAdversary A₂).comp P).run (randSFEOuterEnv (SR := SR₂) Z κ z)).eval := by
  let M₁ := (liftAdversary (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (n := n)
    A₁).comp P
  let M₂ := (liftAdversary (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (n := n)
    A₂).comp P
  let rep' (s : M₂.State) : M₁.State := (rep s.1, s.2)
  have hsim (s : M₂.State) : M₁.runFrom (randSFEOuterEnv Z κ z) (rep' s) =
      Prod.map id rep' <$> M₂.runFrom (randSFEOuterEnv Z κ z) s := by
    have h := Machine.runFrom_simulate M₁ M₂ rep' (fun
      | .inl p => queryParty p.1 p.2
      | .inr nq => randSFEOuterReply <$> queryAdv (randSFEOuterQ nq)) (fun
      | .inl p => queryParty p.1 p.2
      | .inr nq => randSFEOuterReply <$> queryAdv (randSFEOuterQ nq)) ProbOracleComp.query
      (fun q s => ?_) (Z κ z) s
    · rw [ProbOracleComp.simulate_query_self] at h
      exact h
    rw [ProbOracleComp.simulate_query_self]
    rcases q with p | nq
    · exact (runFrom_exec_party p (rep' s)).trans ((Functor.map_map _ _ _).symm.trans
        (congrArg (Prod.map id rep' <$> ·) (runFrom_exec_party p s).symm))
    · refine (runFrom_exec_outer _ _ (rep' s)).trans (Eq.trans ?_
        (congrArg (Prod.map id rep' <$> ·) (runFrom_exec_outer _ _ s).symm))
      refine (congrArg (fun p => _ <$> P.runFrom (liftNet p) s.2) (hstep nq s.1)).trans ?_
      rw [runFrom_liftNet_map]
      exact map_map_congr _ fun _ => rfl
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  let g (s : M₁.State) : PMF Bool :=
    (Machine.closeEval (M₁.runFrom (randSFEOuterEnv Z κ z) s)).map Prod.fst
  have hclose (s : M₂.State) :
      (Machine.closeEval (M₂.runFrom (randSFEOuterEnv Z κ z) s)).map Prod.fst = g (rep' s) := by
    dsimp only [g]
    rw [hsim s, Machine.closeEval_map, PMF.map_comp]
    rfl
  refine Eq.trans ?_ (congrArg (M₂.init.eval.bind ·) (funext hclose)).symm
  exact (congrArg (PMF.bind · g) (init_comp_map_fst (A₁ := liftAdversary A₁)
    (A₂ := liftAdversary A₂) P hinit)).symm.trans (PMF.bind_map _ _ _)

section OuterEnv

variable (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

private abbrev outerCap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
  (xorRandCircuit n wIn wRand wOut C)

private abbrev HonestSim {NQ NR : Type} (S : (ℕ → ℕ) → Adversary n
    (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
    (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) :=
  compSim (randSFEHonestSim n wIn wRand) (hybridSim (maliciousGMWCircuitFamilyComposeSim n
    (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C) S))

private abbrev OuterProto {NQ NR : Fin (pairCount n + 1) → Type}
    (σ : (ℕ → ℕ) → (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (NQ j) (NR j)) :=
  maliciousGMWCircuitFamilyComposeProtocol n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C) fun cap =>
      composeHetFamily (authGMWHybridWord n cap) (σ cap)

private theorem exists_netHandleWord_univ {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n)
    (st : HybridState n) : ∃ y, netHandleWord κ c Finset.univ q st = pure y := by
  cases q with
  | finalizeWire w op =>
    have hfold : ∀ l : List (Fin n), l.foldlM (m := ProbOracleComp (AuthGMWSubSpec n))
        (fun ok _ => pure ok) true = pure true :=
      List.rec rfl fun _ _ ih => by simp only [List.foldlM_cons, pure_bind, ih]
    simp only [netHandleWord, netFinalizeWire, partyCanFinalize, Finset.mem_univ, ↓reduceIte,
      pure_bind, Bool.and_true, hfold]
    exact ⟨_, rfl⟩
  | syncRespond sk b =>
    simp only [netHandleWord, netSyncRespond, Finset.mem_univ, ↓reduceIte]
    split_ifs <;>
      first | exact ⟨_, rfl⟩ | (cases st.pub.syncChallenge.lookup sk <;> exact ⟨_, rfl⟩)
  | syncCommitMask _ | syncVerify _ | syncChallenge _ _ | startOpen _ _ _ | sendOpen _ _ _ =>
    simp only [netHandleWord, netSyncCommitMask, netSyncChallenge, netSyncVerify, netStartOpen,
      netSendOpen, Finset.mem_univ, not_true_eq_false, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact ⟨_, rfl⟩
  | _ =>
    simp only [netHandleWord, netInitZero, netStartWire, netFinishInput, netFinishAnd, netSacStart,
      netSacFinishProd, netSacCommitCoin, netSacOpenCoin, netSacOpenD, netSacOpenV, netSacVerify,
      netFinalizeOpen, Finset.mem_univ, ↓reduceIte]
    exact ⟨_, rfl⟩

private theorem corruptRouter_compose_handle_sub {n : ℕ} {I O Q R SI SO NQ NR : Type}
    (ρ : HybridProtocol n I O Q R SI SO) (σ : Protocol n SI SO NQ NR)
    (κ : ℕ) (C : Finset (Fin n)) (q : RoutedNetQ n SI NQ) (s : (compose ρ σ κ C).State) :
    ((corruptRouter C (compose ρ σ κ C)).handle (.inr (.inr (.inr q)))).run s =
      (fun x => (.inr (.inr x.1), (s.1, x.2))) <$>
        ((corruptRouter C (σ κ C)).handle (.inr q)).run s.2 := by
  refine (StateT.run_map _ _ s).trans ?_
  dsimp only [compose, Machine.comp, hybridWrap, hybridWrapWith]
  simp only [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
    Functor.map_map]
  exact Functor.map_map _ _ _

variable {n wIn wRand wOut C}
  (φ : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
    (SFEBackdoorReply n))
  (Cset : Finset (Fin n))
  (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (AuthGMWNetQ n) AuthGMWNetR)
  (κ : ℕ) (z : List Bool)

private theorem eval_exec_outerEnv_of_honest {NQ NR : Fin (pairCount n + 1) → Type}
    (σ : (ℕ → ℕ) → (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (NQ j) (NR j))
    (S : (ℕ → ℕ) → Adversary n _ _ _ _) (hhon : Cset ≠ Finset.univ →
      (UC.exec φ (HonestSim n wIn wRand wOut C S) Cset (randSFEOuterEnv Z) κ z).eval =
        (UC.exec φ (HonestSim n wIn wRand wOut C (authGMWWordSimOfBitOT n)) Cset
          (randSFEOuterEnv Z) κ z).eval) :
    (UC.exec φ (fullCorruptionSim (compose (randSFEHybrid n wRand)
        (OuterProto n wIn wRand wOut C σ)) (HonestSim n wIn wRand wOut C S)) Cset
        (randSFEOuterEnv Z) κ z).eval =
      (UC.exec φ (randSFESimOfBitOT n wIn wRand wOut C) Cset (randSFEOuterEnv Z) κ z).eval := by
  by_cases hU : Cset = Finset.univ
  · subst hU
    let cap := outerCap n wIn wRand wOut C
    let A₀ : Machine (netSpec (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
        (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)))
        (netSpec (RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n))
          (RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n))) :=
      { State := HybridState n, init := pure {}, handle := fun
        | .inr (.inr (.inr (.inr (.inr (.outer nq))))) => fun s =>
            let y := (exists_netHandleWord_univ κ (cap κ) nq s).choose
            pure (.inr (.inr (.inr (.inr (.inr (.inl y.1))))), y.2)
        | _ => fun s => pure (.inl none, s) }
    have hσ {NQ' NR' : Fin (pairCount n + 1) → Type} (σ' : (ℕ → ℕ) → (j : Fin (pairCount n + 1)) →
        Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (NQ' j) (NR' j)) :
        (UC.exec φ (localSim (compose (randSFEHybrid n wRand) (OuterProto n wIn wRand wOut C σ')))
          Finset.univ (randSFEOuterEnv Z) κ z).eval = (((liftAdversary A₀).comp
            (corruptRouter Finset.univ (φ κ Finset.univ))).run (randSFEOuterEnv Z κ z)).eval := by
      let rep (s : (compose (randSFEHybrid n wRand) (OuterProto n wIn wRand wOut C σ') κ
          Finset.univ).State) := s.2.2.1
      refine (eval_run_outerEnv (A₁ := A₀) rep ?_ (fun nq s => ?_) Z κ z).symm
      · refine (PMF.map_comp (Prod.snd ∘ Prod.snd) _ Prod.fst).symm.trans
          ((congrArg (PMF.map Prod.fst) ((PMF.map_comp Prod.snd _ Prod.snd).symm.trans
            ((congrArg (PMF.map Prod.snd) (init_comp_map_snd _ _)).trans
              (init_comp_map_snd _ _)))).trans ?_)
        simp only [corruptRouter, composeHetFamily, pkgComposeHetFamily, eval_init_comp,
          pkgMultiHybridWrap, authGMWHybridWord, PMF.map_bind, PMF.pure_map, ProbComp.eval_pure,
          PMF.pure_bind, PMF.bind_const, A₀]
      · rcases s with ⟨sR, sG, sH, sS⟩
        have h3 := (StateT.run_map (Sum.inr (α := Option AuthGMWOutput)) ((composeHetFamily
          (authGMWHybridWord n cap) (σ' cap) κ Finset.univ).handle (.inr (.outer nq)))
          (sH, sS)).trans (congrArg (fun p => Prod.map (Sum.inr (α := Option AuthGMWOutput)) id <$>
            Equiv.prodAssoc _ _ _ <$>
            (hetSessionRouter Finset.univ _).runFrom (liftHetMultiParty p) sS)
            ((StateT.run_map (Sum.inl (β := (j : Fin _) × RoutedNetR _ (NR' j)))
              ((authGMWHybridWord n cap κ Finset.univ).handle (.inr nq)) sH).trans
              (congrArg (_ <$> ·) (exists_netHandleWord_univ κ (cap κ) nq sH).choose_spec)))
        exact (congrArg (fun p => Prod.map id rep <$> (fun y => (randSFEOuterReply y.1, y.2)) <$>
          ProbOracleComp.sample (Machine.closeProgram p))
            ((corruptRouter_compose_handle_sub (randSFEHybrid n wRand)
              (OuterProto n wIn wRand wOut C σ') κ Finset.univ (.inr (.inr (.inr (.outer nq))))
              (sR, (sG, (sH, sS)))).trans ((congrArg (_ <$> ·) ((corruptRouter_compose_handle_sub
                (maliciousGMWCircuitFamilyHybrid n _ wOut _) (composeHetFamily
                  (authGMWHybridWord n cap) (σ' cap)) κ Finset.univ (.inr (.outer nq))
                (sG, (sH, sS))).trans (congrArg (_ <$> ·) h3))).trans rfl))).symm
    simp only [randSFESimOfBitOT, exec, execMachine, fullCorruptionSim, ↓reduceIte]
    exact (hσ σ).trans (hσ (authGMWSubFamilyOfBitOT n)).symm
  · rw [randSFESimOfBitOT, exec_fullCorruptionSim_of_ne _ _ _ hU,
      exec_fullCorruptionSim_of_ne _ _ _ hU]
    exact hhon hU

/-- For every corruption set (including `Finset.univ` and `n = 0`), every outer-scheduling
environment has the same output distribution in the ideal execution with `randSFESimOfHCom2` as in
the one with `randSFESimOfBitOT`, over an arbitrary protocol `φ` on the ideal SFE network. -/
theorem eval_exec_randSFESimOfHCom2_outerEnv :
    (UC.exec φ (randSFESimOfHCom2 n wIn wRand wOut C) Cset (randSFEOuterEnv Z) κ z).eval =
      (UC.exec φ (randSFESimOfBitOT n wIn wRand wOut C) Cset (randSFEOuterEnv Z) κ z).eval := by
  refine eval_exec_outerEnv_of_honest φ Cset Z κ z (authGMWSubFamilyOfHCom2 n) _ fun _ => ?_
  let S₁ := compSim (authGMWSimWord n (outerCap n wIn wRand wOut C))
    (authGMWWordSimOfHCom2 n (outerCap n wIn wRand wOut C)) κ Cset
  let r (s : (authGMWWordSimOfBitOT n (outerCap n wIn wRand wOut C) κ Cset).State) : S₁.State :=
    (Prod.map Prod.snd id : _ → S₁.State) s.2
  refine eval_run_outerEnv (A₁ := HonestSim n wIn wRand wOut C (fun cap =>
    compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap)) κ Cset)
    (A₂ := HonestSim n wIn wRand wOut C (authGMWWordSimOfBitOT n) κ Cset)
    (Prod.map (Prod.map r id) id) (init_comp_map_fst _ (init_comp_map_fst _ ?_)) (fun nq => ?_)
    Z κ z
  · refine (PMF.map_comp Prod.snd _ (Prod.map Prod.snd id)).symm.trans ?_
    exact (congrArg (PMF.map _) (init_comp_map_snd _ _)).trans
      (init_comp_map_fst _ (init_comp_map_snd _ _))
  · rintro ⟨⟨⟨sSlot, ⟨sTail, sMH⟩, sAG⟩, sD⟩, ⟨⟩⟩
    refine (congrArg (_ <$> ·)
      (randSFEOfHCom2_honest_handle_outer wIn wRand wOut C κ Cset nq sMH sAG sD)).trans
      (Eq.trans ?_ (congrArg (fun p => _ <$> _ <$> p) (randSFEOfBitOT_honest_handle_outer wIn wRand
        wOut C κ Cset nq sSlot sTail sMH sAG sD)).symm)
    refine Eq.trans ?_ (congrArg (Prod.map id _ <$> ·) (Functor.map_map _ _ _)).symm
    exact map_map_congr _ fun _ => rfl

/-- For every corruption set (including `Finset.univ` and `n = 0`), every outer-scheduling
environment has the same output distribution in the ideal execution with `randSFESimOfHCom2OT` as in
the one with `randSFESimOfBitOT`, over an arbitrary protocol `φ` on the ideal SFE network. -/
theorem eval_exec_randSFESimOfHCom2OT_outerEnv :
    (UC.exec φ (randSFESimOfHCom2OT n wIn wRand wOut C) Cset (randSFEOuterEnv Z) κ z).eval =
      (UC.exec φ (randSFESimOfBitOT n wIn wRand wOut C) Cset (randSFEOuterEnv Z) κ z).eval := by
  refine eval_exec_outerEnv_of_honest φ Cset Z κ z (authGMWSubFamilyOfHCom2OT n) _ fun _ => ?_
  refine eval_run_outerEnv (A₁ := HonestSim n wIn wRand wOut C (authGMWWordSimOfHCom2OT n) κ Cset)
    (A₂ := HonestSim n wIn wRand wOut C (authGMWWordSimOfBitOT n) κ Cset)
    (Prod.map (Prod.map Prod.snd id) id)
    (init_comp_map_fst _ (init_comp_map_fst _ (init_comp_map_snd _ _))) (fun nq => ?_) Z κ z
  rintro ⟨⟨⟨sSlot, ⟨sTail, sMH⟩, sAG⟩, sD⟩, ⟨⟩⟩
  refine (congrArg (_ <$> ·)
    (randSFEOfHCom2OT_honest_handle_outer wIn wRand wOut C κ Cset nq sTail sMH sAG sD)).trans
    (Eq.trans ?_ (congrArg (fun p => _ <$> _ <$> p) (randSFEOfBitOT_honest_handle_outer wIn wRand
      wOut C κ Cset nq sSlot sTail sMH sAG sD)).symm)
  refine Eq.trans ?_ (congrArg (Prod.map id _ <$> ·) (Functor.map_map _ _ _)).symm
  exact map_map_congr _ fun _ => rfl

end OuterEnv

/-! ### Exact boundary realizations -/

section Boundary

variable {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) {AdvQ AdvR : Type}

private theorem eval_exec_eq_of_advantage_empty {NQ NR : Type}
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    {π : (ℕ → ℕ) → Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR}
    {S : (ℕ → ℕ) → Adversary n (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n))}
    (h : Cset ≠ Finset.univ → ∀ cap Z κ z, advantage (π cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n _ _) (S cap) ∅ Z κ z ≤ 0)
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let ρ := maliciousGMWCircuitFamilyComposeProtocol n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) π
    (UC.exec (compose (randSFEHybrid n wRand) ρ) A Cset Z κ z).eval =
      (UC.exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (fullCorruptionSim (compose (randSFEHybrid n wRand) ρ)
          (HonestSim n wIn wRand wOut C S)) A) Cset Z κ z).eval := by
  intro ρ
  refine eval_exec_randSFECompose_eq C ρ _ A Cset Z κ z fun hne => ?_
  obtain rfl := hC.resolve_right hne
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change advantage ρ _ _ (maliciousGMWCircuitFamilyComposeSim n _ wOut _ S) ∅ _ κ z ≤ 0
  rw [advantage_maliciousGMWCircuitFamilyCompose_dummy_eq, advantage_compSim_dummy]
  exact h hne _ _ κ z

/-- `randSFEProtocolOfHCom2` with `randSFESimOfHCom2` realizes `fsfeRandCircuitFamily` with equal
output distributions at `Cset = ∅` and `Cset = Finset.univ`, for every `n`, adversary, and
environment: the commitment and MAC error terms both vanish without a corrupted party. -/
theorem eval_exec_randSFEOfHCom2_eq_of_empty_or_univ
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2NetQ n) (RandSFEOfHCom2NetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (UC.exec (randSFEProtocolOfHCom2 n wIn wRand wOut C) A Cset Z κ z).eval =
      (UC.exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfHCom2 n wIn wRand wOut C) A) Cset Z κ z).eval := by
  refine eval_exec_eq_of_advantage_empty wIn wRand wOut C hC (fun _ cap Z κ z => ?_) A Z κ z
  refine (advantage_triangle _ (authGMWWordProtocol n cap) _ _ (authGMWWordSimOfHCom2 n cap) _ ∅ _
    κ z).trans ?_
  rw [advantage_compSim]
  exact (add_le_add (advantage_authGMWWordOfHCom2_slot0_le n cap ∅ _ κ z)
    (advantage_authGMWWord_dummy_le n cap ∅ _ κ z)).trans_eq (by simp)

/-- `randSFEProtocolOfHCom2OT` with `randSFESimOfHCom2OT` realizes `fsfeRandCircuitFamily` with
equal output distributions at `Cset = Finset.univ`, and at every `Cset` when `n ≤ 1` (no party
pairs, hence no commitment or OT sessions), for every adversary and environment. -/
theorem eval_exec_randSFEOfHCom2OT_eq_of_univ_or_le_one
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFEOfHCom2OTNetQ n) (RandSFEOfHCom2OTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hC : Cset = Finset.univ ∨ n ≤ 1)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (UC.exec (randSFEProtocolOfHCom2OT n wIn wRand wOut C) A Cset Z κ z).eval =
      (UC.exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (compSim (randSFESimOfHCom2OT n wIn wRand wOut C) A) Cset Z κ z).eval := by
  refine eval_exec_eq_of_advantage_empty wIn wRand wOut C (hC.elim .inr fun hn =>
    Cset.eq_empty_or_nonempty.imp_right fun ⟨i, hi⟩ => Finset.eq_univ_of_forall fun j =>
      (Fin.ext (by omega) : j = i) ▸ hi) (fun hU cap Z κ z => ?_) A Z κ z
  have hn := hC.resolve_left hU
  have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
  dsimp only [authGMWWordSimOfHCom2OT]
  refine (advantage_triangle _ (authGMWWordProtocol n cap) _ _ (compSim
    (authGMWWordSimOfHCom2 n cap) (authGMWWordTailSimOfHCom2OT n cap)) _ ∅ _ κ z).trans ?_
  rw [advantage_compSim]
  refine (add_le_add (b := 0) (d := 0) ?_ ((advantage_authGMWWord_dummy_le n cap ∅ _ κ z).trans_eq
    (by simp))).trans_eq (add_zero 0)
  refine (advantage_triangle _ (authGMWWordProtocolOfHCom2 n cap) _ _
    (authGMWWordTailSimOfHCom2OT n cap) _ ∅ _ κ z).trans ?_
  rw [advantage_compSim]
  exact (add_le_add (advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap (C := ∅)
      (fun _ _ _ hj => (Finset.notMem_empty _ hj).elim) _ κ z)
    (advantage_authGMWWordOfHCom2_slot0_le n cap ∅ _ κ z)).trans_eq (by simp [hp])

end Boundary

/-! ### Full-corruption probe threshold -/

/-- **Exact full-corruption thresholds** for every protocol `ρ` composed into the coin-sharing
hybrid `randSFEHybrid n wRand`, every protocol `φ` on the ideal SFE network, and every honest-case
simulator `S` (in particular `randSFEProtocolOfBC`, `randSFEProtocolOfHCom2`, and
`randSFEProtocolOfHCom2OT`): on `bZ` coin-sharing probes the ideal run times out below
`ucPullBridgeFuel bZ 0 = 2 * bZ + 1` and accepts from there on, whereas the real run needs
`ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. The advantage is `1` below the real threshold (including equal
fuels for `bZ ≥ 1`) and `0` from it on: a scheduler timeout, not an attack. -/
theorem eval_run_ucTypedPushSystem_randSFECompose_univ_probe_threshold {n : ℕ} {NQ NR : Type}
    (wRand : ℕ → ℕ) (ρ : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR)
    (φ : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) (SFEBackdoor n)
      (SFEBackdoorReply n)) (S : Adversary n _ _ _ _) (κ bZ : ℕ) (z : List Bool) :
    let π := compose (randSFEHybrid n wRand) ρ
    let Z := repeatPushProbeEnv (.inr (.inl ())) bZ
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Finset.univ Z κ
    let ideal := ucTypedPushSystem φ (fullCorruptionSim π S) Finset.univ Z κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ f₁ f₂, ucPullBridgeFuel bZ 0 ≤ f₂ →
        Game.advantage (typedPushGame real z f₁) (typedPushGame ideal z f₂) =
          if f₁ < ucPullBridgeFuel bZ 1 then 1 else 0 := by
  intro π Z real ideal
  obtain ⟨hr₁, hr₂⟩ := eval_run_repeatPushProbeEnv_dummy π Finset.univ (.inr (.inl ())) κ z bZ
  obtain ⟨hi₁, hi₂⟩ := eval_run_repeatPushProbeEnv_of_reply φ (fullCorruptionSim π S) Finset.univ
    (.inr (.inl ())) κ z bZ (by
      rw [show fullCorruptionSim π S κ Finset.univ = localSim π κ Finset.univ from ite_eq_left rfl]
      exact fun _ => ⟨_, _, rfl⟩)
  refine ⟨hi₁, hi₂, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact advantage_typedPushGame_of_eval_run_eq_pure (hr₁ f₁ hf₁) (hi₂ f₂ hf₂)
  · exact advantage_typedPushGame_of_eval_run_eq_pure (hr₂ f₁ (not_lt.mp hf₁)) (hi₂ f₂ hf₂)

/-! ### Single-party honest completion and exact real-side threshold -/

/-- Honest single-party outer-scheduling environment for the 1-bit identity function (`n = 1`,
`wIn = 1`, `wRand = 0`, `wOut = 1`): party `0` submits `[b]`, 16 scheduling queries evaluate input
wire `0`, barrier wires `1, 2, 3`, and masked output wire `7` and open `3` and `7`, and party `0`
accepts iff it receives `some (.output [b])`. -/
@[expose] def randSFEOuterHonestEnv (b : Bool) :
    Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) (AuthGMWNetQ 1) AuthGMWNetR :=
  fun _ _ => queryParty (0 : Fin 1) (.input [b]) >>= fun _ =>
    ([.initZero 0,
      .startWire 0 0 (.input 0), .finishInputShare 0 0, .finalizeWire 0 (.input 0),
      .startWire 0 1 (.gate (.const false)), .finalizeWire 1 (.gate (.const false)),
      .startWire 0 2 (.gate (.xor 1 0)), .finalizeWire 2 (.gate (.xor 1 0)),
      .startWire 0 3 (.gate (.xor 2 2)), .finalizeWire 3 (.gate (.xor 2 2)),
      .startWire 0 7 (.gate (.xor 0 3)), .finalizeWire 7 (.gate (.xor 0 3)),
      .startOpen 0 3 0, .finalizeOpen 3 0, .startOpen 0 7 0, .finalizeOpen 7 0] :
      List (AuthGMWNetQ 1)).foldr (fun q acc => queryAdv q >>= fun _ => acc)
      (queryParty (0 : Fin 1) .query >>= fun out => pure (out == some (.output [b])))

section Honest

variable {m : ℕ} {SQ : Fin m → Type} {SR : Type} (b : Bool) (κ : ℕ) (z : List Bool)

private theorem isCostBounded_outerHonestEnv (cS cP cA : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (randSFEOuterEnv (SQ := SQ) (SR := SR) (randSFEOuterHonestEnv b) κ z)
      (16 * cA + 2 * cP) := by
  iterate 18
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨?_, fun _ => ?_⟩
    · simp only [Sum.elim_inl, Sum.elim_inr]
      omega
  exact .pure _ _

/-- `randSFEOuterHonestEnv b` over any hybrid network makes at most `18` calls and draws no private
coins. -/
theorem isQueryBounded_randSFEOuterEnv_honest :
    OracleComp.IsQueryBounded
      (randSFEOuterEnv (SQ := SQ) (SR := SR) (randSFEOuterHonestEnv b) κ z) 18 :=
  (isCostBounded_outerHonestEnv b κ z 1 1 1).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

private theorem eval_exec_honest_poly {AdvQ AdvR : Type}
    (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ AdvQ AdvR)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :
    (UC.exec (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
        fun _ => Circuit.wiring Boolean.signature id).toProtocol A ∅ Z κ z).eval =
      (UC.exec (fsfeRandPolyTime 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) Prod.snd).toProtocol A ∅
        Z κ z).eval :=
  eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (fun _ ⟨0, _⟩ => by simp) A ∅ Z z

private theorem honest_threshold {S : Adversary 1 _ _ _ _}
    {π : Protocol 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _}
    (hS : (S κ ∅).IsExtQueryBounded (randSFESimOfBitOTExtBound (∅ : Finset (Fin 1))))
    (hi : (UC.exec (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
        fun _ => Circuit.wiring Boolean.signature id).toProtocol S ∅
        (randSFEOuterEnv (SQ := SQ) (SR := SR) (randSFEOuterHonestEnv b)) κ z).eval =
      (UC.exec (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
        fun _ => Circuit.wiring Boolean.signature id).toProtocol
        (randSFESimOfBitOT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
          fun _ => Circuit.wiring Boolean.signature id) ∅
        (randSFEOuterEnv (randSFEOuterHonestEnv b)) κ z).eval)
    (hr : (UC.exec π (dummyAdversary 1 _ _) ∅
        (randSFEOuterEnv (SQ := SQ) (SR := SR) (randSFEOuterHonestEnv b)) κ z).eval =
      (UC.exec (fsfeRandCircuitFamily 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
        fun _ => Circuit.wiring Boolean.signature id).toProtocol
        (compSim S (dummyAdversary 1 _ _)) ∅ (randSFEOuterEnv (randSFEOuterHonestEnv b)) κ
        z).eval) :
    let Z := randSFEOuterEnv (SQ := SQ) (SR := SR) (randSFEOuterHonestEnv b)
    let real := ucTypedPushSystem π (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      Prod.snd).toProtocol S ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 101 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ f₁ f₂, 101 ≤ f₂ → Game.advantage (typedPushGame real z f₁) (typedPushGame ideal z f₂) =
        if f₁ ≤ 68 then 1 else 0 := by
  intro Z real ideal
  rw [show randSFESimOfBitOTExtBound (∅ : Finset (Fin 1)) = 2 by decide] at hS
  replace hi := hi.trans (eval_exec_randSFEOfBitOT_honest b κ z).2
  rw [exec_compSim, absorbAdversary_dummy, hi] at hr
  have hlo (f) (hf : f ≤ 68) : (TypedPush.run real z f).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ Z κ z (k := 68)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hf
  have hhi (f) (hf : 69 ≤ f) : (TypedPush.run real z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 1 _ _) ∅ _ κ z
      (isCostBounded_outerHonestEnv b κ z 0 2 4) (Machine.isExtQueryBounded_id _) hf, hr,
      PMF.pure_map]
  have hid (f) (hf : 101 ≤ f) : (TypedPush.run ideal z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z
      (isCostBounded_outerHonestEnv b κ z 0 2 6) hS hf,
      ← eval_exec_honest_poly, hi, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact advantage_typedPushGame_of_eval_run_eq_pure (hlo f₁ hf₁) (hid f₂ hf₂)
  · exact advantage_typedPushGame_of_eval_run_eq_pure (hhi f₁ (by omega)) (hid f₂ hf₂)

/-- **Honest completion and exact real threshold of `randSFEProtocolOfHCom2`** for the 1-bit
identity function at `n = 1`, `Cset = ∅`: the real run times out for `f ≤ 68` and outputs
`some true` for `f ≥ 69` (below `ucPullBridgeFuel 18 1 = 73`), and the ideal run with
`randSFESimOfHCom2` outputs `some true` from `101` on (below `ucPullBridgeFuel 18 2 = 109`), so the
advantage drops from `1` to `0` at real fuel `69`. -/
theorem eval_run_ucTypedPushSystem_randSFEOfHCom2_honest_threshold :
    let C : (κ : ℕ) → Circuit Boolean.signature (1 * 1 + 0) (1 * 1) :=
      fun _ => Circuit.wiring Boolean.signature id
    let Z := randSFEOuterEnv (randSFEOuterHonestEnv b)
    let real := ucTypedPushSystem (randSFEProtocolOfHCom2 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      C) (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      Prod.snd).toProtocol (randSFESimOfHCom2 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C) ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 101 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ f₁ f₂, 101 ≤ f₂ → Game.advantage (typedPushGame real z f₁) (typedPushGame ideal z f₂) =
        if f₁ ≤ 68 then 1 else 0 :=
  honest_threshold b κ z (isExtQueryBounded_randSFESimOfHCom2 1 _ _ _ _ κ ∅)
    (eval_exec_randSFESimOfHCom2_outerEnv _ ∅ _ κ z)
    (eval_exec_randSFEOfHCom2_eq_of_empty_or_univ _ _ _ _ _ (.inl rfl) _ κ z)

/-- **Honest completion and exact real threshold of `randSFEProtocolOfHCom2OT`** for the 1-bit
identity function at `n = 1`, `Cset = ∅`: the real run times out for `f ≤ 68` and outputs
`some true` for `f ≥ 69` (below `ucPullBridgeFuel 18 1 = 73`), and the ideal run with
`randSFESimOfHCom2OT` outputs `some true` from `101` on (below `ucPullBridgeFuel 18 2 = 109`), so
the advantage drops from `1` to `0` at real fuel `69`. -/
theorem eval_run_ucTypedPushSystem_randSFEOfHCom2OT_honest_threshold :
    let C : (κ : ℕ) → Circuit Boolean.signature (1 * 1 + 0) (1 * 1) :=
      fun _ => Circuit.wiring Boolean.signature id
    let Z := randSFEOuterEnv (randSFEOuterHonestEnv b)
    let real := ucTypedPushSystem (randSFEProtocolOfHCom2OT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      C) (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfeRandPolyTime 1 (fun _ => 1) (fun _ => 0) (fun _ => 1)
      Prod.snd).toProtocol (randSFESimOfHCom2OT 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) C) ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 101 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ f₁ f₂, 101 ≤ f₂ → Game.advantage (typedPushGame real z f₁) (typedPushGame ideal z f₂) =
        if f₁ ≤ 68 then 1 else 0 :=
  honest_threshold b κ z (isExtQueryBounded_randSFESimOfHCom2OT 1 _ _ _ _ κ ∅)
    (eval_exec_randSFESimOfHCom2OT_outerEnv _ ∅ _ κ z)
    (eval_exec_randSFEOfHCom2OT_eq_of_univ_or_le_one _ _ _ _ _ (.inr le_rfl) _ κ z)

end Honest

end Cslib.Crypto.Protocols.UC
