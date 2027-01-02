/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfEUFCMA.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Tactic.SuppCases

/-!
# Budget Sharpness and Fuel-Timeout Separations for `reactiveRandProtocolOfEUFCMA`

Proves pre-state sharpness of `reactiveRandSimOfEUFCMAExtBound` across every non-full-corruption
regime, together with three initial-state `UC.TypedPush` fuel-timeout separations for
`reactiveRandProtocolOfEUFCMA` and `reactiveRandSimOfEUFCMA` in `ucTypedPushSystem`.

## Model and scope

Every result is original library infrastructure, holding for every
`S : WordSignatureScheme`, `t : ℕ`, `cfg`, `wRand`, `C`, and (for fuel separations) `F`, with no
`S.EUFCMA`, `hCeval`, or corruption-threshold hypothesis.

* **Pre-state budget sharpness:** whenever `0 < cfg.maxRounds κ`, `reactiveRandSimOfEUFCMAExtBound`
  cannot be lowered over arbitrary simulator pre-states (as quantified by
  `Machine.IsExtQueryBounded`): at `n = 1, Cset = ∅` via `startOpen` (refuting `2`), at
  `n ≥ 2, Cset = ∅` via `finalizeOpen` on round `0`'s zero barrier (refuting `1`), at every nonempty
  proper `Cset` via `finalizeWire` on round `0`'s zero barrier (refuting `Cset.card`), and at every
  nonempty proper `Cset` with `0 < cfg.wOut κ` via `sendOpen` on round `0`'s first masked output
  wire of a corrupted party (refuting `2`). Together these refute
  `reactiveRandSimOfEUFCMAExtBound Cset - 1` for every `Cset ≠ Finset.univ` whenever
  `0 < cfg.maxRounds κ` and `Cset.card = 1 → 0 < cfg.wOut κ`. When `cfg.maxRounds κ = 0`,
  `reactiveSFECap` is `0` so wire queries are out of bounds and the budget is only an upper bound;
  when `Cset.card = 1` and `cfg.wOut κ = 0`, no output wire triggers the third `queryOpen` query.
  These refutations construct explicit pre-states and do not claim reachability from `init`.
* **Initial-state fuel-timeout separations:** reusing `TypedPush.repeatPushProbeEnv`,
  `TypedPush.pushProbeEnv`, and `TypedPush.advantage_typedPushGame_of_eval_run_eq_pure`
  (complementing `uc-typedpush-pullbridge-fuel-sharpness`): (1) at `Cset = Finset.univ` (all `n`,
  all `bZ`), `repeatPushProbeEnv` on `.inr (.inl ())` has exact ideal threshold
  `ucPullBridgeFuel bZ 0` vs. real `ucPullBridgeFuel bZ 1`; (2) at `n = 1, Cset = ∅` with
  `0 < cfg.maxRounds κ`, `pushProbeEnv` on `.step (.startOpen 0 0 0)` reverses the ordering, with
  exact ideal threshold `7` (timeout at `≤ 6`, below `9 = ucPullBridgeFuel 1 3` because
  `zeroCommitted = false` at `init`) vs. real `5`; and (3) on `.step .abort`, `repeatPushProbeEnv`
  has exact ideal threshold `ucPullBridgeFuel bZ 0` at `Cset = ∅` and `ucPullBridgeFuel bZ 1` for
  every nonempty proper `Cset`. All timeout gaps are scheduler timeouts, not protocol attacks.

## Main results

* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_one_two`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_card`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_two`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_reactiveRandSimOfEUFCMA_pred`: pre-state
  sharpness of `reactiveRandSimOfEUFCMAExtBound`.
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_univ_repeat_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_one_startOpen_threshold`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_abort_repeat_threshold`:
  initial-state `ucTypedPushSystem` fuel-timeout separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  AuthGMWSimWordState AuthGMWBCRelay AuthGMWWordState
open AuthGMWSim (IdealNetSpec pivot? isPivot forCorrupt)

/-! ### Shared peeling, layout, and witness helpers -/

private abbrev HonestSimOfEUFCMA (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :=
  compSim (reactiveRandHonestSim n cfg wRand)
    (hybridSim (reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C))

private abbrev HonestRun {n : ℕ} {α : Type} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n))
    (p : ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) α) (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded
    ((reactiveRandHonestSim n cfg wRand κ Cset).runFrom
      (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) p) PUnit.unit) b

private abbrev runRSFE {n : ℕ} {α : Type} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) (κ : ℕ)
    (Cset : Finset (Fin n)) (p : ProbOracleComp (IdealNetSpec n) α) (sD : DenseAuthState n) :=
  (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
    (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      ((reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) p) sD)) PUnit.unit

private abbrev RSFESimRun {n : ℕ} {α : Type} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) (κ : ℕ)
    (Cset : Finset (Fin n)) (p : ProbOracleComp (IdealNetSpec n) α) (sD : DenseAuthState n)
    (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded (runRSFE cfg wRand C κ Cset p sD) b

private theorem runFrom_honest_query_bind {n : ℕ} {α : Type} (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (q : ReactiveSFEIdealQ n)
    (k : ReactiveSFEIdealR n →
      ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) α) :
    (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) PUnit.unit =
      queryNet (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) (.inr (.inr q))) >>= fun r =>
        (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (k (subReply (reactiveRandSimReply (.inr (.inr q)) r)))) PUnit.unit := rfl

private theorem runFrom_rsfe_query_bind {n : ℕ} {α : Type} (detCfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n detCfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) :
    (reactiveSFESim n detCfg C κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) sD =
      reactiveSFESimHandle n detCfg C κ Cset (.inr (.inr q)) sD >>= fun p =>
        (reactiveSFESim n detCfg C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2 := rfl

private theorem peel_honest_query {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {κ b : ℕ} {Cset : Finset (Fin n)} {q : ReactiveSFEIdealQ n}
    {k : ReactiveSFEIdealR n →
      ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) α}
    (h : HonestRun cfg wRand κ Cset (queryNet q >>= k) b) :
    1 ≤ b ∧ ∀ r, HonestRun cfg wRand κ Cset
      (k (subReply (reactiveRandSimReply (.inr (.inr q)) r))) (b - 1) :=
  OracleComp.IsCostBounded.liftBind_iff.mp h

private theorem run_back_poll {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)} {κ w : ℕ}
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) {bq : AuthGMWBackQ n}
    (hbq : reactiveSFEBackQWire? bq = some w)
    (hw : w < reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    (sD : DenseAuthState n) (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α) :
    runRSFE cfg wRand C κ Cset (AuthGMWSim.qIdealBack bq >>= k) sD =
      queryNet (.inr (.query (w / gmwCodeCap 1 (cfg.wState κ + n * (cfg.wIn κ + wRand κ))
        (C κ).code))) >>= fun r =>
        let sub := match r with | .inr (.status st) => st.submitted | _ => fun _ => false
        (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (reactiveSFESimBackPost (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
              (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset bq w
              (sD.normalizeCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)) sub >>=
              fun p => (reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
                (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
                  (NetQ := Unit) (NetR := Unit)
                  (match subReply p.1 with | .inr br => k br | .inl _ => k .ack)) p.2))
          PUnit.unit := by
  dsimp only [runRSFE, AuthGMWSim.qIdealBack]
  rw [bind_assoc, runFrom_rsfe_query_bind]
  dsimp only [reactiveSFESimHandle, reactiveSFESimBack]
  rw [ite_eq_right hneU, hbq]
  dsimp only
  rw [ite_eq_left hw]
  dsimp only [reactiveSFEPollSubmitted]
  rw [bind_assoc, bind_assoc, runFrom_honest_query_bind]
  refine bind_congr fun r => ?_
  have hcongr (sub : Fin n → Bool) :
      (reactiveSFESimBackPost (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
        (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset bq w
        (sD.normalizeCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)) sub >>= fun p =>
        (reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((match subReply p.1 with | .inr br => pure br | .inl _ => pure .ack) >>= k)) p.2) =
      (reactiveSFESimBackPost (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
        (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset bq w
        (sD.normalizeCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)) sub >>= fun p =>
        (reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (match subReply p.1 with | .inr br => k br | .inl _ => k .ack)) p.2) :=
    bind_congr fun p => by cases subReply p.1 <;> rfl
  rcases r with _ | (_ | _) <;>
    exact congrArg (fun m => (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
      (liftSubNet m) PUnit.unit) (hcongr _)

private theorem peel_back_poll {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)} {κ b w : ℕ}
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) {bq : AuthGMWBackQ n}
    (hbq : reactiveSFEBackQWire? bq = some w)
    (hw : w < reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    {sD : DenseAuthState n} (hsD : sD.Valid (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ))
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : RSFESimRun cfg wRand C κ Cset (AuthGMWSim.qIdealBack bq >>= k) sD b) :
    1 ≤ b ∧ ∀ sub : Fin n → Bool, HonestRun cfg wRand κ Cset
      (reactiveSFESimBackPost (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
        (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset bq w sD sub >>= fun p =>
        (reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (match subReply p.1 with | .inr br => k br | .inl _ => k .ack)) p.2) (b - 1) := by
  dsimp only [RSFESimRun] at h
  rw [run_back_poll hneU hbq hw sD k, DenseAuthState.normalizeCap_eq_self_of_valid hsD] at h
  obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  exact ⟨hle, fun sub => hk (.inr (.status ⟨sub, fun _ => false, false⟩))⟩

private theorem peel_foldlM_corrupt {n k : ℕ} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (Cset : Finset (Fin n)) (P : m α → ℕ → Prop) (step : Fin n → m Unit)
    (hstep : ∀ j ∈ Cset, ∀ {b} (g : Unit → m α), P (step j >>= g) b → k ≤ b ∧ P (g ()) (b - k))
    (g : Unit → m α) {b : ℕ}
    (h : P ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= g)
      b) :
    k * Cset.card ≤ b ∧ P (g ()) (b - k * Cset.card) := by
  have hcnt : (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
    have hf : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
    have hu : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
    rw [← hf, Finset.card_def, Finset.filter_val, hu, Multiset.filter_coe,
      Multiset.coe_card, List.countP_eq_length_filter]
  suffices ∀ (l : List (Fin n)) {b},
      P (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= g) b →
        k * l.countP (fun x => decide (x ∈ Cset)) ≤ b ∧
          P (g ()) (b - k * l.countP (fun x => decide (x ∈ Cset))) from
    hcnt ▸ this (List.finRange n) h
  intro l
  induction l with
  | nil => exact fun hm => ⟨Nat.zero_le _, by simpa using hm⟩
  | cons j l ih =>
    intro b hm
    simp only [List.foldlM_cons, List.countP_cons] at hm ⊢
    by_cases hj : j ∈ Cset
    · simp only [hj, ↓reduceIte, decide_true, bind_assoc, Nat.mul_add, Nat.mul_one] at hm ⊢
      obtain ⟨h1, h2⟩ := hstep j hj _ hm
      obtain ⟨h3, h4⟩ := ih h2
      exact ⟨by omega, by rwa [Nat.add_comm, ← Nat.sub_sub]⟩
    · simp only [hj, ↓reduceIte, decide_false, pure_bind] at hm ⊢
      exact ih hm

private theorem simRun_of_bounded {S : WordSignatureScheme} {n t : ℕ} {cfg : ReactiveSFEParams}
    {wRand : ℕ → ℕ} {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)}
    {κ b : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (h : (reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).IsExtQueryBounded b)
    (nq : AuthGMWBCNetQ n)
    (sBC : (authGMWSimWordOfBC n
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sD : DenseAuthState n) :
    RSFESimRun cfg wRand C κ Cset
      (((authGMWSimWordOfBC n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).handle
        (.inr (.outer nq))).run sBC) sD b := by
  let cap := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C
  obtain ⟨sEUF, _⟩ := (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
    (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
    (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).init.eval.support_nonempty
  obtain ⟨sTail, _⟩ := (authGMWWordTailSimOfBCBitOT n cap κ Cset).init.eval.support_nonempty
  have hS : reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset =
      HonestSimOfEUFCMA S t cfg wRand C κ Cset := ite_eq_right hneU
  rw [hS] at h
  have h0 := h (reactiveRandOfEUFCMAOuterQ nq) (((sEUF, (sTail, sBC)), sD), PUnit.unit)
  rw [reactiveRandOfEUFCMA_honest_handle_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

private theorem bcSim_handle_private {m : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin (m + 2)))
    {nq : AuthGMWNetQ (m + 2)} (hbk : nq.bcKey = none) (hpr : privateRead? nq = none)
    (sR : AuthGMWBCRelayState (m + 2)) (sAG : AuthGMWSimWordState (m + 2)) :
    ((authGMWSimWordOfBC (m + 2) cap κ Cset).handle (.inr (.outer (.step nq)))).run (sR, sAG) =
      (fun res => (Sum.inr (Sum.inl AuthGMWNetR.ack), (sR, res.2))) <$>
        simNetWord κ (cap κ) Cset nq sAG := by
  change ((compSim (authGMWSimWord (m + 2) cap) (authGMWBCRelay (m + 2) cap) κ Cset).handle
    (.inr (.outer (.step nq)))).run (sR, sAG) = _
  dsimp only [compSim, Machine.comp, authGMWBCRelay, relayOuter, StateT.run]
  rw [hbk]
  dsimp only [relayPrivate]
  rw [hpr]
  simp only [relayCall, bind_pure_comp, Functor.map_map, Machine.runFrom_map,
    Machine.runFrom_query, authGMWSimWord, handleWord, StateT.run]
  rfl

private theorem bcSim_one_startOpen (cap : ℕ → ℕ) {κ : ℕ} (h0 : 0 < cap κ)
    (bc : MultiBCState 1) (sAG : AuthGMWSimWordState 1) :
    ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run
        ({ base := { bc := bc } }, sAG) =
      AuthGMWSim.qIdealBack (.queryWire 0 (.gate (.const false))) >>= fun _ =>
        AuthGMWSim.qIdealBack (.queryOpen 0 0) >>= fun _ =>
          (fun sAG' => (Sum.inr (Sum.inl AuthGMWNetR.ack), ({ base := { bc := bc } }, sAG'))) <$>
            simStartOpenWord κ (cap κ) ∅ 0 0 0 sAG := by
  change ((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ ∅).handle
    (.inr (.outer (.step (.startOpen 0 0 0))))).run ({ base := { bc := bc } }, sAG) = _
  dsimp only [compSim, Machine.comp, relayOne, relay1Outer, AuthGMWNetQ.bcKey,
    AuthGMWBCKey.sender, AuthGMWBCKey.valid, relay1OpenReady, AuthGMWWordState.PubState.get,
    StateT.run]
  simp only [Finset.notMem_empty, not_false_eq_true, decide_eq_true h0, and_self, ↓reduceIte,
    List.contains_nil, Bool.false_eq_true, Bool.false_and, Option.elim_none, relay1BackCall,
    relay1SimCall, bind_map_left, map_bind, bind_assoc, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_map, peekSim, authGMWSimWord,
    handleWord, simNetWord, StateT.run, AuthGMWSim.qIdealBack, bind_pure_comp, Functor.map_map]
  refine bind_congr fun r₁ => ?_
  cases r₁ <;> simp only [pure_bind] <;> refine bind_congr fun r₂ => ?_ <;>
    cases r₂ <;> simp only [pure_bind] <;> rfl

private theorem simRun_private_of_bounded {S : WordSignatureScheme} {m t : ℕ}
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily (m + 2) (reactiveRandDetCfg cfg wRand)}
    {κ b : ℕ} {Cset : Finset (Fin (m + 2))} (hneU : Cset ≠ Finset.univ)
    (h : (reactiveRandSimOfEUFCMA S (m + 2) t cfg wRand C κ Cset).IsExtQueryBounded b)
    {nq : AuthGMWNetQ (m + 2)} (hbk : nq.bcKey = none) (hpr : privateRead? nq = none)
    (sAG : AuthGMWSimWordState (m + 2)) (sD : DenseAuthState (m + 2)) :
    RSFESimRun cfg wRand C κ Cset
      (simNetWord κ (reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ) Cset nq sAG)
      sD b := by
  have h0 := simRun_of_bounded hneU h (.step nq) ({ bc := MultiBCState.init 0 1 Cset }, sAG) sD
  rw [bcSim_handle_private _ κ Cset hbk hpr] at h0
  let G := reactiveSFESim (m + 2) (reactiveRandDetCfg cfg wRand) C κ Cset
  let H := reactiveRandHonestSim (m + 2) cfg wRand κ Cset
  let sD₀ : G.State := sD
  let sH₀ : H.State := PUnit.unit
  have hm {α β} (f : α → β) (p : ProbOracleComp (IdealNetSpec (m + 2)) α) :
      H.runFrom (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) (G.runFrom (liftSubNet (In := ReactiveSFEInput)
          (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit) (f <$> p)) sD₀)) sH₀ =
      Prod.map (Prod.map f id) id <$> H.runFrom (liftSubNet (In := ReactiveSFEInput)
        (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit)
        (G.runFrom (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) p) sD₀)) sH₀ := by
    dsimp only [liftSubNet]
    rw [OracleComp.interpret_map, Machine.runFrom_map, OracleComp.interpret_map,
      Machine.runFrom_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp
    (Eq.mp (congrArg (fun p => ProbOracleComp.IsQueryBounded p b) (hm _ _)) h0)

private theorem stride_le_cap {n : ℕ} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {κ : ℕ}
    (hR : 0 < cfg.maxRounds κ) :
    gmwCodeCap 1 (cfg.wState κ + n * (cfg.wIn κ + wRand κ)) (C κ).code ≤
      reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ :=
  Nat.le_mul_of_pos_left _ hR

private theorem setRow_getD_self {n : ℕ} {α : Type} {l : List (Fin n → α)} {w : ℕ}
    (hw : w < l.length) (row d : Fin n → α) (j : Fin n) :
    (DenseAuthState.setRow l w row).getD w d j = row j := by
  simp [DenseAuthState.setRow, List.getD_eq_getElem?_getD, hw, Vector.get, Fin.cast]

private theorem foldl_fix {α β : Type} (f : α → β → α) (a : α) (l : List β)
    (h : ∀ x ∈ l, f a x = a) : l.foldl f a = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem zeroBarrier_lt_stride (mIn : ℕ) (code : Cslib.Complexity.CircuitCode) :
    gmwZeroBarrier 1 mIn < gmwCodeCap 1 mIn code := by
  simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
  omega

private theorem sdiff_nonempty_of_ne_univ {n : ℕ} {Cset : Finset (Fin n)}
    (hneU : Cset ≠ Finset.univ) : (Finset.univ \ Cset).Nonempty :=
  Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))

private theorem eq_univ_of_nonempty_fin_one {Cset : Finset (Fin 1)} (h : Cset.Nonempty) :
    Cset = Finset.univ :=
  let ⟨i, hi⟩ := h
  Finset.eq_univ_of_forall fun j => (Fin.eq_zero j).trans (Fin.eq_zero i).symm ▸ hi

private def witnessDense {n : ℕ} (M : ℕ) (ws : List (Option Bool))
    (wc : Option (AuthGMWWireOp n)) (opd : List (Fin n → Bool)) : DenseAuthState n where
  wires := ws
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => wc)
  openVote := List.replicate M (fun _ _ => true)
  opened := opd
  aborted := false
  canAbort := true

private theorem witnessDense_valid {n : ℕ} (M : ℕ) {ws : List (Option Bool)}
    {wc : Option (AuthGMWWireOp n)} {opd : List (Fin n → Bool)}
    (hws : ws.length = M) (hwc : ∀ o, wc = some o → o.inBounds M = true)
    (hopd : opd.length = M) : (witnessDense M ws wc opd).Valid M :=
  ⟨hws, by simp [witnessDense], by simp [witnessDense], by simp [witnessDense], hopd,
    fun _ hr _ o h => hwc o (by rwa [List.eq_of_mem_replicate hr] at h)⟩

private theorem peel_forCorrupt_noop {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)} {κ b : ℕ}
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (f : Fin n → AuthGMWInput n) (hf : ∀ j w, f j ≠ .queryOpen w)
    (k : Unit → ProbOracleComp (IdealNetSpec n) α) {sD : DenseAuthState n}
    (hsD : sD.Valid (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ))
    (hfix : ∀ j ∈ Cset,
      (sD.stepInput (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) j (f j)).2 = sD)
    (h : RSFESimRun cfg wRand C κ Cset (forCorrupt Cset f >>= k) sD b) :
    RSFESimRun cfg wRand C κ Cset (k ()) sD b := by
  have hp := (peel_foldlM_corrupt (k := 0) Cset (fun p b' => RSFESimRun cfg wRand C κ Cset p sD b')
    (fun j => AuthGMWSim.qIdealParty j (f j) >>= fun _ => pure ())
    (fun j hj {b'} g hm => ⟨Nat.zero_le _, by
      simp only [AuthGMWSim.qIdealParty, bind_assoc, pure_bind] at hm
      dsimp only [RSFESimRun, runRSFE] at hm
      rw [runFrom_rsfe_query_bind] at hm
      dsimp only [reactiveSFESimHandle] at hm
      rw [ite_eq_right hneU, ite_eq_left hj,
        DenseAuthState.normalizeCap_eq_self_of_valid hsD] at hm
      have hne := hf j
      have hfj' := hfix j hj
      cases hfj : f j <;> first
        | exact absurd hfj (hne _)
        | (rw [hfj] at hfj'
           simpa only [hfj, hfj', pure_bind, subReply, Nat.sub_zero] using hm)⟩) k h).2
  simpa only [Nat.zero_mul, Nat.sub_zero] using hp

private theorem peel_deliverOpen_r0 {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)} {κ b w : ℕ}
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) {p : Fin n}
    {opd : List (Fin n → Bool)}
    (hopd : opd.length = reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    (hwS : w < gmwCodeCap 1 (cfg.wState κ + n * (cfg.wIn κ + wRand κ)) (C κ).code)
    (hwM : w < reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    (hmem : w ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0 p)
    (hfalse : opd.getD w (fun _ => false) p = false)
    (hsend : (if p ∈ Cset then true else
      (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0 p).all
        fun u => (DenseAuthState.setRow opd w
          (Function.update (opd.getD w (fun _ => false)) p true)).toArray.getD u
            (fun _ => false) p) = true)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : RSFESimRun cfg wRand C κ Cset
      (forCorrupt Cset (fun _ => .openTo w p) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w p) >>= k)
      (witnessDense (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
        (List.replicate (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) (some false))
        none opd) b) :
    1 ≤ b - 1 ∧ ∃ s₂ : DenseAuthState n,
      s₂.Valid (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) ∧
      s₂.opened.getD w (fun _ => false) p = true ∧
      RSFESimRun cfg wRand C κ Cset (k .ack) s₂ (b - 1 - 1) := by
  set M := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ
  let sD := witnessDense M (List.replicate M (some false)) none opd
  have hsD : sD.Valid M := witnessDense_valid M (by simp) (fun _ h => by cases h) hopd
  have h0 := peel_forCorrupt_noop hneU (fun _ => .openTo w p) (fun _ _ => by simp) _ hsD
    (fun _ _ => by simp [DenseAuthState.stepInput, sD, witnessDense, hwM,
      List.getD_eq_getElem?_getD]) h
  have h1 := (peel_back_poll hneU rfl hwM hsD k h0).2 (fun _ => true)
  let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset
    (fun _ => true) 0 w sD
  have hs₁ : s₁.Valid M := reactiveSFESyncWire_valid hsD _ _ _ _ _ _ _
  have hallV : (List.finRange n).all
      (fun j => s₁.openVote.getD w (fun _ _ => false) p j) = true :=
    List.all_eq_true.mpr fun j _ => by
      dsimp only [s₁, reactiveSFESyncWire]
      rw [setRow_getD_self (by simp [sD, witnessDense, hwM])]
      simp [sD, witnessDense, hwM, hmem, Vector.get, Fin.cast]
  let opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) p true)
  have hsb : s₁.stepBackdoor M (.deliverOpen w p) = (.ack, { s₁ with opened := opd' }) := by
    dsimp only [DenseAuthState.stepBackdoor]
    rw [hallV]
    simp [hwM, s₁, reactiveSFESyncWire, sD, witnessDense, hfalse, opd', List.getD_eq_getElem?_getD]
  have htrue : opd'.getD w (fun _ => false) p = true := by
    rw [setRow_getD_self (hopd.symm ▸ hwM), Function.update_self]
  dsimp only [reactiveSFESimBackPost] at h1
  rw [Nat.div_eq_of_lt hwS,
    show reactiveSFESyncWire M _ _ _ Cset (fun _ => true) 0 w sD = s₁ from rfl, hsb] at h1
  dsimp only [reactiveSFEDeliverOpenSync, s₁, reactiveSFESyncWire, sD, witnessDense] at h1
  rw [htrue, hfalse, Bool.not_false, Bool.and_self, ite_eq_left rfl, hsend, ite_eq_left rfl] at h1
  simp only [bind_assoc, pure_bind] at h1
  obtain ⟨hle, h2⟩ := peel_honest_query h1
  have hs₂ := hs₁.stepBackdoor (.deliverOpen w p)
  rw [hsb] at hs₂
  exact ⟨hle, { s₁ with opened := opd' }, hs₂, htrue, h2 (.inr .ack)⟩

private def witnessPadHM (mId : ℕ) (ids : List ℕ) : HComMulWordState :=
  let c := mId + ids.sum + 1
  let bk : HComWordState := { cap := c, opened := [(ids, false)], openDelivered := [ids] }
  { HComMulWordState.init c ∅ with
    hcomAnd := { HComAndWordState.init c with hcom := { bank0 := bk, bank1 := bk } }
    flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }

private theorem pairReply_witnessPadHM_mul {n : ℕ} (mId : ℕ) (ids : List ℕ)
    {i j : Fin n} (hne : i ≠ j) :
    authGMWExtractMulShare (pairReplyWord (fun _ => witnessPadHM mId ids) i j (.queryMul mId)) =
      some false := by
  dsimp only [pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  simp [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, HComMulWordState.cap,
    HComMulWordState.init, mkBool2, witnessPadHM, authGMWExtractMulShare,
    Nat.lt_succ_of_le (Nat.le_add_right mId ids.sum)]

private theorem pairReply_witnessPadHM_open {n : ℕ} (mId : ℕ) (ids : List ℕ)
    {i j : Fin n} (hne : i ≠ j) :
    authGMWExtractPairOpened ids
      (pairReplyWord (fun _ => witnessPadHM mId ids) i j (.queryOpen ids)) = some false := by
  have hle : ∀ x ∈ ids, x ≤ mId + ids.sum := fun x hx =>
    Nat.le_add_left_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx)
  dsimp only [pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  rcases (by omega : pairRoleOf i j = 0 ∨ pairRoleOf i j = 1) with hr | hr <;>
    simp [hr, HComMulState.stepHComAnd, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepReceiver, HComMulWordState.toHComMulState, HComMulWordState.cap,
      HComAndWordState.toHComAndState_hcom, HCom2WordState.toHCom2State, HCom2WordState.bank,
      HComWordState.toHComState, HComAndOutput.toMul, HComOutput.toAnd, witnessPadHM,
      authGMWExtractPairOpened, ite_eq_left hle]

/-! ### Pre-state sharpness of `reactiveRandSimOfEUFCMAExtBound` -/

section PreStateSharpness

variable (S : WordSignatureScheme) (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)

/-- The single-party budget `reactiveRandSimOfEUFCMAExtBound ∅ = 3` is sharp at `n = 1` over
arbitrary simulator pre-states whenever `0 < cfg.maxRounds κ`: `.step (.startOpen 0 0 0)` triggers
`relay1OpenReady`'s two backdoor peeks (`queryWire` and `queryOpen`) plus `simStartOpenWord`'s
`queryOpen`, emitting `3` external queries. -/
theorem not_isExtQueryBounded_reactiveRandSimOfEUFCMA_one_two
    (C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand))
    {κ : ℕ} (hR : 0 < cfg.maxRounds κ) :
    ¬ (reactiveRandSimOfEUFCMA S 1 t cfg wRand C κ ∅).IsExtQueryBounded 2 := fun h => by
  let M := reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C κ
  have h0M : 0 < M := lt_of_lt_of_le (reactiveSFECodeStride_pos 1 _ _ _)
    (stride_le_cap cfg wRand C hR)
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ M ∅ with
    st := { party := fun _ => { wire := { zeroCommitted := true, ready := [0] } } } }
  have hsD : (DenseAuthState.empty M false : DenseAuthState 1).Valid M :=
    DenseAuthState.valid_empty M false
  have h0 := simRun_of_bounded hne h (.step (.startOpen 0 0 0))
    ({ base := { bc := MultiBCState.init 0 1 ∅ } }, sAG) (.empty M false)
  rw [bcSim_one_startOpen (reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C) h0M] at h0
  obtain ⟨k, hk⟩ : ∃ k, simStartOpenWord κ M ∅ 0 0 0 sAG =
      AuthGMWSim.qIdealBack (.queryOpen 0 0) >>= k := by
    simp only [simStartOpenWord, sAG, Finset.notMem_empty, ↓reduceIte, decide_eq_true h0M,
      Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or, List.contains_nil,
      Bool.and_self]
    exact ⟨_, rfl⟩
  rw [show reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C κ = M from rfl, hk, map_bind] at h0
  have h1 := (peel_back_poll hne rfl h0M hsD _ h0).2 (fun _ => false)
  dsimp only [reactiveSFESimBackPost] at h1
  rw [pure_bind] at h1
  let r0 := 0 / gmwCodeCap 1 (cfg.wState κ + 1 * (cfg.wIn κ + wRand κ)) (C κ).code
  have hs1 := (reactiveSFESyncWire_valid hsD (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code ∅
    (fun _ => false) r0 0).stepBackdoor (.queryWire 0 (.gate (.const false)))
  have h2 := (peel_back_poll hne rfl h0M hs1 _ h1).2 (fun _ => false)
  dsimp only [reactiveSFESimBackPost] at h2
  rw [pure_bind] at h2
  have hs2 := (reactiveSFESyncWire_valid hs1 (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code ∅
    (fun _ => false) r0 0).stepBackdoor (.queryOpen 0 0)
  exact Nat.not_succ_le_zero 0 (peel_back_poll hne rfl h0M hs2 _ h2).1

/-- The all-honest budget `reactiveRandSimOfEUFCMAExtBound ∅ = 2` is sharp for every `n ≥ 2` over
arbitrary simulator pre-states whenever `0 < cfg.maxRounds κ`: `.step (.finalizeOpen w 0)` on round
`0`'s zero barrier polls round `0` and delivers party `0`'s output, emitting `2` external
queries. -/
theorem not_isExtQueryBounded_reactiveRandSimOfEUFCMA_empty_one
    {n : ℕ} (hn : 2 ≤ n) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {κ : ℕ} (hR : 0 < cfg.maxRounds κ) :
    ¬ (reactiveRandSimOfEUFCMA S n t cfg wRand C κ ∅).IsExtQueryBounded 1 := by
  rcases n with _ | _ | m
  · omega
  · omega
  intro h
  let mIn := cfg.wState κ + (m + 2) * (cfg.wIn κ + wRand κ)
  set M := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ
  let w := gmwZeroBarrier 1 mIn
  have hwS : w < gmwCodeCap 1 mIn (C κ).code := zeroBarrier_lt_stride mIn (C κ).code
  have hwM : w < M := lt_of_lt_of_le hwS (stride_le_cap cfg wRand C hR)
  have hne : (∅ : Finset (Fin (m + 2))) ≠ Finset.univ := fun hu =>
    Finset.notMem_empty (0 : Fin (m + 2)) (hu ▸ Finset.mem_univ 0)
  let hm0 := witnessPadHM (mpGMWMulId κ w (.pad 0)) (mpGMWPairLinOpen κ w 0)
  have hcol : collectPeerOpenWord κ w (fun _ : Fin (pairCount (m + 2)) => hm0) 0 = some false :=
    foldl_fix _ (some false) (List.finRange (m + 2)) fun j _ => by
      by_cases hj : (0 : Fin (m + 2)) ≠ j
      · have hr0 : pairRoleOf (0 : Fin (m + 2)) j = 0 := by
          simp [pairRoleOf, Fin.lt_def, Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0.symm)]
        simp [hj, hr0, hm0, pairReply_witnessPadHM_mul _ _ hj, pairReply_witnessPadHM_open _ _ hj]
      · simp [hj]
  let sAG : AuthGMWSimWordState (m + 2) := { AuthGMWSimWordState.init (m + 2) κ M ∅ with
    st := { party := fun _ => { openSt := { openStarted := [(w, 0)] } } }, hm := fun _ => hm0 }
  let opd : List (Fin (m + 2) → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  have h1 := simRun_private_of_bounded hne h (nq := .finalizeOpen w 0) rfl rfl sAG
    (witnessDense M (List.replicate M (some false)) none opd)
  obtain ⟨k, hk⟩ : ∃ k, simNetWord κ M ∅ (.finalizeOpen w 0) sAG =
      forCorrupt ∅ (fun _ => .openTo w 0) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w 0) >>= k := by
    dsimp only [simNetWord, simFinalizeOpenWord]
    simp only [sAG, Finset.notMem_empty, ↓reduceIte, decide_eq_true hwM, Bool.not_false,
      List.contains_cons, beq_self_eq_true, Bool.true_or, List.lookup_nil, Option.isNone_none,
      Bool.and_self, hcol, map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  rw [hk] at h1
  have hle := (peel_deliverOpen_r0 hne (by simp [opd, M]) hwS hwM
    (by simp [reactiveSFERoundOpenWires, w, mIn])
    (by simp [opd, List.getD_eq_getElem?_getD, hwM]) (by
      simp only [Finset.notMem_empty, ↓reduceIte, List.all_eq_true]
      intro u hu
      have huM : u < M := lt_of_lt_of_le (by
        simpa [reactiveSFECodeStride] using (reactiveSFERoundOpenWires_bounds (C κ).code 0 0 hu).2)
        (stride_le_cap cfg wRand C hR)
      by_cases huw : u = w
      · subst huw
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
          setRow_getD_self (by simp [opd, huM]), Function.update_self]
      · simp [DenseAuthState.setRow, opd, Array.getD_eq_getD_getElem?, huM, Ne.symm huw]) k h1).1
  omega

private theorem exists_finalizeXor_sim {n : ℕ} (κ M u w : ℕ) (hu : u < M) (hw : w < M)
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) :
    ∃ sAG k, simNetWord κ M Cset (.finalizeWire w (.gate (.xor u u))) sAG =
      forCorrupt Cset (fun _ => .gate w (.xor u u)) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverWire w (.gate (.xor u u))) >>= k := by
  let ids := [mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ u .share, mpGMWMultiSlot n κ u .share]
  let fr := List.finRange n
  let sAG : AuthGMWSimWordState n := { init n κ M Cset with
    st.party := fun _ => { wire := { share := [(w, false)], wireCmd := [(w, .gate (.xor u u))] }
                           syncVerified := fr.flatMap fun j => fr.flatMap fun i =>
                             (List.range (κ + 1)).map fun r => ⟨j, i, .share, w, r⟩ }
    mh.opened := fr.map fun j => ((j.val, ids), false)
    mh.openDelivered := fr.flatMap fun j => fr.map fun i => (j.val, ids, i.val) }
  have hlk (j : Fin n) : ∀ l : List (Fin n), j ∈ l →
      (l.map fun x => ((x.val, ids), false)).lookup (j.val, ids) = some false :=
    List.rec (by simp) fun x _ _ _ => by
      rw [List.map_cons, List.lookup_cons]
      cases h : ((j.val, ids) == (x.val, ids)) <;> simp_all [Fin.ext_iff]
  have hcan : canFinalizeWord κ M Cset sAG.st sAG.mh sAG.hm w (.gate (.xor u u)) = true :=
    foldl_fix _ true fr fun i _ =>
      if hi : i ∈ Cset then by simp [partyCanFinalizeWord, hi] else by
        simp only [partyCanFinalizeWord, hi, ↓reduceIte, sAG, hw, hu, and_self, decide_true,
          Bool.not_false, List.contains_nil, List.lookup_cons_self, Option.isSome_some, wireOpAsAnd,
          Option.isSome_none, Bool.false_eq_true, PartyState.wireCmdAt, AuthGMWWireOp.inBounds,
          AuthGMWGateOp.inBounds, Bool.and_self, Bool.true_and, allPeersWord]
        exact foldl_fix _ true fr fun j _ => by
          by_cases hij : i ≠ j <;> simp [hij, checkPeerWireWord, allSyncVerified, wireOpAsInput,
            wireOpAsAnd, mpGMWGateOpen, mhReplyWord, MultiHComWordState.stepInput,
            hlk j fr (List.mem_finRange j), init, fr, ids]
  refine ⟨sAG, ?_⟩
  simp only [simNetWord, simFinalizeWireWord, pivot?, sdiff_nonempty_of_ne_univ hneU, ↓reduceDIte,
    hcan, ↓reduceIte, corruptWireVoteWord, map_eq_pure_bind, bind_assoc]
  exact ⟨_, rfl⟩

/-- For every nonempty proper `Cset` and `0 < cfg.maxRounds κ`, `reactiveRandSimOfEUFCMA` cannot be
bounded by `Cset.card` external queries over arbitrary pre-states: `.step (.finalizeWire w op)` on
round `0`'s zero barrier polls round `0` and flushes all `Cset.card` corrupted inputs, emitting
`Cset.card + 1` external queries. -/
theorem not_isExtQueryBounded_reactiveRandSimOfEUFCMA_card {n : ℕ}
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {κ : ℕ}
    (hR : 0 < cfg.maxRounds κ) {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty)
    (hneU : Cset ≠ Finset.univ) :
    ¬ (reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).IsExtQueryBounded Cset.card := fun h => by
  rcases n with _ | _ | m
  · exact hne0.elim fun i _ => i.elim0
  · exact hneU (eq_univ_of_nonempty_fin_one hne0)
  let mIn := cfg.wState κ + (m + 1 + 1) * (cfg.wIn κ + wRand κ)
  set M := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ
  let u := gmwBarrier 1 mIn (1 * mIn)
  let w := gmwZeroBarrier 1 mIn
  let op : AuthGMWWireOp (m + 2) := .gate (.xor u u)
  have huw : u < w := by simp [u, w, gmwBarrier, gmwZeroBarrier, Nat.two_mul]
  have hwS : w < gmwCodeCap 1 mIn (C κ).code := zeroBarrier_lt_stride mIn (C κ).code
  have hwM : w < M := lt_of_lt_of_le hwS (stride_le_cap cfg wRand C hR)
  have hspec : reactiveSFERoundSpecOp (m + 2) (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0 w =
      some op := (reactiveSFERoundSpecOp_eq_some_iff (C := C κ)).mpr <| List.mem_append_right _ <|
    List.mem_cons_of_mem _ <| List.mem_map.mpr ⟨(w, .gate (.xor u u)), by
      change _ ∈ (gmwCodeWireSpec 1 mIn (C κ).code).drop (mIn + 1)
      simp only [← List.drop_drop, gmwCodeWireSpec, gmwBarrierSpec,
        show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.cons_append, List.drop_succ_cons, List.drop_zero,
        List.drop_left' (by simp : ((List.range mIn).map _).length = mIn)]
      exact List.mem_append_right _ (List.mem_cons_self ..), by simp [op, reactiveSFEShiftGate]⟩
  obtain ⟨sAG, k, hk⟩ := exists_finalizeXor_sim κ M u w (huw.trans hwM) hwM hneU
  let ws := (List.replicate M (some false)).set w none
  let sD₀ := witnessDense (n := m + 2) M ws (some op) (List.replicate M (fun _ => false))
  have hsD₀ : sD₀.Valid M := witnessDense_valid M (by simp [ws]) (fun _ ho => Option.some.inj ho ▸
    by simp [op, AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, huw.trans hwM]) (by simp)
  have h3 := (peel_back_poll hneU rfl hwM hsD₀ k (peel_forCorrupt_noop hneU
    (fun _ => .gate w (.xor u u)) (fun _ _ => by simp) _ hsD₀ (fun _ _ => by
      simp [DenseAuthState.stepInput, sD₀, witnessDense, hwM, List.getD_eq_getElem?_getD])
    (hk ▸ simRun_private_of_bounded hneU h rfl rfl sAG sD₀))).2 (fun _ => true)
  let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset
    (fun _ => true) 0 w sD₀
  have hsb : s₁.stepBackdoor M (.deliverWire w op) =
      (.ack, { s₁ with wires := ws.set w (some false) }) := by
    have hv : (List.finRange (m + 2)).all (fun j => s₁.wireCmd.getD w (fun _ => none) j == some op)
        = true := List.all_eq_true.mpr fun j _ => by
      dsimp only [s₁, reactiveSFESyncWire]
      rw [setRow_getD_self (by simp [sD₀, witnessDense, hwM])]
      by_cases hj : j ∈ Cset <;> simp [hj, sD₀, witnessDense, hwM, hspec, op,
        AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, huw.trans hwM]
    dsimp only [DenseAuthState.stepBackdoor]
    rw [hv]
    simp [DenseAuthState.evalWireOp, AuthGMWWireOp.eval, AuthGMWState.evalWireOp, hwM, s₁,
      reactiveSFESyncWire, sD₀, witnessDense, ws, op, AuthGMWWireOp.inBounds,
      AuthGMWGateOp.inBounds, huw.trans hwM, huw.ne', List.getD_eq_getElem?_getD]
  dsimp only [reactiveSFESimBackPost, mIn] at h3 hwS
  rw [Nat.div_eq_of_lt hwS, show reactiveSFESyncWire M _ _ _ _ _ 0 w sD₀ = s₁ from rfl, hsb] at h3
  dsimp only [reactiveSFEDeliverWireSync, s₁, reactiveSFESyncWire, sD₀, witnessDense] at h3
  rw [ite_eq_left (by simp [Nat.mod_eq_of_lt hwS, w, mIn, ws, hwM, List.getD_eq_getElem?_getD]),
    reactiveSFEFlushCorrupt] at h3
  simp only [bind_assoc] at h3
  exact Nat.not_le_of_lt (Nat.sub_lt hne0.card_pos Nat.one_pos) (by simpa using
    (peel_foldlM_corrupt (k := 1) Cset (HonestRun cfg wRand κ Cset) _ (fun _ _ {_} _ hm =>
      let hp := peel_honest_query (by simpa only [bind_assoc, pure_bind] using hm)
      ⟨hp.1, hp.2 (.inl none)⟩) _ h3).1)

private theorem exists_sendOpen_bcSim {m : ℕ} (cap : ℕ → ℕ) (κ w : ℕ) (hw : w < cap κ)
    {Cset : Finset (Fin (m + 2))} {r : Fin (m + 2)} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ sBC f, ((authGMWSimWordOfBC (m + 2) cap κ Cset).handle
        (.inr (.outer (.step (.sendOpen h₀ w r))))).run sBC =
      forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH := sdiff_nonempty_of_ne_univ hneU
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  let pub0 : PubState (m + 2) := { openReady := (List.finRange (m + 2)).map fun j => (j, w, r) }
  have hallO : allOpenStarted pub0 w r = true := by simp [allOpenStarted, pub0]
  let sAG : AuthGMWSimWordState (m + 2) := { AuthGMWSimWordState.init (m + 2) κ (cap κ) Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }, pub := pub0 }
    hm := fun _ => witnessPadHM mId [] }
  have hsync : (authGMWSimWord (m + 2) cap κ Cset).runFrom
      (relaySyncPeers Cset fun j => .startOpen j w r) sAG = pure ((), sAG) := by
    by_contra hbad
    refine (peel_foldlM_corrupt (k := 0) Cset
      (fun p _ => (authGMWSimWord (m + 2) cap κ Cset).runFrom p sAG ≠ pure ((), sAG))
      (fun j => relayCall (.outer (.startOpen j w r)) >>= fun _ => pure ())
      (fun j hj {_} _ hm => ⟨Nat.zero_le _, by
        simpa only [relayCall, bind_assoc, bind_map_left, pure_bind, Machine.runFrom_bind,
          Machine.runFrom_query, authGMWSimWord, handleWord, simNetWord, simStartOpenWord,
          StateT.run, sAG, hj, ↓reduceIte, show pub0.openReady.contains (j, w, r) = true by
            simp [pub0], Bool.not_true, Bool.and_false, Bool.false_eq_true, map_pure] using hm⟩)
      pure (b := 0) (by simpa only [relaySyncPeers, bind_pure] using hbad)).2 rfl
  refine ⟨h₀, (⟨MultiBCState.init 0 1 Cset, fun _ => pub0⟩, sAG), ?_⟩
  change ∃ f, ((compSim (authGMWSimWord (m + 2) cap) (authGMWBCRelay (m + 2) cap) κ Cset).handle
    (.inr (.outer (.step (.sendOpen h₀ w r))))).run
    (⟨MultiBCState.init 0 1 Cset, fun _ => pub0⟩, sAG) = _
  dsimp only [compSim, Machine.comp, authGMWBCRelay, authGMWSimWord, relayOuter,
    AuthGMWNetQ.bcKey, relayPrivate, privateRead?, StateT.run] at hsync ⊢
  rw [ite_eq_left ⟨hh₀, hallO⟩, Machine.runFrom_map, Machine.runFrom_bind, hsync, pure_bind]
  simp only [relayCall, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query, handleWord,
    simNetWord, simSendOpenWord, StateT.run, ne_eq, hne, not_false_eq_true, hh₀, ↓reduceIte, sAG,
    decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
    List.contains_nil, hallO, Bool.and_self, pairReply_witnessPadHM_mul mId [] hne,
    show isPivot Cset h₀ = true by simp [isPivot, pivot?, hH, h₀], hr, mId, map_bind]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact ⟨_, rfl⟩

/-- For every nonempty proper `Cset`, `0 < cfg.maxRounds κ`, and `0 < cfg.wOut κ`,
`reactiveRandSimOfEUFCMA` cannot be bounded by `2` external queries over arbitrary pre-states:
`.step (.sendOpen h₀ w r)` from the honest pivot `h₀` to a corrupted party `r ∈ Cset` on round
`0`'s first masked output wire of `r` polls round `0`, delivers `(0, r)`, and queries `r`'s
round-`0` output, emitting `3` external queries. -/
theorem not_isExtQueryBounded_reactiveRandSimOfEUFCMA_two {n : ℕ}
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {κ : ℕ} (hR : 0 < cfg.maxRounds κ) (hwOut : 0 < cfg.wOut κ) {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).IsExtQueryBounded 2 := fun h => by
  rcases n with _ | _ | m
  · exact hne0.elim fun i _ => i.elim0
  · exact hneU (eq_univ_of_nonempty_fin_one hne0)
  obtain ⟨r, hr⟩ := hne0
  let mIn := (reactiveRandDetCfg cfg wRand).wState κ +
    (m + 1 + 1) * (reactiveRandDetCfg cfg wRand).wIn κ
  set M := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ
  let outStart := gmwCodeOutBase 1 mIn (C κ).code + (reactiveRandDetCfg cfg wRand).wState κ
  let w := outStart + r.val * cfg.wOut κ
  have hwS : w < gmwCodeCap 1 mIn (C κ).code := by
    have hmul : r.val * cfg.wOut κ + cfg.wOut κ ≤ (m + 1 + 1) * cfg.wOut κ := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (cfg.wOut κ) r.isLt
    simp only [w, outStart, gmwCodeCap, Circuit.code, List.length_ofFn, reactiveRandDetCfg]
    omega
  have hwM : w < M := lt_of_lt_of_le hwS (stride_le_cap cfg wRand C hR)
  have hmem : w ∈ reactiveSFERoundOpenWires (m + 2) (cfg.wState κ) (cfg.wIn κ + wRand κ)
      (C κ).code 0 r := by
    have hdiv : ((C κ).code.2.length - cfg.wState κ) / (m + 2) = cfg.wOut κ := by
      simp [Circuit.code, reactiveRandDetCfg, Nat.mul_div_right _ (Nat.succ_pos _)]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨0, by simp [hdiv, hwOut], by simp [w, outStart, mIn, reactiveRandDetCfg, Circuit.code,
        Nat.mul_div_right _ (Nat.succ_pos _)]⟩)
  obtain ⟨h₀, sBC, _, hf⟩ := exists_sendOpen_bcSim
    (reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C) κ w hwM hr hneU
  obtain ⟨_, s₂, hs₂, hop₂, h2⟩ := peel_deliverOpen_r0 hneU (by simp [M]) hwS hwM hmem
    (by simp [List.getD_eq_getElem?_getD, hwM]) (by simp [hr]) _
    (hf ▸ simRun_of_bounded hneU h (.step (.sendOpen h₀ w r)) sBC
      (witnessDense M (List.replicate M (some false)) none (List.replicate M (fun _ => false))))
  dsimp only [RSFESimRun, runRSFE, AuthGMWSim.qIdealParty] at h2
  rw [bind_assoc, runFrom_rsfe_query_bind] at h2
  have hwz : w ≠ gmwZeroBarrier 1 mIn := by
    simp only [w, outStart, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  obtain ⟨k, hrep⟩ : ∃ k, reactiveSFESimHandle (m + 1 + 1) (reactiveRandDetCfg cfg wRand) C κ Cset
      (.inr (.inr (.inl (r, .queryOpen w)))) s₂ =
      queryNet (.inl (r, .query (w / gmwCodeCap 1 mIn (C κ).code))) >>= k := by
    dsimp only [reactiveSFESimHandle, reactiveSFECorruptOpenReply, mIn] at hwS hwz ⊢
    rw [ite_eq_right hneU, ite_eq_left hr, DenseAuthState.normalizeCap_eq_self_of_valid hs₂,
      show decide (w < M) = true from decide_eq_true hwM, hop₂, Bool.and_self, ite_eq_left rfl,
      Nat.mod_eq_of_lt hwS, ite_eq_right hwz, ite_eq_left (Nat.le_add_right _ _), bind_assoc]
    exact ⟨_, rfl⟩
  rw [hrep, bind_assoc] at h2
  exact Nat.not_succ_le_zero 0 (peel_honest_query h2).1

/-- Combined pre-state sharpness of `reactiveRandSimOfEUFCMAExtBound`: for every `n`, every proper
corruption set `Cset ≠ Finset.univ`, and every `κ` with `0 < cfg.maxRounds κ` (plus
`0 < cfg.wOut κ` when `Cset.card = 1`), `reactiveRandSimOfEUFCMA` does not satisfy
`Machine.IsExtQueryBounded (reactiveRandSimOfEUFCMAExtBound Cset - 1)`. -/
theorem not_isExtQueryBounded_reactiveRandSimOfEUFCMA_pred {n : ℕ}
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {κ : ℕ} (hR : 0 < cfg.maxRounds κ) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (hwOut : Cset.card = 1 → 0 < cfg.wOut κ) :
    ¬ (reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).IsExtQueryBounded
        (reactiveRandSimOfEUFCMAExtBound Cset - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hE : Cset = ∅ := Cset.eq_empty_or_nonempty.resolve_right fun h =>
      hneU (eq_univ_of_nonempty_fin_one h)
    subst hE
    simpa only [reactiveRandSimOfEUFCMAExtBound, hneU, ↓reduceIte] using
      not_isExtQueryBounded_reactiveRandSimOfEUFCMA_one_two S t cfg wRand C hR
  · have hn2 : 2 ≤ n := by
      rcases n with _ | _ | _
      · exact absurd (Finset.eq_univ_of_forall fun i => i.elim0) hneU
      · exact absurd rfl hn1
      · omega
    rcases Cset.eq_empty_or_nonempty with rfl | hne0
    · simpa only [reactiveRandSimOfEUFCMAExtBound, hneU, hn1, ↓reduceIte] using
        not_isExtQueryBounded_reactiveRandSimOfEUFCMA_empty_one S t cfg wRand hn2 C hR
    · have hneE : Cset ≠ ∅ := hne0.ne_empty
      by_cases hc1 : Cset.card = 1
      · simp only [reactiveRandSimOfEUFCMAExtBound, hneU, hn1, hneE, ↓reduceIte, hc1]
        exact not_isExtQueryBounded_reactiveRandSimOfEUFCMA_two S t cfg wRand C hR (hwOut hc1)
          hne0 hneU
      · have hmax : max 3 (Cset.card + 1) - 1 = Cset.card := by
          have := hne0.card_pos
          omega
        simpa only [reactiveRandSimOfEUFCMAExtBound, hneU, hn1, hneE, ↓reduceIte, hmax] using
          not_isExtQueryBounded_reactiveRandSimOfEUFCMA_card S t cfg wRand C hR hne0 hneU

end PreStateSharpness

/-! ### Initial-state `UC.TypedPush` fuel-timeout separations -/

private theorem ucTypedPushSystem_adv_congr {n : ℕ} {In Out NQ NR AQ AR : Type}
    (π : Protocol n In Out NQ NR) (A₁ A₂ : ExecAdversary n In Out NQ NR AQ AR)
    (Cset : Finset (Fin n)) (Z : Environment n In Out AQ AR) (κ : ℕ)
    (h : A₁ κ Cset = A₂ κ Cset) :
    ucTypedPushSystem π A₁ Cset Z κ = ucTypedPushSystem π A₂ Cset Z κ := by
  have hmk (A : ExecAdversary n In Out NQ NR AQ AR) :
      ucAdvComp A κ Cset = ucAdvComp (fun _ _ => A κ Cset) κ Cset :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  exact congrArg (fun c => execSystem _ c _)
    ((hmk A₁).trans ((congrArg (fun M => ucAdvComp (fun _ _ => M) κ Cset) h).trans (hmk A₂).symm))

/-- **Full-corruption `bZ`-query exact fuel threshold:** at `Cset = Finset.univ` (all `S, n, t, F,
bZ`, including `n = 0`, no `hCeval` or `S.EUFCMA`), on `repeatPushProbeEnv (.inr (.inl ())) bZ`,
the ideal run with `reactiveRandSimOfEUFCMA` times out strictly below
`ucPullBridgeFuel bZ 0 = 2 * bZ + 1` and outputs `some true` from there on, while the real run with
`dummyAdversary` has exact threshold `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. Thus the `typedPushGame`
advantage is `1` whenever exactly one side meets its threshold (including every equal fuel in
`[2 * bZ + 1, 4 * bZ]`) and `0` otherwise; the gap is a scheduler timeout, not an attack. -/
theorem eval_run_ucTypedPush_reactiveRandOfEUFCMA_univ_repeat_threshold
    (S : WordSignatureScheme) (n t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let q : RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n) := .inr (.inl ())
    let real := ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
      (dummyAdversary n _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandSimOfEUFCMA S n t cfg wRand C) Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
        if decide (ucPullBridgeFuel bZ 1 ≤ fuel₁) = decide (ucPullBridgeFuel bZ 0 ≤ fuel₂)
        then 0 else 1 := by
  intro q real ideal
  have hideal : ideal = ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (localSim (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)) Finset.univ
      (repeatPushProbeEnv q bZ) κ :=
    ucTypedPushSystem_adv_congr _ _ _ _ _ _ (ite_eq_left rfl)
  obtain ⟨hilo, hihi⟩ := eval_run_repeatPushProbeEnv_of_reply
    (fReactiveRandSFE n cfg wRand F).toProtocol
    (localSim (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)) Finset.univ q κ z bZ
    (fun sA => ⟨.inr (.inl ()), sA, rfl⟩)
  rw [← hideal] at hilo hihi
  obtain ⟨hrlo, hrhi⟩ := eval_run_repeatPushProbeEnv_dummy
    (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) Finset.univ q κ z bZ
  refine ⟨hilo, hihi, fun f₁ f₂ => ?_⟩
  by_cases h1 : ucPullBridgeFuel bZ 1 ≤ f₁ <;> by_cases h2 : ucPullBridgeFuel bZ 0 ≤ f₂
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrhi f₁ h1) (hihi f₂ h2)]
    simp [h1, h2]
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrhi f₁ h1) (hilo f₂ (Nat.lt_of_not_ge h2))]
    simp [h1, h2]
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrlo f₁ (Nat.lt_of_not_ge h1)) (hihi f₂ h2)]
    simp [h1, h2]
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrlo f₁ (Nat.lt_of_not_ge h1))
      (hilo f₂ (Nat.lt_of_not_ge h2))]
    simp [h1, h2]

private theorem runRSFE_one_startOpen (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand)) {κ : ℕ}
    (h0 : 0 < reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C κ) (bc : MultiBCState 1) :
    let cap := reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C
    ∃ g : ReactiveSFEIdealR 1 → ReactiveSFEIdealR 1 → _,
      runRSFE cfg wRand C κ ∅ (((authGMWSimWordOfBC 1 cap κ ∅).handle
        (.inr (.outer (.step (.startOpen 0 0 0))))).run
        ({ base := { bc := bc } }, init 1 κ (cap κ) ∅)) (.empty (cap κ) false) =
      queryNet (.inr (.query 0)) >>= fun r₁ =>
        queryNet (.inr (.query 0)) >>= fun r₂ => pure (g r₁ r₂) := by
  intro cap
  let sub (r : ReactiveSFEIdealR 1) : Fin 1 → Bool :=
    match r with | .inr (.status st) => st.submitted | _ => fun _ => false
  let upd (s : DenseAuthState 1) (r : ReactiveSFEIdealR 1) (bq : AuthGMWBackQ 1) :=
    ((reactiveSFESyncWire (cap κ) (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code ∅ (sub r) 0 0
      (s.normalizeCap (cap κ))).stepBackdoor (cap κ) bq).2
  refine ⟨fun r₁ r₂ => (((.inr (.inl .ack), ({ base := { bc := bc } }, init 1 κ (cap κ) ∅)),
    upd (upd (.empty (cap κ) false) r₁ (.queryWire 0 (.gate (.const false)))) r₂ (.queryOpen 0 0)),
    PUnit.unit), ?_⟩
  rw [bcSim_one_startOpen cap h0, show simStartOpenWord κ (cap κ) ∅ 0 0 0 (init 1 κ (cap κ) ∅) =
    pure (init 1 κ (cap κ) ∅) by simp [simStartOpenWord, init], map_pure]
  refine (run_back_poll (by decide) rfl h0 _ _).trans ?_
  rw [Nat.zero_div]
  refine bind_congr fun r₁ => ?_
  simp only [reactiveSFESimBackPost, pure_bind]
  refine (run_back_poll (by decide) rfl h0 _ _).trans ?_
  rw [Nat.zero_div]
  refine bind_congr fun r₂ => ?_
  simp only [reactiveSFESimBackPost, Nat.zero_div, pure_bind, subReply]
  rcases r₁ with _ | (_ | _) <;> rcases r₂ with _ | (_ | _) <;> rfl

/-- **Single-party initial-state asymmetric fuel threshold (reversing full corruption):** at
`n = 1, Cset = ∅`, whenever `0 < cfg.maxRounds κ` (all `S, t, F`, no `hCeval` or `S.EUFCMA`), on
`pushProbeEnv (reactiveRandOfEUFCMAOuterQ (.step (.startOpen 0 0 0)))`, the ideal run with
`reactiveRandSimOfEUFCMA` executes `relay1OpenReady`'s two backdoor peeks (`queryWire` and
`queryOpen`, while `simStartOpenWord` stays idle because `zeroCommitted = false` at `init`), so it
times out for every `fuel ≤ 6` and outputs `some true` from `7` on (below
`9 = ucPullBridgeFuel 1 3`), whereas the real run with `dummyAdversary` already outputs `some true`
at `5`. Thus for every `5 ≤ fuel₁`, the `typedPushGame` advantage is `1` when `fuel₂ ≤ 6`
(including equal fuels `5` and `6`) and `0` otherwise. -/
theorem eval_run_ucTypedPush_reactiveRandOfEUFCMA_one_startOpen_threshold
    (S : WordSignatureScheme) (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) {κ : ℕ} (hR : 0 < cfg.maxRounds κ) (z : List Bool) :
    let q := reactiveRandOfEUFCMAOuterQ (n := 1) (.step (.startOpen 0 0 0))
    let real := ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S 1 t cfg wRand C)
      (dummyAdversary 1 _ _) ∅ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE 1 cfg wRand F).toProtocol
      (reactiveRandSimOfEUFCMA S 1 t cfg wRand C) ∅ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 5 ≤ fuel₁ → Game.advantage (typedPushGame real z fuel₁)
        (typedPushGame ideal z fuel₂) = if fuel₂ ≤ 6 then 1 else 0 := by
  intro q real ideal
  let cap := reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C
  have h0M : 0 < cap κ := (reactiveSFECodeStride_pos 1 _ _ _).trans_le (stride_le_cap _ _ C hR)
  let Sim := HonestSimOfEUFCMA S t cfg wRand C
  have hi (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
      (TypedPush.run ideal z (rem + 6)).eval = PMF.pure v := by
    rw [show ideal = ucTypedPushSystem (fReactiveRandSFE 1 cfg wRand F).toProtocol Sim ∅
      (pushProbeEnv q) κ from ucTypedPushSystem_adv_congr _ _ Sim ∅ _ κ (by
        simp only [reactiveRandSimOfEUFCMA, fullCorruptionSim,
          show (∅ : Finset (Fin 1)) ≠ Finset.univ by decide, ↓reduceIte, Sim, HonestSimOfEUFCMA])]
    refine eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP _ => ?_
    obtain ⟨out, ha⟩ : ∃ out : _ → _ → _ × (Sim κ ∅).State, ((Sim κ ∅).handle q).run sA =
        queryNet (.inr (.query 0)) >>= fun r₁ =>
          queryNet (.inr (.query 0)) >>= fun r₂ => pure (out r₁ r₂) := by
      simp only [Sim, HonestSimOfEUFCMA, compSim, Machine.comp, hybridSim, hybridSimMachine,
        reactiveSFESimOfEUFCMA, reactiveSFESim, authGMWWordSimOfBCBitOT, reactiveRandHonestSim,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind] at hsA
      supp_cases hsA with ⟨sBC, hsBC, sTail, -, sEUF, -, rfl⟩
      let bc₀ : MultiBCState 1 := MultiBCState.init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) ∅
      have hBC : sBC = ({ base := { bc := bc₀ } }, init 1 κ (cap κ) ∅) :=
        (PMF.mem_support_pure_iff _ _).mp
          ((ProbComp.eval_pure _ : (authGMWSimWordOfBC 1 cap κ ∅).init.eval = _) ▸ hsBC)
      subst hBC
      obtain ⟨g, hin⟩ := runRSFE_one_startOpen cfg wRand C h0M bc₀
      exact ⟨fun r₁ r₂ => let ⟨⟨⟨r, a⟩, b⟩, c⟩ := g r₁ r₂
        (.inr (.inr (.inr (.inr (outerReply r)))), ((sEUF, (sTail, a)), b), c),
        (reactiveRandOfEUFCMA_honest_handle_outer S t cfg wRand C κ ∅ (.step (.startOpen 0 0 0))
          sEUF sTail _ (.empty (cap κ) false)).trans ((congrArg (_ <$> ·) hin).trans rfl)⟩
    have hadv1 : (ucAdvComp Sim κ ∅).handle ⟨.advQuery, q⟩ (.idle sA) = pure (.emit .netQuery
        (.inr (.query 0)), .waiting fun r₁ => queryNet (.inr (.query 0)) >>= fun r₂ =>
          pure (out r₁ r₂)) := (congrArg (fun p => ucAdvAction <$> UC.advance p) ha).trans rfl
    obtain ⟨rep, hpr⟩ : ∃ rep, (ucProtoComp (fReactiveRandSFE 1 cfg wRand F).toProtocol κ ∅).handle
        ⟨.netQuery, .inr (.query 0)⟩ sP = pure (.emit .netReply rep, sP) := ⟨_, rfl⟩
    rw [runFrom_env_ucSysState rfl rfl rfl,
      runFrom_adv_ucSysState rfl rfl (by exact Finset.notMem_empty _) hadv1,
      runFrom_proto_ucSysState rfl rfl (by exact Finset.notMem_empty _) hpr,
      runFrom_adv_ucSysState rfl rfl (by exact Finset.notMem_empty _) rfl,
      runFrom_proto_ucSysState rfl rfl (by exact Finset.notMem_empty _) hpr,
      runFrom_adv_ucSysState rfl rfl (by exact Finset.notMem_empty _) rfl]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [runFrom_zero, SchedulerState.initial]
    · rw [runFrom_env_ucSysState rfl rfl rfl]
      simp [runFrom_zero]
  have hilo (f) (hf : f ≤ 6) := eval_run_eq_pure_none_of_le ideal z hf (hi 0 none (.inl ⟨rfl, rfl⟩))
  have hihi (f) (hf : 7 ≤ f) := (eval_run_eq_of_none_eq_zero ideal z
    (by simp [hi 1 (some true) (.inr ⟨rfl, rfl⟩)]) hf).trans (hi 1 (some true) (.inr ⟨rfl, rfl⟩))
  refine ⟨hilo, hihi, fun f₁ f₂ hf₁ => ?_⟩
  have hr : (TypedPush.run real z f₁).eval = PMF.pure (some true) :=
    eval_run_typedPush_pushProbeEnv_five _ ∅ q κ z hf₁
  split_ifs with h2
  · exact (advantage_typedPushGame_of_eval_run_eq_pure hr (hilo f₂ h2)).trans (by simp)
  · exact (advantage_typedPushGame_of_eval_run_eq_pure hr (hihi f₂ (not_le.mp h2))).trans (by simp)

private theorem bcSim_handle_abort {m : ℕ} (c : ℕ → ℕ) (κ : ℕ) {C' : Finset (Fin m)}
    (hC' : C' ≠ Finset.univ) (sBC : (authGMWSimWordOfBC m c κ C').State) :
    ∃ (upd : AuthGMWSimWordState m → (authGMWSimWordOfBC m c κ C').State)
      (sAG : AuthGMWSimWordState m),
      ((authGMWSimWordOfBC m c κ C').handle (.inr (.outer (.step .abort)))).run sBC =
        (fun s' => (Sum.inr (Sum.inl AuthGMWNetR.ack), upd s')) <$> simAbortWord C' sAG := by
  rcases m with _ | _ | _
  · exact absurd (Finset.eq_univ_of_forall fun i => i.elim0) hC'
  · rcases sBC with ⟨sR, sAG⟩
    refine ⟨fun s' => (sR, s'), sAG, ?_⟩
    change ((compSim (peekSim (authGMWSimWord 1 c)) (relayOne c) κ C').handle
      (.inr (.outer (.step .abort)))).run (sR, sAG) = _
    dsimp only [compSim, Machine.comp, relayOne, relay1Outer, AuthGMWNetQ.bcKey, privateRead?,
      isInitZero, relay1SimCall, StateT.run]
    simp only [Bool.false_and, Bool.or_false, bind_pure_comp, Functor.map_map]
    rw [Machine.runFrom_map, Machine.runFrom_query]
    dsimp only [peekSim, authGMWSimWord, handleWord, simNetWord, StateT.run]
    simp only [Functor.map_map]
    rfl
  · rcases sBC with ⟨sR, sAG⟩
    refine ⟨fun s' => (sR, s'), sAG, (bcSim_handle_private c κ C' rfl rfl sR sAG).trans ?_⟩
    simp only [simNetWord, Functor.map_map]
    rfl

/-- **Corruption-gated `.abort` `bZ`-query ideal fuel threshold:** for every proper corruption set
`Cset ≠ Finset.univ` (all `S, n, t, F, bZ`, no `hCeval` or `S.EUFCMA`), on
`repeatPushProbeEnv (reactiveRandOfEUFCMAOuterQ (.step .abort)) bZ`, the ideal run with
`reactiveRandSimOfEUFCMA` has exact fuel threshold `ucPullBridgeFuel bZ 0` when `Cset = ∅`
(corruption-gated no-op, `0` ideal queries) and `ucPullBridgeFuel bZ 1` when `Cset.Nonempty`
(forwarding `.inr .abort` once per query, matching the real `dummyAdversary` threshold). -/
theorem eval_run_ucTypedPush_reactiveRandOfEUFCMA_abort_repeat_threshold
    (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (κ : ℕ) (z : List Bool) (bZ : ℕ) :
    let q := reactiveRandOfEUFCMAOuterQ (n := n) (.step .abort)
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandSimOfEUFCMA S n t cfg wRand C) Cset (repeatPushProbeEnv q bZ) κ
    let k := if Cset = ∅ then 0 else 1
    (∀ f, f < ucPullBridgeFuel bZ k → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ k ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) := by
  intro q ideal k
  let Sim := HonestSimOfEUFCMA S t cfg wRand C
  rw [show ideal = ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol Sim Cset
    (repeatPushProbeEnv q bZ) κ from ucTypedPushSystem_adv_congr _ _ _ _ _ _ (ite_eq_right hneU)]
  let cap := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C
  rcases Cset.eq_empty_or_nonempty with rfl | hne0
  · simp only [k, ↓reduceIte]
    refine eval_run_repeatPushProbeEnv_of_reply _ Sim ∅ q κ z bZ ?_
    rintro ⟨⟨⟨sEUF, sTail, sBC⟩, sD⟩, ⟨⟩⟩
    obtain ⟨upd, sAG, h1⟩ := bcSim_handle_abort cap κ hneU sBC
    refine ⟨.inr (.inr (.inr (.inr (.inr (.inl .ack))))),
      (((sEUF, (sTail, upd sAG)), sD), PUnit.unit),
      (reactiveRandOfEUFCMA_honest_handle_outer S t cfg wRand C κ ∅ (.step .abort)
        sEUF sTail sBC sD).trans ?_⟩
    rw [h1, show simAbortWord ∅ sAG = pure sAG by simp [simAbortWord]]
    rfl
  · have hpiv : (pivot? Cset).isNone = false := by simp [pivot?, sdiff_nonempty_of_ne_univ hneU]
    simp only [k, hne0.ne_empty, ↓reduceIte]
    refine eval_run_repeatPushProbeEnv_of_forward _ Sim Cset q κ z bZ (fun _ _ => True)
      (fun _ _ _ _ => trivial) ?_
    rintro ⟨⟨⟨sEUF, sTail, sBC⟩, sD⟩, ⟨⟩⟩ _ _
    obtain ⟨upd, sAG, h1⟩ := bcSim_handle_abort cap κ hneU sBC
    refine ⟨.inr .abort, fun _ => pure (.inr (.inr (.inr (.inr (.inr (.inl .ack))))),
      (((sEUF, (sTail, upd { sAG with st := sAG.st.setAbortAll Cset })),
        { sD.normalizeCap (cap κ) with aborted := true }), PUnit.unit)), ?_,
      fun _ _ => ⟨_, _, rfl, trivial⟩⟩
    let sD₀ : DenseAuthState n := sD
    have hin : runRSFE cfg wRand C κ Cset
        (((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step .abort)))).run sBC) sD₀ =
        queryNet (.inr .abort) >>= fun _ => pure (((Sum.inr (Sum.inl AuthGMWNetR.ack),
          upd { sAG with st := sAG.st.setAbortAll Cset }),
          { sD₀.normalizeCap (cap κ) with aborted := true }), PUnit.unit) := by
      dsimp only [runRSFE]
      rw [h1]
      simp only [simAbortWord, hne0, hpiv, Bool.false_eq_true, ↓reduceIte, AuthGMWSim.qIdealBack,
        map_bind, map_pure, bind_assoc]
      rw [runFrom_rsfe_query_bind]
      dsimp only [reactiveSFESimHandle, reactiveSFESimBack, reactiveSFEBackQWire?]
      rw [ite_eq_right hneU, ite_eq_left hne0, bind_assoc, runFrom_honest_query_bind]
      rfl
    exact (reactiveRandOfEUFCMA_honest_handle_outer S t cfg wRand C κ Cset (.step .abort)
      sEUF sTail sBC sD₀).trans ((congrArg (_ <$> ·) hin).trans rfl)

end Cslib.Crypto.Protocols.UC
