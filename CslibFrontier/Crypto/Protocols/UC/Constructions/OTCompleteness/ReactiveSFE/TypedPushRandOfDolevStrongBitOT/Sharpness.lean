/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfDolevStrongBitOT.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Probability.PMF.Support

/-!
# Budget and Fuel-Threshold Sharpness for `reactiveRandProtocolOfDolevStrongBitOT`

Proves (1) pre-state sharpness of `reactiveRandSimOfDolevStrongBitOTExtBound` across all four
non-full-corruption regimes and (2) sharp initial-state `UC.TypedPush` fuel-timeout separations for
`reactiveRandProtocolOfDolevStrongBitOT` and `reactiveRandSimOfDolevStrongBitOT`, reusing
`TypedPush.pushProbeEnv`, `TypedPush.repeatPushProbeEnv`, and
`TypedPush.advantage_typedPushGame_of_eval_run_eq_pure`.

## Model and scope

Original library infrastructure (no computational hardness assumptions, no corruption-threshold
premise, all `t : ℕ`, fixed constant `n`, single session, static corruption, embedded pull-bridge
`ucTypedPushSystem` only):

* **Pre-state sharpness:** whenever `0 < cfg.maxRounds κ`,
  `reactiveRandSimOfDolevStrongBitOTExtBound Cset` cannot be lowered over arbitrary simulator
  pre-states (as quantified by `Machine.IsExtQueryBounded`): `n = 1, Cset = ∅` refutes `2` via
  `startOpen`, every `n ≥ 2, Cset = ∅` refutes `1` via `finalizeOpen`, every nonempty proper `Cset`
  with `0 < cfg.wOut κ` refutes `2` via `sendOpen`, and every nonempty proper `Cset` (any
  `cfg.wOut κ`) refutes `Cset.card` via `finalizeWire` on round `0`'s zero barrier. The unified
  `not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_pred` needs `0 < cfg.wOut κ` only when
  `Cset.card = 1` (at `cfg.maxRounds κ = 0` all wire indices are out of bounds; at `Cset.card = 1`
  and `cfg.wOut κ = 0` no output wire exists so `sendOpen` stops at `2` queries). Reachability of
  these pre-states from `init` is not claimed.
* **Initial-state fuel-timeout separations:** complementing the generic 1-query `4`-vs.-`5`
  real-side threshold (`uc-typedpush-pullbridge-fuel-sharpness`), four separations cover (i) full
  corruption on any `pushProbeEnv q` (ideal `2` vs. `3`, real `4` vs. `5`); (ii) all-`bZ`
  `repeatPushProbeEnv` on the inner `Unit` port for every `Cset` (ideal `ucPullBridgeFuel bZ 0`,
  real `ucPullBridgeFuel bZ 1`); (iii) all-`bZ` `repeatPushProbeEnv` on the outer `Unit` port for
  every `Cset ≠ Finset.univ` (ideal `ucPullBridgeFuel bZ 1`); and (iv) the reversed ordering at
  `n = 1, Cset = ∅` on `startOpen 0 0 0` whenever `0 < cfg.maxRounds κ` (real `5`, ideal `6` vs.
  `7`). (For `n ≥ 2`, higher-query simulator branches require prior state setup.) All timeout gaps
  are scheduler timeouts, not protocol attacks.

## Main results

In `Cslib.Crypto.Protocols.UC`:
* `not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_one_empty`,
  `not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_empty_one`,
  `not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_sendOpen`,
  `not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_finalizeWire`,
  `not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_pred`: pre-state sharpness across all
  non-full-corruption regimes.
* `ucTypedPush_reactiveRandOfDolevStrongBitOT_univ_probe_threshold`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_real_sharpness`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_ideal_sharpness`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_one_startOpen_threshold`,
  `not_ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_fuel_lt`: sharp initial-state
  fuel-timeout separations and fuel-deficit refutation of `Game.IndistinguishableWithin`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  AuthGMWSimWordState AuthGMWBCRelay AuthGMWWordState SchedulerState
open AuthGMWSim (IdealNetSpec pivot? isPivot forCorrupt)
open scoped NNReal

/-! ### Shared peeling and witness helpers -/

private abbrev HonestSimOfDS {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :=
  compSim (reactiveRandHonestSim n cfg wRand)
    (hybridSim (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C))

private abbrev liftSubR {n : ℕ} {SubIn SubOut SubQ SubR α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ n SubIn SubQ) (RoutedNetR SubOut SubR)) α) :=
  liftSubNet (n := n) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev HonestRun {n : ℕ} {α : Type} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n))
    (p : ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) α) (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded
    ((reactiveRandHonestSim n cfg wRand κ Cset).runFrom (liftSubR p) PUnit.unit) b

private abbrev runBoth {n : ℕ} {α : Type} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) (κ : ℕ)
    (Cset : Finset (Fin n)) (p : ProbOracleComp (IdealNetSpec n) α) (sD : DenseAuthState n) :=
  (reactiveRandHonestSim n cfg wRand κ Cset).runFrom (liftSubR
    ((reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom (liftSubR p) sD)) PUnit.unit

private abbrev SimRun {n : ℕ} {α : Type} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) (κ : ℕ)
    (Cset : Finset (Fin n)) (p : ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded (runBoth cfg wRand C κ Cset p sD) b

private theorem runFrom_reactive_query_bind {n : ℕ} {α : Type} (detCfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n detCfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (s : DenseAuthState n) :
    (reactiveSFESim n detCfg C κ Cset).runFrom (liftSubR (queryNet q >>= k)) s =
      ((reactiveSFESim n detCfg C κ Cset).handle (.inr (.inr q))).run s >>= fun p =>
        (reactiveSFESim n detCfg C κ Cset).runFrom (liftSubR (k (subReply p.1))) p.2 := by
  simp only [liftSubR, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, bind_map_left]
  rfl

private theorem peel_honest_query {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {κ b : ℕ} {Cset : Finset (Fin n)} {q : ReactiveSFEIdealQ n}
    {k : ReactiveSFEIdealR n →
      ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) α}
    (h : HonestRun cfg wRand κ Cset (queryNet q >>= k) b) :
    1 ≤ b ∧ ∀ r, HonestRun cfg wRand κ Cset
      (k (subReply (reactiveRandSimReply (.inr (.inr q)) r))) (b - 1) := by
  have heq : (reactiveRandHonestSim n cfg wRand κ Cset).runFrom (liftSubR (queryNet q >>= k))
        PUnit.unit =
      queryNet (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) (.inr (.inr q))) >>= fun r =>
        (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
          (liftSubR (k (subReply (reactiveRandSimReply (.inr (.inr q)) r)))) PUnit.unit := by
    simp only [liftSubR, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, bind_map_left]
    rfl
  rw [HonestRun, heq] at h
  exact OracleComp.IsCostBounded.liftBind_iff.mp h

private theorem peel_foldlM_corrupt {n c : ℕ} {ι : Type} {spec : ι → Type} {α : Type}
    (Cset : Finset (Fin n)) (P : OracleComp spec α → ℕ → Prop)
    (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, ∀ (k : Unit → OracleComp spec α) b,
      P (step j >>= k) b → c ≤ b ∧ P (k ()) (b - c))
    (k : Unit → OracleComp spec α) {b : ℕ}
    (h : P ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k)
      b) : Cset.card * c ≤ b ∧ P (k ()) (b - Cset.card * c) := by
  have hcnt : (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    exact congrArg Finset.card (Finset.ext fun x => by simp)
  suffices haux : ∀ (l : List (Fin n)) {m : ℕ},
      P (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k) m →
      l.countP (fun x => decide (x ∈ Cset)) * c ≤ m ∧
        P (k ()) (m - l.countP (fun x => decide (x ∈ Cset)) * c) from hcnt ▸ haux _ h
  intro l
  induction l with
  | nil => exact fun hm => ⟨by simp, by simpa using hm⟩
  | cons j l ih =>
    intro m hm
    simp only [List.foldlM_cons, List.countP_cons] at hm ⊢
    by_cases hj : j ∈ Cset
    · simp only [hj, ↓reduceIte, decide_true, bind_assoc, Nat.add_one_mul] at hm ⊢
      obtain ⟨hc, hm'⟩ := hstep j hj _ m hm
      obtain ⟨hl, hk⟩ := ih hm'
      exact ⟨by omega, by simpa only [Nat.sub_sub, Nat.add_comm c] using hk⟩
    · simp only [hj, ↓reduceIte, decide_false, pure_bind] at hm ⊢
      exact ih hm

private theorem foldl_const {α β : Type} {f : α → β → α} {a : α} (l : List β)
    (hf : ∀ x ∈ l, f a x = a) : l.foldl f a = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, hf x List.mem_cons_self]
    exact ih fun y hy => hf y (List.mem_cons_of_mem x hy)

private theorem exists_add_two_of_proper {n : ℕ} {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    (Finset.univ \ Cset).Nonempty ∧ ∃ m, n = m + 2 := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  have ⟨r, hr⟩ := hne0
  have ⟨u, hu⟩ := hH
  have : r.val ≠ u.val := fun he => (Finset.mem_sdiff.mp hu).2 (Fin.ext he ▸ hr)
  exact ⟨hH, n - 2, by omega⟩

private theorem vector_get_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

private theorem setRow_getD_self {n : ℕ} {α : Type} {l : List (Fin n → α)} {w : ℕ}
    (hw : w < l.length) (row d : Fin n → α) (i : Fin n) :
    (DenseAuthState.setRow l w row).getD w d i = row i := by
  simp only [DenseAuthState.setRow, List.getD_eq_getElem?_getD, List.getElem?_set_self hw,
    Option.getD_some, vector_get_ofFn]

private theorem stride_le_cap {n : ℕ} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {κ : ℕ}
    (hR : 0 < cfg.maxRounds κ) :
    gmwCodeCap 1 (cfg.wState κ + n * (cfg.wIn κ + wRand κ)) (C κ).code ≤
      reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ :=
  Nat.le_mul_of_pos_left _ hR

private theorem zeroBarrier_bounds {a b : ℕ} (mIn : ℕ) (c : Circuit Boolean.signature a b) :
    gmwBarrier 1 mIn (1 * mIn) < gmwZeroBarrier 1 mIn ∧
      gmwZeroBarrier 1 mIn < gmwCodeCap 1 mIn c.code := by
  simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier, gmwBarrier]
  omega

private theorem runFrom_back_empty_one {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand)} {κ : ℕ}
    (hM : 0 < reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C κ) {bq : AuthGMWBackQ 1}
    (hwq : reactiveSFEBackQWire? bq = some 0) (hnd : ∀ w p, bq ≠ .deliverOpen w p)
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR 1) → ProbOracleComp (IdealNetSpec 1) α)
    (sD : DenseAuthState 1) :
    ∃ res : ReactiveSFEIdealR 1 → AuthGMWBackR 1 × DenseAuthState 1,
      runBoth cfg wRand C κ ∅ (queryNet (.inr bq) >>= k) sD =
        queryNet (.inr (.query 0)) >>= fun r₁ =>
          runBoth cfg wRand C κ ∅ (k (.inr (res r₁).1)) (res r₁).2 := by
  have he := reactiveRandOfDolevStrongBitOT_runFrom_back_empty (C := C) (by decide) hwq hM k sD
  dsimp only at he
  simp only [Nat.zero_div] at he
  cases bq with
  | deliverOpen w p => exact (hnd w p rfl).elim
  | _ => exact ⟨_, he⟩

private theorem authGMWSimWordOfBC_one_startOpen (cap : ℕ → ℕ) {κ : ℕ} (hM : 0 < cap κ)
    (c₁ c₂ : ℕ) (sAG : AuthGMWSimWordState 1) :
    ∃ mk : AuthGMWSimWordState 1 → AuthGMWBCRealR 1 × (authGMWSimWordOfBC 1 cap κ ∅).State,
      ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run
          (({ base := { bc := MultiBCState.init c₁ c₂ ∅ } } : Relay1State), sAG) =
        queryNet (.inr (.queryWire 0 (.gate (.const false)))) >>= fun _ =>
          queryNet (.inr (.queryOpen 0 0)) >>= fun _ =>
            mk <$> simStartOpenWord κ (cap κ) ∅ 0 0 0 sAG := by
  let P := peekSim (authGMWSimWord 1 cap) κ ∅
  let sP : P.State := sAG
  let sR₀ : (relayOne cap κ ∅).State := { base := { bc := MultiBCState.init c₁ c₂ ∅ } }
  let ack : AuthGMWBCRealR 1 := .inr (.inl .ack)
  refine ⟨fun sAG' => (ack, (sR₀, sAG')), ?_⟩
  have hr : ((relayOne cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run sR₀ =
      ProbOracleComp.query (.inl (.inr (.queryWire 0 (.gate (.const false))))) >>= fun _ =>
        ProbOracleComp.query (.inl (.inr (.queryOpen 0 0))) >>= fun _ =>
          ProbOracleComp.query (.inr (.inr (.outer (.startOpen 0 0 0)))) >>= fun _ =>
            pure (ack, sR₀) := by
    dsimp only [relayOne, relay1Outer, relay1OpenReady, relay1BackCall, relay1SimCall,
      AuthGMWNetQ.bcKey, AuthGMWBCKey.sender, AuthGMWBCKey.valid, AuthGMWWordState.PubState.get,
      StateT.run, queryNet, sR₀, ack]
    simp only [Finset.notMem_empty, not_false_eq_true, decide_eq_true hM, and_self, ↓reduceIte,
      List.contains_nil, Bool.false_eq_true, Bool.false_and, map_eq_pure_bind, bind_assoc,
      pure_bind, Option.elim_none]
  change Equiv.prodAssoc _ _ _ <$> P.runFrom
    (((relayOne cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run sR₀) sP = _
  rw [hr]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, map_eq_pure_bind,
    bind_assoc, pure_bind]
  dsimp only [P, peekSim, authGMWSimWord, handleWord, simNetWord, StateT.run, queryNet]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

private theorem honest_outer_of_isExtQueryBounded {n t : ℕ} {cfg : ReactiveSFEParams}
    {wRand : ℕ → ℕ} {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)}
    {κ b : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (h : (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).IsExtQueryBounded b)
    (nq : AuthGMWBCNetQ n)
    (sBC : (authGMWSimWordOfBC n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sD : DenseAuthState n) :
    SimRun cfg wRand C κ Cset
      (((authGMWSimWordOfBC n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).handle
        (.inr (.outer nq))).run sBC) sD b := by
  let cap := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C
  obtain ⟨sTail, _⟩ :=
    (authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).init.eval.support_nonempty
  obtain ⟨sSlot, _⟩ := (authGMWWordSlotSimOfDolevStrong n t cap κ Cset).init.eval.support_nonempty
  have hS : reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset =
      HonestSimOfDS t cfg wRand C κ Cset := ite_eq_right hneU
  rw [hS] at h
  have h0 := h (reactiveRandOfDolevStrongBitOTOuterQ nq) (((sTail, (sSlot, sBC)), sD), PUnit.unit)
  rw [reactiveRandOfDolevStrongBitOT_honest_handle_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

private theorem simRun_relay_step {m t : ℕ} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily (m + 2) (reactiveRandDetCfg cfg wRand)}
    {κ b : ℕ} {Cset : Finset (Fin (m + 2))} (hneU : Cset ≠ Finset.univ)
    (h : (reactiveRandSimOfDolevStrongBitOT (m + 2) t cfg wRand C κ Cset).IsExtQueryBounded b)
    {nq : AuthGMWNetQ (m + 2)} (hbc : nq.bcKey = none) (hpr : privateRead? nq = none)
    (sAG : AuthGMWSimWordState (m + 2)) (sD : DenseAuthState (m + 2)) :
    SimRun cfg wRand C κ Cset
      (simNetWord κ (reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ) Cset nq sAG)
      sD b := by
  let cap := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C
  let sR : AuthGMWBCRelayState (m + 2) := { bc := MultiBCState.init 0 0 Cset }
  have h0 := honest_outer_of_isExtQueryBounded hneU h (.step nq) (sR, sAG) sD
  let A := authGMWSimWord (m + 2) cap κ Cset
  let sA : A.State := sAG
  let mk (res : AuthGMWNetR × AuthGMWSimWordState (m + 2)) :
      AuthGMWBCRealR (m + 2) × (authGMWSimWordOfBC (m + 2) cap κ Cset).State :=
    (Sum.inr (Sum.inl AuthGMWNetR.ack), (sR, res.2))
  let sR₀ : (authGMWBCRelay (m + 2) cap κ Cset).State := sR
  let ack : AuthGMWBCRealR (m + 2) := .inr (.inl .ack)
  have hbcEq : ((authGMWSimWordOfBC (m + 2) cap κ Cset).handle
      (.inr (.outer (.step nq)))).run (sR, sAG) = mk <$> simNetWord κ (cap κ) Cset nq sAG := by
    have hr : ((authGMWBCRelay (m + 2) cap κ Cset).handle (.inr (.outer (.step nq)))).run sR₀ =
        (fun _ => (ack, sR₀)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
      dsimp only [authGMWBCRelay, relayOuter, relayPrivate, relayCall, StateT.run, queryNet,
        sR₀, ack]
      rw [hbc, hpr]
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    change Equiv.prodAssoc _ _ _ <$> A.runFrom
      (((authGMWBCRelay (m + 2) cap κ Cset).handle (.inr (.outer (.step nq)))).run sR₀) sA = _
    rw [hr, Machine.runFrom_map, Machine.runFrom_query]
    dsimp only [A, authGMWSimWord, handleWord, StateT.run]
    simp only [Functor.map_map]
    rfl
  let G := reactiveSFESim (m + 2) (reactiveRandDetCfg cfg wRand) C κ Cset
  let H := reactiveRandHonestSim (m + 2) cfg wRand κ Cset
  let sD₀ : G.State := sD
  let sH₀ : H.State := PUnit.unit
  have h1 : ProbOracleComp.IsQueryBounded (H.runFrom (liftSubNet (G.runFrom (liftSubNet
      (mk <$> simNetWord κ (cap κ) Cset nq sAG)) sD₀)) sH₀) b := hbcEq ▸ h0
  simp only [liftSubNet, OracleComp.interpret_map, Machine.runFrom_map,
    OracleComp.isCostBounded_map_iff] at h1
  exact h1

private def witnessDense {n : ℕ} (M : ℕ) (ws : List (Option Bool))
    (wc : Option (AuthGMWWireOp n)) (opd : List (Fin n → Bool)) (ca : Bool) : DenseAuthState n :=
  { wires := ws, inputVal := .replicate M (fun _ => none), wireCmd := .replicate M (fun _ => wc),
    openVote := .replicate M (fun _ _ => true), opened := opd, aborted := false, canAbort := ca }

private theorem witnessDense_valid {n : ℕ} (M : ℕ) {ws : List (Option Bool)}
    {wc : Option (AuthGMWWireOp n)} {opd : List (Fin n → Bool)}
    (hws : ws.length = M) (hopd : opd.length = M)
    (hwc : ∀ op, wc = some op → op.inBounds M = true) (ca : Bool) :
    (witnessDense M ws wc opd ca).Valid M :=
  ⟨hws, by simp [witnessDense], by simp [witnessDense], by simp [witnessDense], hopd,
    fun row hr _ op h => hwc op (by rwa [List.eq_of_mem_replicate hr] at h)⟩

private theorem witnessDense_stepInput_noop {n M w : ℕ} (hw : w < M) {ws : List (Option Bool)}
    {wc : Option (AuthGMWWireOp n)} {opd : List (Fin n → Bool)} {ca : Bool} (j : Fin n)
    {x : AuthGMWInput n}
    (hx : (∃ r, x = .openTo w r) ∨ (∃ g op, x = .gate w g ∧ wc = some op)) :
    (witnessDense M ws wc opd ca).stepInput M j x = (none, witnessDense M ws wc opd ca) := by
  rcases hx with ⟨r, rfl⟩ | ⟨g, op, rfl, rfl⟩ <;>
    simp [DenseAuthState.stepInput, witnessDense, hw, List.getD_eq_getElem?_getD]

private def witnessHM (mId : ℕ) (ids : List ℕ) : HComMulWordState :=
  let c := max mId ids.sum + 1
  let bk : HComWordState := { cap := c, opened := [(ids, false)], openDelivered := [ids] }
  { flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] }
    hcomAnd := { hcom := { bank0 := bk, bank1 := bk } } }

private theorem pairReply_witnessHM_mul {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (mId : ℕ) (ids : List ℕ) :
    authGMWExtractMulShare (pairReplyWord (fun _ => witnessHM mId ids) i j (.queryMul mId)) =
      some false := by
  dsimp only [pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  have hlt : mId < max mId ids.sum + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  simp [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, HComMulWordState.cap,
    witnessHM, mkBool2, authGMWExtractMulShare, hlt]

private theorem peel_reactive_back_poll {n : ℕ} {α : Type} {cfg : ReactiveSFEParams}
    {wRand : ℕ → ℕ} {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)}
    {κ b w : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {bq : AuthGMWBackQ n} (hwq : reactiveSFEBackQWire? bq = some w)
    (hw : w < reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    {sD : DenseAuthState n}
    (hsD : sD.Valid (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ))
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : SimRun cfg wRand C κ Cset (AuthGMWSim.qIdealBack bq >>= k) sD b) :
    1 ≤ b ∧ HonestRun cfg wRand κ Cset
      (reactiveSFESimBackPost (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
          (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset bq w sD (fun _ => true) >>=
        fun p => (reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
          (liftSubR
            ((match subReply p.1 with | .inr br => pure br | .inl _ => pure .ack) >>= k)) p.2)
      (b - 1) := by
  dsimp only [SimRun, runBoth, AuthGMWSim.qIdealBack] at h
  rw [bind_assoc, runFrom_reactive_query_bind] at h
  dsimp only [reactiveSFESim, reactiveSFESimHandle, reactiveSFESimBack, StateT.run,
    reactiveSFEPollSubmitted] at h
  rw [ite_eq_right hneU, hwq] at h
  dsimp only at h
  rw [ite_eq_left hw, DenseAuthState.normalizeCap_eq_self_of_valid hsD, bind_assoc,
    bind_assoc] at h
  obtain ⟨h1, h2⟩ := peel_honest_query h
  have h3 := h2 (.inr (.status ⟨fun _ => true, fun _ => false, false⟩))
  simp only [reactiveRandSimReply, subReply, pure_bind] at h3
  exact ⟨h1, h3⟩

private theorem peel_forCorrupt_noop {n : ℕ} {α : Type} {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)} {κ b : ℕ}
    {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) {sD : DenseAuthState n}
    (hsD : sD.Valid (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ))
    (f : Fin n → AuthGMWInput n)
    (hf : ∀ j ∈ Cset, (∀ w, f j ≠ .queryOpen w) ∧
      sD.stepInput (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) j (f j) = (none, sD))
    (k : Unit → ProbOracleComp (IdealNetSpec n) α)
    (h : SimRun cfg wRand C κ Cset (forCorrupt Cset f >>= k) sD b) :
    SimRun cfg wRand C κ Cset (k ()) sD b := by
  have hres := peel_foldlM_corrupt (c := 0) Cset
    (fun p m => SimRun cfg wRand C κ Cset p sD m) _ (fun j hj k' m hm => by
      refine ⟨Nat.zero_le _, ?_⟩
      obtain ⟨hneq, hsi⟩ := hf j hj
      dsimp only [SimRun, runBoth, AuthGMWSim.qIdealParty] at hm ⊢
      rw [bind_assoc, bind_assoc, runFrom_reactive_query_bind] at hm
      dsimp only [reactiveSFESim, reactiveSFESimHandle, StateT.run] at hm
      rw [ite_eq_right hneU, ite_eq_left hj, DenseAuthState.normalizeCap_eq_self_of_valid hsD] at hm
      cases hfj : f j with
      | queryOpen w => exact (hneq w hfj).elim
      | _ =>
        simp only [hsi, pure_bind, subReply] at hm
        exact hm) k h
  simpa only [Nat.mul_zero, Nat.sub_zero] using hres.2

private theorem peel_deliverOpen_witness {n : ℕ} {α : Type} {cfg : ReactiveSFEParams}
    {wRand : ℕ → ℕ} {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)}
    {κ b w : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {opd : List (Fin n → Bool)} {ca : Bool} {r : Fin n}
    (hopd : opd.length = reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    (hwS : w < gmwCodeCap 1 (cfg.wState κ + n * (cfg.wIn κ + wRand κ)) (C κ).code)
    (hw : w < reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    (hmem : w ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0 r)
    (hfalse : opd.getD w (fun _ => false) r = false)
    (hsend : r ∈ Cset ∨ (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ + wRand κ)
        (C κ).code 0 r).all (fun u => (DenseAuthState.setRow opd w
          (Function.update (opd.getD w (fun _ => false)) r true)).toArray.getD u
            (fun _ => false) r) = true)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : SimRun cfg wRand C κ Cset (AuthGMWSim.qIdealBack (.deliverOpen w r) >>= k)
      (witnessDense (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
        (List.replicate (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) (some false))
        none opd ca) b) :
    2 ≤ b ∧ ∃ s₂ : DenseAuthState n,
      s₂.Valid (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) ∧
      s₂.opened.getD w (fun _ => false) r = true ∧
      SimRun cfg wRand C κ Cset (k .ack) s₂ (b - 2) := by
  set M := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ
  let sD := witnessDense M (List.replicate M (some false)) none opd ca
  have hsD : sD.Valid M := witnessDense_valid M List.length_replicate hopd (by simp) ca
  obtain ⟨hb1, h1⟩ := peel_reactive_back_poll hneU (bq := .deliverOpen w r) rfl hw hsD k h
  let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset
    (fun _ => true) 0 w sD
  let opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  have hvote : (List.finRange n).all (fun j => s₁.openVote.getD w (fun _ _ => false) r j) = true :=
    List.all_eq_true.mpr fun j _ => by
      dsimp only [s₁, reactiveSFESyncWire]
      rw [setRow_getD_self (by simp [sD, witnessDense, hw])]
      simp only [vector_get_ofFn, List.contains_iff_mem.mpr hmem]
      split_ifs <;> simp [sD, witnessDense, hw]
  have hsb : s₁.stepBackdoor M (.deliverOpen w r) = (.ack, { s₁ with opened := opd' }) := by
    have hws : s₁.wires.getD w none = some false := by
      simp [s₁, reactiveSFESyncWire, sD, witnessDense, List.getD_eq_getElem?_getD, hw]
    dsimp only [DenseAuthState.stepBackdoor]
    rw [hvote, hws]
    simp [s₁, reactiveSFESyncWire, sD, witnessDense, hw, hfalse, opd']
  have htrue : opd'.getD w (fun _ => false) r = true := by
    rw [setRow_getD_self (hopd.symm ▸ hw), Function.update_self]
  have hcond : (if r ∈ Cset then true else
      (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0 r).all
        fun u => opd'.toArray.getD u (fun _ => false) r) = true :=
    hsend.elim (fun hr => ite_eq_left hr) fun hall => by split_ifs <;> first | rfl | exact hall
  dsimp only [reactiveSFESimBackPost] at h1
  rw [Nat.div_eq_of_lt hwS, show (reactiveSFESyncWire M _ _ _ Cset _ 0 w sD).stepBackdoor M
    (.deliverOpen w r) = _ from hsb] at h1
  dsimp only [reactiveSFEDeliverOpenSync] at h1
  simp only [htrue, reactiveSFESyncWire, sD, witnessDense, hfalse, Bool.not_false, Bool.and_self,
    ↓reduceIte, hcond, bind_assoc, pure_bind] at h1
  obtain ⟨hb2, h2⟩ := peel_honest_query h1
  let s₂ : DenseAuthState n := { s₁ with opened := opd' }
  have hs₂ : s₂.Valid M := (congrArg (fun p => p.2.Valid M) hsb).mp
    ((reactiveSFESyncWire_valid hsD _ _ _ _ _ _ _).stepBackdoor (.deliverOpen w r))
  exact ⟨by omega, s₂, hs₂, htrue, by
    simpa only [subReply, pure_bind, Nat.sub_sub] using h2 (.inr .ack)⟩

/-! ### Pre-state sharpness of `reactiveRandSimOfDolevStrongBitOTExtBound` -/

/-- At `n = 1` and `Cset = ∅`, `reactiveRandSimOfDolevStrongBitOTExtBound ∅ = 3` is sharp over
arbitrary simulator pre-states whenever `0 < cfg.maxRounds κ`: `startOpen 0 0 0` triggers two
direct `AuthGMWBCRelay.peekSim` polls plus one `queryOpen` poll in `simStartOpenWord`. -/
theorem not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_one_empty (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand)) {κ : ℕ}
    (hR : 0 < cfg.maxRounds κ) :
    ¬ (reactiveRandSimOfDolevStrongBitOT 1 t cfg wRand C κ ∅).IsExtQueryBounded 2 := fun h => by
  let cap := reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C
  have hM : 0 < cap κ := lt_of_lt_of_le (reactiveSFECodeStride_pos 1 _ _ _) (stride_le_cap C hR)
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ (cap κ) ∅ with
    st := { party := fun _ => { wire := { zeroCommitted := true, ready := [0] } } } }
  have h0 := honest_outer_of_isExtQueryBounded hne h (.step (.startOpen 0 0 0))
    ({ base := { bc := MultiBCState.init 0 0 ∅ } }, sAG) (DenseAuthState.empty (cap κ) false)
  obtain ⟨f, hf⟩ : ∃ f, simStartOpenWord κ (cap κ) ∅ 0 0 0 sAG =
      queryNet (.inr (.queryOpen 0 0)) >>= f := by
    simp only [simStartOpenWord, AuthGMWSim.qIdealBack, sAG, Finset.notMem_empty, ↓reduceIte,
      decide_eq_true hM, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
      List.contains_nil, Bool.and_self, bind_assoc]
    exact ⟨_, rfl⟩
  have hpeel {α b bq} {k : _ → ProbOracleComp (IdealNetSpec 1) α} {sD}
      (hwq : reactiveSFEBackQWire? bq = some 0) (hnd : ∀ w p, bq ≠ .deliverOpen w p)
      (hh : SimRun cfg wRand C κ ∅ (queryNet (.inr bq) >>= k) sD b) :
      1 ≤ b ∧ ∃ r s', SimRun cfg wRand C κ ∅ (k (.inr r)) s' (b - 1) := by
    obtain ⟨res, he⟩ := runFrom_back_empty_one (C := C) hM hwq hnd k sD
    rw [SimRun, he] at hh
    have hp := OracleComp.IsCostBounded.liftBind_iff.mp hh
    exact ⟨hp.1, _, _, hp.2 (.inr .ack)⟩
  obtain ⟨mk, hbc⟩ := authGMWSimWordOfBC_one_startOpen cap hM 0 0 sAG
  dsimp only [SimRun] at h0
  rw [hbc, hf, map_bind] at h0
  obtain ⟨_, _, _, h1⟩ := hpeel rfl (fun _ _ => by simp) h0
  obtain ⟨_, _, _, h2⟩ := hpeel rfl (fun _ _ => by simp) h1
  exact Nat.not_succ_le_zero 0 (hpeel rfl (fun _ _ => by simp) h2).1

private theorem pairReply_witnessHM_open {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (mId : ℕ) (ids : List ℕ) :
    authGMWExtractPairOpened ids (pairReplyWord (fun _ => witnessHM mId ids) i j (.queryOpen ids)) =
      some false := by
  have hok : ids.all (· < max mId ids.sum + 1) = true := List.all_eq_true.mpr fun x hx =>
    decide_eq_true (Nat.lt_succ_of_le
      ((List.single_le_sum (fun _ _ => Nat.zero_le _) x hx).trans (le_max_right _ _)))
  dsimp only [pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap,
    show (witnessHM mId ids).cap = max mId ids.sum + 1 from rfl, hok]
  simp [witnessHM, HComMulState.stepHComAnd, HComMulWordState.toHComMulState,
    HComAndState.stepInput, HCom2State.stepInput, HCom2WordState.toHCom2State, HCom2WordState.bank,
    HComState.stepReceiver, HComWordState.toHComState, HComOutput.toAnd, HComAndOutput.toMul,
    authGMWExtractPairOpened]

/-- For every `n ≥ 2` and `Cset = ∅`, `reactiveRandSimOfDolevStrongBitOTExtBound ∅ = 2` is sharp
over arbitrary simulator pre-states whenever `0 < cfg.maxRounds κ`: `finalizeOpen` on round `0`'s
zero barrier polls `fReactiveRandSFE` and delivers party `0`'s output. -/
theorem not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_empty_one {n : ℕ} (hn : 2 ≤ n)
    (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {κ : ℕ}
    (hR : 0 < cfg.maxRounds κ) :
    ¬ (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ ∅).IsExtQueryBounded 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro h
  let mIn := cfg.wState κ + (m + 2) * (cfg.wIn κ + wRand κ)
  let M := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ
  let w := gmwZeroBarrier 1 mIn
  have hwS : w < gmwCodeCap 1 mIn (C κ).code := (zeroBarrier_bounds mIn (C κ)).2
  have hw : w < M := lt_of_lt_of_le hwS (stride_le_cap C hR)
  have hne : (∅ : Finset (Fin (m + 2))) ≠ Finset.univ := fun he =>
    Finset.notMem_empty (0 : Fin (m + 2)) (he ▸ Finset.mem_univ 0)
  let mId := mpGMWMulId κ w (.pad 0)
  let ids := mpGMWPairLinOpen κ w 0
  have hcol : collectPeerOpenWord κ w (fun _ : Fin (pairCount (m + 2)) => witnessHM mId ids) 0 =
      some false := foldl_const _ fun j _ => by
    by_cases hj : (0 : Fin (m + 2)) ≠ j
    · have hr0 : pairRoleOf (0 : Fin (m + 2)) j = 0 :=
        ite_eq_left (Nat.pos_of_ne_zero fun hz => hj (Fin.ext hz.symm))
      rw [ite_eq_left hj]
      dsimp only
      rw [hr0, pairReply_witnessHM_mul hj mId ids, pairReply_witnessHM_open hj mId ids]
      rfl
    · exact ite_eq_right hj
  let sAG : AuthGMWSimWordState (m + 2) := { AuthGMWSimWordState.init (m + 2) κ M ∅ with
    st := { party := fun _ => { openSt := { openStarted := [(w, 0)] } } }
    hm := fun _ => witnessHM mId ids }
  let opd : List (Fin (m + 2) → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  let sD : DenseAuthState (m + 2) := witnessDense M (List.replicate M (some false)) none opd false
  have hsD : sD.Valid M :=
    witnessDense_valid M List.length_replicate (by simp [opd]) (by simp) false
  obtain ⟨f, hf⟩ : ∃ f, simNetWord κ M ∅ (.finalizeOpen w 0) sAG =
      forCorrupt ∅ (fun _ => .openTo w 0) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w 0) >>= f := by
    simp only [simNetWord, simFinalizeOpenWord, Finset.notMem_empty, ↓reduceIte, sAG,
      decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
      List.lookup_nil, Option.isNone_none, Bool.and_self, hcol, map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  have h2 := peel_forCorrupt_noop hne hsD _ (fun _ hj => (Finset.notMem_empty _ hj).elim) _
    (hf ▸ simRun_relay_step hne h (nq := .finalizeOpen w 0) rfl rfl sAG sD)
  have hall : (reactiveSFERoundOpenWires (m + 2) (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0
      0).all (fun u => (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) 0
        true)).toArray.getD u (fun _ => false) 0) = true := List.all_eq_true.mpr fun u hu => by
    have huM : u < M := lt_of_lt_of_le (by simpa [reactiveSFECodeStride] using
      (reactiveSFERoundOpenWires_bounds (C κ).code 0 0 hu).2) (stride_le_cap C hR)
    by_cases huw : u = w
    · subst huw
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
        setRow_getD_self (by simp [opd, huM]), Function.update_self]
    · simp [DenseAuthState.setRow, opd, Array.getD_eq_getD_getElem?, huM, Ne.symm huw]
  exact absurd (peel_deliverOpen_witness hne (by simp [opd, M]) hwS hw
    (by simp [reactiveSFERoundOpenWires, w, mIn])
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) (.inr hall) f h2).1 (by omega)

private theorem exists_sendOpen_bc {m : ℕ} (cap : ℕ → ℕ) {κ w : ℕ} (hw : w < cap κ)
    {Cset : Finset (Fin (m + 2))} (hH0 : (Finset.univ \ Cset).Nonempty) {r} (hr : r ∈ Cset) :
    ∃ h₀ sBC f, ((authGMWSimWordOfBC (m + 2) cap κ Cset).handle
        (.inr (.outer (.step (.sendOpen h₀ w r))))).run sBC =
      forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  let h₀ := (Finset.univ \ Cset).min' hH0
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH0)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let pub : PubState (m + 2) := { openReady := (List.finRange _).map (·, w, r) }
  have hallO : allOpenStarted pub w r = true := by simp [allOpenStarted, pub]
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  let sR₀ : (authGMWBCRelay _ cap κ Cset).State := { bc := .init 0 0 Cset, view := fun _ => pub }
  let A := authGMWSimWord (m + 2) cap κ Cset
  let sA : A.State := { init (m + 2) κ (cap κ) Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }, pub }
    hm := fun _ => witnessHM mId [] }
  let ack : AuthGMWBCRealR (m + 2) := .inr (.inl .ack)
  have hsync : A.runFrom (relaySyncPeers Cset fun j => .startOpen j w r) sA = pure ((), sA) := by
    have hs j (hj : j ∈ Cset) :
        (A.handle (.inr (.outer (.startOpen j w r)))).run sA = pure (.inr (.inl .ack), sA) := by
      simp [A, sA, pub, authGMWSimWord, handleWord, simNetWord, simStartOpenWord, StateT.run, hj]
    dsimp only [relaySyncPeers]
    induction (List.finRange (m + 2)) with
    | nil => rfl
    | cons j l ih =>
      by_cases hj : j ∈ Cset <;> simpa only [List.foldlM_cons, hj, ↓reduceIte, relayCall, queryNet,
        map_eq_pure_bind, bind_assoc, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
        hs] using ih
  have hrel : ((authGMWBCRelay (m + 2) cap κ Cset).handle
      (.inr (.outer (.step (.sendOpen h₀ w r))))).run sR₀ =
      relaySyncPeers Cset (fun j => .startOpen j w r) >>= fun _ =>
        ProbOracleComp.query (.inr (.outer (.sendOpen h₀ w r))) >>= fun _ => pure (ack, sR₀) := by
    dsimp only [authGMWBCRelay, relayOuter, relayPrivate, AuthGMWNetQ.bcKey, privateRead?,
      relayCall, queryNet, StateT.run, sR₀, ack]
    rw [ite_eq_left ⟨hh₀, hallO⟩]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  refine ⟨h₀, (sR₀, sA), ?_⟩
  change ∃ f, Equiv.prodAssoc _ _ _ <$> A.runFrom _ sA = _
  rw [hrel]
  simp only [Machine.runFrom_bind, hsync, pure_bind, Machine.runFrom_query, Machine.runFrom_pure,
    map_eq_pure_bind, bind_assoc]
  dsimp only [A, sA, authGMWSimWord, handleWord, simNetWord, simSendOpenWord, StateT.run]
  rw [ite_eq_left hne, ite_eq_right hh₀]
  simp only [decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
    List.contains_nil, hallO, Bool.and_self, ↓reduceIte, pairReply_witnessHM_mul hne mId [],
    show isPivot Cset h₀ = true by simp [isPivot, pivot?, hH0, h₀], hr, map_eq_pure_bind,
    bind_assoc, pure_bind, mId]
  exact ⟨_, rfl⟩

section ProperPreState

variable {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {κ : ℕ}

/-- For every nonempty proper `Cset`, whenever `0 < cfg.maxRounds κ` and `0 < cfg.wOut κ`,
`reactiveRandSimOfDolevStrongBitOT` is not `2`-external-query-bounded over arbitrary simulator
pre-states: `sendOpen` from the honest pivot to `r ∈ Cset` on `r`'s first round-`0` output wire
issues `1` status poll, `1` delivery, and `1` `queryOpen` read (`3` external queries). -/
theorem not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_sendOpen
    (hR : 0 < cfg.maxRounds κ) (hwOut : 0 < cfg.wOut κ)
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).IsExtQueryBounded 2 := by
  obtain ⟨⟨hH0, m, rfl⟩, r, hr⟩ := And.intro (exists_add_two_of_proper hne0 hneU) hne0
  intro h
  let mIn := cfg.wState κ + (m + 2) * (cfg.wIn κ + wRand κ)
  let cap := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C
  let w := gmwCodeOutBase 1 mIn (C κ).code + cfg.wState κ + r.val * cfg.wOut κ
  have hmem : w ∈ reactiveSFERoundOpenWires (m + 2) (cfg.wState κ) (cfg.wIn κ + wRand κ)
      (C κ).code 0 r := (mem_reactiveSFERoundOpenWires_iff (C := C κ)).mpr
    (.inr ⟨0, hwOut, by simp [w, mIn, reactiveRandDetCfg]⟩)
  have hwS : w < gmwCodeCap 1 mIn (C κ).code := by
    simpa [reactiveSFECodeStride, mIn] using (reactiveSFERoundOpenWires_bounds _ 0 r hmem).2
  have hw : w < cap κ := hwS.trans_le (stride_le_cap C hR)
  obtain ⟨h₀, sBC, f, hf⟩ := exists_sendOpen_bc cap hw hH0 hr
  let sD : DenseAuthState (m + 2) := witnessDense (cap κ) (.replicate (cap κ) (some false)) none
    (.replicate (cap κ) fun _ => false) true
  have hsD : sD.Valid (cap κ) := witnessDense_valid _ (by simp) (by simp) (by simp) true
  have h2 := peel_forCorrupt_noop hneU hsD _
    (fun j _ => ⟨fun _ => by simp, witnessDense_stepInput_noop hw j (.inl ⟨r, rfl⟩)⟩) _
    (hf ▸ honest_outer_of_isExtQueryBounded hneU h (.step (.sendOpen h₀ w r)) sBC sD)
  have hfl : (List.replicate (cap κ) fun _ => false).getD w (fun _ => false) r = false := by
    simp [List.getD_eq_getElem?_getD, hw]
  obtain ⟨_, s₂, hs₂, hop', h3⟩ := peel_deliverOpen_witness hneU List.length_replicate hwS hw hmem
    hfl (.inl hr) _ h2
  dsimp only [SimRun, runBoth, AuthGMWSim.qIdealParty] at h3
  rw [bind_assoc, runFrom_reactive_query_bind] at h3
  dsimp only [reactiveSFESim, reactiveSFESimHandle, reactiveSFECorruptOpenReply, StateT.run] at h3
  have hwz : w ≠ gmwZeroBarrier 1 mIn := by
    simp only [w, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  rw [ite_eq_right hneU, ite_eq_left hr, DenseAuthState.normalizeCap_eq_self_of_valid hs₂,
    decide_eq_true hw, hop', Bool.and_self, ite_eq_left rfl] at h3
  change HonestRun cfg wRand κ Cset ((if w % gmwCodeCap 1 mIn (C κ).code = gmwZeroBarrier 1 mIn
    then _ else if gmwCodeOutBase 1 mIn (C κ).code + cfg.wState κ ≤
      w % gmwCodeCap 1 mIn (C κ).code then _ else _) >>= _ >>= _) 0 at h3
  rw [Nat.mod_eq_of_lt hwS, ite_eq_right hwz, ite_eq_left (Nat.le_add_right _ _), bind_assoc,
    bind_assoc] at h3
  exact Nat.not_succ_le_zero 0 (peel_honest_query h3).1

private theorem exists_canFinalizeWord_xor {n κ M w b : ℕ} (hb : b < M) (hw : w < M)
    (Cset : Finset (Fin n)) : ∃ s : AuthGMWSimWordState n,
      canFinalizeWord κ M Cset s.st s.mh s.hm w (.gate (.xor b b)) = true := by
  let ids := [mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ b .share, mpGMWMultiSlot n κ b .share]
  let fr := List.finRange n
  let s : AuthGMWSimWordState n := { init n κ M Cset with
    st := { party := fun i => {
      wire := { wireCmd := [(w, .gate (.xor b b))], share := [(w, false)] }
      syncVerified := fr.flatMap fun j => (List.range (κ + 1)).map (⟨j, i, .share, w, ·⟩) } }
    mh := { cap := 0, opened := fr.map fun j => ((j.val, ids), false)
            openDelivered := fr.flatMap fun j => fr.map fun i => (j.val, ids, i.val) } }
  have hlk (j : Fin n) (l : List (Fin n)) (hj : j ∈ l) :
      (l.map fun k => ((k.val, ids), false)).lookup (j.val, ids) = some false := by
    induction l with
    | nil => cases hj
    | cons k l ih =>
      simp only [List.map_cons, List.lookup_cons]
      split <;> first | rfl | exact ih ((List.mem_cons.mp hj).resolve_left fun he => by simp_all)
  refine ⟨s, foldl_const _ fun i _ => ?_⟩
  by_cases hi : i ∈ Cset
  · simp [partyCanFinalizeWord, hi]
  · have hwc : (s.st.party i).wireCmdAt M w = some (.gate (.xor b b)) := by
      simp [PartyState.wireCmdAt, s, AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, hb]
    rw [partyCanFinalizeWord, ite_eq_right hi, hwc, Bool.true_and]
    simp only [s, wireOpAsAnd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true hw, Bool.not_false, List.contains_nil, List.lookup_cons, beq_self_eq_true,
      Option.isSome_some, decide_true, Bool.and_self, allPeersWord]
    refine foldl_const _ fun j _ => ?_
    by_cases hij : i = j <;>
      simp [hij, checkPeerWireWord, allSyncVerified, wireOpAsInput, wireOpAsAnd, mhReplyWord,
        show mpGMWGateOpen κ j w (.gate (.xor b b)) = some (ids, false) from rfl,
        MultiHComWordState.stepInput, hlk j fr (List.mem_finRange j), fr, ids]

/-- For every nonempty proper `Cset`, whenever `0 < cfg.maxRounds κ` (any `cfg.wOut κ`, including
`0`), `reactiveRandSimOfDolevStrongBitOT` is not `Cset.card`-external-query-bounded over arbitrary
simulator pre-states: `finalizeWire` on round `0`'s zero barrier polls `fReactiveRandSFE` once and
flushes all `Cset.card` corrupted parties' extracted inputs (`Cset.card + 1` queries). -/
theorem not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_finalizeWire
    (hR : 0 < cfg.maxRounds κ) {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).IsExtQueryBounded Cset.card := by
  obtain ⟨hH0, m, rfl⟩ := exists_add_two_of_proper hne0 hneU
  intro h
  let mIn := cfg.wState κ + (m + 2) * (cfg.wIn κ + wRand κ)
  let M := reactiveSFECap (m + 2) (reactiveRandDetCfg cfg wRand) C κ
  let b := gmwBarrier 1 mIn (1 * mIn)
  let w := gmwZeroBarrier 1 mIn
  let op : AuthGMWWireOp (m + 2) := .gate (.xor b b)
  obtain ⟨hbw, hwS⟩ := zeroBarrier_bounds mIn (C κ)
  have hw : w < M := hwS.trans_le (stride_le_cap C hR)
  have hb : b < M := hbw.trans hw
  have hspec : reactiveSFERoundSpecOp (m + 2) (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code 0 w =
      some op := (reactiveSFERoundSpecOp_eq_some_iff (C := C κ)).mpr <|
    List.mem_append_right _ <| List.mem_cons_of_mem _ <| List.mem_map.mpr
      ⟨(w, .gate (.xor b b)), by simp [gmwCodeWireSpec, gmwBarrierSpec,
        show List.finRange 1 = [0] from rfl, List.drop_append, w, b, mIn, reactiveRandDetCfg],
        by simp [op, reactiveSFEShiftGate]⟩
  obtain ⟨sAG, hcf⟩ := exists_canFinalizeWord_xor (κ := κ) hb hw Cset
  let sD : DenseAuthState (m + 2) := witnessDense M ((List.replicate M (some false)).set w none)
    (some op) (.replicate M fun _ => false) true
  have hinb : op.inBounds M = true := (Bool.and_self _).trans (decide_eq_true hb)
  have hsD : sD.Valid M := witnessDense_valid M (by simp) (by simp) (by simp [hinb]) true
  obtain ⟨f, hf⟩ : ∃ f, simNetWord κ M Cset (.finalizeWire w op) sAG =
      forCorrupt Cset (fun _ => .gate w (.xor b b)) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverWire w op) >>= f := by
    simp only [simNetWord, simFinalizeWireWord, pivot?, hH0, ↓reduceDIte, op, hcf, ↓reduceIte,
      corruptWireVoteWord, map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨hc, h3⟩ := peel_reactive_back_poll hneU (bq := .deliverWire w op) rfl hw hsD f
    (peel_forCorrupt_noop hneU hsD _
      (fun j _ => ⟨fun _ => by simp, witnessDense_stepInput_noop hw j (.inr ⟨_, op, rfl, rfl⟩)⟩) _
      (hf ▸ simRun_relay_step hneU h (nq := .finalizeWire w op) rfl rfl sAG sD))
  let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ + wRand κ) (C κ).code Cset
    (fun _ => true) 0 w sD
  have hvote : (List.finRange (m + 2)).all (fun j => s₁.wireCmd.getD w (fun _ => none) j == some op)
      = true := List.all_eq_true.mpr fun j _ => by
    dsimp only [s₁, reactiveSFESyncWire]
    rw [setRow_getD_self (by simp [sD, witnessDense, hw]), hspec]
    by_cases hj : j ∈ Cset <;> simp [hj, sD, witnessDense, hw, hinb]
  have hwn : s₁.wires.getD w none = none := by simp [s₁, reactiveSFESyncWire, sD, witnessDense, hw]
  have hsb : (s₁.stepBackdoor M (.deliverWire w op)).2.wires.getD w none = some false := by
    simp only [DenseAuthState.stepBackdoor, hvote, hwn]
    simp [s₁, reactiveSFESyncWire, sD, witnessDense, hw, hb, hinb, show w ≠ b from hbw.ne',
      DenseAuthState.evalWireOp, AuthGMWWireOp.eval, AuthGMWState.evalWireOp, op]
  dsimp only [reactiveSFESimBackPost, reactiveSFEDeliverWireSync] at h3
  rw [Nat.div_eq_of_lt hwS, Nat.mod_eq_of_lt hwS, hwn, hsb,
    show decide (w = gmwZeroBarrier 1 mIn) = true from decide_eq_true rfl, Option.isNone_none,
    Option.isSome_some, Bool.and_self, Bool.and_self, ite_eq_left rfl, reactiveSFEFlushCorrupt,
    bind_assoc] at h3
  have hle := (peel_foldlM_corrupt (c := 1) Cset (HonestRun cfg wRand κ Cset) _ (fun _ _ _ _ hm =>
    let hp := peel_honest_query (by simpa only [bind_assoc, pure_bind] using hm)
    ⟨hp.1, hp.2 (.inl none)⟩) _ h3).1
  omega

/-- **Unified pre-state sharpness of `reactiveRandSimOfDolevStrongBitOTExtBound`:** for every `n`,
`t`, proper `Cset ≠ Finset.univ`, and `κ` with `0 < cfg.maxRounds κ` (and `0 < cfg.wOut κ` when
`Cset.card = 1`), `reactiveRandSimOfDolevStrongBitOT` fails to be
`(reactiveRandSimOfDolevStrongBitOTExtBound Cset - 1)`-external-query-bounded over arbitrary
simulator pre-states. (At `Cset = Finset.univ`, the bound is `0`.) -/
theorem not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_pred
    (hR : 0 < cfg.maxRounds κ) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (hwOut : Cset.card = 1 → 0 < cfg.wOut κ) :
    ¬ (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).IsExtQueryBounded
      (reactiveRandSimOfDolevStrongBitOTExtBound Cset - 1) := by
  simp only [reactiveRandSimOfDolevStrongBitOTExtBound, hneU, ↓reduceIte]
  rcases Cset.eq_empty_or_nonempty with rfl | hne0
  · rcases n with _ | _ | m
    · exact (hneU (Finset.eq_univ_of_forall fun i => i.elim0)).elim
    · exact not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_one_empty t cfg wRand C hR
    · simpa using not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_empty_one
        (by omega) t cfg wRand C hR
  · obtain ⟨_, m, hm⟩ := exists_add_two_of_proper hne0 hneU
    have hn1 : n ≠ 1 := by omega
    simp only [hn1, hne0.ne_empty, ↓reduceIte]
    by_cases hc1 : Cset.card = 1
    · simpa [hc1] using not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_sendOpen t cfg wRand
        C hR (hwOut hc1) hne0 hneU
    · have := hne0.card_pos
      rw [show max (Cset.card + 1) 3 - 1 = Cset.card by omega]
      exact not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_finalizeWire t cfg wRand C hR
        hne0 hneU

end ProperPreState

/-! ### Sharp initial-state `UC.TypedPush` fuel-timeout separations -/

private theorem adv_exec_of_pure {e₁ e₂ : PortSig} {n₁ n₂ : PushRole → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {z : List Bool} {f₁ f₂ : ℕ}
    {o₁ o₂ : Option Bool} (h₁ : (TypedPush.run S₁ z f₁).eval = PMF.pure o₁)
    (h₂ : (TypedPush.run S₂ z f₂).eval = PMF.pure o₂) :
    Game.advantage (TypedPush.exec S₁ z f₁).eval (TypedPush.exec S₂ z f₂).eval =
      if o₁.getD false = o₂.getD false then 0 else 1 :=
  advantage_typedPushGame_of_eval_run_eq_pure h₁ h₂

private theorem ucTypedPushSystem_congr_adv {n : ℕ} {In Out NQ NR AQ AR : Type}
    (π : Protocol n In Out NQ NR) {A₁ A₂ : ExecAdversary n In Out NQ NR AQ AR}
    (Cset : Finset (Fin n)) (Z : Environment n In Out AQ AR) (κ : ℕ)
    (h : A₁ κ Cset = A₂ κ Cset) :
    ucTypedPushSystem π A₁ Cset Z κ = ucTypedPushSystem π A₂ Cset Z κ := by
  have hmk (A : ExecAdversary n In Out NQ NR AQ AR) :
      ucAdvComp A κ Cset = ucAdvComp (fun _ _ => A κ Cset) κ Cset :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  exact congrArg (fun c => execSystem _ c _) <| (hmk A₁).trans <|
    (congrArg (fun M => ucAdvComp (fun _ _ => M) κ Cset) h).trans (hmk A₂).symm

section FuelThresholds

variable (n t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) (F : ℕ × List Bool → List Bool)

/-- **Full-corruption asymmetric fuel threshold:** at `Cset = Finset.univ` (all `n, t`, including
`n = 0`), on `TypedPush.pushProbeEnv q` for any query `q`, the ideal run times out for `fuel ≤ 2`
and outputs `some true` from `3 = ucPullBridgeFuel 1 0` on, while the real run with `dummyAdversary`
times out for `fuel ≤ 4` and outputs `some true` from `5` on (scheduler timeout, not an attack). -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_univ_probe_threshold
    (q : RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
    (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) := by
  intro real ideal
  have hi2 : (TypedPush.run ideal z 2).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_eq_pure_of_init fun sA _ sP _ => by
      rw [runFrom_env_ucSysState rfl rfl rfl,
        runFrom_succ_node ideal 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
        ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => ?_
      cases out <;> simp [runFrom_zero, stepNode, stepEnv, initial]
  have hihi (fuel) (hf : 3 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have hS : (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ
        Finset.univ).IsExtQueryBounded 0 := by
      simpa [reactiveRandSimOfDolevStrongBitOTExtBound] using
        isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Finset.univ
    rw [eval_run_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z (bZ := 1) (tA := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      hS hf, eval_exec_pushProbeEnv, PMF.pure_map]
  refine ⟨fun _ hf => eval_run_eq_pure_none_of_le ideal z hf hi2, hihi, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact adv_exec_of_pure (eval_run_eq_pure_none_of_le real z hf₁
      (eval_run_typedPush_pushProbeEnv_four _ _ q κ z)) (hihi f₂ hf₂)
  · have hr : (TypedPush.run real z f₁).eval = PMF.pure (some true) :=
      eval_run_typedPush_pushProbeEnv_five _ Finset.univ q κ z (by omega)
    exact adv_exec_of_pure hr (hihi f₂ hf₂)

/-- **All-`bZ` real-side fuel sharpness (every `Cset`):** on
`repeatPushProbeEnv (.inr (.inr (.inr (.inl ())))) bZ` (the inner `reactiveSFEHybrid` `Unit` port),
`reactiveRandSimOfDolevStrongBitOT` answers purely with zero ideal queries (exact ideal threshold
`ucPullBridgeFuel bZ 0`), while `dummyAdversary` has exact real threshold
`ucPullBridgeFuel bZ 1`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_real_sharpness
    (Cset : Finset (Fin n)) (bZ κ : ℕ) (z : List Bool) :
    let q : RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n) :=
      .inr (.inr (.inr (.inl ())))
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (dummyAdversary n _ _) Cset (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) Cset (repeatPushProbeEnv q bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) := by
  intro q real ideal
  have hR : (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) :=
    eval_run_repeatPushProbeEnv_dummy _ Cset q κ z bZ
  have hI : (∀ f, f < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) := by
    by_cases hC : Cset = Finset.univ
    · rw [show ideal = ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
        (localSim (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)) Cset
        (repeatPushProbeEnv q bZ) κ from ucTypedPushSystem_congr_adv _ Cset _ κ (ite_eq_left hC)]
      exact eval_run_repeatPushProbeEnv_of_reply _ _ Cset q κ z bZ fun ⟨⟨⟩, _, _⟩ => ⟨_, _, rfl⟩
    · rw [show ideal = ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
        (HonestSimOfDS t cfg wRand C) Cset
        (repeatPushProbeEnv q bZ) κ from ucTypedPushSystem_congr_adv _ Cset _ κ (ite_eq_right hC)]
      exact eval_run_repeatPushProbeEnv_of_reply _ _ Cset q κ z bZ fun ⟨⟨_, _⟩, ⟨⟩⟩ => ⟨_, _, rfl⟩
  refine ⟨hI.1, hI.2, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact adv_exec_of_pure (hR.1 f₁ hf₁) (hI.2 f₂ hf₂)
  · exact adv_exec_of_pure (hR.2 f₁ (Nat.le_of_not_lt hf₁)) (hI.2 f₂ hf₂)

/-- **All-`bZ` ideal-side `ucPullBridgeFuel bZ 1` lower bound (`Cset ≠ Finset.univ`):** on
`repeatPushProbeEnv (.inr (.inl ())) bZ` (the outer `reactiveRandHybrid` `Unit` port),
`reactiveRandHonestSim` emits one `.inr (.query 0)` poll per query, giving exact ideal threshold
`ucPullBridgeFuel bZ 1` and advantage `1` whenever `fuel₂ < ucPullBridgeFuel bZ 1 ≤ fuel₁`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_ideal_sharpness
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) (bZ κ : ℕ) (z : List Bool) :
    let q : RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n) := .inr (.inl ())
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (dummyAdversary n _ _) Cset (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) Cset (repeatPushProbeEnv q bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 1 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ < ucPullBridgeFuel bZ 1 then 1 else 0) := by
  intro q real ideal
  have hR : (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) :=
    eval_run_repeatPushProbeEnv_dummy _ Cset q κ z bZ
  have hI : (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) := by
    rw [show ideal = ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (HonestSimOfDS t cfg wRand C) Cset
      (repeatPushProbeEnv q bZ) κ from ucTypedPushSystem_congr_adv _ Cset _ κ (ite_eq_right hC)]
    exact eval_run_repeatPushProbeEnv_of_forward _ _ Cset q κ z bZ (fun _ _ => True)
      (fun _ _ _ _ => trivial) fun ⟨sM, ⟨⟩⟩ _ _ =>
        ⟨.inr (.query 0), fun _ => pure (.inr (.inl ()), (sM, PUnit.unit)), rfl,
          fun _ _ => ⟨_, _, rfl, trivial⟩⟩
  refine ⟨hI.1, hI.2, fun f₁ f₂ hf₁ => ?_⟩
  split_ifs with hf₂
  · exact adv_exec_of_pure (hR.2 f₁ hf₁) (hI.1 f₂ hf₂)
  · exact adv_exec_of_pure (hR.2 f₁ hf₁) (hI.2 f₂ (Nat.le_of_not_lt hf₂))

/-- Fuel-deficit refutation of `Game.IndistinguishableWithin` between fueled real and ideal
`ucTypedPushGame` runs for any `ε κ r < 1` whenever `Within` admits either the inner-`Unit`
`repeatPushProbeEnv` at a real-fuel deficit or (for `Cset ≠ Finset.univ`) the outer-`Unit`
`repeatPushProbeEnv` at an ideal-fuel deficit. -/
theorem not_ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_fuel_lt {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    {κ bZ : ℕ} {r : Resource} {Cset : Finset (Fin n)} {z : List Bool} (hε : ε κ r < 1)
    (hdef :
      (Within κ r ⟨Cset, repeatPushProbeEnv (.inr (.inr (.inr (.inl ())))) bZ, z⟩ ∧
        fuel₁ κ z < ucPullBridgeFuel bZ 1 ∧ ucPullBridgeFuel bZ 0 ≤ fuel₂ κ z) ∨
      (Cset ≠ Finset.univ ∧ Within κ r ⟨Cset, repeatPushProbeEnv (.inr (.inl ())) bZ, z⟩ ∧
        ucPullBridgeFuel bZ 1 ≤ fuel₁ κ z ∧ fuel₂ κ z < ucPullBridgeFuel bZ 1)) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        (dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (fReactiveRandSFE n cfg wRand F).toProtocol
        (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) fuel₂) Within ε := fun hind => by
  rcases hdef with ⟨hW, hf₁, hf₂⟩ | ⟨hC, hW, hf₁, hf₂⟩
  · obtain ⟨_, _, hadv⟩ := ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_real_sharpness
      n t cfg wRand C F Cset bZ κ z
    have h2 := hind κ r _ hW
    dsimp only [ucTypedPushGame, typedPushGame] at h2
    rw [(hadv (fuel₁ κ z) (fuel₂ κ z) hf₂).trans (ite_eq_left hf₁)] at h2
    exact (h2.trans_lt hε).false
  · obtain ⟨_, _, hadv⟩ := ucTypedPush_reactiveRandOfDolevStrongBitOT_repeat_ideal_sharpness
      n t cfg wRand C F hC bZ κ z
    have h2 := hind κ r _ hW
    dsimp only [ucTypedPushGame, typedPushGame] at h2
    rw [(hadv (fuel₁ κ z) (fuel₂ κ z) hf₁).trans (ite_eq_left hf₂)] at h2
    exact (h2.trans_lt hε).false

end FuelThresholds

/-- **Reversed initial-state fuel threshold at `n = 1, Cset = ∅`:** whenever `0 < cfg.maxRounds κ`,
on `pushProbeEnv (reactiveRandOfDolevStrongBitOTOuterQ (.step (.startOpen 0 0 0)))`,
`AuthGMWBCRelay.relay1OpenReady` emits two direct `AuthGMWBCRelay.peekSim` polls (while
`simStartOpenWord` is a no-op from `init`), so the ideal run times out for `fuel ≤ 6` and outputs
`some true` from `7` on, whereas the real run already outputs `some true` at `5`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_one_startOpen_threshold
    (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) {κ : ℕ} (hR : 0 < cfg.maxRounds κ) (z : List Bool) :
    let q := reactiveRandOfDolevStrongBitOTOuterQ (n := 1) (.step (.startOpen 0 0 0))
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT 1 t cfg wRand C)
      (dummyAdversary 1 _ _) ∅ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE 1 cfg wRand F).toProtocol
      (reactiveRandSimOfDolevStrongBitOT 1 t cfg wRand C) ∅ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro q real ideal
  let cap := reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C
  have hM : 0 < cap κ := lt_of_lt_of_le (reactiveSFECodeStride_pos 1 _ _ _) (stride_le_cap C hR)
  let S := HonestSimOfDS t cfg wRand C
  have hSeq : reactiveRandSimOfDolevStrongBitOT 1 t cfg wRand C κ ∅ = S κ ∅ := by
    simp only [reactiveRandSimOfDolevStrongBitOT, fullCorruptionSim,
      show (∅ : Finset (Fin 1)) ≠ Finset.univ by decide, ↓reduceIte, S, HonestSimOfDS]
  let sAG₀ := init 1 κ (cap κ) ∅
  let sBC₀ : (authGMWSimWordOfBC 1 cap κ ∅).State :=
    ({ base := { bc := .init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) ∅ } }, sAG₀)
  obtain ⟨mk, hbc⟩ := authGMWSimWordOfBC_one_startOpen cap hM
    (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) sAG₀
  rw [show simStartOpenWord κ (cap κ) ∅ 0 0 0 sAG₀ = pure sAG₀ by
    simp [simStartOpenWord, sAG₀, init], map_pure] at hbc
  obtain ⟨res₁, e1⟩ := runFrom_back_empty_one (C := C) hM
    (bq := .queryWire 0 (.gate (.const false))) rfl (fun _ _ => by simp)
    (fun _ => queryNet (.inr (.queryOpen 0 0)) >>= fun _ => pure (mk sAG₀)) (.empty (cap κ) false)
  choose res₂ he2 using fun r₁ => runFrom_back_empty_one (C := C) hM (bq := .queryOpen 0 0) rfl
    (fun _ _ => by simp) (fun _ => pure (mk sAG₀)) (res₁ r₁).2
  have hrb := (congrArg (fun p => runBoth cfg wRand C κ ∅ p (.empty (cap κ) false)) hbc).trans
    (e1.trans (congrArg (Bind.bind _) (funext he2)))
  let P := (fReactiveRandSFE 1 cfg wRand F).toProtocol
  have hi (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
      (TypedPush.run ideal z (rem + 6)).eval = PMF.pure v := by
    rw [show ideal = ucTypedPushSystem P S ∅ (pushProbeEnv q) κ from
      ucTypedPushSystem_congr_adv _ ∅ _ κ hSeq]
    refine eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP _ => ?_
    obtain ⟨sT, sS, hsAeq⟩ := reactiveRandOfDolevStrongBitOT_honest_init_one t cfg wRand C κ hsA
    have ha := (reactiveRandOfDolevStrongBitOT_honest_handle_outer t cfg wRand C κ ∅
      (.step (.startOpen 0 0 0)) sT sS sBC₀ (.empty (cap κ) false)).trans ((congrArg (Functor.map _)
        hrb).trans ((map_bind ..).trans (congrArg (Bind.bind _) (funext fun _ => map_bind ..))))
    let q0 : ReactiveSFEIdealQ 1 := .inr (.query 0)
    have hp (s : (P κ ∅).State) : ∃ r, ∃ s' : (P κ ∅).State,
        (ucProtoComp P κ ∅).handle ⟨.netQuery, q0⟩ s = pure (.emit .netReply r, s') := ⟨_, _, rfl⟩
    obtain ⟨r₁, sP₁, hp1⟩ := hp sP
    obtain ⟨r₂, _, hp2⟩ := hp sP₁
    obtain ⟨st₁, st₂, _, _, ha1, ha2, ha3⟩ :
        ∃ st₁ st₂ st₃ : UCAdvState 1 _ _ _ _ _ (S κ ∅).State, ∃ rep,
        (ucAdvComp S κ ∅).handle ⟨.advQuery, q⟩ (.idle sA) = pure (.emit .netQuery q0, st₁) ∧
        (ucAdvComp S κ ∅).handle ⟨.netReply, r₁⟩ st₁ = pure (.emit .netQuery q0, st₂) ∧
        (ucAdvComp S κ ∅).handle ⟨.netReply, r₂⟩ st₂ = pure (.emit .advReply rep, st₃) :=
      ⟨_, _, _, _, (congrArg (fun s => (ucAdvComp S κ ∅).handle ⟨.advQuery, q⟩ (.idle s))
        hsAeq).trans (congrArg (fun p => ucAdvAction <$> UC.advance p) ha), rfl, rfl⟩
    have hne := Finset.notMem_empty (α := PushRole)
    rw [runFrom_env_ucSysState rfl rfl rfl, runFrom_adv_ucSysState rfl rfl (hne _) ha1,
      runFrom_proto_ucSysState rfl rfl (hne _) hp1, runFrom_adv_ucSysState rfl rfl (hne _) ha2,
      runFrom_proto_ucSysState rfl rfl (hne _) hp2, runFrom_adv_ucSysState rfl rfl (hne _) ha3]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try rw [runFrom_env_ucSysState rfl rfl rfl]
    all_goals simp [runFrom_zero, stepNode, stepEnv, initial]
  have hilo f (hf : f ≤ 6) := eval_run_eq_pure_none_of_le ideal z hf (hi 0 none (.inl ⟨rfl, rfl⟩))
  have hihi f (hf : 7 ≤ f) := (eval_run_eq_of_none_eq_zero ideal z
    (by simp [hi 1 (some true) (.inr ⟨rfl, rfl⟩)]) hf).trans (hi 1 (some true) (.inr ⟨rfl, rfl⟩))
  refine ⟨hilo, hihi, fun f₁ f₂ hf₁ => ?_⟩
  have hr : (TypedPush.run real z f₁).eval = PMF.pure (some true) :=
    eval_run_typedPush_pushProbeEnv_five _ ∅ q κ z hf₁
  split_ifs with hf₂
  · exact adv_exec_of_pure hr (hilo f₂ hf₂)
  · exact adv_exec_of_pure hr (hihi f₂ (by omega))

end Cslib.Crypto.Protocols.UC

end
