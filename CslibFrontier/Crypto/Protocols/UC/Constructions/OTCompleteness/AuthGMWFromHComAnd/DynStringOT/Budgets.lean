/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.DynStringOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Tight Call and Completion Budgets for Dynamic Multi-Session String OT in `UC.TypedPush`

This module defines the network, hybrid, and simulator aliases and proves the per-activation,
absorption, and reachable-run sampling and completion budgets for the `UC.TypedPush` lift in
`DynStringOT.TypedPush`.
All definitions and theorems are original library infrastructure (zero hardness assumptions).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DynStringOTCompNetQ`,
  `Cslib.Crypto.Protocols.UC.DynStringOTCompNetR`,
  `Cslib.Crypto.Protocols.UC.dynFixedLenOTHybrid`,
  `Cslib.Crypto.Protocols.UC.dynStringOTHybSim`: network, hybrid, and simulator aliases.

## Main results

* `isBounded_dynMultiSession_of_pure`: `composeDyn (dynMultiSessionHybrid ...) F.toProtocol` makes
  `0` total calls whenever `(F.toProtocol κ C).IsBounded 0`.
* `isBounded_stringOTProtocol` and `isBounded_dynStringOTProtocol`: uniform total-call budget `2`
  across all `SID`, `len`, `κ`, and `C` (tightening `8 * pLen + 3 * X + 6` and
  `48 * pLen + 66 * X + 41`).
* `isExtQueryBounded_stringOTSim`, `isBounded_dynStringOTHybSim`,
  `isExtQueryBounded_dynStringOTHybSim`, and `isExtQueryBounded_compSim_dynStringOTHybSim`:
  per-activation budgets (`4` external queries, `8` total calls) and composed simulator budget
  `tA * 4`.
* `isQueryBounded_absorbDynHybrid_dynMultiSession`: absorbing `dynMultiSessionHybrid` preserves any
  total-call budget `b` with zero overhead.
* `isQueryBounded_run_dynStringOT_typedPush` and `eval_run_dynStringOT_typedPush_none_eq_zero`:
  reachable-run sampling budgets and zero timeout probability at `ucPullBridgeFuel bZ tA` (real)
  and `ucPullBridgeFuel bZ (tA * 4)` (hybrid ideal).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Crypto
open TypedPush (ucTypedPushSystem ucPullBridgeFuel)

/-- Outer network query type of `dynStringOTProtocol SID len`. -/
abbrev DynStringOTCompNetQ (SID : Type) : Type :=
  DynNetQ SID Empty (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)

/-- Outer network reply type of `dynStringOTProtocol SID len`. -/
abbrev DynStringOTCompNetR : Type :=
  Empty ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR

/-- Intermediate `fotFixedLen`-hybrid dynamic multi-session protocol targeted by
`dynStringOTHybSim SID len`. -/
abbrev dynFixedLenOTHybrid (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :=
  composeDyn (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
    (fotFixedLen len).toProtocol

/-- Lazy dynamic-SID simulator lifting `stringOTSim len` to `dynStringOTProtocol SID len` against
`dynFixedLenOTHybrid SID len`. -/
noncomputable abbrev dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :=
  dynHybridSim (SID := SID) (In := SubSessionInput SID (OTInput (List Bool)))
    (Out := OTOutput (List Bool)) (NetQ := Empty) (NetR := Empty) (stringOTSim len)

private abbrev coinCost {ι : Type} : ℕ ⊕ ι → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private theorem isCostBounded_coin_liftDynParty {SID : Type} {n : ℕ}
    {SubIn SubOut NQ NR α : Type} {prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α}
    {t : ℕ} (h : OracleComp.IsCostBounded coinCost prog t) :
    OracleComp.IsCostBounded coinCost (liftDynParty (NQ := NQ) (NR := NR) prog) t :=
  h.interpret fun
    | .inl k => OracleComp.IsCostBounded.query (cost := coinCost) (Sum.inl k)
    | .inr c => OracleComp.IsCostBounded.query (cost := coinCost)
        (Sum.inr (c.sid, Sum.inl (c.party, c.input)))

private theorem isCostBounded_coin_sendBitOTLoop (r₀ r₁ : List Bool) (k : ℕ) :
    OracleComp.IsCostBounded coinCost (sendBitOTLoop r₀ r₁ k) 0 := by
  induction k with
  | zero => exact .pure _ 0
  | succ k ih =>
    exact ih.bind fun _ => (OracleComp.IsCostBounded.query (cost := coinCost) _).bind_pure

private theorem isCostBounded_coin_chooseBitOTLoop (b : Bool) (k : ℕ) :
    OracleComp.IsCostBounded coinCost (chooseBitOTLoop b k) 0 := by
  induction k with
  | zero => exact .pure _ 0
  | succ k ih =>
    exact ih.bind fun _ => (OracleComp.IsCostBounded.query (cost := coinCost) _).bind_pure

private theorem isCostBounded_coin_pollBitOTLoop (k : ℕ) :
    OracleComp.IsCostBounded coinCost (pollBitOTLoop k) 0 := by
  induction k with
  | zero => exact .pure _ 0
  | succ k ih =>
    exact ih.bind fun _ => (OracleComp.IsCostBounded.query (cost := coinCost) _).bind_pure

private theorem isCostBounded_coin_stringOTHybrid (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput (List Bool)) ⊕ StringOTNetQ) (s : StringOTState) :
    OracleComp.IsCostBounded coinCost (((stringOTHybrid len κ C).handle q).run s) 2 := by
  have hub (m : ℕ) : OracleComp.IsCostBounded coinCost
      (ProbOracleComp.sample (spec := BitOTDynSpec) (uniformBits m)) 1 :=
    (Machine.isQueryBounded_sample (uniformBits_isQueryBounded m)).of_le fun x => by
      cases x <;> simp [coinCost]
  rcases q with ⟨_, _ | b | _⟩ | (_ | _ | _ | _) <;>
    dsimp only [stringOTHybrid, StateT.run] <;> split_ifs
  all_goals first
    | exact .pure _ _
    | exact ((isCostBounded_coin_chooseBitOTLoop b _).bind_pure).mono (by omega)
    | exact ((isCostBounded_coin_pollBitOTLoop _).bind fun r => by
        cases r <;> cases s.receiver.choice <;> cases s.receiver.recvCipher <;>
          exact .pure _ 0).mono (by omega)
    | (cases s.sender.msgs <;> dsimp only <;> (try split_ifs) <;>
        first
        | exact .pure _ _
        | exact ((hub _).bind fun _ => (hub _).bind fun _ =>
            (isCostBounded_coin_sendBitOTLoop _ _ _).bind_pure).mono (by omega))
    | (rcases s.sender.msgs with _ | _ <;> rcases s.sender.masks with _ | ⟨_, _⟩ <;>
        first | exact .pure _ _ | exact ((hub _).bind fun _ => (hub _).bind_pure).mono (by omega))
    | (cases s.sender.sentCipher <;> exact .pure _ _)

/-- For any pure `0`-bounded ideal functionality `F`,
`composeDyn (dynMultiSessionHybrid ...) F.toProtocol` makes `0` calls at initialization and in
every activation. -/
theorem isBounded_dynMultiSession_of_pure {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR} {κ : ℕ} {C : Finset (Fin n)}
    (hF : (F.toProtocol κ C).IsBounded 0) :
    (composeDyn (dynMultiSessionHybrid SID n SubIn SubOut) F.toProtocol κ C).IsBounded 0 := by
  have hrouter : (dynSessionRouter (SID := SID) C (F.toProtocol κ C)).IsBounded 0 :=
    SSP.isBounded_parFinLazy fun _ => isBounded_routeCorrupt C hF
  refine ⟨.pure _ 0, fun q ⟨sρ, sσ⟩ => ?_⟩
  have hwrap : OracleComp.IsCostBounded coinCost
      (((dynHybridWrap (NQ := RoutedNetQ n SubIn BackQ) (NR := RoutedNetR SubOut BackR)
        (dynMultiSessionHybrid SID n SubIn SubOut κ C)).handle q).run sρ) 0 := by
    rcases q with ⟨_, _⟩ | e | ⟨_, _⟩
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := coinCost) _)
    · exact Empty.elim e
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := coinCost) _)
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.run_interpret
      (handler := OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (dynSessionRouter (SID := SID) C (F.toProtocol κ C)).handle)
      (cost := coinCost) (cost' := fun _ => 1)
      (fun
        | .inl k, _ => by
          simp only [OracleComp.sumHandler, coinCost, Sum.elim_inl, StateT.run_lift, bind_pure_comp]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query (cost := fun _ => 1) k))
        | .inr jq, s' => hrouter.2 jq s')
      hwrap sσ)

/-- Tight uniform total-call budget `2` for `stringOTProtocol len κ C` across all `len`, `κ`, `C`
(tightening `8 * pLen + 3 * X + 6`: each `uniformBits` sample costs `1` and `fot Bool` costs
`0`). -/
theorem isBounded_stringOTProtocol (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTProtocol len κ C).IsBounded 2 := by
  have hF0 : (dynSessionRouter (SID := ℕ) C ((fot Bool).toProtocol κ C)).IsBounded 0 :=
    SSP.isBounded_parFinLazy fun _ => isBounded_routeCorrupt C (fot_isBounded Bool κ C)
  have hwrap : ∀ q s, OracleComp.IsCostBounded coinCost
      (((dynHybridWrap (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply)
        (stringOTHybrid len κ C)).handle q).run s) 2 := fun q s => by
    rcases q with p | q
    · exact isCostBounded_coin_liftDynParty (isCostBounded_coin_stringOTHybrid len κ C (.inl p) s)
    · rcases q with oq | ⟨_, _⟩
      · let s' : (stringOTHybrid len κ C).State := s
        change OracleComp.IsCostBounded coinCost
          (liftDynParty ((Sum.inl <$> (stringOTHybrid len κ C).handle (.inr oq)).run s')) 2
        rw [StateT.run_map]
        exact isCostBounded_coin_liftDynParty
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            (isCostBounded_coin_stringOTHybrid len κ C (.inr oq) s'))
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (cost := coinCost) (Sum.inr _)).mono (Nat.zero_le 2))
  refine ⟨.pure _ 2, fun q ⟨sH, sF⟩ => ?_⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.run_interpret
      (handler := OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (dynSessionRouter (SID := ℕ) C ((fot Bool).toProtocol κ C)).handle)
      (cost := coinCost) (cost' := fun _ => 1)
      (fun
        | .inl k, _ => by
          simp only [OracleComp.sumHandler, coinCost, Sum.elim_inl, StateT.run_lift, bind_pure_comp]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query (cost := fun _ => 1) k))
        | .inr jq, s' => hF0.2 jq s')
      (hwrap q sH) sF)

/-- Tight uniform total-call budget `2` for `dynStringOTProtocol SID len κ C` across all `SID`,
`len`, `κ`, and `C` (tightening `48 * pLen + 66 * X + 41`). -/
theorem isBounded_dynStringOTProtocol (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTProtocol SID len κ C).IsBounded 2 := by
  have hS : (corruptRouter C (stringOTProtocol len κ C)).IsBounded 2 :=
    isBounded_routeCorrupt C (isBounded_stringOTProtocol len κ C)
  have hrouter : (dynSessionRouter (SID := SID) C (stringOTProtocol len κ C)).IsBounded 2 :=
    ⟨.pure _ 2, fun ⟨sid, q⟩ s => by
      dsimp only [dynSessionRouter, SSP.parFinLazy, StateT.run]
      cases s sid with
      | none => exact ((OracleComp.IsCostBounded.pure _ 0).bind fun st =>
          (hS.2 q st).bind_pure).mono (by omega)
      | some st => exact ((hS.2 q st).bind_pure).mono (by omega)⟩
  refine ⟨.pure _ 2, fun q ⟨sρ, sσ⟩ => ?_⟩
  have hwrap : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 2))
      (((dynHybridWrap (NQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (NR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
        (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)) κ C)).handle
        q).run sρ) 2 := by
    rcases q with ⟨_, _⟩ | e | ⟨_, _⟩
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 1) (fun _ => 2)) _)
    · exact Empty.elim e
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 1) (fun _ => 2)) _)
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.run_interpret
      (handler := OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (dynSessionRouter (SID := SID) C (stringOTProtocol len κ C)).handle)
      (cost := Sum.elim (fun _ => 1) (fun _ => 2)) (cost' := fun _ => 1)
      (fun
        | .inl k, _ => by
          simp only [OracleComp.sumHandler, Sum.elim_inl, StateT.run_lift, bind_pure_comp]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query (cost := fun _ => 1) k))
        | .inr jq, s' => hrouter.2 jq s')
      hwrap sσ)

/-- Tight per-activation external-query budget `4` for `stringOTSim len κ C` (private bitstring
and fiber samples cost `0`). -/
theorem isExtQueryBounded_stringOTSim (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSim len κ C).IsExtQueryBounded 4 := by
  have hst : ProbOracleComp.IsQueryBounded StringOT.queryIdealStatus 1 :=
    StringOT.queryIdealStatus_isQueryBounded.of_le fun q => by cases q <;> simp
  have hext b : ProbOracleComp.IsQueryBounded (StringOT.extractIdealMsg b) 3 :=
    (StringOT.extractIdealMsg_isQueryBounded b).of_le fun q => by cases q <;> simp
  have hq : ∀ {α : Type} {p : ProbOracleComp StringOT.IdealNetSpec α}
      {k : α → ProbOracleComp StringOT.IdealNetSpec
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
          StringOT.StringOTSimState (stringOTCount len κ))} {n r : ℕ},
      ProbOracleComp.IsQueryBounded p n →
      (∀ a, ProbOracleComp.IsQueryBounded (k a) (r - n)) → n ≤ r →
      ProbOracleComp.IsQueryBounded (p >>= k) r := fun hp hk hle =>
    (hp.bind hk).mono (by omega)
  intro q (s : StringOT.StringOTSimState (stringOTCount len κ))
  rcases q with _ | (⟨⟩ | ⟨⟩ | _ | ⟨⟩) | ⟨sid, _ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    dsimp only [stringOTSim, StateT.run, StringOT.simReadCipher, StringOT.simReadCipherCorruptRecv,
      StringOT.simDeliverCipher, StringOT.simDeliverSub, StringOT.simDeliverSubCorruptRecv] <;>
    repeat (first
      | with_reducible exact OracleComp.IsCostBounded.pure _ _
      | with_reducible refine hq hst (fun _ => ?_) (by omega)
      | with_reducible refine hq (hext _) (fun _ => ?_) (by omega)
      | with_reducible refine hq (ProbOracleComp.IsQueryBounded.query _) (fun _ => ?_) (by omega)
      | with_reducible refine hq (ProbOracleComp.IsQueryBounded.sample _) (fun _ => ?_) (by omega)
      | split)

/-- Tight total-call budget `8` for `dynStringOTHybSim SID len κ C` (tightening
`2 * 8 + 1 = 17`, since `stringOTSim.init` makes `0` calls). -/
theorem isBounded_dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTHybSim SID len κ C).IsBounded 8 := by
  have hS : (stringOTSim len κ C).IsBounded 8 := by
    simpa only [Polynomial.eval_ofNat] using stringOTSim_polyBounded len κ C
  let ideSpec := netSpec
    (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool)))
      (DynNetQ SID Empty (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)))
    (RoutedNetR (OTOutput (List Bool)) (Empty ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
  have hlift (sid : SID) {α : Type}
      {p : ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α}
      (hp : OracleComp.IsQueryBounded p 8) :
      OracleComp.IsQueryBounded (liftDynSubNet (In := SubSessionInput SID (OTInput (List Bool)))
        (Out := OTOutput (List Bool)) (NetQ := Empty) (NetR := Empty) sid p) 8 :=
    hp.interpret fun
      | .inl k => OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inl k)
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _)
  refine ⟨.pure _ 8, fun q s => ?_⟩
  rcases q with p | e | ⟨sid, sq⟩
  · change OracleComp.IsQueryBounded
      ((fun r => (outerReply r, s)) <$> ProbOracleComp.query (spec := ideSpec) (Sum.inl p)) 8
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).mono (by omega))
  · exact Empty.elim e
  · dsimp only [dynStringOTHybSim, dynHybridSim, dynHybridSimMachine, StateT.run]
    cases s sid with
    | none =>
      exact (Nat.zero_add 8) ▸ (OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0).bind
        fun st => hlift sid ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS.2 sq st))
    | some st =>
      exact hlift sid ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS.2 sq st))

/-- Tight per-activation external-query budget `4` for `dynStringOTHybSim SID len κ C`. -/
theorem isExtQueryBounded_dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTHybSim SID len κ C).IsExtQueryBounded 4 := by
  have hS := isExtQueryBounded_stringOTSim len κ C
  let ideSpec := netSpec
    (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool)))
      (DynNetQ SID Empty (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)))
    (RoutedNetR (OTOutput (List Bool)) (Empty ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
  have hlift (sid : SID) {α : Type}
      {p : ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α}
      (hp : ProbOracleComp.IsQueryBounded p 4) :
      ProbOracleComp.IsQueryBounded (liftDynSubNet (In := SubSessionInput SID (OTInput (List Bool)))
        (Out := OTOutput (List Bool)) (NetQ := Empty) (NetR := Empty) sid p) 4 :=
    hp.interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _)
  intro q s
  rcases q with p | e | ⟨sid, sq⟩
  · change ProbOracleComp.IsQueryBounded
      ((fun r => (outerReply r, s)) <$> ProbOracleComp.query (spec := ideSpec) (Sum.inl p)) 4
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (by omega))
  · exact Empty.elim e
  · dsimp only [dynStringOTHybSim, dynHybridSim, dynHybridSimMachine, StateT.run]
    cases s sid with
    | none =>
      exact (Nat.zero_add 4) ▸ (ProbOracleComp.IsQueryBounded.sample _).bind
        fun st => hlift sid ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS sq st))
    | some st =>
      exact hlift sid ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS sq st))

/-- External-query budget `tA * 4` for `compSim (dynStringOTHybSim SID len) A`. -/
theorem isExtQueryBounded_compSim_dynStringOTHybSim (SID : Type) [DecidableEq SID]
    (len : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR Q R}
    {κ tA : ℕ} {C : Finset (Fin 2)} (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (dynStringOTHybSim SID len) A κ C).IsExtQueryBounded (tA * 4) :=
  hA.comp (isExtQueryBounded_dynStringOTHybSim SID len κ C)

/-- Absorbing the stateless `1`-call wrapper `dynMultiSessionHybrid` preserves any total-call
budget `b` with zero overhead. -/
theorem isQueryBounded_absorbDynHybrid_dynMultiSession (SID : Type)
    {C : Finset (Fin 2)}
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
    (κ : ℕ) (z : List Bool) {b : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) b) :
    OracleComp.IsQueryBounded
      (absorbDynHybrid C (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
        Z κ z) b := by
  have hM : (routeCorrupt C (dynHybridWrap
      (NQ := RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (NR := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
      (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)) κ C))).IsBounded
      1 := by
    refine ⟨.pure _ 1, fun q _ => ?_⟩
    rcases q with ⟨_, _⟩ | ⟨_, _⟩ | e | ⟨_, _⟩
    · dsimp only [routeCorrupt, dynHybridWrap, hybridWrapWith, dynMultiSessionHybrid, StateT.run]
      split_ifs
      · exact .pure _ 1
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _)
    · dsimp only [routeCorrupt, routeNet, dynHybridWrap, hybridWrapWith, dynMultiSessionHybrid,
        StateT.run]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _)
      · exact .pure _ 1
    · exact Empty.elim e
    · dsimp only [routeCorrupt, routeNet, dynHybridWrap, hybridWrapWith, dynMultiSessionHybrid,
        StateT.run]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _)
  rw [absorbDynHybrid, Machine.link]
  refine ((Machine.isQueryBounded_sample (.pure () 0)).bind fun s => ?_).mono (Nat.zero_add b).le
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.run_interpret
      (cost := fun _ => 1) (cost' := fun _ => 1)
      (fun
        | .inl k, _ => by
          dsimp only [Machine.handler, StateT.run_lift, bind_pure_comp]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query (cost := fun _ => 1) k))
        | .inr jq, s' => hM.2 jq s') hZ s)

/-- Reachable-run sampling budgets for `dynStringOTProtocol SID len` (real) and
`dynFixedLenOTHybrid SID len` with `compSim (dynStringOTHybSim SID len) A` (hybrid ideal),
for every `fuel₁, fuel₂ : ℕ`. -/
theorem isQueryBounded_run_dynStringOT_typedPush (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR Q R}
    {C : Finset (Fin 2)}
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R}
    {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ)
    (fuel₁ fuel₂ : ℕ) :
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
      z fuel₁).IsQueryBounded (tA + 2 + fuel₁ * max tZ (max tA 2)) ∧
    (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
      (compSim (dynStringOTHybSim SID len) A) C Z κ)
      z fuel₂).IsQueryBounded
      (ucCompSimBound 8 tA + fuel₂ * max tZ (ucCompSimBound 8 tA)) := by
  have hR := TypedPush.isQueryBounded_run_ucTypedPushSystem
    (isBounded_dynStringOTProtocol SID len κ C) hA hZ fuel₁
  have hF0 := isBounded_dynMultiSession_of_pure (SID := SID) (fotFixedLen_isBounded len κ C)
  have hI := TypedPush.isQueryBounded_run_ucTypedPushSystem
    (A := compSim (dynStringOTHybSim SID len) A) hF0
    (hA.comp (isBounded_dynStringOTHybSim SID len κ C)) hZ fuel₂
  simpa only [ucCompSimBound, Nat.add_zero, Nat.max_zero] using And.intro hR hI

/-- Zero-timeout completion for both real and hybrid-ideal `ucTypedPushSystem` runs of
`dynStringOTProtocol SID len` at `ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * 4)`. -/
theorem eval_run_dynStringOT_typedPush_none_eq_zero (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 4) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
      z fuel₁).eval none = 0 ∧
    (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
      (compSim (dynStringOTHybSim SID len) A) C Z κ)
      z fuel₂).eval none = 0 :=
  ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
      (isExtQueryBounded_compSim_dynStringOTHybSim SID len hA) hfuel₂⟩

end Cslib.Crypto.Protocols.UC
