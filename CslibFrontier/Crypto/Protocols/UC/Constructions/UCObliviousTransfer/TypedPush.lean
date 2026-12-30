/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Realize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum.Prime

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Realization of PVW08 Dual-Mode OT

This module lifts `fcrs`-hybrid shifted-key PVW08 1-out-of-2 oblivious transfer
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer.lean`, `Concrete.lean`,
`Realize.lean`) into `UC.TypedPush`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`) via `ucTypedPushSystem` (`#8377`, `#11047`).

## Model and scope

* **Pull-bridge embedding (`ucTypedPushSystem`), not native push or ITM UC:** Results apply to
  `ucTypedPushSystem π A C Z κ` over `PushRole` (`ucWiring`) with explicit external-query budgets
  and scheduler fuel `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1`. Unconstrained native
  `PushComponent` adversaries/environments and Canetti's [Canetti2020] ITM UC are outside scope.
* **Fixed-party static corruption (`C ∈ {∅, {0}, {1}, {0, 1}}`) for `fot Bool`:** When sender
  `0 ∈ C`, security is unconditional (`(F.order (d κ))⁻¹ + 6 / 2 ^ κ` for `C = {0}`, `0` for
  `{0, 1}`). When `0 ∉ C`, concrete TV-distance security reduces to strict-PPT distinguisher
  `pvwDDHDistinguisherSampled` (`+ 6 * (F.order (d κ))⁻¹ + 25 / 2 ^ κ`), yielding asymptotic
  `Computational.Close` from `PrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))` and
  `ComputableInPolyTime d encUnary F.encDesc`.
* **Fuel sharpness:** `abortPVWOTEnv` (`bZ = 4`) exhibits exact threshold `10 < 11 ≤
  ucPullBridgeFuel 4 1 = 17` on `pvwOTProtocol` with `dummyAdversary` (`fuel ≤ 10` times out with
  `Game.advantage = 1`; `fuel ≥ 11` decides `true` with probability `1`).

## Main results
* Budgets: `isBounded_pvwOTProtocol`, `isExtQueryBounded_pvwOTSim`, `isBounded_pvwOTSim`,
  `isQueryBounded_honestPVWOTEnv`, `isQueryBounded_abortPVWOTEnv`,
  `isQueryBounded_run_ucTypedPushSystem_pvwOT`.
* Security & separation: `ucTypedPush_pvwOT_concrete_bound`,
  `ucTypedPush_pvwOT_corruptSender_indistinguishableWithin`, `ucTypedPush_pvwOT_close_of_ddh`,
  `eval_run_ucTypedPushSystem_pvwOT_honest_complete`,
  `eval_run_ucTypedPushSystem_pvwOT_abort_threshold`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Budgets

private theorem sampleNonzeroExp_isQueryBounded (F : PrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) :
    (F.sampleNonzeroExp κ desc).IsQueryBounded (κ + (encNat (F.order desc)).length) := by
  simpa only [PrimeOrderGroupFamily.sampleNonzeroExp, ProbComp.sampleModNat,
    ProbComp.sampleBinaryNat, OracleComp.isCostBounded_map_iff, Nat.mul_one] using
    Cslib.BitString.isCostBounded_sampleList (fun _ => 1) (κ + (encNat (F.order desc)).length)

private theorem isQueryBounded_pvwSampleEncPairSampled (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (crs : CRSTriple) (pk : PVWRecvMsg) (msgs : OTMessages Bool) :
    (pvwSampleEncPairSampled F desc κ crs pk msgs).IsQueryBounded
      (4 * (κ + (encNat (F.order desc)).length)) := by
  have h1 := sampleNonzeroExp_isQueryBounded F κ desc
  unfold pvwSampleEncPairSampled
  exact (h1.bind fun _ => h1.bind fun _ => h1.bind fun _ => h1.bind fun _ =>
    .pure _ 0).mono (by omega)

private theorem isQueryBounded_pvwCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (pvwCRS F d κ).IsQueryBounded (2 * (κ + (encNat (F.order (d κ))).length)) := by
  have h1 := F.sampleExp_isQueryBounded κ (d κ)
  unfold pvwCRS
  exact (h1.bind fun _ => h1.bind fun _ => .pure _ 0).mono (by omega)

private theorem isQueryBounded_pvwStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (ocrs : Option CRSTriple)
    (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (stRaw : PVWState) :
    (pvwStep F desc κ C ocrs q stRaw).IsQueryBounded
      (4 * (κ + (encNat (F.order desc)).length)) := by
  rcases q with ⟨i, _ | b | _⟩ | (_ | pk | _ | ct | _) <;> simp only [pvwStep] <;>
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_ <;> split_ifs
  all_goals try exact .pure _ _
  all_goals
    first
    | (cases (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stRaw).senderMsgs <;> exact .pure _ _)
    | (cases (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stRaw).recvChoice <;> cases ocrs <;>
        first | exact .pure _ _ | exact ((sampleNonzeroExp_isQueryBounded
          F.toPrimeOrderGroupFamily κ desc).bind fun _ => .pure _ 0).mono (by omega))
    | (cases (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stRaw).senderMsgs <;>
      cases (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stRaw).senderCT <;> cases ocrs <;> dsimp only <;>
      first | exact .pure _ _ | exact ((isQueryBounded_pvwSampleEncPairSampled
        F.toPrimeOrderGroupFamily desc κ _ _ _).bind fun _ => .pure _ 0).mono (by omega))
    | (cases (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stRaw).recvOut <;>
      cases (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) stRaw).recvChoice <;> dsimp only <;> exact .pure _ _)

private theorem isCostBounded_sample_const {Query : Type} {spec : Query → Type} {α : Type}
    {sp : ProbComp α} {b sCost qCost : ℕ} (h : sp.IsQueryBounded b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (ProbOracleComp.sample (spec := spec) sp) (b * sCost) := by
  induction h with
  | pure a n => exact .pure a _
  | liftBind q cont n _ ih =>
    rw [ProbOracleComp.sample_bind, ProbOracleComp.sample, OracleComp.substitute_query]
    exact ((OracleComp.IsCostBounded.query (Sum.inl q)).bind ih).mono
      (by simp [Nat.add_mul, Nat.add_comm])

private theorem isCostBounded_sampleOnly_pvwOTHybridAt (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) (stRaw : PVWState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (((pvwOTHybridAt F desc κ C).handle q).run stRaw)
      (4 * (κ + (encNat (F.order desc)).length)) := by
  have hstep' (ocrs) : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      (ProbOracleComp.sample (spec := partySpec 2 Unit CRSTriple)
        (pvwStep F desc κ C ocrs q stRaw))
      (4 * (κ + (encNat (F.order desc)).length)) := by
    simpa only [Nat.mul_one] using
      isCostBounded_sample_const (sCost := 1) (qCost := 0)
        (isQueryBounded_pvwStep F desc κ C ocrs q stRaw)
  rcases q with ⟨i, _ | b | _⟩ | (_ | pk | _ | ct | _)
  · exact hstep' none
  · dsimp only [pvwOTHybridAt, StateT.run]
    split_ifs
    · exact hstep' none
    · refine ((OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inr (1, ()))).bind
        fun ocrs => hstep' ocrs).mono ?_
      simp only [Sum.elim_inr, Nat.zero_add]
      exact le_rfl
  · exact hstep' none
  · exact hstep' none
  · dsimp only [pvwOTHybridAt, StateT.run]
    split_ifs
    · exact hstep' none
    · refine ((OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inr (0, ()))).bind
        fun ocrs => hstep' ocrs).mono ?_
      simp only [Sum.elim_inr, Nat.zero_add]
      exact le_rfl
  · exact hstep' none
  · exact hstep' none
  · exact hstep' none

/-- Total per-activation sampling budget `4 * (κ + |encNat (F.order (d κ))|)` for
`pvwOTProtocol F d κ C` across every static corruption set `C`. -/
theorem isBounded_pvwOTProtocol (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pvwOTProtocol F d κ C).IsBounded (4 * (κ + (encNat (F.order (d κ))).length)) := by
  let P := routeCorrupt C ((fcrs 2 (pvwCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C)
  have hP0 : ∀ q s, OracleComp.IsQueryBounded ((P.handle q).run s) 0 := fun q s => by
    rcases q with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;> simp only [P, routeCorrupt, routeNet, fcrs,
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    · split_ifs <;> exact .pure _ _
    · split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
      · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  refine ⟨?_, fun q ⟨sH, sC⟩ => ?_⟩
  · change OracleComp.IsQueryBounded
      (P.init >>= fun s₂ => (pvwOTHybrid F d κ C).init >>= fun s₁ => pure (s₁, s₂))
      (4 * (κ + (encNat (F.order (d κ))).length))
    refine ((isQueryBounded_pvwCRS F.toPrimeOrderGroupFamily d κ).bind fun _ =>
      (OracleComp.IsCostBounded.pure () 0).bind fun _ => .pure _ 0).mono ?_
    omega
  · have hW : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        (((hybridWrap (NQ := RoutedNetQ 2 Unit Unit) (NR := RoutedNetR CRSTriple CRSTriple)
          (pvwOTHybrid F d κ C)).handle q).run sH)
        (4 * (κ + (encNat (F.order (d κ))).length)) := by
      rcases q with iq | nq | sq
      · exact (isCostBounded_sampleOnly_pvwOTHybridAt F (d κ) κ C (.inl iq) sH).interpret
          fun x => by cases x <;> exact OracleComp.IsCostBounded.query _
      · erw [hybridWrap_handle_inr_inl]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isCostBounded_sampleOnly_pvwOTHybridAt F (d κ) κ C (.inr nq) sH).interpret
            fun x => by cases x <;> exact OracleComp.IsCostBounded.query _)
      · erw [hybridWrap_handle_inr_inr]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (Sum.inr _)).mono (Nat.zero_le _))
    have hrun := OracleComp.IsCostBounded.run_interpret
      (ι := ℕ ⊕ (Fin 2 × Unit ⊕ RoutedNetQ 2 Unit Unit))
      (handler := OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) P.handle)
      (cost := Sum.elim (fun _ => 1) (fun _ => 0))
      (cost' := fun (_ : ℕ ⊕ Empty) => 1)
      (fun
        | .inl k, s => by
          simp only [OracleComp.sumHandler, Sum.elim_inl, StateT.run_lift, bind_pure_comp]
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
        | .inr j, s => by
          simp only [OracleComp.sumHandler, Sum.elim_inr]
          exact hP0 j s) hW sC
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hrun

private theorem isCostBounded_pvwSimSampleBind {α : Type} {sCost qCost : ℕ}
    {sp : ProbComp α} {m b : ℕ} (hsp : sp.IsQueryBounded b)
    {k : α → ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply))
      (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState)}
    (hk : ∀ x, OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost)) (k x) m) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (ProbOracleComp.sample sp >>= k) (sCost * b + m) := by
  have hs : OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (ProbOracleComp.sample sp :
        ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
          (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α) (b * sCost) :=
    isCostBounded_sample_const hsp
  rw [Nat.mul_comm sCost b]
  exact hs.bind hk

private theorem isCostBounded_pvwSimQueryBind {sCost qCost m : ℕ}
    {q : RoutedNetQ 2 (OTInput Bool) OTBackdoor}
    {k : RoutedNetR (OTOutput Bool) OTBackdoorReply →
      ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply))
        (RoutedNetR (OTOutput Bool) PVWFullNetR × PVWSimState)}
    (hk : ∀ r, OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost)) (k r) m) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (queryNet q >>= k) (qCost + m) :=
  ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => sCost) (fun _ => qCost))
    (Sum.inr q)).mono (by simp)).bind hk

private theorem isCostBounded_pvwOTSimAt_deliverPK (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sCost qCost : ℕ) (pk : PVWRecvMsg)
    (stRaw : PVWSimState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (((pvwOTSimAt F desc κ C).handle (.inr (.inl (.deliverPK pk)))).run stRaw)
      (6 * (sCost * (κ + (encNat (F.order desc)).length)) + 4 * qCost) := by
  have hexp := F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc
  have hpair (crs) (pk') (msgs) :=
    isQueryBounded_pvwSampleEncPairSampled F.toPrimeOrderGroupFamily desc κ crs pk' msgs
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [pvwOTSimAt, StateT.run, h0, h1, ↓reduceIte]
  all_goals try exact .pure _ _
  all_goals
    cases (sanitizePVWSimState _ _ stRaw).simCT <;> dsimp only
    all_goals try exact .pure _ _
  · by_cases hvalid : pvwValidRecvMsg F desc pk = true <;> simp only [hvalid, ↓reduceIte]
    · refine (isCostBounded_pvwSimQueryBind
        (m := 4 * (sCost * (κ + (encNat (F.order desc)).length)) + 3 * qCost) fun r => ?_).mono
        (by omega)
      rcases r with _ | s | _ <;> dsimp only <;> try exact .pure _ _
      by_cases hs : s.senderReady = true <;> simp only [hs, ↓reduceIte]
      · exact (isCostBounded_pvwSimQueryBind fun _ => isCostBounded_pvwSimQueryBind fun _ =>
          isCostBounded_pvwSimQueryBind fun _ => isCostBounded_pvwSimSampleBind (hpair _ _ _)
            fun _ => .pure _ 0).mono (by nlinarith)
      · exact .pure _ _
    · exact .pure _ _
  · refine (isCostBounded_pvwSimQueryBind
      (m := 6 * (sCost * (κ + (encNat (F.order desc)).length)) + 3 * qCost) fun r => ?_).mono
      (by omega)
    rcases r with _ | s | _ <;> dsimp only <;> try exact .pure _ _
    split_ifs <;> try exact .pure _ _
    cases (sanitizePVWSimState _ _ stRaw).simPK <;> dsimp only
    · refine (isCostBounded_pvwSimSampleBind (sCost := sCost) (qCost := qCost)
        (m := 5 * (sCost * (κ + (encNat (F.order desc)).length))) hexp fun _ =>
        (isCostBounded_pvwSimSampleBind (sCost := sCost) (qCost := qCost)
          (m := 4 * (sCost * (κ + (encNat (F.order desc)).length))) hexp fun _ => ?_).mono
          (by nlinarith)).mono (by nlinarith)
      rw [pure_bind]
      split_ifs <;> try exact .pure _ _
      exact (isCostBounded_pvwSimSampleBind (sCost := sCost) (qCost := qCost) (m := 0)
        (hpair _ _ _) fun _ => .pure _ 0).mono (by nlinarith)
    · rw [pure_bind]
      split_ifs <;> try exact .pure _ _
      exact (isCostBounded_pvwSimSampleBind (sCost := sCost) (qCost := qCost) (m := 0)
        (hpair _ _ _) fun _ => .pure _ 0).mono (by nlinarith)

private theorem isCostBounded_pvwOTSimAt_deliverCT (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sCost qCost : ℕ) (ct : PVWSendMsg)
    (stRaw : PVWSimState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (((pvwOTSimAt F desc κ C).handle (.inr (.inl (.deliverCT ct)))).run stRaw)
      (6 * (sCost * (κ + (encNat (F.order desc)).length)) + 4 * qCost) := by
  have hexp := F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [pvwOTSimAt, StateT.run, h0, h1, ↓reduceIte]
  all_goals try exact .pure _ _
  all_goals
    split_ifs
    all_goals try exact .pure _ _
  · refine (isCostBounded_pvwSimQueryBind
      (m := sCost * (κ + (encNat (F.order desc)).length) + 2 * qCost) fun r => ?_).mono
      (by omega)
    rcases r with _ | s | _ <;> dsimp only <;> try exact .pure _ _
    split_ifs <;> try exact .pure _ _
    cases (sanitizePVWSimState _ _ stRaw).simPK
    · refine (isCostBounded_pvwSimSampleBind hexp (m := 2 * qCost) fun _ => ?_).mono (by omega)
      rw [pure_bind]
      exact (isCostBounded_pvwSimQueryBind fun _ =>
        isCostBounded_pvwSimQueryBind fun _ => .pure _ 0).mono (by omega)
    · exact (isCostBounded_pvwSimQueryBind fun _ =>
        isCostBounded_pvwSimQueryBind fun _ => .pure _ 0).mono (by omega)
  · exact (isCostBounded_pvwSimQueryBind fun _ => .pure _ 0).mono (by omega)

private theorem isCostBounded_pvwOTSimAt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (sCost qCost : ℕ)
    (qIn : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stRaw : PVWSimState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => sCost) (fun _ => qCost))
      (((pvwOTSimAt F desc κ C).handle qIn).run stRaw)
      (6 * (sCost * (κ + (encNat (F.order desc)).length)) + 4 * qCost) := by
  have hexp := F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc
  rcases qIn with p | (_ | pk | _ | ct | _) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;> try exact .pure _ _
  · by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [pvwOTSimAt, StateT.run, h0, h1, ↓reduceIte]
    all_goals try exact .pure _ _
    all_goals
      cases (sanitizePVWSimState _ _ stRaw).simPK <;> dsimp only
      all_goals try exact .pure _ _
      · refine (isCostBounded_pvwSimQueryBind
          (m := 2 * (sCost * (κ + (encNat (F.order desc)).length))) fun r => ?_).mono (by omega)
        rcases r with _ | _ | _ <;> dsimp only <;> try exact .pure _ _
        split_ifs <;>
          first
          | exact .pure _ _
          | (refine (isCostBounded_pvwSimSampleBind hexp fun _ => .pure _ 0).mono (by omega))
          | (refine (isCostBounded_pvwSimSampleBind hexp fun _ =>
              isCostBounded_pvwSimSampleBind hexp fun _ => .pure _ 0).mono (by omega))
  · exact isCostBounded_pvwOTSimAt_deliverPK F desc κ C sCost qCost pk stRaw
  · exact isCostBounded_pvwOTSimAt_deliverCT F desc κ C sCost qCost ct stRaw
  · dsimp only [pvwOTSimAt, StateT.run]
    split_ifs
    · exact .pure _ _
    · exact (isCostBounded_pvwSimQueryBind fun _ => .pure _ 0).mono (by omega)

/-- Tight per-activation external-query budget `4` for the PVW08 OT simulator `pvwOTSim F d`. -/
theorem isExtQueryBounded_pvwOTSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pvwOTSim F d κ C).IsExtQueryBounded 4 := fun q s => by
  have h := isCostBounded_pvwOTSimAt F (d κ) κ C 0 1 q s
  dsimp only [pvwOTSim]
  simpa only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.mul_one] using h

/-- Concrete initialization and per-activation total-call budget `6 * (κ + |encNat (F.order
(d κ))|) + 4` for `pvwOTSim F d κ C`. -/
theorem isBounded_pvwOTSim (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (pvwOTSim F d κ C).IsBounded (6 * (κ + (encNat (F.order (d κ))).length) + 4) := by
  have hexp := F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ (d κ)
  refine ⟨?_, fun q s => ?_⟩
  · dsimp only [pvwOTSim, pvwOTSimAt]
    split_ifs
    · exact (hexp.bind fun _ => hexp.bind fun _ => hexp.bind fun _ => .pure _ 0).mono
        (by omega)
    · exact (hexp.bind fun _ => hexp.bind fun _ => .pure _ 0).mono (by omega)
  · dsimp only [pvwOTSim]
    refine ((isCostBounded_pvwOTSimAt F (d κ) κ C 1 1 q s).of_le ?_).mono (by omega)
    intro x
    cases x <;> exact le_rfl

private theorem isQueryBounded_pvwQueryBind
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    {m : ℕ} {k : PVWExecSpec q → ProbOracleComp PVWExecSpec Bool}
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) m) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (m + 1) := by
  rw [Nat.add_comm]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hk

/-- Exact `7`-call budget for the canonical honest OT environment `honestPVWOTEnv`. -/
theorem isQueryBounded_honestPVWOTEnv (msgs : OTMessages Bool) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (honestPVWOTEnv msgs b κ z) 7 := by
  refine isQueryBounded_pvwQueryBind (.inl (0, .send msgs)) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .choose b)) fun _ =>
    isQueryBounded_pvwQueryBind (.inr (.inr (.inl .readPK))) fun rpk => ?_
  rcases rpk with _ | (_ | _ | _) | _ <;> try exact .pure _ _
  rename_i pk
  rcases pk with _ | pk <;> try exact .pure _ _
  refine isQueryBounded_pvwQueryBind (.inr (.inr (.inl (.deliverPK pk)))) fun _ =>
    isQueryBounded_pvwQueryBind (.inr (.inr (.inl .readCT))) fun rct => ?_
  rcases rct with _ | (_ | ct | _) | _ <;> try exact .pure _ _
  rcases ct with _ | ct <;> try exact .pure _ _
  exact isQueryBounded_pvwQueryBind (.inr (.inr (.inl (.deliverCT ct)))) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .query)) fun _ => .pure _ _

/-- Exact `4`-call budget for the canonical abort OT environment `abortPVWOTEnv`. -/
theorem isQueryBounded_abortPVWOTEnv (msgs : OTMessages Bool) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (abortPVWOTEnv msgs b κ z) 4 :=
  isQueryBounded_pvwQueryBind (.inl (0, .send msgs)) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .choose b)) fun _ =>
    isQueryBounded_pvwQueryBind (.inr (.inr (.inl .abort))) fun _ =>
    isQueryBounded_pvwQueryBind (.inl (1, .query)) fun _ => .pure _ _

end Budgets

section ConcreteAndAsymptotic

/-- Reachable-run sampling budgets for PVW08 OT and `fot Bool` in `ucTypedPushSystem` across all
`fuel₁, fuel₂ : ℕ` (including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_ucTypedPushSystem_pvwOT (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    {κ qA qZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (fuel₁ fuel₂ : ℕ) :
    let qP := 4 * (κ + (encNat (F.order (d κ))).length)
    let qS := ucCompSimBound (6 * (κ + (encNat (F.order (d κ))).length) + 4) qA
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ) z fuel₁).IsQueryBounded
        (qA + qP + fuel₁ * max qZ (max qA qP)) ∧
      (TypedPush.run (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ)
          z fuel₂).IsQueryBounded (qS + fuel₂ * max qZ qS) := by
  refine ⟨isQueryBounded_run_ucTypedPushSystem (isBounded_pvwOTProtocol F d κ C) hA hZ fuel₁, ?_⟩
  have hS : ((compSim (pvwOTSim F d) A) κ C).IsBounded
      (ucCompSimBound (6 * (κ + (encNat (F.order (d κ))).length) + 4) qA) :=
    hA.comp (isBounded_pvwOTSim F d κ C)
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (fot_isBounded Bool κ C) hS hZ fuel₂

private theorem isExtQueryBounded_compSim_pvwOTSim (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (κ : ℕ) (C : Finset (Fin 2)) {tA : ℕ} (hA : (A κ C).IsExtQueryBounded tA) :
    ((compSim (pvwOTSim F d) A) κ C).IsExtQueryBounded (4 * tA) := by
  rw [Nat.mul_comm]
  exact hA.comp (isExtQueryBounded_pvwOTSim F d κ C)

/-- Concrete `UC.TypedPush` zero-timeout completion and unified four-corruption TV-distance / DDH
bound for PVW08 OT under `ucPullBridgeFuel` (`0` for `C = {0, 1}`, `(F.order (d κ))⁻¹ + 6 / 2 ^ κ`
for `C = {0}`, and `ddhAdv(pvwDDHDistinguisherSampled) + 6 * (F.order (d κ))⁻¹ + 25 / 2 ^ κ`
when `0 ∉ C`). -/
theorem ucTypedPush_pvwOT_concrete_bound (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    (draw : Computational.Sampler) (κ : ℕ) {bZ : List Bool → ℕ} {tA : ℕ}
    {fuel₁ fuel₂ : List Bool → ℕ}
    (hA : (A κ C).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (4 * tA) ≤ fuel₂ z) :
    (∀ z ∈ (draw κ).eval.support,
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ) z (fuel₁ z)).eval none = 0 ∧
      (TypedPush.run (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ)
        z (fuel₂ z)).eval none = 0) ∧
    Game.advantage
      (Computational.sampled
        (fun κ' z => TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ') z
          (fuel₁ z)) draw κ)
      (Computational.sampled
        (fun κ' z => TypedPush.exec
          (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ') z
          (fuel₂ z)) draw κ) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw) κ) +
        6 * (F.order (d κ) : ℝ≥0)⁻¹ +
        (25 : ℝ≥0) / 2 ^ κ := by
  have hS := isExtQueryBounded_compSim_pvwOTSim F d A κ C hA
  refine ⟨fun z hz => ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z (hZ z hz) hA
      (hfuel₁ z hz), eval_run_ucTypedPushSystem_none_eq_zero _ (compSim (pvwOTSim F d) A) C Z κ z
      (hZ z hz) hS (hfuel₂ z hz)⟩, ?_⟩
  have hr : Computational.sampled
      (fun κ' z => TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ') z
        (fuel₁ z)) draw κ =
      (draw κ).eval.bind fun z => (UC.exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C
        (absorbAdversary C A Z) κ z).eval :=
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      rw [eval_exec_ucTypedPushSystem _ A C Z κ z (hZ z hz) hA (hfuel₁ z hz),
        exec_eq_exec_dummy _ A C Z κ z]
  have hi : Computational.sampled
      (fun κ' z => TypedPush.exec
        (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ') z
        (fuel₂ z)) draw κ =
      (draw κ).eval.bind fun z => (UC.exec (fot Bool).toProtocol (pvwOTSim F d) C
        (absorbAdversary C A Z) κ z).eval :=
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      rw [eval_exec_ucTypedPushSystem _ (compSim (pvwOTSim F d) A) C Z κ z (hZ z hz) hS
          (hfuel₂ z hz), exec_compSim _ (pvwOTSim F d) A C Z κ z]
  rw [hr, hi]
  exact advantage_pvwOT_dummy_sampled_le F d C (absorbAdversary C A Z) draw κ

/-- **Unconditional corrupt-sender `UC.TypedPush` security:** whenever `Within` fixes a static
corruption set `C` containing sender `0` and supplies external-query bounds meeting
`ucPullBridgeFuel bZ tA ≤ fuel₁` and `ucPullBridgeFuel bZ (4 * tA) ≤ fuel₂`, `ucTypedPushGame`
realizes `fot Bool` unconditionally with error `0` (`1 ∈ C`) or `(F.order (d κ))⁻¹ + 6 / 2 ^ κ`
(`1 ∉ C`). -/
theorem ucTypedPush_pvwOT_corruptSender_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ C) {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (OTInput Bool) (OTOutput Bool) Q R → Prop}
    (hC : ∀ κ r test, Within κ r test → test.corrupted = C)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (4 * tA) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (pvwOTProtocol F d) A fuel₁)
      (ucTypedPushGame (fot Bool).toProtocol (compSim (pvwOTSim F d) A) fuel₂)
      Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ) := by
  have hpull : Game.IndistinguishableWithin (ucGame (pvwOTProtocol F d) A)
      (ucGame (fot Bool).toProtocol (compSim (pvwOTSim F d) A)) Within
      (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ) := by
    intro κ r test hw
    have hbase := pvwOT_corruptSender_indistinguishableWithin F d h0 A
      (fun _ _ _ => True) κ () (test.env, fun _ => pure test.aux) trivial
    dsimp only [ucGame]
    rw [hC κ r test hw]
    simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using hbase
  refine ucTypedPushGame_indistinguishableWithin hpull
    (fun κ r test hw =>
      let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    fun κ r test hw => let ⟨bZ, tA, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, 4 * tA, hZ, isExtQueryBounded_compSim_pvwOTSim F d A κ test.corrupted hA, hf₂⟩

/-- Asymptotic `Computational.Close` in `UC.TypedPush` for PVW08 OT from
`PrimeOrderGroupFamily.DDH` across all four static corruption patterns under strict-PPT
adversaries and `pvwOTSource` testers. -/
theorem ucTypedPush_pvwOT_close_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {Q R : Type} (control : WordPort Q R)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R}
    (hA : A.IsPPT pvwOTRealNetPort control)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    (hZ : (pvwOTSource control).Tests fotBoolPartyPort control A C Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (4 * tA κ) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) A C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec
        (ucTypedPushSystem (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z κ) z
        (fuel κ z)) := by
  have hclose := (pvwOTWitness_of_ddh F hd control hddh A ⟨hA, trivial⟩).close C Z hZ
  exact typedPush_of_close hclose hbZ (fun κ => htA κ)
    (fun κ => isExtQueryBounded_compSim_pvwOTSim F d A κ C (htA κ))
    (fun κ z => (Nat.le_trans (by
        simp only [ucPullBridgeFuel]
        nlinarith) (hfuel κ z)))
    hfuel

end ConcreteAndAsymptotic

section CompletenessAndSharpness

/-- Honest-run completeness in `UC.TypedPush`: at sufficient fuel `ucPullBridgeFuel 7 1 = 29`,
`ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ`
decides `true` with probability `1` and zero timeout probability (`ucPullBridgeFuel 7 1 ≤ fuel`). -/
theorem eval_run_ucTypedPushSystem_pvwOT_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel 7 1 ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
      (honestPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded (honestPVWOTEnv msgs b κ z) 7 :=
    (isQueryBounded_honestPVWOTEnv msgs b κ z).of_le fun q => by cases q <;> simp
  have hA : (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
      (RoutedNetR (OTOutput Bool) PVWFullNetR) κ ∅).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  rw [eval_run_ucTypedPushSystem _ _ ∅ _ κ z hZ hA hfuel,
    eval_exec_pvwOT_honest_complete F d msgs b κ z, PMF.pure_map]

private theorem eval_exec_fot_pvwOTSim_abort (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (fot Bool).toProtocol (pvwOTSim F d) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ ∅).init).eval =
      ((pvwOTSim F d κ ∅).init).eval.map (fun sA => (sA, ({} : OTState Bool))) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fot, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  erw [hinit, PMF.bind_map]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun (sA : PVWSimState) hsA => ?_).trans (PMF.bind_const _ _)
  have hrec : sA.recDone = false := by
    simp only [pvwOTSim, pvwOTSimAt, Finset.notMem_empty, decide_not, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hsA
    obtain ⟨_, _, _, _, hs⟩ := by
      simpa only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] using hsA
    exact hs ▸ rfl
  change (Machine.closeEval ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ ∅).runFrom
      (abortPVWOTEnv msgs b κ z) (sA, ({} : OTState Bool)))).map Prod.fst = PMF.pure true
  uc_norm [abortPVWOTEnv, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, routeNet, IdealFunctionality.toProtocol, fot, pvwOTSim, pvwOTSimAt,
    protocolSpec, execSpec, partySpec, Finset.notMem_empty, h10, hrec, ↓reduceIte, ite_true,
    ite_false, Option.isNone_none, Option.isSome_some, Bool.false_or, Bool.or_false, Bool.true_and,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, OTState.status,
    (by decide : decide False = false), OTState.receiverOutput, sanitizePVWSimState,
    Equiv.prodAssoc_apply]
  dsimp only [StateT.run, protocolSpec, execSpec, partySpec]
  iterate 3
    uc_norm [abortPVWOTEnv, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, routeNet, IdealFunctionality.toProtocol, fot, pvwOTSim, pvwOTSimAt,
      protocolSpec, execSpec, partySpec, StateT.run, Finset.notMem_empty, h10, hrec, ↓reduceIte,
      ite_true, ite_false, Option.isNone_none, Option.isSome_some, Bool.false_or, Bool.or_false,
      Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, Equiv.prodAssoc_apply]
    erw [Equiv.prodAssoc_apply]
  erw [Equiv.prodAssoc_apply]
  simp only [ite_true, decide_true]

private abbrev PVWPushEnvSig := ucEnvSig 2 (OTInput Bool) (OTOutput Bool)
  (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

private abbrev PVWPushNodeSig := ucNodeSig 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR
  (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

private abbrev pvwPushW : Wiring PVWPushEnvSig PVWPushNodeSig :=
  pushWiring (Fin 2 × OTInput Bool) (Option (OTOutput Bool))
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)

private theorem ucPush_step_env {f : ℕ} (S : TypedSystem PVWPushEnvSig PVWPushNodeSig)
    {ts} (ho : ts.output = none) {d} (ht : ts.token = .env d) (hw : S.wiring = pvwPushW)
    {sE out sE'} (node) (h : S.env.handle d sE = pure (out, sE')) :
    TypedPush.runFrom S (f + 1) ts ⟨sE, node⟩ =
      TypedPush.runFrom S f (ts.stepEnv pvwPushW out) ⟨sE', node⟩ := by
  rw [runFrom_succ_env S f ho ht, h, pure_bind, hw]

private theorem ucPush_step_node {f : ℕ} (S : TypedSystem PVWPushEnvSig PVWPushNodeSig)
    {ts} (ho : ts.output = none) {i inp} (ht : ts.token = .node i inp) (hh : i ∉ ts.halted)
    (hw : S.wiring = pvwPushW) {sE out sI'} (node)
    (h : (S.comp i).handle inp (node i) = pure (out, sI')) :
    TypedPush.runFrom S (f + 1) ts ⟨sE, node⟩ =
      TypedPush.runFrom S f (ts.stepNode pvwPushW i out) ⟨sE, Function.update node i sI'⟩ := by
  rw [runFrom_succ_node S f ho ht hh, h, pure_bind, hw]
  dsimp only [SystemState.updateNode]

section AbortStepHelpers
variable (P : Protocol 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR)
  (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR))
  (Z : Environment 2 (OTInput Bool) (OTOutput Bool)
    (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (RoutedNetR (OTOutput Bool) PVWFullNetR)) (κ : ℕ)

private theorem ucPush_step_env_start {f : ℕ} {ts z q k node} (ho : ts.output = none)
    (ht : ts.token = .env (.start z)) (hz : Z κ z = ProbOracleComp.query q >>= k) :
    TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) (f + 1) ts ⟨none, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) f
        (ts.stepEnv pvwPushW (ucEnvAction (CompStep.wait q k)).1)
        ⟨(ucEnvAction (CompStep.wait q k)).2, node⟩ := by
  refine ucPush_step_env _ ho ht rfl node ?_
  dsimp only [ucTypedPushSystem, execSystem, ucEnvComp]
  rw [hz]
  erw [UC.advance_query, map_pure]

private theorem ucPush_step_env_party {f : ℕ} {ts o v cont q k node} (ho : ts.output = none)
    (ht : ts.token = .env (.deliver ⟨.partyReply, o⟩))
    (hk : cont o = ProbOracleComp.query q >>= k) :
    TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) (f + 1) ts ⟨some ⟨.inl v, cont⟩, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) f
        (ts.stepEnv pvwPushW (ucEnvAction (CompStep.wait q k)).1)
        ⟨(ucEnvAction (CompStep.wait q k)).2, node⟩ := by
  refine ucPush_step_env _ ho ht rfl node ?_
  dsimp only [ucTypedPushSystem, execSystem, ucEnvComp]
  rw [hk]
  erw [UC.advance_query, map_pure]

private theorem ucPush_step_env_adv {f : ℕ} {ts r v cont q k node} (ho : ts.output = none)
    (ht : ts.token = .env (.deliver ⟨.advReply, r⟩))
    (hk : cont r = ProbOracleComp.query q >>= k) :
    TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) (f + 1) ts ⟨some ⟨.inr v, cont⟩, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) f
        (ts.stepEnv pvwPushW (ucEnvAction (CompStep.wait q k)).1)
        ⟨(ucEnvAction (CompStep.wait q k)).2, node⟩ := by
  refine ucPush_step_env _ ho ht rfl node ?_
  dsimp only [ucTypedPushSystem, execSystem, ucEnvComp]
  rw [hk]
  erw [UC.advance_query, map_pure]

private theorem ucPush_step_proto_party_bind {f : ℕ} {ts i x sE node sP y}
    (hpre : ts.output = none ∧ ts.token = .node .proto ⟨.partyQuery, (i, x)⟩ ∧
      .proto ∉ ts.halted ∧ node .proto = sP)
    (hp : Machine.closeProgram (((corruptRouter ∅ (P κ ∅)).handle (.inl (i, x))).run sP) = y) :
    let S := ucTypedPushSystem P A ∅ Z κ
    TypedPush.runFrom S (f + 1) ts ⟨sE, node⟩ = y >>= fun p =>
      TypedPush.runFrom S f (ts.stepNode pvwPushW .proto (.emit .partyReply p.1))
        ⟨sE, Function.update node .proto p.2⟩ := by
  rcases hpre with ⟨ho, ht, hh, hn⟩
  dsimp only
  rw [runFrom_succ_node _ f ho ht hh]
  dsimp only [ucTypedPushSystem, execSystem, ucProtoComp, SystemState.updateNode]
  rw [hn, hp]
  simp only [bind_assoc, pure_bind]

private theorem ucPush_step_proto_party {f : ℕ} {ts i x sE node sP y1 y2}
    (hpre : ts.output = none ∧ ts.token = .node .proto ⟨.partyQuery, (i, x)⟩ ∧
      .proto ∉ ts.halted ∧ node .proto = sP)
    (hp : Machine.closeProgram (((corruptRouter ∅ (P κ ∅)).handle (.inl (i, x))).run sP) =
      pure (y1, y2)) :
    TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) (f + 1) ts ⟨sE, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) f
        (ts.stepNode pvwPushW .proto (.emit .partyReply y1)) ⟨sE, Function.update node .proto y2⟩ :=
  (ucPush_step_proto_party_bind P A Z κ hpre hp).trans (pure_bind _ _)

private theorem ucPush_step_proto_net {f : ℕ} {ts rq sE node sP y1 y2}
    (hpre : ts.output = none ∧ ts.token = .node .proto ⟨.netQuery, rq⟩ ∧
      .proto ∉ ts.halted ∧ node .proto = sP)
    (hp : Machine.closeProgram (((corruptRouter ∅ (P κ ∅)).handle (.inr rq)).run sP) =
      pure (y1, y2)) :
    TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) (f + 1) ts ⟨sE, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P A ∅ Z κ) f
        (ts.stepNode pvwPushW .proto (.emit .netReply y1))
        ⟨sE, Function.update node .proto y2⟩ := by
  rcases hpre with ⟨ho, ht, hh, hn⟩
  refine ucPush_step_node _ ho ht hh rfl node ?_
  dsimp only [ucTypedPushSystem, execSystem, ucProtoComp]
  rw [hn, hp, pure_bind]

private theorem ucPush_step_adv_query {f : ℕ} {ts q sE node}
    (hpre : ts.output = none ∧ ts.token = .node .adv ⟨.advQuery, q⟩ ∧
      .adv ∉ ts.halted ∧ node .adv = .idle ()) :
    TypedPush.runFrom (ucTypedPushSystem P (dummyAdversary 2 _ _) ∅ Z κ) (f + 1) ts ⟨sE, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P (dummyAdversary 2 _ _) ∅ Z κ) f
        (ts.stepNode pvwPushW .adv (.emit .netQuery q))
        ⟨sE, Function.update node .adv (.waiting fun a => pure (a, ()))⟩ := by
  rcases hpre with ⟨ho, ht, hh, hn⟩
  refine ucPush_step_node _ ho ht hh rfl node ?_
  dsimp only [ucTypedPushSystem, execSystem, ucAdvComp, dummyAdversary, Machine.id, UC.liftNet,
    StateT.run]
  rw [hn]
  dsimp only
  erw [UC.advance_query, map_pure]
  rfl

private theorem ucPush_step_adv_reply {f : ℕ} {ts rr sE node}
    (hpre : ts.output = none ∧ ts.token = .node .adv ⟨.netReply, rr⟩ ∧
      .adv ∉ ts.halted ∧ node .adv = .waiting fun a => pure (a, ())) :
    TypedPush.runFrom (ucTypedPushSystem P (dummyAdversary 2 _ _) ∅ Z κ) (f + 1) ts ⟨sE, node⟩ =
      TypedPush.runFrom (ucTypedPushSystem P (dummyAdversary 2 _ _) ∅ Z κ) f
        (ts.stepNode pvwPushW .adv (.emit .advReply rr))
        ⟨sE, Function.update node .adv (.idle ())⟩ := by
  rcases hpre with ⟨ho, ht, hh, hn⟩
  refine ucPush_step_node _ ho ht hh rfl node ?_
  dsimp only [ucTypedPushSystem, execSystem, ucAdvComp, dummyAdversary, Machine.id, UC.liftNet,
    StateT.run]
  rw [hn]
  dsimp only
  erw [UC.advance_pure, map_pure]
  rfl

end AbortStepHelpers

private theorem handle_pvwOT_abort_send (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (msgs : OTMessages Bool) (κ : ℕ) (crs : CRSTriple) :
    Machine.closeProgram (((corruptRouter ∅ (pvwOTProtocol F d κ ∅)).handle
      (.inl (0, .send msgs))).run (({}, crs) : PVWState × CRSTriple)) =
    pure (none, (({ senderMsgs := some msgs } : PVWState), crs)) := by
  uc_norm [corruptRouter, pvwOTProtocol, compose, routeCorrupt, Machine.comp, hybridWrap,
    hybridWrapWith, liftParty, pvwOTHybrid, pvwOTHybridAt, pvwStep, sanitizePVWState,
    StateT.run, Finset.notMem_empty]

private theorem handle_pvwOT_abort_choose (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (crs : CRSTriple) :
    Machine.closeProgram (((corruptRouter ∅ (pvwOTProtocol F d κ ∅)).handle
      (.inl (1, .choose b))).run ((({ senderMsgs := some msgs } : PVWState), crs))) =
    F.toPrimeOrderGroupFamily.sampleNonzeroExp κ (d κ) >>= fun r =>
      let pk := pvwChoosePK F.toPrimeOrderGroupFamily (d κ)
        (clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) crs) b (r % F.order (d κ))
      pure (none, (({ senderMsgs := some msgs, recvChoice := some ⟨b, r % F.order (d κ),
        pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) pk⟩ } : PVWState),
        crs)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [corruptRouter, pvwOTProtocol, compose, routeCorrupt, routeNet, Machine.comp, hybridWrap,
    hybridWrapWith, liftParty, pvwOTHybrid, pvwOTHybridAt, pvwStep, sanitizePVWState, fcrs,
    IdealFunctionality.toProtocol, Finset.notMem_empty, h10, ite_false]
  dsimp only [StateT.run]
  uc_norm [fcrs, IdealFunctionality.toProtocol, Finset.notMem_empty, h10, ProbOracleComp.query,
    decide_false, Bool.false_or, Bool.or_false, Option.map_none, Option.map_some, ite_false,
    Option.isSome_none, Bool.false_eq_true, ite_true, OracleComp.interpret_bind, queryParty,
    OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_sample, OracleComp.sumHandler_inr, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.closeProgram_map, Machine.closeProgram_sample,
    Equiv.prodAssoc_apply]
  erw [Machine.closeProgram_pure, pure_bind, ← OracleComp.substitute_eq_interpret,
    Machine.runFrom_sample, Machine.closeProgram_map, Machine.closeProgram_sample, Functor.map_map]
  simp only [Prod.map_apply, id_eq, sanitizePVWState, Option.map_none, Option.map_some, Nat.mod_mod,
    map_bind, map_pure]
  rfl

private theorem handle_pvwOT_abort_abort (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (msgs : OTMessages Bool) (rc : PVWRecvChoice) (κ : ℕ) (crs : CRSTriple) :
    let rcSan : PVWRecvChoice := ⟨rc.bit, rc.rand % F.order (d κ),
      pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) rc.pk⟩
    Machine.closeProgram (((corruptRouter ∅ (pvwOTProtocol F d κ ∅)).handle
      (.inr (.inr (.inl PVWNetQ.abort)))).run
        ((({ senderMsgs := some msgs, recvChoice := some rc } : PVWState), crs))) =
    pure (.inr (.inl .ack),
      (({ senderMsgs := some msgs, recvChoice := some rcSan,
          recvOut := some .aborted } : PVWState), crs)) := by
  uc_norm [corruptRouter, pvwOTProtocol, compose, routeCorrupt, routeNet, Machine.comp, hybridWrap,
    hybridWrapWith, liftParty, pvwOTHybrid, pvwOTHybridAt, pvwStep, sanitizePVWState,
    Finset.notMem_empty, Option.map_some, Equiv.prodAssoc_apply, ite_false]
  dsimp only [StateT.run]
  uc_norm [Option.map_some, Option.map_none, OracleComp.interpret_pure, Nat.mod_mod,
    pvwClampRecvMsg_idem]
  erw [Equiv.prodAssoc_apply]
  simp only [sanitizePVWState, Option.map_some, Option.map_none, Nat.mod_mod, pvwClampRecvMsg_idem]
  rfl

private theorem handle_pvwOT_abort_query (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (msgs : OTMessages Bool) (rc : PVWRecvChoice) (κ : ℕ) (crs : CRSTriple) :
    let rcSan : PVWRecvChoice := ⟨rc.bit, rc.rand % F.order (d κ),
      pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) rc.pk⟩
    Machine.closeProgram (((corruptRouter ∅ (pvwOTProtocol F d κ ∅)).handle
      (.inl (1, .query))).run
        (({ senderMsgs := some msgs, recvChoice := some rc, recvOut := some .aborted }, crs))) =
    pure (some .aborted,
      (({ senderMsgs := some msgs, recvChoice := some rcSan,
          recvOut := some .aborted } : PVWState), crs)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [corruptRouter, pvwOTProtocol, compose, routeCorrupt, Machine.comp, hybridWrap,
    hybridWrapWith, liftParty, pvwOTHybrid, pvwOTHybridAt, pvwStep, sanitizePVWState,
    Finset.notMem_empty, h10, Option.map_some, Option.map_none, Nat.mod_mod, pvwClampRecvMsg_idem,
    Equiv.prodAssoc_apply, ite_false, StateT.run, OracleComp.interpret_pure]

private noncomputable def abortTsEnd (msgs : OTMessages Bool) (b : Bool) (z : List Bool) :
    SchedulerState PVWPushEnvSig PVWPushNodeSig :=
  (SchedulerState.initial z)
    |>.stepEnv pvwPushW (.emit .partyQuery (0, .send msgs))
    |>.stepNode pvwPushW .proto (.emit .partyReply none)
    |>.stepEnv pvwPushW (.emit .partyQuery (1, .choose b))
    |>.stepNode pvwPushW .proto (.emit .partyReply none)
    |>.stepEnv pvwPushW (.emit .advQuery (.inr (.inl PVWNetQ.abort)))
    |>.stepNode pvwPushW .adv (.emit .netQuery (.inr (.inl PVWNetQ.abort)))
    |>.stepNode pvwPushW .proto (.emit .netReply (.inr (.inl .ack)))
    |>.stepNode pvwPushW .adv (.emit .advReply (.inr (.inl .ack)))
    |>.stepEnv pvwPushW (.emit .partyQuery (1, .query))
    |>.stepNode pvwPushW .proto (.emit .partyReply (some .aborted))

private noncomputable def abortRcSan (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (b : Bool) (κ : ℕ) (crs : CRSTriple) (r : ℕ) : PVWRecvChoice :=
  ⟨b, r % F.order (d κ), pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
    (pvwChoosePK F.toPrimeOrderGroupFamily (d κ)
      (clampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) crs) b (r % F.order (d κ)))⟩

private noncomputable def abortEndNode (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (crs : CRSTriple) (r : ℕ) :
    ∀ j, (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
      (abortPVWOTEnv msgs b) κ).comp j |>.State :=
  let sP₂ : PVWState × CRSTriple :=
    (({ senderMsgs := some msgs, recvChoice := some (abortRcSan F d b κ crs r) } : PVWState), crs)
  let stA : PVWState × CRSTriple :=
    (({ senderMsgs := some msgs, recvChoice := some (abortRcSan F d b κ crs r),
        recvOut := some .aborted } : PVWState), crs)
  let n₀ : ∀ j, (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
      (abortPVWOTEnv msgs b) κ).comp j |>.State :=
    fun j => PushRole.casesOn j (.idle (() : Unit)) (({} : PVWState), crs)
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update n₀ .proto (({ senderMsgs := some msgs } : PVWState), crs))
    .proto sP₂) .adv (.waiting fun a => pure (a, ()))) .proto stA) .adv (.idle ())) .proto stA

private theorem runFrom_pvwOTProtocol_abort_steps (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool)
    (crs : CRSTriple) :
    let S := ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
      (abortPVWOTEnv msgs b) κ
    ((fun x => x.1.output) <$> TypedPush.runFrom S 10 (SchedulerState.initial z)
        (SystemState.mk none (fun j => PushRole.casesOn j (.idle (() : Unit)) ({}, crs)))).eval =
      PMF.pure none ∧
    ((fun x => x.1.output) <$> TypedPush.runFrom S 11 (SchedulerState.initial z)
        (SystemState.mk none (fun j => PushRole.casesOn j (.idle (() : Unit)) ({}, crs)))).eval =
      PMF.pure (some true) := by
  let S := ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ
  have h4 (f : ℕ) : TypedPush.runFrom S (f + 10) (SchedulerState.initial z)
      (SystemState.mk none (fun j => PushRole.casesOn j (.idle (() : Unit)) ({}, crs))) =
    F.toPrimeOrderGroupFamily.sampleNonzeroExp κ (d κ) >>= fun r =>
      TypedPush.runFrom S f (abortTsEnd msgs b z) (SystemState.mk
        (some ⟨.inl (1, .query), fun out => pure (decide (out = some .aborted))⟩)
        (abortEndNode F d msgs b κ crs r)) := by
    rw [ucPush_step_env_start _ _ _ _ rfl rfl (by dsimp only [abortPVWOTEnv])]
    dsimp only [ucEnvAction]
    refine (ucPush_step_proto_party _ _ _ _ ?_ (handle_pvwOT_abort_send F d msgs κ crs)).trans ?_
    · exact ⟨rfl, rfl, by simp [SchedulerState.initial], rfl⟩
    rw [ucPush_step_env_party _ _ _ _ rfl rfl rfl]
    dsimp only [ucEnvAction]
    refine (ucPush_step_proto_party_bind _ _ _ _ ?_
      (handle_pvwOT_abort_choose F d msgs b κ crs)).trans ?_
    · exact ⟨rfl, rfl, by simp [SchedulerState.initial], rfl⟩
    erw [bind_assoc]
    refine bind_congr (m := ProbComp) fun r => ?_
    erw [pure_bind]
    rw [ucPush_step_env_party _ _ _ _ rfl rfl rfl]
    dsimp only [ucEnvAction]
    refine (ucPush_step_adv_query _ _ _ (q := .inr (.inl PVWNetQ.abort)) ?_).trans ?_
    · refine ⟨rfl, rfl, by simp [SchedulerState.initial], ?_⟩
      dsimp only [Function.update]
      split_ifs <;> first | exact False.elim ‹_› | rfl
    refine (ucPush_step_proto_net _ _ _ _ ?_
      (handle_pvwOT_abort_abort F d msgs (abortRcSan F d b κ crs r) κ crs)).trans ?_
    · refine ⟨rfl, rfl, by simp [SchedulerState.initial], ?_⟩
      erw [Function.update_of_ne (by decide), Function.update_self]
      rfl
    refine (ucPush_step_adv_reply _ _ _ (rr := .inr (.inl .ack)) ?_).trans ?_
    · exact ⟨rfl, rfl, by simp [SchedulerState.initial],
        by erw [Function.update_of_ne (by decide), Function.update_self]⟩
    rw [ucPush_step_env_adv _ _ _ _ rfl rfl rfl]
    dsimp only [ucEnvAction]
    refine (ucPush_step_proto_party _ _ _ _ ?_
      (handle_pvwOT_abort_query F d msgs (abortRcSan F d b κ crs r) κ crs)).trans ?_
    · refine ⟨rfl, rfl, by simp [SchedulerState.initial], ?_⟩
      erw [Function.update_of_ne (by decide), Function.update_self]
      simp only [abortRcSan, Nat.mod_mod, pvwClampRecvMsg_idem]
      rfl
    simp only [Nat.mod_mod, pvwClampRecvMsg_idem, abortTsEnd, abortEndNode, abortRcSan]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h4 0, map_bind, ProbComp.eval_bind]
    simp only [TypedPush.runFrom_zero, map_pure, ProbComp.eval_pure, PMF.bind_const, abortTsEnd,
      SchedulerState.stepNode, SchedulerState.stepEnv, SchedulerState.initial]
  · rw [h4 1, map_bind, ProbComp.eval_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (some true))
      fun r _ => ?_).trans (PMF.bind_const _ _)
    rw [runFrom_succ_env S 0 rfl rfl]
    dsimp only [S, ucTypedPushSystem, execSystem, ucEnvComp]
    rw [UC.advance_pure, map_pure, pure_bind]
    simp only [ucEnvAction, TypedPush.runFrom_zero, map_pure, ProbComp.eval_pure, decide_true,
      SchedulerState.stepEnv]

private theorem pmf_eq_pure_of_apply_eq_one {α : Type*} {p : PMF α} {a : α} (h : p a = 1) :
    p = PMF.pure a := by
  have hs := (PMF.apply_eq_one_iff p a).mp h
  ext x
  by_cases hx : x = a
  · subst hx
    simp [h]
  · have hzero : p x = 0 := by
      by_contra hx0
      have hmem : x ∈ p.support := hx0
      rw [hs] at hmem
      exact hx (Set.mem_singleton_iff.mp hmem)
    simp [hx, hzero]

/-- **Sharp scheduler-fuel threshold and timeout separation on `abortPVWOTEnv` (`C = ∅`):**
`abortPVWOTEnv` (`bZ = 4`) has exact threshold `10 < 11 ≤ ucPullBridgeFuel 4 1 = 17` for
`pvwOTProtocol F d` with `dummyAdversary`: any `fuel ≤ 10` times out (`eval = PMF.pure none`,
`Game.advantage = 1` vs sufficiently fueled `fot Bool` + `pvwOTSim F d`), while any `11 ≤ fuel`
decides `true` (`eval = PMF.pure (some true)`, `Game.advantage = 0`). -/
theorem eval_run_ucTypedPushSystem_pvwOT_abort_threshold (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (∀ fuel, fuel ≤ 10 →
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
        (abortPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure none) ∧
    (∀ fuel, 11 ≤ fuel →
      (TypedPush.run (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
        (abortPVWOTEnv msgs b) κ) z fuel).eval = PMF.pure (some true)) ∧
    (∀ fuel fuel₂, fuel ≤ 10 → ucPullBridgeFuel 4 4 ≤ fuel₂ →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
          (abortPVWOTEnv msgs b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol (pvwOTSim F d) ∅
          (abortPVWOTEnv msgs b) κ) z fuel₂).eval = 1) ∧
    (∀ fuel fuel₂, 11 ≤ fuel → ucPullBridgeFuel 4 4 ≤ fuel₂ →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅
          (abortPVWOTEnv msgs b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol (pvwOTSim F d) ∅
          (abortPVWOTEnv msgs b) κ) z fuel₂).eval = 0) := by
  let S := ucTypedPushSystem (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ
  have hinit : (initSystem S).eval = (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.map fun crs =>
      SystemState.mk none (fun j => PushRole.casesOn j (UCAdvState.idle ()) ({}, crs)) := by
    rw [eval_init_ucTypedPushSystem]
    have hPinit : ((pvwOTProtocol F d κ ∅).init).eval =
        (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.map
          (fun crs => (({}, crs) : PVWState × CRSTriple)) := by
      simp only [pvwOTProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith, pvwOTHybrid,
        pvwOTHybridAt, fcrs, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      rfl
    change ((PMF.pure ()).bind fun sA => _) = _
    erw [PMF.pure_bind, hPinit, PMF.map_comp]
    rfl
  have hr : ∀ k v, (∀ crs : CRSTriple, ((fun x => x.1.output) <$> TypedPush.runFrom S k
      (SchedulerState.initial z) (SystemState.mk none (fun j =>
        PushRole.casesOn j (.idle (() : Unit)) ({}, crs)))).eval = PMF.pure v) →
      (TypedPush.run S z k).eval = PMF.pure v := fun k v hc => by
    rw [TypedPush.eval_run, hinit, PMF.bind_map]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure v) fun crs _ => by
      dsimp only [Function.comp_def]
      erw [← ProbComp.eval_map]
      exact hc crs).trans (PMF.bind_const _ _)
  have h10 := hr 10 none fun crs => (runFrom_pvwOTProtocol_abort_steps F d msgs b κ z crs).1
  have h11 := hr 11 (some true) fun crs => (runFrom_pvwOTProtocol_abort_steps F d msgs b κ z crs).2
  have hle10 : ∀ fuel, fuel ≤ 10 → (TypedPush.run S z fuel).eval = PMF.pure none := fun fuel hf =>
    pmf_eq_pure_of_apply_eq_one (le_antisymm (PMF.coe_le_one _ _)
      (by simpa [h10] using eval_run_none_antitone S z hf))
  have hge11 : ∀ fuel, 11 ≤ fuel → (TypedPush.run S z fuel).eval = PMF.pure (some true) :=
    fun fuel hf => pmf_eq_pure_of_apply_eq_one (le_antisymm (PMF.coe_le_one _ _)
      (by simpa [h11] using eval_run_some_mono S z hf true))
  have hideal : ∀ fuel₂, ucPullBridgeFuel 4 4 ≤ fuel₂ →
      (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol (pvwOTSim F d) ∅
        (abortPVWOTEnv msgs b) κ) z fuel₂).eval = PMF.pure true := fun fuel₂ hf₂ => by
    have hZ : ProbOracleComp.IsQueryBounded (abortPVWOTEnv msgs b κ z) 4 :=
      (isQueryBounded_abortPVWOTEnv msgs b κ z).of_le fun q => by cases q <;> simp
    rw [eval_exec_ucTypedPushSystem _ _ ∅ _ κ z hZ (isExtQueryBounded_pvwOTSim F d κ ∅) hf₂,
      eval_exec_fot_pvwOTSim_abort F d msgs b κ z]
  refine ⟨hle10, hge11, fun fuel fuel₂ hf hf₂ => ?_, fun fuel fuel₂ hf hf₂ => ?_⟩
  · have hfalse : (TypedPush.exec S z fuel).eval = PMF.pure false := by
      rw [TypedPush.eval_exec, hle10 fuel hf, PMF.pure_map]
      rfl
    rw [hfalse, hideal fuel₂ hf₂, Game.advantage_comm, Game.advantage_pure_false,
      Game.succProbability]
    simp
  · have htrue : (TypedPush.exec S z fuel).eval = PMF.pure true := by
      rw [TypedPush.eval_exec, hge11 fuel hf, PMF.pure_map]
      rfl
    rw [htrue, hideal fuel₂ hf₂, Game.advantage_self]

end CompletenessAndSharpness

section Examples

private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private example :
    (∀ C : Finset (Fin 2),
      (pvwOTProtocol schnorrDecodableGroups (fun _ => d23) 1 C).IsBounded 20 ∧
      (pvwOTSim schnorrDecodableGroups (fun _ => d23) 1 C).IsExtQueryBounded 4 ∧
      (pvwOTSim schnorrDecodableGroups (fun _ => d23) 1 C).IsBounded 34) ∧
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
      (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv ⟨false, true⟩ true) 1) []
      (ucPullBridgeFuel 7 1)).eval = PMF.pure (some true) ∧
    Game.IndistinguishableWithin
      (ucTypedPushGame (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
        (dummyAdversary 2 _ _) (fun _ _ => ucPullBridgeFuel 4 1))
      (ucTypedPushGame (fot Bool).toProtocol
        (compSim (pvwOTSim schnorrDecodableGroups (fun _ => d23)) (dummyAdversary 2 _ _))
        (fun _ _ => ucPullBridgeFuel 4 4))
      (fun κ (_ : Unit) test => test.corrupted = {0} ∧
        ProbOracleComp.IsQueryBounded (test.env κ test.aux) 4)
      (fun κ _ => (11 : ℝ≥0)⁻¹ + (6 : ℝ≥0) / 2 ^ κ) := by
  have hL : (encNat (schnorrDecodableGroups.order d23)).length = 4 := by decide
  refine ⟨fun C => ?_, eval_run_ucTypedPushSystem_pvwOT_honest_complete _ _ ⟨false, true⟩ true 1 []
      le_rfl,
    ucTypedPush_pvwOT_corruptSender_indistinguishableWithin _ _ _ {0} (by decide)
      (fun _ _ _ h => h.1)
      fun _ _ _ h => ⟨4, 1, h.2, Machine.isExtQueryBounded_id _, le_rfl, le_rfl⟩⟩
  · have hp := isBounded_pvwOTProtocol schnorrDecodableGroups (fun _ => d23) 1 C
    have hs := isBounded_pvwOTSim schnorrDecodableGroups (fun _ => d23) 1 C
    rw [hL] at hp hs
    exact ⟨hp, isExtQueryBounded_pvwOTSim _ _ 1 C, hs⟩

private example :
    (TypedPush.run (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
      (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1) [] 10).eval = PMF.pure none ∧
    Game.advantage
      (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
        (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1) [] 10).eval
      (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol
        (pvwOTSim schnorrDecodableGroups (fun _ => d23)) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1)
        [] (ucPullBridgeFuel 4 4)).eval = 1 ∧
    Game.advantage
      (TypedPush.exec (ucTypedPushSystem (pvwOTProtocol schnorrDecodableGroups (fun _ => d23))
        (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1) []
        (ucPullBridgeFuel 4 1)).eval
      (TypedPush.exec (ucTypedPushSystem (fot Bool).toProtocol
        (pvwOTSim schnorrDecodableGroups (fun _ => d23)) ∅ (abortPVWOTEnv ⟨false, true⟩ true) 1)
        [] (ucPullBridgeFuel 4 4)).eval = 0 := by
  obtain ⟨hle10, _, hadv1, hadv0⟩ := eval_run_ucTypedPushSystem_pvwOT_abort_threshold
    schnorrDecodableGroups (fun _ => d23) ⟨false, true⟩ true 1 []
  exact ⟨hle10 10 le_rfl, hadv1 10 (ucPullBridgeFuel 4 4) le_rfl le_rfl,
    hadv0 (ucPullBridgeFuel 4 1) (ucPullBridgeFuel 4 4) (by simp [ucPullBridgeFuel]) le_rfl⟩

end Examples

end Cslib.Crypto.Protocols.UC
