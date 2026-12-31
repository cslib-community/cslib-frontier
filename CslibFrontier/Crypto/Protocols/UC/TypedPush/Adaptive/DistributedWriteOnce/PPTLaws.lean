/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.RouterPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Closed `IsPPT encBool` Output Laws for Write-Once Distributed Protocols in `UC.TypedPush`

Original library results (no cited theorem) establishing request-cost transport across
`UC.absorbAdaptiveAdversary` and `UC.adaptiveHybridSim`, together with closed uniform strict-PPT
Boolean output laws (`IsPPT encBool`) for `adaptiveTypedPushSystem` on standalone
`P.toWriteOnceAdaptive mem` and composed `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem)`
runs (covering both `.erasing` and `.nonErasing` modes).

## Model and scope

* **Output laws only, not scheduler runtime:** `IsPPT encBool` certifies the Boolean output
  distribution of `TypedPush.exec (adaptiveTypedPushSystem ..)` at sufficient `ucPullBridgeFuel`,
  not a running-time bound on the `TypedPush` scheduler.
* **Wrapper-only pull-bridge embedding:** Applies strictly to embedded pull-model wrappers in
  `adaptiveTypedPushSystem` (not arbitrary native `PushComponent` adversaries or `EnvComponent`
  environments, and not Canetti's ITM UC model ([Canetti2020])). External-query budgets (`bZ`,
  `tA`, `tD`) are explicit hypotheses.

## Main results

* `adaptiveHasPolyRequestCost_absorbAdaptiveAdversary`,
  `adversaryRequestCostBounded_adaptiveHybridSim`: request-cost transport across
  `UC.absorbAdaptiveAdversary` and `UC.adaptiveHybridSim`.
* `isPPT_adaptiveTypedPush_toWriteOnce`: closed `IsPPT encBool` output law for
  `P.toWriteOnceAdaptive mem` in `adaptiveTypedPushSystem` (both `PartyMemory` modes).
* `isPPT_adaptiveTypedPush_compose_toWriteOnce`: closed `IsPPT encBool` output law for
  `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π` in `adaptiveTypedPushSystem` (both
  `PartyMemory` modes).
* `isPPT_adaptiveTypedPush_compose_toWriteOnce_sim`: closed `IsPPT encBool` output law for the
  simulated composed `adaptiveTypedPushSystem` under `S_D.CorruptSync` (both `PartyMemory` modes,
  no steadiness required on `A`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3 and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UC.Computational
open scoped NNReal

/-! ### 1. Request-cost transport helpers -/

section RequestCost

variable {n : ℕ} {I O N B J K XQ XR FQ FR Vρ V₁ V₂ Q R : Type}
  {party : UC.WordPort (Fin n × I) (Option O)} {raw : UC.WordPort N B}
  {sub : UC.WordPort (Fin n × J) (Option K)} {nq₁ : UC.WordPort XQ XR} {nq₂ : UC.WordPort FQ FR}
  {eVρ : Vρ ↪ List Bool} {eV₁ : V₁ ↪ List Bool} {eV₂ : V₂ ↪ List Bool}

private theorem isCostBounded_link_rc {ιI ιE α : Type} {I' : ιI → Type} {E : ιE → Type}
    (iI : UC.WordInterface I') (iE : UC.WordInterface E) (M : UC.Machine I' E)
    {prog : ProbOracleComp E α} {B K : ℕ}
    (hprog : OracleComp.IsCostBounded iE.requestCost prog B)
    (hstep : ∀ q s, (iE.request q).length ≤ B →
      OracleComp.IsCostBounded iI.requestCost ((M.handle q).run s) K) :
    OracleComp.IsCostBounded iI.requestCost (M.link prog) (B * K) := by
  have hrun : ∀ {k : ℕ} {p : ProbOracleComp E α},
      OracleComp.IsCostBounded iE.requestCost p k → k ≤ B → ∀ s : M.State,
      OracleComp.IsCostBounded iI.requestCost (M.runFrom p s) (k * K) := by
    intro k p hp
    induction hp with
    | pure _ _ => exact fun _ _ => .pure _ _
    | liftBind op cont m _ ih =>
      intro hm s
      rcases op with u | q
      · have heq : M.runFrom (.liftBind (.inl u) cont) s =
            ProbOracleComp.sample (ProbComp.unifFin u) >>= fun r => M.runFrom (cont r) s := by
          change M.runFrom (ProbOracleComp.sample (ProbComp.unifFin u) >>= cont) s = _
          rw [UC.Machine.runFrom_bind, UC.Machine.runFrom_sample, bind_map_left]
        exact heq.symm ▸ ((ProbOracleComp.isCostBounded_sample (spec := I')
          (fun t => (iI.request t).length + 1) _).bind fun r => ih r hm s).mono (Nat.zero_add _).le
      · have hm' : m + ((iE.request q).length + 1) ≤ B := hm
        have heq : M.runFrom (.liftBind (.inr q) cont) s =
            (M.handle q).run s >>= fun y => M.runFrom (cont y.1) y.2 := by
          change M.runFrom (ProbOracleComp.query q >>= cont) s = _
          rw [UC.Machine.runFrom_bind, UC.Machine.runFrom_query]
        refine heq.symm ▸ ((hstep q s (by omega)).bind fun y => ih y.1 (by omega) y.2).mono ?_
        exact (by ring : K + m * K = (m + 1) * K).le.trans
          (Nat.mul_le_mul_right K (Nat.add_le_add_left (Nat.succ_pos _) m))
  exact ((ProbOracleComp.isCostBounded_sample (spec := I') (fun t => (iI.request t).length + 1)
    M.init).bind fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (hrun hprog le_rfl s)).mono (Nat.zero_add _).le

private theorem le_poly_succ_rc (c d κ L : ℕ) : L + 1 ≤ (c + 1) * (κ + L + 1) ^ (d + 1) :=
  (show L + 1 ≤ κ + L + 1 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero d) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))

private theorem poly_scale_le_rc {c d a k x : ℕ} (h : a ≤ k * x) (hx : 1 ≤ x) :
    c * a ^ d ≤ (c * k ^ d + 1) * x ^ (d + 1) :=
  (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)).trans <| by
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hx (Nat.le_succ d))

/-- Absorbing an `AdversaryRequestCostBounded` adaptive adversary preserves
`AdaptiveHasPolyRequestCost`. -/
theorem adaptiveHasPolyRequestCost_absorbAdaptiveAdversary {NQ NR View : Type}
    {aNet : UC.WordPort (UC.AdaptiveNetQ n I NQ) (UC.AdaptiveNetR O NR View)}
    {control : UC.WordPort Q R}
    {A : UC.AdaptiveAdversary n I O NQ NR View Q R} {Z : UC.AdaptiveEnvironment n I O Q R}
    (hZ : AdaptiveHasPolyRequestCost party control Z)
    (hA : UC.AdversaryRequestCostBounded (n := 0) aNet control (fun κ _ => A.machine κ)) :
    AdaptiveHasPolyRequestCost party aNet (UC.absorbAdaptiveAdversary A Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  obtain ⟨_, hb, hsends⟩ := hA
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let k₀ := (encFinite (Finset (Fin 0)) ∅).length
  let C := c * (2 * k₀ + 6) ^ d + 1
  have _ := ComputableInPolyTime.unary_pow (d + 1)
  refine ⟨fun x => B x * (C * (x.1 + B x + 1) ^ (d + 1)), by realize_ppt, fun κ z =>
    isCostBounded_link_rc _ _ (UC.liftAdaptiveAdversary (A.machine κ)) (hZB κ z) fun q s hq => ?_⟩
  refine (?_ : OracleComp.IsCostBounded _ _ (C * (κ +
      ((UC.WordInterface.adaptiveExec party control).request q).length + 1) ^ (d + 1))).mono
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) (d + 1)))
  rcases q with pq | qc
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
      (cost := (UC.WordInterface.adaptiveExec party aNet).requestCost) (Sum.inr (.inl pq)))).mono
      (le_poly_succ_rc _ d κ _)
  · have h1 := hsends ⟨κ, 0, ∅⟩ (control.query qc) s
    rw [control.queryDecoder.decode_enc] at h1
    refine (UC.isCostBounded_liftRightProgram (UC.WordInterface.adaptiveParty party)
      (UC.WordInterface.net aNet) h1).mono
      ((hcd (⟨κ, 0, ∅⟩, control.query qc)).trans (poly_scale_le_rc ?_ (Nat.succ_pos _)))
    have hp : (UC.encPPTParam 0 ⟨κ, 0, ∅⟩).length = 2 * κ + 2 + k₀ := by
      change (encProd encUnary (encProd encUnary (encFinite _)) (κ, 0, ∅)).length = _
      enc_len [k₀]
    change (encProd (UC.encPPTParam 0) encBits (⟨κ, 0, ∅⟩, control.query qc)).length + 1 ≤
      (2 * k₀ + 6) * (κ + (control.query qc).length + 1)
    rw [length_encProd, hp, encBits_apply]
    nlinarith

private theorem isCostBounded_liftSimSubNet_rc {α : Type} (dVρ : Decoder eVρ) (dV₂ : Decoder eV₂)
    (C : Finset (Fin n))
    {prog : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n J FQ) (UC.AdaptiveNetR K FR V₂)) α}
    {M : ℕ}
    (h : OracleComp.IsCostBounded (UC.WordInterface.net (sub.adaptiveNet nq₂ dV₂)).requestCost
      prog M) :
    OracleComp.IsCostBounded
      (UC.WordInterface.net (UC.adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂)).requestCost
      (UC.liftSimSubNet (Out := O) (NetR := B) (Viewρ := Vρ) C prog) (M * 3) := by
  let aSub := sub.adaptiveNet nq₂ dV₂
  refine (h.mul_of_le (cost' := Sum.elim (fun _ => 0) fun q => (aSub.query q).length + 4)
    ?_).interpret ?_
  · rintro (_ | q)
    · exact Nat.zero_le _
    · have : 1 ≤ (aSub.query q).length := by rcases q with ⟨_, _⟩ | _ | _ <;> exact Nat.succ_pos _
      exact show (aSub.query q).length + 4 ≤ ((aSub.query q).length + 1) * 3 by omega
  · rintro (_ | (⟨_, _⟩ | _ | _))
    · exact .query _
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono le_rfl
    · dsimp only [OracleComp.sumHandler]
      split_ifs
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (Nat.le_add_right _ 3)
      · exact .pure _ _
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (Nat.le_add_right _ 1)

/-- `UC.adaptiveHybridSim` preserves `AdversaryRequestCostBounded`. -/
theorem adversaryRequestCostBounded_adaptiveHybridSim (mode : UC.CorruptionMode)
    (C₀ : ℕ → Finset (Fin n)) (dVρ : Decoder eVρ) (dV₁ : Decoder eV₁) (dV₂ : Decoder eV₂)
    {S_D : UC.AdaptiveAdversary n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ) (UC.AdaptiveNetR K XR V₁)}
    (hS : UC.AdversaryRequestCostBounded (n := 0) (sub.adaptiveNet nq₂ dV₂)
      (sub.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ)) :
    UC.AdversaryRequestCostBounded (n := 0) (UC.adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂)
      (UC.adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁)
      (fun κ _ => (UC.adaptiveHybridSim mode C₀ S_D).machine κ) := by
  let aSub₁ := sub.adaptiveNet nq₁ dV₁
  let aOut₁ := UC.adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁
  obtain ⟨b, hb, hsends⟩ := hS
  obtain ⟨c, d, hcd⟩ := hb.exists_le
  let qL (w : List Bool) := (aOut₁.query (aOut₁.queryDecoder.decode w)).length
  have h1 := aOut₁.queryDecoder.computableInPolyTime.polyBounded_length.comp
    (ComputableInPolyTime.snd (UC.encPPTParam 0) encBits).polyBounded_length
  have h2 := (ComputableInPolyTime.fst (UC.encPPTParam 0) encBits).polyBounded_length
  have hsubB (p) (sq : UC.AdaptiveNetQ n J XQ) (w) (hle : (aSub₁.query sq).length ≤ qL w) :
      b p (aSub₁.query sq) ≤ c * (2 * (UC.encPPTParam 0 p).length + 1 + qL w + 1) ^ d :=
    (hcd (p, aSub₁.query sq)).trans <| by
      simp only [length_encProd, encBits_apply]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  refine ⟨fun p w => c * (2 * (UC.encPPTParam 0 p).length + 1 + qL w + 1) ^ d * 3 + (qL w + 1),
    by growth_poly [h1, h2], fun p w s => ?_⟩
  have hqL {u} (hd : aOut₁.queryDecoder.decode w = u) : qL w = (aOut₁.query u).length := by
    simp only [qL, hd]
  cases hd : aOut₁.queryDecoder.decode w with
  | party _ _ =>
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono
      ((Nat.add_le_add_right (hqL hd).ge 1).trans (Nat.le_add_left _ _))
  | net u =>
    rcases u with _ | rq
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono
        ((Nat.add_le_add_right (hqL hd).ge 1).trans (Nat.le_add_left _ _))
    · have hs := hsends p (aSub₁.query (UC.routedToAdaptiveNetQ rq)) s.1
      rw [aSub₁.queryDecoder.decode_enc] at hs
      have hl : (aSub₁.query (UC.routedToAdaptiveNetQ rq)).length ≤ qL w := by
        rw [hqL hd]
        exact match rq with | .inl (_, _) => Nat.le_add_right _ 3 | .inr _ => Nat.le_add_right _ 2
      exact ((isCostBounded_liftSimSubNet_rc dVρ dV₂ s.2 hs).bind fun _ => .pure _ 0).mono
        ((Nat.add_zero _).le.trans
          ((Nat.mul_le_mul_right 3 (hsubB p _ w hl)).trans (Nat.le_add_right _ _)))
  | corrupt i =>
    rcases s with ⟨sS, C⟩
    dsimp only [UC.adaptiveHybridSim]
    rw [UC.adaptiveHybridSimMachine_handle_corrupt]
    split_ifs
    · exact .pure _ _
    · have hs := hsends p (aSub₁.query (.corrupt i)) sS
      rw [aSub₁.queryDecoder.decode_enc] at hs
      exact ((isCostBounded_liftSimSubNet_rc dVρ dV₂ _ hs).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
        (Nat.add_le_add (Nat.mul_le_mul_right 3 (hsubB p _ w (hqL hd).ge))
          ((Nat.add_zero _).le.trans (Nat.add_le_add_right (hqL hd).ge 1)))

end RequestCost

/-! ### 2. Closed `IsPPT encBool` output laws for `adaptiveTypedPushSystem` -/

section WriteOncePPTLaws

/-- Closed `IsPPT encBool` output law for `P.toWriteOnceAdaptive mem` in `adaptiveTypedPushSystem`
(both `.erasing` and `.nonErasing` modes), under `AdaptiveHasPolyRequestCost` and
`AdversaryRequestCostBounded` (output law only, not a scheduler runtime bound). -/
theorem isPPT_adaptiveTypedPush_toWriteOnce
    {n : ℕ} [NeZero n] {I O NQ NR Q R : Type} (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {P : UC.DistributedProtocol n I O NQ NR}
    {io : UC.WordPort I O} {net : UC.WordPort NQ NR} {ctrl : UC.WordPort Q R}
    {eP : P.PartyState ↪ List Bool} (dP : Decoder eP)
    (hP : P.IsWriteOncePPT io net dP)
    {A : UC.AdaptiveAdversary n I O NQ NR (UC.DistributedWriteOnceView I O P.PartyState) Q R}
    (hA : A.IsPPT (io.party.adaptiveNet net
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP)) ctrl)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hArc : UC.AdversaryRequestCostBounded (n := 0) (io.party.adaptiveNet net
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP)) ctrl
      (fun κ _ => A.machine κ))
    {Z : UC.AdaptiveEnvironment n I O Q R} (hZ : Z.IsPPT io.party ctrl)
    (hZrc : AdaptiveHasPolyRequestCost io.party ctrl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode (P.toWriteOnceAdaptive mem) A Z κ) z (fuel κ z)) := by
  let dV := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hcapA := adaptiveAdversaryCap_of_requestCost hA hZrc
  have hZA := hZ.absorbAdaptiveAdversary_of_reachable hA hcapA
  have hZArc := adaptiveHasPolyRequestCost_absorbAdaptiveAdversary hZrc hArc
  have hRun := isPPT_run_adaptiveRouter_of_erasingRouter_requestCost mode hAinit dV
    (UC.WordPort.computable_partyIndex io) (hP.toWriteOnceAdaptive mem) hZA hZArc
  exact hRun.congr fun κ z => by
    rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z (hbZ κ z) (htA κ) (hfuel κ z),
      UC.adaptiveExec_eq_adaptiveExec_dummy, UC.adaptiveExec_dummyAdversary]

/-- Closed `IsPPT encBool` output law for the real composed `adaptiveTypedPushSystem` run of
`UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π` (both `.erasing` and `.nonErasing` modes),
under `AdaptiveHasPolyRequestCost` and `AdversaryRequestCostBounded` (output law only). -/
theorem isPPT_adaptiveTypedPush_compose_toWriteOnce
    {n : ℕ} [NeZero n] {I O N B J K XQ XR V₁ Q R : Type}
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {ρ : UC.DistributedHybridProtocol n I O N B J K}
    {π : UC.AdaptiveProtocol n J K XQ XR V₁}
    {io : UC.WordPort I O} {raw : UC.WordPort N B} {subIo : UC.WordPort J K}
    {nq₁ : UC.WordPort XQ XR} {ctrl : UC.WordPort Q R}
    {eP : ρ.PartyState ↪ List Bool} {dP : Decoder eP} {eV₁ : V₁ ↪ List Bool} {dV₁ : Decoder eV₁}
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hπ : π.IsErasingRouterPPT subIo.party nq₁ eV₁)
    {A : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁) Q R}
    (hA : A.IsPPT (UC.adaptiveOuterNetPort io.party raw subIo.party nq₁
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hArc : UC.AdversaryRequestCostBounded (n := 0) (UC.adaptiveOuterNetPort io.party raw
      subIo.party nq₁ (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁)
      ctrl (fun κ _ => A.machine κ))
    {Z : UC.AdaptiveEnvironment n I O Q R}
    (hZ : Z.IsPPT io.party ctrl) (hZrc : AdaptiveHasPolyRequestCost io.party ctrl Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) π) A Z κ) z (fuel κ z)) := by
  let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hcapA := adaptiveAdversaryCap_of_requestCost hA hZrc
  have hZA := hZ.absorbAdaptiveAdversary_of_reachable hA hcapA
  have hZArc := adaptiveHasPolyRequestCost_absorbAdaptiveAdversary hZrc hArc
  have hcapρ := adaptiveParentCap_of_requestCost mode hAinit dVρ dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hZArc
  have hIn := hZA.absorbAdaptiveHybrid_of_erasingRouter mode hAinit dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hcapρ
  have hInrc := hZArc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub
  have hRun := isPPT_run_adaptiveRouter_of_erasingRouter_requestCost mode hAinit dV₁
    (UC.WordPort.computable_partyIndex subIo) hπ hIn hInrc
  exact hRun.congr fun κ z => by
    rw [eval_exec_adaptiveTypedPushSystem mode _ A Z κ z (hbZ κ z) (htA κ) (hfuel κ z),
      UC.adaptiveExec_eq_adaptiveExec_dummy,
      UC.adaptiveExec_compose_dummy mode A.initial _ π
        (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hπ.1),
      UC.adaptiveExec_dummyAdversary]

/-- Closed `IsPPT encBool` output law for the simulated ideal composed `adaptiveTypedPushSystem`
run of `UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ` against
`UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A` under `S_D.CorruptSync` (both
`.erasing` and `.nonErasing` modes, no `A.IsSteady` required; output law only). -/
theorem isPPT_adaptiveTypedPush_compose_toWriteOnce_sim
    {n : ℕ} [NeZero n] {I O N B J K XQ XR FQ FR V₁ V₂ Q R : Type}
    (mode : UC.CorruptionMode) (mem : UC.PartyMemory)
    {ρ : UC.DistributedHybridProtocol n I O N B J K}
    {φ : UC.AdaptiveProtocol n J K FQ FR V₂}
    {io : UC.WordPort I O} {raw : UC.WordPort N B} {subIo : UC.WordPort J K}
    {nq₁ : UC.WordPort XQ XR} {nq₂ : UC.WordPort FQ FR} {ctrl : UC.WordPort Q R}
    {eP : ρ.PartyState ↪ List Bool} {dP : Decoder eP}
    {eV₁ : V₁ ↪ List Bool} {dV₁ : Decoder eV₁} {eV₂ : V₂ ↪ List Bool} {dV₂ : Decoder eV₂}
    (hρ : ρ.IsWriteOncePPT io raw subIo dP) (hsub : ρ.SubRequestCostBounded io subIo)
    (hφ : φ.IsErasingRouterPPT subIo.party nq₂ eV₂)
    {S_D : UC.AdaptiveAdversary n J K FQ FR V₂ (UC.AdaptiveNetQ n J XQ) (UC.AdaptiveNetR K XR V₁)}
    (hS : S_D.IsPPT (subIo.party.adaptiveNet nq₂ dV₂) (subIo.party.adaptiveNet nq₁ dV₁))
    (hSrc : UC.AdversaryRequestCostBounded (n := 0) (subIo.party.adaptiveNet nq₂ dV₂)
      (subIo.party.adaptiveNet nq₁ dV₁) (fun κ _ => S_D.machine κ))
    {A : UC.AdaptiveAdversary n I O (N ⊕ UC.RoutedNetQ n J XQ) (B ⊕ UC.RoutedNetR K XR)
      (UC.AdaptiveHybridView (UC.DistributedWriteOnceView I O ρ.PartyState) V₁) Q R}
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hA : A.IsPPT (UC.adaptiveOuterNetPort io.party raw subIo.party nq₁
      (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁) ctrl)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hArc : UC.AdversaryRequestCostBounded (n := 0) (UC.adaptiveOuterNetPort io.party raw
      subIo.party nq₁ (UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) dV₁)
      ctrl (fun κ _ => A.machine κ))
    {Z : UC.AdaptiveEnvironment n I O Q R}
    (hZ : Z.IsPPT io.party ctrl) (hZrc : AdaptiveHasPolyRequestCost io.party ctrl Z)
    {bZ : ℕ → List Bool → ℕ} {tD tA : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htD : ∀ κ, (S_D.machine κ).IsExtQueryBounded (tD κ))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) ((tD κ + 1) * tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem mode
        (UC.composeAdaptive (ρ.toWriteOnceAdaptiveHybrid mem) φ)
        (UC.compAdaptiveSim (UC.adaptiveHybridSim mode A.initial S_D) A) Z κ) z (fuel κ z)) := by
  let dVρ := UC.distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP
  have hcapA := adaptiveAdversaryCap_of_requestCost hA hZrc
  have hZA := hZ.absorbAdaptiveAdversary_of_reachable hA hcapA
  have hZArc := adaptiveHasPolyRequestCost_absorbAdaptiveAdversary hZrc hArc
  have hcapρ := adaptiveParentCap_of_requestCost mode hAinit dVρ dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hZArc
  have hIn := hZA.absorbAdaptiveHybrid_of_erasingRouter mode hAinit dV₁
    (UC.WordPort.computable_partyIndex io) (hρ.toWriteOnceAdaptiveHybrid mem) hcapρ
  have hInrc := hZArc.absorbAdaptiveHybrid_toWriteOnce mode A.initial mem hsub
  have hcapS := adaptiveAdversaryCap_of_requestCost hS hInrc
  have hInS := hIn.absorbAdaptiveAdversary_of_reachable hS hcapS
  have hInSrc := adaptiveHasPolyRequestCost_absorbAdaptiveAdversary hInrc hSrc
  have hRun := isPPT_run_adaptiveRouter_of_erasingRouter_requestCost mode
    (hSync.1.symm ▸ hAinit) dV₂ (UC.WordPort.computable_partyIndex subIo) hφ hInS hInSrc
  exact hRun.congr fun κ z => by
    rw [eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z (hbZ κ z)
        (isExtQueryBounded_compAdaptiveHybridSim mode (htD κ) (htA κ)) (hfuel κ z),
      UC.adaptiveExec_compAdaptiveSim,
      UC.eval_adaptiveExec_compose_sim_of_corruptSync mode A.initial _ φ
        (ρ.toWriteOnceAdaptiveHybrid_viewStableOnCorrupt mem) (.of_erasing hφ.1) S_D hSync,
      UC.adaptiveExec_eq_adaptiveExec_dummy, UC.adaptiveExec_dummyAdversary]

end WriteOncePPTLaws

end Cslib.Crypto.Protocols.UC.TypedPush
