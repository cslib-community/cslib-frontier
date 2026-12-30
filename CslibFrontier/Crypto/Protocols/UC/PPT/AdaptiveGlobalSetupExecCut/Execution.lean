/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Core
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Certificates
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Internal
import CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared
import CslibFrontier.Tactic.RealizePPT

/-!
# Composed-simulator closure, untruncated execution PPT, and empty-setup bridges

Original library infrastructure (no cited theorem) proving strict-PPT and
`Machine.IsReachableReplyBounded` closure for `adaptiveGHybridSim` (via the privately imported raw
bitstring tunnel of `CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Internal`),
adversary and environment-absorption closure, the closed untruncated `IsPPT` execution law for
`adaptiveGExec` under reachable `Computational.ReplyCapOn` cuts, and empty-setup strict-PPT bridges
for `Ambient.emptySetup`, `AdaptiveAdversary.toGlobal`, `AdaptiveEnvironment.toGlobal`, and
`AdaptiveGlobalProtocol.close`.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsPPT.adaptiveGHybridSim`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsReachableReplyBounded.adaptiveGHybridSim`.
* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.isPPT_dummy`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.isSteady_dummy`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.isReachableReplyBounded_dummy`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsPPT.adaptiveGLift`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsReachableReplyBounded.adaptiveGLift`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsSteady.isPPT_adaptiveGCompSim`.
* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalEnvironment.IsPPT.adaptiveGAbsorb_of_reachable`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalEnvironment.IsPPT.adaptiveGAbsorbHybrid_of_reachable`,
  `Cslib.Crypto.Protocols.UC.isPPT_adaptiveGExec_of_reachable`.
* `Cslib.Crypto.Protocols.UC.isPPT_emptySetup`,
  `Cslib.Crypto.Protocols.UC.adaptiveAdversary_toGlobal_isPPT_empty_iff`,
  `Cslib.Crypto.Protocols.UC.adaptiveEnvironment_toGlobal_isPPT_empty_iff`,
  `Cslib.Crypto.Protocols.UC.adaptiveGlobalProtocol_close_empty_isPPT_iff`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM AdaptiveGlobalSetupPPTInternal

/-! ### 1. Composed simulator `adaptiveGHybridSim` closure -/

section HybridSimClosure

private theorem mapReachable {ιJ ιK ιE : Type} {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type}
    {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
    {τ : (q : ιJ) → ProbOracleComp K (J q)} (s : ImportSim iJ iK τ)
    {M : ℕ → Finset (Fin 0) → Machine J E} (hM : Machine.IsReachableReplyBounded M iJ iE) :
    Machine.IsReachableReplyBounded (fun κ C => mapImport τ (M κ C)) iK iE :=
  let ⟨b, inv, hb, hinit, hstep⟩ := hM
  let sh (p : PPTParam 0) : PPTParam 0 := ⟨p.secParam, s.shift p.replyBound, p.corrupted⟩
  ⟨fun p => b (sh p), fun p => inv (sh p), hb.comp s.shiftParam_poly.polyBounded_length,
    fun p => hinit (sh p), fun p q st hst x hx =>
      hstep (sh p) q st hst x (s.support_subset le_rfl _ hx)⟩

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ View₁ View₂ ιG : Type}
  {GSpec : ιG → Type} {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
  {encViewρ : Viewρ ↪ List Bool} {encView₁ : View₁ ↪ List Bool} {dView₁ : Decoder encView₁}
  {encView₂ : View₂ ↪ List Bool} {dView₂ : Decoder encView₂} {iG : WordInterface GSpec}

private noncomputable def simToRawMap (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq₂ : WordPort NQ₂ NR₂) (dView₂ : Decoder encView₂) (iG : WordInterface GSpec) :
    WordInterface.PortMap ((WordInterface.net (WordPort.adaptiveNet subParty nq₂ dView₂)).sum iG)
      (WordInterface.net (WordPort.adaptiveNet subParty (nq₂.sum (rawPort iG)) dView₂)) where
  queryMap
    | .inl (.party j x) => .party j x | .inl (.corrupt j) => .corrupt j
    | .inl (.net q) => .net (.inl q) | .inr g => .net (.inr (some (iG.channel g), iG.request g))
  replyBack
    | .inl _, .party o => .party o | .inl _, .corrupt c => .corrupt c
    | .inl _, .net (.inl r) => .net r | .inl _, .net (.inr _) => .party none
    | .inr g, .net (.inr v) => iG.decodeReply g v | .inr g, _ => iG.decodeReply g []
  channelMap _ := ()
  wordMap := Sum.elim (fun _ w => liftNetWord w)
    (fun c w => true :: true :: true :: (rawPort iG).query (some c, w))
  replyMap := Sum.elim
    (fun _ u => if u.headD false && u.tail.headD false then
      if u.tail.tail.headD false then false :: subParty.reply none
      else true :: true :: u.tail.tail.tail else u)
    (fun _ u => if u.headD false && u.tail.headD false && u.tail.tail.headD false then
      u.tail.tail.tail else [])
  channelMap_channel _ := rfl
  wordMap_request | .inl (.party _ _) | .inl (.corrupt _) | .inl (.net _) | .inr _ => rfl
  decodeReply_replyMap q u := by
    have hnone := (WordPort.adaptiveNet subParty nq₂ dView₂).replyDecoder.decode_enc (.party none)
    rcases q with (_ | _ | _) | _ <;>
      rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> first | rfl | exact hnone
  wordMap_poly := by
    have : ComputableInPolyTime (fun c : iG.Channel => (some c : Option iG.Channel))
        (encFinite iG.Channel) (encFinite (Option iG.Channel)) := .of_finite _
    refine WordInterface.computable_sum_channel_word ?_ ?_
    · realize_ppt [liftNetWord]
    · change ComputableInPolyTime (fun x : iG.Channel × List Bool =>
        true :: true :: true :: (delimit (encFinite (Option iG.Channel) (some x.1)) ++ x.2)) _ _
      realize_ppt
  replyMap_poly := by refine WordInterface.computable_sum_channel_word ?_ ?_ <;> realize_ppt

private theorem simToRawMap_reply_le (c : Unit ⊕ iG.Channel) (u : List Bool) :
    ((simToRawMap subParty nq₂ dView₂ iG).replyMap c u).length ≤
      u.length + ((subParty.reply none).length + 2) := by
  rcases c with ⟨⟩ | _ <;> dsimp only [simToRawMap, Sum.elim] <;>
    simp only [apply_ite List.length, List.length_cons, List.length_tail, List.length_nil] <;>
    split_ifs <;> omega

private def embOuterR :
    AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂) →
      AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut (NR₂ ⊕ List Bool))
        (AdaptiveHybridView Viewρ View₂)
  | .party o => .party o | .corrupt c => .corrupt c | .net (.inl r) => .net (.inl r)
  | .net (.inr (.inl o)) => .net (.inr (.inl o))
  | .net (.inr (.inr r)) => .net (.inr (.inr (.inl r)))

private def outerFromRawQ (iG : WordInterface GSpec)
    (q : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn (NQ₂ ⊕ (Option iG.Channel × List Bool)))) :
    ProbOracleComp (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) ⊕ₒ
      GSpec) (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut (NR₂ ⊕ List Bool))
        (AdaptiveHybridView Viewρ View₂)) :=
  let sp := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
    (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) ⊕ₒ GSpec
  match q with
  | .party i x => embOuterR <$> ProbOracleComp.query (spec := sp) (.inl (.party i x))
  | .corrupt i => embOuterR <$> ProbOracleComp.query (spec := sp) (.inl (.corrupt i))
  | .net (.inl q) => embOuterR <$> ProbOracleComp.query (spec := sp) (.inl (.net (.inl q)))
  | .net (.inr (.inl p)) =>
      embOuterR <$> ProbOracleComp.query (spec := sp) (.inl (.net (.inr (.inl p))))
  | .net (.inr (.inr (.inl q))) =>
      embOuterR <$> ProbOracleComp.query (spec := sp) (.inl (.net (.inr (.inr q))))
  | .net (.inr (.inr (.inr p))) =>
      (fun v => .net (.inr (.inr (.inr v)))) <$> Machine.liftRightProgram _ (rawQuery iG p)

private theorem outerFromRaw_sim_raw (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (dViewρ : Decoder encViewρ) {b B : ℕ}
    (hbd : ∀ c w (u : List Bool), (iG.reply (iG.decodeQuery c w)
      (iG.decodeReply (iG.decodeQuery c w) (u.take b))).length + 5 ≤ B)
    (h5 : 5 ≤ B) (p : Option iG.Channel × List Bool) :
    let iK := (WordInterface.net
      (adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂)).sum iG
    (adaptiveOuterNetPort party raw subParty (nq₂.sum (rawPort iG)) dViewρ
        dView₂).replyDecoder.decode <$> (List.take B <$>
          (([true, true, true, true, true] ++ ·) <$>
            rawReplyHdl iG iK Sum.inr b ((rawPort iG).query p))) =
      ProbOracleComp.lowerWith iK b ((fun v => .net (.inr (.inr (.inr v)))) <$>
        Machine.liftRightProgram _ (rawQuery iG p)) := by
  intro iK
  rw [take_rawReplyHdl_eq iG iK Sum.inr [true, true, true, true, true] hbd h5 p,
    Functor.map_map, ProbOracleComp.lowerWith_map]
  dsimp only [rawReplyHdl]
  rw [(rawPort iG).queryDecoder.decode_enc]
  rcases p with ⟨_ | c, w⟩
  · rfl
  · dsimp only [rawQuery]
    rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, ProbOracleComp.lowerWith_map]
    rfl

private noncomputable def outerFromRawSim (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (dViewρ : Decoder encViewρ) :
    ImportSim (WordInterface.net (adaptiveOuterNetPort party raw subParty (nq₂.sum (rawPort iG))
        dViewρ dView₂))
      ((WordInterface.net (adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂)).sum iG)
      (outerFromRawQ iG) :=
  let hbd := exists_polytime_replyNorm_bound iG
  let iK := (WordInterface.net (adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂)).sum iG
  let h4 (w : List Bool) :=
    w.headD false && w.tail.headD false && w.tail.tail.headD false && w.tail.tail.tail.headD false
  let strip5 (w : List Bool) :=
    if h4 w then true :: true :: true :: true :: w.tail.tail.tail.tail.tail else w
  let ins5 (u : List Bool) :=
    if h4 u then true :: true :: true :: true :: false :: u.tail.tail.tail.tail else u
  { shift := fun b => b + hbd.choose b + 5
    shift_poly := by
      have := hbd.choose_spec.1
      realize_ppt
    hdl := fun b req =>
      if h4 req.2 && req.2.tail.tail.tail.tail.headD false then
        (fun v => true :: true :: true :: true :: true :: v) <$>
          rawReplyHdl iG iK Sum.inr b req.2.tail.tail.tail.tail.tail
      else ins5 <$> (List.take b <$> ProbOracleComp.query
        (spec := fun _ : iK.Channel × List Bool => List Bool) (.inl (), strip5 req.2))
    hdl_ppt := IsOraclePPTOn.cond (by realize_ppt [encStatelessHandlerCall, h4])
      ((isOraclePPTOn_rawReplyHdl iG iK Sum.inr (lim := fun x : ℕ × (Unit × List Bool) => x.1)
        (req := fun x => (Prod.snd x.2).tail.tail.tail.tail.tail) (.fst _ _)
        (by realize_ppt)).map (f := fun v => true :: true :: true :: true :: true :: v)
        (by realize_ppt))
      ((IsOraclePPTOn.query_take (Operation := iK.Channel) (.inl ())
        (by realize_ppt [strip5, h4]) (.fst _ _)).map (by realize_ppt [ins5, h4]))
    sim_query := fun b B hB q => by
      have hins (u : List Bool) : (ins5 (u.take b)).length ≤ B := by
        have := List.length_take_le b u
        simp only [ins5, apply_ite List.length, List.length_cons, List.length_tail]
        split_ifs <;> omega
      have hdec (u : List Bool) :
          (adaptiveOuterNetPort party raw subParty (nq₂.sum (rawPort iG)) dViewρ
              dView₂).replyDecoder.decode (ins5 u) =
            embOuterR ((adaptiveOuterNetPort party raw subParty nq₂ dViewρ
              dView₂).replyDecoder.decode u) := by
        rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;> rfl
      rcases q with ⟨_, _⟩ | _ | (_ | ⟨_, _⟩ | (_ | p))
      case net.inr.inr.inr =>
        rw [WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query]
        exact outerFromRaw_sim_raw party raw dViewρ (fun c w u =>
          (Nat.add_le_add_right (hbd.choose_spec.2 b c w u) 5).trans
            (show hbd.choose b + 5 ≤ B by omega)) (show 5 ≤ B by omega) p
      all_goals
        simp only [WordInterface.lowerQuery, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, outerFromRawQ, ProbOracleComp.lowerWith, Functor.map_map]
        change (fun u => _) <$> ProbOracleComp.query
          (spec := fun _ : iK.Channel × List Bool => List Bool) (Sum.inl (), _) = _
        exact congrArg (· <$> _) (funext fun u => by
          rw [List.take_of_length_le (hins u)]
          exact hdec _) }

private noncomputable def simToRaw (S : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    (dView₂ : Decoder encView₂) (iG : WordInterface GSpec) :
    AdaptiveAdversary n SubIn SubOut (NQ₂ ⊕ (Option iG.Channel × List Bool)) (NR₂ ⊕ List Bool)
      View₂ (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) where
  initial := S.initial
  machine κ :=
    let m := simToRawMap subParty nq₂ dView₂ iG
    mapImport (fun q => m.replyBack q <$> ProbOracleComp.query (m.queryMap q)) (S.machine κ)

private theorem mapImport_adaptiveHybridSim_eq (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec) (κ : ℕ) :
    mapImport (outerFromRawQ (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) iG)
      ((UC.adaptiveHybridSim mode C₀ (simToRaw S subParty nq₂ dView₂ iG)).machine κ) =
      (UC.adaptiveGHybridSim mode C₀ S).machine κ := by
  let m := simToRawMap subParty nq₂ dView₂ iG
  have hlift {α : Type} (C : Finset (Fin n)) (p : ProbOracleComp _ α) :
      ProbOracleComp.simulate (outerFromRawQ (In := In) (Out := Out) (NetQ := NetQ)
          (NetR := NetR) (Viewρ := Viewρ) iG)
        (liftSimSubNet C (ProbOracleComp.simulate
          (fun q => m.replyBack q <$> ProbOracleComp.query (m.queryMap q)) p)) =
      liftGSimSubNet C p :=
    simulate_liftSimSubNet_eq_liftGSimSubNet _ _ C (fun q => by
      rcases q with (⟨j, x⟩ | j | qN) | g <;>
        simp only [m, simToRawMap, map_eq_pure_bind, liftSimSubNet_bind, liftSimSubNet_pure,
          liftSimSubNet_query_party, liftSimSubNet_query_corrupt, liftSimSubNet_query_net,
          liftGSimSubNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, outerFromRawQ, bind_assoc, pure_bind]
      · exact bind_congr fun r => by rcases r with _ | _ | (_ | _ | _) <;> rfl
      · by_cases hj : j ∈ C <;> simp only [hj, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
          outerFromRawQ]
        exact bind_congr fun r => by rcases r with _ | (_ | _) | (_ | _ | _) <;> rfl
      · exact bind_congr fun r => by rcases r with _ | _ | (_ | _ | _) <;> rfl
      · have hc := congrArg (Machine.liftRightProgram (netSpec
          (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂))))
          (rawQuery_cancel iG g)
        rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query, map_eq_pure_bind] at hc
        exact hc) p
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun ⟨sS, C⟩ => ?_)
  rcases q with ⟨_, _⟩ | i | (_ | qR)
  case corrupt =>
    let sS' : ((simToRaw S subParty nq₂ dView₂ iG).machine κ).State := sS
    let sim (t : ProbOracleComp
        (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn (NQ₂ ⊕ (Option iG.Channel ×
          List Bool)))) (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut (NR₂ ⊕ List Bool))
          (AdaptiveHybridView Viewρ View₂)))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) ×
          (((simToRaw S subParty nq₂ dView₂ iG).machine κ).State × Finset (Fin n)))) :=
      ProbOracleComp.simulate (outerFromRawQ iG) t
    refine (congrArg sim (adaptiveHybridSimMachine_handle_corrupt mode (C₀ κ)
      ((simToRaw S subParty nq₂ dView₂ iG).machine κ) i (sS', C))).trans ?_
    dsimp only [UC.adaptiveGHybridSim, StateT.run]
    by_cases hst : mode = .static ∧ i ∉ C
    · exact (congrArg sim (ite_eq_left hst)).trans (ite_eq_left hst).symm
    · refine (congrArg sim (ite_eq_right hst)).trans (Eq.trans ?_ (ite_eq_right hst).symm)
      dsimp only [sim]
      rw [ProbOracleComp.simulate_bind]
      refine (congrArg (· >>= _) (hlift (insert i C) _)).trans (bind_congr fun ⟨_, _⟩ => ?_)
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      dsimp only [outerFromRawQ]
      rw [bind_map_left]
      exact bind_congr fun oR => by rcases oR with _ | (_ | _) | (_ | _ | _) <;> rfl
  case net.inr =>
    simp only [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
    exact congrArg (· >>= _) (hlift C _)
  all_goals
    simp only [UC.adaptiveHybridSim, adaptiveHybridSimMachine, StateT.run, StateT.lift,
      bind_pure_comp, Functor.map_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      outerFromRawQ]
    exact congrArg (· <$> _) (funext fun r => by rcases r with _ | _ | (_ | _ | _) <;> rfl)

/-- `adaptiveGHybridSim` preserves `AdaptiveGlobalAdversary.IsPPT`. -/
theorem AdaptiveGlobalAdversary.IsPPT.adaptiveGHybridSim (mode : CorruptionMode)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (dViewρ : Decoder encViewρ)
    {S : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec}
    (hS : S.IsPPT (WordPort.adaptiveNet subParty nq₂ dView₂)
      (WordPort.adaptiveNet subParty nq₁ dView₁) iG) :
    (UC.adaptiveGHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S).IsPPT (adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂)
      (adaptiveOuterNetPort party raw subParty nq₁ dViewρ dView₁) iG := by
  obtain ⟨cS⟩ := hS
  have hS' : (simToRaw S subParty nq₂ dView₂ iG).IsPPT
      (WordPort.adaptiveNet subParty (nq₂.sum (rawPort iG)) dView₂)
      (WordPort.adaptiveNet subParty nq₁ dView₁) :=
    ⟨(ImportSim.ofPortMap (simToRawMap subParty nq₂ dView₂ iG)
      ((subParty.reply none).length + 2) simToRawMap_reply_le).mapCert cS⟩
  obtain ⟨cH⟩ := hS'.adaptiveHybridSim mode hC₀ party raw dViewρ
  have hOut : Machine.IsPPTFamily (n := 0) (fun κ _ => mapImport (outerFromRawQ iG)
      ((UC.adaptiveHybridSim mode C₀ (simToRaw S subParty nq₂ dView₂ iG)).machine κ)) _ _ :=
    ⟨(outerFromRawSim (subParty := subParty) (nq₂ := nq₂) (dView₂ := dView₂) (iG := iG)
      party raw dViewρ).mapCert cH⟩
  simpa only [AdaptiveGlobalAdversary.IsPPT, GlobalAdversary.IsPPT,
    mapImport_adaptiveHybridSim_eq] using hOut

/-- `adaptiveGHybridSim` preserves `AdaptiveGlobalAdversary.IsReachableReplyBounded`. -/
theorem AdaptiveGlobalAdversary.IsReachableReplyBounded.adaptiveGHybridSim
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (dViewρ : Decoder encViewρ)
    {S : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec}
    (hS : S.IsReachableReplyBounded (WordPort.adaptiveNet subParty nq₂ dView₂)
      (WordPort.adaptiveNet subParty nq₁ dView₁) iG) :
    (UC.adaptiveGHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S).IsReachableReplyBounded (adaptiveOuterNetPort party raw subParty nq₂ dViewρ dView₂)
      (adaptiveOuterNetPort party raw subParty nq₁ dViewρ dView₁) iG := by
  have hS' : (simToRaw S subParty nq₂ dView₂ iG).IsReachableReplyBounded
      (WordPort.adaptiveNet subParty (nq₂.sum (rawPort iG)) dView₂)
      (WordPort.adaptiveNet subParty nq₁ dView₁) :=
    mapReachable (ImportSim.ofPortMap (simToRawMap subParty nq₂ dView₂ iG)
      ((subParty.reply none).length + 2) simToRawMap_reply_le) hS
  simpa only [mapImport_adaptiveHybridSim_eq] using
    mapReachable (outerFromRawSim (subParty := subParty) (nq₂ := nq₂) (dView₂ := dView₂) (iG := iG)
      party raw dViewρ) (hS'.adaptiveHybridSim mode C₀ party raw dViewρ)

end HybridSimClosure

/-! ### 2. Adversary closure, absorption, and untruncated execution PPT -/

section Closure

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View Viewρ AdvQ AdvR : Type}
  {NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ ιG : Type} {GSpec : ιG → Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
  {rnet : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)}
  {adv : WordPort AdvQ AdvR} {encView : View ↪ List Bool} {dView : Decoder encView}
  {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
  {encView₁ : View₁ ↪ List Bool} {dView₁ : Decoder encView₁} {iG : WordInterface GSpec}

/-- `adaptiveGDummyAdversary` is strict PPT. -/
theorem AdaptiveGlobalAdversary.isPPT_dummy (C₀ : ℕ → Finset (Fin n))
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (iG : WordInterface GSpec) : (adaptiveGDummyAdversary C₀ NetQ NetR GSpec).IsPPT net net iG :=
  GlobalAdversary.isPPT_gDummyAdversary 0 net iG

/-- `adaptiveGDummyAdversary` is steady. -/
theorem AdaptiveGlobalAdversary.isSteady_dummy (C₀ : ℕ → Finset (Fin n))
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (iG : WordInterface GSpec) : (adaptiveGDummyAdversary C₀ NetQ NetR GSpec).IsSteady net net iG :=
  globalSteadyAdversary_dummy 0 net iG

/-- `adaptiveGDummyAdversary` is reachably reply-bounded. -/
theorem AdaptiveGlobalAdversary.isReachableReplyBounded_dummy (C₀ : ℕ → Finset (Fin n))
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (iG : WordInterface GSpec) :
    (adaptiveGDummyAdversary C₀ NetQ NetR GSpec).IsReachableReplyBounded net net iG :=
  (Machine.isReplyBounded_gDummyAdversary 0 net iG).isReachableReplyBounded

/-- `adaptiveGLift` preserves `Machine.IsPPTFamily`. -/
theorem AdaptiveGlobalAdversary.IsPPT.adaptiveGLift
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec}
    (party : WordPort (Fin n × In) (Option Out)) (hA : A.IsPPT rnet adv iG) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => UC.adaptiveGLift A κ)
      (WordInterface.adaptiveGExec party rnet iG) (WordInterface.adaptiveGExec party adv iG) :=
  hA.passRight.liftRight (iL := WordInterface.adaptiveParty party)

/-- `adaptiveGLift` preserves `Machine.IsReachableReplyBounded`. -/
theorem AdaptiveGlobalAdversary.IsReachableReplyBounded.adaptiveGLift
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec}
    (party : WordPort (Fin n × In) (Option Out)) (hA : A.IsReachableReplyBounded rnet adv iG) :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => UC.adaptiveGLift A κ)
      (WordInterface.adaptiveGExec party rnet iG) (WordInterface.adaptiveGExec party adv iG) :=
  hA.passRight.liftRight (WordInterface.adaptiveParty party)

/-- `adaptiveGCompSim` preserves strict PPT for a steady `A` and strict-PPT `S_D`. -/
theorem AdaptiveGlobalAdversary.IsSteady.isPPT_adaptiveGCompSim
    {A : AdaptiveGlobalAdversary n In Out NQ₁ NR₁ View₁ AdvQ AdvR GSpec}
    {S_D : AdaptiveGlobalAdversary n In Out NQ₂ NR₂ View₂
      (AdaptiveNetQ n In NQ₁) (AdaptiveNetR Out NR₁ View₁) GSpec}
    {net₁ : WordPort (AdaptiveNetQ n In NQ₁) (AdaptiveNetR Out NR₁ View₁)}
    {net₂ : WordPort (AdaptiveNetQ n In NQ₂) (AdaptiveNetR Out NR₂ View₂)}
    (hA : A.IsSteady net₁ adv iG) (hS : S_D.IsPPT net₂ net₁ iG) :
    (adaptiveGCompSim S_D A).IsPPT net₂ adv iG :=
  GlobalSteadyAdversary.isPPT_gCompSim hA hS

/-- Absorbing a strict-PPT adversary preserves `AdaptiveGlobalEnvironment.IsPPT` under a cap. -/
theorem AdaptiveGlobalEnvironment.IsPPT.adaptiveGAbsorb_of_reachable
    {Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec}
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec}
    (hZ : Z.IsPPT party adv iG) (hA : A.IsPPT rnet adv iG)
    (hcap : Computational.ReplyCapOn (n := 0) (fun κ _ => UC.adaptiveGLift A κ)
      (WordInterface.adaptiveGExec party rnet iG) (WordInterface.adaptiveGExec party adv iG) ∅ Z) :
    (adaptiveGAbsorb A Z).IsPPT party rnet iG :=
  let ⟨cap, hcapP, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ (hA.adaptiveGLift party) ∅ cap hcapP hreach

/-- Absorbing a strict-PPT `AdaptiveGlobalHybridProtocol` preserves
`AdaptiveGlobalEnvironment.IsPPT` under a reachable reply cap. -/
theorem AdaptiveGlobalEnvironment.IsPPT.adaptiveGAbsorbHybrid_of_reachable (mode : CorruptionMode)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
    {Z : AdaptiveGlobalEnvironment n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)) GSpec}
    (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (adaptiveOuterNetPort party net subParty nq dViewρ dView₁) iG)
    (hρ : ρ.IsPPT party net subParty dViewρ iG)
    (hcap : Computational.ReplyCapOn (n := 0)
      (fun κ _ => UC.absorbAdaptiveGMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveGExec subParty (WordPort.adaptiveNet subParty nq dView₁) iG)
      (WordInterface.adaptiveGExec party
        (adaptiveOuterNetPort party net subParty nq dViewρ dView₁) iG) ∅ Z) :
    (adaptiveGAbsorbHybrid mode C₀ ρ Z).IsPPT subParty
      (WordPort.adaptiveNet subParty nq dView₁) iG :=
  let ⟨cap, hcapP, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    (hρ.absorbAdaptiveGMachine mode hC₀ dView₁ hparty) ∅ cap hcapP hreach

/-- Untruncated `adaptiveGExec mode G P A Z` is strict PPT in `(1^κ, z)` when `A.initial` is
polynomial time and the adversary, open-router, and setup links carry `ReplyCapOn` cuts. -/
theorem isPPT_adaptiveGExec_of_reachable (mode : CorruptionMode)
    {G : GlobalSetup GSpec} {P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec}
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec}
    {Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec}
    (hC₀ : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hG : G.IsPPT iG) (hP : P.IsPPT party net dView iG)
    (hA : A.IsPPT (WordPort.adaptiveNet party net dView) adv iG) (hZ : Z.IsPPT party adv iG)
    (capA : Computational.ReplyCapOn (n := 0) (fun κ _ => UC.adaptiveGLift A κ)
      (WordInterface.adaptiveGExec party (WordPort.adaptiveNet party net dView) iG)
      (WordInterface.adaptiveGExec party adv iG) ∅ Z)
    (capP : Computational.ReplyCapOn (n := 0)
      (fun κ _ => UC.adaptiveGOpenRouter mode P κ (A.initial κ)) iG
      (WordInterface.adaptiveGExec party (WordPort.adaptiveNet party net dView) iG) ∅
      (adaptiveGAbsorb A Z))
    (capG : Computational.ReplyCapOn (n := 0) (fun κ _ => G κ) WordInterface.empty iG ∅
      (fun κ z => (UC.adaptiveGOpenRouter mode P κ (A.initial κ)).link (adaptiveGAbsorb A Z κ z))) :
    IsPPT encBool (fun κ z => adaptiveGExec mode G P A Z κ z) := by
  obtain ⟨capPFn, hcapPPoly, hreachP⟩ := capP
  have hZ₂ := Machine.isOraclePPTOn_lowerWith_link_of_reachable
    (hZ.adaptiveGAbsorb_of_reachable hA capA) (hP.adaptiveGOpenRouter mode hC₀ hparty) ∅
    capPFn hcapPPoly hreachP
  exact (Machine.isPPT_run_of_reachable hZ₂ hG ∅ capG).congr fun κ z => by
    rw [adaptiveGExec_eq_run_openRouter]

end Closure

/-! ### 3. Empty-setup strict-PPT bridges -/

section EmptySetup

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- `Ambient.emptySetup` is strict PPT over `WordInterface.empty`. -/
theorem isPPT_emptySetup : Ambient.emptySetup.IsPPT WordInterface.empty :=
  Machine.isPPTFamily_id WordInterface.empty

private def dropEmptyMap {ι : Type} {E : ι → Type} (iE : WordInterface E) :
    WordInterface.PortMap (iE.sum WordInterface.empty) iE :=
  ⟨fun | .inl q => q | .inr e => e.elim, fun | .inl _, r => r | .inr e, _ => e.elim,
    fun | .inl c => c | .inr e => e.elim, fun _ w => w, fun _ w => w,
    fun | .inl _ => rfl | .inr e => e.elim, fun | .inl _ => rfl | .inr e => e.elim,
    fun | .inl _, _ => rfl | .inr e, _ => e.elim, .snd _ _, .snd _ _⟩

/-- Over `WordInterface.empty`, `A.toGlobal OracleSpec.empty` is strict PPT iff `A` is. -/
theorem adaptiveAdversary_toGlobal_isPPT_empty_iff
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (net : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (adv : WordPort AdvQ AdvR) :
    (A.toGlobal OracleSpec.empty).IsPPT net adv WordInterface.empty ↔ A.IsPPT net adv := by
  let iN := WordInterface.net net
  let mk {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type} {iJ : WordInterface J}
      {iK : WordInterface K} {M : ℕ → Finset (Fin 0) → Machine J (netSpec AdvQ AdvR)}
      (c : PPTCertificate M iJ (WordInterface.net adv)) (m : WordInterface.PortMap iJ iK)
      (hr : ∀ ch w, m.replyMap ch w = w) :=
    CertifiedStep.adapt (chOut := Unit) c m id .id' (fun _ => rfl) (fun _ => rfl)
      (fun p ch w => by simpa only [hr, id_eq] using List.length_take_le p.replyBound w)
      () id .id' (fun _ _ => le_rfl)
  constructor
  · rintro ⟨c⟩
    have hs := (mk c (dropEmptyMap iN) fun _ _ => rfl).congr
      (step' := fun p _ w st => wordHandle (fun κ _ => A.machine κ) iN (WordInterface.net adv)
        c.codec p ((), w) st) fun p _ w st => by
      dsimp only [wordHandle, WordInterface.PortMap.adapt, AdaptiveAdversary.toGlobal,
        Ambient.extend, StateT.run, id_eq]
      rw [ProbOracleComp.simulate_simulate]
      simp only [Ambient.extra, ProbOracleComp.simulate_query, dropEmptyMap, id_map',
        ProbOracleComp.simulate_query_self]
      rfl
    exact ⟨{ c with handle := hs.ppt, preserve := fun p req => hs.preserve p req.1 req.2 }⟩
  · rintro ⟨c⟩
    have hs := (mk c (WordInterface.PortMap.inl iN WordInterface.empty) fun _ _ => rfl).congr
      (step' := fun p _ w st => wordHandle (fun κ _ => (A.toGlobal OracleSpec.empty).machine κ)
        (iN.sum WordInterface.empty) (WordInterface.net adv) c.codec p ((), w) st)
      fun p _ w st => by
        dsimp only [wordHandle, WordInterface.PortMap.adapt, AdaptiveAdversary.toGlobal,
          Ambient.extend, Ambient.extra, WordInterface.PortMap.inl, StateT.run, id_eq]
        simp only [id_map']
        rfl
    exact ⟨{ c with handle := hs.ppt, preserve := fun p req => hs.preserve p req.1 req.2 }⟩

/-- Over `WordInterface.empty`, `Z.toGlobal OracleSpec.empty` is strict PPT iff `Z` is. -/
theorem adaptiveEnvironment_toGlobal_isPPT_empty_iff
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR) :
    (Z.toGlobal OracleSpec.empty).IsPPT party adv WordInterface.empty ↔ Z.IsPPT party adv := by
  let iP := WordInterface.adaptiveParty party
  let iA := WordInterface.net adv
  let mIn : WordInterface.PortMap (iP.sum iA) (iP.sum (iA.sum WordInterface.empty)) :=
    ⟨fun | .inl q => .inl q | .inr q => .inr (.inl q),
      fun | .inl _, r => r | .inr _, r => r,
      fun | .inl c => .inl c | .inr c => .inr (.inl c), fun _ w => w, fun _ w => w,
      fun | .inl _ => rfl | .inr _ => rfl, fun | .inl _ => rfl | .inr _ => rfl,
      fun | .inl _, _ => rfl | .inr _, _ => rfl, by realize_ppt, by realize_ppt⟩
  let mOut : WordInterface.PortMap (iP.sum (iA.sum WordInterface.empty)) (iP.sum iA) :=
    ⟨fun | .inl q => .inl q | .inr (.inl q) => .inr q | .inr (.inr e) => e.elim,
      fun | .inl _, r => r | .inr (.inl _), r => r | .inr (.inr e), _ => e.elim,
      fun | .inl c => .inl c | .inr (.inl c) => .inr c | .inr (.inr e) => e.elim,
      fun _ w => w, fun _ w => w,
      fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr e) => e.elim,
      fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr e) => e.elim,
      fun | .inl _, _ => rfl | .inr (.inl _), _ => rfl | .inr (.inr e), _ => e.elim,
      by realize_ppt, by realize_ppt⟩
  have hrb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  refine ⟨fun h => (WordInterface.isOraclePPTOn_lowerWith_adapt mOut h hrb
      (fun e _ w => List.length_take_le e.replyBound w)).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith _ _) ?_,
    fun h => (WordInterface.isOraclePPTOn_lowerWith_adapt mIn h hrb
      (fun e _ w => List.length_take_le e.replyBound w)).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith _ _) ?_⟩
  · simp only [WordInterface.PortMap.adapt, AdaptiveEnvironment.toGlobal,
      ProbOracleComp.simulate_simulate]
    exact (congrArg (ProbOracleComp.simulate · _) (funext fun
      | .inl _ => by simp [skipSetup, mOut]
      | .inr _ => by simp [skipSetup, mOut])).trans (ProbOracleComp.simulate_query_self _)
  · exact congrArg (ProbOracleComp.simulate · _) (funext fun
      | .inl _ => by simp [skipSetup, mIn]
      | .inr _ => by simp [skipSetup, mIn])

private noncomputable def certOfEquiv {ιE : Type} {E : ιE → Type}
    {M M' : ℕ → Finset (Fin 0) → Machine OracleSpec.empty E} {iE : WordInterface E}
    (e : ∀ κ C, (M κ C).State ≃ (M' κ C).State)
    (hinit : ∀ κ C, (M κ C).init.eval.map (e κ C) = (M' κ C).init.eval)
    (hstep : ∀ κ C q s, Prod.map _root_.id (e κ C) <$> ((M κ C).handle q).run s =
      ((M' κ C).handle q).run (e κ C s))
    (c : PPTCertificate M' WordInterface.empty iE) : PPTCertificate M WordInterface.empty iE :=
  let codec : StateCodec M := fun κ C => ⟨(e κ C).toEmbedding.trans (c.codec κ C).enc,
    fun w => (e κ C).symm ((c.codec κ C).decode w), fun s => by simp [(c.codec κ C).decode_enc]⟩
  have hword (p r w) : wordHandle M WordInterface.empty iE codec p r w =
      wordHandle M' WordInterface.empty iE c.codec p r w := by
    have hs := hstep p.secParam p.corrupted (iE.decodeQuery r.1 r.2)
      ((codec p.secParam p.corrupted).decode w)
    simp only [codec, Equiv.apply_symm_apply] at hs
    simp only [wordHandle, ← hs, ProbOracleComp.lowerWith_map, Functor.map_map]
    rfl
  { codec, growth := c.growth, growth_poly := c.growth_poly
    init := c.init.congr fun p => by
      rw [ProbComp.eval_map, ← hinit, PMF.map_comp, ProbComp.eval_map]
      rfl
    handle := c.handle.congr fun x _ _ _ => by rw [hword]
    normalize := c.normalize.of_enc_eq fun _ => by simp [codec]
    preserve := fun p r s res hr => c.preserve p r (e _ _ s) res (hword p r _ ▸ hr) }

/-- Closing an `OracleSpec.empty`-setup protocol with `Ambient.emptySetup` preserves strict PPT in
both directions. -/
theorem adaptiveGlobalProtocol_close_empty_isPPT_iff
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View OracleSpec.empty)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) :
    (P.close Ambient.emptySetup).IsPPT party net dView ↔
      P.IsPPT party net dView WordInterface.empty := by
  let e (κ : ℕ) (_ : Finset (Fin 0)) :
      ((P.close Ambient.emptySetup).machine κ).State ≃ (P.machine κ).State :=
    Equiv.prodPUnit (P.machine κ).State
  have hi (κ : ℕ) : ((P.close Ambient.emptySetup).machine κ).init.eval.map (e κ ∅) =
      (P.machine κ).init.eval := by
    simp only [AdaptiveGlobalProtocol.close, Ambient.emptySetup, Machine.comp, Machine.id, e,
      pure_bind, bind_pure_comp, ProbComp.eval_map, PMF.map_comp]
    exact PMF.map_id _
  have hs (κ : ℕ) (q) (s : ((P.close Ambient.emptySetup).machine κ).State) :
      Prod.map _root_.id (e κ ∅) <$> (((P.close Ambient.emptySetup).machine κ).handle q).run s =
        ((P.machine κ).handle q).run (e κ ∅ s) :=
    let s' : (P.machine κ).State × (Machine.id OracleSpec.empty).State := s
    ((congrArg (Prod.map _root_.id (e κ ∅) <$> ·)
      ((congrArg (Equiv.prodAssoc _ _ _ <$> ·)
        (Machine.runFrom_id (((P.machine κ).handle q).run s'.1) s'.2)).trans
        (Functor.map_map ..))).trans (Functor.map_map ..)).trans (id_map _)
  refine ⟨fun ⟨c⟩ => ⟨⟨certOfEquiv (fun κ C => (e κ C).symm)
      (fun κ C => (congrArg (PMF.map (e κ C).symm) (hi κ).symm).trans
        ((PMF.map_comp _ _ _).trans ((congrArg (PMF.map · _)
          (funext fun x => (e κ ∅).symm_apply_apply x)).trans (PMF.map_id _))))
      (fun κ C q s => (congrArg (Prod.map _root_.id (e κ C).symm <$> ·)
        (hs κ q ((e κ C).symm s)).symm).trans ((Functor.map_map ..).trans
          ((congrArg (· <$> _) (funext fun y =>
            Prod.ext rfl ((e κ ∅).symm_apply_apply y.2))).trans (id_map _)))) c.machine,
    c.view_poly, c.viewBound, c.viewBound_poly, fun κ i s => c.view_le κ i (s, PUnit.unit),
    c.onCorrupt_poly, c.corruptGrowth, c.corruptGrowth_poly,
    fun κ i s => c.corrupt_le κ i (s, PUnit.unit)⟩⟩,
    fun ⟨c⟩ => ⟨⟨certOfEquiv e (fun κ _ => hi κ) (fun κ _ => hs κ) c.machine,
      c.view_poly, c.viewBound, c.viewBound_poly, fun κ i s => c.view_le κ i s.1,
      c.onCorrupt_poly, c.corruptGrowth, c.corruptGrowth_poly,
      fun κ i s => c.corrupt_le κ i s.1⟩⟩⟩

end EmptySetup

/-! ### 4. Closed non-vacuity checks -/

private abbrev unitProto {ιG : Type} (GSpec : ιG → Type) :
    AdaptiveGlobalProtocol 1 Unit Unit Unit Unit Unit GSpec :=
  ⟨fun _ => ⟨PUnit, pure .unit, fun q => pure (Sum.rec
      (motive := protocolSpec 1 Unit Unit Unit Unit) (fun _ => none) (fun _ => ()) q)⟩,
    fun _ _ _ => (), fun _ _ s => s, .erasing⟩

private theorem unitProto_isPPT {ιG : Type} {GSpec : ιG → Type} (iG : WordInterface GSpec) :
    (unitProto GSpec).IsPPT (WordPort.party (WordPort.ofDecoder .unit .unit))
      (WordPort.ofDecoder .unit .unit) .unit iG := by
  let uP : WordPort Unit Unit := WordPort.ofDecoder .unit .unit
  obtain ⟨cP⟩ := Machine.isPPTFamily_punit_pure (n := 0) iG (WordInterface.protocol uP.party uP)
    (Sum.rec (motive := protocolSpec 1 Unit Unit Unit Unit) (fun _ => none) (fun _ => ()))
    (fun _ _ => []) (fun _ => .const []) (fun ch _ => by rcases ch with _ | _ <;> rfl)
  have h0 : PolyBounded (fun κ => (encUnary κ).length) (fun _ => 0) := .const 0
  exact ⟨⟨cP, .const (), fun _ => 0, h0, fun _ _ _ => le_rfl,
    cP.normalize.comp (by realize_ppt : ComputableInPolyTime
      (fun x : AdaptiveStateArg 1 => ((⟨x.secParam, 0, ∅⟩ : PPTParam 0), x.stateWord)) _ _),
    fun _ => 0, h0, fun _ _ _ => le_rfl⟩⟩

/- Positive non-vacuity over a non-empty 1-bit shared setup at `n = 1`. -/
private example :
    let uP : WordPort Unit Unit := WordPort.ofDecoder .unit .unit
    let party : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
    let iG := WordInterface.net (WordPort.ofDecoder .unit .bool)
    let G : GlobalSetup (netSpec Unit Bool) := fun _ => ⟨PUnit, pure .unit, fun _ => pure true⟩
    let P := unitProto (netSpec Unit Bool)
    let D := adaptiveGDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => ∅) Unit Unit (netSpec Unit Bool)
    IsPPT encBool (fun κ z => adaptiveGExec .adaptive G P D (fun _ _ => pure true) κ z) ∧
      (adaptiveGHybridSim .adaptive (fun _ => ∅) D).IsPPT
        (adaptiveOuterNetPort party uP party uP .unit .unit)
        (adaptiveOuterNetPort party uP party uP .unit .unit) iG := by
  intro uP party iG G P D
  have hPR : P.IsReachableReplyBounded party uP encUnit iG := ⟨fun _ => 0, fun _ _ => True,
    .const 0, fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => le_rfl,
    fun _ q _ _ _ hx => by
      rcases q with _ | _ <;> exact WordInterface.eq_of_mem_lowerWith_pure hx ▸ ⟨le_rfl, trivial⟩⟩
  have hGR : Machine.IsReachableReplyBounded (n := 0) (fun κ _ => G κ) .empty iG := ⟨fun _ => 1,
    fun _ _ => True, .const 1, fun _ _ _ => trivial, fun _ _ _ _ _ hx =>
      WordInterface.eq_of_mem_lowerWith_pure hx ▸ ⟨le_rfl, trivial⟩⟩
  have hD := AdaptiveGlobalAdversary.isPPT_dummy (fun _ => (∅ : Finset (Fin 1)))
    (WordPort.adaptiveNet party uP .unit) iG
  have hDR := AdaptiveGlobalAdversary.isReachableReplyBounded_dummy (fun _ => (∅ : Finset (Fin 1)))
    (WordPort.adaptiveNet party uP .unit) iG
  have hG := Machine.isPPTFamily_punit_pure (n := 0) .empty iG (fun _ => true)
    (fun _ _ => encBool true) (fun _ => .const _) (fun _ _ => rfl)
  exact ⟨isPPT_adaptiveGExec_of_reachable .adaptive (.const ∅) (WordPort.computable_partyIndex uP)
      hG (unitProto_isPPT iG) hD (ComputableInPolyTime.const true).isOraclePPTOn
      ((hDR.adaptiveGLift party).replyCapOn _ ∅)
      ((hPR.adaptiveGOpenRouter .unit rfl .adaptive _).replyCapOn _ ∅) (hGR.replyCapOn _ ∅),
    hD.adaptiveGHybridSim .adaptive (.const ∅) party uP .unit⟩

/- Empty-setup bridges and steady simulator composition at `n = 1`. -/
private example :
    let uP : WordPort Unit Unit := WordPort.ofDecoder .unit .unit
    let party : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
    let rnet := WordPort.adaptiveNet party uP .unit
    let P := unitProto OracleSpec.empty
    let D := adaptiveGDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => ∅) Unit Unit OracleSpec.empty
    let D₀ := adaptiveDummyAdversary (In := Unit) (Out := Unit) (View := Unit)
      (fun _ => (∅ : Finset (Fin 1))) Unit Unit
    let Z : AdaptiveEnvironment 1 Unit Unit _ _ := fun _ _ => pure true
    Ambient.emptySetup.IsPPT .empty ∧ (Z.toGlobal OracleSpec.empty).IsPPT party rnet .empty ∧
      (D₀.toGlobal OracleSpec.empty).IsPPT rnet rnet .empty ∧
      (P.close Ambient.emptySetup).IsPPT party uP .unit ∧
      (adaptiveGCompSim D D).IsPPT rnet rnet .empty := by
  intro uP party rnet P D D₀ Z
  exact ⟨isPPT_emptySetup,
    (adaptiveEnvironment_toGlobal_isPPT_empty_iff Z party rnet).mpr
      (ComputableInPolyTime.const true).isOraclePPTOn,
    (adaptiveAdversary_toGlobal_isPPT_empty_iff D₀ rnet rnet).mpr
      (Machine.isPPTFamily_id (WordInterface.net rnet)),
    (adaptiveGlobalProtocol_close_empty_isPPT_iff P party uP .unit).mpr (unitProto_isPPT .empty),
    (AdaptiveGlobalAdversary.isSteady_dummy _ rnet .empty).isPPT_adaptiveGCompSim
      (AdaptiveGlobalAdversary.isPPT_dummy _ rnet .empty)⟩

end Cslib.Crypto.Protocols.UC
