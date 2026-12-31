/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.DistributedWriteOnceExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.RealizePPT

/-!
# Closed `IsPPT encBool` Execution Law for `IsErasingRouterPPT` Protocols

Original library result (no cited theorem) establishing a closed uniform strict-PPT Boolean output
law (`IsPPT encBool`) for `UC.adaptiveRouter mode P κ (C₀ κ)` on ANY `IsErasingRouterPPT` protocol
`P` under `AdaptiveHasPolyRequestCost` — covering both `.erasing` and `.nonErasing` per-party
write-once distributed protocols even though `.nonErasing` refutes `AdaptiveProtocol.IsPPT`.

## Construction

`isPPT_run_adaptiveRouter_of_erasingRouter_requestCost` embeds `P` as a hybrid protocol
`P.toHybrid Unit Unit` (preserving `IsErasingRouterPPT`), adapts `Z` via an exact polytime
`WordInterface.PortMap` (`routerLiftPortMap`), discharges `AdaptiveParentCap` via
`adaptiveParentCap_of_requestCost`, absorbs `P.toHybrid Unit Unit` via
`absorbAdaptiveHybrid_of_erasingRouter`, and closes over a trivial `.erasing` `Unit` subroutine
via `UC.isPPT_run_adaptiveRouter_of_reachable`.

## Main results

* `isPPT_run_adaptiveRouter_of_erasingRouter_requestCost`: closed `IsPPT encBool` output law for
  `UC.adaptiveRouter` on any `IsErasingRouterPPT` protocol under `AdaptiveHasPolyRequestCost`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3 and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UC.Computational
open scoped NNReal

section ErasingRouterPPT

private abbrev uPort : UC.WordPort Unit Unit := UC.WordPort.ofDecoder .unit .unit

private abbrev trivialUnitSub (n : ℕ) : UC.AdaptiveProtocol n Unit Unit Unit Unit Unit where
  machine _ :=
    { State := Unit, init := pure ()
      handle := fun | .inl _, _ => pure (none, ()) | .inr _, _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ _ := ()
  memory := .erasing

private theorem trivialUnitSub_isPPT (n : ℕ) [NeZero n] :
    (trivialUnitSub n).IsPPT (uPort.party (n := n)) uPort .unit := ⟨{
  machine := {
    codec := fun _ _ => UC.WordCodec.ofDecoder .unit
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    normalize := ComputableInPolyTime.const ([] : List Bool)
    growth := fun _ _ => 0, growth_poly := by growth_poly
    handle :=
      (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isOraclePPTOn.of_eq
        fun ⟨_, ⟨ch, _⟩, _⟩ => by cases ch <;> rfl
    preserve := fun _ ⟨ch, _⟩ _ _ hr => by
      cases ch <;> exact OracleComp.eq_of_mem_supportWith_pure hr ▸ le_rfl }
  view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := by growth_poly
  view_le := fun _ _ _ => le_rfl, onCorrupt_poly := .const []
  corruptGrowth := fun _ => 0, corruptGrowth_poly := by growth_poly
  corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem trivialUnitSub_reachable (n : ℕ) [NeZero n] :
    (trivialUnitSub n).IsReachableReplyBounded (uPort.party (n := n)) uPort encUnit :=
  ⟨fun _ => 2, fun _ _ => True, .const 2, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => Nat.zero_le 2, fun _ q _ _ x _ => match q, x.1 with
      | .inl _, none | .inr _, _ => ⟨Nat.zero_le 2, trivial⟩
      | .inl _, some () => ⟨Nat.le_succ 1, trivial⟩⟩

private theorem toHybrid_isErasingRouterPPT {n : ℕ} {I O NQ NR View : Type}
    {P : UC.AdaptiveProtocol n I O NQ NR View}
    {party : UC.WordPort (Fin n × I) (Option O)} {net : UC.WordPort NQ NR}
    {encV : View ↪ List Bool} (hP : P.IsErasingRouterPPT party net encV)
    (subParty : UC.WordPort (Fin n × Unit) (Option Unit)) :
    (P.toHybrid Unit Unit).IsErasingRouterPPT party net subParty encV := by
  obtain ⟨hmem, ⟨cert⟩⟩ := hP
  let iE := UC.WordInterface.protocol party net
  let iS := UC.WordInterface.net subParty
  have hhandle : IsOraclePPTOn (Operation := iS.Channel)
      (encHandlerCall (UC.encPPTParam 0) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => UC.wordHandle (fun κ _ => (P.toHybrid Unit Unit).machine κ) iS iE
        cert.machine.codec x.1 x.2.1 x.2.2) :=
    cert.machine.handle.isPPTOn_runEmptyOracle.isOraclePPTOn.of_eq fun _ => by
      dsimp only [UC.wordHandle, UC.AdaptiveProtocol.toHybrid, StateT.run]
      rw [ProbOracleComp.run_map, ProbOracleComp.lowerWith, ProbOracleComp.run_simulate,
        ProbOracleComp.sample_map, ProbOracleComp.lowerWith_sample]
      exact congrArg (fun c => _ <$> ProbOracleComp.sample c)
        (congrArg (fun O => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin O) _)
          (funext fun q => q.elim))
  exact ⟨hmem, ⟨{
    machine := {
      codec := cert.machine.codec, init := cert.machine.init, normalize := cert.machine.normalize
      growth := cert.machine.growth, growth_poly := cert.machine.growth_poly, handle := hhandle
      preserve := fun p req s res hres => cert.machine.preserve p req s res <| by
        dsimp only [UC.wordHandle, UC.AdaptiveProtocol.toHybrid, StateT.run] at hres ⊢
        rw [ProbOracleComp.lowerWith_sample, OracleComp.mem_supportWith_map_iff] at hres
        obtain ⟨y, hy, rfl⟩ := hres
        rw [← OracleComp.support, ProbOracleComp.support_sample] at hy
        exact OracleComp.mem_supportWith_map_iff.mpr
          ⟨y, UC.mem_support_lowerWith_empty_of_mem_closeProgram p.replyBound _ hy, rfl⟩ }
    view_poly := cert.view_poly, onCorrupt_poly := cert.onCorrupt_poly
    corruptGrowth := cert.corruptGrowth, corruptGrowth_poly := cert.corruptGrowth_poly
    corrupt_le := cert.corrupt_le }⟩⟩

private def routerLiftQ {n : ℕ} {I NQ : Type} :
    UC.AdaptivePartyQ n I ⊕ UC.AdaptiveNetQ n I NQ →
      UC.AdaptivePartyQ n I ⊕ UC.AdaptiveNetQ n I (NQ ⊕ UC.RoutedNetQ n Unit Unit)
  | .inl pq => .inl pq
  | .inr (.party i x) => .inr (.party i x)
  | .inr (.corrupt i) => .inr (.corrupt i)
  | .inr (.net q) => .inr (.net (.inl q))

private def routerBackNetR {O NR View : Type} :
    UC.AdaptiveNetR O (NR ⊕ UC.RoutedNetR Unit Unit) (UC.AdaptiveHybridView View Unit) →
      UC.AdaptiveNetR O NR View
  | .party o => .party o
  | .corrupt rep => .corrupt (rep.map fun c => c.current.outer)
  | .net (.inl nr) => .net nr
  | .net (.inr _) => .party none

private def routerBackR {n : ℕ} {I O NQ NR View : Type} :
    (q : UC.AdaptivePartyQ n I ⊕ UC.AdaptiveNetQ n I NQ) →
      UC.adaptiveExecSpec n I O (UC.AdaptiveNetQ n I (NQ ⊕ UC.RoutedNetQ n Unit Unit))
        (UC.AdaptiveNetR O (NR ⊕ UC.RoutedNetR Unit Unit) (UC.AdaptiveHybridView View Unit))
        (routerLiftQ q) →
      UC.adaptiveExecSpec n I O (UC.AdaptiveNetQ n I NQ) (UC.AdaptiveNetR O NR View) q
  | .inl (.party _ _), r => r
  | .inl .status, r => r
  | .inr (.party _ _), r => routerBackNetR r
  | .inr (.corrupt _), r => routerBackNetR r
  | .inr (.net _), r => routerBackNetR r

private def routerLiftWord : Bool ⊕ Unit → List Bool → List Bool
  | .inl _, w => w
  | .inr _, w =>
      if w.headD false && w.tail.headD false then true :: true :: false :: w.tail.tail else w

private def routerProjWord (noneW : List Bool) : Bool ⊕ Unit → List Bool → List Bool
  | .inl _, w => w
  | .inr _, w =>
      if !w.headD false then w
      else if !w.tail.headD false then
        if w.tail.tail.isEmpty then w
        else true :: false :: true :: undelimit (undelimit w.tail.tail.tail)
      else if !w.tail.tail.headD false then true :: true :: w.tail.tail.tail
      else false :: noneW

private noncomputable def routerLiftPortMap {n : ℕ} [NeZero n] {I O NQ NR View : Type}
    (party : UC.WordPort (Fin n × I) (Option O)) (net : UC.WordPort NQ NR)
    {encV : View ↪ List Bool} (dV : Decoder encV) :
    UC.WordInterface.PortMap
      (UC.WordInterface.adaptiveExec party (party.adaptiveNet net dV))
      (UC.WordInterface.adaptiveExec party
        (UC.adaptiveOuterNetPort party net (uPort.party (n := n)) uPort dV .unit)) where
  queryMap := routerLiftQ
  replyBack := routerBackR
  channelMap := id
  wordMap := routerLiftWord
  replyMap := routerProjWord (party.reply none)
  channelMap_channel q := by rcases q with (_ | _) | (_ | _ | _) <;> rfl
  wordMap_request q := by rcases q with (_ | _) | (_ | _ | _) <;> rfl
  decodeReply_replyMap q w := by
    rcases q with (⟨_, _⟩ | _) | (⟨_, _⟩ | _ | _)
    · rfl
    · rfl
    all_goals
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> try rfl
      exact congrArg UC.AdaptiveNetR.party (party.replyDecoder.decode_enc none)
  wordMap_poly :=
    (ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Bool ⊕ Unit)) (tag := Prod.fst)
      (branch := fun ch (p : (Bool ⊕ Unit) × List Bool) => routerLiftWord ch p.2) (.fst _ _)
      fun | .inl _ => .snd _ _ | .inr () => by realize_ppt [routerLiftWord]).of_enc_eq fun _ => rfl
  replyMap_poly :=
    (ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Bool ⊕ Unit)) (tag := Prod.fst)
      (branch := fun ch (p : (Bool ⊕ Unit) × List Bool) =>
        routerProjWord (party.reply none) ch p.2) (.fst _ _)
      fun | .inl _ => .snd _ _ | .inr () => by realize_ppt [routerProjWord]).of_enc_eq fun _ => rfl

private theorem length_routerProjWord_le (noneW : List Bool) (ch : Bool ⊕ Unit) (w : List Bool) :
    (routerProjWord noneW ch w).length ≤ w.length + noneW.length + 4 := by
  cases ch with
  | inl _ => dsimp only [routerProjWord]; omega
  | inr _ =>
    dsimp only [routerProjWord]
    have hu₁ := length_undelimit_le (undelimit w.tail.tail.tail)
    have hu₂ := length_undelimit_le w.tail.tail.tail
    have ht : w.tail.tail.tail.length ≤ w.length := by simp only [List.length_tail]; omega
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

private theorem sample_closeProgram_eq {α : Type} (p : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp.sample (UC.Machine.closeProgram p) = p := by
  induction p using OracleComp.induction with
  | pure _ => rfl
  | query_bind q cont ih =>
    rcases q with k | q
    · rw [PFunctor.FreeM.bind_eq_bind, UC.Machine.closeProgram_bind, ProbOracleComp.sample_bind]
      change ProbOracleComp.sample (ProbComp.unifFin k) >>= _ = _
      exact bind_congr fun a => ih a
    · exact q.elim

private def projToHybridState {n : ℕ} {I O NQ NR View : Type}
    (P : UC.AdaptiveProtocol n I O NQ NR View) (κ : ℕ)
    (s : UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n) :
    UC.AdaptiveRouterState (P.machine κ).State View n :=
  ⟨s.inner.outer.inner, s.corrupted, fun j => (s.trace j).map fun v => v.outer.current⟩

private theorem handle_toHybrid_subStep {n : ℕ} {I O NQ NR View β δ γ₁ γ₂ α : Type}
    (P : UC.AdaptiveProtocol n I O NQ NR View) (hmem : P.memory = .erasing) (κ : ℕ)
    (s : UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n)
    (hO : s.inner.outer.corrupted = s.corrupted) (hS : s.inner.sub.corrupted = s.corrupted)
    (prog : ProbOracleComp OracleSpec.empty (β × (P.machine κ).State))
    (wrap₁ : β → δ) (outerWrap₁ : δ → γ₁) (wrap₂ : β → γ₂) (proj : γ₁ → γ₂)
    (hwp : ∀ b, proj (outerWrap₁ (wrap₁ b)) = wrap₂ b)
    (k₁ : γ₂ × UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n →
      ProbOracleComp OracleSpec.empty α)
    (k₂ : γ₂ × UC.AdaptiveRouterState (P.machine κ).State View n →
      ProbOracleComp OracleSpec.empty α)
    (hk : ∀ r s', s'.inner.outer.corrupted = s'.corrupted →
      s'.inner.sub.corrupted = s'.corrupted → k₁ (r, s') = k₂ (r, projToHybridState P κ s')) :
    (((UC.subPartyMachine (trivialUnitSub n) κ).runFrom
        (ProbOracleComp.sample (UC.Machine.closeProgram prog)) s.inner.sub >>= fun x =>
      pure (wrap₁ x.1.1, UC.AdaptiveComposeState.mk
        ((P.toHybrid Unit Unit).recordSnapshot κ x.1.2 s.inner.outer.corrupted
          s.inner.outer.trace) x.2)) >>= fun y =>
      pure (outerWrap₁ y.1, (UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)).recordSnapshot κ y.2 s.corrupted s.trace)) >>=
        (fun x => k₁ (proj x.1, x.2)) =
    (prog >>= fun y => pure (wrap₂ y.1, P.recordSnapshot κ y.2 s.corrupted
      (projToHybridState P κ s).trace)) >>= k₂ := by
  let snap (s' : (P.machine κ).State) : UC.AdaptiveRouterState ((UC.composeAdaptive
      (P.toHybrid Unit Unit) (trivialUnitSub n)).machine κ).State
      (UC.AdaptiveHybridView View Unit) n :=
    (UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).recordSnapshot κ
      ⟨(P.toHybrid Unit Unit).recordSnapshot κ s' s.inner.outer.corrupted s.inner.outer.trace,
        s.inner.sub⟩ s.corrupted s.trace
  have hprojSnap (s' : (P.machine κ).State) :
      projToHybridState P κ (snap s') =
        P.recordSnapshot κ s' s.corrupted (projToHybridState P κ s).trace := by
    simp [projToHybridState, snap, UC.AdaptiveProtocol.recordSnapshot,
      UC.AdaptiveHybridProtocol.recordSnapshot, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid,
      UC.AdaptiveHybridProtocol.corruptionReport, hmem]
  have hsub := UC.Machine.runFrom_sample (UC.subPartyMachine (trivialUnitSub n) κ)
    (UC.Machine.closeProgram prog) s.inner.sub
  refine (bind_assoc _ _ _).trans ((bind_assoc _ _ _).trans ((congrArg (· >>= _) hsub).trans ?_))
  exact (bind_map_left _ _ _).trans ((congrArg (· >>= _) (sample_closeProgram_eq prog)).trans
    ((bind_congr fun ⟨out, s'⟩ =>
      (pure_bind _ _).trans ((pure_bind _ _).trans ((congrArg (fun r => k₁ (r, snap s'))
        (hwp out)).trans ((hk (wrap₂ out) (snap s') hO hS).trans
        ((congrArg (fun t => k₂ (wrap₂ out, t)) (hprojSnap s')).trans
        (pure_bind _ _).symm))))).trans (bind_assoc _ _ _).symm))

private theorem handle_toHybrid_corrupt {n : ℕ} [NeZero n] {I O NQ NR View α : Type}
    (mode : UC.CorruptionMode) (C : Finset (Fin n))
    (P : UC.AdaptiveProtocol n I O NQ NR View) (hmem : P.memory = .erasing)
    (party : UC.WordPort (Fin n × I) (Option O)) (net : UC.WordPort NQ NR)
    {encV : View ↪ List Bool} (dV : Decoder encV) (κ : ℕ) (i : Fin n)
    (s : UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n)
    (hO : s.inner.outer.corrupted = s.corrupted) (hS : s.inner.sub.corrupted = s.corrupted)
    (k₁ : UC.AdaptiveNetR O NR View × UC.AdaptiveRouterState ((UC.composeAdaptive
        (P.toHybrid Unit Unit) (trivialUnitSub n)).machine κ).State
        (UC.AdaptiveHybridView View Unit) n → ProbOracleComp OracleSpec.empty α)
    (k₂ : UC.AdaptiveNetR O NR View × UC.AdaptiveRouterState (P.machine κ).State View n →
      ProbOracleComp OracleSpec.empty α)
    (hk : ∀ r s', s'.inner.outer.corrupted = s'.corrupted →
      s'.inner.sub.corrupted = s'.corrupted → k₁ (r, s') = k₂ (r, projToHybridState P κ s')) :
    (((UC.adaptiveRouter mode (UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)) κ
        C).handle (.inr (.corrupt i))).run s) >>=
      (fun x => k₁ ((routerLiftPortMap party net dV).replyBack (.inr (.corrupt i)) x.1, x.2)) =
    (((UC.adaptiveRouter mode P κ C).handle (.inr (.corrupt i))).run
      (projToHybridState P κ s)) >>= k₂ := by
  let Q := UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)
  have hrep (t : UC.AdaptiveRouterState (Q.machine κ).State (UC.AdaptiveHybridView View Unit) n) :
      (routerLiftPortMap party net dV).replyBack (.inr (.corrupt i))
        (.corrupt (some (Q.corruptionReport κ i t))) =
      .corrupt (some (P.corruptionReport κ i (projToHybridState P κ t))) := by
    simp [Q, routerLiftPortMap, routerBackR, routerBackNetR, UC.AdaptiveProtocol.corruptionReport,
      UC.AdaptiveHybridProtocol.corruptionReport, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid,
      hmem, projToHybridState]
  by_cases hi : i ∈ s.corrupted
  · have hl : ((UC.adaptiveRouter mode Q κ C).handle (.inr (.corrupt i))).run s =
        pure (.corrupt (some (Q.corruptionReport κ i s)), s) := by
      cases mode <;> simp only [UC.adaptiveRouter, StateT.run, hi, ↓reduceIte]
    have hr : ((UC.adaptiveRouter mode P κ C).handle (.inr (.corrupt i))).run
        (projToHybridState P κ s) =
        pure (.corrupt (some (P.corruptionReport κ i (projToHybridState P κ s))),
          projToHybridState P κ s) := by
      cases mode <;> simp only [UC.adaptiveRouter, projToHybridState, StateT.run, hi, ↓reduceIte]
    exact (congrArg (· >>= _) hl).trans ((pure_bind _ _).trans
      ((congrArg (fun r => k₁ (r, s)) (hrep s)).trans ((hk _ s hO hS).trans
        ((pure_bind _ _).symm.trans (congrArg (· >>= _) hr).symm))))
  · cases mode with
    | static =>
      have hl : ((UC.adaptiveRouter .static Q κ C).handle (.inr (.corrupt i))).run s =
          pure (.corrupt none, s) := by
        dsimp only [UC.adaptiveRouter, StateT.run]; exact ite_eq_right hi
      have hr : ((UC.adaptiveRouter .static P κ C).handle (.inr (.corrupt i))).run
          (projToHybridState P κ s) = pure (.corrupt none, projToHybridState P κ s) := by
        dsimp only [UC.adaptiveRouter, projToHybridState, StateT.run]; exact ite_eq_right hi
      exact (congrArg (· >>= _) hl).trans ((hk (.corrupt none) s hO hS).trans
        (congrArg (· >>= _) hr).symm)
    | adaptive =>
      let s₁' : UC.AdaptiveRouterState (Q.machine κ).State (UC.AdaptiveHybridView View Unit) n :=
        ⟨Q.onCorrupt κ i s.inner, insert i s.corrupted, s.trace⟩
      let s₂' : UC.AdaptiveRouterState (P.machine κ).State View n :=
        ⟨P.onCorrupt κ i s.inner.outer.inner, insert i s.corrupted, (projToHybridState P κ s).trace⟩
      have hl : ((UC.adaptiveRouter .adaptive Q κ C).handle (.inr (.corrupt i))).run s =
          pure (.corrupt (some (Q.corruptionReport κ i s₁')), s₁') := by
        simp only [UC.adaptiveRouter, StateT.run, s₁', hi, ↓reduceIte]
      have hr : ((UC.adaptiveRouter .adaptive P κ C).handle (.inr (.corrupt i))).run
          (projToHybridState P κ s) =
          pure (.corrupt (some (P.corruptionReport κ i s₂')), s₂') := by
        simp only [UC.adaptiveRouter, projToHybridState, StateT.run, s₂', hi, ↓reduceIte]
      have hO' : s₁'.inner.outer.corrupted = s₁'.corrupted := by
        simp [Q, s₁', UC.composeAdaptive, hO, hi]
      have hS' : s₁'.inner.sub.corrupted = s₁'.corrupted := by
        simp [Q, s₁', UC.composeAdaptive, hS, hi]
      have hproj : projToHybridState P κ s₁' = s₂' :=
        congrArg (fun a => UC.AdaptiveRouterState.mk a (insert i s.corrupted)
          (projToHybridState P κ s).trace)
          (by simp [Q, s₁', UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid, hO, hi])
      refine (congrArg (· >>= _) hl).trans ((pure_bind _ _).trans ?_)
      refine ((congrArg (fun r => k₁ (r, s₁')) (hrep s₁')).trans ?_).trans
        ((pure_bind _ _).symm.trans (congrArg (· >>= _) hr).symm)
      rw [hproj]
      exact (hk _ s₁' hO' hS').trans (congrArg (fun t => k₂ (_, t)) hproj)

private theorem handle_toHybrid_trivialUnitSub {n : ℕ} [NeZero n] {I O NQ NR View : Type}
    (mode : UC.CorruptionMode) (C : Finset (Fin n))
    (P : UC.AdaptiveProtocol n I O NQ NR View) (hmem : P.memory = .erasing)
    (party : UC.WordPort (Fin n × I) (Option O)) (net : UC.WordPort NQ NR)
    {encV : View ↪ List Bool} (dV : Decoder encV) (κ : ℕ)
    (q : UC.AdaptivePartyQ n I ⊕ UC.AdaptiveNetQ n I NQ)
    (s : UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n)
    (hO : s.inner.outer.corrupted = s.corrupted) (hS : s.inner.sub.corrupted = s.corrupted)
    {α : Type}
    (k₁ : UC.adaptiveProtocolSpec n I O NQ NR View q ×
        UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
          (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n →
      ProbOracleComp OracleSpec.empty α)
    (k₂ : UC.adaptiveProtocolSpec n I O NQ NR View q ×
        UC.AdaptiveRouterState (P.machine κ).State View n →
      ProbOracleComp OracleSpec.empty α)
    (hk : ∀ r s', s'.inner.outer.corrupted = s'.corrupted →
      s'.inner.sub.corrupted = s'.corrupted → k₁ (r, s') = k₂ (r, projToHybridState P κ s')) :
    (Prod.map ((routerLiftPortMap party net dV).replyBack q) id <$>
      ((UC.adaptiveRouter mode (UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)) κ C).handle ((routerLiftPortMap party net dV).queryMap q)).run s) >>=
      k₁ =
    (((UC.adaptiveRouter mode P κ C).handle q).run (projToHybridState P κ s)) >>= k₂ := by
  refine (bind_map_left (Prod.map ((routerLiftPortMap party net dV).replyBack q) id) _ k₁).trans ?_
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · dsimp only [UC.adaptiveRouter, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid,
      routerLiftPortMap, routerLiftQ, routerBackR, projToHybridState, StateT.run, Prod.map, id_eq]
    by_cases hi : i ∈ s.corrupted
    · rw [ite_eq_left hi, ite_eq_left hi]; exact hk none s hO hS
    · rw [ite_eq_right hi, ite_eq_right hi]
      exact handle_toHybrid_subStep P hmem κ s hO hS (((P.machine κ).handle (.inl (i, x))).run _)
        id id id id (fun _ => rfl) k₁ k₂ hk
  · exact hk s.corrupted s hO hS
  · dsimp only [UC.adaptiveRouter, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid,
      routerLiftPortMap, routerLiftQ, routerBackR, routerBackNetR, projToHybridState, StateT.run,
      Prod.map, id_eq]
    by_cases hi : i ∈ s.corrupted
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact handle_toHybrid_subStep P hmem κ s hO hS (((P.machine κ).handle (.inl (i, x))).run _)
        id UC.AdaptiveNetR.party UC.AdaptiveNetR.party routerBackNetR (fun _ => rfl) k₁ k₂ hk
    · rw [ite_eq_right hi, ite_eq_right hi]; exact hk (.party none) s hO hS
  · exact handle_toHybrid_corrupt mode C P hmem party net dV κ i s hO hS k₁ k₂ hk
  · dsimp only [UC.adaptiveRouter, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid,
      routerLiftPortMap, routerLiftQ, routerBackR, routerBackNetR, projToHybridState, StateT.run,
      Prod.map, id_eq]
    exact handle_toHybrid_subStep P hmem κ s hO hS (((P.machine κ).handle (.inr nq)).run _)
      Sum.inl UC.AdaptiveNetR.net UC.AdaptiveNetR.net routerBackNetR (fun _ => rfl) k₁ k₂ hk

private theorem runFrom_toHybrid_trivialUnitSub_eq {n : ℕ} [NeZero n] {I O NQ NR View : Type}
    (mode : UC.CorruptionMode) (C : Finset (Fin n))
    (P : UC.AdaptiveProtocol n I O NQ NR View) (hmem : P.memory = .erasing)
    (party : UC.WordPort (Fin n × I) (Option O)) (net : UC.WordPort NQ NR)
    {encV : View ↪ List Bool} (dV : Decoder encV) (κ : ℕ)
    (prog : ProbOracleComp (UC.adaptiveProtocolSpec n I O NQ NR View) Bool)
    (s : UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n)
    (hO : s.inner.outer.corrupted = s.corrupted) (hS : s.inner.sub.corrupted = s.corrupted) :
    Prod.fst <$> (UC.adaptiveRouter mode (UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)) κ C).runFrom ((routerLiftPortMap party net dV).adapt prog) s =
      Prod.fst <$> (UC.adaptiveRouter mode P κ C).runFrom prog (projToHybridState P κ s) := by
  induction prog using OracleComp.induction generalizing s with
  | pure b => rfl
  | query_bind u cont ih =>
    let M₁ := UC.adaptiveRouter mode (UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)) κ C
    let M₂ := UC.adaptiveRouter mode P κ C
    have hL : Prod.fst <$> M₁.runFrom ((routerLiftPortMap party net dV).adapt
        (PFunctor.FreeM.bind (OracleComp.query u) cont)) s =
        (M₁.runFrom ((routerLiftPortMap party net dV).adapt (OracleComp.query u)) s) >>=
          fun x => Prod.fst <$> M₁.runFrom ((routerLiftPortMap party net dV).adapt (cont x.1))
            x.2 := by
      rw [PFunctor.FreeM.bind_eq_bind, UC.WordInterface.PortMap.adapt, ProbOracleComp.simulate_bind]
      exact (congrArg (Prod.fst <$> ·) (UC.Machine.runFrom_bind M₁ _ _ s)).trans (map_bind _ _ _)
    have hR : Prod.fst <$> M₂.runFrom (PFunctor.FreeM.bind (OracleComp.query u) cont)
        (projToHybridState P κ s) =
        (M₂.runFrom (OracleComp.query u) (projToHybridState P κ s)) >>=
          fun x => Prod.fst <$> M₂.runFrom (cont x.1) x.2 := by
      rw [PFunctor.FreeM.bind_eq_bind]
      exact (congrArg (Prod.fst <$> ·) (UC.Machine.runFrom_bind M₂ _ _ _)).trans (map_bind _ _ _)
    refine hL.trans (Eq.trans ?_ hR.symm)
    rcases u with k | q
    · have h1 : M₁.runFrom ((routerLiftPortMap party net dV).adapt
          (OracleComp.query (Sum.inl k))) s =
          (fun a => (a, s)) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        UC.Machine.runFrom_sample M₁ (ProbComp.unifFin k) s
      have h2 : M₂.runFrom (OracleComp.query (Sum.inl k)) (projToHybridState P κ s) =
          (fun a => (a, projToHybridState P κ s)) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        UC.Machine.runFrom_sample M₂ (ProbComp.unifFin k) (projToHybridState P κ s)
      rw [h1, h2]
      have hl : ((fun a => (a, s)) <$> ProbOracleComp.sample (ProbComp.unifFin k)) >>=
            (fun x => Prod.fst <$> M₁.runFrom ((routerLiftPortMap party net dV).adapt (cont x.1))
              x.2) =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
            Prod.fst <$> M₁.runFrom ((routerLiftPortMap party net dV).adapt (cont a)) s :=
        bind_map_left (fun a => (a, s)) _ _
      have hr : ((fun a => (a, projToHybridState P κ s)) <$>
            ProbOracleComp.sample (ProbComp.unifFin k)) >>=
            (fun x => Prod.fst <$> M₂.runFrom (cont x.1) x.2) =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
            Prod.fst <$> M₂.runFrom (cont a) (projToHybridState P κ s) :=
        bind_map_left (fun a => (a, projToHybridState P κ s)) _ _
      exact hl.trans ((bind_congr fun a => ih a s hO hS).trans hr.symm)
    · have h1 : M₁.runFrom ((routerLiftPortMap party net dV).adapt
          (OracleComp.query (Sum.inr q))) s =
          Prod.map ((routerLiftPortMap party net dV).replyBack q) id <$>
            (M₁.handle ((routerLiftPortMap party net dV).queryMap q)).run s :=
        (UC.Machine.runFrom_map M₁ _ _ s).trans
          (congrArg (Prod.map _ id <$> ·) (UC.Machine.runFrom_query M₁ _ s))
      have h2 : M₂.runFrom (OracleComp.query (Sum.inr q)) (projToHybridState P κ s) =
          (M₂.handle q).run (projToHybridState P κ s) :=
        UC.Machine.runFrom_query M₂ q (projToHybridState P κ s)
      rw [h1, h2]
      exact handle_toHybrid_trivialUnitSub mode C P hmem party net dV κ q s hO hS _ _
        fun r s' hO' hS' => ih r s' hO' hS'

private theorem foldl_toHybrid_trivialUnitSub {n : ℕ} {I O NQ NR View : Type}
    (P : UC.AdaptiveProtocol n I O NQ NR View) (κ : ℕ) (C : Finset (Fin n))
    (l : List (Fin n)) (u : ((P.toHybrid Unit Unit).machine κ).State) (D : Finset (Fin n))
    (tr₁ : Fin n → List View) (tr₂ : Fin n → List Unit)
    (hD : D ⊆ C) (hdisj : ∀ i ∈ l, i ∉ D) (hnd : l.Nodup) :
    let res := l.foldl (fun (acc : ((UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)).machine κ).State) i =>
      if i ∈ C then (UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)).onCorrupt κ i acc else acc)
      ⟨⟨u, D, tr₁⟩, ⟨(), D, tr₂⟩⟩
    res.outer.inner = l.foldl (fun acc i => if i ∈ C then P.onCorrupt κ i acc else acc) u ∧
      res.outer.corrupted = D ∪ (l.toFinset ∩ C) ∧
      res.sub.corrupted = D ∪ (l.toFinset ∩ C) := by
  induction l generalizing u D with
  | nil =>
    simp only [List.toFinset_nil, Finset.empty_inter, Finset.union_empty]
    exact ⟨rfl, rfl, rfl⟩
  | cons i tl ih =>
    obtain ⟨hitl, hnd'⟩ := List.nodup_cons.mp hnd
    have hiD : i ∉ D := hdisj i (List.mem_cons_self ..)
    by_cases hi : i ∈ C
    · have hdisj' : ∀ j ∈ tl, j ∉ insert i D := fun j hj hmem =>
        (Finset.mem_insert.mp hmem).elim (fun h => hitl (h ▸ hj))
          (hdisj j (List.mem_cons_of_mem _ hj))
      obtain ⟨h1, h2, h3⟩ := ih (P.onCorrupt κ i u) (insert i D) (Finset.insert_subset hi hD)
        hdisj' hnd'
      have hset : insert i D ∪ (tl.toFinset ∩ C) = D ∪ ((i :: tl).toFinset ∩ C) := by
        ext j; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
        by_cases hji : j = i <;> subst_vars <;> tauto
      have hL := congrArg (fun acc => List.foldl (fun (acc : ((UC.composeAdaptive
          (P.toHybrid Unit Unit) (trivialUnitSub n)).machine κ).State) j =>
        if j ∈ C then (UC.composeAdaptive (P.toHybrid Unit Unit)
          (trivialUnitSub n)).onCorrupt κ j acc else acc) acc tl)
        (by simp [hi, hiD, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid, trivialUnitSub] :
          (if i ∈ C then (UC.composeAdaptive (P.toHybrid Unit Unit)
            (trivialUnitSub n)).onCorrupt κ i ⟨⟨u, D, tr₁⟩, ⟨(), D, tr₂⟩⟩
          else ⟨⟨u, D, tr₁⟩, ⟨(), D, tr₂⟩⟩) =
            ⟨⟨P.onCorrupt κ i u, insert i D, tr₁⟩, ⟨(), insert i D, tr₂⟩⟩)
      have hR : List.foldl (fun acc j => if j ∈ C then P.onCorrupt κ j acc else acc) u (i :: tl) =
          List.foldl (fun acc j => if j ∈ C then P.onCorrupt κ j acc else acc)
            (P.onCorrupt κ i u) tl :=
        congrArg (fun x => List.foldl (fun acc j => if j ∈ C then P.onCorrupt κ j acc else acc)
          x tl) (ite_eq_left hi)
      exact ⟨(congrArg (fun x => x.outer.inner) hL).trans (h1.trans hR.symm),
        (congrArg (fun x => x.outer.corrupted) hL).trans (h2.trans hset),
        (congrArg (fun x => x.sub.corrupted) hL).trans (h3.trans hset)⟩
    · obtain ⟨h1, h2, h3⟩ := ih u D hD (fun j hj => hdisj j (List.mem_cons_of_mem _ hj)) hnd'
      have hset : D ∪ (tl.toFinset ∩ C) = D ∪ ((i :: tl).toFinset ∩ C) := by
        ext j; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
        by_cases hji : j = i <;> subst_vars <;> tauto
      have hstep : (if i ∈ C then (UC.composeAdaptive (P.toHybrid Unit Unit)
            (trivialUnitSub n)).onCorrupt κ i ⟨⟨u, D, tr₁⟩, ⟨(), D, tr₂⟩⟩
          else ⟨⟨u, D, tr₁⟩, ⟨(), D, tr₂⟩⟩) = ⟨⟨u, D, tr₁⟩, ⟨(), D, tr₂⟩⟩ := ite_eq_right hi
      have hL := congrArg (fun acc => List.foldl (fun (acc : ((UC.composeAdaptive
          (P.toHybrid Unit Unit) (trivialUnitSub n)).machine κ).State) j =>
        if j ∈ C then (UC.composeAdaptive (P.toHybrid Unit Unit)
          (trivialUnitSub n)).onCorrupt κ j acc else acc) acc tl) hstep
      have hR : List.foldl (fun acc j => if j ∈ C then P.onCorrupt κ j acc else acc) u (i :: tl) =
          List.foldl (fun acc j => if j ∈ C then P.onCorrupt κ j acc else acc) u tl :=
        congrArg (fun x => List.foldl (fun acc j => if j ∈ C then P.onCorrupt κ j acc else acc)
          x tl) (ite_eq_right hi)
      exact ⟨(congrArg (fun x => x.outer.inner) hL).trans (h1.trans hR.symm),
        (congrArg (fun x => x.outer.corrupted) hL).trans (h2.trans hset),
        (congrArg (fun x => x.sub.corrupted) hL).trans (h3.trans hset)⟩

private theorem run_toHybrid_trivialUnitSub {n : ℕ} [NeZero n] {I O NQ NR View : Type}
    (mode : UC.CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (P : UC.AdaptiveProtocol n I O NQ NR View) (hmem : P.memory = .erasing)
    (party : UC.WordPort (Fin n × I) (Option O)) (net : UC.WordPort NQ NR)
    {encV : View ↪ List Bool} (dV : Decoder encV)
    (Z : UC.AdaptiveEnvironment n I O (UC.AdaptiveNetQ n I NQ) (UC.AdaptiveNetR O NR View))
    (κ : ℕ) (z : List Bool) :
    (UC.adaptiveRouter mode (trivialUnitSub n) κ (C₀ κ)).run
        (UC.absorbAdaptiveHybrid mode C₀ (P.toHybrid Unit Unit)
          (fun κ' z' => (routerLiftPortMap party net dV).adapt (Z κ' z')) κ z) =
      (UC.adaptiveRouter mode P κ (C₀ κ)).run (Z κ z) := by
  let pm := routerLiftPortMap party net dV
  have hcomp : (UC.adaptiveRouter mode (trivialUnitSub n) κ (C₀ κ)).run
        (UC.absorbAdaptiveHybrid mode C₀ (P.toHybrid Unit Unit)
          (fun κ' z' => pm.adapt (Z κ' z')) κ z) =
      (UC.adaptiveRouter mode (UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)) κ
        (C₀ κ)).run (pm.adapt (Z κ z)) := by
    have h := UC.adaptiveExec_compose_dummy mode C₀ (P.toHybrid Unit Unit) (trivialUnitSub n)
      (.of_erasing hmem) (.of_erasing rfl) (fun κ' z' => pm.adapt (Z κ' z')) κ z
    rw [UC.adaptiveExec_dummyAdversary, UC.adaptiveExec_dummyAdversary] at h
    exact h.symm
  rw [hcomp]
  dsimp only [UC.Machine.run, UC.Machine.link]
  refine congrArg UC.Machine.closeProgram ?_
  have hinit₁ : (UC.adaptiveRouter mode (UC.composeAdaptive (P.toHybrid Unit Unit)
        (trivialUnitSub n)) κ (C₀ κ)).init =
      (P.machine κ).init >>= fun s₀ => pure
        ⟨(UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).applyInitialCorruptions
            κ (C₀ κ) ⟨⟨s₀, ∅, fun j => [P.view κ j s₀]⟩, ⟨(), ∅, fun _ => [()]⟩⟩,
          C₀ κ, fun j => [(UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).view κ j
            ((UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).applyInitialCorruptions
              κ (C₀ κ) ⟨⟨s₀, ∅, fun j => [P.view κ j s₀]⟩, ⟨(), ∅, fun _ => [()]⟩⟩)]⟩ := by
    simp only [UC.adaptiveRouter, UC.composeAdaptive, UC.AdaptiveProtocol.toHybrid, trivialUnitSub,
      bind_assoc, pure_bind]
  have hinit₂ : (UC.adaptiveRouter mode P κ (C₀ κ)).init =
      (P.machine κ).init >>= fun s₀ => pure
        ⟨P.applyInitialCorruptions κ (C₀ κ) s₀, C₀ κ,
          fun j => [P.view κ j (P.applyInitialCorruptions κ (C₀ κ) s₀)]⟩ := rfl
  rw [hinit₁, hinit₂]
  simp only [ProbOracleComp.sample_bind, bind_assoc]
  refine bind_congr fun s₀ => ?_
  obtain ⟨hIn, hO, hS⟩ := foldl_toHybrid_trivialUnitSub P κ (C₀ κ) (List.finRange n) s₀ ∅
    (fun j => [P.view κ j s₀]) (fun _ => [()]) (Finset.empty_subset _)
    (fun _ _ => Finset.notMem_empty _) (List.nodup_finRange n)
  have hCeq : (∅ : Finset (Fin n)) ∪ ((List.finRange n).toFinset ∩ C₀ κ) = C₀ κ := by
    ext i; simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_inter,
      List.mem_toFinset, List.mem_finRange, true_and]
  rw [hCeq] at hO hS
  let sInit : UC.AdaptiveRouterState ((UC.composeAdaptive (P.toHybrid Unit Unit)
      (trivialUnitSub n)).machine κ).State (UC.AdaptiveHybridView View Unit) n :=
    ⟨(UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).applyInitialCorruptions
        κ (C₀ κ) ⟨⟨s₀, ∅, fun j => [P.view κ j s₀]⟩, ⟨(), ∅, fun _ => [()]⟩⟩,
      C₀ κ, fun j => [(UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).view κ j
        ((UC.composeAdaptive (P.toHybrid Unit Unit) (trivialUnitSub n)).applyInitialCorruptions
          κ (C₀ κ) ⟨⟨s₀, ∅, fun j => [P.view κ j s₀]⟩, ⟨(), ∅, fun _ => [()]⟩⟩)]⟩
  have hstep := runFrom_toHybrid_trivialUnitSub_eq mode (C₀ κ) P hmem party net dV κ (Z κ z)
    sInit hO hS
  have hIn' : sInit.inner.outer.inner = P.applyInitialCorruptions κ (C₀ κ) s₀ := hIn
  have htr : (fun j => List.map (fun v : UC.AdaptiveHybridView View Unit => v.outer.current)
      (sInit.trace j)) = fun j => [P.view κ j (P.applyInitialCorruptions κ (C₀ κ) s₀)] := by
    funext j; exact congrArg (fun a => [P.view κ j a]) hIn'
  exact hstep.trans (congrArg (fun x => Prod.fst <$> (UC.adaptiveRouter mode P κ (C₀ κ)).runFrom
    (Z κ z) x) (congrArg₂ (fun a t => UC.AdaptiveRouterState.mk a (C₀ κ) t) hIn' htr))

/-- Closed `IsPPT encBool` execution law for `UC.adaptiveRouter mode P κ (C₀ κ)` on any
`IsErasingRouterPPT` protocol `P` (covering both `.erasing` and `.nonErasing` per-party write-once
protocols) under `AdaptiveHasPolyRequestCost`, without needing `AdaptiveProtocol.IsPPT`. -/
theorem isPPT_run_adaptiveRouter_of_erasingRouter_requestCost
    {n : ℕ} {I O NQ NR View : Type} (mode : UC.CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {party : UC.WordPort (Fin n × I) (Option O)} {net : UC.WordPort NQ NR}
    {encV : View ↪ List Bool} (dV : Decoder encV)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {P : UC.AdaptiveProtocol n I O NQ NR View} (hP : P.IsErasingRouterPPT party net encV)
    {Z : UC.AdaptiveEnvironment n I O (UC.AdaptiveNetQ n I NQ) (UC.AdaptiveNetR O NR View)}
    (hZ : Z.IsPPT party (party.adaptiveNet net dV))
    (hrc : AdaptiveHasPolyRequestCost party (party.adaptiveNet net dV) Z) :
    IsPPT encBool (fun κ z => (UC.adaptiveRouter mode P κ (C₀ κ)).run (Z κ z)) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt (party.queryDecoder.decode []).1.pos⟩
  let pm := routerLiftPortMap (n := n) party net dV
  let sP : UC.WordPort (Fin n × Unit) (Option Unit) := uPort.party
  let Z' : UC.AdaptiveEnvironment n I O (UC.AdaptiveNetQ n I (NQ ⊕ UC.RoutedNetQ n Unit Unit))
      (UC.AdaptiveNetR O (NR ⊕ UC.RoutedNetR Unit Unit) (UC.AdaptiveHybridView View Unit)) :=
    fun κ z => pm.adapt (Z κ z)
  have hZ' : Z'.IsPPT party (UC.adaptiveOuterNetPort party net sP uPort dV .unit) := by
    let k := (party.reply none).length + 4
    have hZshift : IsOraclePPTOn (Operation := (UC.WordInterface.adaptiveExec party
        (party.adaptiveNet net dV)).Channel) UC.encEnvParam encBool
        (fun e => ProbOracleComp.lowerWith (UC.WordInterface.adaptiveExec party
          (party.adaptiveNet net dV)) (e.replyBound + k) (Z e.secParam e.aux)) :=
      hZ.preprocess (by realize_ppt : ComputableInPolyTime (fun e : UC.EnvParam =>
        ({ secParam := e.secParam, aux := e.aux, replyBound := e.replyBound + k } : UC.EnvParam))
        UC.encEnvParam UC.encEnvParam)
    exact UC.WordInterface.isOraclePPTOn_lowerWith_adapt pm hZshift (by realize_ppt) fun e c w => by
      dsimp only [pm, routerLiftPortMap]
      have h1 := length_routerProjWord_le (party.reply none) c (List.take e.replyBound w)
      have h2 := List.length_take_le e.replyBound w
      omega
  have hrc' : AdaptiveHasPolyRequestCost party
      (UC.adaptiveOuterNetPort party net sP uPort dV .unit) Z' := by
    obtain ⟨B, hB, hZB⟩ := hrc
    refine ⟨fun x => B x * 4, by realize_ppt, fun κ z => ?_⟩
    have hmul : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) fun q =>
          ((UC.WordInterface.adaptiveExec party (party.adaptiveNet net dV)).request q).length * 4 +
            4) (Z κ z) (B (κ, z) * 4) :=
      (hZB κ z).mul_of_le (c := 4)
        (cost' := Sum.elim (fun _ => 0) fun q =>
          ((UC.WordInterface.adaptiveExec party (party.adaptiveNet net dV)).request q).length * 4 +
            4) (by
          rintro (_ | q)
          · exact Nat.zero_le _
          · simp only [Sum.elim_inr, UC.WordInterface.requestCost]; omega)
    dsimp only [Z']
    rw [UC.WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact hmul.interpret fun
      | .inl _ => .query _
      | .inr q => ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (by
          rcases q with (⟨_, _⟩ | _) | (⟨_, _⟩ | _ | _) <;>
            simp only [Sum.elim_inl, Sum.elim_inr, UC.WordInterface.requestCost,
              UC.WordInterface.adaptiveExec, UC.WordInterface.sum, UC.WordInterface.net,
              UC.WordInterface.adaptiveParty, pm, routerLiftPortMap, routerLiftQ,
              UC.adaptiveOuterNetPort, UC.WordPort.adaptiveNet, UC.WordPort.ofEquiv,
              UC.WordPort.sum, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              Equiv.coe_fn_mk, encSum_inl, encSum_inr, List.length_cons] <;>
            omega)
  have hcap := adaptiveParentCap_of_requestCost mode hC₀ dV .unit hparty
    (toHybrid_isErasingRouterPPT hP sP) hrc'
  have hAbs := hZ'.absorbAdaptiveHybrid_of_erasingRouter mode hC₀ .unit hparty
    (toHybrid_isErasingRouterPPT hP sP) hcap
  have hRun := UC.isPPT_run_adaptiveRouter_of_reachable mode hC₀
    (UC.WordPort.computable_partyIndex uPort) (trivialUnitSub_isPPT n) hAbs
    ((trivialUnitSub_reachable n).replyCapOn_router .unit rfl mode C₀ _)
  exact hRun.congr fun κ z => congrArg ProbComp.eval
    (run_toHybrid_trivialUnitSub mode C₀ P hP.1 party net dV Z κ z)

end ErasingRouterPPT

end Cslib.Crypto.Protocols.UC.TypedPush
