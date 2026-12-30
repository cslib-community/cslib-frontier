/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped adaptive-vs-static UC separations

Original library infrastructure (no cited theorem) toward #6043, #8377, and #10521: companion to
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut` establishing two execution-capped
computational separations inside the fixed-`n`, pull-only, single-session snapshot corruption
router (no equivalence to Canetti's ITM UC model [Canetti2020] or ordinary static `UC.exec`).

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_static_steadyExecCut_sep`,
  `Cslib.Crypto.Protocols.UC.Computational.not_adaptiveEmulatesOn_adaptive_sep`: `1`-party
  `Bool`-view `.erasing` separation on `staticVsAdaptReal` vs. `staticVsAdaptIdeal` (matched
  `.static` `steadyExecCut` emulation over every control port, vs. exact `1 / 2` adaptive advantage
  refuting `steadyExecCut` to `all` and `AdaptiveBoundedEmulation .adaptive`).
* `Cslib.Crypto.Protocols.UC.Computational`
  (`exists_unitErasing_adaptiveBoundedEmulation_static_not_adaptive`): `2`-party `Unit`-view
  `.erasing` separation with `0`-error static `AdaptiveBoundedEmulation` over every control port
  and exact adaptive advantage `1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.4 and 7.1: background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bPort : WordPort Unit Bool := WordPort.ofDecoder Decoder.unit Decoder.bool

/-! ### 1. Execution-capped 1-party `Bool`-view separation (`1 / 2` advantage) -/

section BoolViewSep

private abbrev p1 : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uPort
private noncomputable abbrev aNet1 :
    WordPort (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) :=
  WordPort.adaptiveNet p1 uPort Decoder.bool

private def staticSepSim (C₀ : ℕ → Finset (Fin 1)) :
    AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) where
  initial := C₀
  machine κ := {
    State := Bool
    init := pure false
    handle
      | .party _ _, flag =>
        pure (.party none, if (0 : Fin 1) ∈ C₀ κ then true else flag)
      | .corrupt _, flag =>
        if (0 : Fin 1) ∈ C₀ κ then
          pure (.corrupt (some { current := flag, history := none }), flag)
        else pure (.corrupt none, flag)
      | .net _, flag => pure (.net (), flag) }

private theorem staticVsAdaptReal_reachable :
    staticVsAdaptReal.IsReachableReplyBounded p1 uPort encBool :=
  .of_isReplyBounded staticVsAdaptReal.onCorrupt
    ⟨fun _ => (p1.reply none).length, .const _, fun _ q _ _ hx => by
      rcases q with _ | _ <;>
        supp_cases hx [staticVsAdaptReal, StateT.run, ProbOracleComp.lowerWith_pure]
      · exact le_rfl
      · exact Nat.zero_le _⟩ (.const 1) fun _ _ _ => le_rfl

private theorem staticVsAdaptIdeal_reachable :
    staticVsAdaptIdeal.IsReachableReplyBounded p1 uPort encBool :=
  .of_isReplyBounded staticVsAdaptIdeal.onCorrupt
    ⟨fun _ => (p1.reply none).length, .const _, fun _ q _ _ hx => by
      rcases q with _ | _ <;>
        supp_cases hx [staticVsAdaptIdeal, StateT.run, ProbOracleComp.lowerWith_pure]
      · exact le_rfl
      · exact Nat.zero_le _⟩ (.const 1) fun _ _ _ => le_rfl

private noncomputable def staticSepMaxRep : ℕ :=
  (aNet1.reply (.party none)).length +
    (aNet1.reply (.corrupt (some { current := false, history := none }))).length +
    (aNet1.reply (.corrupt (some { current := true, history := none }))).length +
    (aNet1.reply (.corrupt none)).length + (aNet1.reply (.net ())).length

private theorem staticSepSim_isPPT {C₀ : ℕ → Finset (Fin 1)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 1)))) :
    (staticSepSim C₀).IsPPT aNet1 aNet1 := by
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (WordInterface.net aNet1).Channel) encBits
  let evalH : PPTParam 0 × ((WordInterface.net aNet1).Channel × List Bool) × List Bool →
      List Bool × List Bool := fun ⟨p, ⟨_, w⟩, st⟩ =>
    let flag := Decoder.bool.decode st
    let has0 := decide ((0 : Fin 1) ∈ C₀ p.secParam)
    if !w.headD false then (aNet1.reply (.party none), [if has0 then true else flag])
    else if !w.tail.headD false then
      (if has0 then aNet1.reply (.corrupt (some { current := flag, history := none }))
       else aNet1.reply (.corrupt none), [flag])
    else (aNet1.reply (.net ()), [flag])
  have hh : ComputableInPolyTime evalH EIn (encProd encBits encBits) := by
    realize_ppt [evalH, EIn, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bool
    init := (ComputableInPolyTime.const [false]).isPPTOn.congr fun _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bool
    growth := fun _ _ => 1, growth_poly := .const 1
    handle := hh.isOraclePPTOn.of_eq fun ⟨p, ⟨ch, w⟩, st⟩ => by
      dsimp only [wordHandle, staticSepSim, StateT.run, evalH, WordInterface.net,
        WordCodec.ofDecoder]
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;>
        by_cases h0 : (0 : Fin 1) ∈ C₀ p.secParam <;>
        (simp [h0, aNet1, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder,
          Decoder.mapEquiv, Decoder.map, Decoder.sum, ProbOracleComp.lowerWith_pure, encBool];
         rfl)
    preserve := fun _ _ _ _ hx => by
      obtain ⟨⟨_, b⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      change ([b]).length ≤ _
      simp }⟩

private theorem staticSepSim_isReplyBounded (C₀ : ℕ → Finset (Fin 1)) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => (staticSepSim C₀).machine κ)
      (WordInterface.net aNet1) (WordInterface.net aNet1) :=
  ⟨fun _ => staticSepMaxRep, .const _, fun p q flag _ hx => by
    cases q with
    | party _ _ =>
      supp_cases hx [staticSepSim, StateT.run, ProbOracleComp.lowerWith_pure]
      dsimp only [WordInterface.net, staticSepMaxRep]
      omega
    | corrupt _ =>
      dsimp only [staticSepSim, StateT.run] at hx
      by_cases h0 : (0 : Fin 1) ∈ C₀ p.secParam <;>
        simp only [h0, ↓reduceIte] at hx <;>
        supp_cases hx [ProbOracleComp.lowerWith_pure] <;>
        dsimp only [WordInterface.net, staticSepMaxRep]
      · cases flag <;> omega
      · omega
    | net _ =>
      supp_cases hx [staticSepSim, StateT.run, ProbOracleComp.lowerWith_pure]
      dsimp only [WordInterface.net, staticSepMaxRep]
      omega⟩

private theorem adaptiveExec_static_dummy_sep_eq (C₀ : ℕ → Finset (Fin 1))
    (Z : AdaptiveEnvironment 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec .static staticVsAdaptReal (adaptiveDummyAdversary C₀ Unit Unit) Z κ z =
      adaptiveExec .static staticVsAdaptIdeal (staticSepSim C₀) Z κ z := by
  rw [adaptiveExec_dummyAdversary]
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  uc_norm [adaptiveRouter, staticVsAdaptReal, staticVsAdaptIdeal, staticSepSim,
    AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
    List.foldl_cons, List.map_nil, List.foldl_nil, ite_self, sample_adaptiveExecMachine_init,
    map_eq_pure_bind]
  refine Machine.runFrom_intertwine (adaptiveRouter .static staticVsAdaptReal κ (C₀ κ))
    (adaptiveExecMachine .static staticVsAdaptIdeal (staticSepSim C₀) κ) (fun _ => True)
    (fun rs₁ x₂ => rs₁.corrupted = C₀ κ ∧ x₂.2.corrupted = C₀ κ ∧
      ((0 : Fin 1) ∈ C₀ κ → rs₁.inner = x₂.1))
    (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    _ (false, _) ⟨rfl, rfl, fun _ => rfl⟩ (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ _ => rfl) fun q rs₁ ⟨flag, rs₂⟩ _ _ _ ⟨hc1, hc2, hfl⟩ hcont => ?_
  rcases q with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | _)
  · obtain rfl := Fin.eq_zero i
    uc_norm! [adaptiveExecMachine_handle_inl_party]
    by_cases h0 : (0 : Fin 1) ∈ C₀ κ <;>
      uc_norm [adaptiveRouter, staticVsAdaptReal, staticVsAdaptIdeal, StateT.run, hc1 ▸ h0,
        hc2 ▸ h0, ↓reduceIte]
    · exact hcont none _ _ ⟨hc1, hc2, hfl⟩
    · exact hcont none _ _ ⟨hc1, hc2, fun hc => absurd hc h0⟩
  · dsimp only at hc2
    uc_norm! [adaptiveExecMachine_handle_inl_status]
    uc_norm [adaptiveRouter, StateT.run, hc1, hc2]
    exact hcont (C₀ κ) _ _ ⟨hc1, hc2, hfl⟩
  · obtain rfl := Fin.eq_zero i
    by_cases h0 : (0 : Fin 1) ∈ C₀ κ <;>
      uc_norm [adaptiveExecMachine, adaptiveRouter, liftAdaptiveAdversary, Machine.comp,
        Machine.liftRight, staticVsAdaptReal, staticVsAdaptIdeal, staticSepSim, StateT.run,
        hc1 ▸ h0, h0, ↓reduceIte]
    · exact hcont (.party none) _ _ ⟨hc1, hc2, fun _ => rfl⟩
    · exact hcont (.party none) _ _ ⟨hc1, hc2, fun hc => absurd hc h0⟩
  · obtain rfl := Fin.eq_zero i
    by_cases h0 : (0 : Fin 1) ∈ C₀ κ <;>
      uc_norm [adaptiveExecMachine, adaptiveRouter, liftAdaptiveAdversary, Machine.comp,
        Machine.liftRight, staticVsAdaptReal, staticVsAdaptIdeal, staticSepSim,
        AdaptiveProtocol.corruptionReport, StateT.run, hc1 ▸ h0, h0, ↓reduceIte]
    · rw [hfl h0]
      exact hcont (.corrupt (some { current := flag, history := none })) _ _ ⟨hc1, hc2, hfl⟩
    · exact hcont (.corrupt none) _ _ ⟨hc1, hc2, fun hc => absurd hc h0⟩
  · uc_norm [adaptiveExecMachine, adaptiveRouter, liftAdaptiveAdversary, Machine.comp,
      Machine.liftRight, staticVsAdaptReal, staticVsAdaptIdeal, staticSepSim, StateT.run]
    exact hcont (.net ()) _ _ ⟨hc1, hc2, hfl⟩

/-- Execution-capped computational `.static` emulation for `staticVsAdaptReal` vs.
`staticVsAdaptIdeal` over **every** control port `ctrl` (at `steadyExecCut → execCut` with zero
distinguishing error). -/
theorem adaptiveEmulatesOn_static_steadyExecCut_sep {Q R : Type} (ctrl : WordPort Q R) :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
    AdaptiveEmulatesOn .static pP ctrl
      (AdaptiveProfile.steadyExecCut .static pP uP Decoder.bool ctrl staticVsAdaptReal)
      (AdaptiveProfile.execCut .static pP uP Decoder.bool ctrl staticVsAdaptIdeal)
      staticVsAdaptReal staticVsAdaptIdeal :=
  (adaptiveEmulatesOn_steady_execCut_iff_dummy .static p1 uPort Decoder.bool uPort Decoder.bool
    staticVsAdaptReal staticVsAdaptIdeal).mpr (fun C₀ hC₀ =>
      ⟨staticSepSim C₀, ⟨staticSepSim_isPPT hC₀, hC₀⟩,
        fun Z ⟨hZ, _, _⟩ => ⟨hZ,
          ((staticSepSim_isReplyBounded C₀).isReachableReplyBounded.liftRight
            (WordInterface.adaptiveParty p1)).replyCapOn Z ∅,
          staticVsAdaptIdeal_reachable.replyCapOn_router Decoder.bool rfl .static C₀ _⟩,
        fun Z _ => Close.of_eval_eq fun κ z =>
          congrArg ProbComp.eval (adaptiveExec_static_dummy_sep_eq C₀ Z κ z)⟩) Q R ctrl

private theorem sepAdaptEnv_isPPT : sepAdaptEnv.IsPPT p1 aNet1 := by
  let iE := WordInterface.adaptiveExec p1 aNet1
  let ext : List Bool → Bool := fun w =>
    w.headD false && !w.tail.headD false && w.tail.tail.headD false &&
      w.tail.tail.tail.tail.headD false
  let corQ : ProbOracleComp (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
      (AdaptiveNetR Unit Unit Bool)) (AdaptiveNetR Unit Unit Bool) :=
    ProbOracleComp.query (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
      (AdaptiveNetR Unit Unit Bool)) (.inr (.corrupt 0))
  let body (b : Bool) :=
    if !b then ProbOracleComp.query (.inl (.party 0 ())) >>= fun _ =>
      corQ >>= fun rep => pure (match rep with | .corrupt (some r) => r.current | _ => false)
    else corQ >>= fun rep => pure (!(match rep with | .corrupt (some r) => r.current | _ => false))
  have hcor : IsOraclePPTOn (encProd encEnvParam encBool) encBool fun p =>
      ProbOracleComp.lowerWith iE p.1.replyBound (corQ >>= fun rep =>
        pure (if !p.2 then match rep with | .corrupt (some r) => r.current | _ => false
              else !(match rep with | .corrupt (some r) => r.current | _ => false))) := by
    have hq := iE.isOraclePPTOn_lowerWith_query (input := encProd encEnvParam encBool)
      (query := fun _ => .inr (.corrupt 0)) (limit := fun p => p.1.replyBound)
      (.const (iE.channel (.inr (.corrupt 0)))) (.const (iE.request (.inr (.corrupt 0))))
      (by realize_ppt)
    refine (hq.map_with (f := fun (p : EnvParam × Bool) (w : List Bool) =>
        if !p.2 then ext w else !ext w) (by realize_ppt [ext])).of_eq fun ⟨e, b⟩ => ?_
    simp only [corQ, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
      map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext (rep : AdaptiveNetR Unit Unit Bool)
    have hext : ext (aNet1.reply rep) =
        match rep with | .corrupt (some r) => r.current | _ => false := by
      rcases rep with _ | (_ | ⟨_ | _, _⟩) | _ <;> rfl
    change pure (if !b then ext (aNet1.reply rep) else !ext (aNet1.reply rep)) = _
    rw [hext]
  have hp0 : IsOraclePPTOn (encProd encEnvParam encBool) encBool fun p =>
      ProbOracleComp.lowerWith iE p.1.replyBound (body p.2) := by
    have htrue := iE.isOraclePPTOn_lowerWith_queryIgnore (ea := encProd encEnvParam encBool)
      (fun _ => .inl (.party 0 ())) (.const (iE.channel (.inl (.party 0 ()))))
      (.const (iE.request (.inl (.party 0 ())))) (lim := fun p => p.1.replyBound) (by realize_ppt)
      hcor
    refine (IsOraclePPTOn.cond (show ComputableInPolyTime (fun p : EnvParam × Bool => !p.2)
        (encProd encEnvParam encBool) encBool by realize_ppt) htrue hcor).of_eq
      fun ⟨_, b⟩ => by cases b <;> rfl
  refine ((isPPTOn_uniform_bool encEnvParam).isOraclePPTOn.bind_with
      (second := fun e b => ProbOracleComp.lowerWith iE e.replyBound (body b)) hp0).congr
    fun e _ o t => ?_
  dsimp only [sepAdaptEnv, body, corQ]
  rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
  have hev : (ProbComp.uniform Bool).eval =
      (ProbComp.unifFin 1).eval.map (fun u : Fin 2 => decide (u ≠ 0)) := by
    ext b
    rw [ProbComp.eval_uniform, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype,
      Fin.sum_univ_two]
    cases b <;> simp [Probability.PMF.uniformOfFintype_apply]
  rw [hev, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun u => by fin_cases u <;> rfl)

/-- Execution-capped computational `.adaptive` impossibility on `staticVsAdaptReal` vs.
`staticVsAdaptIdeal`: refutes `AdaptiveEmulatesOn .adaptive` even from `steadyExecCut` to `all`
(hence also `execCut` to `execCut` and `AdaptiveBoundedEmulation .adaptive`), strictly separating
`.static` and `.adaptive` execution-capped emulation together with
`adaptiveEmulatesOn_static_steadyExecCut_sep`. -/
theorem not_adaptiveEmulatesOn_adaptive_sep :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
    let aNet := WordPort.adaptiveNet pP uP Decoder.bool
    ¬ AdaptiveEmulatesOn .adaptive pP aNet
        (AdaptiveProfile.steadyExecCut .adaptive pP uP Decoder.bool aNet staticVsAdaptReal)
        (AdaptiveProfile.all aNet) staticVsAdaptReal staticVsAdaptIdeal ∧
      ¬ AdaptiveBoundedEmulation .adaptive pP aNet uP Decoder.bool uP Decoder.bool
        staticVsAdaptReal staticVsAdaptIdeal := by
  have hnot : ¬ AdaptiveEmulatesOn .adaptive p1 aNet1
      (AdaptiveProfile.steadyExecCut .adaptive p1 uPort Decoder.bool aNet1 staticVsAdaptReal)
      (AdaptiveProfile.all aNet1) staticVsAdaptReal staticVsAdaptIdeal := by
    intro hem
    let D := adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Unit) (View := Bool)
      (fun _ => ∅) Unit Unit
    obtain ⟨S, w⟩ := hem D ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 _⟩
    have hcl := w.close sepAdaptEnv
      ⟨sepAdaptEnv_isPPT, adaptiveAdversaryCap_dummy p1 aNet1 _ sepAdaptEnv,
        staticVsAdaptReal_reachable.replyCapOn_router Decoder.bool rfl .adaptive _ _⟩
      _ (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
      ((congrArg Negligible (funext fun κ => ?_)).mpr hcl)
    simpa [D, sampled, ProbComp.eval_pure, PMF.pure_bind, adaptiveAdvantage,
      adaptiveExec_dummyAdversary] using (adaptiveAdvantage_sepAdapt_eq_half S κ []).symm
  exact ⟨hnot, fun hb => hnot (hb.emulates.mono (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
    (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => ⟨h.1, trivial⟩))⟩

end BoolViewSep

/-! ### 2. Execution-capped 2-party `Unit`-view `.erasing` separation (`= 1` advantage) -/

section UnitViewSep

private abbrev p2 : WordPort (Fin 2 × Unit) (Option Bool) := WordPort.party bPort
private noncomputable abbrev aNet2 :
    WordPort (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit) :=
  WordPort.adaptiveNet p2 uPort Decoder.unit

private def unitLeakReal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Bool × Bool
    init := pure (false, false)
    handle
      | .inl (0, ()), (_, leaked) => pure (none, (true, leaked))
      | .inl (1, ()), (act0, leaked) => pure (some leaked, (act0, leaked))
      | .inr (), s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ i s := if i = 0 then (s.1, s.1) else s
  memory := .erasing

private def unitLeakIdeal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .inl (0, ()), _ => pure (none, ())
      | .inl (1, ()), _ => pure (some false, ())
      | .inr (), _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def unitLeakEnv :
    AdaptiveEnvironment 2 Unit Bool (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit)) (.inl (.party 0 ()))
    let _ ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit)) (.inr (.corrupt 0))
    let out : Option Bool ← ProbOracleComp.query
      (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit)) (.inl (.party 1 ()))
    pure (out == some true)

private theorem unitLeakReal_isPPT : unitLeakReal.IsPPT p2 uPort Decoder.unit := by
  let dSt := Decoder.finite (Bool × Bool)
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (Unit ⊕ Unit)) encBits
  let br : Unit ⊕ Unit → PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool →
      List Bool × List Bool
    | .inl (), ⟨_, ⟨_, w⟩, stW⟩ =>
        let st := dSt.decode stW
        if (p2.queryDecoder.decode w).1 = 0 then (p2.reply none, encFinite (Bool × Bool)
          (true, st.2))
        else (p2.reply (some st.2), encFinite (Bool × Bool) st)
    | .inr (), ⟨_, _, stW⟩ => ([], encFinite (Bool × Bool) (dSt.decode stW))
  have hh : ComputableInPolyTime (fun ⟨p, ⟨ch, w⟩, st⟩ => br ch (p, (ch, w), st)) EIn
      (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch) (branch := br) (by realize_ppt [EIn, encHandlerCall]) fun
        | .inl () => by
          have := p2.queryDecoder.computableInPolyTime
          realize_ppt [br, dSt, EIn, encHandlerCall]
        | .inr () => by realize_ppt [br, dSt, EIn, encHandlerCall]
  exact ⟨{
    machine := {
      codec := fun _ _ => WordCodec.ofDecoder dSt
      init := (ComputableInPolyTime.const (encFinite (Bool × Bool) (false, false))).isPPTOn.congr
        fun _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder dSt
      growth := fun _ _ => Nat.card (Bool × Bool), growth_poly := .const _
      handle := hh.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, w⟩, st⟩ => by
        rcases ch with ⟨⟩ | ⟨⟩
        · dsimp only [wordHandle, unitLeakReal, StateT.run, br, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, WordCodec.ofDecoder]
          rcases hq : p2.queryDecoder.decode w with ⟨i, ⟨⟩⟩
          fin_cases i <;> simp [ProbOracleComp.lowerWith_pure]
        · rfl
      preserve := fun _ _ _ _ hx => by
        obtain ⟨⟨_, (s' : Bool × Bool)⟩, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        exact (length_encFinite_lt s').le.trans (Nat.le_add_left _ _) }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl
    onCorrupt_poly := by
      change ComputableInPolyTime (fun x : AdaptiveStateArg 2 =>
        let st := dSt.decode x.stateWord
        encFinite (Bool × Bool) (if x.party = 0 then (st.1, st.1) else st)) _ encBits
      realize_ppt [dSt]
    corruptGrowth := fun _ => Nat.card (Bool × Bool), corruptGrowth_poly := .const _
    corrupt_le := fun _ _ (s : Bool × Bool) =>
      (length_encFinite_lt (α := Bool × Bool) _).le.trans (Nat.le_add_left _ _) }⟩

private theorem unitLeakIdeal_isPPT : unitLeakIdeal.IsPPT p2 uPort Decoder.unit := by
  let EIn := encHandlerCall (encPPTParam 0) (encFinite (Unit ⊕ Unit)) encBits
  let br : Unit ⊕ Unit → PPTParam 0 × ((Unit ⊕ Unit) × List Bool) × List Bool →
      List Bool × List Bool
    | .inl (), ⟨_, ⟨_, w⟩, _⟩ =>
        (if (p2.queryDecoder.decode w).1 = 0 then p2.reply none
         else p2.reply (some false), [])
    | .inr (), _ => ([], [])
  have hh : ComputableInPolyTime (fun ⟨p, ⟨ch, w⟩, st⟩ => br ch (p, (ch, w), st)) EIn
      (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch) (branch := br) (by realize_ppt [EIn, encHandlerCall]) fun
        | .inl () => by
          have := p2.queryDecoder.computableInPolyTime
          realize_ppt [br, EIn, encHandlerCall]
        | .inr () => by realize_ppt [br, EIn, encHandlerCall]
  exact ⟨{
    machine := {
      codec := fun _ _ => WordCodec.ofDecoder Decoder.unit
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
      normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
      growth := fun _ _ => 0, growth_poly := .const 0
      handle := hh.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, w⟩, _⟩ => by
        rcases ch with ⟨⟩ | ⟨⟩
        · dsimp only [wordHandle, unitLeakIdeal, StateT.run, br, WordInterface.protocol,
            WordInterface.sum, WordInterface.net, WordCodec.ofDecoder]
          rcases hq : p2.queryDecoder.decode w with ⟨i, ⟨⟩⟩
          fin_cases i <;> simp [ProbOracleComp.lowerWith_pure]
        · rfl
      preserve := fun _ _ _ _ hx => by
        obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
        exact le_rfl }
    view_poly := .const (), viewBound := fun _ => 0, viewBound_poly := .const 0
    view_le := fun _ _ _ => le_rfl, onCorrupt_poly := .const []
    corruptGrowth := fun _ => 0, corruptGrowth_poly := .const 0
    corrupt_le := fun _ _ _ => le_rfl }⟩

private theorem unitLeakReal_reachable :
    unitLeakReal.IsReachableReplyBounded p2 uPort encUnit :=
  .of_isReplyBounded unitLeakReal.onCorrupt
    ⟨fun _ => (p2.reply none).length + (p2.reply (some false)).length +
        (p2.reply (some true)).length, .const _, fun _ q _ x _ => by
      rcases q with _ | _
      · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
        rcases x.1 with _ | b
        · omega
        · cases b <;> omega
      · exact Nat.zero_le _⟩ (.const 0) fun _ _ _ => le_rfl

private theorem unitLeakIdeal_reachable :
    unitLeakIdeal.IsReachableReplyBounded p2 uPort encUnit :=
  .of_isReplyBounded unitLeakIdeal.onCorrupt
    ⟨fun _ => (p2.reply none).length + (p2.reply (some false)).length, .const _,
      fun _ q _ _ hx => by
        rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
        · fin_cases i <;>
            supp_cases hx [unitLeakIdeal, StateT.run, ProbOracleComp.lowerWith_pure] <;>
            dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net] <;> omega
        · supp_cases hx [unitLeakIdeal, StateT.run, ProbOracleComp.lowerWith_pure]
          exact Nat.zero_le _⟩
    (.const 0) fun _ _ _ => le_rfl

private theorem adaptiveExec_static_unitLeak_eq {Q R : Type}
    (A : AdaptiveAdversary 2 Unit Bool Unit Unit Unit Q R)
    (Z : AdaptiveEnvironment 2 Unit Bool Q R) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static unitLeakReal A Z κ z = adaptiveExec .static unitLeakIdeal A Z κ z := by
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary,
    adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary]
  simp only [Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  uc_norm [adaptiveRouter, unitLeakReal, unitLeakIdeal, map_eq_pure_bind]
  have hinit : (unitLeakReal.applyInitialCorruptions κ (A.initial κ) (false, false)).2 = false := by
    simp [AdaptiveProtocol.applyInitialCorruptions, unitLeakReal, List.finRange_succ,
      List.finRange_zero]
  refine Machine.runFrom_intertwine (adaptiveRouter .static unitLeakReal κ (A.initial κ))
    (adaptiveRouter .static unitLeakIdeal κ (A.initial κ)) (fun _ => True)
    (fun r₁ r₂ => r₁.corrupted = r₂.corrupted ∧ r₁.inner.2 = false)
    (absorbAdaptiveAdversary A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) _ _ ⟨rfl, hinit⟩
    (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
    fun rq r₁ r₂ _ _ _ ⟨hC, hl⟩ hcont => ?_
  rcases hrin : r₁.inner with ⟨act0, leaked⟩
  have hlk : leaked = false := (congrArg Prod.snd hrin).symm.trans hl
  have hmem : (PartyMemory.erasing = PartyMemory.nonErasing) ↔ False := by decide
  rcases rq with (⟨i, ⟨⟩⟩ | _) | (⟨i, ⟨⟩⟩ | i | ⟨⟩)
  · fin_cases i <;>
      uc_norm [adaptiveRouter, unitLeakReal, unitLeakIdeal, StateT.run, hC, hrin, hlk] <;>
      split_ifs <;>
      uc_norm [AdaptiveProtocol.recordSnapshot] <;>
      exact hcont _ _ _ ⟨by first | rfl | exact hC, by first | rfl | exact hl⟩
  · uc_norm [adaptiveRouter, StateT.run, hC]
    exact hcont r₂.corrupted _ _ ⟨hC, hl⟩
  · fin_cases i <;>
      uc_norm [adaptiveRouter, unitLeakReal, unitLeakIdeal, StateT.run, hC, hrin, hlk] <;>
      split_ifs <;>
      uc_norm [AdaptiveProtocol.recordSnapshot] <;>
      exact hcont _ _ _ ⟨by first | rfl | exact hC, by first | rfl | exact hl⟩
  · by_cases hi : i ∈ r₂.corrupted <;>
      uc_norm [adaptiveRouter, unitLeakReal, unitLeakIdeal, AdaptiveProtocol.corruptionReport,
        StateT.run, hC, hi, hmem, ↓reduceIte] <;> exact hcont _ _ _ ⟨hC, hl⟩
  · uc_norm [adaptiveRouter, unitLeakReal, unitLeakIdeal, StateT.run, hrin, hlk]
    exact hcont (.net ()) _ _ ⟨hC, rfl⟩

private theorem unitLeakEnv_isPPT : unitLeakEnv.IsPPT p2 aNet2 := by
  let iE := WordInterface.adaptiveExec p2 aNet2
  have hlast : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (ProbOracleComp.query
          (spec := adaptiveExecSpec 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
            (AdaptiveNetR Bool Unit Unit)) (.inl (.party 1 ())) >>=
          fun (out : Option Bool) => pure (out == some true)) := by
    refine ((iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ => .inl (.party 1 ())) (limit := EnvParam.replyBound)
      (.const (iE.channel (.inl (.party 1 ())))) (.const (iE.request (.inl (.party 1 ()))))
      (by fun_prop)).map (f := fun w => decide (w = p2.reply (some true))) (by realize_ppt)).of_eq
      fun e => ?_
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext (out : Option Bool)
    change pure (decide (p2.reply out = p2.reply (some true))) = pure (out == some true)
    rw [decide_eq_decide.mpr p2.reply.injective.eq_iff]
    rcases out with _ | b
    · rfl
    · cases b <;> rfl
  exact iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inl (.party 0 ()))
    (.const (iE.channel (.inl (.party 0 ())))) (.const (iE.request (.inl (.party 0 ()))))
    (by fun_prop) (iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.corrupt 0))
      (.const (iE.channel (.inr (.corrupt 0)))) (.const (iE.request (.inr (.corrupt 0))))
      (by fun_prop) hlast)

/-- Execution-capped exact advantage `= 1` adaptive-vs-static separation for `Unit`-view `.erasing`
protocols: `AdaptiveBoundedEmulation .static` holds over every control port (with identity
simulator `S = A` and `0` error), yet in `.adaptive` mode a deterministic 3-query strict-PPT
environment achieves exact sampled distinguishing advantage `1` against every simulator `S`,
refuting `AdaptiveEmulatesOn .adaptive` even from `steadyExecCut` to `all`. -/
theorem exists_unitErasing_adaptiveBoundedEmulation_static_not_adaptive :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bP : WordPort Unit Bool := WordPort.ofDecoder Decoder.unit Decoder.bool
    let pP : WordPort (Fin 2 × Unit) (Option Bool) := WordPort.party bP
    let aNet := WordPort.adaptiveNet pP uP Decoder.unit
    ∃ (P Q : AdaptiveProtocol 2 Unit Bool Unit Unit Unit)
      (Z : AdaptiveEnvironment 2 Unit Bool (AdaptiveNetQ 2 Unit Unit)
        (AdaptiveNetR Bool Unit Unit)),
      P.memory = .erasing ∧ Q.memory = .erasing ∧
      P.IsPPT pP uP Decoder.unit ∧ Q.IsPPT pP uP Decoder.unit ∧
      (∀ {AdvQ AdvR : Type} (ctrl : WordPort AdvQ AdvR),
        AdaptiveBoundedEmulation .static pP ctrl uP Decoder.unit uP Decoder.unit P Q) ∧
      Z.IsPPT pP aNet ∧
      (∀ (S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit
          (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
        (draw : Sampler) (κ : ℕ),
        Game.advantage
          (sampled (adaptiveExec .adaptive P (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) Z)
            draw κ)
          (sampled (adaptiveExec .adaptive Q S Z) draw κ) = 1) ∧
      ¬ AdaptiveEmulatesOn .adaptive pP aNet
          (AdaptiveProfile.steadyExecCut .adaptive pP uP Decoder.unit aNet P)
          (AdaptiveProfile.all aNet) P Q ∧
      ¬ AdaptiveBoundedEmulation .adaptive pP aNet uP Decoder.unit uP Decoder.unit P Q := by
  have hadv : ∀ S draw κ,
      Game.advantage
        (sampled (adaptiveExec .adaptive unitLeakReal
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) unitLeakEnv) draw κ)
        (sampled (adaptiveExec .adaptive unitLeakIdeal S unitLeakEnv) draw κ) = 1 := fun S draw κ =>
    Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => by
      simp only [sampled, PMF.mem_support_bind_iff] at hb
      obtain ⟨z, _, hb⟩ := hb
      rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval] at hb
      uc_norm [adaptiveRouter, unitLeakReal, AdaptiveProtocol.applyInitialCorruptions,
        AdaptiveProtocol.corruptionReport, AdaptiveProtocol.recordSnapshot, unitLeakEnv,
        Finset.mem_insert, Finset.notMem_empty, or_self, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        StateT.run, List.finRange_succ, List.finRange_zero] at hb
      simpa using hb) (fun b hb => by
      simp only [sampled, PMF.mem_support_bind_iff] at hb
      obtain ⟨z, _, hb⟩ := hb
      uc_norm [adaptiveExec, Machine.eval_run_eq_bind_closeEval, unitLeakEnv] at hb
      supp_cases hb with ⟨_, _, _, _, ⟨_, _, rs⟩, _, ⟨out, _⟩, hout, rfl⟩
      uc_norm! [adaptiveExecMachine_handle_inl_party] at hout
      by_cases h1 : (1 : Fin 2) ∈ rs.corrupted <;>
        · uc_norm [unitLeakIdeal, StateT.run, h1, show (1 : Fin 2) ≠ 0 by decide,
            ↓reduceIte] at hout
          supp_cases hout
          rfl)
  have hnot : ¬ AdaptiveEmulatesOn .adaptive p2 aNet2
      (AdaptiveProfile.steadyExecCut .adaptive p2 uPort Decoder.unit aNet2 unitLeakReal)
      (AdaptiveProfile.all aNet2) unitLeakReal unitLeakIdeal := fun hem => by
    let D := adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    obtain ⟨S, w⟩ := hem D ⟨Machine.isPPTFamily_id _, .const ∅, steadyAdversaryAdmissible_dummy 0 _⟩
    have hcl := w.close unitLeakEnv
      ⟨unitLeakEnv_isPPT, adaptiveAdversaryCap_dummy p2 aNet2 _ unitLeakEnv,
        unitLeakReal_reachable.replyCapOn_router Decoder.unit rfl .adaptive _ _⟩
      _ (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    exact not_negligible_const one_ne_zero
      ((congrArg Negligible (funext fun κ => (hadv S _ κ).symm)).mpr hcl)
  refine ⟨unitLeakReal, unitLeakIdeal, unitLeakEnv, rfl, rfl, unitLeakReal_isPPT,
    unitLeakIdeal_isPPT, fun ctrl =>
      ⟨WordPort.computable_partyIndex bPort, unitLeakReal_isPPT, unitLeakIdeal_isPPT,
        fun A hA => ⟨A, hA, fun Z ⟨hZ', hcapA, _⟩ =>
          ⟨hZ', hcapA, unitLeakIdeal_reachable.replyCapOn_router Decoder.unit rfl .static _ _⟩,
          fun Z _ => Close.of_eval_eq fun κ z =>
            congrArg ProbComp.eval (adaptiveExec_static_unitLeak_eq A Z κ z)⟩⟩,
    unitLeakEnv_isPPT, hadv, hnot, fun hb => hnot (hb.emulates.mono (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
      (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => ⟨h.1, trivial⟩))⟩

end UnitViewSep

/-- Positive non-vacuity: `AdaptiveBoundedEmulation.static_of_adaptive` and
`AdaptiveBoundedEmulation.exists_efficient_exec` hold on the closed `.erasing`,
`IsReachableReplyBounded` protocol `unitLeakIdeal` with the strict-PPT tester `unitLeakEnv`. -/
private example :
    let D := adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    AdaptiveBoundedEmulation .static p2 aNet2 uPort Decoder.unit uPort Decoder.unit
      unitLeakIdeal unitLeakIdeal ∧
    ∃ S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit
        (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit),
      IsPPT encBool (fun κ z => adaptiveExec .static unitLeakIdeal D unitLeakEnv κ z) ∧
      IsPPT encBool (fun κ z => adaptiveExec .static unitLeakIdeal S unitLeakEnv κ z) ∧
      Close (adaptiveExec .static unitLeakIdeal D unitLeakEnv)
        (adaptiveExec .static unitLeakIdeal S unitLeakEnv) := by
  intro D
  have hAd : AdaptiveBoundedEmulation .adaptive p2 aNet2 uPort Decoder.unit uPort Decoder.unit
      unitLeakIdeal unitLeakIdeal :=
    ⟨WordPort.computable_partyIndex bPort, unitLeakIdeal_isPPT, unitLeakIdeal_isPPT,
      fun A hA => ⟨A, hA, fun _ h => h, fun _ _ => Close.of_eval_eq fun _ _ => rfl⟩⟩
  have hSt := hAd.static_of_adaptive rfl unitLeakIdeal_reachable
  obtain ⟨S, w, heff⟩ := hSt.exists_efficient_exec D ⟨Machine.isPPTFamily_id _, .const ∅⟩
  have hTests : (AdaptiveProfile.execCut .static p2 uPort Decoder.unit aNet2
      unitLeakIdeal).Tests p2 aNet2 D unitLeakEnv :=
    ⟨unitLeakEnv_isPPT, adaptiveAdversaryCap_dummy p2 aNet2 _ unitLeakEnv,
      unitLeakIdeal_reachable.replyCapOn_router Decoder.unit rfl .static _ _⟩
  exact ⟨hSt, S, (heff unitLeakEnv hTests).1, (heff unitLeakEnv hTests).2, w.close _ hTests⟩

end Cslib.Crypto.Protocols.UC.Computational
