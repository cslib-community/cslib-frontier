/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.IdealModelSteps
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Ideal Execution Model for `3HashSDHI` UC POPRF

This module lifts the ideal execution `(fpoprf, compSim poprfSim A)` onto the function-table
`StateT _ PMF` handler `idealFnHandler` (defined in `IdealModelSteps.lean`) parameterized by a
fixed sampled group description `d : F.Desc` and uniform simulated server key
`k : ZMod (F.order d)` for every static corruption set `C : Finset (Fin 2)`. Together with
`eval_exec_poprfReal_eq_realFn` (`Model.lean`), both real and ideal executions share the exact
outer sampling
`(gen κ).eval.bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k => ...` and
absorbed program `absorbAdversary C A Z κ z`.

`eval_exec_poprfIdeal_eq_idealFn` is an original state-representation lemma for the local typed
pull and programmable-RO model (not a result taken from the literature).

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_poprfIdeal_eq_idealFn`: universal function-table
  presentation of the ideal execution `(fpoprf, compSim poprfSim A)` for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, Feb 11, 2020
  revision): Sections 4.3.1–4.3.2 (dummy adversary and black-box simulation), cited as background
  for the ideal-model execution presented here in the local typed pull model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Per-step simulation of `simHandleRO` and `simHandleNet` -/

private theorem pmf_bind_pure_eq_map {α β : Type} (p : PMF α) (f : α → β) :
    (p.bind fun a => PMF.pure (f a)) = p.map f :=
  PMF.bind_pure_comp f p

private theorem evalTable_map_step {Param α : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (f : POPRFState Param) (hf : f.secParam = κ)
    (g : ℕ × POPRFState Param → α) (h : ℕ × (POPRFTableKey → Option ℕ) → α)
    (hgh : ∀ y tab, g (y, { f with table := tab }) = h (y, RandomOracle.ofList tab)) :
    (evalTable outBits key f).eval.map g =
      (stepTableFn outBits κ key (RandomOracle.ofList f.table)).map h := by
  have hev := congrArg (PMF.map h) (evalTable_map_ofList outBits κ key f hf)
  rw [PMF.map_comp] at hev
  refine Eq.trans ?_ hev
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (y, f') ha => ?_
  rcases _root_.Cslib.Crypto.Protocols.UC.POPRF.evalTable_mem_support
    outBits _ _ ha with ⟨tab', rfl⟩
  exact congrArg PMF.pure (hgh y tab')

private theorem toIdealFnCore_h2_cons (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (q : List Bool × List Bool × List Bool) (y : ℕ)
    (ul : List (List Bool)) (tab : List (POPRFTableKey × ℕ)) (sc cc : Bool) :
    toIdealFnCore F d { c with h2Cache := (q, y) :: c.h2Cache }
        { f with serverCorrupt := sc, clientCorrupt := cc, usedLog := ul, table := tab } =
      { toIdealFnCore F d c f with
        usedLog := ul, table := RandomOracle.ofList tab
        h2 := Function.update (toIdealFnCore F d c f).h2 q (some y) } := by
  simp only [toIdealFnCore, RandomOracle.ofList_cons]

private theorem runWith_simHandleRO_hashOut_corruptServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) (d : F.Desc) (x info u : List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    (hc : CoreInv F d c) (hlk : c.h2Cache.lookup (x, info, u) = none) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x info u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  have hlk' : (toIdealFnCore F c.desc c f).h2 (x, info, u) = none := by
    simp only [toIdealFnCore, RandomOracle.ofList, hlk]
  by_cases hu : F.isElem (c.desc, u) = true ∧ u ≠ F.encode c.desc 0
  · rw [simHandleRO_hashOut_corruptServer _ _ _ h01 hlk hu.1 hu.2]
    simp only [idealFnROStep, hlk', h01, ↓reduceIte, hu.1, bne_iff_ne.mpr hu.2, Bool.and_self]
    refine bind_simEnsureH1_map F gen outBits κ C c.desc x c f hc _ _ fun t c₁ hc₁ hh1 => ?_
    dsimp only
    have hh3eq : (toIdealFnCore F c.desc c₁ f).h3 = (toIdealFnCore F c.desc c f).h3 := by
      rw [hh1]
    rw [← hh3eq]
    refine bind_simEnsureH3_map F gen outBits κ C c.desc info c₁ f hc₁ _ _ fun m c₂ _ hh3 hmLt => ?_
    dsimp only
    have hh2eq :
        { toIdealFnCore F c.desc c f with
          h1 := (toIdealFnCore F c.desc c₁ f).h1
          h3 := (toIdealFnCore F c.desc c₂ f).h3 } = toIdealFnCore F c.desc c₂ f := by
      rw [hh3, hh1]
    rw [ZMod.val_natCast_of_lt hmLt]
    cases hcand : poprfCandidatePK F c.desc (.ofUnit t) m u with
    | none =>
      rw [hh2eq]
      exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f
    | some pk =>
      have hsc : decide ((0 : Fin 2) ∈ C) = true := decide_eq_true h01.1
      uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hf.2.2.1, hsc, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, runWith_norm]
      rw [pmf_bind_pure_eq_map]
      refine evalTable_map_step outBits κ { keyTag := some pk, info := info, input := x }
        f hf.1 _ _ fun y tab' => ?_
      refine Prod.ext rfl ?_
      have hcons := toIdealFnCore_h2_cons F c.desc c₂ f (x, info, u) y f.usedLog tab'
        f.serverCorrupt f.clientCorrupt
      rw [← hh2eq] at hcons
      exact hcons
  · have huf : (F.isElem (c.desc, u) && (u != F.encode c.desc 0)) = false := by
      cases hfe : F.isElem (c.desc, u) with
      | false => rfl
      | true =>
        have hEq : u = F.encode c.desc 0 := Classical.byContradiction fun hne => hu ⟨hfe, hne⟩
        simp only [hEq, bne_self_eq_false, Bool.and_false]
    rw [simHandleRO_hashOut_corruptServer_invalid _ _ _ h01 hlk huf]
    simp only [idealFnROStep, hlk', h01, ↓reduceIte, huf, Bool.false_eq_true]
    exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c f

private theorem runWith_simHandleRO_hashOut_corruptClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) (d : F.Desc) (x info u : List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    (hc : CoreInv F d c) (hlk : c.h2Cache.lookup (x, info, u) = none) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x info u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  have hlk' : (toIdealFnCore F c.desc c f).h2 (x, info, u) = none := by
    simp only [toIdealFnCore, RandomOracle.ofList, hlk]
  rw [simHandleRO_hashOut_corruptClient _ _ _ h10 hlk]
  simp only [idealFnROStep, hlk', h10.1, h10.2, not_true_eq_false, not_false_eq_true, and_self,
    ↓reduceIte]
  refine bind_simEnsureH1_map F gen outBits κ C c.desc x c f hc _ _ fun t c₁ hc₁ hh1 => ?_
  dsimp only
  have hh3eq : (toIdealFnCore F c.desc c₁ f).h3 = (toIdealFnCore F c.desc c f).h3 := by
    rw [hh1]
  rw [← hh3eq]
  refine bind_simEnsureH3_map F gen outBits κ C c.desc info c₁ f hc₁ _ _ fun m c₂ _ hh3 _ => ?_
  dsimp only
  have hh2eq :
      { toIdealFnCore F c.desc c f with
        h1 := (toIdealFnCore F c.desc c₁ f).h1
        h3 := (toIdealFnCore F c.desc c₂ f).h3 } = toIdealFnCore F c.desc c₂ f := by
    rw [hh3, hh1]
  rw [blindWord_ofUnit_encode, hh2eq]
  by_cases htv : ((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc)) != 0) = true
  · simp only [htv, ↓reduceIte]
    have hsmul : F.encode c.desc (t • F.generator c.desc) =
        F.encode c.desc ((t : ZMod (F.order c.desc)) • F.generator c.desc) := rfl
    rw [hsmul]
    by_cases hu : (u == F.smul (c.desc,
        (((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc)))⁻¹ :
          ZMod (F.order c.desc)).val,
        F.encode c.desc ((t : ZMod (F.order c.desc)) • F.generator c.desc))) = true
    · simp only [hu, ↓reduceIte]
      have hne10 : ((1 : Fin 2) = 0) = False := by decide
      by_cases hcnt : f.usedCount info < f.allowedCount info
      · have hcnt' : List.count info (toIdealFnCore F c.desc c f).usedLog <
            List.count info (toIdealFnCore F c.desc c f).allowedLog := hcnt
        simp only [queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inl_of_mem _ _ _ _ _ h10.2, fpoprfOnInput, hf.2.2.1, hf.2.2.2,
          decide_eq_false h10.1, decide_eq_true h10.2, hne10, ↓reduceIte, Bool.not_false,
          and_true, hcnt, hcnt', ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.map_bind]
        rw [pmf_bind_pure_eq_map]
        refine evalTable_map_step outBits κ { keyTag := none, info := info, input := x }
          { f with serverCorrupt := false, clientCorrupt := true, usedLog := info :: f.usedLog }
          hf.1 _ _ fun y tab' => ?_
        have hcons := toIdealFnCore_h2_cons F c.desc c₂ f (x, info, u) y (info :: f.usedLog) tab'
          false true
        rw [← hh2eq] at hcons
        exact Prod.ext rfl hcons
      · have hcnt' : ¬ List.count info (toIdealFnCore F c.desc c f).usedLog <
            List.count info (toIdealFnCore F c.desc c f).allowedLog := hcnt
        simp only [queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inl_of_mem _ _ _ _ _ h10.2, fpoprfOnInput, hf.2.2.1, hf.2.2.2,
          decide_eq_false h10.1, decide_eq_true h10.2, hne10, ↓reduceIte, Bool.not_false,
          hcnt, hcnt', and_false, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f
    · simp only [hu]
      exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f
  · simp only [htv, Bool.false_eq_true, ↓reduceIte]
    exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f

private theorem runWith_simHandleRO_hashOut (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x info u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases hlk : c.h2Cache.lookup (x, info, u) with
  | some y =>
    rw [simHandleRO_hashOut_of_some _ _ _ _ hlk, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk]
  | none =>
    have hlk' : (toIdealFnCore F c.desc c f).h2 (x, info, u) = none := by
      simp only [toIdealFnCore, RandomOracle.ofList, hlk]
    by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · exact runWith_simHandleRO_hashOut_corruptServer F gen outBits κ h01 c.desc x info u c f hf
        hc hlk
    · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
      · exact runWith_simHandleRO_hashOut_corruptClient F gen outBits κ h10 c.desc x info u c f hf
          hc hlk
      · rw [simHandleRO_hashOut_fresh _ _ _ h01 h10 hlk]
        simp only [idealFnROStep, hlk', h01, h10, ↓reduceIte]
        exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c f

private theorem runWith_simHandleRO (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C roQ c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) roQ
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup]
    dsimp only [idealFnROStep]
    split_ifs with hd
    · refine bind_simEnsureH1_map F gen outBits κ C c.desc x c f hc _ _ fun t c₁ _ hh1 => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      rw [hh1, blindWord_ofUnit_encode]
      rfl
    · exact runWith_simHandleROOther F gen outBits κ C c.desc (.hashGroup d' x) c f rfl
  | hashInfo d' info =>
    rw [simHandleRO_hashInfo]
    dsimp only [idealFnROStep]
    split_ifs with hd
    · refine bind_simEnsureH3_map F gen outBits κ C c.desc info c f hc _ _
        fun m c₁ _ hh3 hmLt => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      rw [hh3, ZMod.val_natCast_of_lt hmLt]
    · exact runWith_simHandleROOther F gen outBits κ C c.desc (.hashInfo d' info) c f rfl
  | hashChal d' y b a t1 t2 =>
    rw [simHandleRO_hashChal]
    dsimp only [idealFnROStep]
    split_ifs with hd
    · refine bind_simEnsureHChal_map F gen outBits κ C c.desc (y, b, a, t1, t2) c f hc _ _
        fun ch c₁ _ hhCh hcLt => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      rw [hhCh, ZMod.val_natCast_of_lt hcLt]
    · exact runWith_simHandleROOther F gen outBits κ C c.desc (.hashChal d' y b a t1 t2) c f rfl
  | hashOut x info u =>
    exact runWith_simHandleRO_hashOut F gen outBits κ C c.desc x info u c f hf hc

private theorem runWith_simHandleNet_deliverToServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (info a : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleNet F C f.toStatus (.deliverToServer info a) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) (.deliverToServer info a)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  dsimp only [simHandleNet, idealFnNetStep, toIdealFnCore, POPRFState.toStatus]
  have hbl :
      (c.simBlinded.map fun (info, _, blindedMsg) =>
        ({ info := info, blindedMsg := blindedMsg } : POPRFBlindedReq)) =
      ((c.simBlinded.map fun (info, sc, msg) =>
          ({ info := info, blind := decodeUnit F c.desc sc, blindedMsg := msg } :
            IdealBlinded F c.desc)).map fun sb =>
        ({ info := sb.info, blindedMsg := sb.blindedMsg } : POPRFBlindedReq)) := by
    cases c.simBlinded <;> rfl
  rw [← hbl]
  by_cases hallow : allowDeliverToServer F C c.desc f.committedKey c.simUsedLog f.allowedLog
      c.simResp
      (c.simBlinded.map fun (info, _, blindedMsg) =>
        { info := info, blindedMsg := blindedMsg }) info a
  · simp only [hallow, ↓reduceIte]
    refine bind_simEnsureH3_map F gen outBits κ C c.desc info c f hc _ _ fun m c₁ hc₁ hh3 _ => ?_
    dsimp only
    rw [hh3]
    by_cases ht : ((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc)) == 0) = true
    · simp only [ht, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      rw [hh3]
      simp only [toIdealFnCore]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_sample_bind,
        ProbComp.eval_uniform, PMF.map_bind]
      have hhChEq : (toIdealFnCore F c.desc c₁ f).hChal =
          (fun key => Option.map Nat.cast (RandomOracle.ofList c.hChalCache key)) := by
        rw [hh3]
        rfl
      rw [← hhChEq]
      refine congrArg (PMF.bind _) (funext fun w => ?_)
      refine bind_simEnsureHChal_map F gen outBits κ C c.desc _ c₁ f hc₁ _ _
        fun ch c₂ _ hhCh hcLt => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      have hc2eq : toIdealFnCore F c.desc c₂ f =
          { toIdealFnCore F c.desc c f with
            h3 := (toIdealFnCore F c.desc c₁ f).h3,
            hChal := (toIdealFnCore F c.desc c₂ f).hChal } := by
        rw [hhCh, hh3]
      rw [ZMod.val_natCast_of_lt hcLt]
      refine congrArg (fun s => PMF.pure (POPRFNetR.ack, s)) ?_
      have hupd : ∀ sr, toIdealFnCore F c.desc
          { c₂ with simResp := sr, simUsedLog := info :: c₂.simUsedLog } f =
          { toIdealFnCore F c.desc c₂ f with
            serverUsedLog := info :: (toIdealFnCore F c.desc c₂ f).serverUsedLog
            simResp := sr } := fun _ => rfl
      rw [hupd, hc2eq]
      rfl
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet_deliverToClient_deliver (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (pk : List Bool) (pend : POPRFPending) (c₂ : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hpk : f.committedKey = some pk) (hp : f.pending = some pend) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (do
          let _ ← queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr .deliver)
          let resp' := if (0 : Fin 2) ∈ C then c₂.simResp else none
          return (POPRFNetR.ack (Desc := F.Desc),
            { c₂ with simResp := resp', simBlinded := none })) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
    (let s₃ := { toIdealFnCore F d c₂ f with
        simResp := if (0 : Fin 2) ∈ C then (toIdealFnCore F d c₂ f).simResp else none
        simBlinded := none }
      if (0 : Fin 2) ∈ C then
        (stepTableFn outBits κ { keyTag := some pk, info := pend.info, input := pend.input }
          s₃.table).map fun (y, tab') =>
            (POPRFNetR.ack, { s₃ with pending := none, ready := some y, table := tab' })
      else if s₃.usedLog.count pend.info < s₃.allowedLog.count pend.info then
        (stepTableFn outBits κ { keyTag := none, info := pend.info, input := pend.input }
          s₃.table).map fun (y, tab') =>
            (POPRFNetR.ack, { s₃ with
              pending := none, usedLog := pend.info :: s₃.usedLog,
              ready := some y, table := tab' })
      else PMF.pure (POPRFNetR.ack, s₃)) := by
  dsimp only
  uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hf.2.2.1, hp, runWith_norm]
  by_cases h0 : (0 : Fin 2) ∈ C
  · have h0d : decide ((0 : Fin 2) ∈ C) = true := decide_eq_true h0
    uc_norm [h0, h0d, hpk, (show decide True = true from rfl), ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, runWith_norm]
    rw [pmf_bind_pure_eq_map]
    exact evalTable_map_step outBits κ
      { keyTag := some pk, info := pend.info, input := pend.input }
      { f with serverCorrupt := true, committedKey := some pk, pending := none } hf.1 _ _
      fun _ _ => by simp only [toIdealFnCore, hpk, Option.map_none]
  · have h0d : decide ((0 : Fin 2) ∈ C) = false := decide_eq_false h0
    by_cases hcnt : f.usedCount pend.info < f.allowedCount pend.info
    · have hcnt' : (toIdealFnCore F d c₂ f).usedLog.count pend.info <
          (toIdealFnCore F d c₂ f).allowedLog.count pend.info := hcnt
      uc_norm [h0, h0d, (show decide False = false from rfl), hpk, Bool.false_eq_true,
        ↓reduceIte, hcnt, hcnt', ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, runWith_norm]
      rw [pmf_bind_pure_eq_map]
      exact evalTable_map_step outBits κ
        { keyTag := none, info := pend.info, input := pend.input }
        { f with
          serverCorrupt := false, committedKey := some pk
          usedLog := pend.info :: f.usedLog, pending := none } hf.1 _ _
        fun _ _ => by simp only [toIdealFnCore, hpk, Option.map_none]
    · have hcnt' : ¬ (toIdealFnCore F d c₂ f).usedLog.count pend.info <
          (toIdealFnCore F d c₂ f).allowedLog.count pend.info := hcnt
      uc_norm [h0, h0d, decide_false, Bool.false_eq_true, ↓reduceIte, hcnt, hcnt',
        ProbComp.eval_pure, PMF.pure_bind, runWith_norm]

private theorem runWith_simHandleNet_deliverToClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (b : List Bool) (π : DLEQProof) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c)
    (hsb : ∀ info sc msg, c.simBlinded = some (info, sc, msg) →
      1 ∉ C → f.pending.isSome = true) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) (.deliverToClient b π)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  dsimp only [simHandleNet, idealFnNetStep]
  cases hsb0 : c.simBlinded with
  | none =>
    simp only [toIdealFnCore, hsb0, Option.map_none, ProbOracleComp.runWith_pure, PMF.pure_map]
  | some sb =>
    have hsb' : (toIdealFnCore F c.desc c f).simBlinded =
        some { info := sb.1, blind := decodeUnit F c.desc sb.2.1, blindedMsg := sb.2.2 } := by
      simp only [toIdealFnCore, hsb0, Option.map_some]
    rw [hsb']
    dsimp only [toIdealFnCore, POPRFState.toStatus]
    by_cases hallow : allowDeliverToClient F C c.desc f.committedKey c.simResp sb.1 b π
    · simp only [hallow, ↓reduceIte]
      have h1 : (1 : Fin 2) ∉ C := by
        simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at hallow
        exact hallow.1.1.1.1.1.1
      have hpend : f.pending.isSome = true := hsb sb.1 sb.2.1 sb.2.2 hsb0 h1
      cases hpk : f.committedKey with
      | none => simp only [hpk, ProbOracleComp.runWith_pure, PMF.pure_map]
      | some pk =>
        refine bind_simEnsureH3_map F gen outBits κ C c.desc sb.1 c f hc _ _
          fun m c₁ hc₁ hh3 hmLt => ?_
        dsimp only
        rw [ZMod.val_natCast_of_lt hmLt]
        by_cases htw : tweakPKWord F c.desc pk m == F.encode c.desc 0
        · simp only [htw, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
          rw [hh3]
          simp only [toIdealFnCore, hpk, hsb0, Option.map_some]
        · simp only [htw, Bool.false_eq_true, ↓reduceIte]
          have hhChEq : (toIdealFnCore F c.desc c₁ f).hChal =
              (fun key => Option.map Nat.cast (RandomOracle.ofList c.hChalCache key)) := by
            rw [hh3]
            rfl
          rw [← hhChEq]
          refine bind_simEnsureHChal_map F gen outBits κ C c.desc _ c₁ f hc₁ _ _
            fun ch c₂ _ hhCh hch => ?_
          dsimp only [Function.comp_def]
          rw [ZMod.val_natCast_of_lt hch]
          have hc2eq : toIdealFnCore F c.desc c₂ f =
              { toIdealFnCore F c.desc c f with
                h3 := (toIdealFnCore F c.desc c₁ f).h3
                hChal := (toIdealFnCore F c.desc c₂ f).hChal } := by
            rw [hhCh, hh3]
          by_cases hchEq : ch == π.challenge
          · simp only [hchEq, ↓reduceIte]
            cases hp : f.pending with
            | none => simp [hp] at hpend
            | some pend =>
              have hdel := runWith_simHandleNet_deliverToClient_deliver F gen outBits κ C c.desc
                pk pend c₂ f hf hpk hp
              rw [hc2eq] at hdel
              simpa only [toIdealFnCore, hpk, hp] using hdel
          · simp only [hchEq, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.pure_map]
            rw [hc2eq]
            simp only [toIdealFnCore, hpk, hsb0, Option.map_some]
    · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : POPRFNetQ) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c)
    (hsb : ∀ info sc msg, c.simBlinded = some (info, sc, msg) →
      1 ∉ C → f.pending.isSome = true) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleNet F C f.toStatus netQ c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) netQ
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases netQ with
  | readParams | readPK | readResponse =>
    rw [simHandleNet, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | readBlinded =>
    rw [simHandleNet, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [idealFnNetStep, toIdealFnCore, Option.map_map]
    cases c.simBlinded <;> rfl
  | publishPK =>
    dsimp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore]
    split_ifs with hcond
    · rw [Bool.and_eq_true] at hcond
      uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hcond.2, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_bind, runWith_norm]
    · rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  | registerPK pk =>
    dsimp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore]
    split_ifs with hcond
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
      uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hcond.1.1.2, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_bind, runWith_norm]
    · rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  | deliverToServer info a =>
    exact runWith_simHandleNet_deliverToServer F gen outBits κ C c.desc info a c f hc
  | deliverToClient b π =>
    exact runWith_simHandleNet_deliverToClient F gen outBits κ C c.desc b π c f hf hc hsb

private theorem ideal_step_sync_core {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (kFn : ZMod (F.order d) → IdealFnState F d → PMF (β × IdealFnState F d))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      (∀ info sc msg, c.simBlinded = some (info, sc, msg) → 1 ∉ C → f₁.pending.isSome = true) →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f₁.toStatus c) f₁).map
          (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d c f₁))
    (hkeep : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      ∀ r ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (k f₁.toStatus c) f₁).support, r.1.2.key = c.key)
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    (c : POPRFSimCore F) (hc : CoreInv F d c) :
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (do
          let c₁ ← simSyncBlinded F C f.toStatus c
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) =
    (idealFnSync F C d (toIdealFnCore F d c f)).bind fun s₁ =>
      (kFn (c.key : ZMod (F.order d)) s₁).map fun (out, s₂) =>
        (out, ((c.key : ZMod (F.order d)), s₂)) := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_bind]
  have hcongr :
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
            (simSyncBlinded F C f.toStatus c) f).bind
          (fun (r : POPRFSimCore F × POPRFState F.Desc) =>
            ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
                (do
                  let r' ← k f.toStatus r.1
                  return (r'.1, { sim with core := some r'.2 })) r.2).map
              (Equiv.prodAssoc _ _ _)).bind
            (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks))) =
        (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
            (simSyncBlinded F C f.toStatus c) f).bind
          (fun r => (kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d r.1 r.2)).map
            fun (out, s₂) => (out, ((c.key : ZMod (F.order d)), s₂))) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c₁, f₁⟩ hm => ?_
    rcases simSyncBlinded_keep F gen outBits κ C d c f hc hm with
      ⟨hc₁, hf₁eq, hkey₁, hsync_sb⟩
    subst f₁
    rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_bind]
    have hcongr2 :
        (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f.toStatus c₁) f).bind
            (fun (r : (β × POPRFSimCore F) × POPRFState F.Desc) =>
              ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
                  (pure (r.1.1, { sim with core := some r.1.2 })) r.2).map
                (Equiv.prodAssoc _ _ _)).bind
              (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks))) =
          (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
              (k f.toStatus c₁) f).bind
            (fun r => PMF.pure (r.1.1,
              ((c.key : ZMod (F.order d)), toIdealFnCore F d r.1.2 r.2))) := by
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hkey₂ : r.1.2.key = c.key := (hkeep c₁ f hc₁ hf r hr).trans hkey₁
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Equiv.prodAssoc_apply, idealKernel,
        PMF.pure_bind, hkey₂]
    rw [hcongr2, pmf_bind_pure_eq_map]
    have hstep := congrArg (PMF.map fun (out, s₂) => (out, ((c.key : ZMod (F.order d)), s₂)))
      (hk c₁ f hc₁ hf hsync_sb)
    rw [PMF.map_comp, hkey₁] at hstep
    rw [← hstep]
    rfl
  rw [hcongr]
  have hsync := congrArg (·.bind fun s₁ : IdealFnState F d =>
      (kFn (c.key : ZMod (F.order d)) s₁).map fun x => (x.1, ((c.key : ZMod (F.order d)), x.2)))
    (runWith_simSyncBlinded F gen outBits κ C d c f hc.1)
  rw [PMF.bind_map] at hsync
  exact hsync

private theorem ideal_step_withCore {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fallback : β)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (kFn : ZMod (F.order d) → IdealFnState F d → PMF (β × IdealFnState F d))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      (∀ info sc msg, c.simBlinded = some (info, sc, msg) → 1 ∉ C → f₁.pending.isSome = true) →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f₁.toStatus c) f₁).map
          (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d c f₁))
    (hkeep : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      ∀ r ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (k f₁.toStatus c) f₁).support, r.1.2.key = c.key)
    (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (hst : IdealInv F κ C d (sim, f)) :
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback k sim) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) =
    (idealKernel F d (sim, f)).bind fun (key, s) =>
      (idealFnSync F C d s).bind fun s₁ =>
        (kFn key s₁).map fun (out, s₂) => (out, (key, s₂)) := by
  rw [runWith_simWithCore]
  cases hcOpt : sim.core with
  | none =>
    rcases hst with ⟨_, hfInv, _⟩
    rcases f with ⟨secParam, param, serverCorrupt, clientCorrupt, committedKey, allowedLog,
      usedLog, pending, ready, table⟩
    have hfd : param = d := hfInv.2.1
    subst param
    rw [ProbOracleComp.runWith_bind]
    simp only [simInitCore, POPRFState.toStatus, hcOpt, ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_bind]
    have hev : (ProbComp.uniform (ZMod (F.order d))).eval =
        PMF.uniformOfFintype (ZMod (F.order d)) := by
      convert ProbComp.eval_uniform (ZMod (F.order d))
    rw [hev]
    conv_rhs => simp only [idealKernel, hcOpt, toIdealFnNone, PMF.bind_map, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun key => ?_)
    have hcore0 : CoreInv F d { desc := d, key := key.val } :=
      ⟨rfl, ZMod.val_lt key, by simp, by simp, by simp, by simp⟩
    have hfn0 : toIdealFnCore F d { desc := d, key := key.val }
        { secParam, param := d, serverCorrupt, clientCorrupt, committedKey, allowedLog,
          usedLog, pending, ready, table } =
        { committedKey, allowedLog, usedLog, pending, ready, table := RandomOracle.ofList table } :=
      rfl
    simpa only [POPRFState.toStatus, PMF.pure_bind, ZMod.natCast_zmod_val, hfn0,
      Function.comp_def] using
      ideal_step_sync_core F gen outBits κ C d k kFn hk hkeep sim _ hfInv
        { desc := d, key := key.val } hcore0
  | some c =>
    have hc := hst.2.2 c hcOpt
    simp only [simInitCore, hcOpt]
    change ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (do
          let c₁ ← simSyncBlinded F C f.toStatus c
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) = _
    simpa only [idealKernel, hcOpt, PMF.pure_bind] using
      ideal_step_sync_core F gen outBits κ C d k kFn hk hkeep sim f hst.2.1 c hc

private theorem ideal_keep_withCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fb : α) (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (hst : IdealInv F κ C d (sim, f))
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ → ∀ r ∈
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f₁.toStatus c) f₁).support,
        CoreInv F d r.1.2 ∧ FStateInv F κ C d r.2)
    {out' : α} {st₁ : POPRFSimState F × POPRFState F.Desc}
    (hm : (out', st₁) ∈ ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simWithCore F C fb k sim) f).map (Equiv.prodAssoc _ _ _)).support) :
    IdealInv F κ C d st₁ := by
  rw [PMF.mem_support_map_iff] at hm
  rcases hm with ⟨⟨⟨_, sim'⟩, f'⟩, hm, hpe⟩
  rcases Prod.mk.inj hpe with ⟨_, rfl⟩
  rw [runWith_simWithCore, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨⟨c₀, f₀⟩, h0, hm⟩
  have hcf0 : CoreInv F d c₀ ∧ f₀ = f := by
    cases hcOpt : sim.core with
    | none =>
      have hfd := hst.2.1.2.1
      supp_cases h0 [simInitCore, POPRFState.toStatus, hcOpt, runWith_norm] with ⟨k₀, -, rfl, rfl⟩
      refine ⟨⟨hfd, ?_, by simp, by simp, by simp, by simp⟩, rfl⟩
      rw [← hfd]
      exact ZMod.val_lt k₀
    | some c =>
      simp only [simInitCore, hcOpt, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff] at h0
      rcases Prod.mk.inj h0 with ⟨hc0eq, hf0eq⟩
      subst c₀
      subst f₀
      exact ⟨hst.2.2 c hcOpt, rfl⟩
  rcases hcf0 with ⟨hc0, hf0eq'⟩
  subst f₀
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨⟨c₁, f₁⟩, h1, hm⟩
  rcases simSyncBlinded_keep F gen outBits κ C d c₀ f hc0 h1 with ⟨hc1, hf1eq, _⟩
  subst f₁
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨⟨⟨_, c₂⟩, f₂⟩, h2, hm⟩
  rcases hk c₁ f hc1 hst.2.1 _ h2 with ⟨hc2, hf2⟩
  rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
  rcases hm with ⟨⟨_, rfl⟩, rfl⟩
  refine ⟨hst.1, hf2, fun c' hsome => ?_⟩
  cases hsome
  exact hc2

private theorem ideal_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFSimState F × POPRFState F.Desc) (hst : IdealInv F κ C d st)
    (out : POPRFExecSpec F q) (st' : POPRFSimState F × POPRFState F.Desc)
    (hy : (out, st') ∈ (poprfIdealHandler F gen outBits κ C q st).support) :
    IdealInv F κ C d st' := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · rw [poprfIdealHandler_inl_of_mem F gen outBits κ C hi x, PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, rfl⟩
      exact hst
    · rw [poprfIdealHandler_inl_of_notMem F gen outBits κ C hi x, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨⟨_, f'⟩, hf', hfe⟩
      rcases Prod.mk.inj hfe with ⟨_, rfl⟩
      exact ⟨hst.1, fpoprfOnInput_fstate_inv F outBits κ C d i x f hst.2.1 hf', hst.2.2⟩
  · rw [poprfIdealHandler_inr] at hy
    rcases q with _ | netQ | ⟨i, roQ⟩ | roQ
    · rw [poprfSimHandle, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, rfl⟩
      exact hst
    · refine ideal_keep_withCore F gen outBits κ C d
        (.inr (.inl .ack) : POPRFExecSpec F (.inr (.inr (.inl netQ)))) sim f hst _
        (fun c f₁ hc₁ hf₁ _ hr => ?_) hy
      rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨⟨⟨_, c'⟩, f'⟩, hm, hpu⟩
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hpu
      rcases hpu with ⟨⟨_, rfl⟩, rfl⟩
      have hkp := simHandleNet_keep F gen outBits κ C d netQ c f₁ hf₁ hc₁ hm
      exact ⟨hkp.1, hkp.2.1⟩
    · dsimp only [poprfSimHandle] at hy
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte] at hy
        refine ideal_keep_withCore F gen outBits κ C d
          (.inr (.inr (.inl none)) : POPRFExecSpec F (.inr (.inr (.inr (.inl (i, roQ))))))
          sim f hst _ (fun c f₁ hc₁ hf₁ _ hr => ?_) hy
        rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨⟨⟨_, c'⟩, f'⟩, hm, hpu⟩
        rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hpu
        rcases hpu with ⟨⟨_, rfl⟩, rfl⟩
        have hsec : sim.secParam = κ := hst.1
        rw [hsec] at hm
        have hkp := simHandleRO_keep F gen outBits κ C d roQ c f₁ hc₁ hf₁ hm
        exact ⟨hkp.1, hkp.2.1⟩
      · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hy
        rcases hy with ⟨_, rfl⟩
        exact hst
    · refine ideal_keep_withCore F gen outBits κ C d
        (.inr (.inr (.inr (.digest 0))) : POPRFExecSpec F (.inr (.inr (.inr (.inr roQ)))))
        sim f hst _ (fun c f₁ hc₁ hf₁ _ hr => ?_) hy
      rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨⟨⟨_, c'⟩, f'⟩, hm, hpu⟩
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hpu
      rcases hpu with ⟨⟨_, rfl⟩, rfl⟩
      have hsec : sim.secParam = κ := hst.1
      rw [hsec] at hm
      have hkp := simHandleRO_keep F gen outBits κ C d roQ c f₁ hc₁ hf₁ hm
      exact ⟨hkp.1, hkp.2.1⟩

private theorem mem_idealKernel_support_fields (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (sim : POPRFSimState F) (f : POPRFState F.Desc)
    {k : ZMod (F.order d)} {s : IdealFnState F d}
    (hk : (k, s) ∈ (idealKernel F d (sim, f)).support) :
    s.committedKey = f.committedKey ∧ s.ready = f.ready ∧ s.pending = f.pending := by
  cases hc : sim.core with
  | none =>
    simp only [idealKernel, hc, toIdealFnNone, PMF.mem_support_map_iff] at hk
    rcases hk with ⟨_, _, h⟩
    rcases Prod.mk.inj h with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | some c =>
    simp only [idealKernel, hc, PMF.mem_support_pure_iff] at hk
    rcases Prod.mk.inj hk with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem idealKernel_bind_eq_map {R : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (g : ZMod (F.order d) × IdealFnState F d →
      PMF (R × (ZMod (F.order d) × IdealFnState F d)))
    (out : R)
    (hg : ∀ k s, (k, s) ∈ (idealKernel F d (sim, f)).support →
      g (k, s) = PMF.pure (out, (k, s))) :
    (idealKernel F d (sim, f)).map (fun ks => (out, ks)) =
      (idealKernel F d (sim, f)).bind g := by
  rw [← PMF.bind_pure_comp]
  exact Probability.PMF.bind_congr_on_support (idealKernel F d (sim, f)) _ g
    fun ⟨k, s⟩ hk => (hg k s hk).symm

private theorem ideal_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (0 : Fin 2) ∉ C) (d : F.Desc)
    (info inp : List Bool) (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (hsec : f.secParam = κ) :
    ((fpoprfOnInput outBits 0 (.serverEval info inp) f).eval.map fun r => (r.1, (sim, r.2))).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d (sim, f)).bind
        (idealFnKeyHandler F outBits κ C d (.inl (0, .serverEval info inp))) := by
  simp only [fpoprfOnInput, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  cases hcOpt : sim.core with
  | some c =>
    simp only [idealKernel, hcOpt, idealFnKeyHandler, idealFnHandler, hi, ↓reduceIte, pmf_norm]
    rw [pmf_bind_pure_eq_map]
    exact evalTable_map_step outBits κ { keyTag := none, info := info, input := inp } f hsec
      _ _ fun _ _ => rfl
  | none =>
    simp only [idealKernel, hcOpt, pmf_norm, idealFnKeyHandler, idealFnHandler, hi, ↓reduceIte]
    pmf_swap
    rw [pmf_bind_pure_eq_map]
    exact evalTable_map_step outBits κ { keyTag := none, info := info, input := inp } f hsec
      _ _ fun _ _ => rfl

private theorem ideal_step_inl_client (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (hi : (1 : Fin 2) ∉ C) (d : F.Desc)
    (x : POPRFInput) (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (hst : IdealInv F κ C d (sim, f)) :
    ((fpoprfOnInput outBits 1 x f).eval.map fun r => (r.1, (sim, r.2))).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d (sim, f)).bind (idealFnKeyHandler F outBits κ C d (.inl (1, x))) := by
  have h0 : (1 : Fin 2) ≠ 0 := by decide
  cases x with
  | params =>
    simp only [fpoprfOnInput, ↓reduceIte, h0, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    rw [hst.2.1.2.1]
    exact idealKernel_bind_eq_map F d sim f _ (some (POPRFOutput.params d)) fun _ _ _ => by
      simp [idealFnKeyHandler, idealFnHandler, hi, h0, PMF.pure_map]
  | publicKey =>
    simp only [fpoprfOnInput, ↓reduceIte, h0, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    exact idealKernel_bind_eq_map F d sim f _ (f.committedKey.map POPRFOutput.publicKey)
      fun _ _ hk => by
        have hflds := mem_idealKernel_support_fields F d sim f hk
        simp [idealFnKeyHandler, idealFnHandler, hi, h0, hflds.1, PMF.pure_map]
  | poll =>
    simp only [fpoprfOnInput, ↓reduceIte, h0, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    exact idealKernel_bind_eq_map F d sim f _ (f.ready.map POPRFOutput.value) fun _ _ hk => by
      have hflds := mem_idealKernel_support_fields F d sim f hk
      simp [idealFnKeyHandler, idealFnHandler, hi, h0, hflds.2.1, PMF.pure_map]
  | serverEval _ _ | allow _ =>
    simp only [fpoprfOnInput, ↓reduceIte, h0, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    exact idealKernel_bind_eq_map F d sim f _ none fun _ _ _ => by
      simp [idealFnKeyHandler, idealFnHandler, hi, h0, PMF.pure_map]
  | eval info inp =>
    have hcc : f.clientCorrupt = false := hst.2.1.2.2.2.trans (decide_eq_false hi)
    cases hp : f.pending with
    | some pend =>
      simp only [fpoprfOnInput, ↓reduceIte, h0, hcc, hp, Bool.false_eq_true, ProbComp.eval_pure,
        PMF.pure_map, PMF.pure_bind]
      exact idealKernel_bind_eq_map F d sim f _ none fun _ _ hk => by
        have hflds := mem_idealKernel_support_fields F d sim f hk
        simp [idealFnKeyHandler, idealFnHandler, hi, h0, hflds.2.2, hp, PMF.pure_map]
    | none =>
      simp only [fpoprfOnInput, ↓reduceIte, h0, hcc, hp, Bool.false_eq_true, ProbComp.eval_pure,
        PMF.pure_map, PMF.pure_bind]
      cases hcOpt : sim.core with
      | none =>
        simp only [idealKernel, hcOpt, toIdealFnNone, PMF.bind_map, PMF.map_comp,
          Function.comp_def]
        rw [← PMF.bind_pure_comp]
        congr 1
        funext x
        simp [idealFnKeyHandler, idealFnHandler, hi, h0, hp]
      | some c =>
        simp [idealKernel, hcOpt, toIdealFnCore, idealFnKeyHandler, idealFnHandler, hi, h0, hp]

private theorem ideal_step_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (i : Fin 2) (x : POPRFInput)
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    (poprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f)).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d (sim, f)).bind (idealFnKeyHandler F outBits κ C d (.inl (i, x))) := by
  by_cases hi : i ∈ C
  · rw [poprfIdealHandler_inl_of_mem F gen outBits κ C hi x, PMF.pure_bind]
    exact idealKernel_bind_eq_map F d sim f _ none fun _ _ => by
      simp [idealFnKeyHandler, idealFnHandler, hi, PMF.pure_map]
  · rw [poprfIdealHandler_inl_of_notMem F gen outBits κ C hi x]
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · cases x with
      | params =>
        simp only [fpoprfOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        rw [hst.2.1.2.1]
        exact idealKernel_bind_eq_map F d sim f _ (some (POPRFOutput.params d)) fun _ _ _ => by
          simp [idealFnKeyHandler, idealFnHandler, hi, PMF.pure_map]
      | publicKey =>
        simp only [fpoprfOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        exact idealKernel_bind_eq_map F d sim f _ (f.committedKey.map POPRFOutput.publicKey)
          fun _ _ hk => by
            have hflds := mem_idealKernel_support_fields F d sim f hk
            simp [idealFnKeyHandler, idealFnHandler, hi, hflds.1, PMF.pure_map]
      | allow info =>
        simp only [fpoprfOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        cases hcOpt : sim.core with
        | none =>
          simp only [idealKernel, hcOpt, toIdealFnNone, PMF.bind_map, PMF.map_comp,
            Function.comp_def]
          rw [← PMF.bind_pure_comp]
          congr 1
          funext x
          simp [idealFnKeyHandler, idealFnHandler, hi]
        | some c =>
          simp [idealKernel, hcOpt, toIdealFnCore, idealFnKeyHandler, idealFnHandler, hi]
      | eval _ _ | poll =>
        simp only [fpoprfOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        exact idealKernel_bind_eq_map F d sim f _ none fun _ _ _ => by
          simp [idealFnKeyHandler, idealFnHandler, hi, PMF.pure_map]
      | serverEval info inp =>
        exact ideal_step_inl_serverEval F outBits κ hi d info inp sim f hst.2.1.1
    · exact ideal_step_inl_client F outBits κ hi d x sim f hst

private theorem ideal_step_ro {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (fallback : β) (wrap : POPRFROValue → β)
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback
          (fun _ c => do
            let (v, c') ← simHandleRO F outBits sim.secParam C roQ c
            return (wrap v, c')) sim) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) =
    (idealKernel F d (sim, f)).bind fun (k, s₀) =>
      (idealFnSync F C d s₀).bind fun s₁ =>
        (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) => (wrap v, (k, s₂)) := by
  have hsec : sim.secParam = κ := hst.1
  conv_lhs => simp only [hsec]
  have hres := ideal_step_withCore F gen outBits κ C d fallback
    (fun _ c => do
      let p ← simHandleRO F outBits κ C roQ c
      return (wrap p.1, p.2))
    (fun k s => (idealFnROStep F outBits κ C d k roQ s).map fun r => (wrap r.1, r.2))
    (fun c f₁ hc₁ hf₁ _ => by
      rw [ProbOracleComp.runWith_bind, PMF.map_bind]
      have h1 : (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
          (simHandleRO F outBits κ C roQ c) f₁).bind (fun r =>
            (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
              (pure (wrap r.1.1, r.1.2)) r.2).map
              (fun r' => (r'.1.1, toIdealFnCore F d r'.1.2 r'.2))) =
          ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
            (simHandleRO F outBits κ C roQ c) f₁).map
            (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2))).map
            (fun r => (wrap r.1, r.2)) := by
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.map_comp, Function.comp_def]
        exact PMF.bind_pure_comp _ _
      rw [h1, runWith_simHandleRO F gen outBits κ C d roQ c f₁ hf₁ hc₁])
    (fun c f₁ hc₁ hf₁ r hr => by
      supp_cases hr [runWith_norm] with ⟨⟨⟨_, c₂⟩, f₂⟩, hm, rfl⟩
      exact (simHandleRO_keep F gen outBits κ C d roQ c f₁ hc₁ hf₁ hm).2.2)
    sim f hst
  simpa only [PMF.map_comp, Function.comp_def] using hres

private theorem ideal_step_net (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (netQ : POPRFNetQ)
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    (poprfIdealHandler F gen outBits κ C (.inr (.inr (.inl netQ))) (sim, f)).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d (sim, f)).bind
        (idealFnKeyHandler F outBits κ C d (.inr (.inr (.inl netQ)))) := by
  rw [poprfIdealHandler_inr]
  dsimp only [poprfSimHandle]
  have hres := ideal_step_withCore (β := RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
    F gen outBits κ C d (.inr (.inl .ack))
    (fun st c => do
      let p ← simHandleNet F C st netQ c
      return (.inr (.inl p.1), p.2))
    (fun k s => (idealFnNetStep F outBits κ C d k netQ s).map fun r =>
      ((.inr (.inl r.1) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), r.2))
    (fun c f₁ hc₁ hf₁ hsb => by
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind,
        PMF.pure_map]
      rw [pmf_bind_pure_eq_map]
      have hn := congrArg (PMF.map fun r : POPRFNetR F.Desc × IdealFnState F d =>
          ((.inr (.inl r.1) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), r.2))
        (runWith_simHandleNet F gen outBits κ C d netQ c f₁ hf₁ hc₁ hsb)
      rw [PMF.map_comp] at hn
      exact hn)
    (fun c f₁ hc₁ hf₁ r hr => by
      supp_cases hr [runWith_norm] with ⟨⟨⟨_, c₂⟩, f₂⟩, hm, rfl⟩
      exact (simHandleNet_keep F gen outBits κ C d netQ c f₁ hf₁ hc₁ hm).2.2)
    sim f hst
  rw [hres]
  congr 1
  funext ⟨k, s⟩
  simp [idealFnKeyHandler, idealFnHandler, PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem ideal_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFSimState F × POPRFState F.Desc) (hst : IdealInv F κ C d st) :
    (poprfIdealHandler F gen outBits κ C q st).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d st).bind (idealFnKeyHandler F outBits κ C d q) := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, x⟩ | ⟨val | netQ | ⟨i, roQ⟩ | roQ⟩
  · exact ideal_step_inl F gen outBits κ C d i x sim f hst
  · rw [poprfIdealHandler_inr]
    dsimp only [poprfSimHandle]
    rw [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
    exact idealKernel_bind_eq_map F d sim f _
      (Sum.inl none : POPRFExecSpec F (.inr (.inl val))) fun _ _ _ => by
      simp [idealFnKeyHandler, idealFnHandler, PMF.pure_map]
  · exact ideal_step_net F gen outBits κ C d netQ sim f hst
  · rw [poprfIdealHandler_inr]
    dsimp only [poprfSimHandle]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      have hres := ideal_step_ro F gen outBits κ C d roQ
        (.inr (.inr (.inl none)) : POPRFExecSpec F (.inr (.inr (.inr (.inl (i, roQ))))))
        (fun v => (.inr (.inr (.inl (some v))) :
          POPRFExecSpec F (.inr (.inr (.inr (.inl (i, roQ)))))))
        sim f hst
      rw [hres]
      congr 1
      funext ⟨k, s⟩
      simp [idealFnKeyHandler, idealFnHandler, hi, PMF.map_bind, PMF.map_comp, Function.comp_def]
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      exact idealKernel_bind_eq_map F d sim f _
        (Sum.inr (Sum.inr (Sum.inl none)) :
          POPRFExecSpec F (.inr (.inr (.inr (.inl (i, roQ)))))) fun _ _ _ => by
        simp [idealFnKeyHandler, idealFnHandler, hi, PMF.pure_map]
  · rw [poprfIdealHandler_inr]
    dsimp only [poprfSimHandle]
    have hres := ideal_step_ro F gen outBits κ C d roQ
      (.inr (.inr (.inr (.digest 0))) : POPRFExecSpec F (.inr (.inr (.inr (.inr roQ)))))
      (fun v => (.inr (.inr (.inr v)) : POPRFExecSpec F (.inr (.inr (.inr (.inr roQ))))))
      sim f hst
    rw [hres]
    congr 1
    funext ⟨k, s⟩
    simp [idealFnKeyHandler, idealFnHandler, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Universal function-table ideal execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the ideal `(fpoprf, compSim poprfSim A)` execution equals
sampling `d ← gen κ` and uniform `k : ZMod (F.order d)` and running `idealFnHandler`. -/
theorem eval_exec_poprfIdeal_eq_idealFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fpoprf gen outBits).toProtocol (compSim (poprfSim F outBits) A) C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
            (absorbAdversary C A Z κ z) {}).map Prod.fst := by
  rw [exec_compSim, exec, SSP.eval_run_eq_runWith]
  change ((pure ({ secParam := κ } : POPRFSimState F) >>= fun sim =>
      (gen κ >>= fun p => pure ({
        secParam := κ, param := p
        serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
      } : POPRFState F.Desc)) >>= fun f => pure (sim, f)).eval).bind
    (fun s : POPRFSimState F × POPRFState F.Desc =>
      (ProbOracleComp.runWith (poprfIdealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  congr 1
  funext d
  let s₀ : POPRFSimState F × POPRFState F.Desc := ({ secParam := κ }, {
    secParam := κ, param := d
    serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
  })
  have hker := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (poprfIdealHandler F gen outBits κ C) (idealFnKeyHandler F outBits κ C d)
    (idealKernel F d) (IdealInv F κ C d)
    (fun q s hs out st' hy => ideal_keep F gen outBits κ C d q s hs out st' hy)
    (fun q s hs => ideal_step F gen outBits κ C d q s hs)
    (absorbAdversary C A Z κ z) s₀ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => by cases h⟩
  change _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
      (absorbAdversary C A Z κ z) {}).map Prod.fst
  rw [hker]
  dsimp only [s₀, idealKernel]
  rw [PMF.bind_map]
  simp only [toIdealFnNone, RandomOracle.ofList_nil]
  congr 1
  funext k
  exact (ProbOracleComp.runWith_map_fst_of_represent (idealFnHandler F outBits κ C d k)
    (idealFnKeyHandler F outBits κ C d) (fun s => (k, s)) (fun _ _ => rfl)
    (absorbAdversary C A Z κ z) {}).symm

end Cslib.Crypto.Protocols.UC.POPRF
