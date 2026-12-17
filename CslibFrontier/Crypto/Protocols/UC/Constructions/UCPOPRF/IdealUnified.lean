/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Unified
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal-Side Unified Flagged Coupling for `3HashTDH` UC POPRF

This module couples the function-table ideal execution `idealFnHandler` (`IdealModel.lean`) of
`(fpoprf, poprfSim)` to the `isReal = false` branch of
`OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)` (`Unified.lean`) for every static
corruption set `C : Finset (Fin 2)`.

This is an original local-model coupling in the call-bounded, pull-based, static-corruption,
programmable-RO UC framework (`Cslib.Crypto.Protocols.UC.Execution`).

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_idealFn_eq_unified`: for every `C`, `d`, and `k`,
  `idealFnHandler` has the exact same output law as
  `OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Lifting `idealFnHandler` to `unifiedUnflagged ... false` for all `C` -/

private structure IdealGhost (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  st : POPRFIdealFnState F d := {}
  evalXs : List (List Bool) := []
  evalInfos : List (List Bool) := []

private noncomputable def idealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (IdealGhost F d) PMF (POPRFExecSpec F q) :=
  fun q g => (idealFnHandler F outBits κ C d k q g.st).map fun (r, st') =>
    let xs' := match q with
      | .inl (i, .serverEval _ inp) => if i = 0 ∧ i ∉ C then inp :: g.evalXs else g.evalXs
      | .inl (i, .eval _ inp) =>
        if i = 1 ∧ i ∉ C ∧ g.st.pending.isNone then inp :: g.evalXs else g.evalXs
      | .inr (.inr (.inr (.inr (.hashOut x info u)))) =>
        if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧
            (g.st.h2 { input := x, info := info, elem := u }).isNone then x :: g.evalXs
        else g.evalXs
      | _ => g.evalXs
    let infos' := match q with
      | .inl (i, .serverEval info _) => if i = 0 ∧ i ∉ C then info :: g.evalInfos else g.evalInfos
      | .inr (.inr (.inr (.inr (.hashOut x info u)))) =>
        if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧
            (g.st.h2 { input := x, info := info, elem := u }).isNone then info :: g.evalInfos
        else g.evalInfos
      | _ => g.evalInfos
    (r, { st := st', evalXs := xs', evalInfos := infos' })

private structure IdealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : POPRFIdealFnState F d) : Prop where
  clientCorrupt_pending : (1 : Fin 2) ∈ C → st.pending = none
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) →
    (st.simResp = none → ∀ info, st.usedLog.count info = st.serverUsedLog.count info) ∧
    ∀ resp, st.simResp = some resp →
      (∀ info, st.usedLog.count info + (if info = resp.info then 1 else 0) =
        st.serverUsedLog.count info) ∧
      st.serverUsedLog.count resp.info ≤ st.allowedLog.count resp.info ∧
      st.pending.isSome = true ∧ st.simBlinded.isSome = true
  simBlinded_prop : ∀ sb, st.simBlinded = some sb →
    ∃ pend, st.pending = some pend ∧ sb.info = pend.info ∧
      sb.blindedMsg = F.encode d (sb.blind • F.generator d)

private theorem IdealUInv.simBlinded_eq_none {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {st : POPRFIdealFnState F d}
    (hinv : IdealUInv F C d st) (hp : st.pending = none) : st.simBlinded = none := by
  cases hb : st.simBlinded with
  | none => rfl
  | some sb =>
    obtain ⟨pend, hpend, -⟩ := hinv.simBlinded_prop sb hb
    simp [hp] at hpend

private noncomputable def pendingDist (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : POPRFIdealFnState F d) : PMF (Option (POPRFPending × (ZMod (F.order d))ˣ)) :=
  match st.pending with
  | none => PMF.pure none
  | some pend => match st.simBlinded with
    | some sb => PMF.pure (some (pend, sb.blind))
    | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim => some (pend, rSim)

private noncomputable def mkUnifiedOfIdeal (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (st : POPRFIdealFnState F d)
    (p : Option (POPRFPending × (ZMod (F.order d))ˣ))
    (h1' : List Bool → Option (ZMod (F.order d))ˣ)
    (h3' : List Bool → Option (ZMod (F.order d))) : POPRFUnifiedState F d where
  committedKey := st.committedKey
  allowedLog := st.allowedLog
  usedLog := if (1 : Fin 2) ∈ C then st.usedLog else []
  serverUsedLog := st.serverUsedLog
  pending := p
  resp := st.simResp
  ready := st.ready
  h1 := h1'
  h1Other := st.h1Other
  h3 := h3'
  h3Other := st.h3Other
  h2 := st.h2
  hChal := st.hChal
  hChalOther := st.hChalOther
  table := st.table

private noncomputable def idealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) : PMF (POPRFUnifiedState F d) :=
  (pendingDist F d g.st).bind fun p =>
    (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      (preH3 F d g.evalInfos g.st.h3).map fun h3' =>
        mkUnifiedOfIdeal F C d g.st p h1' h3'

private theorem idealUKernel_sync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d) :
    ((idealFnSync F C d g.st).bind fun st₁ => idealUKernel F C d { g with st := st₁ }) =
      idealUKernel F C d g := by
  unfold idealFnSync idealUKernel
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases hp : g.st.pending with
    | none => simp [pendingDist, mkUnifiedOfIdeal, hp]
    | some pend =>
      cases hb : g.st.simBlinded with
      | some _ => simp [pendingDist, mkUnifiedOfIdeal, hp, hb]
      | none =>
        simp only [pendingDist, mkUnifiedOfIdeal, hp, hb, sampleUnitElem, ProbComp.eval_uniform,
          pmf_norm]

private theorem idealU_sync_inv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (st : POPRFIdealFnState F d) (hinv : IdealUInv F C d st)
    {st₁ : POPRFIdealFnState F d} (hm : st₁ ∈ (idealFnSync F C d st).support) :
    IdealUInv F C d st₁ ∧ (st₁.pending.isSome = true → st₁.simBlinded.isSome = true) ∧
      st₁.h2 = st.h2 := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hm [idealFnSync, h1]
    exact ⟨hinv, fun hp => by simp [hinv.clientCorrupt_pending h1] at hp, rfl⟩
  · cases hp : st.pending with
    | none =>
      supp_cases hm [idealFnSync, h1, hp]
      refine ⟨⟨fun h => absurd h h1, fun h01 => ⟨(hinv.honest_resp h01).1, fun resp hresp => ?_⟩,
        fun _ h => nomatch h⟩, fun h => by simp at h, rfl⟩
      have := ((hinv.honest_resp h01).2 resp hresp).2.2.1
      simp [hp] at this
    | some pend =>
      cases hb : st.simBlinded with
      | some _ =>
        supp_cases hm [idealFnSync, h1, hp, hb]
        exact ⟨hinv, fun _ => by simp [hb], rfl⟩
      | none =>
        supp_cases hm [idealFnSync, h1, hp, hb, sampleUnitElem]
        refine ⟨⟨fun h => absurd h h1, fun h01 => ⟨(hinv.honest_resp h01).1, fun resp hresp => ?_⟩,
          fun _ h => ?_⟩, fun _ => rfl, rfl⟩
        · have := ((hinv.honest_resp h01).2 resp hresp).2.2.2
          simp [hb] at this
        · cases h
          exact ⟨pend, rfl, rfl, rfl⟩

private theorem pendingDist_of_synced (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : POPRFIdealFnState F d) (hsb : st.pending.isSome = true → st.simBlinded.isSome = true) :
    pendingDist F d st =
      PMF.pure (st.pending.bind fun pend => st.simBlinded.map fun sb => (pend, sb.blind)) := by
  unfold pendingDist
  cases hp : st.pending with
  | none => rfl
  | some pend =>
    have := hsb (by simp [hp])
    cases hb : st.simBlinded with
    | none => simp [hb] at this
    | some sb => rfl

private theorem idealUKernel_of_synced (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    idealUKernel F C d g =
      (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
        (preH3 F d g.evalInfos g.st.h3).map fun h3' =>
          mkUnifiedOfIdeal F C d g.st
            (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
            h1' h3' := by
  rw [idealUKernel, pendingDist_of_synced F d g.st hsb, PMF.pure_bind]

private theorem bind_pure_eq_idealUKernel_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) (v : β) :
    ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      (preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
        PMF.pure (v, mkUnifiedOfIdeal F C d g.st
          (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
          h1' h3')) =
      (idealUKernel F C d g).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun h1' => ?_)
  rw [PMF.map_comp]
  exact PMF.bind_pure_comp _ _

private theorem bind_map_eq_bind_idealUKernel {γ β : Type*} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (μ : PMF γ) (v : γ → β)
    (st : γ → POPRFIdealFnState F d) (evalXs evalInfos : List (List Bool))
    (h1₀ : List Bool → Option (ZMod (F.order d))ˣ) (hh1 : ∀ z, (st z).h1 = h1₀)
    (h3₀ : List Bool → Option (ZMod (F.order d))) (hh3 : ∀ z, (st z).h3 = h3₀)
    (hsb : ∀ z, (st z).pending.isSome = true → (st z).simBlinded.isSome = true) :
    ((preH1 F d evalXs h1₀).bind fun h1' =>
      (preH3 F d evalInfos h3₀).bind fun h3' =>
        μ.map fun z => (v z, mkUnifiedOfIdeal F C d (st z)
          ((st z).pending.bind fun pend => (st z).simBlinded.map fun sb => (pend, sb.blind))
          h1' h3')) =
      μ.bind fun z =>
        (idealUKernel F C d { st := st z, evalXs := evalXs, evalInfos := evalInfos }).map
          fun e' => (v z, e') := by
  conv_rhs =>
    arg 2
    ext z
    rw [idealUKernel_of_synced F C d { st := st z, evalXs := evalXs, evalInfos := evalInfos }
      (hsb z), hh1 z, hh3 z, PMF.map_bind]
    arg 2
    ext h1'
    rw [PMF.map_comp]
  pmf_swap

private theorem idealU_step_ro_basic (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : POPRFROQuery F)
    (hnotOut : ∀ x info u, roQ ≠ .hashOut x info u) (g : IdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  rw [idealUKernel_of_synced F C d g hsb]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  cases roQ with
  | hashOut x info u => exact absurd rfl (hnotOut x info u)
  | hashGroup d' x =>
    cases hdd : F.encDesc d' == F.encDesc d with
    | true =>
      have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
      subst heq
      simp only [unifiedROStep, idealFnROStep, stepH1Fn, hdd, ↓reduceIte, mkUnifiedOfIdeal,
        PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      conv_rhs =>
        arg 2
        ext p
        rw [idealUKernel_of_synced F C d' { g with st := { g.st with h1 := p.2 } } hsb,
          PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      trans ((preH1 F d' g.evalXs g.st.h1).bind fun h1' =>
          RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d'))ˣ) x h1').bind
          fun p => (preH3 F d' g.evalInfos g.st.h3).map fun h3' =>
            (POPRFROValue.groupElem (F.encode d' (p.1 • F.generator d')),
              mkUnifiedOfIdeal F C d' g.st
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                p.2 h3')
      · pmf_swap
      · rw [RandomOracle.answerList_bind_answer, PMF.bind_bind]
        congr 1
        funext ⟨t, h1₁⟩
        pmf_swap
    | false =>
      simp only [unifiedROStep, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte,
        mkUnifiedOfIdeal, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      exact bind_map_eq_bind_idealUKernel F C d (stepH1OtherFn F d' x g.st.h1Other)
        (fun p => POPRFROValue.groupElem p.1) (fun p => { g.st with h1Other := p.2 })
        g.evalXs g.evalInfos g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)
  | hashInfo d' info =>
    cases hdd : F.encDesc d' == F.encDesc d with
    | true =>
      have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
      subst heq
      simp only [unifiedROStep, idealFnROStep, stepH3Fn, hdd, ↓reduceIte, mkUnifiedOfIdeal,
        PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      conv_rhs =>
        arg 2
        ext p
        rw [idealUKernel_of_synced F C d' { g with st := { g.st with h3 := p.2 } } hsb,
          PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      trans (preH1 F d' g.evalXs g.st.h1).bind fun h1' =>
        ((preH3 F d' g.evalInfos g.st.h3).bind fun h3' =>
          RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d'))) info h3').map
          fun p =>
            (POPRFROValue.scalar p.1.val,
              mkUnifiedOfIdeal F C d' g.st
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                h1' p.2)
      · congr 1
        funext h1'
        rw [PMF.map_bind]
        congr 1
        funext h3'
        change PMF.map _ (stepH3Flagged F C d' k info h3') = PMF.map _ (stepH3Fn F d' info h3')
        rw [← stepH3Flagged_map_fst F C d' k info h3', PMF.map_comp]
        rfl
      · simp only [RandomOracle.answerList_bind_answer, PMF.map_bind]
        pmf_swap
    | false =>
      simp only [unifiedROStep, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte,
        mkUnifiedOfIdeal, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      exact bind_map_eq_bind_idealUKernel F C d (stepH3OtherFn F d' info g.st.h3Other)
        (fun p => POPRFROValue.scalar p.1) (fun p => { g.st with h3Other := p.2 })
        g.evalXs g.evalInfos g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)
  | hashChal d' y b a t1 t2 =>
    cases hdd : F.encDesc d' == F.encDesc d with
    | true =>
      have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
      subst heq
      let ck : HChalKey :=
        { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      simp only [unifiedROStep, idealFnROStep, hdd, ↓reduceIte, mkUnifiedOfIdeal,
        PMF.map_comp, Function.comp_def, Prod.map, id_eq]
      have hmap : ∀ h1' h3',
          ((stepHChalFlagged F C d' ck g.st.hChal).map fun x =>
            (POPRFROValue.scalar x.1.1.val,
              mkUnifiedOfIdeal F C d' { g.st with hChal := x.1.2 }
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                h1' h3')) =
          (stepHChalFn F d' ck g.st.hChal).map fun p =>
            (POPRFROValue.scalar p.1.val,
              mkUnifiedOfIdeal F C d' { g.st with hChal := p.2 }
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                h1' h3') := fun h1' h3' => by
        rw [← stepHChalFlagged_map_fst F C d' ck g.st.hChal, PMF.map_comp]
        rfl
      trans (preH1 F d' g.evalXs g.st.h1).bind fun h1' =>
        (preH3 F d' g.evalInfos g.st.h3).bind fun h3' =>
          (stepHChalFn F d' ck g.st.hChal).map fun p =>
            (POPRFROValue.scalar p.1.val,
              mkUnifiedOfIdeal F C d' { g.st with hChal := p.2 }
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                h1' h3')
      · congr 1
        funext h1'
        congr 1
        funext h3'
        exact hmap h1' h3'
      · simpa only [PMF.bind_map, Function.comp_def] using
          bind_map_eq_bind_idealUKernel F C d' (stepHChalFn F d' ck g.st.hChal)
            (fun p => POPRFROValue.scalar p.1.val) (fun p => { g.st with hChal := p.2 })
            g.evalXs g.evalInfos g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)
    | false =>
      simp only [unifiedROStep, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte,
        mkUnifiedOfIdeal, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      exact bind_map_eq_bind_idealUKernel F C d (stepHChalOtherFn F d' y b a t1 t2 g.st.hChalOther)
        (fun p => POPRFROValue.scalar p.1) (fun p => { g.st with hChalOther := p.2 })
        g.evalXs g.evalInfos g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)

private theorem idealU_step_ro_hashOut_c0 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 { input := x, info := info, elem := u } = none)
    (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x info u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x info u) g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  let hk : H2Key := { input := x, info := info, elem := u }
  rw [idealUKernel_of_synced F C d g hsb]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedROStep, idealFnROStep,
    mkUnifiedOfIdeal, h2, h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, idealFnSampleH2]
  cases hdec : decodeDLogWord F d u with
  | none =>
    simp only [PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
    simpa only [mkUnifiedOfIdeal, h01.2, ↓reduceIte] using
      bind_map_eq_bind_idealUKernel F C d (dyadicSample outBits κ).eval
        (fun y => POPRFROValue.digest y)
        (fun y => { g.st with h2 := Function.update g.st.h2 hk (some y) }) g.evalXs g.evalInfos
        g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)
  | some u0 =>
    by_cases hu0 : (u0 == 0) = true
    · simp only [hu0, ↓reduceIte, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
      simpa only [mkUnifiedOfIdeal, h01.2, ↓reduceIte] using
        bind_map_eq_bind_idealUKernel F C d (dyadicSample outBits κ).eval
          (fun y => POPRFROValue.digest y)
          (fun y => { g.st with h2 := Function.update g.st.h2 hk (some y) }) g.evalXs g.evalInfos
          g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)
    · simp only [hu0, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
      trans ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
          stepH1Fn F d x h1').bind fun p1 =>
            ((preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
              stepH3Fn F d info h3').bind fun p3 =>
                (stepTableFn outBits κ
                  { keyTag := some (impliedPKTag F d p1.1 p3.1 u0), info := info, input := x }
                  g.st.table).map fun p =>
                    (POPRFROValue.digest p.1,
                      mkUnifiedOfIdeal F C d
                        { g.st with table := p.2, h2 := Function.update g.st.h2 hk (some p.1) }
                        (g.st.pending.bind fun pend =>
                          g.st.simBlinded.map fun sb => (pend, sb.blind))
                        p1.2 p3.2)
      · trans (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
          (preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
            (stepH1Fn F d x h1').bind fun p1 =>
              (stepH3Fn F d info h3').bind fun p3 =>
                (stepTableFn outBits κ
                  { keyTag := some (impliedPKTag F d p1.1 p3.1 u0), info := info, input := x }
                  g.st.table).map fun p =>
                    (POPRFROValue.digest p.1,
                      mkUnifiedOfIdeal F C d
                        { g.st with table := p.2, h2 := Function.update g.st.h2 hk (some p.1) }
                        (g.st.pending.bind fun pend =>
                          g.st.simBlinded.map fun sb => (pend, sb.blind))
                        p1.2 p3.2)
        · congr 1; funext h1'; congr 1; funext h3'; congr 1; funext ⟨t, h1₁⟩
          refine stepH3Flagged_bind_eq F C d k info h3' _ _ fun ⟨⟨m, h3₁⟩, b3⟩ => ?_
          simp only [mkUnifiedOfIdeal, h01.2, ↓reduceIte, PMF.map_comp, Function.comp_def,
            Prod.map, id_eq]
          rfl
        · pmf_swap
      · simp only [stepH1Fn, stepH3Fn, RandomOracle.answerList_bind_answer, PMF.bind_bind,
          PMF.bind_map, Function.comp_def]
        congr 1; funext ⟨t, h1₁⟩
        trans (RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) info
            g.st.h3).bind fun p3 =>
              (preH1 F d g.evalXs h1₁).bind fun h1'' =>
                (preH3 F d g.evalInfos p3.2).bind fun h3'' =>
                  (stepTableFn outBits κ
                    { keyTag := some (impliedPKTag F d t p3.1 u0), info := info, input := x }
                    g.st.table).map fun p =>
                      (POPRFROValue.digest p.1,
                        mkUnifiedOfIdeal F C d
                          { g.st with table := p.2, h2 := Function.update g.st.h2 hk (some p.1) }
                          (g.st.pending.bind fun pend =>
                            g.st.simBlinded.map fun sb => (pend, sb.blind))
                          h1'' h3'')
        · pmf_swap
        · congr 1; funext ⟨m, h3₁⟩
          exact bind_map_eq_bind_idealUKernel F C d
            (stepTableFn outBits κ
              { keyTag := some (impliedPKTag F d t m u0), info := info, input := x } g.st.table)
            (fun p => POPRFROValue.digest p.1)
            (fun p => { g.st with
              h1 := h1₁, h3 := h3₁, table := p.2,
              h2 := Function.update g.st.h2 hk (some p.1) })
            g.evalXs g.evalInfos h1₁ (fun _ => rfl) h3₁ (fun _ => rfl) (fun _ => hsb)

private theorem idealU_step_ro_hashOut_c1 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 { input := x, info := info, elem := u } = none)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x info u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x info u) g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  let hk : H2Key := { input := x, info := info, elem := u }
  rw [idealUKernel_of_synced F C d g hsb]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedROStep, idealFnROStep,
    mkUnifiedOfIdeal, h2, h0, h1, not_true_eq_false, not_false_eq_true, true_and, and_self,
    Bool.false_eq_true, ↓reduceIte, idealFnSampleH2, PMF.map_bind]
  let body (h1v : (ZMod (F.order d))ˣ) (h1₁ : List Bool → Option (ZMod (F.order d))ˣ)
      (m : ZMod (F.order d)) (h3₁ : List Bool → Option (ZMod (F.order d))) :
      PMF (POPRFROValue × POPRFUnifiedState F d) :=
    if (k + m == 0) = true then
      (dyadicSample outBits κ).eval.map fun y =>
        (POPRFROValue.digest y, mkUnifiedOfIdeal F C d
          { g.st with h2 := Function.update g.st.h2 hk (some y) }
          (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind)) h1₁ h3₁)
    else if (u == F.encode d (((k + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d)) = true then
      if g.st.usedLog.count info < g.st.allowedLog.count info then
        (stepTableFn outBits κ { keyTag := none, info := info, input := x } g.st.table).map
          fun p => (POPRFROValue.digest p.1, mkUnifiedOfIdeal F C d
            { g.st with
              usedLog := info :: g.st.usedLog, table := p.2,
              h2 := Function.update g.st.h2 hk (some p.1) }
            (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind)) h1₁ h3₁)
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (POPRFROValue.digest y, mkUnifiedOfIdeal F C d
            { g.st with h2 := Function.update g.st.h2 hk (some y) }
            (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind)) h1₁ h3₁)
    else
      (dyadicSample outBits κ).eval.map fun y =>
        (POPRFROValue.digest y, mkUnifiedOfIdeal F C d
          { g.st with h2 := Function.update g.st.h2 hk (some y) }
          (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind)) h1₁ h3₁)
  trans ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      stepH1Fn F d x h1').bind fun p1 =>
        ((preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
          stepH3Fn F d info h3').bind fun p3 => body p1.1 p1.2 p3.1 p3.2
  · trans (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      (preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
        (stepH1Fn F d x h1').bind fun p1 =>
          (stepH3Fn F d info h3').bind fun p3 => body p1.1 p1.2 p3.1 p3.2
    · congr 1
      funext h1'
      congr 1
      funext h3'
      congr 1
      funext ⟨h1v, h1₁⟩
      refine stepH3Flagged_bind_eq F C d k info h3' _ _ fun ⟨⟨m, h3₁⟩, b3⟩ => ?_
      dsimp only [body, hk]
      split_ifs <;> simp [mkUnifiedOfIdeal, h1, PMF.map_comp, Function.comp_def]
    · pmf_swap
  · simp only [stepH1Fn, stepH3Fn, RandomOracle.answerList_bind_answer, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    congr 1
    funext ⟨h1v, h1₁⟩
    trans (RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) info
        g.st.h3).bind fun p3 =>
          (preH1 F d g.evalXs h1₁).bind fun h1'' =>
            (preH3 F d g.evalInfos p3.2).bind fun h3'' => body h1v h1'' p3.1 h3''
    · pmf_swap
    · congr 1
      funext ⟨m, h3₁⟩
      dsimp only [body]
      have hsample := bind_map_eq_bind_idealUKernel F C d (dyadicSample outBits κ).eval
        (fun y => POPRFROValue.digest y)
        (fun y => { g.st with
          h1 := h1₁, h3 := h3₁, h2 := Function.update g.st.h2 hk (some y) })
        g.evalXs g.evalInfos h1₁ (fun _ => rfl) h3₁ (fun _ => rfl) (fun _ => hsb)
      split_ifs
      · rw [PMF.bind_map]
        exact hsample
      · rw [PMF.bind_map]
        exact bind_map_eq_bind_idealUKernel F C d
          (stepTableFn outBits κ { keyTag := none, info := info, input := x } g.st.table)
          (fun p => POPRFROValue.digest p.1)
          (fun p => { g.st with
            usedLog := info :: g.st.usedLog, h1 := h1₁, h3 := h3₁,
            table := p.2, h2 := Function.update g.st.h2 hk (some p.1) })
          g.evalXs g.evalInfos h1₁ (fun _ => rfl) h3₁ (fun _ => rfl) (fun _ => hsb)
      · rw [PMF.bind_map]
        exact hsample
      · rw [PMF.bind_map]
        exact hsample

private theorem idealU_step_ro_hashOut_honest (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x info u : List Bool)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 { input := x, info := info, elem := u } = none)
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false (.hashOut x info u) e).map
          (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k (.hashOut x info u) g.st).bind fun (v, st') =>
        (idealUKernel F C d
          { st := st', evalXs := x :: g.evalXs, evalInfos := info :: g.evalInfos }).map
          fun e' => (v, e') := by
  let hk : H2Key := { input := x, info := info, elem := u }
  rw [idealUKernel_of_synced F C d g hsb]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedROStep, idealFnROStep,
    mkUnifiedOfIdeal, h2, h0, h1, false_and, and_false, not_false_eq_true, Bool.false_eq_true,
    ↓reduceIte, idealFnSampleH2, PMF.map_bind]
  trans ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      stepH1Fn F d x h1').bind fun p1 =>
        ((preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
          stepH3Fn F d info h3').bind fun p3 =>
            (dyadicSample outBits κ).eval.map fun y =>
              (POPRFROValue.digest y, mkUnifiedOfIdeal F C d
                { g.st with h2 := Function.update g.st.h2 hk (some y) }
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                p1.2 p3.2)
  · trans (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      (preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
        (stepH1Fn F d x h1').bind fun p1 =>
          (stepH3Fn F d info h3').bind fun p3 =>
            (dyadicSample outBits κ).eval.map fun y =>
              (POPRFROValue.digest y, mkUnifiedOfIdeal F C d
                { g.st with h2 := Function.update g.st.h2 hk (some y) }
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                p1.2 p3.2)
    · congr 1; funext h1'; congr 1; funext h3'; congr 1; funext ⟨h1v, h1₁⟩
      refine stepH3Flagged_bind_eq F C d k info h3' _ _ fun ⟨⟨m, h3₁⟩, b3⟩ => ?_
      dsimp only [hk]
      split_ifs <;> simp [mkUnifiedOfIdeal, h1, PMF.map_comp, Function.comp_def]
    · pmf_swap
  · simp only [stepH1Fn, stepH3Fn, RandomOracle.answerList_bind_answer]
    have hker (h2') := idealUKernel_of_synced F C d
      { st := { g.st with h2 := h2' }, evalXs := x :: g.evalXs, evalInfos := info :: g.evalInfos }
      hsb
    simp only [hker, RandomOracle.answerList_cons, PMF.map_bind, PMF.map_comp, PMF.bind_map,
      PMF.bind_bind, Function.comp_def]
    pmf_swap

private theorem idealU_step_ro_corrupt (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : POPRFROQuery F)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  cases roQ with
  | hashGroup _ _ | hashInfo _ _ | hashChal _ _ _ _ _ _ =>
    exact idealU_step_ro_basic F outBits κ C d k _ (fun _ _ _ h => by cases h) g hsb
  | hashOut x info u =>
    cases h2 : g.st.h2 { input := x, info := info, elem := u } with
    | some y =>
      rw [idealUKernel_of_synced F C d g hsb]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedROStep, idealFnROStep,
        mkUnifiedOfIdeal, h2, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d g hsb _
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact idealU_step_ro_hashOut_c0 F outBits κ C d k x info u g hsb h2 h01
      · by_cases h0 : (0 : Fin 2) ∉ C
        · exact idealU_step_ro_hashOut_c1 F outBits κ C d k x info u g hsb h2 h0
            (hcor.resolve_left h0)
        · rw [idealUKernel_of_synced F C d g hsb]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedROStep, idealFnROStep,
            mkUnifiedOfIdeal, h2, h01, h0, false_and, ↓reduceIte, idealFnSampleH2, PMF.map_comp,
            Prod.map, id_eq]
          exact bind_map_eq_bind_idealUKernel F C d (dyadicSample outBits κ).eval
            (fun y => POPRFROValue.digest y)
            (fun y => { g.st with
              h2 := Function.update g.st.h2 { input := x, info := info, elem := u } (some y) })
            g.evalXs g.evalInfos g.st.h1 (fun _ => rfl) g.st.h3 (fun _ => rfl) (fun _ => hsb)

private theorem idealU_step_ro_backdoor (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : POPRFROQuery F)
    (g : IdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind
        (fun e => (unifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (idealFnROStep F outBits κ C d k roQ g.st).bind fun (v, st') =>
        (idealUKernel F C d {
          st := st'
          evalXs := match roQ with
            | .hashOut x info u =>
              if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧
                  (g.st.h2 { input := x, info := info, elem := u }).isNone then x :: g.evalXs
              else g.evalXs
            | _ => g.evalXs
          evalInfos := match roQ with
            | .hashOut x info u =>
              if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧
                  (g.st.h2 { input := x, info := info, elem := u }).isNone then info :: g.evalInfos
              else g.evalInfos
            | _ => g.evalInfos }).map fun e' => (v, e') := by
  by_cases hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · have hnot : ∀ P, ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ P) :=
      fun _ ⟨h0, h1, _⟩ => hcor.elim h0 h1
    have hres := idealU_step_ro_corrupt F outBits κ C d k roQ g hsb hcor
    cases roQ with
    | hashGroup _ _ | hashInfo _ _ | hashChal _ _ _ _ _ _ => exact hres
    | hashOut x info u => simpa only [hnot, ↓reduceIte] using hres
  · have h0 : (0 : Fin 2) ∉ C := fun h => hcor (Or.inl h)
    have h1 : (1 : Fin 2) ∉ C := fun h => hcor (Or.inr h)
    cases roQ with
    | hashGroup _ _ | hashInfo _ _ | hashChal _ _ _ _ _ _ =>
      exact idealU_step_ro_basic F outBits κ C d k _ (fun _ _ _ h => by cases h) g hsb
    | hashOut x info u =>
      cases h2 : g.st.h2 { input := x, info := info, elem := u } with
      | some y =>
        rw [idealUKernel_of_synced F C d g hsb]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedROStep, idealFnROStep,
          mkUnifiedOfIdeal, h2, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte,
          PMF.pure_map, PMF.pure_bind]
        exact bind_pure_eq_idealUKernel_map F C d g hsb _
      | none =>
        simpa only [h0, h1, h2, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte] using
          idealU_step_ro_hashOut_honest F outBits κ C d k x info u g hsb h2 h0 h1

open Classical in
private theorem deliverServer_dleq_relabel (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (t : ZMod (F.order d)) (ht : t ≠ 0) (a : List Bool) (ha : F.isElem (d, a) = true)
    (hChal : HChalKey → Option (ZMod (F.order d))) :
    let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
    let tweakedPK := F.encode d (t • F.generator d)
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun w =>
      let t1 := F.encode d (w • F.generator d)
      let t2 := F.smul (d, w.val, b)
      let ck : HChalKey :=
        { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      match hChal ck with
      | none =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun ch =>
          let π : DLEQProof := { challenge := ch.val, response := (w + ch * t).val }
          (π, Function.update hChal ck (some ch))
      | some _ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun ch =>
          let π : DLEQProof := { challenge := ch.val, response := (w + ch * t).val }
          (π, hChal)) =
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ch =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun sResp =>
        let π : DLEQProof := { challenge := ch.val, response := sResp.val }
        let t1 := dleqRecomputeT1 F d tweakedPK π
        let t2 := dleqRecomputeT2 F d b a π
        let ck : HChalKey :=
          { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
        let hChal' := match hChal ck with
          | some _ => hChal
          | none => Function.update hChal ck (some ch)
        (π, hChal')) := by
  obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem ha
  rw [← hA]
  intro b tweakedPK
  have hb : b = F.encode d (t⁻¹ • A) := by
    simp only [b, F.smul_encode, ZMod.natCast_zmod_val]
  have htB : t • (t⁻¹ • A) = A := by rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  trans ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ch =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun w =>
        let π : DLEQProof := { challenge := ch.val, response := (w + ch * t).val }
        let ck : HChalKey :=
          { tweakedPK := tweakedPK, evalElem := b, blindedElem := F.encode d A,
            t1 := F.encode d (w • F.generator d), t2 := F.smul (d, w.val, b) }
        let hChal' := match hChal ck with
          | some _ => hChal
          | none => Function.update hChal ck (some ch)
        (π, hChal'))
  · trans ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun w =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun ch =>
          let π : DLEQProof := { challenge := ch.val, response := (w + ch * t).val }
          let ck : HChalKey :=
            { tweakedPK := tweakedPK, evalElem := b, blindedElem := F.encode d A,
              t1 := F.encode d (w • F.generator d), t2 := F.smul (d, w.val, b) }
          let hChal' := match hChal ck with
            | some _ => hChal
            | none => Function.update hChal ck (some ch)
          (π, hChal'))
    · congr 1; funext w
      dsimp only
      cases hChal {
        tweakedPK := tweakedPK, evalElem := b, blindedElem := F.encode d A,
        t1 := F.encode d (w • F.generator d), t2 := F.smul (d, w.val, b) } <;> rfl
    · pmf_swap
  · congr 1; funext ch
    refine Cslib.Tactic.UniformRelabel.uniformOfFintype_map_bijective
      (f := fun w : ZMod (F.order d) => w + ch * t) (Equiv.addRight (ch * t)).bijective fun w => ?_
    have hrec := dleqRecompute_honest F d t w ch (t⁻¹ • A) A htB
    have ht2 : F.smul (d, w.val, b) = F.encode d (w • (t⁻¹ • A)) := by
      rw [hb, F.smul_encode, ZMod.natCast_zmod_val]
    have hck : ({
        tweakedPK := tweakedPK, evalElem := b, blindedElem := F.encode d A,
        t1 := F.encode d (w • F.generator d), t2 := F.smul (d, w.val, b) } : HChalKey) =
      { tweakedPK := tweakedPK, evalElem := b, blindedElem := F.encode d A,
        t1 := dleqRecomputeT1 F d tweakedPK { challenge := ch.val, response := (w + ch * t).val },
        t2 := dleqRecomputeT2 F d b (F.encode d A)
          { challenge := ch.val, response := (w + ch * t).val } } := by
      rw [ht2]
      simp only [tweakedPK, hb, hrec.1, hrec.2]
    rw [hck]

private theorem idealU_step_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (info a : List Bool) (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToServer info a)))) e) =
      (idealFnNetStep F outBits κ C d k (.deliverToServer info a) g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  have hmap : Option.map
      (fun p : POPRFPending × (ZMod (F.order d))ˣ =>
        ({ info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) } : POPRFBlindedReq))
      (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind)) =
      Option.map (fun sb => ({ info := sb.info, blindedMsg := sb.blindedMsg } : POPRFBlindedReq))
        g.st.simBlinded := by
    cases hp : g.st.pending with
    | none => simp [hinv.simBlinded_eq_none hp]
    | some pend =>
      have := hsb (by simp [hp])
      cases hb : g.st.simBlinded with
      | none => simp [hb] at this
      | some sb =>
        obtain ⟨pend', hpend', hinfo, hmsg⟩ := hinv.simBlinded_prop sb hb
        rw [hp, Option.some.injEq] at hpend'
        subst hpend'
        simp [hinfo, hmsg]
  rw [idealUKernel_of_synced F C d g hsb]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedUnflagged, unifiedStep,
    idealFnNetStep, mkUnifiedOfIdeal, hmap]
  by_cases hallow : allowDeliverToServer F C d g.st.serverUsedLog g.st.allowedLog g.st.simResp
      (g.st.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg }) info a =
      true
  · have ha : F.isElem (d, a) = true := by
      simp only [allowDeliverToServer, Bool.and_eq_true] at hallow
      exact hallow.1.2
    simp only [hallow, ↓reduceIte]
    let afterH3 (h1' : List Bool → Option (ZMod (F.order d))ˣ)
        (p3 : ZMod (F.order d) × (List Bool → Option (ZMod (F.order d)))) :
        PMF (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F) × POPRFUnifiedState F d) :=
      if (k + p3.1 == 0) = true then
        PMF.pure (.inr (.inl .ack),
          mkUnifiedOfIdeal F C d g.st
            (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
            h1' p3.2)
      else
        let t : ZMod (F.order d) := k + p3.1
        let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
        let tweakedPK := F.encode d (t • F.generator d)
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ch =>
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun sResp =>
            let π : DLEQProof := { challenge := ch.val, response := sResp.val }
            let t1 := dleqRecomputeT1 F d tweakedPK π
            let t2 := dleqRecomputeT2 F d b a π
            let ck : HChalKey :=
              { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
            let hChal' := match g.st.hChal ck with
              | some _ => g.st.hChal
              | none => open Classical in Function.update g.st.hChal ck (some ch)
            (π, hChal')).map fun (π, hChal') =>
          (.inr (.inl .ack),
            mkUnifiedOfIdeal F C d
              { g.st with
                hChal := hChal',
                simResp := some { info := info, evalElem := b, proof := π },
                serverUsedLog := info :: g.st.serverUsedLog }
              (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
              h1' p3.2)
    trans (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      ((preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
        stepH3Fn F d info h3').bind fun p3 => afterH3 h1' p3
    · congr 1; funext h1'; rw [PMF.bind_bind]
      congr 1; funext h3'
      rw [PMF.map_bind]
      refine stepH3Flagged_bind_eq F C d k info h3' _ (afterH3 h1') fun ⟨⟨m, h3₁⟩, b3⟩ => ?_
      dsimp only [afterH3]
      by_cases ht0 : (k + m == 0) = true
      · simp [ht0, mkUnifiedOfIdeal]
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
        have hne : k + m ≠ 0 := fun h => ht0 (beq_iff_eq.mpr h)
        have hrel := deliverServer_dleq_relabel F d (k + m) hne a ha g.st.hChal
        rw [← hrel, PMF.map_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun w => ?_)
        dsimp only
        cases g.st.hChal _ <;> simp [mkUnifiedOfIdeal, PMF.map_comp, Function.comp_def]
    · simp only [stepH3Fn]
      rw [RandomOracle.answerList_bind_answer]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      pmf_swap with p3
      rcases p3 with ⟨m, h3₁⟩
      dsimp only [afterH3]
      by_cases ht0 : (k + m == 0) = true
      · simp only [ht0, ↓reduceIte, PMF.pure_bind]
        exact bind_pure_eq_idealUKernel_map F C d { g with st := { g.st with h3 := h3₁ } } hsb _
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
          Function.comp_def]
        have hker : ∀ hc r, idealUKernel F C d
            { st := { g.st with
                h3 := h3₁, hChal := hc, simResp := some r,
                serverUsedLog := info :: g.st.serverUsedLog },
              evalXs := g.evalXs, evalInfos := g.evalInfos } =
          (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
            (preH3 F d g.evalInfos h3₁).map fun h3' =>
              mkUnifiedOfIdeal F C d
                { g.st with
                  h3 := h3₁, hChal := hc, simResp := some r,
                  serverUsedLog := info :: g.st.serverUsedLog }
                (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind))
                h1' h3' := fun hc r => idealUKernel_of_synced F C d _ hsb
        simp only [hker, PMF.map_bind, PMF.map_comp, Function.comp_def]
        pmf_swap
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _

private theorem idealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (b : List Bool) (π : DLEQProof) (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToClient b π)))) e) =
      (idealFnNetStep F outBits κ C d k (.deliverToClient b π) g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  rw [idealUKernel_of_synced F C d g hsb]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedUnflagged, unifiedStep,
    idealFnNetStep, mkUnifiedOfIdeal]
  cases hp : g.st.pending with
  | none =>
    simp only [hinv.simBlinded_eq_none hp, Option.bind_none, PMF.pure_map, PMF.pure_bind,
      Prod.map, id_eq]
    simpa only [hp, Option.bind_none, mkUnifiedOfIdeal] using
      bind_pure_eq_idealUKernel_map F C d g hsb
        (.inr (.inl POPRFNetR.ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
  | some pend =>
    have := hsb (by simp [hp])
    cases hb : g.st.simBlinded with
    | none => simp [hb] at this
    | some sb =>
      obtain ⟨pend', hpend', hinfo, hmsg⟩ := hinv.simBlinded_prop sb hb
      rw [hp, Option.some.injEq] at hpend'
      subst hpend'
      simp only [Option.bind_some, Option.map_some, hinfo, ← hmsg]
      by_cases hallow :
          allowDeliverToClient F C d g.st.committedKey g.st.simResp pend.info b π = true
      · cases hpk : g.st.committedKey with
        | none =>
          rw [hpk] at hallow
          simp only [hallow, ↓reduceIte, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
          simpa only [hp, hb, Option.bind_some, Option.map_some, mkUnifiedOfIdeal, hpk] using
            bind_pure_eq_idealUKernel_map F C d g hsb
              (.inr (.inl POPRFNetR.ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
        | some pk =>
          rw [hpk] at hallow
          have h1 : (1 : Fin 2) ∉ C := by
            simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at hallow
            exact hallow.1.1.1.1.1.1
          have hlt_honest : (0 : Fin 2) ∉ C →
              g.st.usedLog.count pend.info < g.st.allowedLog.count pend.info := by
            intro h0
            have hresp : g.st.simResp = some { info := pend.info, evalElem := b, proof := π } := by
              simp only [allowDeliverToClient, h0, ↓reduceIte, Bool.and_eq_true,
                beq_iff_eq] at hallow
              exact hallow.1.1.1.1.2
            obtain ⟨hcnt, hle, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 _ hresp
            have hci := hcnt pend.info
            dsimp only at hci hle
            simp only [↓reduceIte] at hci
            omega
          let afterH3 (h1' : List Bool → Option (ZMod (F.order d))ˣ)
              (p3 : ZMod (F.order d) × (List Bool → Option (ZMod (F.order d)))) :
              PMF (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F) × POPRFUnifiedState F d) :=
            let tweakedPK := tweakPKWord F d pk p3.1.val
            if tweakedPK == F.encode d 0 then
              PMF.pure (.inr (.inl .ack),
                mkUnifiedOfIdeal F C d g.st (some (pend, sb.blind)) h1' p3.2)
            else
              let t1 := dleqRecomputeT1 F d tweakedPK π
              let t2 := dleqRecomputeT2 F d b sb.blindedMsg π
              let ck : HChalKey :=
                { tweakedPK := tweakedPK, evalElem := b, blindedElem := sb.blindedMsg,
                  t1 := t1, t2 := t2 }
              (stepHChalFn F d ck g.st.hChal).bind fun (cVal, hChal') =>
                if cVal.val == π.challenge then
                  let resp' := if (0 : Fin 2) ∈ C then g.st.simResp else none
                  let key : POPRFTableKey :=
                    { keyTag := if (0 : Fin 2) ∈ C then some pk else none,
                      info := pend.info, input := pend.input }
                  (stepTableFn outBits κ key g.st.table).map fun (y, tab') =>
                    (.inr (.inl .ack), mkUnifiedOfIdeal F C d
                      { g.st with
                        pending := none, ready := some y, table := tab',
                        hChal := hChal', simResp := resp', simBlinded := none }
                      none h1' p3.2)
                else
                  PMF.pure (.inr (.inl .ack),
                    mkUnifiedOfIdeal F C d { g.st with hChal := hChal' }
                      (some (pend, sb.blind)) h1' p3.2)
          trans (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
            ((preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
              stepH3Fn F d pend.info h3').bind fun p3 => afterH3 h1' p3
          · congr 1; funext h1'; rw [PMF.bind_bind]
            congr 1; funext h3'
            simp only [hallow, ↓reduceIte, PMF.map_bind]
            refine stepH3Flagged_bind_eq F C d k pend.info h3' _ (afterH3 h1')
              fun ⟨⟨m, h3₁⟩, b3⟩ => ?_
            dsimp only [afterH3]
            by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
            · simp [htw, mkUnifiedOfIdeal, hpk]
            · simp only [htw, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
              refine stepHChalFlagged_bind_eq F C d _ g.st.hChal _ _
                fun ⟨⟨cVal, hChal'⟩, bChal⟩ => ?_
              by_cases hchk : (cVal.val == π.challenge) = true
              · by_cases h0 : (0 : Fin 2) ∈ C
                · simp only [hchk, h0, h1, ↓reduceIte]
                  split_ifs <;> simp [mkUnifiedOfIdeal, hpk, h1, PMF.map_comp,
                    Function.comp_def]
                · simp [hchk, h0, h1, mkUnifiedOfIdeal, hpk, PMF.map_comp, Function.comp_def]
              · simp [hchk, mkUnifiedOfIdeal, hpk]
          · simp only [hallow, ↓reduceIte, stepH3Fn]
            rw [RandomOracle.answerList_bind_answer]
            simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
            pmf_swap with p3
            rcases p3 with ⟨m, h3₁⟩
            dsimp only [afterH3]
            by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
            · simp only [htw, ↓reduceIte, PMF.pure_bind]
              simpa only [hp, hb, Option.bind_some, Option.map_some, mkUnifiedOfIdeal, hpk] using
                bind_pure_eq_idealUKernel_map F C d { g with st := { g.st with h3 := h3₁ } } hsb
                  (.inr (.inl POPRFNetR.ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
            · simp only [htw, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind]
              pmf_swap with ch
              rcases ch with ⟨cVal, hChal'⟩
              by_cases hchk : (cVal.val == π.challenge) = true
              · by_cases h0 : (0 : Fin 2) ∈ C
                · simp only [hchk, h0, ↓reduceIte, PMF.bind_map, Function.comp_def]
                  conv_rhs =>
                    arg 2; ext p
                    rw [idealUKernel_of_synced F C d _ (fun h => by simp at h), PMF.map_bind]
                  simp only [mkUnifiedOfIdeal, h1, hpk, Option.bind_none, ↓reduceIte,
                    PMF.map_comp, Function.comp_def]
                  pmf_swap
                · have hlt := hlt_honest h0
                  simp only [hchk, h0, hlt, ↓reduceIte, PMF.bind_map, Function.comp_def]
                  conv_rhs =>
                    arg 2; ext p
                    rw [idealUKernel_of_synced F C d _ (fun h => by simp at h), PMF.map_bind]
                  simp only [mkUnifiedOfIdeal, h1, hpk, Option.bind_none, ↓reduceIte,
                    PMF.map_comp, Function.comp_def]
                  pmf_swap
              · simp only [hchk, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
                simpa only [hp, hb, Option.bind_some, Option.map_some, mkUnifiedOfIdeal, hpk] using
                  bind_pure_eq_idealUKernel_map F C d
                    { g with st := { g.st with h3 := h3₁, hChal := hChal' } } hsb
                    (.inr (.inl POPRFNetR.ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
      · simp only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind,
          Prod.map, id_eq]
        simpa only [hp, hb, Option.bind_some, Option.map_some, mkUnifiedOfIdeal] using
          bind_pure_eq_idealUKernel_map F C d g hsb
            (.inr (.inl POPRFNetR.ack) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))

private theorem idealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : POPRFNetQ)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl netQ))) e) =
      (idealFnNetStep F outBits κ C d k netQ g.st).bind fun (r, st') =>
        (idealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  cases netQ with
  | deliverToServer info a =>
    exact idealU_step_net_deliverServer F outBits κ C d k info a g hinv hsb
  | deliverToClient b π =>
    exact idealU_step_net_deliverClient F outBits κ C d k b π g hinv hsb
  | readParams | readPK | readResponse =>
    rw [idealUKernel_of_synced F C d g hsb]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedUnflagged, unifiedStep,
      idealFnNetStep, mkUnifiedOfIdeal, PMF.pure_map, PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _
  | readBlinded =>
    have hmap : Option.map
        (fun p : POPRFPending × (ZMod (F.order d))ˣ =>
          ({ info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) } : POPRFBlindedReq))
        (g.st.pending.bind fun pend => g.st.simBlinded.map fun sb => (pend, sb.blind)) =
        Option.map (fun sb => ({ info := sb.info, blindedMsg := sb.blindedMsg } : POPRFBlindedReq))
          g.st.simBlinded := by
      cases hp : g.st.pending with
      | none => simp [hinv.simBlinded_eq_none hp]
      | some pend =>
        have := hsb (by simp [hp])
        cases hb : g.st.simBlinded with
        | none => simp [hb] at this
        | some sb =>
          obtain ⟨pend', hpend', hinfo, hmsg⟩ := hinv.simBlinded_prop sb hb
          rw [hp, Option.some.injEq] at hpend'
          subst hpend'
          simp [hinfo, hmsg]
    rw [idealUKernel_of_synced F C d g hsb]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedUnflagged, unifiedStep,
      idealFnNetStep, mkUnifiedOfIdeal, hmap, PMF.pure_map, PMF.pure_bind]
    exact bind_pure_eq_idealUKernel_map F C d g hsb _
  | registerPK pk =>
    rw [idealUKernel_of_synced F C d g hsb]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, unifiedUnflagged, unifiedStep,
      idealFnNetStep, mkUnifiedOfIdeal]
    by_cases hreg :
        (decide ((0 : Fin 2) ∈ C) && g.st.committedKey.isNone && F.isElem (d, pk)) = true
    · simp only [hreg, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d
        { g with st := { g.st with committedKey := some pk } } hsb _
    · simp only [hreg, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
      exact bind_pure_eq_idealUKernel_map F C d g hsb _

private theorem idealU_step_inl_serverEval (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info inp : List Bool)
    (g : IdealGhost F d) (hi : (0 : Fin 2) ∉ C) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (0, .serverEval info inp)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (0, .serverEval info inp)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  simp only [idealUKernel, unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler,
    mkUnifiedOfIdeal, hi, ↓reduceIte, not_false_eq_true, true_and, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  trans (pendingDist F d g.st).bind fun p =>
    ((preH1 F d g.evalXs g.st.h1).bind fun h1' => stepH1Fn F d inp h1').bind fun p1 =>
      ((preH3 F d g.evalInfos g.st.h3).bind fun h3' => stepH3Fn F d info h3').bind fun p3 =>
        (stepTableFn outBits κ { keyTag := none, info := info, input := inp } g.st.table).map
          fun (y, tab') => (some (POPRFOutput.value y),
            mkUnifiedOfIdeal F C d { g.st with table := tab' } p p1.2 p3.2)
  · congr 1; funext p
    trans (preH1 F d g.evalXs g.st.h1).bind fun h1' =>
      (preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
        (stepH3Fn F d info h3').bind fun p3 =>
          (stepH1Fn F d inp h1').bind fun p1 =>
            (stepTableFn outBits κ { keyTag := none, info := info, input := inp } g.st.table).map
              fun (y, tab') => (some (POPRFOutput.value y),
                mkUnifiedOfIdeal F C d { g.st with table := tab' } p p1.2 p3.2)
    · congr 1; funext h1'; congr 1; funext h3'
      rw [PMF.map_bind]
      refine stepH3Flagged_bind_eq F C d k info h3' _ _ fun ⟨⟨m, h3₁⟩, b3⟩ => ?_
      by_cases ht0 : (k + m == 0) = true <;>
        simp [ht0, mkUnifiedOfIdeal, PMF.map_bind, PMF.map_comp, Function.comp_def]
    · pmf_swap
  · simp only [stepH1Fn, stepH3Fn, RandomOracle.answerList_bind_answer,
      RandomOracle.answerList_cons, PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_bind,
      Function.comp_def]
    have hpd : ∀ tab', pendingDist F d { g.st with table := tab' } = pendingDist F d g.st :=
      fun _ => rfl
    simp only [hpd]
    pmf_swap

private theorem idealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : POPRFInput)
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) :
    (idealUKernel F C d g).bind
        (fun e => unifiedUnflagged F outBits κ C d k false (.inl (i, x)) e) =
      (idealGhostHandler F outBits κ C d k (.inl (i, x)) g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · cases x <;>
      simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ _ | poll =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
      | publicKey | allow _ =>
        simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi, idealUKernel,
          pendingDist, mkUnifiedOfIdeal, ← PMF.bind_pure_comp, Function.comp_def]
      | serverEval info inp => exact idealU_step_inl_serverEval F outBits κ C d k info inp g hi
    · have h1 : i = 1 := by omega
      subst h1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      cases x with
      | params | serverEval _ _ | allow _ =>
        simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi,
          ← PMF.bind_pure_comp, Function.comp_def]
      | publicKey | poll =>
        simp [unifiedUnflagged, unifiedStep, h10, idealGhostHandler, idealFnHandler, hi,
          idealUKernel, pendingDist, mkUnifiedOfIdeal, ← PMF.bind_pure_comp, Function.comp_def]
      | eval info inp =>
        cases hp : g.st.pending with
        | some _ =>
          cases hb : g.st.simBlinded <;>
            simp [unifiedUnflagged, unifiedStep, h10, hp, hb, idealGhostHandler, idealFnHandler,
              hi, idealUKernel, pendingDist, mkUnifiedOfIdeal, ← PMF.bind_pure_comp, pmf_norm]
        | none =>
          have hsb : g.st.simBlinded = none := hinv.simBlinded_eq_none hp
          simp only [unifiedUnflagged, unifiedStep, h10, hp, hsb, idealGhostHandler, idealFnHandler,
            stepH1Fn, hi, Option.isNone_none, not_false_eq_true, and_self, ↓reduceIte,
            idealUKernel, pendingDist, mkUnifiedOfIdeal, RandomOracle.answerList_cons, pmf_norm,
            Prod.map, id_eq]
          trans ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
              RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ) inp h1').bind
              fun p1 =>
                (preH3 F d g.evalInfos g.st.h3).bind fun h3' =>
                  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
                    ((none : Option (POPRFOutput F.Desc)), mkUnifiedOfIdeal F C d
                      { g.st with pending := some { info := info, input := inp }, ready := none }
                      (some ({ info := info, input := inp }, rSim)) p1.2 h3')
          · simp only [mkUnifiedOfIdeal, hi, ↓reduceIte]
            pmf_swap
          · rw [RandomOracle.answerList_bind_answer]
            simp only [PMF.bind_bind, mkUnifiedOfIdeal, hi, ↓reduceIte]
            pmf_swap

private theorem idealU_keep_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : POPRFROQuery F)
    (st : POPRFIdealFnState F d) (hinv : IdealUInv F C d st)
    {v : POPRFROValue} {st' : POPRFIdealFnState F d}
    (hm : (v, st') ∈ (idealFnROStep F outBits κ C d k roQ st).support) :
    IdealUInv F C d st' := by
  classical
  have hkeepFields : ∀ (st₂ : POPRFIdealFnState F d),
      st₂.pending = st.pending → st₂.simBlinded = st.simBlinded → st₂.simResp = st.simResp →
      st₂.allowedLog = st.allowedLog → st₂.usedLog = st.usedLog →
      st₂.serverUsedLog = st.serverUsedLog → IdealUInv F C d st₂ := by
    intro st₂ h₁ h₂ h₃ h₄ h₅ h₆
    exact {
      clientCorrupt_pending := fun hc => h₁.trans (hinv.clientCorrupt_pending hc)
      honest_resp := fun h01 => by
        rw [h₁, h₂, h₃, h₄, h₅, h₆]; exact hinv.honest_resp h01
      simBlinded_prop := fun sb hsb => by
        rw [h₂] at hsb; rw [h₁]; exact hinv.simBlinded_prop sb hsb }
  cases roQ with
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · supp_cases hm [idealFnROStep, hdd]
      exact hkeepFields _ rfl rfl rfl rfl rfl rfl
    · supp_cases hm [idealFnROStep, hdd, Bool.false_eq_true]
      exact hkeepFields _ rfl rfl rfl rfl rfl rfl
  | hashInfo d' info =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · supp_cases hm [idealFnROStep, hdd]
      exact hkeepFields _ rfl rfl rfl rfl rfl rfl
    · supp_cases hm [idealFnROStep, hdd, Bool.false_eq_true]
      exact hkeepFields _ rfl rfl rfl rfl rfl rfl
  | hashChal d' y b a t1 t2 =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · supp_cases hm [idealFnROStep, hdd]
      exact hkeepFields _ rfl rfl rfl rfl rfl rfl
    · supp_cases hm [idealFnROStep, hdd, Bool.false_eq_true]
      exact hkeepFields _ rfl rfl rfl rfl rfl rfl
  | hashOut x info u =>
    cases h2 : st.h2 { input := x, info := info, elem := u } with
    | some y =>
      supp_cases hm [idealFnROStep, h2]
      exact hinv
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · cases hdec : decodeDLogWord F d u with
        | none =>
          supp_cases hm [idealFnROStep, idealFnSampleH2, h2, h01.1, h01.2, not_false_eq_true,
            and_self, hdec]
          exact hkeepFields _ rfl rfl rfl rfl rfl rfl
        | some u0 =>
          by_cases hu0 : (u0 == 0) = true
          · supp_cases hm [idealFnROStep, idealFnSampleH2, h2, h01.1, h01.2, not_false_eq_true,
              and_self, hdec, hu0]
            exact hkeepFields _ rfl rfl rfl rfl rfl rfl
          · supp_cases hm [idealFnROStep, h2, h01.1, h01.2, not_false_eq_true, and_self, hdec,
              hu0, Bool.false_eq_true]
            exact hkeepFields _ rfl rfl rfl rfl rfl rfl
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · simp only [idealFnROStep, h2, h10.1, h10.2, not_true_eq_false, not_false_eq_true,
            and_self, ↓reduceIte] at hm
          rw [PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨⟨h1v, h1'⟩, _, hm⟩
          rw [PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨⟨m, h3'⟩, _, hm⟩
          split_ifs at hm
          · supp_cases hm [idealFnSampleH2]; exact hkeepFields _ rfl rfl rfl rfl rfl rfl
          · supp_cases hm
            exact {
              clientCorrupt_pending := fun hc => hinv.clientCorrupt_pending hc
              honest_resp := fun h => absurd h10.2 h.2
              simBlinded_prop := fun sb hsb => hinv.simBlinded_prop sb hsb }
          · supp_cases hm [idealFnSampleH2]; exact hkeepFields _ rfl rfl rfl rfl rfl rfl
          · supp_cases hm [idealFnSampleH2]; exact hkeepFields _ rfl rfl rfl rfl rfl rfl
        · supp_cases hm [idealFnROStep, idealFnSampleH2, h2, h01, h10]
          exact hkeepFields _ rfl rfl rfl rfl rfl rfl

private theorem idealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : POPRFNetQ)
    (st : POPRFIdealFnState F d) (hinv : IdealUInv F C d st)
    {r : POPRFNetR F.Desc} {st' : POPRFIdealFnState F d}
    (hm : (r, st') ∈ (idealFnNetStep F outBits κ C d k netQ st).support) :
    IdealUInv F C d st' := by
  classical
  cases netQ with
  | readParams | readPK | readBlinded | readResponse =>
    supp_cases hm [idealFnNetStep]
    exact hinv
  | registerPK pk =>
    by_cases hreg :
        (decide ((0 : Fin 2) ∈ C) && st.committedKey.isNone && F.isElem (d, pk)) = true
    · supp_cases hm [idealFnNetStep, hreg]
      exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
    · supp_cases hm [idealFnNetStep, hreg, Bool.false_eq_true]
      exact hinv
  | deliverToServer info a =>
    by_cases hallow : allowDeliverToServer F C d st.serverUsedLog st.allowedLog st.simResp
        (st.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg }) info a = true
    · simp only [idealFnNetStep, hallow, ↓reduceIte] at hm
      rw [PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨m, h3'⟩, _, hm⟩
      by_cases ht0 : (k + m == 0) = true
      · supp_cases hm [ht0]
        exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
      · supp_cases hm [ht0, Bool.false_eq_true]
        refine ⟨hinv.clientCorrupt_pending, fun h01 => ⟨(fun h => nomatch h), fun resp hresp => ?_⟩,
          hinv.simBlinded_prop⟩
        cases hresp
        have ha' := hallow
        simp only [allowDeliverToServer, h01.2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          Option.isNone_iff_eq_none, beq_iff_eq] at ha'
        have hnone : st.simResp = none := ha'.1.1.2.1
        have hlt : st.serverUsedLog.count info < st.allowedLog.count info := ha'.1.1.1.2
        have hbl : st.simBlinded.isSome = true := by
          cases hb : st.simBlinded with
          | none => simp [hb] at ha'
          | some _ => rfl
        have hpend : st.pending.isSome = true := by
          cases hb : st.simBlinded with
          | none => simp [hb] at ha'
          | some sb =>
            obtain ⟨pend, hpend, -⟩ := hinv.simBlinded_prop sb hb
            simp [hpend]
        refine ⟨fun i => ?_, ?_, hpend, hbl⟩
        · have heq := (hinv.honest_resp h01).1 hnone i
          by_cases hi : i = info
          · subst hi
            simp [heq]
          · simp [hi, Ne.symm hi, heq]
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
          omega
    · supp_cases hm [idealFnNetStep, hallow, Bool.false_eq_true]
      exact hinv
  | deliverToClient b π =>
    have hkeepFields : ∀ (st₂ : POPRFIdealFnState F d),
        st₂.pending = st.pending → st₂.simBlinded = st.simBlinded → st₂.simResp = st.simResp →
        st₂.allowedLog = st.allowedLog → st₂.usedLog = st.usedLog →
        st₂.serverUsedLog = st.serverUsedLog → IdealUInv F C d st₂ := by
      intro st₂ h₁ h₂ h₃ h₄ h₅ h₆
      exact {
        clientCorrupt_pending := fun hc => h₁.trans (hinv.clientCorrupt_pending hc)
        honest_resp := fun h01 => by
          rw [h₁, h₂, h₃, h₄, h₅, h₆]
          exact hinv.honest_resp h01
        simBlinded_prop := fun sb hsb => by
          rw [h₂] at hsb
          rw [h₁]
          exact hinv.simBlinded_prop sb hsb }
    cases hsb : st.simBlinded with
    | none =>
      supp_cases hm [idealFnNetStep, hsb]
      exact hinv
    | some sb =>
      cases hpk : st.committedKey with
      | none =>
        by_cases hallow : allowDeliverToClient F C d none st.simResp sb.info b π = true
        · supp_cases hm [idealFnNetStep, hsb, hpk, hallow]
          exact hinv
        · supp_cases hm [idealFnNetStep, hsb, hpk, hallow, Bool.false_eq_true]
          exact hinv
      | some pk =>
        by_cases hallow :
            allowDeliverToClient F C d (some pk) st.simResp sb.info b π = true
        · simp only [idealFnNetStep, hsb, hpk, hallow, ↓reduceIte] at hm
          rw [PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨⟨m, h3'⟩, _, hm⟩
          by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
          · supp_cases hm [htw]
            exact hkeepFields _ rfl hsb.symm rfl rfl rfl rfl
          · simp only [htw, Bool.false_eq_true, ↓reduceIte] at hm
            rw [PMF.mem_support_bind_iff] at hm
            rcases hm with ⟨⟨cVal, hChal'⟩, _, hm⟩
            by_cases hchk : (cVal.val == π.challenge) = true
            · simp only [hchk, ↓reduceIte] at hm
              obtain ⟨pend, hpend, hinfo, -⟩ := hinv.simBlinded_prop sb hsb
              simp only [hpend] at hm
              by_cases h0 : (0 : Fin 2) ∈ C
              · supp_cases hm [h0]
                exact ⟨fun _ => rfl, fun h01 => absurd h0 h01.1, fun _ h => nomatch h⟩
              · by_cases hlt : st.usedLog.count pend.info < st.allowedLog.count pend.info
                · supp_cases hm [h0, hlt]
                  refine ⟨fun _ => rfl, fun h01 => ⟨fun _ i => ?_, fun _ h => nomatch h⟩,
                    fun _ h => nomatch h⟩
                  have hresp :
                      st.simResp = some { info := sb.info, evalElem := b, proof := π } := by
                    simp only [allowDeliverToClient, h0, ↓reduceIte, Bool.and_eq_true,
                      beq_iff_eq] at hallow
                    exact hallow.1.1.1.1.2
                  have hcnt := ((hinv.honest_resp h01).2 _ hresp).1 i
                  dsimp only at hcnt
                  rw [hinfo] at hcnt
                  by_cases hi : i = pend.info
                  · subst hi
                    simp at hcnt ⊢
                    omega
                  · simp [hi, Ne.symm hi] at hcnt ⊢
                    omega
                · supp_cases hm [h0, hlt]
                  refine ⟨fun hc => absurd hc ?_, fun h01 => ?_, fun _ h => nomatch h⟩
                  · simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq] at hallow
                    exact hallow.1.1.1.1.1.1
                  · have hresp :
                        st.simResp = some { info := sb.info, evalElem := b, proof := π } := by
                      simp only [allowDeliverToClient, h0, ↓reduceIte, Bool.and_eq_true,
                        beq_iff_eq] at hallow
                      exact hallow.1.1.1.1.2
                    obtain ⟨hcnt, hle, -⟩ := (hinv.honest_resp h01).2 _ hresp
                    have hci := hcnt pend.info
                    dsimp only at hci hle
                    rw [hinfo] at hci hle
                    simp only [↓reduceIte] at hci
                    omega
            · supp_cases hm [hchk, Bool.false_eq_true]
              exact hkeepFields _ rfl hsb.symm rfl rfl rfl rfl
        · supp_cases hm [idealFnNetStep, hsb, hpk, hallow, Bool.false_eq_true]
          exact hinv

private theorem idealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st)
    (y : POPRFExecSpec F q × IdealGhost F d)
    (hy : y ∈ (idealGhostHandler F outBits κ C d k q g).support) :
    IdealUInv F C d y.2.st := by
  supp_cases hy [idealGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · supp_cases hm [idealFnHandler, hi]
      exact hinv
    · by_cases h0 : i = 0
      · subst h0
        cases x with
        | params | publicKey | eval _ _ | poll =>
          supp_cases hm [idealFnHandler, hi]
          exact hinv
        | allow info =>
          supp_cases hm [idealFnHandler, hi]
          refine ⟨hinv.clientCorrupt_pending, fun h01 => ⟨(hinv.honest_resp h01).1,
            fun resp hresp => ?_⟩, hinv.simBlinded_prop⟩
          obtain ⟨hcnt, hle, hp, hb⟩ := (hinv.honest_resp h01).2 resp hresp
          refine ⟨hcnt, ?_, hp, hb⟩
          simp only [List.count_cons, beq_iff_eq]
          split_ifs <;> omega
        | serverEval info inp =>
          supp_cases hm [idealFnHandler, hi]
          exact ⟨hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
      · have h1 : i = 1 := by omega
        subst h1
        cases x with
        | params | publicKey | poll | serverEval _ _ | allow _ =>
          supp_cases hm [idealFnHandler, hi, h0]
          exact hinv
        | eval info inp =>
          cases hp : g.st.pending with
          | some _ =>
            supp_cases hm [idealFnHandler, hi, h0, hp]
            exact hinv
          | none =>
            supp_cases hm [idealFnHandler, hi, h0, hp]
            have hsb := hinv.simBlinded_eq_none hp
            refine ⟨fun h => absurd h hi, fun h01 => ⟨(hinv.honest_resp h01).1,
              fun resp hresp => ?_⟩, fun sb h => by simp [hsb] at h⟩
            have := ((hinv.honest_resp h01).2 resp hresp).2.2.1
            simp [hp] at this
  · supp_cases hm [idealFnHandler]
    exact hinv
  · simp only [idealFnHandler] at hm
    rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨st₁, hms, hmn⟩
    obtain ⟨hinv₁, -⟩ := idealU_sync_inv F C d g.st hinv hms
    supp_cases hmn with ⟨⟨nr, st₂⟩, hmn', _, hst⟩
    rw [← hst]
    exact idealU_keep_net F outBits κ C d k netQ st₁ hinv₁ hmn'
  · by_cases hi : i ∈ C
    · simp only [idealFnHandler, hi, ↓reduceIte] at hm
      rw [PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨st₁, hms, hmr⟩
      obtain ⟨hinv₁, -⟩ := idealU_sync_inv F C d g.st hinv hms
      supp_cases hmr with ⟨⟨v, st₂⟩, hmr', _, hst⟩
      rw [← hst]
      exact idealU_keep_ro F outBits κ C d k roQ st₁ hinv₁ hmr'
    · supp_cases hm [idealFnHandler, hi]
      exact hinv
  · simp only [idealFnHandler] at hm
    rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨st₁, hms, hmr⟩
    obtain ⟨hinv₁, -⟩ := idealU_sync_inv F C d g.st hinv hms
    supp_cases hmr with ⟨⟨v, st₂⟩, hmr', _, hst⟩
    rw [← hst]
    exact idealU_keep_ro F outBits κ C d k roQ st₁ hinv₁ hmr'

private theorem idealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (g : IdealGhost F d) (hinv : IdealUInv F C d g.st) :
    (idealUKernel F C d g).bind (fun e => unifiedUnflagged F outBits κ C d k false q e) =
      (idealGhostHandler F outBits κ C d k q g).bind fun y =>
        (idealUKernel F C d y.2).map fun e' => (y.1, e') := by
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact idealU_step_inl F outBits κ C d k i x g hinv
  · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, ← PMF.bind_pure_comp,
      Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁, -⟩ := idealU_sync_inv F C d g.st hinv hm₁
    simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using
      idealU_step_net F outBits κ C d k netQ { g with st := st₁ } hinv₁ hsb₁
  · by_cases hi : i ∈ C
    · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
      simp only [idealGhostHandler, idealFnHandler, hi, ↓reduceIte, unifiedUnflagged, unifiedStep,
        PMF.map_bind, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
      obtain ⟨_, hsb₁, -⟩ := idealU_sync_inv F C d g.st hinv hm₁
      have hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C := by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      have hro := idealU_step_ro_corrupt F outBits κ C d k roQ { g with st := st₁ } hsb₁ hcor
      have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inl (some v))) :
        RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))) id)) hro
      simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
      exact hwrap
    · simp [unifiedUnflagged, unifiedStep, idealGhostHandler, idealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · rw [← idealUKernel_sync F C d g, PMF.bind_bind]
    simp only [idealGhostHandler, idealFnHandler, unifiedUnflagged, unifiedStep, PMF.map_bind,
      PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨_, hsb₁, hh2⟩ := idealU_sync_inv F C d g.st hinv hm₁
    have hro := idealU_step_ro_backdoor F outBits κ C d k roQ { g with st := st₁ } hsb₁
    have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inr v)) :
      RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))) id)) hro
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, hh2] at hwrap ⊢
    cases roQ <;> exact hwrap

/-- **Universal flagged ideal execution:** for every `C`, `d`, and `k`, `idealFnHandler` has the
exact same output law as `withBadFlag (unifiedStep F outBits κ C d k false)`. -/
theorem eval_idealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (POPRFExecSpec F) α) :
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k) P
        { committedKey := if (0 : Fin 2) ∈ C then none
                          else some (F.encode d (k • F.generator d)) }).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)) P
        ({ committedKey := if (0 : Fin 2) ∈ C then none
                           else some (F.encode d (k • F.generator d)) }, false)).map Prod.fst := by
  let ck₀ : Option (List Bool) :=
    if (0 : Fin 2) ∈ C then none else some (F.encode d (k • F.generator d))
  let st₀ : POPRFIdealFnState F d := { committedKey := ck₀ }
  let u₀ : POPRFUnifiedState F d := { committedKey := ck₀ }
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (idealFnHandler F outBits κ C d k) (idealGhostHandler F outBits κ C d k)
    (unifiedUnflagged F outBits κ C d k false) (fun g : IdealGhost F d => g.st)
    (idealUKernel F C d) (fun g : IdealGhost F d => IdealUInv F C d g.st) st₀ { st := st₀ } u₀
    rfl
    ⟨fun _ => rfl, fun _ => ⟨fun _ _ => rfl, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
    (fun q g => by
      simp only [idealGhostHandler, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _)
    (fun q g hg r g' hy => idealU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => idealU_step F outBits κ C d k q g hg)
    (by
      simp only [idealUKernel, pendingDist, preH1, preH3, RandomOracle.answerList, PMF.pure_bind,
        PMF.pure_map, mkUnifiedOfIdeal, st₀, u₀]
      congr 1
      split_ifs <;> rfl)
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (unifiedStep F outBits κ C d k false) (unifiedUnflagged F outBits κ C d k false)
    (fun _ _ => rfl) P u₀ false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← hflag]
  rfl

end Cslib.Crypto.Protocols.UC.POPRF

end
