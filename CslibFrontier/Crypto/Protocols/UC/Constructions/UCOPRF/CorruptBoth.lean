/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sim
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Model
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Exact Both-Corrupted Black-Box Execution Equality for Hashed-DH (`2HashDH`) UC OPRF

This module proves exact black-box execution equality between `oprfReal F gen outBits` and
`(foprf gen outBits).toProtocol` with ideal-side simulator `oprfSim F outBits` at the fixed
both-corrupted set `C = {0, 1}` in the typed pull and programmable-RO model:

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprf_corruptBoth`:
  `(exec (oprfReal F gen outBits) A {0, 1} Z κ z).eval =`
  `(exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) {0, 1} Z κ z).eval`.

This exact fixed-corruption (`C = {0, 1}`) execution equality is an original lemma for the
local typed pull and programmable-RO model: it quantifies over every typed adversary `A` and
establishes the output-law equality component of black-box dummy-adversary emulation (while strict
machine PPT execution remains open in `#6043`; background: [Canetti2020], Feb 11, 2020 revision).

Since both parties are corrupted, the party-input steps are inert while the oracle and network
steps still execute; reducing both sides via `eval_exec_oprfReal_eq_realFn` (`Model.lean`) and
`eval_exec_oprfIdeal_eq_idealFn` (`IdealModel.lean`) shows that both match the pure function-table
RO handler `corruptBothHandler`. Exact simulation for `C = {0}` and the Gap-CDH and one-more gap
Diffie–Hellman reductions for `C = ∅` and `C = {1}` are not proved here; they remain tracked in
`#8377` and `#5293`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprf_corruptBoth`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, Feb 11, 2020
  revision): Sections 4.3.1–4.3.2 (dummy adversary and black-box simulation), Section 4.4
  (variants including perfect emulation), and Section 6.1 (universal composition), cited as
  background for the original fixed-corruption lemma proved here in the local model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Shared pure-RO reference handler for `C = {0, 1}` -/

private noncomputable def corruptBothHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFROQuery F → Option OPRFROValue) PMF (OPRFExecSpec F q)
  | .inl _, ro => PMF.pure (none, ro)
  | .inr (.inl _), ro => PMF.pure (.inl none, ro)
  | .inr (.inr (.inl .readParams)), ro => PMF.pure (.inr (.inl (.params d)), ro)
  | .inr (.inr (.inl .readBlinded)), ro => PMF.pure (.inr (.inl (.msg none)), ro)
  | .inr (.inr (.inl .readResponse)), ro => PMF.pure (.inr (.inl (.msg none)), ro)
  | .inr (.inr (.inl (.deliverToServer _))), ro => PMF.pure (.inr (.inl .ack), ro)
  | .inr (.inr (.inl (.deliverToClient _))), ro => PMF.pure (.inr (.inl .ack), ro)
  | .inr (.inr (.inr (.inl (_, roQ)))), ro =>
    (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inl (some v))), ro')
  | .inr (.inr (.inr (.inr roQ))), ro =>
    (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), ro')

/-! ### Real side (`oprfReal` on `C = {0, 1}`) -/

private theorem eval_exec_oprfReal_corruptBoth (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A {0, 1} Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (ProbOracleComp.runWith (corruptBothHandler F outBits κ d)
          (absorbAdversary {0, 1} A Z κ z) (fun _ => none)).map Prod.fst := by
  rw [eval_exec_oprfReal_eq_realFn]
  congr 1
  funext d
  let Inv : OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue) → Prop := fun (p, _) =>
    p.desc = d ∧ p.serverResp = none ∧ p.clientPending = none
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := fun i => by fin_cases i <;> decide
  have h0d : decide ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2))) = false := by decide
  have hred : ∀ k : ZMod (F.order d),
      (ProbOracleComp.runWith (realFnHandler F outBits κ {0, 1})
        (absorbAdversary {0, 1} A Z κ z)
        ({ desc := d, key := k.val }, fun _ => none)).map Prod.fst =
      (ProbOracleComp.runWith (corruptBothHandler F outBits κ d)
        (absorbAdversary {0, 1} A Z κ z) (fun _ => none)).map Prod.fst := fun k => by
    refine ProbOracleComp.runWith_map_fst_of_invariant
      (realFnHandler F outBits κ {0, 1}) (corruptBothHandler F outBits κ d)
      Prod.snd Inv (fun q (p, ro) ⟨hdesc, hresp, hpend⟩ a s' hy => ?_)
      (fun q (p, ro) ⟨hdesc, hresp, hpend⟩ => ?_)
      _ ({ desc := d, key := k.val }, fun _ => none) ⟨rfl, rfl, rfl⟩
    · rcases q with ⟨i, _⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
      · simp only [realFnHandler, hmem i, ↓reduceIte, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hy
        exact hy.2 ▸ ⟨hdesc, hresp, hpend⟩
      · simp only [realFnHandler, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
        exact hy.2 ▸ ⟨hdesc, hresp, hpend⟩
      · cases netQ <;>
          simp only [realFnHandler, oprfHybridHandle, allowDeliverToServer, hpend, h0d,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
            PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy <;>
          exact hy.2 ▸ ⟨hdesc, hresp, hpend⟩
      · simp only [realFnHandler, hmem i, ↓reduceIte, PMF.mem_support_map_iff] at hy
        rcases hy with ⟨_, -, hEq⟩
        cases hEq
        exact ⟨hdesc, hresp, hpend⟩
      · simp only [realFnHandler, PMF.mem_support_map_iff] at hy
        rcases hy with ⟨_, -, hEq⟩
        cases hEq
        exact ⟨hdesc, hresp, hpend⟩
    · rcases q with ⟨i, _⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
      · simp [realFnHandler, hmem i, corruptBothHandler]
      · simp [realFnHandler, corruptBothHandler]
      · cases netQ with
        | readParams => simp [realFnHandler, oprfHybridHandle, hdesc, corruptBothHandler]
        | readBlinded => simp [realFnHandler, oprfHybridHandle, hpend, corruptBothHandler]
        | readResponse => simp [realFnHandler, oprfHybridHandle, hresp, corruptBothHandler]
        | deliverToServer _ =>
          simp [realFnHandler, oprfHybridHandle, allowDeliverToServer, corruptBothHandler]
        | deliverToClient _ => simp [realFnHandler, oprfHybridHandle, hpend, corruptBothHandler]
      · simp only [realFnHandler, hmem i, ↓reduceIte, corruptBothHandler, PMF.map_comp]
        rfl
      · dsimp only [realFnHandler, corruptBothHandler]
        rw [PMF.map_comp]
        rfl
  simp only [hred]
  exact PMF.bind_const _ _

/-! ### Ideal side (`idealFnHandler` on `C = {0, 1}`) -/

private noncomputable def toCBRo (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : IdealFnState F d) : OPRFROQuery F → Option OPRFROValue
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (s.h1 x).map fun t => .groupElem (F.encode d (t • F.generator d))
    else s.h1Other (.hashGroup d' x) |>.map .groupElem
  | .hashOut x u => (s.h2 (x, u)).map .digest

open Classical in
private theorem toCBRo_update_h1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : IdealFnState F d) (x : List Bool) (t : (ZMod (F.order d))ˣ) :
    toCBRo F d { s with h1 := Function.update s.h1 x (some t) } =
      Function.update (toCBRo F d s) (.hashGroup d x)
        (some (.groupElem (F.encode d (t • F.generator d)))) := by
  funext q
  cases q with
  | hashGroup d' x' =>
    by_cases hdx : OPRFROQuery.hashGroup d' x' = .hashGroup d x
    · cases hdx
      simp [toCBRo, Function.update]
    · by_cases hdd : F.encDesc d' == F.encDesc d
      · have hxne : x' ≠ x := fun hx =>
          hdx (by rw [F.encDesc.injective (beq_iff_eq.mp hdd), hx])
        simp [toCBRo, hdd, Function.update_of_ne hdx, Function.update_of_ne hxne]
      · simp [toCBRo, hdd, Function.update_of_ne hdx]
  | hashOut _ _ => simp [toCBRo, Function.update]

open Classical in
private theorem toCBRo_update_h1Other (F : DecodablePrimeOrderGroupFamily) (d d' : F.Desc)
    (s : IdealFnState F d) (x w : List Bool) (hdd : (F.encDesc d' == F.encDesc d) = false) :
    toCBRo F d { s with h1Other := Function.update s.h1Other (.hashGroup d' x) (some w) } =
      Function.update (toCBRo F d s) (.hashGroup d' x) (some (.groupElem w)) := by
  funext q
  cases q with
  | hashGroup d'' x'' =>
    by_cases hq : OPRFROQuery.hashGroup d'' x'' = .hashGroup d' x
    · cases hq
      simp [toCBRo, hdd, Function.update]
    · simp [toCBRo, Function.update_of_ne hq]
  | hashOut _ _ => simp [toCBRo, Function.update]

open Classical in
private theorem toCBRo_update_h2 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : IdealFnState F d) (x u : List Bool) (y : ℕ) :
    toCBRo F d { s with h2 := Function.update s.h2 (x, u) (some y) } =
      Function.update (toCBRo F d s) (.hashOut x u) (some (.digest y)) := by
  funext q
  cases q with
  | hashGroup _ _ => simp [toCBRo, Function.update]
  | hashOut x' u' =>
    by_cases hq : (OPRFROQuery.hashOut x' u' : OPRFROQuery F) = .hashOut x u
    · cases hq
      simp [toCBRo, Function.update]
    · have hne : (x', u') ≠ (x, u) := fun h => hq (by cases h; rfl)
      simp [toCBRo, Function.update_of_ne hq, Function.update_of_ne hne]

open Classical in
private theorem cb_ro_hashGroup_spec (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d d' : F.Desc) (k : ZMod (F.order d)) (x : List Bool) (s : IdealFnState F d)
    (hs : s.simBlinded = none ∧ s.simResp = none) :
    (∀ y ∈ (idealFnROStep F outBits κ {0, 1} d k (.hashGroup d' x) s).support,
        y.2.simBlinded = none ∧ y.2.simResp = none) ∧
      ((idealFnROStep F outBits κ {0, 1} d k (.hashGroup d' x) s).map
          fun (v, s') => (v, toCBRo F d s')) =
        stepROFn F outBits κ (.hashGroup d' x) (toCBRo F d s) := by
  dsimp only [idealFnROStep]
  by_cases hdd : F.encDesc d' == F.encDesc d
  · have hdEq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
    subst hdEq
    simp only [hdd, ↓reduceIte, stepH1Fn]
    cases hlk : s.h1 x with
    | some t =>
      rw [RandomOracle.answer_of_some _ _ x t hlk, stepROFn,
        RandomOracle.answer_of_some _ (toCBRo F d' s) (OPRFROQuery.hashGroup d' x)
          (.groupElem (F.encode d' (t • F.generator d'))) (by simp [toCBRo, hlk])]
      refine ⟨fun y hy => ?_, by simp⟩
      simp only [PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, rfl, rfl⟩
      exact hs
    | none =>
      rw [RandomOracle.answer_of_none _ _ x hlk, stepROFn,
        RandomOracle.answer_of_none _ (toCBRo F d' s) (OPRFROQuery.hashGroup d' x)
          (by simp [toCBRo, hlk])]
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [PMF.mem_support_map_iff] at hy
        rcases hy with ⟨⟨t, _⟩, -, rfl⟩
        exact hs
      · simp only [oprfROSample, sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbComp.eval_uniform, pmf_norm]
        congr 1
        funext t
        rw [toCBRo_update_h1 F d' s x t]
  · simp only [Bool.not_eq_true] at hdd
    simp only [hdd, Bool.false_eq_true, ↓reduceIte, stepH1OtherFn]
    cases hlk : s.h1Other (.hashGroup d' x) with
    | some w =>
      rw [RandomOracle.answer_of_some _ s.h1Other (OPRFROQuery.hashGroup d' x) w hlk, stepROFn,
        RandomOracle.answer_of_some _ (toCBRo F d s) (OPRFROQuery.hashGroup d' x)
          (.groupElem w) (by simp [toCBRo, hdd, hlk])]
      refine ⟨fun y hy => ?_, by simp⟩
      simp only [PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, rfl, rfl⟩
      exact hs
    | none =>
      rw [RandomOracle.answer_of_none _ s.h1Other (OPRFROQuery.hashGroup d' x) hlk, stepROFn,
        RandomOracle.answer_of_none _ (toCBRo F d s) (OPRFROQuery.hashGroup d' x)
          (by simp [toCBRo, hdd, hlk])]
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [PMF.mem_support_map_iff] at hy
        rcases hy with ⟨⟨w, _⟩, -, rfl⟩
        exact hs
      · simp only [oprfROSample, pmf_norm]
        congr 1
        funext ⟨_, w⟩
        rw [toCBRo_update_h1Other F d d' s x w hdd]

open Classical in
private theorem cb_ro_hashOut_spec (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool) (s : IdealFnState F d)
    (hs : s.simBlinded = none ∧ s.simResp = none) :
    (∀ y ∈ (idealFnROStep F outBits κ {0, 1} d k (.hashOut x u) s).support,
        y.2.simBlinded = none ∧ y.2.simResp = none) ∧
      ((idealFnROStep F outBits κ {0, 1} d k (.hashOut x u) s).map
          fun (v, s') => (v, toCBRo F d s')) =
        stepROFn F outBits κ (.hashOut x u) (toCBRo F d s) := by
  have h01 : ¬ ((0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) ∧
      (1 : Fin 2) ∉ ({0, 1} : Finset (Fin 2))) := by decide
  have h10 : ¬ ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2)) ∧
      (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) := by decide
  dsimp only [idealFnROStep]
  cases hlk : s.h2 (x, u) with
  | some y =>
    rw [stepROFn, RandomOracle.answer_of_some _ (toCBRo F d s) (OPRFROQuery.hashOut x u)
      (.digest y) (by simp [toCBRo, hlk])]
    exact ⟨fun y' hy' => by rw [PMF.mem_support_pure_iff] at hy'; rw [hy']; exact hs,
      by simp⟩
  | none =>
    simp only [h01, h10, ↓reduceIte, idealFnSampleH2]
    rw [stepROFn, RandomOracle.answer_of_none _ (toCBRo F d s) (OPRFROQuery.hashOut x u)
      (by simp [toCBRo, hlk])]
    refine ⟨fun y' hy' => ?_, ?_⟩
    · simp only [PMF.mem_support_map_iff] at hy'
      rcases hy' with ⟨_, -, rfl⟩
      exact hs
    · simp only [oprfROSample, pmf_norm]
      congr 1
      funext y
      rw [toCBRo_update_h2 F d s x u y]

open Classical in
private theorem cb_ro_spec (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) (roQ : OPRFROQuery F) (s : IdealFnState F d)
    (hs : s.simBlinded = none ∧ s.simResp = none) :
    (∀ y ∈ (idealFnROStep F outBits κ {0, 1} d k roQ s).support,
        y.2.simBlinded = none ∧ y.2.simResp = none) ∧
      ((idealFnROStep F outBits κ {0, 1} d k roQ s).map fun (v, s') => (v, toCBRo F d s')) =
        stepROFn F outBits κ roQ (toCBRo F d s) := by
  cases roQ with
  | hashGroup d' x => exact cb_ro_hashGroup_spec F outBits κ d d' k x s hs
  | hashOut x u => exact cb_ro_hashOut_spec F outBits κ d k x u s hs

private theorem cb_ideal_spec (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (s : IdealFnState F d) (hs : s.simBlinded = none ∧ s.simResp = none) :
    (∀ y ∈ (idealFnHandler F outBits κ {0, 1} d k q s).support,
        y.2.simBlinded = none ∧ y.2.simResp = none) ∧
      (idealFnHandler F outBits κ {0, 1} d k q s).map (Prod.map id (toCBRo F d)) =
        corruptBothHandler F outBits κ d q (toCBRo F d s) := by
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := fun i => by fin_cases i <;> decide
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have h0d : decide ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2))) = false := by decide
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact ⟨fun y hy => by
        simp only [idealFnHandler, hmem i, ↓reduceIte, PMF.mem_support_pure_iff] at hy
        rw [hy]
        exact hs,
      by simp [idealFnHandler, hmem i, corruptBothHandler]⟩
  · exact ⟨fun y hy => by
        simp only [idealFnHandler, PMF.mem_support_pure_iff] at hy
        rw [hy]
        exact hs,
      by simp [idealFnHandler, corruptBothHandler]⟩
  · cases netQ <;> exact ⟨fun y hy => by
        simp only [idealFnHandler, idealFnSync, h1, ↓reduceIte, idealFnNetStep,
          allowDeliverToServer, hs.1, hs.2, h0d, Bool.false_and, Bool.false_eq_true,
          PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hy
        rw [hy]
        exact hs,
      by simp [idealFnHandler, idealFnSync, h1, idealFnNetStep, allowDeliverToServer,
        hs.1, hs.2, corruptBothHandler]⟩
  · obtain ⟨hkeep, hstep⟩ := cb_ro_spec F outBits κ d k roQ s hs
    simp only [idealFnHandler, idealFnSync, h1, ↓reduceIte, hmem i, PMF.pure_bind,
      corruptBothHandler]
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact hkeep r hr
    · rw [PMF.map_comp, ← hstep, PMF.map_comp]
      rfl
  · obtain ⟨hkeep, hstep⟩ := cb_ro_spec F outBits κ d k roQ s hs
    simp only [idealFnHandler, idealFnSync, h1, ↓reduceIte, PMF.pure_bind, corruptBothHandler]
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact hkeep r hr
    · rw [PMF.map_comp, ← hstep, PMF.map_comp]
      rfl

/-- **Exact both-corrupted execution equality (`C = {0, 1}`):** exact equality of the
environment-output law (`(exec ...).eval`) between `oprfReal F gen outBits` and the ideal execution
of `foprf gen outBits` under `compSim (oprfSim F outBits) A` in the typed pull and
programmable-RO model, quantified over every typed adversary `A` (establishing the equality
component of black-box simulation for `C = {0, 1}`, while strict machine PPT remains open in
`#6043`). -/
theorem eval_exec_oprf_corruptBoth (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A {0, 1} Z κ z).eval =
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) {0, 1} Z κ z).eval := by
  rw [eval_exec_oprfReal_corruptBoth, eval_exec_oprfIdeal_eq_idealFn]
  congr 1
  funext d
  have hkey : ∀ k : ZMod (F.order d),
      (ProbOracleComp.runWith (idealFnHandler F outBits κ {0, 1} d k)
        (absorbAdversary {0, 1} A Z κ z) {}).map Prod.fst =
      (ProbOracleComp.runWith (corruptBothHandler F outBits κ d)
        (absorbAdversary {0, 1} A Z κ z) (fun _ => none)).map Prod.fst := fun k => by
    have h0 : toCBRo F d ({} : IdealFnState F d) = fun _ => none := by
      funext q
      cases q with
      | hashGroup d' x => simp [toCBRo]
      | hashOut x u => simp [toCBRo]
    rw [← h0]
    exact ProbOracleComp.runWith_map_fst_of_invariant
      (idealFnHandler F outBits κ {0, 1} d k) (corruptBothHandler F outBits κ d)
      (toCBRo F d) (fun s => s.simBlinded = none ∧ s.simResp = none)
      (fun q s hs _ s' hy => (cb_ideal_spec F outBits κ d k q s hs).1 (_, s') hy)
      (fun q s hs => (cb_ideal_spec F outBits κ d k q s hs).2)
      (absorbAdversary {0, 1} A Z κ z) {} ⟨rfl, rfl⟩
  simp only [hkey]
  exact (PMF.bind_const _ _).symm

end Cslib.Crypto.Protocols.UC.OPRF
