/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sim
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.SSP.Basic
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
steps still execute; the proof certifies that `oprfSim`'s programmed trapdoor `H₁`, lazy `H₂`,
and `readParams` relay (via `foprf`'s `status`) reproduce the exact environment-output law of the
real execution. Exact simulation for `C = {0}` and the Gap-CDH and one-more gap Diffie–Hellman
reductions for `C = ∅` and `C = {1}` are not proved here; they remain tracked in `#8377` and
`#5293`.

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

/-! ### Ideal side (`(foprf, compSim oprfSim A)` on `C = {0, 1}`) -/

private noncomputable def oprfIdealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFSimState F × OPRFState F.Desc) PMF (OPRFExecSpec F q) :=
  fun q st =>
    Machine.closeEval
      (((execMachine (foprf gen outBits).toProtocol (oprfSim F outBits) κ C).handle q).run st)

private noncomputable def foprfNetHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : OPRFIdealNetQ) → StateT (OPRFState F.Desc) PMF (OPRFIdealNetR F) :=
  fun q f =>
    Machine.closeEval
      (((corruptRouter C ((foprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

private def CoreCBInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : OPRFSimCore F) : Prop :=
  c.desc = d ∧ c.simBlinded = none ∧ c.simResp = none

private def IdealCBInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (st : OPRFSimState F × OPRFState F.Desc) : Prop :=
  st.1.secParam = κ ∧ st.2.param = d ∧ ∀ c, st.1.core = some c → CoreCBInv F d c

private noncomputable def toCBRo (F : DecodablePrimeOrderGroupFamily)
    (sim : OPRFSimState F) : OPRFROQuery F → Option OPRFROValue :=
  match sim.core with
  | none => fun _ => none
  | some c => fun
    | .hashGroup d' x =>
      if F.encDesc d' == F.encDesc c.desc then
        (c.h1Trapdoor.lookup x).map fun sc =>
          .groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc)))
      else (c.h1Other.lookup (.hashGroup d' x)).map .groupElem
    | .hashOut x u => (c.h2Cache.lookup (x, u)).map .digest

private theorem cb_runWith_simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (fallback : α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (α × OPRFSimCore F))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hf : f.param = d) :
    ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (simWithCore F {0, 1} fallback k sim) f =
      match sim.core with
      | some c =>
        (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1}) (k f.toStatus c) f).map
          fun r => ((r.1.1, { sim with core := some r.1.2 }), r.2)
      | none =>
        (ProbComp.eval (ProbComp.uniform (ZMod (F.order d)))).bind fun key =>
          (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
            (k f.toStatus { desc := d, key := key.val }) f).map
            fun r => ((r.1.1, { sim with core := some r.1.2 }), r.2) := by
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  rw [simWithCore_of_mem_client F h1, ProbOracleComp.runWith_bind]
  dsimp only [foprfNetHandler]
  erw [runWith_simQueryStatus_foprf F gen outBits κ {0, 1} f]
  rw [PMF.pure_bind]
  cases hsc : sim.core with
  | some c =>
    simp only [simInitCore, hsc, pure_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure]
    rw [← PMF.bind_pure_comp]
    rfl
  | none =>
    subst hf
    simp only [simInitCore, hsc, bind_assoc, pure_bind, OPRFState.toStatus]
    rw [ProbOracleComp.runWith_sample_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [ProbOracleComp.runWith_bind]
    simp only [ProbOracleComp.runWith_pure]
    rw [← PMF.bind_pure_comp]
    rfl

open Classical in
private theorem toCBRo_update_h1 (F : DecodablePrimeOrderGroupFamily)
    (sim : OPRFSimState F) (c : OPRFSimCore F) (x : List Bool) (sc : UnitScalar) :
    toCBRo F { sim with core := some { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor } } =
      Function.update (toCBRo F { sim with core := some c }) (.hashGroup c.desc x)
        (some (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))))) := by
  funext q
  cases q with
  | hashGroup d' x' =>
    by_cases hdx : (OPRFROQuery.hashGroup d' x') = .hashGroup c.desc x
    · cases hdx
      simp only [toCBRo, beq_self_eq_true, ↓reduceIte, Function.update_self]
      change Option.map _ (RandomOracle.ofList ((x, sc) :: c.h1Trapdoor) x) = _
      rw [RandomOracle.ofList_cons, Function.update_self]
      rfl
    · simp only [toCBRo, Function.update_of_ne hdx]
      by_cases hdd : F.encDesc d' == F.encDesc c.desc
      · have hxne : x' ≠ x := fun hx =>
          hdx (by rw [F.encDesc.injective (beq_iff_eq.mp hdd), hx])
        simp only [hdd, ↓reduceIte]
        change Option.map _ (RandomOracle.ofList ((x, sc) :: c.h1Trapdoor) x') =
          Option.map _ (RandomOracle.ofList c.h1Trapdoor x')
        rw [RandomOracle.ofList_cons, Function.update_of_ne hxne]
      · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
  | hashOut _ _ => simp [toCBRo, Function.update]

open Classical in
private theorem toCBRo_update_h1Other (F : DecodablePrimeOrderGroupFamily) (d' : F.Desc)
    (sim : OPRFSimState F) (c : OPRFSimCore F) (x w : List Bool)
    (hdd : (F.encDesc d' == F.encDesc c.desc) = false) :
    toCBRo F { sim with core := some { c with h1Other := (.hashGroup d' x, w) :: c.h1Other } } =
      Function.update (toCBRo F { sim with core := some c }) (.hashGroup d' x)
        (some (.groupElem w)) := by
  funext q
  cases q with
  | hashGroup d'' x'' =>
    by_cases hq : OPRFROQuery.hashGroup d'' x'' = .hashGroup d' x
    · cases hq
      simp only [toCBRo, hdd, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      change Option.map OPRFROValue.groupElem
        (RandomOracle.ofList ((OPRFROQuery.hashGroup d' x, w) :: c.h1Other)
          (.hashGroup d' x)) = _
      rw [RandomOracle.ofList_cons, Function.update_self]
      rfl
    · simp only [toCBRo, Function.update_of_ne hq]
      by_cases hdd'' : F.encDesc d'' == F.encDesc c.desc
      · simp only [hdd'', ↓reduceIte]
      · simp only [hdd'', Bool.false_eq_true, ↓reduceIte]
        change Option.map OPRFROValue.groupElem
            (RandomOracle.ofList ((OPRFROQuery.hashGroup d' x, w) :: c.h1Other)
              (.hashGroup d'' x'')) =
          Option.map OPRFROValue.groupElem
            (RandomOracle.ofList c.h1Other (.hashGroup d'' x''))
        rw [RandomOracle.ofList_cons, Function.update_of_ne hq]
  | hashOut _ _ => simp [toCBRo, Function.update]

open Classical in
private theorem toCBRo_update_h2 (F : DecodablePrimeOrderGroupFamily)
    (sim : OPRFSimState F) (c : OPRFSimCore F) (x u : List Bool) (y : ℕ) :
    toCBRo F { sim with core := some { c with h2Cache := ((x, u), y) :: c.h2Cache } } =
      Function.update (toCBRo F { sim with core := some c }) (.hashOut x u)
        (some (.digest y)) := by
  funext q
  cases q with
  | hashGroup _ _ => simp [toCBRo, Function.update]
  | hashOut x' u' =>
    by_cases hq : (OPRFROQuery.hashOut x' u' : OPRFROQuery F) = .hashOut x u
    · cases hq
      simp only [toCBRo, Function.update_self]
      change Option.map OPRFROValue.digest
        (RandomOracle.ofList (((x, u), y) :: c.h2Cache) (x, u)) = _
      rw [RandomOracle.ofList_cons, Function.update_self]
      rfl
    · have hne : (x', u') ≠ (x, u) := fun h => hq (by cases h; rfl)
      simp only [toCBRo, Function.update_of_ne hq]
      change Option.map OPRFROValue.digest
          (RandomOracle.ofList (((x, u), y) :: c.h2Cache) (x', u')) =
        Option.map OPRFROValue.digest (RandomOracle.ofList c.h2Cache (x', u'))
      rw [RandomOracle.ofList_cons, Function.update_of_ne hne]

private theorem toCBRo_none (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sim : OPRFSimState F) (hsc : sim.core = none) (key : ZMod (F.order d)) :
    toCBRo F { sim with core := some { desc := d, key := key.val } } = toCBRo F sim := by
  funext q
  cases q with
  | hashGroup d' _ =>
    simp only [toCBRo, hsc]
    split_ifs <;> rfl
  | hashOut _ _ => simp [toCBRo, hsc]

open Classical in
private theorem cb_simHandleRO_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (roQ : OPRFROQuery F) (sim : OPRFSimState F)
    (f : OPRFState F.Desc) (c : OPRFSimCore F) (hsec : sim.secParam = κ) :
    ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (simHandleRO F outBits sim.secParam {0, 1} roQ c) f).map
          fun r => (r.1.1, toCBRo F { sim with core := some r.1.2 })) =
      stepROFn F outBits κ roQ (toCBRo F { sim with core := some c }) := by
  have h01 : ¬ ((0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) ∧
      (1 : Fin 2) ∉ ({0, 1} : Finset (Fin 2))) := by decide
  have h10 : ¬ ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2)) ∧
      (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) := by decide
  subst hsec
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup]
    by_cases hdd : F.encDesc d' == F.encDesc c.desc
    · have hdEq : d' = c.desc := F.encDesc.injective (beq_iff_eq.mp hdd)
      subst hdEq
      simp only [hdd, ↓reduceIte, simEnsureH1]
      cases hlk : c.h1Trapdoor.lookup x with
      | some sc =>
        simp only [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind, PMF.pure_bind,
          PMF.pure_map, stepROFn, RandomOracle.answer, toCBRo, beq_self_eq_true, ↓reduceIte, hlk,
          Option.map_some]
      | none =>
        rw [stepROFn, RandomOracle.answer_of_none _ _ _ (by simp [toCBRo, hlk])]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_pure, sampleUnitElem, oprfROSample, ProbComp.eval_uniform,
          pmf_norm]
        congr 1
        funext t
        rw [toCBRo_update_h1 F sim c x (.ofUnit t), blindWord_ofUnit_encode]
    · simp only [Bool.not_eq_true] at hdd
      simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      cases hlk : c.h1Other.lookup (.hashGroup d' x) with
      | some w =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, stepROFn, RandomOracle.answer,
          toCBRo, hdd, Bool.false_eq_true, ↓reduceIte, hlk, Option.map_some]
      | none =>
        rw [stepROFn, RandomOracle.answer_of_none _ _ _ (by simp [toCBRo, hdd, hlk])]
        simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, oprfROSample,
          pmf_norm]
        congr 1
        funext ⟨_, w⟩
        rw [toCBRo_update_h1Other F d' sim c x w hdd]
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some y =>
      rw [simHandleRO_hashOut_of_some F outBits sim.secParam {0, 1} hlk]
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, stepROFn, RandomOracle.answer,
        toCBRo, hlk, Option.map_some]
    | none =>
      rw [simHandleRO_hashOut_fresh F outBits sim.secParam h01 h10 hlk,
        stepROFn, RandomOracle.answer_of_none _ _ _ (by simp [toCBRo, hlk])]
      simp only [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, oprfROSample,
        pmf_norm]
      congr 1
      funext y
      rw [toCBRo_update_h2 F sim c x u y]

private theorem cb_keep_ro (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (roQ : OPRFROQuery F)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (c : OPRFSimCore F) (hc : CoreCBInv F d c)
    (r : (OPRFROValue × OPRFSimCore F) × OPRFState F.Desc)
    (hm : r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
      (simHandleRO F outBits sim.secParam {0, 1} roQ c) f).support) :
    CoreCBInv F d r.1.2 ∧ r.2 = f := by
  have h01 : ¬ ((0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) ∧
      (1 : Fin 2) ∉ ({0, 1} : Finset (Fin 2))) := by decide
  have h10 : ¬ ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2)) ∧
      (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) := by decide
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup] at hm
    split_ifs at hm
    · unfold simEnsureH1 at hm
      cases hlk : c.h1Trapdoor.lookup x <;>
        simp only [hlk, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, PMF.mem_support_map_iff, PMF.mem_support_pure_iff,
          PMF.mem_support_bind_iff] at hm
      · rcases hm with ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩
        exact ⟨hc, rfl⟩
      · rcases hm with ⟨⟨_, _⟩, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hc, rfl⟩
    · cases hlk : c.h1Other.lookup (.hashGroup d' x) <;>
        simp only [hlk, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample_bind,
          PMF.mem_support_pure_iff, PMF.mem_support_bind_iff] at hm
      · rcases hm with ⟨_, -, rfl⟩
        exact ⟨hc, rfl⟩
      · rw [hm]
        exact ⟨hc, rfl⟩
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some _ =>
      rw [simHandleRO_hashOut_of_some F outBits sim.secParam {0, 1} hlk,
        ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rw [hm]
      exact ⟨hc, rfl⟩
    | none =>
      rw [simHandleRO_hashOut_fresh F outBits sim.secParam h01 h10 hlk,
        ProbOracleComp.runWith_sample_bind] at hm
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨_, -, rfl⟩
      exact ⟨hc, rfl⟩

private theorem cb_net_core_spec (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (netQ : OPRFNetQ)
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (c : OPRFSimCore F) (hc : CoreCBInv F d c) :
    (∀ r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (simHandleNet F {0, 1} f.toStatus netQ c) f).support, CoreCBInv F d r.1.2 ∧ r.2 = f) ∧
      ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
          (simHandleNet F {0, 1} f.toStatus netQ c) f).map
        fun r => (.inr (.inl r.1.1), toCBRo F { sim with core := some r.1.2 })) =
        corruptBothHandler F outBits κ d (.inr (.inr (.inl netQ)))
          (toCBRo F { sim with core := some c }) := by
  have h0d : decide ((0 : Fin 2) ∉ ({0, 1} : Finset (Fin 2))) = false := by decide
  refine ⟨fun r hr => ?_, ?_⟩
  · cases netQ with
    | readParams | readBlinded | readResponse =>
      simp only [simHandleNet, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hr
      rw [hr]
      exact ⟨hc, rfl⟩
    | deliverToServer _ =>
      simp only [simHandleNet, allowDeliverToServer, h0d, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hr
      rw [hr]
      exact ⟨hc, rfl⟩
    | deliverToClient _ =>
      simp only [simHandleNet, hc.2.1, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff] at hr
      rw [hr]
      exact ⟨hc, rfl⟩
  · cases netQ with
    | readParams | readBlinded | readResponse | deliverToServer _ | deliverToClient _ =>
      simp only [simHandleNet, allowDeliverToServer, hc.1, hc.2.1, hc.2.2, h0d, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, Option.map_none,
        corruptBothHandler]

private theorem cb_ro_core_spec {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (roQ : OPRFROQuery F)
    (wrap : OPRFROValue → α) (sim : OPRFSimState F) (f : OPRFState F.Desc)
    (hsec : sim.secParam = κ) (c : OPRFSimCore F) (hc : CoreCBInv F d c) :
    (∀ r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (simHandleRO F outBits sim.secParam {0, 1} roQ c) f).support,
        CoreCBInv F d r.1.2 ∧ r.2 = f) ∧
      ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
          (simHandleRO F outBits sim.secParam {0, 1} roQ c) f).map
        fun r => (wrap r.1.1, toCBRo F { sim with core := some r.1.2 })) =
        (stepROFn F outBits κ roQ (toCBRo F { sim with core := some c })).map
          fun (v, ro') => (wrap v, ro') := by
  refine ⟨cb_keep_ro F gen outBits κ d roQ sim f c hc, ?_⟩
  rw [← cb_simHandleRO_step F gen outBits κ roQ sim f c hsec, PMF.map_comp]
  rfl

private theorem cb_simWithCore_spec {α β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (fb : α)
    (wrap : β → α)
    (k : OPRFStatus F.Desc → OPRFSimCore F → SimProg F (β × OPRFSimCore F))
    (ref : (OPRFROQuery F → Option OPRFROValue) →
      PMF (α × (OPRFROQuery F → Option OPRFROValue)))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) (hst : IdealCBInv F κ d (sim, f))
    (hk : ∀ c : OPRFSimCore F, CoreCBInv F d c →
      (∀ r ∈ (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
          (k f.toStatus c) f).support, CoreCBInv F d r.1.2 ∧ r.2 = f) ∧
        ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
            (k f.toStatus c) f).map
          fun r => (wrap r.1.1, toCBRo F { sim with core := some r.1.2 })) =
          ref (toCBRo F { sim with core := some c })) :
    (∀ y ∈ ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (simWithCore F {0, 1} fb (fun st c => do
          let (v, c') ← k st c; return (wrap v, c')) sim) f).map
          (Equiv.prodAssoc _ _ _)).support,
      IdealCBInv F κ d y.2) ∧
      (((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (simWithCore F {0, 1} fb (fun st c => do
          let (v, c') ← k st c; return (wrap v, c')) sim) f).map
          (Equiv.prodAssoc _ _ _)).map (Prod.map id (fun st => toCBRo F st.1))) =
        ref (toCBRo F sim) := by
  have hcore : ∀ c : OPRFSimCore F, CoreCBInv F d c →
      toCBRo F { sim with core := some c } = toCBRo F sim →
      (∀ y ∈ ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
          (do let (v, c') ← k f.toStatus c; return (wrap v, c')) f).map
          fun r => (r.1.1, ({ sim with core := some r.1.2 }, r.2))).support,
        IdealCBInv F κ d y.2) ∧
        (((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
            (do let (v, c') ← k f.toStatus c; return (wrap v, c')) f).map
            fun r => (r.1.1, ({ sim with core := some r.1.2 }, r.2))).map
          (Prod.map id (fun st => toCBRo F st.1))) = ref (toCBRo F sim) := by
    intro c hc hro
    obtain ⟨hkeepc, hstepc⟩ := hk c hc
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨r, ⟨r₀, hr₀, rfl⟩, rfl⟩
      obtain ⟨hc', rfl⟩ := hkeepc r₀ hr₀
      exact ⟨hst.1, hst.2.1, fun _ h => by cases h; exact hc'⟩
    · rw [ProbOracleComp.runWith_bind, PMF.map_comp, PMF.map_bind, ← hro, ← hstepc,
        ← PMF.bind_pure_comp]
      congr 1
      funext ⟨⟨v, c'⟩, f'⟩
      simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  have hmap : ∀ p : PMF ((α × OPRFSimCore F) × OPRFState F.Desc),
      (p.map fun r => ((r.1.1, { sim with core := some r.1.2 }), r.2)).map
          (Equiv.prodAssoc _ _ _) =
        p.map fun r => (r.1.1, ({ sim with core := some r.1.2 }, r.2)) := fun p => by
    rw [PMF.map_comp]
    rfl
  rw [cb_runWith_simWithCore F gen outBits κ d fb _ sim f hst.2.1]
  cases hsc : sim.core with
  | some c =>
    rw [hmap]
    exact hcore c (hst.2.2 c hsc) (by simp [toCBRo, hsc])
  | none =>
    simp only [PMF.map_bind, hmap]
    have hall : ∀ key : ZMod (F.order d),
        (∀ y ∈ ((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
            (do let (v, c') ← k f.toStatus { desc := d, key := key.val }; return (wrap v, c'))
              f).map fun r => (r.1.1, ({ sim with core := some r.1.2 }, r.2))).support,
          IdealCBInv F κ d y.2) ∧
          (((ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
            (do let (v, c') ← k f.toStatus { desc := d, key := key.val }; return (wrap v, c'))
              f).map fun r => (r.1.1, ({ sim with core := some r.1.2 }, r.2))).map
            (Prod.map id (fun st => toCBRo F st.1))) = ref (toCBRo F sim) := fun key =>
      hcore { desc := d, key := key.val } ⟨rfl, rfl, rfl⟩ (toCBRo_none F d sim hsc key)
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [PMF.mem_support_bind_iff] at hy
      rcases hy with ⟨key, -, hy⟩
      exact (hall key).1 y hy
    · refine (congrArg (PMF.bind _) (funext fun key => (hall key).2)).trans ?_
      exact PMF.bind_const _ _

private theorem cb_ideal_handle_inr (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (q' : RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (sim : OPRFSimState F) (f : OPRFState F.Desc) :
    oprfIdealHandler F gen outBits κ {0, 1} (.inr q') (sim, f) =
      (ProbOracleComp.runWith (foprfNetHandler F gen outBits κ {0, 1})
        (oprfSimHandle F outBits {0, 1} q' sim) f).map (Equiv.prodAssoc _ _ _) := by
  change Machine.closeEval
    (((execMachine (foprf gen outBits).toProtocol (oprfSim F outBits) κ {0, 1}).handle
      (.inr q')).run (sim, f)) = _
  erw [execMachine_handle_inr, Machine.closeEval_map]
  exact congrArg (PMF.map (Equiv.prodAssoc _ _ _))
    (closeEval_runFrom_liftNet (corruptRouter {0, 1} ((foprf gen outBits).toProtocol κ {0, 1}))
      (oprfSimHandle F outBits {0, 1} q' sim) f)

private theorem cb_ideal_spec (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFSimState F × OPRFState F.Desc) (hst : IdealCBInv F κ d st) :
    (∀ y ∈ (oprfIdealHandler F gen outBits κ {0, 1} q st).support, IdealCBInv F κ d y.2) ∧
      (oprfIdealHandler F gen outBits κ {0, 1} q st).map (Prod.map id (fun s => toCBRo F s.1)) =
        corruptBothHandler F outBits κ d q (toCBRo F st.1) := by
  rcases st with ⟨sim, f⟩
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := fun i => by fin_cases i <;> decide
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · have hEq : oprfIdealHandler F gen outBits κ {0, 1} (.inl (i, x)) (sim, f) =
        PMF.pure (none, (sim, f)) := by
      change Machine.closeEval (((execMachine (foprf gen outBits).toProtocol (oprfSim F outBits)
        κ {0, 1}).handle (.inl (i, x))).run (sim, f)) = _
      erw [execMachine_handle_inl_of_mem _ _ _ _ (hmem i), StateT.run_pure, Machine.closeEval_pure]
      rfl
    rw [hEq, PMF.pure_map]
    exact ⟨fun y hy => by rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact hst, by
      simp [corruptBothHandler]⟩
  · rw [cb_ideal_handle_inr]
    simp only [oprfSimHandle, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      corruptBothHandler]
    exact ⟨fun y hy => by rw [hy]; exact hst, rfl⟩
  · rw [cb_ideal_handle_inr]
    simp only [oprfSimHandle]
    exact cb_simWithCore_spec F gen outBits κ d (.inr (.inl .ack)) (fun r => .inr (.inl r))
      (fun st c => simHandleNet F {0, 1} st netQ c)
      (fun ro => corruptBothHandler F outBits κ d (.inr (.inr (.inl netQ))) ro)
      sim f hst (cb_net_core_spec F gen outBits κ d netQ sim f)
  · rw [cb_ideal_handle_inr]
    simp only [oprfSimHandle, hmem i, ↓reduceIte, corruptBothHandler]
    exact cb_simWithCore_spec (α := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
      F gen outBits κ d (.inr (.inr (.inl none)))
      (fun v => .inr (.inr (.inl (some v))))
      (fun _ c => simHandleRO F outBits sim.secParam {0, 1} roQ c)
      (fun ro => (stepROFn F outBits κ roQ ro).map fun (v, ro') =>
        (.inr (.inr (.inl (some v))), ro'))
      sim f hst (cb_ro_core_spec F gen outBits κ d roQ
        (fun v => (.inr (.inr (.inl (some v))) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
        sim f hst.1)
  · rw [cb_ideal_handle_inr]
    simp only [oprfSimHandle, corruptBothHandler]
    exact cb_simWithCore_spec (α := RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))
      F gen outBits κ d (.inr (.inr (.inr (.digest 0))))
      (fun v => .inr (.inr (.inr v)))
      (fun _ c => simHandleRO F outBits sim.secParam {0, 1} roQ c)
      (fun ro => (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), ro'))
      sim f hst (cb_ro_core_spec F gen outBits κ d roQ
        (fun v => (.inr (.inr (.inr v)) : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
        sim f hst.1)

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
  rw [eval_exec_oprfReal_corruptBoth, exec_compSim, exec, SSP.eval_run_eq_runWith]
  change _ = (((gen κ >>= fun p => pure ({
        secParam := κ, param := p
        serverCorrupt := decide ((0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
        clientCorrupt := decide ((1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
      } : OPRFState F.Desc)) >>= fun f =>
      pure ({ secParam := κ } : OPRFSimState F) >>= fun sim => pure (sim, f)).eval).bind
    (fun s : OPRFSimState F × OPRFState F.Desc =>
      (ProbOracleComp.runWith (oprfIdealHandler F gen outBits κ {0, 1})
        (absorbAdversary {0, 1} A Z κ z) s).map Prod.fst)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  congr 1
  funext d
  exact (ProbOracleComp.runWith_map_fst_of_invariant
    (oprfIdealHandler F gen outBits κ {0, 1}) (corruptBothHandler F outBits κ d)
    (fun st => toCBRo F st.1) (IdealCBInv F κ d)
    (fun q st hst _ st' hy => (cb_ideal_spec F gen outBits κ d q st hst).1 (_, st') hy)
    (fun q st hst => (cb_ideal_spec F gen outBits κ d q st hst).2)
    (absorbAdversary {0, 1} A Z κ z)
    ({ secParam := κ }, {
      secParam := κ, param := d
      serverCorrupt := decide ((0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
      clientCorrupt := decide ((1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
    }) ⟨rfl, rfl, fun _ h => by cases h⟩).symm

end Cslib.Crypto.Protocols.UC.OPRF
