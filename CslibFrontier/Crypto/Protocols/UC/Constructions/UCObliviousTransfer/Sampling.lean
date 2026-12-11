/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Sampling Bridge between Fair-Coin (`sampleExp`) and Ideal-Sampling PVW08 OT Protocol

Connects the fair-coin (`PrimeOrderGroupFamily.sampleExp`), state-sanitized protocol
`pvwOTProtocol` and fixed-CRS machine `pvwFixedCRSMachineSampled` — for a shifted-key variant of
[PeikertVaikuntanathanWaters2008] (Sections 3–5) — to their exact-sampling counterparts
`pvwOTProtocolIdeal` and `pvwFixedCRSMachine` (`pvwUnifExp`) in the static-corruption, pull-based,
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293). The
sanitized `sampleExp` protocol is built so that strict-PPT (`IsPPT`) certificates can be proved;
no `IsPPT` statement or computational emulation theorem is proved in this module.

## Key mechanism

1. **Fixed-CRS reduction (`eval_exec_pvwOTProtocol_eq_fixedCRS`)**: pulls the `pvwCRS` draw out of
   `corruptRouter C (pvwOTProtocol F d κ C)` into a single run of `pvwFixedCRSMachineSampled`.
2. **One-pass closeness (`Machine.closeTo_eval_run`)**: pairs `pvwFixedCRSMachineSampled` and
   `pvwFixedCRSMachine` via `PVWCanonInv` and remaining draw budget `pvwSampleBudget` (`1 / 2 ^ κ`
   before honest `choose` when `1 ∉ C`, plus `4 / 2 ^ κ` before `deliverPK` when `0 ∉ C`), then
   composes with `CloseTo.iid 2` on `pvwCRS` vs `pvwRealCRS` for any result type `α` and derives
   the `Game.advantage` bounds via `Game.closeTo_iff_advantage_le`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: fixed-CRS reduction for the
  fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` over any client program type `α`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_run_pvwFixedCRSMachineSampled`: arbitrary-type
  `CloseTo` distance bound between `pvwFixedCRSMachineSampled` and `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwFixedCRSMachineSampled_le`: `Game.advantage` bound
  between `pvwFixedCRSMachineSampled` and `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTProtocol_ideal`: arbitrary-type `CloseTo`
  distance bound between `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: `Game.advantage` bound between
  `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal
open scoped ENNReal NNReal

/-! ### Fixed-CRS reduction for `pvwOTProtocol` -/

private noncomputable abbrev fixedCRSWithSampleS (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ) ({} : PVWState)
    fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle

private theorem closeEval_pvwOTProtocol_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((pvwOTProtocol F d κ C).handle (.inl (i, x))).run (st, crs)) =
      (evalPVWFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
        (((pvwOTHybridAt F (d κ) κ C).handle (.inl (i, x))).run st) crs).map
        (fun ((r, st'), crs') => (r, ((st', crs') : PVWState × PVWCRS))) :=
  Machine.closeEval_comp_handle (hybridWrap (pvwOTHybridAt F (d κ) κ C))
    (fcrsMach (pvwCRS F.toPrimeOrderGroupFamily d) κ C) (.inl (i, x)) st crs

private theorem pvwStep_ocrs_irrel_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (crs : PVWCRS) (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (h : (match x with
      | .choose _ => decide (i ∈ C) || decide (i = 0) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).recvChoice.isSome
      | _ => true) = true) :
    pvwStep F desc κ C none (.inl (i, x)) st = pvwStep F desc κ C (some crs) (.inl (i, x)) st := by
  dsimp only [pvwStep]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
  · by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
    · simp only [hi, hi0, ↓reduceIte]
      cases x with
      | send _ | query => rfl
      | choose b =>
        simp only [hi, hi0, decide_false, Bool.false_or] at h
        cases hrc : (sanitizePVWState _ _ st).recvChoice with
        | none => simp only [hrc, Option.isSome_none, Bool.false_eq_true] at h
        | some _ => rfl

private theorem pvwStep_ocrs_irrel_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (crs : PVWCRS) (nq : PVWNetQ) (st : PVWState)
    (h : (match nq with
      | .deliverPK _ => decide ((0 : Fin 2) ∈ C) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderMsgs.isNone ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderCT.isSome
      | _ => true) = true) :
    pvwStep F desc κ C none (.inr nq) st = pvwStep F desc κ C (some crs) (.inr nq) st := by
  dsimp only [pvwStep]
  cases nq with
  | readPK | readCT | deliverCT _ | abort => rfl
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
    · simp only [h0, decide_false, Bool.false_or] at h
      simp only [h0, ↓reduceIte]
      cases hsm : (sanitizePVWState _ _ st).senderMsgs <;>
        cases hct : (sanitizePVWState _ _ st).senderCT <;> try rfl
      simp only [hsm, hct, Option.isNone_some, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true] at h

private theorem fixedCRSS_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, pvwStep, hi,
      ↓reduceIte, StateT.run, hst, Machine.closeEval_map, Machine.closeEval_sample,
      ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    change Machine.closeEval (((pvwOTProtocol F d κ C).handle (.inl (i, x))).run (st, crs)) = _
    rw [closeEval_pvwOTProtocol_inl]
    dsimp only [pvwOTHybridAt, fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
      StateT.run]
    cases x with
    | send _ | query =>
      rw [evalPVWFcrs_sample, pvwStep_ocrs_irrel_inl F (d κ) κ C crs i _ st rfl]
      simp only [Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
      rfl
    | choose b =>
      by_cases hc : (decide (i ∈ C) || decide (i = 0) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
            st).recvChoice.isSome) = true
      · simp only [hc, ↓reduceIte, evalPVWFcrs_sample,
          pvwStep_ocrs_irrel_inl F (d κ) κ C crs i (.choose b) st hc, Machine.closeEval_map,
          Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
        rfl
      · have hi0 : i ≠ 0 := fun h0 => by
          simp only [h0, decide_true, Bool.or_true, Bool.true_or, not_true_eq_false] at hc
        have hi1 : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
        subst hi1
        simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPVWFcrs_bind,
          evalPVWFcrs_query_of_notMem _ κ hi, PMF.pure_bind, evalPVWFcrs_sample,
          Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
        rfl

private theorem fixedCRSS_step_inr_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inr (.inl (i, x)))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle (.inr (.inl (i, x)))).run
        (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [closeEval_corruptRouter_inr_inl_mem C (pvwOTProtocol F d κ C) hi x (st, crs)]
    change (Machine.closeEval (((pvwOTProtocol F d κ C).handle (.inl (i, x))).run (st, crs))).map
        _ = _
    rw [closeEval_pvwOTProtocol_inl]
    cases x <;>
      simp only [pvwOTHybridAt, pvwStep, hi, decide_true, Bool.true_or, ↓reduceIte, StateT.run,
        evalPVWFcrs_sample, ProbComp.eval_pure, PMF.pure_map, fixedCRSWithSampleS, paramInitMachine,
        pvwFixedCRSMachineSampled, hst, map_pure, Machine.closeEval_pure] <;> rfl
  · refine (closeEval_corruptRouter_inr_inl_notMem C _ hi x _).trans ?_
    simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, StateT.run, hst,
      map_pure, Machine.closeEval_pure]
    rfl

private theorem fixedCRSS_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  refine (closeEval_corruptRouter_pvwNet (pvwOTHybrid F d) (pvwCRS F.toPrimeOrderGroupFamily d)
    κ C nq st crs).trans ?_
  change (evalPVWFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
    (((pvwOTHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × PVWCRS))) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs))
  dsimp only [pvwOTHybridAt, fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
    StateT.run]
  cases nq with
  | readPK | readCT | deliverCT _ | abort =>
    rw [evalPVWFcrs_sample, pvwStep_ocrs_irrel_inr F (d κ) κ C crs _ st rfl]
    simp only [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
  | deliverPK pk =>
    by_cases hc : (decide ((0 : Fin 2) ∈ C) ||
        (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
          st).senderMsgs.isNone ||
        (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
          st).senderCT.isSome) = true
    · simp only [hc, ↓reduceIte, evalPVWFcrs_sample,
        pvwStep_ocrs_irrel_inr F (d κ) κ C crs (.deliverPK pk) st hc, Machine.closeEval_map,
        Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    · have h0 : (0 : Fin 2) ∉ C := fun hm => by
        simp only [hm, decide_true, Bool.true_or, not_true_eq_false] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPVWFcrs_bind,
        evalPVWFcrs_query_of_notMem _ κ h0, PMF.pure_bind, evalPVWFcrs_sample,
        Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def]

private theorem mem_support_eval_pure_sanitized {β : Type} (B q : ℕ) (r : β) (st : PVWState)
    {y : β × PVWState} (hy : y ∈ (pure (r, sanitizePVWState B q st) : ProbComp _).eval.support) :
    sanitizePVWState B q y.2 = y.2 := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  exact sanitizePVWState_idem B q st

private theorem mem_support_eval_bind_pure_sanitized {α β : Type} (B q : ℕ) (s : ProbComp α)
    (r : α → β) (f : α → PVWState) {y : β × PVWState}
    (hy : y ∈ (s >>= fun a => pure (r a, sanitizePVWState B q (f a))).eval.support) :
    sanitizePVWState B q y.2 = y.2 := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨a, _, rfl⟩
  exact sanitizePVWState_idem B q (f a)

private theorem pvwStep_sanitized (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (ocrs : Option PVWCRS) (q) (st : PVWState)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState}
    (hy : y ∈ (pvwStep F desc κ C ocrs q st).eval.support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  dsimp only [pvwStep] at hy
  generalize sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
    st = stS at hy
  rcases stS with ⟨sm, ct, rc, ro⟩
  rcases q with ⟨i, inp⟩ | (⟨⟩ | pk | ⟨⟩ | ctq | ⟨⟩) <;> dsimp only at hy
  · split_ifs at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases inp <;> cases sm <;> exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases inp with
      | query | send _ => exact mem_support_eval_pure_sanitized _ _ _ _ hy
      | choose b =>
        cases rc with
        | some _ => exact mem_support_eval_pure_sanitized _ _ _ _ hy
        | none =>
          cases ocrs with
          | none => exact mem_support_eval_pure_sanitized _ _ _ _ hy
          | some crs =>
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hy
            rcases hy with ⟨_, _, rfl⟩
            exact sanitizePVWState_idem _ _ _
  · exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases sm <;> cases ct <;> cases ocrs <;>
        try exact mem_support_eval_pure_sanitized _ _ _ _ hy
      dsimp only at hy
      by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
          else rc.map (·.pk) == some pk) = true
      · simp only [hok, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
        rcases hy with ⟨_, _, _, _, _, _, _, _, rfl⟩
        exact sanitizePVWState_idem _ _ _
      · simp only [hok] at hy
        exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases ro <;> cases rc <;> try exact mem_support_eval_pure_sanitized _ _ _ _ hy
      split_ifs at hy <;> exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · split_ifs at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases ro <;> exact mem_support_eval_pure_sanitized _ _ _ _ hy

private theorem pvwFixedCRSMachineSampled_handle_sanitized (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) (κ : ℕ) (C : Finset (Fin 2)) (q) (st : PVWState)
    {y : PVWExecSpec q × PVWState}
    (hy : y ∈ (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle q).run
      st)).support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  rcases q with ⟨i, inp⟩ | _ | nq | _ | _
  case inl =>
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_sample] at hy
    exact pvwStep_sanitized F desc κ C (some crs) (.inl (i, inp)) st hy
  case inr.inr.inl =>
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact pvwStep_sanitized F desc κ C (some crs) (.inr nq) st hz
  all_goals
    simp only [pvwFixedCRSMachineSampled, StateT.run, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact sanitizePVWState_idem _ _ st

private theorem fixedCRSS_step (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q) (st : PVWState) (crs : PVWCRS)
    (hcrs : pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) crs = crs)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle q).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle q).run (st, crs)) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
  · exact fixedCRSS_step_inl F d κ C i x st crs hst
  · exact fixedCRSS_step_inr_inl F d κ C i x st crs hst
  · exact fixedCRSS_step_net F d κ C nq st crs
  · refine (closeEval_corruptRouter_fcrs (pvwOTHybrid F d) (pvwCRS F.toPrimeOrderGroupFamily d)
      κ C fq st crs).trans ?_
    rcases fq with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, StateT.run,
        hcrs, hst, map_pure, Machine.closeEval_pure] <;> rfl

/-- Running the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` with `dummyAdversary`
is identically distributed to sampling `crs` from `pvwCRS` and running `pvwFixedCRSMachineSampled`
on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocol_eq_fixedCRS {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocol F d κ C)
  let M₂ := fixedCRSWithSampleS F d κ C
  let castS : M₂.State → M₁.State := fun s => s
  let Inv : M₂.State → Prop := fun p =>
    pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) p.2 = p.2 ∧
      sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ)) p.1 = p.1
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (castS s))
      (fun q ⟨st, crs⟩ hs => by
        have hstep : Machine.closeEval ((M₁.handle q).run (castS (st, crs))) =
            Machine.closeEval ((M₂.handle q).run (st, crs)) :=
          fixedCRSS_step F d κ C q st crs hs.1 hs.2
        rw [PMF.pure_bind, hstep]
        simp only [PMF.pure_map]
        exact (PMF.bind_pure _).symm)
      (fun q ⟨st, crs⟩ hs y hm => by
        have hm' : y ∈ (Machine.closeEval ((fun x => (x.1, (x.2, crs))) <$>
            ((pvwFixedCRSMachineSampled F (d κ) crs κ C).handle q).run st)).support := hm
        rw [Machine.closeEval_map] at hm'
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
        exact ⟨hs.1, pvwFixedCRSMachineSampled_handle_sanitized F (d κ) crs κ C q st hz⟩)
      (by
        simp only [M₁, M₂, castS, corruptRouter, pvwOTProtocol, compose, Machine.comp, hybridWrap,
          pvwOTHybrid, pvwOTHybridAt, fcrs, IdealFunctionality.toProtocol, fixedCRSWithSampleS,
          paramInitMachine, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
          PMF.pure_bind, PMF.bind_pure, ← PMF.bind_pure_comp]
        rfl)
      (fun s hs => by
        have hs' : s ∈ (ProbComp.eval ((fun p => (({} : PVWState), p)) <$>
          pvwCRS F.toPrimeOrderGroupFamily d κ)).support := hs
        rw [ProbComp.eval_map] at hs'
        obtain ⟨crs, hcrs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
        obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS _ _ _ hcrs
        exact ⟨pvwClampCRS_crsOfExponents _ _ _ _ _, rfl⟩) prog
  exact heq.trans (eval_run_paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ)
    ({} : PVWState) (fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle) prog)

/-! ### Canonical state invariant, draw budget, and one-pass `Machine.closeTo_eval_run` bridge -/

private structure PVWCanonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (st : PVWState) :
    Prop where
  hct : ∀ sm, st.senderCT = some sm →
    pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) sm = sm
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      ∃ A B : F.Carrier desc, rc.pk = { a := F.encode desc A, b := F.encode desc B }

private theorem PVWCanonInv.sanitize {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (h : PVWCanonInv F desc st) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st = st := by
  cases st with
  | mk sm ct rc ro =>
    simp only [sanitizePVWState, PVWState.mk.injEq, true_and, and_true]
    exact ⟨by cases ct with | none => rfl | some s => simp [h.hct s rfl],
      by cases rc with
      | none => rfl
      | some r =>
        obtain ⟨hlt, A, B, hpk⟩ := h.hrc r rfl
        have hcl : pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) r.pk = r.pk :=
          hpk ▸ pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
        simp [Nat.mod_eq_of_lt hlt, hcl]⟩

private theorem pvwCanon_with_recvChoice {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (hst : PVWCanonInv F desc st) (α y z : ZMod (F.order desc)) (b : Bool)
    (r : ZMod (F.order desc)) :
    PVWCanonInv F desc { st with recvChoice := some ⟨b, r.val, pvwChoosePK
      F.toPrimeOrderGroupFamily desc (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z)
      b r.val⟩ } :=
  ⟨hst.hct, fun _ heq => by
    cases heq
    refine ⟨r.val_lt, ?_⟩
    rw [pvwChoosePK_crsOfExponents]
    cases b <;> exact ⟨_, _, rfl⟩⟩

private theorem pvwCanon_with_senderCT {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (hst : PVWCanonInv F desc st) (α y z : ZMod (F.order desc))
    (A B : F.Carrier desc) (s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) :
    PVWCanonInv F desc { st with senderCT := some (pvwEncryptPair F.toPrimeOrderGroupFamily desc
      (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z)
      { a := F.encode desc A, b := F.encode desc B } s₀ t₀ s₁ t₁ msgs) } :=
  ⟨fun _ heq => by
    cases heq
    exact pvwClampSendMsg_encryptPair _ _ α y z A B s₀ t₀ s₁ t₁ msgs, hst.hrc⟩

private theorem pvwEncryptPair_mod (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (s₀ t₀ s₁ t₁ : ℕ)
    (msgs : OTMessages Bool) :
    let crs := pvwCRSOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    pvwEncryptPair F desc crs pk s₀ t₀ s₁ t₁ msgs =
      pvwEncryptPair F desc crs pk (s₀ : ZMod (F.order desc)).val (t₀ : ZMod (F.order desc)).val
        (s₁ : ZMod (F.order desc)).val (t₁ : ZMod (F.order desc)).val msgs := by
  simp only [pvwEncryptPair, pvwEncryptBranch, pvwBranchPK, pvwCRSOfExponents, Bool.false_eq_true,
    ↓reduceIte, F.wordSub_encode, F.smul_encode, ZMod.natCast_zmod_val]

private theorem iid_two_bind {α β : Type} (μ : PMF α) (f : α → α → PMF β) :
    (Probability.PMF.iid μ 2).bind (fun a => f (a 0) (a 1)) =
      μ.bind fun a₀ => μ.bind fun a₁ => f a₀ a₁ := by
  simp only [Probability.PMF.iid, pmf_norm]
  rfl

private theorem iid_four_bind {α β : Type} (μ : PMF α) (f : α → α → α → α → PMF β) :
    (Probability.PMF.iid μ 4).bind (fun a => f (a 0) (a 1) (a 2) (a 3)) =
      μ.bind fun a₀ => μ.bind fun a₁ => μ.bind fun a₂ => μ.bind fun a₃ => f a₀ a₁ a₂ a₃ := by
  simp only [Probability.PMF.iid, pmf_norm]
  rfl

private noncomputable def pvwSampleBudget (C : Finset (Fin 2)) (κ : ℕ) (st : PVWState) :
    ℝ≥0∞ :=
  (if (1 : Fin 2) ∉ C ∧ st.recvChoice.isNone then (1 : ℝ≥0∞) / 2 ^ κ else 0) +
    (if (0 : Fin 2) ∉ C ∧ st.senderCT.isNone then (4 : ℝ≥0∞) / 2 ^ κ else 0)

private theorem coe_pvwFixedBudget (C : Finset (Fin 2)) (κ : ℕ) :
    pvwSampleBudget C κ {} =
      ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
    simp only [pvwSampleBudget, Option.isNone_none, h1, h0, not_true_eq_false, not_false_eq_true,
      and_self, false_and, ↓reduceIte, zero_add, add_zero, ENNReal.coe_zero, zero_div,
      ENNReal.coe_div (pow_ne_zero κ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.coe_one, ENNReal.coe_add]
  rw [ENNReal.add_div]

private theorem closeTo_pure_upd {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {C : Finset (Fin 2)} {κ : ℕ} {R β : Type} (r : R) {st st' : PVWState}
    (hst' : PVWCanonInv F desc st') (hb : pvwSampleBudget C κ st' ≤ pvwSampleBudget C κ st)
    {k₁ k₂ : R × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    CloseTo (k₁ (r, sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (F.order desc) st'))
      (k₂ (r, st')) (pvwSampleBudget C κ st) := by
  rw [hst'.sanitize]
  exact (hk r st' st' ⟨rfl, hst'⟩).mono hb

private theorem closeTo_fixedCRSS_choose {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (b : Bool) (st : PVWState) (hst : PVWCanonInv F desc st) (hi : i ∉ C) (hi0 : i ≠ 0)
    (hrc : st.recvChoice = none)
    {k₁ k₂ : Option (OTOutput Bool) × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inl (i, .choose b))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inl (i, .choose b))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  dsimp only
  set crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z with hcrsDef
  have hcrs : pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc) crs = crs :=
    pvwClampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  have hL : (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inl (i, .choose b))).run st)).bind k₁ =
      ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map
        (Nat.cast : ℕ → ZMod (F.order desc))).bind fun r =>
        k₁ (none, { st with recvChoice := some ⟨b, r.val,
          pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r.val⟩ }) := by
    dsimp only [pvwFixedCRSMachineSampled, pvwStep, StateT.run]
    rw [hst.sanitize]
    simp only [hi, hi0, ↓reduceIte, hrc, hcrs, Machine.closeEval_sample, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    have hz := (pvwCanon_with_recvChoice hst α y z b (r : ZMod (F.order desc))).sanitize
    simp only [ZMod.val_natCast, ← hcrsDef] at hz
    simp only [ZMod.val_natCast, hz]
  have hR : (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inl (i, .choose b))).run st)).bind k₂ =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r =>
        k₂ (none, { st with recvChoice := some ⟨b, r.val,
          pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r.val⟩ }) := by
    dsimp only [pvwFixedCRSMachine, StateT.run]
    simp only [hi, hi0, ↓reduceIte, hrc, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure, PMF.bind_bind, PMF.pure_bind, bind_eval_pvwUnifExp]
  rw [hL, hR]
  refine ((F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ desc).symm.bind
    (δ := if (0 : Fin 2) ∉ C ∧ st.senderCT.isNone then (4 : ℝ≥0∞) / 2 ^ κ else 0) fun r _ =>
    (hk none { st with recvChoice := some ⟨b, r.val,
      pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r.val⟩ } _
      ⟨rfl, pvwCanon_with_recvChoice hst α y z b r⟩).mono (by
        simp only [pvwSampleBudget, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte,
          zero_add, le_rfl])).mono ?_
  have hi1 : (1 : Fin 2) ∉ C := (show i = 1 by fin_cases i <;> [exact (hi0 rfl).elim; rfl]) ▸ hi
  simp only [pvwSampleBudget, hrc, Option.isNone_none, hi1, not_false_eq_true, and_self,
    ↓reduceIte, ENNReal.coe_div (pow_ne_zero κ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, le_rfl]

private theorem closeTo_fixedCRSS_deliverPK_ok {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (pk : PVWRecvMsg)
    (st : PVWState) (hst : PVWCanonInv F desc st) (msgs : OTMessages Bool)
    (h0 : (0 : Fin 2) ∉ C) (hsm : st.senderMsgs = some msgs) (hct : st.senderCT = none)
    (hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
      else st.recvChoice.map (·.pk) == some pk) = true)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  dsimp only
  set crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z with hcrsDef
  have hcrs : pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc) crs = crs :=
    pvwClampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  have hpk : ∃ A B : F.Carrier desc, pk = { a := F.encode desc A, b := F.encode desc B } := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem hok.1
      obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem hok.2
      exact ⟨A, B, by cases pk; simp [hA, hB]⟩
    · simp only [h1, ↓reduceIte, beq_iff_eq] at hok
      cases hrc : st.recvChoice with
      | none => simp only [hrc, Option.map_none, reduceCtorEq] at hok
      | some rc =>
        simp only [hrc, Option.map_some, Option.some.injEq] at hok
        obtain ⟨_, A, B, hAB⟩ := hst.hrc rc hrc
        exact ⟨A, B, hok.symm.trans hAB⟩
  obtain ⟨A, B, rfl⟩ := hpk
  have hcl := pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
  let pkE : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
  let stCT (a₀ a₁ a₂ a₃ : ZMod (F.order desc)) : PVWState :=
    { st with senderCT := some (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs pkE
        a₀.val a₁.val a₂.val a₃.val msgs) }
  have hL : (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl (.deliverPK pkE))))).run st)).bind k₁ =
      (Probability.PMF.iid ((F.toPrimeOrderGroupFamily.sampleExp κ desc).eval.map
        (Nat.cast : ℕ → ZMod (F.order desc))) 4).bind fun v =>
          k₁ (.inr (.inl .ack), stCT (v 0) (v 1) (v 2) (v 3)) := by
    refine Eq.trans ?_ (iid_four_bind _ fun a₀ a₁ a₂ a₃ =>
      k₁ (.inr (.inl .ack), stCT a₀ a₁ a₂ a₃)).symm
    dsimp only [pvwFixedCRSMachineSampled, pvwStep, StateT.run, stCT, pkE]
    rw [hst.sanitize]
    simp only [h0, ↓reduceIte, hsm, hct, hok, hcrs, hcl, Machine.closeEval_sample, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s₀ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun t₀ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun s₁ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun t₁ _ => ?_
    have hz := (pvwCanon_with_senderCT hst α y z A B s₀ t₀ s₁ t₁ msgs).sanitize
    have hm := pvwEncryptPair_mod F.toPrimeOrderGroupFamily desc α y z A B s₀ t₀ s₁ t₁ msgs
    simp only [hsm, ← hcrsDef] at hz hm
    rw [hz, hm]
  have hR : (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inr (.inr (.inl (.deliverPK pkE))))).run st)).bind k₂ =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod (F.order desc))) 4).bind fun v =>
        k₂ (.inr (.inl .ack), stCT (v 0) (v 1) (v 2) (v 3)) := by
    refine Eq.trans ?_ (iid_four_bind _ fun a₀ a₁ a₂ a₃ =>
      k₂ (.inr (.inl .ack), stCT a₀ a₁ a₂ a₃)).symm
    dsimp only [pvwFixedCRSMachine, StateT.run, stCT, pkE]
    simp only [h0, ↓reduceIte, hsm, hct, hok, pvwSampleEncPair, Machine.closeEval_bind,
      Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      bind_eval_pvwUnifExp, PMF.bind_bind, PMF.pure_bind]
  rw [hL, hR]
  refine (((F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ desc).symm.iid 4).bind
    (δ := if (1 : Fin 2) ∉ C ∧ st.recvChoice.isNone then (1 : ℝ≥0∞) / 2 ^ κ else 0)
    fun v _ => (hk (.inr (.inl .ack)) (stCT (v 0) (v 1) (v 2) (v 3)) _
      ⟨rfl, pvwCanon_with_senderCT hst α y z A B _ _ _ _ msgs⟩).mono (by
        simp only [stCT, pvwSampleBudget, Option.isNone_some, Bool.false_eq_true, and_false,
          ↓reduceIte, add_zero, le_rfl])).mono ?_
  simp only [pvwSampleBudget, hct, Option.isNone_none, h0, not_false_eq_true, and_self,
    ↓reduceIte, ENNReal.coe_div (pow_ne_zero κ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, Nat.cast_ofNat, mul_one_div, add_comm, le_rfl]

private theorem closeTo_fixedCRSS_inl {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : OTInput Bool) (st : PVWState) (hst : PVWCanonInv F desc st)
    {k₁ k₂ : Option (OTOutput Bool) × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inl (i, x))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inl (i, x))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  by_cases hi : i ∈ C
  · dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
    rw [hst.sanitize]
    simp only [hi, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
    exact closeTo_pure_upd none hst le_rfl hk
  · by_cases hi0 : i = 0
    · dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      subst hi0
      simp only [hi, ↓reduceIte]
      cases x <;> cases st.senderMsgs <;>
        simp only [Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      · exact closeTo_pure_upd (st' := { st with senderMsgs := some _ }) none
          ⟨hst.hct, hst.hrc⟩ le_rfl hk
      all_goals exact closeTo_pure_upd none hst le_rfl hk
    · cases x with
      | choose b =>
        cases hrc : st.recvChoice with
        | none => exact closeTo_fixedCRSS_choose F desc α y z κ C i b st hst hi hi0 hrc hk
        | some _ =>
          dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
          rw [hst.sanitize]
          simp only [hi, hi0, ↓reduceIte, hrc, Machine.closeEval_sample, Machine.closeEval_pure,
            pmf_norm]
          exact closeTo_pure_upd none hst le_rfl hk
      | query | send _ =>
        dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
        rw [hst.sanitize]
        simp only [hi, hi0, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
        exact closeTo_pure_upd _ hst le_rfl hk

private theorem closeTo_fixedCRSS_net {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ)
    (st : PVWState) (hst : PVWCanonInv F desc st)
    {k₁ k₂ : RoutedNetR (OTOutput Bool) PVWFullNetR × PVWState → PMF β}
    (hk : ∀ a s₁ s₂, s₁ = s₂ ∧ PVWCanonInv F desc s₂ →
      CloseTo (k₁ (a, s₁)) (k₂ (a, s₂)) (pvwSampleBudget C κ s₁)) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl nq)))).run st)).bind k₁)
      ((Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
        (.inr (.inr (.inl nq)))).run st)).bind k₂)
      (pvwSampleBudget C κ st) := by
  cases nq with
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      simp only [h0, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      exact closeTo_pure_upd _ hst le_rfl hk
    · cases hsm : st.senderMsgs <;> cases hct : st.senderCT
      case some.none msgs =>
        by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
            else st.recvChoice.map (·.pk) == some pk) = true
        · exact closeTo_fixedCRSS_deliverPK_ok F desc α y z κ C pk st hst msgs h0 hsm hct hok hk
        · dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
          rw [hst.sanitize]
          simp only [h0, ↓reduceIte, hsm, hct, hok, Bool.false_eq_true, Machine.closeEval_sample,
            Machine.closeEval_pure, pmf_norm]
          exact closeTo_pure_upd _ hst le_rfl hk
      all_goals
        dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
        rw [hst.sanitize]
        simp only [h0, ↓reduceIte, hsm, hct, Machine.closeEval_sample, Machine.closeEval_pure,
          pmf_norm]
        exact closeTo_pure_upd _ hst le_rfl hk
  | readPK | readCT =>
    dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
    rw [hst.sanitize]
    simp only [Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
    exact closeTo_pure_upd _ hst le_rfl hk
  | deliverCT ct =>
    dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
    rw [hst.sanitize]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      exact closeTo_pure_upd _ hst le_rfl hk
    · simp only [h1, ↓reduceIte]
      cases st.recvOut <;> cases hrc : st.recvChoice <;>
        try (simp only [Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
             exact closeTo_pure_upd _ hst le_rfl hk)
      dsimp only
      split_ifs <;> simp only [Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      · rw [← hrc]
        exact closeTo_pure_upd (st' := { st with recvOut := some (.delivered _) }) _
          ⟨hst.hct, hst.hrc⟩ le_rfl hk
      · exact closeTo_pure_upd _ hst le_rfl hk
  | abort =>
    dsimp only [pvwFixedCRSMachineSampled, pvwStep, pvwFixedCRSMachine, StateT.run]
    rw [hst.sanitize]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      exact closeTo_pure_upd _ hst le_rfl hk
    · simp only [h1, ↓reduceIte]
      cases st.recvOut <;> simp only [Machine.closeEval_sample, Machine.closeEval_pure, pmf_norm]
      · exact closeTo_pure_upd (st' := { st with recvOut := some .aborted }) _
          ⟨hst.hct, hst.hrc⟩ le_rfl hk
      · exact closeTo_pure_upd _ hst le_rfl hk

/-- On any canonical CRS `pvwCRSOfExponents`, `pvwFixedCRSMachineSampled` (`sampleExp` +
sanitization) and `pvwFixedCRSMachine` (`pvwUnifExp`) are statistically close in `CloseTo` for any
client program type `α`, with distance at most
`((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`5 / 2 ^ κ`, `1 / 2 ^ κ`, `4 / 2 ^ κ`, `0` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem closeTo_eval_run_pvwFixedCRSMachineSampled {β : Type}
    (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (α y z : ZMod (F.order desc))
    (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec β) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    CloseTo ((pvwFixedCRSMachineSampled F desc crs κ C).run prog).eval
      ((pvwFixedCRSMachine F desc crs C).run prog).eval
      ((((if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  set crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z with hcrsDef
  have hcrs : pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound desc) crs = crs :=
    pvwClampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  rw [← coe_pvwFixedBudget C κ]
  refine Machine.closeTo_eval_run (pvwFixedCRSMachineSampled F desc crs κ C)
    (pvwFixedCRSMachine F desc crs C) (fun s₁ s₂ => s₁ = s₂ ∧ PVWCanonInv F desc s₂)
    (pvwSampleBudget C κ) (pvwSampleBudget C κ {}) prog ?_ ?_
  · intro k₁ k₂ hk
    dsimp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine] at k₁ k₂ hk ⊢
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    exact hk {} {} ⟨rfl, ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
  · intro q s₁ st k₁ k₂ ⟨hEq, hst⟩ hk
    dsimp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine] at s₁ st k₁ k₂ hEq hst hk
    subst s₁
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨i, ⟨⟩⟩ | ⟨⟩
    · exact closeTo_fixedCRSS_inl F desc α y z κ C i x st hst hk
    · simp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure,
        PMF.pure_bind]
      exact closeTo_pure_upd (.inl none) hst le_rfl hk
    · exact closeTo_fixedCRSS_net F desc α y z κ C nq st hst hk
    all_goals
      simp only [pvwFixedCRSMachineSampled, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure,
        hcrs, hst.sanitize, PMF.pure_bind]
      exact hk _ st st ⟨rfl, hst⟩

/-- On any canonical CRS `pvwCRSOfExponents`, switching `pvwFixedCRSMachineSampled` (`sampleExp` +
sanitization) to `pvwFixedCRSMachine` (`pvwUnifExp`) changes the output distribution by at most
`((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`5 / 2 ^ κ`, `1 / 2 ^ κ`, `4 / 2 ^ κ`, `0` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem advantage_pvwFixedCRSMachineSampled_le (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Game.advantage ((pvwFixedCRSMachineSampled F desc crs κ C).run prog).eval
      ((pvwFixedCRSMachine F desc crs C).run prog).eval ≤
      ((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ :=
  Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_run_pvwFixedCRSMachineSampled F desc α y z κ C prog)

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` yields `CloseTo` distance at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
for any client program type `α`. -/
theorem closeTo_eval_exec_pvwOTProtocol_ideal {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    CloseTo ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval
      ((corruptRouter C (pvwOTProtocolIdeal F d κ C)).run prog).eval
      (((2 + (if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1) +
        (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
  let Fp := F.toPrimeOrderGroupFamily
  have hL : ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (Probability.PMF.iid ((Fp.sampleExp κ (d κ)).eval.map
        (Nat.cast : ℕ → ZMod (F.order (d κ)))) 2).bind fun v =>
          ((pvwFixedCRSMachineSampled F (d κ)
            (pvwCRSOfExponents Fp (d κ) (v 0) (v 1) (v 0 * v 1)) κ C).run prog).eval := by
    rw [eval_exec_pvwOTProtocol_eq_fixedCRS, iid_two_bind (f := fun a₀ a₁ =>
      ((pvwFixedCRSMachineSampled F (d κ)
        (pvwCRSOfExponents Fp (d κ) a₀ a₁ (a₀ * a₁)) κ C).run prog).eval)]
    simp only [pvwCRS, pvwCRSOfExponents, Fp, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    simp only [F.toPrimeOrderGroupFamily.smul_encode, smul_smul, mul_comm]
  have hR : ((corruptRouter C (pvwOTProtocolIdeal F d κ C)).run prog).eval =
      (Probability.PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d κ)))) 2).bind fun v =>
        ((pvwFixedCRSMachine F (d κ)
          (pvwCRSOfExponents Fp (d κ) (v 0) (v 1) (v 0 * v 1)) C).run prog).eval := by
    rw [eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval, iid_two_bind (f := fun a₀ a₁ =>
      ((pvwFixedCRSMachine F (d κ)
        (pvwCRSOfExponents Fp (d κ) a₀ a₁ (a₀ * a₁)) C).run prog).eval)]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rfl
  rw [hL, hR]
  refine (((Fp.closeTo_uniform_sampleExp κ (d κ)).symm.iid 2).bind fun v _ =>
    closeTo_eval_run_pvwFixedCRSMachineSampled F (d κ) (v 0) (v 1) (v 0 * v 1) κ C prog).mono
    ?_
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
  rw [Nat.cast_ofNat, mul_one_div, ← add_div, ← add_assoc]

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` changes the output distribution by at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`7 / 2 ^ κ`, `3 / 2 ^ κ`, `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem advantage_pvwOTProtocol_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval ≤
      (2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  exact Game.closeTo_iff_advantage_le.mp
    (closeTo_eval_exec_pvwOTProtocol_ideal F d κ C (Z κ z))

end Cslib.Crypto.Protocols.UC
