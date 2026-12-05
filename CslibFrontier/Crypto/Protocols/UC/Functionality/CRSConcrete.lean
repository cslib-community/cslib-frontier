/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete UC Security, TV Transfer, and Sharpness Bounds for `fcrs`

This module equips the common reference string ideal functionality `fcrs`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`) with:

1. Concrete `0`-error replay/consistency guarantees under `Game.SuccWithin`, both across arbitrary
   adversaries (`fcrs_consistency_succWithin`) and across honest, corrupt-party, and backdoor reads
   under `dummyAdversary` (`fcrs_backdoor_consistency_succWithin`).
2. Exact `1×` total-variation transfer when replacing the CRS sampler `sample₁` by a `CloseTo`
   sampler `sample₂` (`advantage_fcrs_le_of_closeTo`, `fcrs_indistinguishableWithin_of_closeTo`,
   `fcrs_close_of_closeTo`), together with strict-PPT and reply-bound packaging via `fcrs_isPPT` and
   `fcrs_repliesFitOn` (`fcrs_ppt_transfer`).
3. Explicit `1`-query sharpness lower bounds: exact guessing probability `(sample κ).eval (guess κ)`
   (`(m κ)⁻¹` for uniform `Fin (m κ)`) and exact distinguishing advantage against a predicate gap,
   refuting `Game.SuccWithin` and `Game.IndistinguishableWithin` below those thresholds over
   arbitrary resource predicates `Within` and `Game.WithinQueries 1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsConsistencyGame`,
  `Cslib.Crypto.Protocols.UC.crsBackdoorConsistencyGame`: concrete `0`-error replay monitors for
  `fcrs`.
* `Cslib.Crypto.Protocols.UC.crsGuessEnv`: `1`-query UC environment guessing the sampled CRS.
* `Cslib.Crypto.Protocols.UC.crsDistinguishEnv`: `1`-query UC environment distinguishing two CRS
  samplers along a Boolean predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.fcrs_consistency_succWithin`,
  `Cslib.Crypto.Protocols.UC.fcrs_backdoor_consistency_succWithin`: `0`-error concrete replay
  consistency of `fcrs` over arbitrary `Within`.
* `Cslib.Crypto.Protocols.UC.exec_fcrs_eq_bind_sample`,
  `Cslib.Crypto.Protocols.UC.advantage_fcrs_le_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.fcrs_indistinguishableWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.fcrs_close_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.fcrs_ppt_transfer`: exact `1×` TV transfer across samplers and
  PPT/reply-bound packaging.
* `Cslib.Crypto.Protocols.UC.not_fcrs_guess_succWithin`,
  `Cslib.Crypto.Protocols.UC.not_fcrs_guess_succWithin_unifFin_withinQueries`,
  `Cslib.Crypto.Protocols.UC.not_fcrs_indistinguishableWithin_of_pred_gap`,
  `Cslib.Crypto.Protocols.UC.not_fcrs_indistinguishableWithin_bool_withinQueries`:
  explicit `1`-query sharpness refutations.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete consistency monitors and `0`-error guarantees -/

/-- State of the replay-consistency monitor wrapping an execution machine `EM`. -/
structure CrsConsistState (CRS S : Type) : Type where
  /-- First CRS observed by any monitored query. -/
  seen : Option CRS := none
  /-- Flag raised if two monitored reads disagree. -/
  inconsistent : Bool := false
  /-- Underlying state of the execution machine. -/
  inner : S

/-- Update `(seen, inconsistent)` upon observing optional CRS reply `out`. -/
@[expose] def updateCrsSeen {CRS : Type} [DecidableEq CRS]
    (stSeen : Option CRS) (prevBad : Bool) (out : Option CRS) : Option CRS × Bool :=
  match out, stSeen with
  | none, s => (s, prevBad)
  | some c, none => (some c, prevBad)
  | some c, some c0 => (some c0, prevBad || decide (c ≠ c0))

/-- Execution monitor for `fcrs` honest-party consistency: checks that all honest party reads return
matching CRS values across the entire execution. -/
@[expose] def crsConsistencyMonitor {n : ℕ} {CRS AdvQ AdvR : Type} [DecidableEq CRS]
    (C : Finset (Fin n)) (EM : Machine OracleSpec.empty (execSpec n Unit CRS AdvQ AdvR)) :
    Machine OracleSpec.empty (execSpec n Unit CRS AdvQ AdvR) where
  State := CrsConsistState CRS EM.State
  init := (fun s => { inner := s }) <$> EM.init
  handle
    | .inl (i, ()) => fun st => do
      let (out, s') ← EM.handle (.inl (i, ())) st.inner
      let upd := if i ∈ C then (st.seen, st.inconsistent)
        else updateCrsSeen st.seen st.inconsistent out
      pure (out, { seen := upd.1, inconsistent := upd.2, inner := s' })
    | .inr q => fun st => do
      let (out, s') ← EM.handle (.inr q) st.inner
      pure (out, { st with inner := s' })

/-- Concrete security game returning `true` iff two honest-party reads in an execution against
`fcrs` ever disagree. -/
@[expose] noncomputable def crsConsistencyGame {n : ℕ} {CRS AdvQ AdvR : Type} [DecidableEq CRS]
    (P : Protocol n Unit CRS Unit CRS)
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n Unit CRS AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let s ← (crsConsistencyMonitor C (execMachine P A κ C)).init
    let out ← Machine.closeProgram
      ((crsConsistencyMonitor C (execMachine P A κ C)).runFrom (Z κ (z κ)) s)
    return out.2.inconsistent

/-- Execution monitor for `fcrs` against `dummyAdversary`: additionally watches corrupt party
reads and backdoor CRS reads, flagging any disagreement with `seen`. -/
@[expose] def crsBackdoorConsistMonitor {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (C : Finset (Fin n))
    (EM : Machine OracleSpec.empty
      (execSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS))) :
    Machine OracleSpec.empty
      (execSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) where
  State := CrsConsistState CRS EM.State
  init := (fun s => { inner := s }) <$> EM.init
  handle
    | .inl (i, ()) => fun st => do
      let (out, s') ← EM.handle (.inl (i, ())) st.inner
      let upd := if i ∈ C then (st.seen, st.inconsistent)
        else updateCrsSeen st.seen st.inconsistent out
      pure (out, { seen := upd.1, inconsistent := upd.2, inner := s' })
    | .inr (.inl (i, ())) => fun st => do
      let (out, s') ← EM.handle (.inr (.inl (i, ()))) st.inner
      let obs := match out with | .inl v => v | .inr _ => none
      let upd := if i ∈ C then updateCrsSeen st.seen st.inconsistent obs
        else (st.seen, st.inconsistent)
      pure (out, { seen := upd.1, inconsistent := upd.2, inner := s' })
    | .inr (.inr ()) => fun st => do
      let (out, s') ← EM.handle (.inr (.inr ())) st.inner
      let obs := match out with | .inr c => some c | .inl _ => none
      let upd := updateCrsSeen st.seen st.inconsistent obs
      pure (out, { seen := upd.1, inconsistent := upd.2, inner := s' })

/-- Concrete security game returning `true` iff any honest party read, corrupt party read, or
backdoor read of `fcrs` under `dummyAdversary` disagrees. -/
@[expose] noncomputable def crsBackdoorConsistencyGame {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (P : Protocol n Unit CRS Unit CRS)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Z : Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS))
    (κ : ℕ) : Game :=
  ProbComp.eval do
    let s ← (crsBackdoorConsistMonitor C
      (execMachine P (dummyAdversary n _ _) κ C)).init
    let out ← Machine.closeProgram
      ((crsBackdoorConsistMonitor C
        (execMachine P (dummyAdversary n _ _) κ C)).runFrom (Z κ (z κ)) s)
    return out.2.inconsistent

private theorem fcrs_handle_state {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × Unit) ⊕ Unit) (s : CRS)
    {r : protocolSpec n Unit CRS Unit CRS q × CRS}
    (hr : r ∈ (Machine.closeEval
      ((((fcrs n sample).toProtocol κ C).handle q).run s)).support) :
    r.2 = s := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩ <;> (
    dsimp only [IdealFunctionality.toProtocol, fcrs, StateT.run] at hr
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    exact congrArg Prod.snd hr)

private theorem execMachine_fcrs_inr_state {n : ℕ} {CRS AdvQ AdvR : Type}
    (sample : ℕ → ProbComp CRS) (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (q : AdvQ)
    (u : (liftAdversary (A κ C)).State) (s : CRS)
    {r : execSpec n Unit CRS AdvQ AdvR (.inr q) ×
      (execMachine (fcrs n sample).toProtocol A κ C).State}
    (hr : r ∈ (Machine.closeEval
      (((execMachine (fcrs n sample).toProtocol A κ C).handle (.inr q)).run (u, s))).support) :
    r.2.2 = s := by
  erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hr
  obtain ⟨⟨⟨r', sA'⟩, sP'⟩, hr', hEq⟩ := hr
  have hs := corruptRouter_invariant_of_mem_support_runFrom C ((fcrs n sample).toProtocol κ C)
    (fun a b => a = s → b = s) (fun _ h => h) (fun hab hbc h => hbc (hab h))
    (fun q' s' y hy hs' => hs' ▸ fcrs_handle_state sample κ C q' s' hy)
    (liftNet (((A κ C).handle q).run u)) s hr' rfl
  subst hEq
  exact hs

private theorem updateCrsSeen_inv {CRS : Type} [DecidableEq CRS]
    {stSeen : Option CRS} {s : CRS}
    (hseen : ∀ c0, stSeen = some c0 → c0 = s) :
    let upd := updateCrsSeen stSeen false (some s)
    upd.2 = false ∧ ∀ c0, upd.1 = some c0 → c0 = s := by
  cases stSeen with
  | none =>
    simp [updateCrsSeen]
  | some c0 =>
    have hc : c0 = s := hseen c0 rfl
    subst hc
    simp [updateCrsSeen]

private theorem crsConsistency_step {n : ℕ} {CRS AdvQ AdvR : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × Unit) ⊕ AdvQ)
    (st : CrsConsistState CRS ((execMachine (fcrs n sample).toProtocol A κ C).State))
    {y : execSpec n Unit CRS AdvQ AdvR q ×
      CrsConsistState CRS ((execMachine (fcrs n sample).toProtocol A κ C).State)}
    (hpre : st.inconsistent = false ∧ ∀ c0, st.seen = some c0 → c0 = st.inner.2)
    (hy : y ∈ (Machine.closeEval (((crsConsistencyMonitor C
      (execMachine (fcrs n sample).toProtocol A κ C)).handle q).run st)).support) :
    y.2.inconsistent = false ∧ ∀ c0, y.2.seen = some c0 → c0 = y.2.inner.2 := by
  rcases q with ⟨i, ⟨⟩⟩ | q
  · dsimp only [crsConsistencyMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    rw [Machine.mem_support_closeEval_pure.mp hy]
    by_cases hi : i ∈ C
    · have hex := execMachine_handle_inl_of_mem (fcrs n sample).toProtocol A κ C hi ()
      rw [hex] at hres
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      simp only [hi, ↓reduceIte]
      exact hpre
    · have hex := execMachine_handle_inl_of_notMem (fcrs n sample).toProtocol A κ C hi ()
        st.inner
      change res ∈ (Machine.closeEval (((execMachine (fcrs n sample).toProtocol A κ C).handle
        (.inl (i, ()))).run st.inner)).support at hres
      erw [hex, Machine.closeEval_map, PMF.mem_support_map_iff] at hres
      obtain ⟨r', hr', rfl⟩ := hres
      dsimp only [IdealFunctionality.toProtocol, fcrs, StateT.run] at hr'
      erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr'
      subst hr'
      simpa [hi, hpre.1] using updateCrsSeen_inv hpre.2
  · dsimp only [crsConsistencyMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    rw [Machine.mem_support_closeEval_pure.mp hy]
    have hst := execMachine_fcrs_inr_state sample A κ C q st.inner.1 st.inner.2 hres
    exact ⟨hpre.1, fun c0 hc0 => (hpre.2 c0 hc0).trans hst.symm⟩

private theorem execMachine_fcrs_dummy_inr_inl_mem {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∈ C)
    (u : (liftAdversary (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) κ C)).State)
    (s : CRS) :
    Machine.closeEval (((execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C).handle
      (.inr (.inl (i, ())))).run (u, s)) = PMF.pure (Sum.inl (some s), (u, s)) := by
  have h := Machine.closeEval_comp_handle (liftAdversary (dummyAdversary n _ _ κ C))
    (corruptRouter C ((fcrs n sample).toProtocol κ C)) (.inr (.inl (i, ()))) u s
  change Machine.closeEval (((execMachine (fcrs n sample).toProtocol
    (dummyAdversary n _ _) κ C).handle (.inr (.inl (i, ())))).run (u, s)) = _ at h
  rw [h]
  have h2 : (((liftAdversary (dummyAdversary n (RoutedNetQ n Unit Unit)
      (RoutedNetR CRS CRS) κ C)).handle (.inr (.inl (i, ())))).run u) =
      (fun r => (r, u)) <$> liftNet (queryNet (NetQ := RoutedNetQ n Unit Unit)
        (NetR := RoutedNetR CRS CRS) (.inl (i, ()))) := rfl
  erw [h2, Machine.runFrom_map, Machine.closeEval_map, closeEval_ideal_queryNet_inl]
  dsimp only [fcrs, StateT.run, routeNet]
  simp only [hi, ↓reduceIte, ProbComp.eval_pure]
  erw [PMF.pure_map]
  erw [PMF.pure_map]
  erw [PMF.pure_map]
  rfl

private theorem execMachine_fcrs_dummy_inr_inl_notMem {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (u : (liftAdversary (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) κ C)).State)
    (s : CRS) :
    Machine.closeEval (((execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C).handle
      (.inr (.inl (i, ())))).run (u, s)) = PMF.pure (Sum.inl none, (u, s)) := by
  have h := Machine.closeEval_comp_handle (liftAdversary (dummyAdversary n _ _ κ C))
    (corruptRouter C ((fcrs n sample).toProtocol κ C)) (.inr (.inl (i, ()))) u s
  change Machine.closeEval (((execMachine (fcrs n sample).toProtocol
    (dummyAdversary n _ _) κ C).handle (.inr (.inl (i, ())))).run (u, s)) = _ at h
  rw [h]
  have h2 : (((liftAdversary (dummyAdversary n (RoutedNetQ n Unit Unit)
      (RoutedNetR CRS CRS) κ C)).handle (.inr (.inl (i, ())))).run u) =
      (fun r => (r, u)) <$> liftNet (queryNet (NetQ := RoutedNetQ n Unit Unit)
        (NetR := RoutedNetR CRS CRS) (.inl (i, ()))) := rfl
  erw [h2, Machine.runFrom_map, Machine.closeEval_map, closeEval_ideal_queryNet_inl]
  dsimp only [fcrs, StateT.run, routeNet]
  simp only [hi, ↓reduceIte]
  erw [PMF.pure_map]
  erw [PMF.pure_map]
  rfl

private theorem execMachine_fcrs_dummy_inr_inr {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n))
    (u : (liftAdversary (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) κ C)).State)
    (s : CRS) :
    Machine.closeEval (((execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C).handle
      (.inr (.inr ()))).run (u, s)) = PMF.pure (Sum.inr s, (u, s)) := by
  have h := Machine.closeEval_comp_handle (liftAdversary (dummyAdversary n _ _ κ C))
    (corruptRouter C ((fcrs n sample).toProtocol κ C)) (.inr (.inr ())) u s
  change Machine.closeEval (((execMachine (fcrs n sample).toProtocol
    (dummyAdversary n _ _) κ C).handle (.inr (.inr ()))).run (u, s)) = _ at h
  rw [h]
  have h2 : (((liftAdversary (dummyAdversary n (RoutedNetQ n Unit Unit)
      (RoutedNetR CRS CRS) κ C)).handle (.inr (.inr ()))).run u) =
      (fun r => (r, u)) <$> liftNet (queryNet (NetQ := RoutedNetQ n Unit Unit)
        (NetR := RoutedNetR CRS CRS) (.inr ())) := rfl
  erw [h2, Machine.runFrom_map, Machine.closeEval_map, closeEval_ideal_queryNet_inr]
  dsimp only [fcrs, StateT.run]
  simp only [ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem crsBackdoorConsist_step {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit)
    (st : CrsConsistState CRS
      ((execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C).State))
    {y : execSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) q ×
      CrsConsistState CRS
        ((execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C).State)}
    (hpre : st.inconsistent = false ∧ ∀ c0, st.seen = some c0 → c0 = st.inner.2)
    (hy : y ∈ (Machine.closeEval (((crsBackdoorConsistMonitor C
      (execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C)).handle q).run
        st)).support) :
    y.2.inconsistent = false ∧ ∀ c0, y.2.seen = some c0 → c0 = y.2.inner.2 := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · dsimp only [crsBackdoorConsistMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    rw [Machine.mem_support_closeEval_pure.mp hy]
    by_cases hi : i ∈ C
    · have hex := execMachine_handle_inl_of_mem (fcrs n sample).toProtocol
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) κ C hi ()
      rw [hex] at hres
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hres
      subst hres; simp only [hi, ↓reduceIte]; exact hpre
    · have hex := execMachine_handle_inl_of_notMem (fcrs n sample).toProtocol
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) κ C hi () st.inner
      change res ∈ (Machine.closeEval (((execMachine (fcrs n sample).toProtocol
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) κ C).handle
        (.inl (i, ()))).run st.inner)).support at hres
      erw [hex, Machine.closeEval_map, PMF.mem_support_map_iff] at hres
      obtain ⟨r', hr', rfl⟩ := hres
      dsimp only [IdealFunctionality.toProtocol, fcrs, StateT.run] at hr'
      erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr'
      subst hr'; simpa [hi, hpre.1] using updateCrsSeen_inv hpre.2
  · dsimp only [crsBackdoorConsistMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    rw [Machine.mem_support_closeEval_pure.mp hy]
    by_cases hi : i ∈ C
    · erw [execMachine_fcrs_dummy_inr_inl_mem sample κ C hi st.inner.1 st.inner.2,
        PMF.mem_support_pure_iff] at hres
      subst hres; simpa [hi, hpre.1] using updateCrsSeen_inv hpre.2
    · erw [execMachine_fcrs_dummy_inr_inl_notMem sample κ C hi st.inner.1 st.inner.2,
        PMF.mem_support_pure_iff] at hres
      subst hres; simp only [hi, ↓reduceIte]; exact hpre
  · dsimp only [crsBackdoorConsistMonitor, StateT.run] at hy
    erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨res, hres, hy⟩ := hy
    rw [Machine.mem_support_closeEval_pure.mp hy]
    erw [execMachine_fcrs_dummy_inr_inr sample κ C st.inner.1 st.inner.2,
      PMF.mem_support_pure_iff] at hres
    subst hres; simpa [hpre.1] using updateCrsSeen_inv hpre.2

private theorem succProbability_eq_zero_of_mon_inv {n : ℕ} {In Out AdvQ AdvR : Type}
    {M : Machine OracleSpec.empty (execSpec n In Out AdvQ AdvR)}
    (Inv : M.State → Prop) (flag : M.State → Bool)
    (hinit : ∀ s ∈ M.init.eval.support, Inv s)
    (hstep : ∀ q s y, Inv s → y ∈ (Machine.closeEval ((M.handle q).run s)).support → Inv y.2)
    (hflag : ∀ s, Inv s → flag s = false)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool) :
    Game.succProbability (ProbComp.eval do
      let s ← M.init
      let out ← Machine.closeProgram (M.runFrom prog s)
      return flag out.2) = 0 := by
  have hgame : (ProbComp.eval do
      let s ← M.init
      let out ← Machine.closeProgram (M.runFrom prog s)
      return flag out.2) true = 0 := by
    erw [ProbComp.eval_bind, PMF.bind_apply, tsum_eq_zero_iff]
    intro s0
    by_cases hs0 : s0 ∈ M.init.eval.support
    · erw [ProbComp.eval_bind, PMF.bind_apply]
      have hzero : (∑' a, Machine.closeEval (M.runFrom prog s0) a *
          (ProbComp.eval (pure (flag a.2))) true) = 0 := by
        rw [tsum_eq_zero_iff]
        intro out
        by_cases hout : out ∈ (Machine.closeEval (M.runFrom prog s0)).support
        · have hInv := Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
            (fun a b => Inv a → Inv b) (fun _ h => h) (fun hab hbc h => hbc (hab h)) prog
            (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
            s0 hout (fun q s {y} _ hy hs => hstep q s y hs hy) (hinit s0 hs0)
          rw [hflag out.2 hInv, ProbComp.eval_pure]
          simp
        · rw [PMF.mem_support_iff, not_not] at hout
          exact mul_eq_zero_of_left hout _
      erw [hzero]
      exact mul_zero _
    · rw [PMF.mem_support_iff, not_not] at hs0
      exact mul_eq_zero_of_left hs0 _
  rw [Game.succProbability, hgame]
  simp

/-- `fcrs` has `0` consistency-failure probability across all honest-party reads under
`Game.SuccWithin` for every adversary, corruption set, auxiliary input, and resource predicate
`Within`. -/
theorem fcrs_consistency_succWithin {n : ℕ} {CRS AdvQ AdvR : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    {Resource : Type*} (Within : ℕ → Resource → Environment n Unit CRS AdvQ AdvR → Prop) :
    Game.SuccWithin (fun Z κ => crsConsistencyGame (fcrs n sample).toProtocol A C z Z κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have h := succProbability_eq_zero_of_mon_inv
    (M := crsConsistencyMonitor C (execMachine (fcrs n sample).toProtocol A κ C))
    (Inv := fun st => st.inconsistent = false ∧ ∀ c0, st.seen = some c0 → c0 = st.inner.2)
    (flag := fun st => st.inconsistent)
    (fun st hst => by
      dsimp only [crsConsistencyMonitor] at hst
      erw [ProbComp.eval_map, PMF.mem_support_map_iff] at hst
      obtain ⟨s, _, rfl⟩ := hst
      exact ⟨rfl, fun _ hc => by cases hc⟩)
    (fun q st y hpre hy => crsConsistency_step sample A κ C q st hpre hy)
    (fun _ hinv => hinv.1)
    (Z κ (z κ))
  exact le_of_eq h

/-- Against `dummyAdversary`, `fcrs` has `0` disagreement probability across honest-party reads,
corrupt-party reads, and backdoor reads under `Game.SuccWithin` for every `Within`. -/
theorem fcrs_backdoor_consistency_succWithin {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (C : Finset (Fin n)) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) → Prop) :
    Game.SuccWithin
      (fun Z κ => crsBackdoorConsistencyGame (fcrs n sample).toProtocol C z Z κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have h := succProbability_eq_zero_of_mon_inv
    (M := crsBackdoorConsistMonitor C
      (execMachine (fcrs n sample).toProtocol (dummyAdversary n _ _) κ C))
    (Inv := fun st => st.inconsistent = false ∧ ∀ c0, st.seen = some c0 → c0 = st.inner.2)
    (flag := fun st => st.inconsistent)
    (fun st hst => by
      dsimp only [crsBackdoorConsistMonitor] at hst
      erw [ProbComp.eval_map, PMF.mem_support_map_iff] at hst
      obtain ⟨s, _, rfl⟩ := hst
      exact ⟨rfl, fun _ hc => by cases hc⟩)
    (fun q st y hpre hy => crsBackdoorConsist_step sample κ C q st hpre hy)
    (fun _ hinv => hinv.1)
    (Z κ (z κ))
  exact le_of_eq h

/-! ### Exact `1×` TV transfer across CRS samplers -/

/-- The execution experiment against `fcrs` conditioned on a fixed CRS value `crs`. Because
`fcrs.onInput` and `fcrs.onBackdoor` do not consult the sampler, this continuation is independent
of which sampler generated `crs`. -/
@[expose] noncomputable def crsTestFrom {n : ℕ} {CRS AdvQ AdvR : Type}
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) (κ : ℕ) (z : List Bool) (crs : CRS) : Game :=
  ((liftAdversary (A κ C)).init).eval.bind fun u =>
    (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine (fcrs n (fun _ => (pure crs : ProbComp CRS))).toProtocol A κ C).handle
          q).run st))
      (Z κ z) (u, crs)).map Prod.fst

private theorem execMachine_fcrs_handle_eq {n : ℕ} {CRS AdvQ AdvR : Type}
    (sample₁ sample₂ : ℕ → ProbComp CRS)
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × Unit) ⊕ AdvQ)
    (st : (liftAdversary (A κ C)).State × CRS) :
    Machine.closeEval (((execMachine (fcrs n sample₁).toProtocol A κ C).handle q).run st) =
      Machine.closeEval (((execMachine (fcrs n sample₂).toProtocol A κ C).handle q).run st) := by
  rcases q with ⟨i, ⟨⟩⟩ | aq
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem (fcrs n sample₁).toProtocol A κ C hi,
        execMachine_handle_inl_of_mem (fcrs n sample₂).toProtocol A κ C hi]
      rfl
    · erw [execMachine_handle_inl_of_notMem _ _ κ C hi]
      rfl
  · erw [execMachine_handle_inr, Machine.closeEval_map]

/-- Execution against `fcrs n sample` factors as drawing `crs ← (sample κ).eval` and running the
sampler-independent execution `crsTestFrom A C Z κ z crs`. -/
theorem exec_fcrs_eq_bind_sample {n : ℕ} {CRS AdvQ AdvR : Type}
    (sample : ℕ → ProbComp CRS) (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRS AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol A C Z κ z).eval =
      (sample κ).eval.bind (crsTestFrom A C Z κ z) := by
  dsimp only [exec]
  rw [SSP.eval_run_eq_runWith]
  dsimp only [execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol, fcrs,
    crsTestFrom]
  rw [ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  rw [ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind ((liftAdversary (A κ C)).init).eval) (funext fun u => ?_)
  exact congrArg (PMF.map Prod.fst) (congrArg (fun h => ProbOracleComp.runWith h (Z κ z) (u, crs))
    (funext fun q => funext fun st =>
      execMachine_fcrs_handle_eq sample (fun _ => pure crs) A κ C q st))

/-- Exact `1×` total-variation transfer: replacing `sample₁` by `sample₂` changes the execution
distinguishing advantage by at most `ε κ` for every adversary, corruption set, environment, and
auxiliary input. -/
theorem advantage_fcrs_le_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (sample₁ κ).eval (sample₂ κ).eval (ε κ))
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    Game.advantage (exec (fcrs n sample₁).toProtocol A C Z κ z).eval
      (exec (fcrs n sample₂).toProtocol A C Z κ z).eval ≤ ε κ := by
  rw [exec_fcrs_eq_bind_sample sample₁, exec_fcrs_eq_bind_sample sample₂]
  exact Game.advantage_bind_le_of_closeTo (hclose κ) (crsTestFrom A C Z κ z)

/-- Concrete `Game.IndistinguishableWithin` transfer for `fcrs` over arbitrary resource predicates
`Within` with exact `1×` error `fun κ _ => ε κ`. -/
theorem fcrs_indistinguishableWithin_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (sample₁ κ).eval (sample₂ κ).eval (ε κ))
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (z : ℕ → List Bool)
    {Resource : Type*} (Within : ℕ → Resource → Environment n Unit CRS AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fcrs n sample₁).toProtocol A C Z κ (z κ)).eval)
      (fun Z κ => (exec (fcrs n sample₂).toProtocol A C Z κ (z κ)).eval)
      Within (fun κ _ => ε κ) :=
  fun κ _ Z _ => advantage_fcrs_le_of_closeTo hclose A C Z κ (z κ)

/-- Asymptotic `UC.Computational.Close` transfer across `fcrs` samplers within negligible total
variation distance. -/
theorem fcrs_close_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (sample₁ κ).eval (sample₂ κ).eval (ε κ))
    (hneg : Negligible ε)
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) :
    Computational.Close (exec (fcrs n sample₁).toProtocol A C Z)
      (exec (fcrs n sample₂).toProtocol A C Z) := by
  intro draw _
  refine negligible_of_le hneg fun κ => ?_
  dsimp only [Computational.sampled]
  exact Game.advantage_bind_le_nnreal (draw κ).eval
    (fun z => (exec (fcrs n sample₁).toProtocol A C Z κ z).eval)
    (fun z => (exec (fcrs n sample₂).toProtocol A C Z κ z).eval)
    (fun z => advantage_fcrs_le_of_closeTo hclose A C Z κ z)

/-- PPT and reply-bound packaging for `fcrs`: combines `fcrs_isPPT`,
`IdealFunctionality.IsPPT.toProtocol`, `fcrs_repliesFitOn`, and `fcrs_close_of_closeTo`. -/
theorem fcrs_ppt_transfer {n : ℕ} [NeZero n] {CRS : Type}
    {enc : CRS ↪ List Bool} (dec : Decoder enc)
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℕ → ℝ≥0} {B : ℕ → ℕ}
    (hsample₁ : IsPPTOn encUnary enc sample₁) (hsample₂ : IsPPTOn encUnary enc sample₂)
    (hclose : ∀ κ, CloseTo (sample₁ κ).eval (sample₂ κ).eval (ε κ))
    (hneg : Negligible ε)
    (hB : ∀ κ, ∀ crs ∈ (sample₁ κ).eval.support, (enc crs).length ≤ B κ) :
    (fcrs n sample₁).toProtocol.IsPPT (crsPartyPort n dec) (crsBackPort dec) ∧
      (fcrs n sample₂).toProtocol.IsPPT (crsPartyPort n dec) (crsBackPort dec) ∧
      (∀ κ C b {α State : Type} oracle
        (prog : ProbOracleComp
          (protocolSpec n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS)) α)
        {crs : CRS} (_ : crs ∈ (sample₁ κ).eval.support) (s : State),
        RepliesFitOn (corruptRouter C ((fcrs n sample₁).toProtocol κ C))
          WordInterface.empty
          (WordInterface.protocol (crsPartyPort n dec)
            (WordPort.sum (crsPartyPort n dec) (crsBackPort dec)))
          b (B κ + 2) oracle prog crs s) ∧
      (∀ {AdvQ AdvR : Type} (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
        (C : Finset (Fin n)) (Z : Environment n Unit CRS AdvQ AdvR),
        Computational.Close (exec (fcrs n sample₁).toProtocol A C Z)
          (exec (fcrs n sample₂).toProtocol A C Z)) := by
  refine ⟨(fcrs_isPPT dec hsample₁).toProtocol, (fcrs_isPPT dec hsample₂).toProtocol, ?_, ?_⟩
  · intro κ C b α State oracle prog crs hcrs s
    exact fcrs_repliesFitOn dec sample₁ κ C (hB κ) b oracle prog hcrs s
  · intro AdvQ AdvR A C Z
    exact fcrs_close_of_closeTo hclose hneg A C Z

/-! ### `1`-query sharpness lower bounds and refutations -/

/-- `1`-query UC environment reading the CRS via the backdoor and guessing `guess κ`. -/
@[expose] def crsGuessEnv {n : ℕ} {CRS : Type} [DecidableEq CRS] (guess : ℕ → CRS) :
    Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) := fun κ _ => do
  let r ← queryAdv (In := Unit) (Out := CRS) (.inr () : RoutedNetQ n Unit Unit)
  match r with
  | .inr crs => return decide (crs = guess κ)
  | .inl _ => return false

/-- `crsGuessEnv` makes at most `1` oracle query per execution. -/
theorem crsGuessEnv_isQueryBounded {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (guess : ℕ → CRS) (κ : ℕ) (z : List Bool) :
    (crsGuessEnv (n := n) guess κ z).IsQueryBounded 1 := by
  dsimp only [crsGuessEnv, queryAdv]
  have hq : (ProbOracleComp.query (spec := execSpec n Unit CRS (RoutedNetQ n Unit Unit)
      (RoutedNetR CRS CRS))
      (.inr (.inr () : RoutedNetQ n Unit Unit))).IsQueryBounded 1 :=
    OracleComp.IsCostBounded.query _
  have hb : (crsGuessEnv (n := n) guess κ z).IsQueryBounded (1 + 0) :=
    hq.bind fun r => by rcases r with _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  exact hb.mono (by decide)

/-- Against `fcrs n sample`, the `1`-query guessing environment `crsGuessEnv guess` outputs
`decide (crs = guess κ)` on a draw from `sample κ`. -/
theorem exec_fcrs_dummy_crsGuessEnv {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (guess : ℕ → CRS)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol (dummyAdversary n _ _) C (crsGuessEnv guess) κ z).eval =
      (sample κ).eval.map (fun crs => decide (crs = guess κ)) := by
  have hmap : (sample κ).eval.map (fun crs => decide (crs = guess κ)) =
      (sample κ).eval.bind (fun crs => PMF.pure (decide (crs = guess κ))) := rfl
  rw [exec_fcrs_eq_bind_sample, hmap]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  dsimp only [crsTestFrom, dummyAdversary, liftAdversary, Machine.liftRight, Machine.id,
    crsGuessEnv, queryAdv]
  rw [ProbComp.eval_pure, PMF.pure_bind]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    execMachine_fcrs_dummy_inr_inr (fun _ => pure crs) κ C PUnit.unit crs,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Exact `1`-query guessing probability against `fcrs n sample`: `(sample κ).eval (guess κ)`. -/
theorem succProbability_exec_fcrs_crsGuessEnv {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (guess : ℕ → CRS)
    (C : Finset (Fin n)) (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability
      (exec (fcrs n sample).toProtocol (dummyAdversary n _ _) C
        (crsGuessEnv guess) κ (z κ)).eval =
      ((sample κ).eval (guess κ)).toNNReal := by
  rw [exec_fcrs_dummy_crsGuessEnv]
  have hp : ((sample κ).eval.map (fun crs => decide (crs = guess κ))) true =
      (sample κ).eval (guess κ) := by
    rw [PMF.map_apply, tsum_eq_single (guess κ)]
    · simp
    · intro b' hb'; simp [hb']
  exact NNReal.coe_inj.mp (by
    rw [Game.coe_succProbability, hp, ENNReal.coe_toNNReal_eq_toReal])

/-- Explicit `(m κ)⁻¹` guessing probability for `Fin.val <$> ProbComp.unifFin (m κ - 1)` when
`0 < m κ`. -/
theorem succProbability_exec_fcrs_crsGuessEnv_unifFin {n : ℕ}
    (m : ℕ → ℕ) (hm : ∀ κ, 0 < m κ) (guess : (κ : ℕ) → Fin (m κ))
    (C : Finset (Fin n)) (z : ℕ → List Bool) (κ : ℕ) :
    Game.succProbability
      (exec (fcrs n (fun k => Fin.val <$> ProbComp.unifFin (m k - 1))).toProtocol
        (dummyAdversary n _ _) C (crsGuessEnv (n := n) (fun k => (guess k).val))
        κ (z κ)).eval = (m κ : ℝ≥0)⁻¹ := by
  rw [succProbability_exec_fcrs_crsGuessEnv, ProbComp.eval_map, ProbComp.eval_unifFin,
    PMF.map_apply]
  let target : Fin (m κ - 1 + 1) := (guess κ).cast (Nat.sub_add_cancel (hm κ)).symm
  rw [tsum_eq_single target]
  · simp [target, PMF.uniformOfFintype_apply, Nat.sub_add_cancel (hm κ),
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  · intro a ha
    have hne : (guess κ).val ≠ a.val := fun hval => ha (Fin.ext hval.symm)
    simp [hne]

/-- Over any resource predicate `Within` admitting `crsGuessEnv guess`, `fcrs n sample` refutes
`Game.SuccWithin` whenever `ε κ r < ((sample κ).eval (guess κ)).toNNReal`. -/
theorem not_fcrs_guess_succWithin {n : ℕ} {CRS : Type} [DecidableEq CRS]
    (sample : ℕ → ProbComp CRS) (guess : ℕ → CRS)
    (C : Finset (Fin n)) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (crsGuessEnv guess))
    (hε : ε κ r < ((sample κ).eval (guess κ)).toNNReal) :
    ¬ Game.SuccWithin
      (fun Z κ' => (exec (fcrs n sample).toProtocol (dummyAdversary n _ _) C Z κ' (z κ')).eval)
      Within ε := by
  intro hsucc
  have hle := hsucc κ r (crsGuessEnv guess) hZ
  rw [succProbability_exec_fcrs_crsGuessEnv] at hle
  exact (not_lt_of_ge hle) hε

/-- `Game.WithinQueries 1` specialization refuting `1`-query guessing bounds below `(m κ)⁻¹`. -/
theorem not_fcrs_guess_succWithin_unifFin_withinQueries {n : ℕ}
    (m : ℕ → ℕ) (hm : ∀ κ, 0 < m κ) (guess : (κ : ℕ) → Fin (m κ))
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 1 < (m κ : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun Z κ' => (exec (fcrs n (fun k => Fin.val <$> ProbComp.unifFin (m k - 1))).toProtocol
        (dummyAdversary n _ _) C Z κ' (z κ')).eval)
      Game.WithinQueries ε := by
  intro hsucc
  let g : ℕ → ℕ := fun k => (guess k).val
  have hle := hsucc κ 1 (crsGuessEnv g) (crsGuessEnv_isQueryBounded g κ [])
  rw [succProbability_exec_fcrs_crsGuessEnv_unifFin m hm guess C z κ] at hle
  exact (not_lt_of_ge hle) hε

/-- `1`-query UC environment querying the CRS backdoor and applying a Boolean distinguisher
predicate `pred κ`. -/
@[expose] def crsDistinguishEnv {n : ℕ} {CRS : Type} (pred : ℕ → CRS → Bool) :
    Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) := fun κ _ => do
  let r ← queryAdv (In := Unit) (Out := CRS) (.inr () : RoutedNetQ n Unit Unit)
  match r with
  | .inr crs => return pred κ crs
  | .inl _ => return false

/-- `crsDistinguishEnv` makes at most `1` oracle query per execution. -/
theorem crsDistinguishEnv_isQueryBounded {n : ℕ} {CRS : Type}
    (pred : ℕ → CRS → Bool) (κ : ℕ) (z : List Bool) :
    (crsDistinguishEnv (n := n) pred κ z).IsQueryBounded 1 := by
  dsimp only [crsDistinguishEnv, queryAdv]
  have hq : (ProbOracleComp.query (spec := execSpec n Unit CRS (RoutedNetQ n Unit Unit)
      (RoutedNetR CRS CRS))
      (.inr (.inr () : RoutedNetQ n Unit Unit))).IsQueryBounded 1 :=
    OracleComp.IsCostBounded.query _
  have hb : (crsDistinguishEnv (n := n) pred κ z).IsQueryBounded (1 + 0) :=
    hq.bind fun r => by rcases r with _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0
  exact hb.mono (by decide)

/-- Executing `crsDistinguishEnv pred` against `fcrs n sample` reduces exactly to mapping `pred κ`
over `(sample κ).eval`. -/
theorem exec_fcrs_dummy_crsDistinguishEnv {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (pred : ℕ → CRS → Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol (dummyAdversary n _ _) C (crsDistinguishEnv pred) κ z).eval =
      (sample κ).eval.map (pred κ) := by
  have hmap : (sample κ).eval.map (pred κ) =
      (sample κ).eval.bind (fun crs => PMF.pure (pred κ crs)) := rfl
  rw [exec_fcrs_eq_bind_sample, hmap]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  dsimp only [crsTestFrom, dummyAdversary, liftAdversary, Machine.liftRight, Machine.id,
    crsDistinguishEnv, queryAdv]
  rw [ProbComp.eval_pure, PMF.pure_bind]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    execMachine_fcrs_dummy_inr_inr (fun _ => pure crs) κ C PUnit.unit crs,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Exact `1`-query advantage attained by `crsDistinguishEnv pred` between `sample₁` and
`sample₂`. -/
theorem advantage_exec_fcrs_crsDistinguishEnv {n : ℕ} {CRS : Type}
    (sample₁ sample₂ : ℕ → ProbComp CRS) (pred : ℕ → CRS → Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (fcrs n sample₁).toProtocol (dummyAdversary n _ _) C
        (crsDistinguishEnv pred) κ z).eval
      (exec (fcrs n sample₂).toProtocol (dummyAdversary n _ _) C
        (crsDistinguishEnv pred) κ z).eval =
      Game.advantage ((sample₁ κ).eval.map (pred κ)) ((sample₂ κ).eval.map (pred κ)) := by
  rw [exec_fcrs_dummy_crsDistinguishEnv, exec_fcrs_dummy_crsDistinguishEnv]

/-- Over any resource predicate `Within` admitting `crsDistinguishEnv pred`, `fcrs n sample₁` and
`fcrs n sample₂` cannot be `Game.IndistinguishableWithin` with error `<` the predicate gap. -/
theorem not_fcrs_indistinguishableWithin_of_pred_gap {n : ℕ} {CRS : Type}
    (sample₁ sample₂ : ℕ → ProbComp CRS) (pred : ℕ → CRS → Bool)
    (C : Finset (Fin n)) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hZ : Within κ r (crsDistinguishEnv pred))
    (hε : ε κ r <
      Game.advantage ((sample₁ κ).eval.map (pred κ)) ((sample₂ κ).eval.map (pred κ))) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fcrs n sample₁).toProtocol (dummyAdversary n _ _) C Z κ' (z κ')).eval)
      (fun Z κ' => (exec (fcrs n sample₂).toProtocol (dummyAdversary n _ _) C Z κ' (z κ')).eval)
      Within ε := by
  intro hind
  have hle := hind κ r (crsDistinguishEnv pred) hZ
  rw [advantage_exec_fcrs_crsDistinguishEnv] at hle
  exact (not_lt_of_ge hle) hε

/-- Explicit `Game.WithinQueries 1` sharpness refutation: uniform `Bool` CRS vs deterministic
`true` CRS has exact TV gap `2⁻¹`, matching the `1×` upper bound `advantage_fcrs_le_of_closeTo`. -/
theorem not_fcrs_indistinguishableWithin_bool_withinQueries {n : ℕ}
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 1 < (2⁻¹ : ℝ≥0)) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => (exec (fcrs n (fun _ => ProbComp.uniform Bool)).toProtocol
        (dummyAdversary n _ _) C Z κ' (z κ')).eval)
      (fun Z κ' => (exec (fcrs n (fun _ => (pure true : ProbComp Bool))).toProtocol
        (dummyAdversary n _ _) C Z κ' (z κ')).eval)
      Game.WithinQueries ε := by
  let pred : ℕ → Bool → Bool := fun _ b => b
  have hgap : Game.advantage ((ProbComp.uniform Bool).eval.map (pred κ))
      ((pure true : ProbComp Bool).eval.map (pred κ)) = (2⁻¹ : ℝ≥0) := by
    have h1 : ((ProbComp.uniform Bool).eval.map (pred κ)) = PMF.uniformOfFintype Bool := by
      change PMF.map id (ProbComp.uniform Bool).eval = _
      rw [PMF.map_id, ProbComp.eval_uniform]
    have h2 : ((pure true : ProbComp Bool).eval.map (pred κ)) = PMF.pure true := by
      simp [pred]
    rw [h1, h2, Game.advantage_pure_true]
    exact NNReal.coe_inj.mp (by
      simp [Game.coe_failProbability, PMF.uniformOfFintype_apply])
  exact not_fcrs_indistinguishableWithin_of_pred_gap
    (fun _ => ProbComp.uniform Bool) (fun _ => pure true) pred C z Game.WithinQueries κ 1
    (crsDistinguishEnv_isQueryBounded pred κ []) (hgap ▸ hε)

end Cslib.Crypto.Protocols.UC
