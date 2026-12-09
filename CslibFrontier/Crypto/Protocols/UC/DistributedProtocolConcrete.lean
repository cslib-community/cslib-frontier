/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.DistributedConcrete
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Concrete call budgets and adaptive closeness for `DistributedProtocol`

Scope relative to `CslibFrontier.Crypto.Protocols.UC.DistributedConcrete`: that module treats
uniform static-corruption closeness for `DistributedProtocol.toProtocol` under polynomial call
bounds (one `εP` for every party). This module adds per-party (heterogeneous) budgets and closeness
and the snapshot-adaptive layer `DistributedProtocol.toAdaptive` (#11047, #8377):

1. **Tight per-party call budgets:** `distMachineBound` separates per-party initialization
   (`∑ i, bInitP i + bInitN`) from per-activation costs (`max bIn bNet`), and
   `adaptiveRouter_isBounded` shows that `adaptiveRouter` adds no call overhead to any
   `AdaptiveProtocol`.
2. **Heterogeneous static closeness & `{Resource : Type*}`-general transfers:**
   `closeTo_toMachine_init_sum` replaces uniform `n * εP` by the exact per-party sum
   `∑ i : Fin n, εP i`; `indistinguishableWithin_toProtocol_dummy` lifts this to arbitrary
   `{Resource : Type*}` and `Within` counting external queries only
   (`ProbOracleComp.IsQueryBounded`), and `indistinguishableWithin_toProtocol_of_adversary`
   transfers directly to any call-bounded adversary `A` as its own simulator.
3. **Snapshot-adaptive (`DistributedProtocol.toAdaptive`) closeness & emulation:**
   `mapViewSim` is a stateless `1`-call adaptive simulator translating `CorruptionReport` views
   along `fP : View₁ → View₂`. When `fP` commutes with `onCorrupt`, `closeTo_adaptiveRouter_init`
   and the one-step `closeTo_closeEval_adaptiveRouter_handle` give
   `closeTo_eval_adaptiveExec_mapViewSim`, `indistinguishableWithin_toAdaptive_mapViewSim`, and
   `adaptiveEmulatesDummyWithin_toAdaptive` for both `.static` and `.adaptive` corruption modes and
   both `.erasing` and `.nonErasing` memory, without requiring identical `PartyState` or
   `NetState` types.

Concrete sharpness witnesses for these bounds are checked in the test module
`CslibFrontierTests.Crypto.ConcreteUcDistributedProtocol`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DistributedProtocol.distMachineBound`: tight per-party call budget
  `max ((∑ i, bInitP i) + bInitN) (max bIn bNet)`.
* `Cslib.Crypto.Protocols.UC.DistributedState.mapRouter`,
  `Cslib.Crypto.Protocols.UC.mapCorruptionReport`,
  `Cslib.Crypto.Protocols.UC.mapAdaptiveNetR`, `Cslib.Crypto.Protocols.UC.mapAdaptiveResp`,
  `Cslib.Crypto.Protocols.UC.mapViewSim`: router-state and response relabelings and the stateless
  `1`-call view-translating adaptive simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.DistributedProtocol.toMachine_isBounded_tight`,
  `Cslib.Crypto.Protocols.UC.adaptiveRouter_isBounded`,
  `Cslib.Crypto.Protocols.UC.mapViewSim_isBounded`: tight per-party call budgets.
* `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_toMachine_init_sum`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_eval_corruptRouter_run_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.indistinguishableWithin_toProtocol_dummy`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.indistinguishableWithin_toProtocol_of_adversary`:
  heterogeneous static closeness and `{Resource : Type*}`-general transfers.
* `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_adaptiveRouter_init`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_closeEval_adaptiveRouter_handle`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.closeTo_eval_adaptiveExec_mapViewSim`
  (external-query-bounded adaptive closeness),
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.indistinguishableWithin_toAdaptive_mapViewSim`,
  `Cslib.Crypto.Protocols.UC.DistributedProtocol.adaptiveEmulatesDummyWithin_toAdaptive`,
  `Cslib.Crypto.Protocols.UC.adaptiveExec_mapViewSim_id`: snapshot-adaptive closeness,
  `{Resource : Type*}`-general transfers, and concrete `AdaptiveEmulatesDummyWithin`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Tight per-party call budgets -/

private theorem isCostBounded_pi_sum {ι : Type} {spec : ι → Type} {cost : ι → ℕ} {m : ℕ}
    {β : Fin m → Type} {programs : (i : Fin m) → OracleComp spec (β i)} {c : Fin m → ℕ}
    (h : ∀ i, OracleComp.IsCostBounded cost (programs i) (c i)) :
    OracleComp.IsCostBounded cost (OracleComp.pi programs) (∑ i : Fin m, c i) := by
  induction m with
  | zero => exact .pure _ _
  | succ m ih =>
    rw [OracleComp.pi_succ, Fin.sum_univ_succ]
    exact (h 0).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ih fun i => h i.succ)

namespace DistributedProtocol

variable {n : ℕ} {In Out NetQ NetR : Type}

/-- Tight componentwise call budget for a `DistributedProtocol`: takes the maximum of total
initialization cost `(∑ i, bInitP i) + bInitN` and per-activation cost `max bIn bNet`. -/
@[expose] def distMachineBound (bInitP : Fin n → ℕ) (bInitN bIn bNet : ℕ) : ℕ :=
  max ((∑ i : Fin n, bInitP i) + bInitN) (max bIn bNet)

/-- Tight per-party call budget for `P.toMachine κ`: separates initialization cost
`(∑ i, bInitP i) + bInitN` from per-activation costs `max bIn bNet`. -/
theorem toMachine_isBounded_tight (P : DistributedProtocol n In Out NetQ NetR)
    {κ bInitN bIn bNet : ℕ} {bInitP : Fin n → ℕ}
    (hInitP : ∀ i, (P.initParty κ i).IsQueryBounded (bInitP i))
    (hInitN : (P.initNet κ).IsQueryBounded bInitN)
    (hIn : ∀ i x ps ns, ((P.onInput κ i x).run (ps, ns)).IsQueryBounded bIn)
    (hNet : ∀ q ns, ((P.onNet κ q).run ns).IsQueryBounded bNet) :
    (P.toMachine κ).IsBounded (distMachineBound bInitP bInitN bIn bNet) := by
  refine ⟨?_, fun q s => ?_⟩
  · refine ((isCostBounded_pi_sum hInitP).bind fun _ =>
      hInitN.bind fun _ => .pure _ 0).mono ?_
    dsimp only [distMachineBound]
    omega
  · rcases q with ⟨i, x⟩ | q
    · refine ((Machine.isQueryBounded_sample (hIn i x (s.parties i) s.net)).bind fun _ =>
        .pure _ 0).mono ?_
      dsimp only [distMachineBound]
      omega
    · refine ((Machine.isQueryBounded_sample (hNet q s.net)).bind fun _ =>
        .pure _ 0).mono ?_
      dsimp only [distMachineBound]
      omega

end DistributedProtocol

/-- Wrapping any `AdaptiveProtocol` in `adaptiveRouter` adds zero call overhead: initial
corruptions, snapshot recording, `.status`, and `.corrupt` are pure operations. -/
theorem adaptiveRouter_isBounded {n : ℕ} {In Out NetQ NetR View : Type} (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n)) {b : ℕ}
    (hM : (P.machine κ).IsBounded b) : (adaptiveRouter mode P κ C₀).IsBounded b := by
  refine ⟨(hM.1.bind fun _ => .pure _ 0).mono (by simp), fun q s => ?_⟩
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · dsimp only [adaptiveRouter, StateT.run]
    split_ifs
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · exact ((hM.2 (.inl (i, x)) s.inner).bind fun _ => .pure _ 0).mono (by simp)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · dsimp only [adaptiveRouter, StateT.run]
    split_ifs
    · exact ((hM.2 (.inl (i, x)) s.inner).bind fun _ => .pure _ 0).mono (by simp)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · cases mode <;> dsimp only [adaptiveRouter, StateT.run]
    · split_ifs <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · dsimp only [adaptiveRouter, StateT.run]
    exact ((hM.2 (.inr nq) s.inner).bind fun _ => .pure _ 0).mono (by simp)

/-! ### 2. Heterogeneous static closeness and `{Resource : Type*}`-general transfers -/

-- Compatibility shim for this base: `CloseTo.piFin_sum` lands later on the main branch.
private theorem closeTo_piFin_sum {α : Type} :
    ∀ {k : ℕ} {p q : Fin k → PMF α} {δ : Fin k → ℝ≥0∞},
      (∀ j, CloseTo (p j) (q j) (δ j)) → CloseTo (PMF.piFin p) (PMF.piFin q) (∑ j : Fin k, δ j)
  | 0, _, _, _, _ => by
      simpa only [PMF.piFin, Finset.univ_eq_empty, Finset.sum_empty] using CloseTo.refl _
  | _ + 1, p, q, δ, h => by
      rw [PMF.piFin, PMF.piFin, Fin.sum_univ_succ]
      exact (h 0).bind fun a _ =>
        (closeTo_piFin_sum fun j => h j.succ).map (Fin.cons (α := fun _ => α) a)

namespace DistributedProtocol

variable {n : ℕ} {In Out NetQ NetR : Type}

/-- **Heterogeneous close initial states:** if party `i`'s initial state is `εP i`-close and the
initial network state is `εN`-close along `fP` and `fN`, then the compiled machines' initial states
are `(∑ i, εP i) + εN`-close (strictly sharper than `n * sup εP + εN`). -/
theorem closeTo_toMachine_init_sum (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (κ : ℕ) {εP : Fin n → ℝ≥0∞} {εN : ℝ≥0∞}
    (hP : ∀ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP i))
    (hN : CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval εN) :
    CloseTo ((P₁.toMachine κ).init.eval.map (DistributedState.map fP fN))
      (P₂.toMachine κ).init.eval ((∑ i : Fin n, εP i) + εN) := by
  dsimp only [toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_eq_piFin,
    PMF.map_bind, PMF.pure_map]
  have hpi : CloseTo ((PMF.piFin fun i => (P₁.initParty κ i).eval).map fun v j => fP (v j))
      (PMF.piFin fun i => (P₂.initParty κ i).eval) (∑ i : Fin n, εP i) :=
    (PMF.piFin_map (fun i => (P₁.initParty κ i).eval) (fun _ => fP)).symm ▸ closeTo_piFin_sum hP
  have h := hpi.bind
    (f := fun ps => ((P₁.initNet κ).eval.map fN).bind fun ns =>
      PMF.pure (DistributedState.mk ps ns))
    (g := fun ps => (P₂.initNet κ).eval.bind fun ns => PMF.pure (DistributedState.mk ps ns))
    fun _ _ => hN.bind_left _
  simpa only [PMF.bind_map, Function.comp_def, DistributedState.map] using h

/-- External-query-bounded statistical closeness for static `corruptRouter` runs of two
`DistributedProtocol`s with heterogeneous party initialization errors `εP i`. Private coins drawn
by `prog` are not charged. -/
theorem closeTo_eval_corruptRouter_run_of_isQueryBounded
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (C : Finset (Fin n)) (κ : ℕ) {εP : Fin n → ℝ≥0∞} {εN ε : ℝ≥0∞}
    (hP : ∀ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP i))
    (hN : CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval εN)
    (hIn : ∀ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval ε)
    (hNet : ∀ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval ε)
    {α : Type} {prog : ProbOracleComp
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) α}
    {N : ℕ} (hN_prog : prog.IsQueryBounded N) :
    CloseTo ((corruptRouter C (P₁.toMachine κ)).run prog).eval
      ((corruptRouter C (P₂.toMachine κ)).run prog).eval
      (((∑ i : Fin n, εP i) + εN) + N * ε) :=
  Machine.closeTo_eval_run_of_isQueryBounded
    (corruptRouter C (P₁.toMachine κ)) (corruptRouter C (P₂.toMachine κ))
    (DistributedState.map fP fN)
    (closeTo_toMachine_init_sum P₁ P₂ fP fN κ hP hN)
    (closeTo_closeEval_corruptRouter_handle C (P₁.toMachine κ) (P₂.toMachine κ)
      (DistributedState.map fP fN)
      (closeTo_closeEval_toMachine_handle P₁ P₂ fP fN κ hIn hNet))
    hN_prog

/-- **`{Resource : Type*}`-general static dummy transfer (external-query count):** for any
resource type `Resource`, admissibility predicate `Within`, and external-query schedule
`qZ : ℕ → Resource → ℕ` (private coins free), `P₁.toProtocol` and `P₂.toProtocol` are
`((∑ i, εP κ i) + εN κ + qZ κ r * ε κ)`-indistinguishable against `dummyAdversary`. -/
theorem indistinguishableWithin_toProtocol_dummy {Resource : Type*}
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    {Within : ℕ → Resource →
      UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) → Prop}
    {qZ : ℕ → Resource → ℕ}
    (hWithin : ∀ κ r test, Within κ r test → (test.env κ test.aux).IsQueryBounded (qZ κ r))
    {εP : ℕ → Fin n → ℝ≥0} {εN ε : ℕ → ℝ≥0}
    (hP : ∀ κ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP κ i))
    (hN : ∀ κ, CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval (εN κ))
    (hIn : ∀ κ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval (ε κ))
    (hNet : ∀ κ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval (ε κ)) :
    Game.IndistinguishableWithin (ucDummyGame P₁.toProtocol) (ucDummyGame P₂.toProtocol) Within
      (fun κ r => (∑ i : Fin n, εP κ i) + εN κ + qZ κ r * ε κ) := fun κ r test hW => by
  have hcl := closeTo_eval_corruptRouter_run_of_isQueryBounded P₁ P₂ fP fN test.corrupted κ
    (hP κ) (hN κ) (hIn κ) (hNet κ) (hWithin κ r test hW)
  refine Game.closeTo_iff_advantage_le.mp ?_
  dsimp only [ucDummyGame, ucGame]
  rw [exec_dummyAdversary, exec_dummyAdversary, toProtocol]
  push_cast
  exact hcl

/-- **`{Resource : Type*}`-general static transfer for any call-bounded adversary `A`:** `A` acts
as its own simulator between `P₁.toProtocol` and `P₂.toProtocol`, with absorbed query bound
`ucAbsorbBound (qZ κ r) (qA κ)`. -/
theorem indistinguishableWithin_toProtocol_of_adversary {Resource : Type*} {AdvQ AdvR : Type}
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {qA : ℕ → ℕ} {qZ : ℕ → Resource → ℕ}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hWithin : ∀ κ r test, Within κ r test →
      OracleComp.IsQueryBounded (test.env κ test.aux) (qZ κ r))
    {εP : ℕ → Fin n → ℝ≥0} {εN ε : ℕ → ℝ≥0}
    (hP : ∀ κ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP κ i))
    (hN : ∀ κ, CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval (εN κ))
    (hIn : ∀ κ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval (ε κ))
    (hNet : ∀ κ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval (ε κ)) :
    Game.IndistinguishableWithin (ucGame P₁.toProtocol A) (ucGame P₂.toProtocol A) Within
      (fun κ r => (∑ i : Fin n, εP κ i) + εN κ + ucAbsorbBound (qZ κ r) (qA κ) * ε κ) :=
  fun κ r test hW => by
    have habs : OracleComp.IsQueryBounded
        (absorbAdversary test.corrupted A test.env κ test.aux)
        (ucAbsorbBound (qZ κ r) (qA κ)) :=
      Machine.isQueryBounded_link
        (Machine.isBounded_liftRight (partySpec n In Out) (hA κ test.corrupted))
        (hWithin κ r test hW)
    have hq : (absorbAdversary test.corrupted A test.env κ test.aux).IsQueryBounded
        (ucAbsorbBound (qZ κ r) (qA κ)) :=
      habs.of_le fun q => by cases q <;> simp
    have hcl := closeTo_eval_corruptRouter_run_of_isQueryBounded P₁ P₂ fP fN test.corrupted κ
      (hP κ) (hN κ) (hIn κ) (hNet κ) hq
    refine Game.closeTo_iff_advantage_le.mp ?_
    dsimp only [ucGame]
    rw [exec_eq_exec_dummy P₁.toProtocol, exec_eq_exec_dummy P₂.toProtocol,
      exec_dummyAdversary, exec_dummyAdversary, toProtocol]
    push_cast
    exact hcl

end DistributedProtocol

/-! ### 3. Snapshot-adaptive (`DistributedProtocol.toAdaptive`) closeness and emulation -/

/-- Lift party/network state maps `(fP, fN)` to an `AdaptiveRouterState` of a
`DistributedProtocol`, mapping every snapshot trace entry via `fP`. -/
@[expose] def DistributedState.mapRouter {n : ℕ} {A A' B B' : Type}
    (fP : A → A') (fN : B → B')
    (s : AdaptiveRouterState (DistributedState n A B) A n) :
    AdaptiveRouterState (DistributedState n A' B') A' n where
  inner := DistributedState.map fP fN s.inner
  corrupted := s.corrupted
  trace := fun i => (s.trace i).map fP

/-- Map a `CorruptionReport` along a view translation `f : View₁ → View₂`. -/
@[expose] def mapCorruptionReport {View₁ View₂ : Type} (f : View₁ → View₂)
    (r : CorruptionReport View₁) : CorruptionReport View₂ where
  current := f r.current
  history := r.history.map (List.map f)

/-- Map an `AdaptiveNetR` reply along a view translation `f : View₁ → View₂`. -/
@[expose] def mapAdaptiveNetR {Out NetR View₁ View₂ : Type} (f : View₁ → View₂) :
    AdaptiveNetR Out NetR View₁ → AdaptiveNetR Out NetR View₂
  | .party o => .party o
  | .corrupt r => .corrupt (r.map (mapCorruptionReport f))
  | .net r => .net r

/-- Response relabeling of `adaptiveRouter` ports when reported views are mapped along `f`:
party responses are unchanged and network responses use `mapAdaptiveNetR f`. -/
@[expose] def mapAdaptiveResp {n : ℕ} {In Out NetQ NetR View₁ View₂ : Type} (f : View₁ → View₂) :
    (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ) →
      adaptiveProtocolSpec n In Out NetQ NetR View₁ q →
        adaptiveProtocolSpec n In Out NetQ NetR View₂ q
  | .inl _ => id
  | .inr _ => mapAdaptiveNetR f

/-- Stateless `1`-call adaptive simulator translating `CorruptionReport` views from `View₁` to
`View₂` via `f`, forwarding all party, corruption, and network queries verbatim. -/
@[expose] def mapViewSim {n : ℕ} {In Out NetQ NetR View₁ View₂ : Type}
    (f : View₁ → View₂) (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveAdversary n In Out NetQ NetR View₁
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View₂) where
  initial := C₀
  machine _ :=
    { State := Unit
      init := pure ()
      handle q := StateT.lift (mapAdaptiveNetR f <$>
        ProbOracleComp.query (spec := netSpec (AdaptiveNetQ n In NetQ)
          (AdaptiveNetR Out NetR View₁)) q) }

/-- `mapViewSim f C₀` makes at most `1` call per activation. -/
theorem mapViewSim_isBounded {n : ℕ} {In Out NetQ NetR View₁ View₂ : Type}
    (f : View₁ → View₂) (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) :
    ((mapViewSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) f C₀).machine κ).IsBounded
      1 := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun q s => ?_⟩
  change OracleComp.IsQueryBounded ((StateT.lift (σ := Unit)
    (mapAdaptiveNetR f <$> ProbOracleComp.query
      (spec := netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View₁)) q)).run s) 1
  dsimp only [StateT.lift, StateT.run]
  rw [bind_pure_comp, Functor.map_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem mapAdaptiveNetR_id {Out NetR View : Type} :
    mapAdaptiveNetR (Out := Out) (NetR := NetR) (id : View → View) = id := by
  funext r
  cases r with
  | party o => rfl
  | corrupt o =>
    cases o with
    | none => rfl
    | some rep =>
      dsimp only [mapAdaptiveNetR, mapCorruptionReport, Option.map, id_eq]
      cases rep with
      | mk cur hist =>
        cases hist <;> simp
  | net r => rfl

/-- When the view map is `id`, `mapViewSim id C₀` induces the exact same `adaptiveExec`
computation as `adaptiveDummyAdversary C₀`. -/
theorem adaptiveExec_mapViewSim_id {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View)
    (C₀ : ℕ → Finset (Fin n))
    (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
    (κ : ℕ) (z : List Bool) :
    adaptiveExec mode P (mapViewSim id C₀) Z κ z =
      adaptiveExec mode P (adaptiveDummyAdversary C₀ NetQ NetR) Z κ z := by
  have hmach : (mapViewSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (id : View → View) C₀).machine κ =
      (adaptiveDummyAdversary C₀ NetQ NetR).machine κ := by
    dsimp only [mapViewSim, adaptiveDummyAdversary, Machine.id]
    congr 1
    funext q
    rw [mapAdaptiveNetR_id, id_map]
  simp only [adaptiveExec, adaptiveExecMachine, hmach]
  rfl

namespace DistributedProtocol

variable {n : ℕ} {In Out NetQ NetR : Type}

private theorem applyInitialCorruptions_map
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mem : PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    (hCorrupt : ∀ i ps, fP (P₁.onCorrupt κ i ps) = P₂.onCorrupt κ i (fP ps))
    (s : DistributedState n P₁.PartyState P₁.NetState) :
    DistributedState.map fP fN ((P₁.toAdaptive mem).applyInitialCorruptions κ C₀ s) =
      (P₂.toAdaptive mem).applyInitialCorruptions κ C₀ (DistributedState.map fP fN s) := by
  have hstep : ∀ (acc : DistributedState n P₁.PartyState P₁.NetState) (i : Fin n),
      DistributedState.map fP fN
          (if i ∈ C₀ then (P₁.toAdaptive mem).onCorrupt κ i acc else acc) =
        if i ∈ C₀ then (P₂.toAdaptive mem).onCorrupt κ i (DistributedState.map fP fN acc)
        else DistributedState.map fP fN acc := by
    intro acc i
    by_cases hi : i ∈ C₀
    · simp only [hi, ↓reduceIte, toAdaptive]
      apply DistributedState.ext
      · funext j
        by_cases hji : j = i
        · subst hji; simp [DistributedState.map, hCorrupt]
        · simp [DistributedState.map, hji]
      · rfl
    · simp only [hi, ↓reduceIte]
  exact (List.foldl_hom (DistributedState.map fP fN) (fun acc i => (hstep acc i).symm)).symm

/-- **Adaptive router initial-state closeness:** when `fP` commutes with `onCorrupt`, heterogeneous
per-party initialization closeness `(∑ i, εP i) + εN` lifts through `applyInitialCorruptions` and
initial snapshot trace creation into `adaptiveRouter`. -/
theorem closeTo_adaptiveRouter_init (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    {εP : Fin n → ℝ≥0∞} {εN : ℝ≥0∞}
    (hCorrupt : ∀ i ps, fP (P₁.onCorrupt κ i ps) = P₂.onCorrupt κ i (fP ps))
    (hP : ∀ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP i))
    (hN : CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval εN) :
    CloseTo
      ((adaptiveRouter mode (P₁.toAdaptive mem) κ C₀).init.eval.map
        (DistributedState.mapRouter fP fN))
      (adaptiveRouter mode (P₂.toAdaptive mem) κ C₀).init.eval
      ((∑ i : Fin n, εP i) + εN) := by
  let mkInit (P : DistributedProtocol n In Out NetQ NetR)
      (s₀ : DistributedState n P.PartyState P.NetState) :
      AdaptiveRouterState (DistributedState n P.PartyState P.NetState) P.PartyState n :=
    let s₁ := (P.toAdaptive mem).applyInitialCorruptions κ C₀ s₀
    { inner := s₁, corrupted := C₀, trace := fun i => [s₁.parties i] }
  have hmk (P : DistributedProtocol n In Out NetQ NetR) :
      (adaptiveRouter mode (P.toAdaptive mem) κ C₀).init.eval =
        (P.toMachine κ).init.eval.map (mkInit P) := by
    dsimp only [adaptiveRouter, toAdaptive, mkInit]
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  have hcomm :
      DistributedState.mapRouter fP fN ∘ mkInit P₁ = mkInit P₂ ∘ DistributedState.map fP fN := by
    funext s₀
    dsimp only [Function.comp_def, mkInit, DistributedState.mapRouter]
    have ha := applyInitialCorruptions_map P₁ P₂ fP fN mem κ C₀ hCorrupt s₀
    congr 1
    funext i
    rw [← ha]
    rfl
  change CloseTo ((adaptiveRouter mode (P₁.toAdaptive mem) κ C₀).init.eval.map
      (DistributedState.mapRouter fP fN))
    (adaptiveRouter mode (P₂.toAdaptive mem) κ C₀).init.eval _
  erw [hmk P₁, hmk P₂, PMF.map_comp, hcomm, ← PMF.map_comp]
  exact (closeTo_toMachine_init_sum P₁ P₂ fP fN κ hP hN).map (mkInit P₂)

private theorem mapRouter_recordSnapshot
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mem : PartyMemory) (κ : ℕ)
    (s' : DistributedState n P₁.PartyState P₁.NetState)
    (corrupted : Finset (Fin n)) (trace : Fin n → List P₁.PartyState) :
    DistributedState.mapRouter fP fN
        ((P₁.toAdaptive mem).recordSnapshot κ s' corrupted trace) =
      (P₂.toAdaptive mem).recordSnapshot κ (DistributedState.map fP fN s') corrupted
        (fun i => (trace i).map fP) := by
  dsimp only [DistributedState.mapRouter, AdaptiveProtocol.recordSnapshot, toAdaptive,
    DistributedState.map]
  congr 1
  funext i
  simp

private theorem closeEval_adaptiveExec_mapViewSim_inl
    (P : DistributedProtocol n In Out NetQ NetR) {View₂ : Type}
    (fP : P.PartyState → View₂)
    (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (C₀ : ℕ → Finset (Fin n))
    (p : AdaptivePartyQ n In) (u : Unit)
    (s : (adaptiveRouter mode (P.toAdaptive mem) κ (C₀ κ)).State) :
    (Machine.closeEval (((adaptiveExecMachine mode (P.toAdaptive mem)
        (mapViewSim fP C₀) κ).handle (.inl p)).run (u, s))).map
          (Prod.map id Prod.snd) =
      Machine.closeEval
        (((adaptiveRouter mode (P.toAdaptive mem) κ (C₀ κ)).handle (.inl p)).run s) := by
  change (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (adaptiveRouter mode (P.toAdaptive mem) κ (C₀ κ)).runFrom
      ((fun a => (a, u)) <$> ProbOracleComp.query
        (spec := adaptiveProtocolSpec n In Out NetQ NetR P.PartyState) (.inl p)) s)).map
      (Prod.map id Prod.snd) = _
  rw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map, Machine.closeEval_map,
    PMF.map_comp]
  exact PMF.map_id _

private theorem closeEval_adaptiveExec_mapViewSim_inr
    (P : DistributedProtocol n In Out NetQ NetR) {View₂ : Type}
    (fP : P.PartyState → View₂)
    (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (C₀ : ℕ → Finset (Fin n))
    (nq : AdaptiveNetQ n In NetQ) (u : Unit)
    (s : (adaptiveRouter mode (P.toAdaptive mem) κ (C₀ κ)).State) :
    (Machine.closeEval (((adaptiveExecMachine mode (P.toAdaptive mem)
        (mapViewSim fP C₀) κ).handle (.inr nq)).run (u, s))).map
          (Prod.map id Prod.snd) =
      (Machine.closeEval (((adaptiveRouter mode (P.toAdaptive mem) κ (C₀ κ)).handle
        (.inr nq)).run s)).map (Prod.map (mapAdaptiveNetR fP) id) := by
  change (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (adaptiveRouter mode (P.toAdaptive mem) κ (C₀ κ)).runFrom
      (Machine.liftRightProgram (adaptivePartySpec n In Out)
        ((StateT.lift (σ := Unit) (mapAdaptiveNetR fP <$>
          ProbOracleComp.query (spec := netSpec (AdaptiveNetQ n In NetQ)
            (AdaptiveNetR Out NetR P.PartyState)) nq)).run u)) s)).map
      (Prod.map id Prod.snd) = _
  dsimp only [StateT.lift, StateT.run, Machine.liftRightProgram]
  rw [bind_pure_comp, Functor.map_map, OracleComp.interpret_map]
  erw [OracleComp.interpret_query]
  rw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map, Machine.closeEval_map,
    PMF.map_comp]
  rfl

private theorem closeTo_adaptiveRouter_step_snap
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mem : PartyMemory) (κ : ℕ) {ε : ℝ≥0∞}
    (hIn : ∀ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval ε)
    (hNet : ∀ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval ε)
    (s : AdaptiveRouterState (DistributedState n P₁.PartyState P₁.NetState) P₁.PartyState n)
    (qM : (Fin n × In) ⊕ NetQ)
    {β₁ β₂ : Type} (g₁ : protocolSpec n In Out NetQ NetR qM → β₁)
    (g₂ : protocolSpec n In Out NetQ NetR qM → β₂) (hMap : β₁ → β₂)
    (hg : ∀ a, hMap (g₁ a) = g₂ a) :
    CloseTo
      ((Machine.closeEval ((((P₁.toMachine κ).handle qM).run s.inner) >>= fun r =>
        pure (g₁ r.1, (P₁.toAdaptive mem).recordSnapshot κ r.2 s.corrupted s.trace))).map
          (Prod.map hMap (DistributedState.mapRouter fP fN)))
      (Machine.closeEval ((((P₂.toMachine κ).handle qM).run
        (DistributedState.map fP fN s.inner)) >>= fun r =>
          pure (g₂ r.1, (P₂.toAdaptive mem).recordSnapshot κ r.2 s.corrupted
            (fun j => (s.trace j).map fP)))) ε := by
  rw [Machine.closeEval_bind, Machine.closeEval_bind]
  simp only [Machine.closeEval_pure]
  have hbp (α β : Type) (p : PMF α) (f : α → β) :
      (p.bind fun a => PMF.pure (f a)) = p.map f := (PMF.bind_pure_comp f p).symm
  rw [hbp, hbp]
  erw [PMF.map_comp]
  have hM := closeTo_closeEval_toMachine_handle P₁ P₂ fP fN κ hIn hNet qM s.inner
  have h := hM.map fun r => (g₂ r.1, (P₂.toAdaptive mem).recordSnapshot κ r.2
    s.corrupted (fun j => (s.trace j).map fP))
  erw [PMF.map_comp] at h
  have hfun :
      ((fun r : protocolSpec n In Out NetQ NetR qM × DistributedState n P₂.PartyState P₂.NetState =>
          (g₂ r.1, (P₂.toAdaptive mem).recordSnapshot κ r.2 s.corrupted
            (fun j => (s.trace j).map fP))) ∘
        Prod.map id (DistributedState.map fP fN)) =
      (Prod.map hMap (DistributedState.mapRouter fP fN) ∘ fun a =>
        (g₁ a.1, (P₁.toAdaptive mem).recordSnapshot κ a.2 s.corrupted s.trace)) := by
    funext a
    exact Prod.ext (hg a.1).symm
      (mapRouter_recordSnapshot P₁ P₂ fP fN mem κ a.2 s.corrupted s.trace).symm
  rwa [hfun] at h

/-- **One-step closeness of `adaptiveRouter` over `DistributedProtocol.toAdaptive`:** if the
party and network handlers are `ε`-close along `fP`, `fN` and `fP` commutes with `onCorrupt`, then
every routed activation is `ε`-close, with reported views relabeled by `mapAdaptiveResp fP`. -/
theorem closeTo_closeEval_adaptiveRouter_handle
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n)) {ε : ℝ≥0∞}
    (hCorrupt : ∀ i ps, fP (P₁.onCorrupt κ i ps) = P₂.onCorrupt κ i (fP ps))
    (hIn : ∀ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval ε)
    (hNet : ∀ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval ε)
    (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ)
    (s : AdaptiveRouterState (DistributedState n P₁.PartyState P₁.NetState) P₁.PartyState n) :
    CloseTo
      ((Machine.closeEval (((adaptiveRouter mode (P₁.toAdaptive mem) κ C₀).handle q).run s)).map
        (Prod.map (mapAdaptiveResp fP q) (DistributedState.mapRouter fP fN)))
      (Machine.closeEval (((adaptiveRouter mode (P₂.toAdaptive mem) κ C₀).handle q).run
        (DistributedState.mapRouter fP fN s))) ε := by
  rcases q with p | nq
  · change CloseTo ((Machine.closeEval _).map (Prod.map id (DistributedState.mapRouter fP fN))) _ ε
    rcases p with ⟨i, x⟩ | _
    · dsimp only [adaptiveRouter, StateT.run, DistributedState.mapRouter]
      by_cases hi : i ∈ s.corrupted
      · simp only [hi, ↓reduceIte]
        erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map]
        exact (CloseTo.refl _).mono zero_le
      · simp only [hi, ↓reduceIte]
        exact closeTo_adaptiveRouter_step_snap P₁ P₂ fP fN mem κ hIn hNet s (.inl (i, x))
          id id id (fun _ => rfl)
    · dsimp only [adaptiveRouter, StateT.run, DistributedState.mapRouter]
      erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · change CloseTo
      ((Machine.closeEval _).map (Prod.map (mapAdaptiveNetR fP) (DistributedState.mapRouter fP fN)))
      _ ε
    rcases nq with ⟨i, x⟩ | i | nq
    · dsimp only [adaptiveRouter, StateT.run, DistributedState.mapRouter]
      by_cases hi : i ∈ s.corrupted
      · simp only [hi, ↓reduceIte]
        exact closeTo_adaptiveRouter_step_snap P₁ P₂ fP fN mem κ hIn hNet s (.inl (i, x))
          AdaptiveNetR.party AdaptiveNetR.party (mapAdaptiveNetR fP) (fun _ => rfl)
      · simp only [hi, ↓reduceIte]
        erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map]
        exact (CloseTo.refl _).mono zero_le
    · by_cases hi : i ∈ s.corrupted
      · cases mode <;> dsimp only [adaptiveRouter, StateT.run, DistributedState.mapRouter] <;>
          simp only [hi, ↓reduceIte] <;>
          erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map] <;>
          cases mem <;> exact (CloseTo.refl _).mono zero_le
      · cases mode <;> dsimp only [adaptiveRouter, StateT.run, DistributedState.mapRouter]
        · simp only [hi, ↓reduceIte]
          erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map]
          exact (CloseTo.refl _).mono zero_le
        · have hup : DistributedState.map fP fN ((P₁.toAdaptive mem).onCorrupt κ i s.inner) =
              (P₂.toAdaptive mem).onCorrupt κ i (DistributedState.map fP fN s.inner) :=
            DistributedState.ext (funext fun j => by
              by_cases hji : j = i
              · subst hji; simp [toAdaptive, DistributedState.map, hCorrupt]
              · simp [toAdaptive, DistributedState.map, hji]) rfl
          simp only [hi, ↓reduceIte]
          erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map]
          dsimp only [Prod.map, mapAdaptiveNetR, Option.map, mapCorruptionReport,
            AdaptiveProtocol.corruptionReport, toAdaptive, DistributedState.mapRouter] at hup ⊢
          rw [hup]
          cases mem <;>
            (simp only [reduceCtorEq, ↓reduceIte, Function.update_self, hCorrupt]
             exact (CloseTo.refl _).mono zero_le)
    · dsimp only [adaptiveRouter, StateT.run, DistributedState.mapRouter]
      exact closeTo_adaptiveRouter_step_snap P₁ P₂ fP fN mem κ hIn hNet s (.inr nq)
        AdaptiveNetR.net AdaptiveNetR.net (mapAdaptiveNetR fP) (fun _ => rfl)

/-- **External-query-bounded adaptive closeness:** running `mapViewSim fP C₀` on
`P₁.toAdaptive mem` vs `adaptiveDummyAdversary C₀` on `P₂.toAdaptive mem` against any
`N`-external-query adaptive environment `Z` is `((∑ i, εP i) + εN) + N * ε`-close, for every
`mode` (`.static`/`.adaptive`) and `mem` (`.erasing`/`.nonErasing`). -/
theorem closeTo_eval_adaptiveExec_mapViewSim
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mode : CorruptionMode) (mem : PartyMemory) (C₀ : ℕ → Finset (Fin n)) (κ : ℕ)
    {εP : Fin n → ℝ≥0∞} {εN ε : ℝ≥0∞}
    (hCorrupt : ∀ i ps, fP (P₁.onCorrupt κ i ps) = P₂.onCorrupt κ i (fP ps))
    (hP : ∀ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP i))
    (hN : CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval εN)
    (hIn : ∀ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval ε)
    (hNet : ∀ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval ε)
    (Z : AdaptiveEnvironment n In Out (AdaptiveNetQ n In NetQ)
      (AdaptiveNetR Out NetR P₂.PartyState))
    (z : List Bool) {N : ℕ} (hN_Z : (Z κ z).IsQueryBounded N) :
    CloseTo
      (adaptiveExec mode (P₁.toAdaptive mem) (mapViewSim fP C₀) Z κ z).eval
      (adaptiveExec mode (P₂.toAdaptive mem) (adaptiveDummyAdversary C₀ NetQ NetR) Z κ z).eval
      (((∑ i : Fin n, εP i) + εN) + N * ε) := by
  have hinit : CloseTo
      ((adaptiveExecMachine mode (P₁.toAdaptive mem) (mapViewSim fP C₀) κ).init.eval.map
        (fun t => DistributedState.mapRouter fP fN t.2))
      (adaptiveRouter mode (P₂.toAdaptive mem) κ (C₀ κ)).init.eval
      ((∑ i : Fin n, εP i) + εN) := by
    dsimp only [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      mapViewSim]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_bind, PMF.pure_map]
    exact closeTo_adaptiveRouter_init P₁ P₂ fP fN mode mem κ (C₀ κ) hCorrupt hP hN
  rw [adaptiveExec, adaptiveExec_dummyAdversary]
  refine Machine.closeTo_eval_run_of_isQueryBounded
    (adaptiveExecMachine mode (P₁.toAdaptive mem) (mapViewSim fP C₀) κ)
    (adaptiveRouter mode (P₂.toAdaptive mem) κ (C₀ κ))
    (fun t => DistributedState.mapRouter fP fN t.2) hinit (fun q ⟨u, s⟩ => ?_) hN_Z
  change CloseTo
    ((Machine.closeEval (((adaptiveExecMachine mode (P₁.toAdaptive mem)
      (mapViewSim fP C₀) κ).handle q).run (u, s))).map
        (Prod.map id (DistributedState.mapRouter fP fN) ∘ Prod.map id Prod.snd)) _ ε
  erw [← PMF.map_comp]
  rcases q with p | nq
  · erw [closeEval_adaptiveExec_mapViewSim_inl P₁ fP mode mem κ C₀ p u s]
    exact closeTo_closeEval_adaptiveRouter_handle P₁ P₂ fP fN mode mem κ (C₀ κ) hCorrupt hIn hNet
      (.inl p) s
  · erw [closeEval_adaptiveExec_mapViewSim_inr P₁ fP mode mem κ C₀ nq u s, PMF.map_comp]
    exact closeTo_closeEval_adaptiveRouter_handle P₁ P₂ fP fN mode mem κ (C₀ κ) hCorrupt hIn hNet
      (.inr nq) s

/-- **`{Resource : Type*}`-general adaptive transfer (`DistributedProtocol.toAdaptive`):**
for any `mode`, `mem`, `Resource`, `Within`, and external-query schedule `qZ` (private coins free),
`P₂.toAdaptive mem` under `adaptiveDummyAdversary C₀` (real, left) is
`((∑ i, εP κ i) + εN κ + qZ κ r * ε κ)`-indistinguishable from `P₁.toAdaptive mem` under
`mapViewSim fP C₀` (ideal, right). -/
theorem indistinguishableWithin_toAdaptive_mapViewSim {Resource : Type*}
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₁.PartyState → P₂.PartyState) (fN : P₁.NetState → P₂.NetState)
    (mode : CorruptionMode) (mem : PartyMemory) (C₀ : ℕ → Finset (Fin n))
    {Within : ℕ → Resource →
      AdaptiveTest n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR P₂.PartyState) → Prop}
    {qZ : ℕ → Resource → ℕ}
    (hWithin : ∀ κ r test, Within κ r test → (test.env κ test.aux).IsQueryBounded (qZ κ r))
    {εP : ℕ → Fin n → ℝ≥0} {εN ε : ℕ → ℝ≥0}
    (hCorrupt : ∀ κ i ps, fP (P₁.onCorrupt κ i ps) = P₂.onCorrupt κ i (fP ps))
    (hP : ∀ κ i, CloseTo ((P₁.initParty κ i).eval.map fP) (P₂.initParty κ i).eval (εP κ i))
    (hN : ∀ κ, CloseTo ((P₁.initNet κ).eval.map fN) (P₂.initNet κ).eval (εN κ))
    (hIn : ∀ κ i x ps ns, CloseTo
      (((P₁.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₂.onInput κ i x).run (fP ps, fN ns)).eval (ε κ))
    (hNet : ∀ κ q ns, CloseTo (((P₁.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₂.onNet κ q).run (fN ns)).eval (ε κ)) :
    Game.IndistinguishableWithin
      (adaptiveWorld mode (P₂.toAdaptive mem) (adaptiveDummyAdversary C₀ NetQ NetR))
      (adaptiveWorld mode (P₁.toAdaptive mem) (mapViewSim fP C₀))
      Within (fun κ r => (∑ i : Fin n, εP κ i) + εN κ + qZ κ r * ε κ) := fun κ r test hW => by
  have hcl := (closeTo_eval_adaptiveExec_mapViewSim P₁ P₂ fP fN mode mem C₀ κ
    (hCorrupt κ) (hP κ) (hN κ) (hIn κ) (hNet κ) test.env test.aux (hWithin κ r test hW)).symm
  refine Game.closeTo_iff_advantage_le.mp ?_
  dsimp only [adaptiveWorld]
  push_cast
  exact hcl

/-- **Concrete adaptive dummy emulation for `DistributedProtocol.toAdaptive`:** adaptive counterpart
to `DistributedConcrete.emulatesDummyWithin_toProtocol`, lifting heterogeneous per-party closeness
(along `fP : P₂.PartyState → P₁.PartyState` and `fN : P₂.NetState → P₁.NetState` commuting with
`onCorrupt`) to `AdaptiveEmulatesDummyWithin` with `1`-call simulator `mapViewSim fP C₀`, for both
`.static` and `.adaptive` modes and both `.erasing` and `.nonErasing` memory. -/
theorem adaptiveEmulatesDummyWithin_toAdaptive
    (P₁ P₂ : DistributedProtocol n In Out NetQ NetR)
    (fP : P₂.PartyState → P₁.PartyState) (fN : P₂.NetState → P₁.NetState)
    (mode : CorruptionMode) (mem : PartyMemory) {εP : ℕ → Fin n → ℝ≥0} {εN ε : ℕ → ℝ≥0}
    (hCorrupt : ∀ κ i ps, fP (P₂.onCorrupt κ i ps) = P₁.onCorrupt κ i (fP ps))
    (hP : ∀ κ i, CloseTo ((P₂.initParty κ i).eval.map fP) (P₁.initParty κ i).eval (εP κ i))
    (hN : ∀ κ, CloseTo ((P₂.initNet κ).eval.map fN) (P₁.initNet κ).eval (εN κ))
    (hIn : ∀ κ i x ps ns, CloseTo
      (((P₂.onInput κ i x).run (ps, ns)).eval.map (Prod.map id (Prod.map fP fN)))
      ((P₁.onInput κ i x).run (fP ps, fN ns)).eval (ε κ))
    (hNet : ∀ κ q ns, CloseTo (((P₂.onNet κ q).run ns).eval.map (Prod.map id fN))
      ((P₁.onNet κ q).run (fN ns)).eval (ε κ)) :
    AdaptiveEmulatesDummyWithin mode (P₁.toAdaptive mem) (P₂.toAdaptive mem) 1
      (fun pZ κ => (∑ i : Fin n, εP κ i) + εN κ + pZ.eval κ * ε κ) :=
  adaptiveEmulatesDummyWithin_of_game
    (ε := fun κ qZ => (∑ i : Fin n, εP κ i) + εN κ + qZ * ε κ) fun C₀ =>
    ⟨mapViewSim fP C₀, fun κ => by
      simpa only [Polynomial.eval_one] using mapViewSim_isBounded fP C₀ κ,
      indistinguishableWithin_toAdaptive_mapViewSim P₂ P₁ fP fN mode mem C₀ (qZ := fun _ qZ => qZ)
        (fun _ _ _ h => h.of_le fun q => by cases q <;> simp) hCorrupt hP hN hIn hNet⟩

end DistributedProtocol

end Cslib.Crypto.Protocols.UC
