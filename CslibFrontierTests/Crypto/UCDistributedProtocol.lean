/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.DistributedConcrete
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# UC distributed protocol and machine closeness tests
-/

set_option linter.privateModule false

/-!
## Tests for `DistributedProtocol` per-party state isolation builder

Exercises `CslibFrontier.Crypto.Protocols.UC.DistributedProtocol` on concrete two-party protocols
`P_msg` and `P_corruptMark`:

* Call-budget certificate transfer (`toMachine_isBounded`, `toProtocol_polyBounded`,
  `toAdaptive_polyBounded`).
* Initial distribution support characterization (`mem_support_init_iff`).
* Static honest-party isolation in `corruptRouter` (`corruptRouter_runFrom_parties_eq`) and in the
  full `execMachine` against an explicit adversary (`execMachine_runFrom_parties_eq`).
* Adaptive honest-party isolation in `adaptiveRouter` with non-trivial `onCorrupt`
  (`adaptiveRouter_runFrom_parties_eq`, `toAdaptive_onCorrupt_parties_ne`) and corruption report
  view (`toAdaptive_corruptionReport_current`).
* Adaptive-to-static round-trip (`toAdaptive_toStatic_of_onCorrupt_eq`).
-/
namespace CslibFrontierTests.Crypto.UCDistributedProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Concrete two-party message-passing distributed protocol -/

/-- Party inputs for `P_msg`. -/
inductive MsgIn : Type
  | send
  | poll
  deriving DecidableEq

/-- Concrete two-party distributed protocol: party `0` samples a uniform initial coin and writes
it to the shared network buffer on `.send`; any party returns its local bit on `.poll`.
`onCorrupt` is the identity. -/
@[reducible] def P_msg : DistributedProtocol 2 MsgIn Bool Unit (Option Bool) where
  PartyState := Option Bool
  NetState := Option Bool
  initParty _ i :=
    if i = 0 then do
      let c ← ProbComp.unifFin 1
      pure (some (decide (c = 0)))
    else pure none
  initNet _ := pure none
  onInput _ _ inp := fun (ps, ns) =>
    match inp with
    | .send => pure (none, (ps, ps))
    | .poll => pure (ps, (ps, ns))
  onNet _ _ := fun ns => pure (ns, ns)
  onCorrupt _ _ ps := ps

/-- Polynomial call-budget witness for `P_msg`. -/
theorem P_msg_polyBounded : P_msg.PolyBounded 1 0 0 0 where
  initParty _ i := by
    by_cases hi : i = 0
    · simp only [P_msg, hi, ↓reduceIte, Polynomial.eval_one]
      exact (OracleComp.IsCostBounded.query 1).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · simp only [P_msg, hi, ↓reduceIte, Polynomial.eval_one]
      exact (OracleComp.IsCostBounded.pure (none : Option Bool) 0).mono (by omega)
  initNet _ := by
    simpa only [P_msg, Polynomial.eval_zero] using
      OracleComp.IsCostBounded.pure (none : Option Bool) 0
  onInput _ _ inp ps ns := by
    cases inp <;> simpa only [P_msg, Polynomial.eval_zero, StateT.run] using
      OracleComp.IsCostBounded.pure _ 0
  onNet _ _ ns := by
    simpa only [P_msg, Polynomial.eval_zero, StateT.run] using OracleComp.IsCostBounded.pure _ 0

/-- Call-budget check for `P_msg.toMachine` via `toMachine_isBounded`. -/
theorem P_msg_toMachine_isBounded (κ : ℕ) : (P_msg.toMachine κ).IsBounded (2 * 1 + 0 + 0 + 0) :=
  P_msg.toMachine_isBounded
    (by simpa only [Polynomial.eval_one] using P_msg_polyBounded.initParty κ)
    (by simpa only [Polynomial.eval_zero] using P_msg_polyBounded.initNet κ)
    (by simpa only [Polynomial.eval_zero] using P_msg_polyBounded.onInput κ)
    (by simpa only [Polynomial.eval_zero] using P_msg_polyBounded.onNet κ)

/-- Call-budget check for `P_msg.toProtocol` via `toProtocol_polyBounded`. -/
theorem P_msg_toProtocol_polyBounded :
    P_msg.toProtocol.PolyBounded (Polynomial.C 2 * 1 + 0 + 0 + 0) :=
  DistributedProtocol.toProtocol_polyBounded P_msg_polyBounded

/-- Call-budget check for `P_msg.toAdaptive` via `toAdaptive_polyBounded`. -/
theorem P_msg_toAdaptive_polyBounded (mem : PartyMemory) :
    (P_msg.toAdaptive mem).PolyBounded (Polynomial.C 2 * 1 + 0 + 0 + 0) :=
  DistributedProtocol.toAdaptive_polyBounded P_msg_polyBounded mem

/-- Initial-support check: party `1`'s initial state is `none` and `net` is `none` on every
supported initial state of `P_msg.toMachine κ`. -/
theorem P_msg_init_support (κ : ℕ) (s : DistributedState 2 (Option Bool) (Option Bool))
    (hs : s ∈ (ProbComp.eval (P_msg.toMachine κ).init).support) :
    s.parties 1 = none ∧ s.net = none := by
  rw [P_msg.mem_support_init_iff] at hs
  rcases hs with ⟨hparties, hnet⟩
  have h1 := hparties 1
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [P_msg, hne, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h1 hnet
  exact ⟨h1, hnet⟩

/-- Adaptive-to-static round-trip check for `P_msg`. -/
theorem P_msg_toAdaptive_toStatic (mem : PartyMemory) :
    (P_msg.toAdaptive mem).toStatic = P_msg.toProtocol :=
  P_msg.toAdaptive_toStatic_of_onCorrupt_eq mem fun _ _ _ => rfl

/-- Concrete corruption report check on an explicit `DistributedState` by `rfl`. -/
example (mem : PartyMemory) (κ : ℕ) :
    ((P_msg.toAdaptive mem).corruptionReport κ 0
      { inner := { parties := fun i => if i = 0 then some true else some false, net := none }
        corrupted := ∅
        trace := fun _ => [] }).current = some true := rfl

/-! ### Static honest-party isolation with an explicit adversary -/

/-- Concrete adversary that sends `.send` on behalf of corrupted party `0` and queries the
network buffer. -/
@[reducible] def A_msg :
    ExecAdversary 2 MsgIn Bool Unit (Option Bool) Unit (Option Bool) :=
  fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun _ s => do
      let _ ← ProbOracleComp.query (.inl ((0 : Fin 2), MsgIn.send))
      let buf ← ProbOracleComp.query (.inr ())
      match buf with
      | .inr r => pure (r, s)
      | .inl _ => pure (none, s) }

/-- Concrete static environment program interacting only with corrupted party `0` and the
adversary, never directly activating honest party `1`. -/
def staticEnvProg : ProbOracleComp (execSpec 2 MsgIn Bool Unit (Option Bool)) (Option Bool) := do
  let _ ← ProbOracleComp.query (.inl ((0 : Fin 2), MsgIn.send))
  let buf ← ProbOracleComp.query (.inr ())
  pure buf

private theorem staticEnvProg_queriesSatisfy :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => ∀ x : MsgIn, q ≠ .inl ((1 : Fin 2), x)) staticEnvProg :=
  OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.query fun _ h => by simp at h)
    fun _ => OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query fun _ h => by simp at h)
      fun _ => OracleComp.QueriesSatisfy.pure _

/-- Static `corruptRouter` preserves honest party `1`'s local state across corrupted-party
activations and network queries when `C = {0}`. -/
theorem P_msg_corruptRouter_honest_isolated (κ : ℕ)
    (s : DistributedState 2 (Option Bool) (Option Bool))
    {y : Option Bool × DistributedState 2 (Option Bool) (Option Bool)}
    (hy : y ∈ (Machine.closeEval ((corruptRouter ({0} : Finset (Fin 2)) (P_msg.toMachine κ)).runFrom
      (do
        let _ ← ProbOracleComp.query (.inl ((0 : Fin 2), MsgIn.send))
        let _ ← ProbOracleComp.query (.inr (.inl ((0 : Fin 2), MsgIn.send)))
        let _ ← ProbOracleComp.query (.inr (.inr ()))
        pure (none : Option Bool)) s)).support) :
    y.2.parties 1 = s.parties 1 := by
  refine P_msg.corruptRouter_runFrom_parties_eq κ {0} 1 (by decide) _ ?_ s hy
  exact OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.query fun _ h => by simp at h)
    fun _ => OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query fun _ h => by cases h)
      fun _ => OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.query fun _ h => by cases h)
        fun _ => OracleComp.QueriesSatisfy.pure _

/-- Full `execMachine` with adversary `A_msg` preserves honest party `1`'s local state when
`C = {0}`. -/
theorem P_msg_execMachine_honest_isolated (κ : ℕ)
    (sP : DistributedState 2 (Option Bool) (Option Bool))
    {a : Option Bool} {sA' : Unit} {sP' : DistributedState 2 (Option Bool) (Option Bool)}
    (hy : (a, sA', sP') ∈ (Machine.closeEval
      ((execMachine P_msg.toProtocol A_msg κ {0}).runFrom staticEnvProg ((), sP))).support) :
    sP'.parties 1 = sP.parties 1 :=
  P_msg.execMachine_runFrom_parties_eq A_msg κ {0} 1 (by decide) staticEnvProg
    staticEnvProg_queriesSatisfy () sP hy

/-! ### Adaptive honest-party isolation with non-trivial `onCorrupt` -/

/-- Concrete two-party protocol whose `onCorrupt` actively mutates the corrupted party's local
state to `true`. -/
@[reducible] def P_corruptMark : DistributedProtocol 2 MsgIn Bool Unit Bool where
  PartyState := Bool
  NetState := Bool
  initParty _ _ := pure false
  initNet _ := pure false
  onInput _ _ inp := fun (ps, ns) =>
    match inp with
    | .send => pure (none, (true, true))
    | .poll => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure (ns, ns)
  onCorrupt _ _ _ := true

/-- Non-trivial `onCorrupt` on party `0` still leaves party `1`'s local state untouched. -/
theorem P_corruptMark_onCorrupt_ne (mem : PartyMemory) (κ : ℕ)
    (s : DistributedState 2 Bool Bool) :
    ((P_corruptMark.toAdaptive mem).onCorrupt κ 0 s).parties 1 = s.parties 1 :=
  P_corruptMark.toAdaptive_onCorrupt_parties_ne mem κ (by decide) s

/-- Adaptive environment program that activates party `0`, queries the network, and adaptively
corrupts party `0`, never touching party `1`. -/
def adaptiveEnvProg :
    ProbOracleComp (adaptiveProtocolSpec 2 MsgIn Bool Unit Bool Bool)
      (AdaptiveNetR Bool Bool Bool) := do
  let _ ← ProbOracleComp.query (.inl (.party 0 .send))
  let _ ← ProbOracleComp.query (.inr (.net ()))
  ProbOracleComp.query
    (spec := adaptiveProtocolSpec 2 MsgIn Bool Unit Bool Bool) (.inr (.corrupt 0))

private theorem adaptiveEnvProg_queriesSatisfy :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q =>
        (∀ x : MsgIn, q ≠ .inl (.party (1 : Fin 2) x)) ∧ q ≠ .inr (.corrupt (1 : Fin 2)))
      adaptiveEnvProg := by
  refine OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.query ?_) fun _ =>
    OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query ?_) fun _ =>
      OracleComp.QueriesSatisfy.query ?_
  · exact ⟨(fun _ h => by simp at h), by simp⟩
  · exact ⟨(fun _ h => by simp at h), by simp⟩
  · exact ⟨(fun _ h => by simp at h), by simp⟩

/-- Under `.adaptive` routing on `P_corruptMark`, activating and corrupting party `0` (plus a
network query) leaves honest party `1` uncorrupted and preserves its local state. -/
theorem P_corruptMark_adaptive_honest_isolated (mem : PartyMemory) (κ : ℕ)
    (s : AdaptiveRouterState (DistributedState 2 Bool Bool) Bool 2)
    (hs : (1 : Fin 2) ∉ s.corrupted)
    {y : AdaptiveNetR Bool Bool Bool × AdaptiveRouterState (DistributedState 2 Bool Bool) Bool 2}
    (hy : y ∈ (Machine.closeEval
      ((adaptiveRouter .adaptive (P_corruptMark.toAdaptive mem) κ ∅).runFrom
        adaptiveEnvProg s)).support) :
    (1 : Fin 2) ∉ y.2.corrupted ∧ y.2.inner.parties 1 = s.inner.parties 1 :=
  P_corruptMark.adaptiveRouter_runFrom_parties_eq .adaptive mem κ ∅ 1 adaptiveEnvProg
    adaptiveEnvProg_queriesSatisfy s hs hy

/-- Positive test of the `onCorrupt` hook under `.adaptive` routing: starting from the all-false
initial state and corrupting party `0` produces a point mass whose report carries the post-hook
`current := true` alongside the pre-corruption trace (`some [false]` when `.nonErasing`, `none`
when `.erasing`), mutating party `0`'s cell to `true` while leaving party `1`'s cell at `false`. -/
theorem P_corruptMark_adaptive_corrupt_marks_zero (mem : PartyMemory) (κ : ℕ) :
    Machine.closeEval
      ((adaptiveRouter .adaptive (P_corruptMark.toAdaptive mem) κ ∅).runFrom
        (ProbOracleComp.query
          (spec := adaptiveProtocolSpec 2 MsgIn Bool Unit Bool Bool) (.inr (.corrupt 0)))
        { inner := { parties := fun _ => false, net := false }
          corrupted := ∅
          trace := fun _ => [false] }) =
      PMF.pure
        (.corrupt (some { current := true
                          history := if mem = .nonErasing then some [false] else none }),
         { inner := { parties := fun i => decide (i = 0), net := false }
           corrupted := {0}
           trace := fun _ => [false] }) := by
  let M := adaptiveRouter .adaptive (P_corruptMark.toAdaptive mem) κ ∅
  let q : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inr (.corrupt 0)
  let sM : M.State :=
    { inner := { parties := fun _ => false, net := false }
      corrupted := ∅
      trace := fun _ => [false] }
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  change Machine.closeEval (M.runFrom (ProbOracleComp.query q) sM) = _
  rw [Machine.runFrom_query]
  dsimp only [M, q, sM, adaptiveRouter, StateT.run]
  simp only [h0, ↓reduceIte, Machine.closeEval_pure]
  congr 1
  refine Prod.ext ?_ ?_
  · cases mem <;>
      simp [AdaptiveProtocol.corruptionReport, DistributedProtocol.toAdaptive, P_corruptMark]
  · simp only [DistributedProtocol.toAdaptive, P_corruptMark, insert_empty_eq]
    congr 1
    apply DistributedState.ext
    · funext i
      fin_cases i <;> decide
    · rfl

/-- Under `.adaptive` routing on `P_msg` (where `onCorrupt` is the identity), when party `0` starts
uncorrupted, activating party `0`, querying the network, and corrupting party `0` returns
`.corrupt (some report)` revealing party `0`'s exact local state `s.inner.parties 0`. -/
theorem P_msg_adaptive_corrupt_reveals (mem : PartyMemory) (κ : ℕ)
    (s : AdaptiveRouterState (DistributedState 2 (Option Bool) (Option Bool)) (Option Bool) 2)
    (hs0 : (0 : Fin 2) ∉ s.corrupted)
    {y : AdaptiveNetR Bool (Option Bool) (Option Bool) ×
      AdaptiveRouterState (DistributedState 2 (Option Bool) (Option Bool)) (Option Bool) 2}
    (hy : y ∈ (Machine.closeEval
      ((adaptiveRouter .adaptive (P_msg.toAdaptive mem) κ ∅).runFrom
        (do
          let _ ← ProbOracleComp.query (.inl (.party (0 : Fin 2) MsgIn.send))
          let _ ← ProbOracleComp.query (.inr (.net ()))
          ProbOracleComp.query
            (spec := adaptiveProtocolSpec 2 MsgIn Bool Unit (Option Bool) (Option Bool))
            (.inr (.corrupt 0))) s)).support) :
    ∃ report, y.1 = .corrupt (some report) ∧ report.current = s.inner.parties 0 := by
  let M := adaptiveRouter .adaptive (P_msg.toAdaptive mem) κ ∅
  let q₁ : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inl (.party 0 .send)
  let q₂ : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inr (.net ())
  let q₃ : AdaptivePartyQ 2 MsgIn ⊕ AdaptiveNetQ 2 MsgIn Unit := .inr (.corrupt 0)
  let sM : M.State := s
  let yM : AdaptiveNetR Bool (Option Bool) (Option Bool) × M.State := y
  have hy' : yM ∈ (Machine.closeEval (M.runFrom
      (ProbOracleComp.query q₁ >>= fun _ =>
        ProbOracleComp.query q₂ >>= fun _ => ProbOracleComp.query q₃) sM)).support := hy
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.mem_support_closeEval_bind] at hy'
  obtain ⟨⟨_, s₁⟩, hs₁, hy'⟩ := hy'
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.mem_support_closeEval_bind] at hy'
  obtain ⟨⟨_, s₂⟩, hs₂, hy'⟩ := hy'
  rw [Machine.runFrom_query] at hy'
  have hs₁_step : s₁.corrupted = s.corrupted ∧ s₁.inner.parties 0 = s.inner.parties 0 := by
    dsimp only [M, q₁, sM, adaptiveRouter, StateT.run] at hs₁
    simp only [hs0, ↓reduceIte] at hs₁
    erw [Machine.mem_support_closeEval_bind] at hs₁
    obtain ⟨⟨_, inner₁⟩, hinner₁, hs₁'⟩ := hs₁
    erw [Machine.mem_support_closeEval_pure] at hs₁'
    have hcor : s₁.corrupted = s.corrupted := congrArg (fun p => p.2.corrupted) hs₁'
    have hin : s₁.inner = inner₁ := congrArg (fun p => p.2.inner) hs₁'
    dsimp only [DistributedProtocol.toAdaptive, DistributedProtocol.toMachine, P_msg,
      StateT.run] at hinner₁
    erw [Machine.mem_support_closeEval_bind] at hinner₁
    obtain ⟨⟨_, ps₁, ns₁⟩, hps₁, hinner₁'⟩ := hinner₁
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hps₁
    erw [Machine.mem_support_closeEval_pure] at hinner₁'
    have hps : ps₁ = s.inner.parties 0 := congrArg (fun p => p.2.1) hps₁
    have h0 : inner₁.parties 0 = ps₁ := by
      have := congrArg (fun p => p.2.parties 0) hinner₁'
      simpa only [Function.update_self] using this
    exact ⟨hcor, (congrArg (fun st => st.parties 0) hin).trans (h0.trans hps)⟩
  have hs₂_step : s₂.corrupted = s.corrupted ∧ s₂.inner.parties 0 = s.inner.parties 0 := by
    dsimp only [M, q₂, adaptiveRouter, StateT.run] at hs₂
    erw [Machine.mem_support_closeEval_bind] at hs₂
    obtain ⟨⟨_, inner₂⟩, hinner₂, hs₂'⟩ := hs₂
    erw [Machine.mem_support_closeEval_pure] at hs₂'
    have hnet : inner₂.parties = s₁.inner.parties :=
      P_msg.mem_support_closeEval_handle_net κ () s₁.inner hinner₂
    exact ⟨(congrArg (fun p => p.2.corrupted) hs₂').trans hs₁_step.1,
      (congrArg (fun p => p.2.inner.parties 0) hs₂').trans
        ((congrFun hnet 0).trans hs₁_step.2)⟩
  have hs₂0 : (0 : Fin 2) ∉ s₂.corrupted := hs₂_step.1 ▸ hs0
  dsimp only [M, q₃, adaptiveRouter, StateT.run] at hy'
  simp only [hs₂0, ↓reduceIte] at hy'
  erw [Machine.mem_support_closeEval_pure] at hy'
  refine ⟨_, congrArg Prod.fst hy', ?_⟩
  simp only [AdaptiveProtocol.corruptionReport, DistributedProtocol.toAdaptive, P_msg,
    Function.update_self, hs₂_step.2]

end CslibFrontierTests.Crypto.UCDistributedProtocol

/-!
## Tests of statistical replacement in machines and distributed protocols

1. **A fresh draw per query** (`closeTo_eval_run_drawEach`). A stateless machine answers every
   query with a fresh draw. Replacing its sampler by an `ε`-close one moves a program with at most
   `N` queries by at most `N * ε`, by `Machine.closeTo_eval_run_of_isQueryBounded`. This is the
   case that the state budget of `UC.MachineCloseness` does not cover: the machine has no state
   that could count the draws. At `2 ^ 20` queries and `ε = 2 ^ (-128)` the bound is
   `2 ^ (-108)`.
2. **A two-party distributed protocol** (`emulatesDummyWithin_holdProto`). Each party draws a
   value at initialization and returns it on input. Replacing the sampler by an `ε κ`-close one
   gives emulation with error `2 * ε κ`, whatever the number of calls, by
   `DistributedProtocol.emulatesDummyWithin_toProtocol`: the two initial draws cost `ε κ` each and
   the activations are identical.
3. **Tightness.** One query to machines that answer `false` and `true` is distinguished with
   advantage `1`, so the bound `N * ε` is attained at `N = 1` and `ε = 1`.
-/

section

namespace CslibFrontierTests.Crypto.UCDistributedClosenessConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

/-! ### A fresh draw per query -/

/-- A stateless machine that answers every query with a fresh draw from `p`. -/
def drawEach {X : Type} (p : ProbComp X) : Machine OracleSpec.empty (fun _ : Unit => X) where
  State := Unit
  init := pure ()
  handle _ := fun s => do
    let x ← ProbOracleComp.sample p
    pure (x, s)

/-- Replacing the sampler of `drawEach` by an `ε`-close one moves the run of a program with at
most `N` queries by at most `N * ε`. -/
theorem closeTo_eval_run_drawEach {X α : Type} {p₁ p₂ : ProbComp X} {ε : ℝ≥0∞}
    (hp : CloseTo p₁.eval p₂.eval ε) {prog : ProbOracleComp (fun _ : Unit => X) α} {N : ℕ}
    (hN : prog.IsQueryBounded N) :
    CloseTo ((drawEach p₁).run prog).eval ((drawEach p₂).run prog).eval (N * ε) := by
  have h := Machine.closeTo_eval_run_of_isQueryBounded (drawEach p₁) (drawEach p₂)
    id (δ := 0) (ε := ε) (by simp [drawEach]) (fun q s => ?_) hN
  · simpa only [zero_add] using h
  · simp only [drawEach, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_pure]
    erw [_root_.PMF.map_bind]
    simp only [_root_.PMF.pure_map]
    exact hp.bind_left _

/-- `2 ^ 20` draws from a sampler that is `2 ^ (-128)`-close are `2 ^ (-108)`-close. -/
example : (2 : ℝ≥0) ^ 20 * ((2 : ℝ≥0) ^ 128)⁻¹ = ((2 : ℝ≥0) ^ 108)⁻¹ := by
  rw [show (128 : ℕ) = 20 + 108 from rfl, pow_add, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Tightness -/

/-- One query to `drawEach (pure false)` and to `drawEach (pure true)` is distinguished with
advantage `1`: the bound `N * ε` of `closeTo_eval_run_drawEach` is attained at `N = 1`, `ε = 1`. -/
example :
    Game.advantage ((drawEach (pure false)).run (ProbOracleComp.query ())).eval
      ((drawEach (pure true)).run (ProbOracleComp.query ())).eval = 1 := by
  have key : ∀ b : Bool,
      ((drawEach (pure b)).run (ProbOracleComp.query ())).eval = _root_.PMF.pure b := fun b => by
    have h : _root_.PMF.map Prod.fst (Machine.closeEval (StateT.run (fun s : Unit =>
        (pure (b, s) : ProbOracleComp OracleSpec.empty (Bool × Unit))) ())) =
        _root_.PMF.pure b := by
      erw [Machine.closeEval_pure, _root_.PMF.pure_map]
    rw [Machine.eval_run_eq_bind_closeEval]
    simpa [drawEach] using h
  rw [key, key]
  simp [Game.advantage, Game.succProbability]

/-! ### A two-party distributed protocol -/

/-- Two parties, each holding a value drawn by `p κ` at initialization; an input to a party
returns its value. The network is trivial. -/
abbrev holdProto {X : Type} (p : ℕ → ProbComp X) : DistributedProtocol 2 Unit X Unit Unit where
  PartyState := X
  NetState := Unit
  initParty κ _ := p κ
  initNet _ := pure ()
  onInput _ _ _ := fun s => pure (some s.1, s)
  onNet _ _ := fun s => pure ((), s)

/-- Replacing the initial sampler of both parties by an `ε κ`-close one gives emulation with
error `2 * ε κ`, independent of the number of calls of the environment. -/
theorem emulatesDummyWithin_holdProto {X : Type} {p₁ p₂ : ℕ → ProbComp X} {ε : ℕ → ℝ≥0}
    (hp : ∀ κ, CloseTo (p₁ κ).eval (p₂ κ).eval (ε κ)) :
    EmulatesDummyWithin (holdProto p₁).toProtocol (holdProto p₂).toProtocol 1
      (fun _ κ => 2 * ε κ) := by
  have h := DistributedProtocol.emulatesDummyWithin_toProtocol (holdProto p₁) (holdProto p₂)
    id id (εP := ε) (εN := 0) (ε := 0)
    (fun κ _ => by rw [_root_.PMF.map_id]; exact hp κ) (fun κ => by simp [holdProto])
    (fun κ i x ps ns => by simp [holdProto, StateT.run])
    (fun κ q ns => by simp [holdProto, StateT.run])
  simpa only [Pi.zero_apply, add_zero, mul_zero, Nat.cast_ofNat] using h

end CslibFrontierTests.Crypto.UCDistributedClosenessConcrete

end

/-!
## Tests for statistical closeness of machine runs

A machine that draws one value at its first query and answers every query with it. Replacing its
sampler by an `ε`-close one changes the run of every program, with any number of queries, by at
most `ε`, by `Machine.closeTo_eval_run` with the budget `ε` before the draw and `0` after it.
-/
namespace CslibFrontierTests.UCMachineCloseness

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal

/-- A machine that draws one value from `p` at its first query and answers every query with it. -/
def drawOnce {X : Type} (p : ProbComp X) : Machine OracleSpec.empty (fun _ : Unit => X) where
  State := Option X
  init := pure none
  handle _ := fun s =>
    match s with
    | none => do
      let x ← ProbOracleComp.sample p
      pure (x, some x)
    | some x => pure (x, some x)

/-- The remaining budget of `drawOnce`: `ε` before the draw and `0` after it. -/
def drawBudget {X : Type} (ε : ℝ≥0∞) : Option X → ℝ≥0∞
  | none => ε
  | some _ => 0

/-- Replacing the sampler of `drawOnce` by an `ε`-close one moves the run of every program by at
most `ε`, however many queries the program makes. -/
theorem closeTo_eval_run_drawOnce {X α : Type} {p₁ p₂ : ProbComp X} {ε : ℝ≥0∞}
    (hp : CloseTo p₁.eval p₂.eval ε) (prog : ProbOracleComp (fun _ : Unit => X) α) :
    CloseTo ((drawOnce p₁).run prog).eval ((drawOnce p₂).run prog).eval ε := by
  refine Machine.closeTo_eval_run (drawOnce p₁) (drawOnce p₂) (fun s₁ s₂ => s₁ = s₂)
    (drawBudget ε) ε prog (fun k₁ k₂ hk => ?_) fun q s₁ s₂ k₁ k₂ hR hk => ?_
  · simp only [drawOnce, ProbComp.eval_pure]
    erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
    exact hk none none rfl
  · subst hR
    cases s₁ with
    | none =>
      simp only [drawOnce, StateT.run, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_pure]
      erw [_root_.PMF.bind_bind, _root_.PMF.bind_bind]
      have h := CloseTo.bind (δ := 0)
        (f := fun x => (PMF.pure ((x, some x) : X × (drawOnce p₁).State)).bind k₁)
        (g := fun x => (PMF.pure ((x, some x) : X × (drawOnce p₂).State)).bind k₂) hp
        fun x _ => by
          erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
          exact hk x (some x) (some x) rfl
      exact h.mono (by simp only [add_zero, drawBudget, le_refl])
    | some x =>
      simp only [drawOnce, StateT.run, Machine.closeEval_pure]
      erw [_root_.PMF.pure_bind, _root_.PMF.pure_bind]
      exact hk x (some x) (some x) rfl

end CslibFrontierTests.UCMachineCloseness

/-!
## Concrete heterogeneous budgets, adaptive closeness, and sharpness separations

Private boundary and sharpness checks for `Cslib.Crypto.Protocols.UC.DistributedConcrete`,
`Cslib.Crypto.Protocols.UC.adaptiveRouter_isBounded`, and
`Cslib.OracleComp.isCostBounded_pi_sum`:

1. Tight heterogeneous call budgets (`1 < 3` via `toMachine_isBounded_tight`,
   `adaptiveRouter_isBounded`, and `OracleComp.isCostBounded_pi_sum`).
2. Multi-term `< 1` static regime (`7 / 32 < 1`), private-coin-free `ProbOracleComp.sample` query
   bound alongside total-call `relayNetAdv`, and tight `1 / 8` init sharpness (`not_of_lt`).
3. Snapshot-adaptive `< 1` closeness across distinct `PartyState` / `NetState` types
   (`paddedBiasProto` vs `distCorruptFlipProto`).
4. Static corruption-boundary and `.static`-vs-`.adaptive` `onCorrupt` necessity separations
   (`Game.IndistinguishableWithin.not_of_lt`).
-/

namespace CslibFrontierTests.Crypto.UCDistributedConcreteBounds

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private theorem card_filter_val_lt (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).card = w := by
  have heq : (Finset.univ.filter fun r : Fin (D - 1 + 1) => r.val < w).image Fin.val =
      Finset.range w := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hrv⟩ => hrv ▸ hr, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private theorem eval_biasCoin_true (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    (ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval true =
      (w : ℝ≥0∞) / D := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply,
    tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hD,
    PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  rw [card_filter_val_lt w D hD hw]

private theorem advantage_pmf_eq_of_true_pure_false (p : PMF Bool) (w D : ℕ)
    (htrue : p true = (w : ℝ≥0∞) / D) :
    Game.advantage p (PMF.pure false) = (w : ℝ≥0) / D := by
  rw [Game.advantage, Game.succProbability, Game.succProbability, htrue]
  have htnn0 : (0 : ℝ≥0∞).toNNReal = 0 := rfl
  simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, htnn0,
    ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, nnDist]
  ext
  change dist ((w : ℝ≥0) / D) 0 = _
  rw [NNReal.dist_eq]
  simp only [NNReal.coe_zero, sub_zero, abs_eq_self]
  positivity

private theorem closeTo_biasCoin_false (w D : ℕ) (hD : 0 < D) (hw : w ≤ D) :
    CloseTo
      ((ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))).eval)
      (pure false : ProbComp Bool).eval ((w : ℝ≥0∞) / D) := by
  have hadv := le_of_eq (advantage_pmf_eq_of_true_pure_false _ w D (eval_biasCoin_true w D hD hw))
  simpa [ENNReal.coe_div (by positivity : (D : ℝ≥0) ≠ 0)] using
    Game.closeTo_iff_advantage_le.mpr hadv

private theorem isQueryBounded_ite_unifFin {n : ℕ} {α : Type} (i i₀ : Fin n) (k : ℕ)
    (f : Fin (k + 1) → α) (base : α) :
    OracleComp.IsQueryBounded
      (if i = i₀ then ProbComp.unifFin k >>= fun r => pure (f r) else pure base)
      (if i = i₀ then 1 else 0) := by
  by_cases hi : i = i₀
  · simp only [hi, ↓reduceIte]
    exact ((OracleComp.IsCostBounded.query k).bind fun _ => .pure _ 0).mono (by simp)
  · simp only [hi, ↓reduceIte]
    exact .pure _ 0

private def distBitProto (n : ℕ) (i₀ : Fin n) (b : Bool) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i := pure (if i = i₀ then b else false)
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

private def distBiasInitProto (n : ℕ) (i₀ : Fin n) (w D : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ i :=
    if i = i₀ then ProbComp.unifFin (D - 1) >>= fun r => pure (decide (r.val < w))
    else pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)

private def noisyStepProto (n : ℕ) (i₀ : Fin n) : DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Bool
  initParty _ i :=
    if i = i₀ then ProbComp.unifFin 7 >>= fun r => pure (decide (r.val < 1))
    else pure false
  initNet _ := ProbComp.unifFin 15 >>= fun r => pure (decide (r.val < 1))
  onInput _ _ _ := fun (ps, ns) =>
    ProbComp.unifFin 31 >>= fun r => pure (some (ps || decide (r.val < 1)), (ps, ns))
  onNet _ _ := fun ns => ProbComp.unifFin 31 >>= fun _ => pure ((), ns)

private def distCorruptFlipProto (n : ℕ) :
    DistributedProtocol n Unit Bool Unit Unit where
  PartyState := Bool
  NetState := Unit
  initParty _ _ := pure false
  initNet _ := pure ()
  onInput _ _ _ := fun (ps, ns) => pure (some ps, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := !ps

private def paddedBiasProto : DistributedProtocol 3 Unit Bool Unit Unit where
  PartyState := Bool × Unit
  NetState := Unit × Bool
  initParty _ i :=
    if i = (0 : Fin 3) then ProbComp.unifFin 7 >>= fun r => pure (decide (r.val < 1), ())
    else pure (false, ())
  initNet _ := pure ((), true)
  onInput _ _ _ := fun (ps, ns) => pure (some ps.1, (ps, ns))
  onNet _ _ := fun ns => pure ((), ns)
  onCorrupt _ _ ps := (!ps.1, ())

private def distHonestProbeEnv {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) :
    Environment n Unit Bool AdvQ AdvR :=
  fun _ _ => (fun r => r.getD false) <$>
    ProbOracleComp.query (spec := execSpec n Unit Bool AdvQ AdvR) (.inl (i₀, ()))

private def distCorruptProbeEnv {n : ℕ} (i₀ : Fin n) :
    Environment n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => (fun r => match r with | .inl (some b) => b | _ => false) <$>
    ProbOracleComp.query
      (spec := execSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
      (.inr (.inl (i₀, ())))

private def distCorruptQueryEnv {n : ℕ} (i₀ : Fin n) :
    AdaptiveEnvironment n Unit Bool (AdaptiveNetQ n Unit Unit) (AdaptiveNetR Bool Unit Bool) :=
  fun _ _ => (fun r => match r with | .corrupt (some rep) => rep.current | _ => false) <$>
    ProbOracleComp.query
      (spec := adaptiveExecSpec n Unit Bool (AdaptiveNetQ n Unit Unit)
        (AdaptiveNetR Bool Unit Bool))
      (.inr (.corrupt i₀))

private def relayNetAdv : ExecAdversary 3 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q =>
        StateT.lift ((fun r => match r with | .inr v => v | .inl _ => ()) <$>
          ProbOracleComp.query
            (spec := netSpec (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit)) (.inr q)) }

private theorem relayNetAdv_isBounded (κ : ℕ) (C : Finset (Fin 3)) :
    (relayNetAdv κ C).IsBounded 1 := by
  refine ⟨.pure _ 1, fun q _ => ?_⟩
  dsimp only [relayNetAdv, StateT.lift, StateT.run]
  rw [bind_pure_comp, Functor.map_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-! ### 1. Tight heterogeneous call budgets (`1 < 3`) -/

example (κ : ℕ) :
    DistributedProtocol.distMachineBound (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 < 3 ∧
      OracleComp.IsCostBounded (spec := fun _ : Unit => Unit) (fun _ : Unit => (1 : ℕ))
        (OracleComp.pi fun i : Fin 3 =>
          if i = 0 then OracleComp.query () else pure ()) 1 ∧
      ((distBiasInitProto 3 0 1 8).toMachine κ).IsBounded 1 ∧
      (adaptiveRouter .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1}).IsBounded 1 := by
  have hpi := OracleComp.isCostBounded_pi_sum
    (spec := fun _ : Unit => Unit) (cost := fun _ : Unit => (1 : ℕ))
    (programs := fun i : Fin 3 => if i = 0 then OracleComp.query () else pure ())
    (c := fun i : Fin 3 => if i = 0 then 1 else 0)
    (fun i => by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact OracleComp.IsCostBounded.query ()
      · simp only [hi, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ 0)
  rw [show (∑ i : Fin 3, if i = (0 : Fin 3) then 1 else 0) = 1 by decide] at hpi
  have hB : DistributedProtocol.distMachineBound
      (fun i : Fin 3 => if i = 0 then 1 else 0) 0 0 0 = 1 := rfl
  have hM1 := (distBiasInitProto 3 0 1 8).toMachine_isBounded_tight (κ := κ)
    (fun i => isQueryBounded_ite_unifFin i 0 7 (fun r => decide (r.val < 1)) false)
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hM2 := paddedBiasProto.toMachine_isBounded_tight (κ := κ)
    (fun i => isQueryBounded_ite_unifFin i 0 7 (fun r => (decide (r.val < 1), ())) (false, ()))
    (.pure _ 0) (fun _ _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hR := adaptiveRouter_isBounded .adaptive (paddedBiasProto.toAdaptive .nonErasing) κ {1} hM2
  rw [hB] at hM1 hR
  exact ⟨by decide, hpi, hM1, hR⟩

/-! ### 2. Private-coin-free external queries vs total-call `relayNetAdv` and `< 1` regime -/

private theorem biasInit_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo (((distBiasInitProto 3 0 1 8).initParty κ i).eval.map id)
      ((distBitProto 3 0 false).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  rw [PMF.map_id]
  dsimp only [distBiasInitProto, distBitProto]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    simpa using closeTo_biasCoin_false 1 8 (by decide) (by decide)
  · simp only [hi, ↓reduceIte, ENNReal.coe_zero]
    exact CloseTo.refl _

example (κ : ℕ) :
    CloseTo
        ((corruptRouter {1} ((distBiasInitProto 3 0 1 8).toMachine κ)).run
          (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
            (fun r => r.getD false) <$> ProbOracleComp.query
              (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
              (.inl (0, ())))).eval
        ((corruptRouter {1} ((distBitProto 3 0 false).toMachine κ)).run
          (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
            (fun r => r.getD false) <$> ProbOracleComp.query
              (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
              (.inl (0, ())))).eval
        ((1 : ℝ≥0∞) / 8) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (distBiasInitProto 3 0 1 8).toProtocol)
        (ucDummyGame (distBitProto 3 0 false).toProtocol)
        (fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
          OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) := by
  have hN0 : ∀ κ', CloseTo (((distBiasInitProto 3 0 1 8).initNet κ').eval.map (id : Unit → Unit))
      ((distBitProto 3 0 false).initNet κ').eval ((0 : ℝ≥0) : ℝ≥0∞) := fun _ => by
    simp [distBiasInitProto, distBitProto]
  have hIn0 : ∀ κ' i x ps ns, CloseTo
      ((((distBiasInitProto 3 0 1 8).onInput κ' i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (id : Bool → Bool) (id : Unit → Unit))))
      (((distBitProto 3 0 false).onInput κ' i x).run (ps, ns)).eval ((0 : ℝ≥0) : ℝ≥0∞) :=
    fun _ _ _ _ _ => by simp [distBiasInitProto, distBitProto, StateT.run]
  have hNet0 : ∀ κ' q ns, CloseTo
      ((((distBiasInitProto 3 0 1 8).onNet κ' q).run ns).eval.map (Prod.map id (id : Unit → Unit)))
      (((distBitProto 3 0 false).onNet κ' q).run ns).eval ((0 : ℝ≥0) : ℝ≥0∞) := fun _ _ _ => by
    simp [distBiasInitProto, distBitProto, StateT.run]
  have hq : (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun _ =>
      (fun r => r.getD false) <$> ProbOracleComp.query
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (.inl (0, ()))).IsQueryBounded 1 := by
    have h1 : (ProbOracleComp.sample
        (spec := protocolSpec 3 Unit Bool (RoutedNetQ 3 Unit Unit) (RoutedNetR Bool Unit))
        (ProbComp.unifFin 3)).IsQueryBounded 0 := ProbOracleComp.IsQueryBounded.sample _
    exact (h1.bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (by simp)
  have hrun := DistributedProtocol.closeTo_eval_corruptRouter_run_of_isQueryBounded
    (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id {1} κ (εN := 0) (ε := 0)
    (biasInit_party_close κ)
    (fun _ => by simp [distBiasInitProto, distBitProto])
    (fun _ _ _ _ => by
      simp only [distBiasInitProto, distBitProto, StateT.run, ProbComp.eval_pure, PMF.pure_map,
        Prod.map_apply, id_eq]
      exact CloseTo.refl _)
    (fun _ _ => by
      simp only [distBiasInitProto, distBitProto, StateT.run, ProbComp.eval_pure, PMF.pure_map]
      exact CloseTo.refl _) hq
  have hd := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close hN0 hIn0 hNet0
  have ha := DistributedProtocol.indistinguishableWithin_toProtocol_of_adversary
    (Resource := ULift ℕ) (distBiasInitProto 3 0 1 8) (distBitProto 3 0 false) id id relayNetAdv
    (qA := fun _ => 1) relayNetAdv_isBounded
    (Within := fun κ (r : ULift ℕ) (t : UCTest 3 Unit Bool Unit Unit) =>
      OracleComp.IsQueryBounded (t.env κ t.aux) r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    biasInit_party_close hN0 hIn0 hNet0
  have hsumE : (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 8 := by simp [Fin.sum_univ_three]
  simp only [hsumE, add_zero, mul_zero] at hrun
  refine ⟨hrun, fun κ' r t hW => ?_, fun κ' r t hW => ?_⟩
  · simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] using
      hd κ' r t hW
  · simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero, mul_zero] using
      ha κ' r t hW

example :
    Game.advantage
        (ucDummyGame (noisyStepProto 3 0).toProtocol ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
        (ucDummyGame (distBitProto 3 0 false).toProtocol ⟨{1}, distHonestProbeEnv 0, []⟩ 0) ≤
        (7 : ℝ≥0) / 32 ∧
      (7 : ℝ≥0) / 32 < 1 := by
  have hNoise := DistributedProtocol.indistinguishableWithin_toProtocol_dummy
    (Resource := ℕ) (noisyStepProto 3 0) (distBitProto 3 0 false) id (fun _ => ())
    (Within := fun κ q (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
    (qZ := fun _ q => q) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0)
    (εN := fun _ => (1 : ℝ≥0) / 16) (ε := fun _ => (1 : ℝ≥0) / 32)
    (fun _ i => by
      dsimp only [noisyStepProto, distBitProto]; rw [PMF.map_id]
      by_cases hi : i = 0
      · simpa [hi] using closeTo_biasCoin_false 1 8 (by decide) (by decide)
      · simp [hi])
    (fun _ => by
      dsimp only [noisyStepProto, distBitProto]
      simpa [PMF.pure_map] using
        (closeTo_biasCoin_false 1 16 (by decide) (by decide)).map (fun _ => ()))
    (fun _ _ _ (ps : Bool) (ns : Bool) => by
      dsimp only [noisyStepProto, distBitProto, StateT.run, Prod.map, Function.comp_def]
      have h32 := (closeTo_biasCoin_false 1 32 (by decide) (by decide)).map
        (fun b : Bool => (some (ps || b), (ps, ())))
      simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
        PMF.map_comp, Function.comp_def, Prod.map, Bool.or_false, id_eq] using h32)
    (fun _ _ (ns : Bool) => by
      have h0 : CloseTo
          (((((noisyStepProto 3 0).onNet 0 ()).run ns).eval.map (Prod.map id (fun _ => ()))) :
            PMF (Unit × Unit))
          (PMF.pure ((), ())) 0 := by
        simp only [noisyStepProto, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.bind_const, PMF.pure_map, Prod.map_apply, id_eq]
        exact CloseTo.refl _
      exact CloseTo.mono h0 zero_le)
  have hStep : (Finset.univ.sum fun i : Fin 3 => if i = 0 then (1 : ℝ≥0) / 8 else 0) +
      (1 : ℝ≥0) / 16 + (1 : ℕ) * ((1 : ℝ≥0) / 32) = (7 : ℝ≥0) / 32 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_one, one_mul]
    norm_num
  exact ⟨hStep ▸ hNoise 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)), by norm_num⟩

/-! ### 3. Snapshot-adaptive `< 1` closeness across distinct state types -/

private theorem paddedBias_party_close (κ : ℕ) (i : Fin 3) :
    CloseTo ((paddedBiasProto.initParty κ i).eval.map (Prod.fst : Bool × Unit → Bool))
      ((distCorruptFlipProto 3).initParty κ i).eval
      (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞) := by
  dsimp only [paddedBiasProto, distCorruptFlipProto]
  by_cases hi : i = 0
  · simpa [hi, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.map_comp, Function.comp_def] using closeTo_biasCoin_false 1 8 (by decide) (by decide)
  · simp [hi]

example (mode : CorruptionMode) (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    CloseTo
        ((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).init.eval.map
          (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
            (Prod.fst : Unit × Bool → Unit)))
        (adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).init.eval
        ((1 : ℝ≥0∞) / 8) ∧
      CloseTo
        ((Machine.closeEval
          (((adaptiveRouter mode (paddedBiasProto.toAdaptive mem) κ {1}).handle
              (.inr (.corrupt 0))).run
            { inner := { parties := fun _ => (false, ()), net := ((), true) }
              corrupted := {1}, trace := fun _ => [(false, ())] })).map
          (Prod.map (mapAdaptiveResp (n := 3) (In := Unit) (Out := Bool) (NetQ := Unit)
              (NetR := Unit) (Prod.fst : Bool × Unit → Bool) (.inr (.corrupt 0)))
            (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
              (Prod.fst : Unit × Bool → Unit))))
        (Machine.closeEval
          (((adaptiveRouter mode ((distCorruptFlipProto 3).toAdaptive mem) κ {1}).handle
              (.inr (.corrupt 0))).run
            (DistributedState.mapRouter (Prod.fst : Bool × Unit → Bool)
              (Prod.fst : Unit × Bool → Unit)
              { inner := { parties := fun _ => (false, ()), net := ((), true) }
                corrupted := {1}, trace := fun _ => [(false, ())] })))
        0 ∧
      CloseTo
        (adaptiveExec mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1}))
          (distCorruptQueryEnv 0) κ z).eval
        (adaptiveExec mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit)
          (distCorruptQueryEnv 0) κ z).eval
        ((1 : ℝ≥0∞) / 8) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => {1}) Unit Unit))
        (adaptiveWorld mode (paddedBiasProto.toAdaptive mem)
          (mapViewSim (Prod.fst : Bool × Unit → Bool) (fun _ => {1})))
        (fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
          (t.env κ t.aux).IsQueryBounded r.down)
        (fun _ _ => (1 : ℝ≥0) / 8) ∧
      AdaptiveEmulatesDummyWithin mode ((distCorruptFlipProto 3).toAdaptive mem)
        (paddedBiasProto.toAdaptive mem) 1 (fun _ _ => (1 : ℝ≥0) / 8) := by
  have hN : ∀ κ', CloseTo ((paddedBiasProto.initNet κ').eval.map (Prod.fst : Unit × Bool → Unit))
      ((distCorruptFlipProto 3).initNet κ').eval 0 := fun _ => by
    simp [paddedBiasProto, distCorruptFlipProto]
  have hIn : ∀ κ' i x ps ns, CloseTo
      (((paddedBiasProto.onInput κ' i x).run (ps, ns)).eval.map
        (Prod.map id (Prod.map (Prod.fst : Bool × Unit → Bool) (Prod.fst : Unit × Bool → Unit))))
      (((distCorruptFlipProto 3).onInput κ' i x).run (ps.1, ns.1)).eval 0 :=
    fun _ _ _ (ps : Bool × Unit) (ns : Unit × Bool) => by
      simp only [paddedBiasProto, distCorruptFlipProto, StateT.run, ProbComp.eval_pure,
        PMF.pure_map, Prod.map_apply, id_eq]
      exact CloseTo.refl _
  have hNet : ∀ κ' q ns, CloseTo
      (((paddedBiasProto.onNet κ' q).run ns).eval.map
        (Prod.map id (Prod.fst : Unit × Bool → Unit)))
      (((distCorruptFlipProto 3).onNet κ' q).run ns.1).eval 0 := fun _ _ _ => by
    simp [paddedBiasProto, distCorruptFlipProto, StateT.run]
  have hinit := DistributedProtocol.closeTo_adaptiveRouter_init
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (paddedBias_party_close κ) (hN κ)
  have hstep := DistributedProtocol.closeTo_closeEval_adaptiveRouter_handle
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem κ {1}
    (fun _ _ => rfl) (hIn κ) (hNet κ) (.inr (.corrupt 0))
    { inner := { parties := fun _ => (false, ()), net := ((), true) }
      corrupted := {1}, trace := fun _ => [(false, ())] }
  have hexec := DistributedProtocol.closeTo_eval_adaptiveExec_mapViewSim
    paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem (fun _ => {1}) κ
    (fun _ _ => rfl) (paddedBias_party_close κ) (hN κ) (hIn κ) (hNet κ)
    (distCorruptQueryEnv 0) z ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
  have hind := DistributedProtocol.indistinguishableWithin_toAdaptive_mapViewSim
    (Resource := ULift ℕ) paddedBiasProto (distCorruptFlipProto 3) Prod.fst Prod.fst mode mem
    (fun _ => {1})
    (Within := fun κ (r : ULift ℕ) (t : AdaptiveTest 3 Unit Bool _ _) =>
      (t.env κ t.aux).IsQueryBounded r.down)
    (qZ := fun _ r => r.down) (fun _ _ _ hW => hW)
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) paddedBias_party_close hN hIn hNet
  have hemu := DistributedProtocol.adaptiveEmulatesDummyWithin_toAdaptive
    (distCorruptFlipProto 3) paddedBiasProto Prod.fst Prod.fst mode mem
    (εP := fun _ i => if i = 0 then (1 : ℝ≥0) / 8 else 0) (εN := fun _ => 0) (ε := fun _ => 0)
    (fun _ _ _ => rfl) paddedBias_party_close hN hIn hNet
  have hsumN (m : ℝ≥0) : (∑ i : Fin 3, if i = 0 then (1 : ℝ≥0) / 8 else 0) + 0 + m * 0 =
      (1 : ℝ≥0) / 8 := by simp
  have hsumE : (∑ i : Fin 3, (((if i = 0 then (1 : ℝ≥0) / 8 else 0) : ℝ≥0) : ℝ≥0∞)) =
      (1 : ℝ≥0∞) / 8 := by simp [Fin.sum_univ_three]
  simp only [hsumE, add_zero, mul_zero] at hinit hexec
  refine ⟨hinit, hstep, hexec, fun κ' r t hW => ?_, fun C₀ => ?_⟩
  · exact hsumN _ ▸ hind κ' r t hW
  · rcases hemu C₀ with ⟨S, hS, hAdv⟩
    exact ⟨S, hS, fun Z pZ hZ κ' z' => hsumN _ ▸ hAdv Z pZ hZ κ' z'⟩

/-! ### 4. Sharpness, corruption-boundary, and `onCorrupt` separations (`not_of_lt`) -/

private theorem eval_exec_echo_honest {n : ℕ} {AdvQ AdvR : Type}
    (initP : Fin n → ProbComp Bool)
    (A : ExecAdversary n Unit Bool Unit Unit AdvQ AdvR) (C : Finset (Fin n)) (i₀ : Fin n)
    (κ : ℕ) (z : List Bool) :
    let P : DistributedProtocol n Unit Bool Unit Unit :=
      { PartyState := Bool, NetState := Unit, initParty := fun _ => initP,
        initNet := fun _ => pure (),
        onInput := fun _ _ _ => fun (ps, ns) => pure (some ps, (ps, ns)),
        onNet := fun _ _ => fun ns => pure ((), ns) }
    (exec P.toProtocol A C (distHonestProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure false else (initP i₀).eval := by
  intro P
  rw [exec_eq_exec_dummy, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hlink : (absorbAdversary C A (distHonestProbeEnv i₀) κ z) =
      ProbOracleComp.sample (A κ C).init >>= fun _ =>
        (fun r => r.getD false) <$> ProbOracleComp.query
          (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
          (.inl (i₀, ())) := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, distHonestProbeEnv]
    refine bind_congr fun sA => ?_
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (fun r : Option Bool => r.getD false) id <$>
      ((fun a => (a, sA)) <$> ProbOracleComp.query
        (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
        (.inl (i₀, ())))) = _
    rw [Functor.map_map, Functor.map_map]; rfl
  rw [hlink]
  have hrun (s : (corruptRouter C (P.toMachine κ)).State) :
      (Machine.closeEval ((corruptRouter C (P.toMachine κ)).runFrom
        (ProbOracleComp.sample (A κ C).init >>= fun _ =>
          (fun r => r.getD false) <$> ProbOracleComp.query
            (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
            (.inl (i₀, ()))) s)).map Prod.fst =
      PMF.pure (if i₀ ∈ C then false else s.parties i₀) := by
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind,
      Machine.closeEval_sample, PMF.map_bind]
    have hq : (Machine.closeEval ((corruptRouter C (P.toMachine κ)).runFrom
        ((fun r => r.getD false) <$> ProbOracleComp.query
          (spec := protocolSpec n Unit Bool (RoutedNetQ n Unit Unit) (RoutedNetR Bool Unit))
          (.inl (i₀, ()))) s)).map Prod.fst =
        PMF.pure (if i₀ ∈ C then false else s.parties i₀) := by
      rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
      by_cases hi : i₀ ∈ C
      · rw [corruptRouter_handle_inl_of_mem C _ hi]
        dsimp only [StateT.run]
        erw [Machine.closeEval_pure, PMF.pure_map]; simp only [hi, ↓reduceIte]; rfl
      · rw [corruptRouter_handle_inl_of_notMem C _ hi]
        dsimp only [P, DistributedProtocol.toMachine, StateT.run]
        simp only [ProbOracleComp.sample_pure]
        erw [Machine.closeEval_pure, PMF.pure_map]; simp only [hi, ↓reduceIte]; rfl
    simp only [hq, PMF.bind_const]
  refine (congrArg (PMF.bind _) (funext hrun)).trans ?_
  dsimp only [corruptRouter, DistributedProtocol.toProtocol, P, DistributedProtocol.toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pi_eq_piFin]
  by_cases hi : i₀ ∈ C
  · simp only [hi, ↓reduceIte, PMF.bind_const]
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_pure_comp (fun v : Fin n → Bool => v i₀) _).symm.trans
      (PMF.piFin_map_eval (fun i => (initP i).eval) i₀)

private theorem eval_exec_distBitProto_corrupt_dummy {n : ℕ} (i₀ : Fin n) (b : Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (distBitProto n i₀ b).toProtocol (dummyAdversary n _ _) C
      (distCorruptProbeEnv i₀) κ z).eval =
      if i₀ ∈ C then PMF.pure b else PMF.pure false := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [distCorruptProbeEnv]
  have hstep (s : (corruptRouter C ((distBitProto n i₀ b).toMachine κ)).State) :
      (Machine.closeEval ((corruptRouter C ((distBitProto n i₀ b).toMachine κ)).runFrom
        ((fun r => match r with | .inl (some v) => v | _ => false) <$>
          ProbOracleComp.query (.inr (.inl (i₀, ())))) s)).map Prod.fst =
      PMF.pure (if i₀ ∈ C then s.parties i₀ else false) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    by_cases hi : i₀ ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      dsimp only [distBitProto, DistributedProtocol.toMachine, StateT.map, Functor.map, StateT.run]
      simp only [hi, ↓reduceIte, ProbOracleComp.sample_pure, bind_pure_comp, Functor.map_map]
      erw [Machine.closeEval_pure, PMF.pure_map]; rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      dsimp only [StateT.run]
      erw [Machine.closeEval_pure, PMF.pure_map]; simp [hi]
  refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
  dsimp only [corruptRouter, DistributedProtocol.toProtocol, distBitProto,
    DistributedProtocol.toMachine]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_pi_eq_piFin]
  by_cases hi : i₀ ∈ C
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_pure_comp (fun v : Fin n → Bool => v i₀) _).trans
      (by simpa only [↓reduceIte] using
        PMF.piFin_map_eval (fun i : Fin n => PMF.pure (if i = i₀ then b else false)) i₀)
  · simp only [hi, ↓reduceIte, PMF.bind_const]

private theorem applyInitialCorruptions_empty {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR) (mem : PartyMemory) (κ : ℕ)
    (s : DistributedState n P.PartyState P.NetState) :
    (P.toAdaptive mem).applyInitialCorruptions κ ∅ s = s := by
  have hfold : ∀ (l : List (Fin n)) (s : ((P.toAdaptive mem).machine κ).State),
      l.foldl (fun acc i => if i ∈ (∅ : Finset (Fin n)) then
        (P.toAdaptive mem).onCorrupt κ i acc else acc) s = s := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro s; rw [List.foldl_cons]; simp only [Finset.notMem_empty, ↓reduceIte]; exact ih s
  exact hfold (List.finRange n) s

private theorem eval_adaptiveExec_corruptQuery_on {n : ℕ} (i₀ : Fin n) (mem : PartyMemory)
    (initP : Fin n → Bool) (hinit : initP i₀ = false) (onC : Bool → Bool) (κ : ℕ) (z : List Bool) :
    let P : DistributedProtocol n Unit Bool Unit Unit :=
      { PartyState := Bool, NetState := Unit, initParty := fun _ i => pure (initP i),
        initNet := fun _ => pure (),
        onInput := fun _ _ _ => fun (ps, ns) => pure (some ps, (ps, ns)),
        onNet := fun _ _ => fun ns => pure ((), ns),
        onCorrupt := fun _ _ => onC }
    (adaptiveExec .adaptive (P.toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv i₀) κ z).eval = PMF.pure (onC false) := by
  intro P
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [distCorruptQueryEnv]
  have hpi : (PMF.piFin fun i : Fin n => PMF.pure (initP i)) = PMF.pure initP := by
    ext v; rw [PMF.piFin_apply, PMF.pure_apply]
    by_cases hv : v = initP
    · subst hv; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      simp only [hv, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [PMF.pure_apply, hi]
  let s₀ : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State :=
    AdaptiveRouterState.mk (DistributedState.mk initP ()) ∅ (fun i => [initP i])
  have hinit_eval : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).init.eval = PMF.pure s₀ := by
    have h0 := applyInitialCorruptions_empty P mem κ (DistributedState.mk initP ())
    dsimp only [adaptiveRouter, DistributedProtocol.toAdaptive, P, DistributedProtocol.toMachine]
      at h0 ⊢
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbComp.eval_pi_eq_piFin, hpi]
    rw [h0]; rfl
  have hstep (s : (adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).State)
      (hinner : s.inner = DistributedState.mk initP ()) (hc : s.corrupted = ∅) :
      (Machine.closeEval ((adaptiveRouter .adaptive (P.toAdaptive mem) κ ∅).runFrom
        (ProbOracleComp.query (spec := adaptiveProtocolSpec n Unit Bool Unit Unit P.PartyState)
          (Sum.inr (AdaptiveNetQ.corrupt i₀))) s)).map Prod.fst =
        PMF.pure (.corrupt (some
          { current := onC false,
            history := if mem = .nonErasing then some (s.trace i₀) else none })) := by
    have hc' : i₀ ∉ s.corrupted := by simp [hc]
    have hs : s.inner.parties i₀ = false := by rw [hinner]; exact hinit
    rw [Machine.runFrom_query]
    dsimp only [adaptiveRouter, AdaptiveProtocol.corruptionReport,
      DistributedProtocol.toAdaptive, StateT.run, P]
    simp only [hc', ↓reduceIte, hs]
    erw [Machine.closeEval_pure, PMF.pure_map]
    simp only [Function.update_self]
  erw [hinit_eval, PMF.pure_bind]
  have hfst : ∀ {α β γ : Type} (f : α → γ),
      Prod.fst ∘ Prod.map f (id : β → β) = f ∘ Prod.fst := fun _ => funext fun ⟨_, _⟩ => rfl
  rw [Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, hfst, ← PMF.map_comp]
  erw [hstep s₀ rfl rfl, PMF.pure_map]

example (κ : ℕ) (z : List Bool) :
    advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = 1 ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ q (t : UCTest 3 Unit Bool Unit Unit) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) ∧
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (distBitProto 3 1 true).toProtocol)
        (ucDummyGame (distBitProto 3 1 false).toProtocol)
        (fun κ q (t : UCTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hmem1 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
  have hHon (b : Bool) (i : Fin 3) (k z') :
      (exec (distBitProto 3 i b).toProtocol relayNetAdv {1} (distHonestProbeEnv i) k z').eval =
        if i ∈ ({1} : Finset (Fin 3)) then PMF.pure false else PMF.pure b := by
    simpa [distBitProto, ProbComp.eval_pure] using
      eval_exec_echo_honest (fun j : Fin 3 => pure (if j = i then b else false))
        relayNetAdv {1} i k z'
  have hAdvHon0 (k z') :
      advantage (distBitProto 3 0 true).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) k z' = 1 := by
    rw [advantage, hHon, hHon]; simp [hnot0, Game.advantage, Game.succProbability]
  have hAdvHon1 : advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
      relayNetAdv relayNetAdv {1} (distHonestProbeEnv 1) κ z = 0 := by
    rw [advantage, hHon, hHon]; simp [hmem1]
  have hAdvCor1 (k z') :
      advantage (distBitProto 3 1 true).toProtocol (distBitProto 3 1 false).toProtocol
        (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1} (distCorruptProbeEnv 1) k z' = 1 := by
    rw [advantage, eval_exec_distBitProto_corrupt_dummy, eval_exec_distBitProto_corrupt_dummy]
    simp [hmem1, Game.advantage, Game.succProbability]
  have hlt1 : ((1 : ℝ≥0) / 2) < Game.advantage
      (ucGame (distBitProto 3 0 true).toProtocol relayNetAdv ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv
        ⟨{1}, distHonestProbeEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 0 true).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [hAdvHon0 0 []]; norm_num
  have hlt2 : ((1 : ℝ≥0) / 2) < Game.advantage
      (ucDummyGame (distBitProto 3 1 true).toProtocol ⟨{1}, distCorruptProbeEnv 1, []⟩ 0)
      (ucDummyGame (distBitProto 3 1 false).toProtocol ⟨{1}, distCorruptProbeEnv 1, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < advantage (distBitProto 3 1 true).toProtocol
      (distBitProto 3 1 false).toProtocol (dummyAdversary 3 _ _) (dummyAdversary 3 _ _) {1}
      (distCorruptProbeEnv 1) 0 []
    rw [hAdvCor1 0 []]; norm_num
  exact ⟨hAdvHon0 κ z, hAdvHon1,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt1,
    hAdvCor1 κ z,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distCorruptProbeEnv 1, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt2⟩

example (κ : ℕ) (z : List Bool) :
    advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) κ z = (1 : ℝ≥0) / 8 ∧
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 2) κ z).eval = PMF.pure false ∧
      ¬ Game.IndistinguishableWithin
        (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv)
        (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv)
        (fun κ q (t : UCTest 3 Unit Bool Unit Unit) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 16) := by
  have hnot0 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hnot2 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hne20 : (2 : Fin 3) ≠ 0 := by decide
  have hHon0 (k z') :
      (exec (distBitProto 3 0 false).toProtocol relayNetAdv {1} (distHonestProbeEnv 0) k z').eval =
        PMF.pure false := by
    simpa [hnot0, distBitProto, ProbComp.eval_pure] using
      eval_exec_echo_honest (fun j : Fin 3 => pure (if j = 0 then false else false))
        relayNetAdv {1} 0 k z'
  have hBias0 (k z') :
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
          (distHonestProbeEnv 0) k z').eval true = (1 : ℝ≥0∞) / 8 := by
    have h := eval_exec_echo_honest (fun i => (distBiasInitProto 3 0 1 8).initParty k i)
      relayNetAdv {1} 0 k z'
    change (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 0) k z').eval = _ at h
    rw [h]; dsimp only [distBiasInitProto]; simp only [hnot0, ↓reduceIte]
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_biasCoin_true 1 8 (by decide) (by decide)
  have hAdvBias (k z') :
      advantage (distBiasInitProto 3 0 1 8).toProtocol (distBitProto 3 0 false).toProtocol
        relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) k z' = (1 : ℝ≥0) / 8 := by
    rw [advantage, hHon0 k z']
    simpa only [Nat.cast_one, Nat.cast_ofNat] using advantage_pmf_eq_of_true_pure_false
      (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
        (distHonestProbeEnv 0) k z').eval 1 8 (by simpa using hBias0 k z')
  have hIso : (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 2) κ z).eval = PMF.pure false := by
    have h := eval_exec_echo_honest (fun i => (distBiasInitProto 3 0 1 8).initParty κ i)
      relayNetAdv {1} 2 κ z
    change (exec (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv {1}
      (distHonestProbeEnv 2) κ z).eval = _ at h
    rw [h]; simp [hnot2, hne20, distBiasInitProto, ProbComp.eval_pure]
  have hlt : ((1 : ℝ≥0) / 16) < Game.advantage
      (ucGame (distBiasInitProto 3 0 1 8).toProtocol relayNetAdv ⟨{1}, distHonestProbeEnv 0, []⟩ 0)
      (ucGame (distBitProto 3 0 false).toProtocol relayNetAdv
        ⟨{1}, distHonestProbeEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 16) < advantage (distBiasInitProto 3 0 1 8).toProtocol
      (distBitProto 3 0 false).toProtocol relayNetAdv relayNetAdv {1} (distHonestProbeEnv 0) 0 []
    rw [hAdvBias 0 []]; norm_num
  exact ⟨hAdvBias κ z, hIso,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨{1}, distHonestProbeEnv 0, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt⟩

example (mem : PartyMemory) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static ((distCorruptFlipProto 3).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z =
      adaptiveExec .static ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z ∧
      adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
        ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        (distCorruptQueryEnv 0) κ z = 1 ∧
      ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (fun κ q (t : AdaptiveTest 3 Unit Bool _ _) => (t.env κ t.aux).IsQueryBounded q)
        (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hstat : adaptiveExec .static ((distCorruptFlipProto 3).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z =
      adaptiveExec .static ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) (distCorruptQueryEnv 0) κ z := by
    have hR : adaptiveRouter .static ((distCorruptFlipProto 3).toAdaptive mem) κ ∅ =
        adaptiveRouter .static ((distBitProto 3 0 false).toAdaptive mem) κ ∅ := by
      dsimp only [adaptiveRouter]; congr 1
    exact congrArg (fun R => ((liftAdaptiveAdversary _).comp R).run (distCorruptQueryEnv 0 κ z)) hR
  have h1 (k z') : adaptiveAdvantage .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
      ((distBitProto 3 0 false).toAdaptive mem)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      (distCorruptQueryEnv 0) k z' = 1 := by
    have he1 := eval_adaptiveExec_corruptQuery_on (0 : Fin 3) mem (fun _ => false) rfl (!·) k z'
    have he2 := eval_adaptiveExec_corruptQuery_on (0 : Fin 3) mem
      (fun i => if i = 0 then false else false) (by simp) id k z'
    dsimp only [adaptiveAdvantage]
    erw [he1, he2]
    simp [Game.advantage, Game.succProbability]
  have hlt : ((1 : ℝ≥0) / 2) < Game.advantage
      (adaptiveWorld .adaptive ((distCorruptFlipProto 3).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨distCorruptQueryEnv 0, []⟩ 0)
      (adaptiveWorld .adaptive ((distBitProto 3 0 false).toAdaptive mem)
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) ⟨distCorruptQueryEnv 0, []⟩ 0) := by
    change ((1 : ℝ≥0) / 2) < adaptiveAdvantage _ _ _ _ _ _ 0 []
    rw [h1 0 []]; norm_num
  exact ⟨hstat, h1 κ z,
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨distCorruptQueryEnv 0, []⟩
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) hlt⟩

end CslibFrontierTests.Crypto.UCDistributedConcreteBounds
