/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control multi-tape PTM runtime budgets and sharpness for concrete UC

Instantiates `CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity` with concrete finite-control
multi-tape probabilistic Turing-machine runtime budgets (`RuntimeBudget`):

* `RuntimeBudget`, `WithinEnvControlTime`, `WithinSamplerControlTime`, `WithinRuntime`: explicit
  `(tapes, states, steps)` `StageControlBudget`s for the lowered UC environment and auxiliary-input
  sampler, paired with `replyCap` and `auxLen`, monotonicity, and zero-state rejection.
* `exists_polyRuntimeSchedule`: uniform strict-PPT schedule extraction from `Environment.IsPPT`
  and `IsPPTOn encUnary encBits` for any polynomially bounded reply-cap floor.
* `exists_queryBounded_equiv_of_withinEnvControlTime`: concrete halting-step to query-bounded
  equivalent extraction (`≤ 2 * b.steps` total calls and `≤ b.steps` external oracle queries).
* `ConcreteProfile.ofRuntime`, `ConcreteWitness.toWitness_runtime`,
  `ConcreteEmulates.toEmulatesOn_runtime`: runtime-indexed profiles and asymptotic recovery.
* `exists_runtime_concreteWitness_sharpness`: parameterized `< 1` sharpness and input-reading
  non-vacuity witness refuting tighter `ConcreteWitness` bounds and asymptotic `Witness`.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model (`#6043`, `#11047`); no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed. Under pointwise `ConcreteWitness` over
`RuntimeBudget`, witness machines may vary with `(κ, b)` and `(tapes, states)` explicitly record
machine dimensions (`#5285`), while asymptotic recovery quantifies over uniform
`RuntimeBudget.IsPolynomial` schedules with fixed `(tapes, states)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget`, `.Le`, `.IsPolynomial`: finite-control
  runtime budgets and polynomial schedules.
* `Cslib.Crypto.Protocols.UC.Computational.WithinEnvControlTime`, `.WithinSamplerControlTime`,
  `.WithinRuntime`: concrete finite-control halting-time admissibility predicates.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofRuntime`: `RuntimeBudget`-indexed
  profile constructor.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.exists_polyRuntimeSchedule`: uniform strict-PPT
  schedule extraction over `RuntimeBudget.IsPolynomial`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_queryBounded_equiv_of_withinEnvControlTime`:
  concrete halting-step to query-bounded equivalent extraction.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.toEmulatesOn_runtime`: concrete
  runtime-to-asymptotic recovery to `UC.Computational.Witness` and `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_runtime_concreteWitness_sharpness`: parameterized
  `< 1` sharpness and input-reading non-vacuity witness for concrete runtime UC emulation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC emulation and
  composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security and resource-mapping reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Finite-control multi-tape PTM runtime budgets (`RuntimeBudget`) -/

/-- Concrete finite-control runtime budget for a UC environment–sampler pair `(Z, draw)` at one
security parameter `κ`. -/
structure RuntimeBudget where
  /-- Finite-control oracle-PTM budget `(tapes, states, steps)` for the lowered environment `Z`. -/
  env : StageControlBudget
  /-- Finite-control closed-PTM budget `(tapes, states, steps)` for the sampler `draw`. -/
  sampler : StageControlBudget
  /-- Reply-prefix truncation cap `EnvParam.replyBound` covered by `env.steps`. -/
  replyCap : ℕ
  /-- Upper bound on auxiliary-input word lengths emitted by `draw κ`. -/
  auxLen : ℕ
  deriving DecidableEq

/-- Componentwise ordering on concrete UC runtime budgets. -/
@[expose] def RuntimeBudget.Le (a b : RuntimeBudget) : Prop :=
  a.env.Le b.env ∧ a.sampler.Le b.sampler ∧ a.replyCap ≤ b.replyCap ∧ a.auxLen ≤ b.auxLen

/-- A schedule `budget : ℕ → RuntimeBudget` is polynomial when `env` and `sampler` satisfy
`StageControlBudget.IsPolynomial`, and `replyCap` and `auxLen` are polynomially bounded. -/
structure RuntimeBudget.IsPolynomial (budget : ℕ → RuntimeBudget) : Prop where
  /-- Environment finite-control budget is polynomial. -/
  env_poly : StageControlBudget.IsPolynomial fun κ => (budget κ).env
  /-- Sampler finite-control budget is polynomial. -/
  sampler_poly : StageControlBudget.IsPolynomial fun κ => (budget κ).sampler
  /-- Reply-prefix truncation cap is polynomially bounded. -/
  replyCap_poly : PolynomiallyBounded fun κ => (budget κ).replyCap
  /-- Auxiliary-input word length bound is polynomially bounded. -/
  auxLen_poly : PolynomiallyBounded fun κ => (budget κ).auxLen

/-- Concrete finite-control halting-time admissibility for a UC environment `Z` at `(κ, replyCap,
auxLen, b)`: one finite-control oracle `MultiTapePTM` using at most `b.tapes` work tapes and
`b.states` control states realizes lowered `Z` on `encEnvParam` with some halting schedule `T`
satisfying `T ⟨κ, rc, z⟩ ≤ b.steps` for all `rc ≤ replyCap` and `z.length ≤ auxLen`.

As in `Game.WithinControlTimeUpTo`, `(b.tapes, b.states)` explicitly record machine dimensions
(`#5285`), while asymptotic recovery quantifies over uniform `RuntimeBudget.IsPolynomial` schedules
with fixed `(tapes, states)`. -/
@[expose] def WithinEnvControlTime {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ replyCap auxLen : ℕ) (b : StageControlBudget) (Z : Environment n I O Q R) : Prop :=
  ∃ (T : EnvParam → ℕ) (k : ℕ) (Control : Type) (_ : Finite Control)
    (M : Turing.MultiTapePTM k Bool Control (WordInterface.exec party control).Channel),
    k ≤ b.tapes ∧ Nat.card Control ≤ b.states ∧
    (∀ rc ≤ replyCap, ∀ z : List Bool, z.length ≤ auxLen → T ⟨κ, rc, z⟩ ≤ b.steps) ∧
    ∀ e (State : Type)
      (oracle : (WordInterface.exec party control).Channel × List Bool →
        StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle
        (encBool <$> ProbOracleComp.lowerWith (WordInterface.exec party control) e.replyBound
          (Z e.secParam e.aux)) s =
        ProbOracleComp.runWith oracle (M.runOracle (T e) (encEnvParam e)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (M.runOracleConfigFrom (T e) (M.initialConfig (encEnvParam e))) s).support,
        final.1.tapes.state = none

/-- Concrete finite-control halting-time admissibility for an auxiliary-input sampler `draw` at
`(κ, b)`: one finite-control closed `MultiTapePTM` using at most `b.tapes` work tapes and
`b.states` control states realizes `draw` on `encUnary` within a halting schedule `T` satisfying
`T κ ≤ b.steps`. -/
@[expose] def WithinSamplerControlTime (κ : ℕ) (b : StageControlBudget) (draw : Sampler) : Prop :=
  ∃ T : ℕ → ℕ, T κ ≤ b.steps ∧
    ComputesInControlTimeOn encUnary encBits b.tapes b.states T draw

/-- Joint concrete finite-control runtime admissibility for a UC environment–sampler pair
`(Z, draw)` at `(κ, b)`. -/
@[expose] def WithinRuntime {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ : ℕ) (b : RuntimeBudget) (Z : Environment n I O Q R) (draw : Sampler) : Prop :=
  WithinEnvControlTime party control κ b.replyCap b.auxLen b.env Z ∧
    WithinSamplerControlTime κ b.sampler draw ∧
    WithinAuxLen κ b.auxLen draw

/-- Monotonicity of `WithinEnvControlTime`: covariant in `b : StageControlBudget` and contravariant
in `replyCap` and `auxLen`. -/
theorem WithinEnvControlTime.mono {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ replyCap₁ replyCap₂ auxLen₁ auxLen₂ : ℕ} {b₁ b₂ : StageControlBudget}
    {Z : Environment n I O Q R}
    (h : WithinEnvControlTime party control κ replyCap₁ auxLen₁ b₁ Z)
    (hb : b₁.Le b₂) (hrc : replyCap₂ ≤ replyCap₁) (haux : auxLen₂ ≤ auxLen₁) :
    WithinEnvControlTime party control κ replyCap₂ auxLen₂ b₂ Z := by
  obtain ⟨T, k, Control, hfin, M, hk, hcard, hT, hM⟩ := h
  exact ⟨T, k, Control, hfin, M, hk.trans hb.1, hcard.trans hb.2.1,
    fun rc hrc' z hz => (hT rc (hrc'.trans hrc) z (hz.trans haux)).trans hb.2.2, hM⟩

/-- Zero control states cannot satisfy `WithinEnvControlTime`. -/
theorem not_withinEnvControlTime_zero_states {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ replyCap auxLen tapes steps : ℕ} {Z : Environment n I O Q R} :
    ¬ WithinEnvControlTime party control κ replyCap auxLen ⟨tapes, 0, steps⟩ Z := by
  rintro ⟨_, _, Control, _, M, _, hcard, _, _⟩
  have : Nonempty Control := ⟨M.initial⟩
  have hpos : 0 < Nat.card Control := Nat.card_pos
  dsimp only at hcard
  omega

/-- Enlarging the `StageControlBudget` componentwise preserves `WithinSamplerControlTime`. -/
theorem WithinSamplerControlTime.mono {κ : ℕ} {b₁ b₂ : StageControlBudget} {draw : Sampler}
    (h : WithinSamplerControlTime κ b₁ draw) (hb : b₁.Le b₂) :
    WithinSamplerControlTime κ b₂ draw := by
  obtain ⟨T, hT, hctrl⟩ := h
  exact ⟨T, hT.trans hb.2.2, hctrl.mono hb.1 hb.2.1 fun _ => le_rfl⟩

/-- Zero control states cannot satisfy `WithinSamplerControlTime`. -/
theorem not_withinSamplerControlTime_zero_states {κ tapes steps : ℕ} {draw : Sampler} :
    ¬ WithinSamplerControlTime κ ⟨tapes, 0, steps⟩ draw := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- Monotonicity of `WithinRuntime` when enlarging `env` and `sampler` budgets at fixed `auxLen`
and non-increasing `replyCap`. -/
theorem WithinRuntime.mono {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ : ℕ} {b₁ b₂ : RuntimeBudget} {Z : Environment n I O Q R} {draw : Sampler}
    (h : WithinRuntime party control κ b₁ Z draw)
    (henv : b₁.env.Le b₂.env) (hsamp : b₁.sampler.Le b₂.sampler)
    (hrc : b₂.replyCap ≤ b₁.replyCap) (haux : b₁.auxLen = b₂.auxLen) :
    WithinRuntime party control κ b₂ Z draw :=
  ⟨h.1.mono henv hrc haux.symm.le, h.2.1.mono hsamp, haux ▸ h.2.2⟩

/-- **Uniform strict-PPT runtime schedule extraction:** every strict-PPT environment `Z` and
strict-PPT auxiliary-input sampler `draw`, paired with any polynomially bounded reply-cap schedule
`cap`, admit a `RuntimeBudget.IsPolynomial` schedule satisfying `cap κ ≤ (budget κ).replyCap` and
`WithinRuntime` at every security parameter `κ`. -/
theorem exists_polyRuntimeSchedule {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {Z : Environment n I O Q R} {draw : Sampler}
    (hZ : Z.IsPPT party control) (hdraw : IsPPTOn encUnary encBits draw)
    (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime party control κ (budget κ) Z draw) := by
  obtain ⟨tS, htS, kS, StateS, hfinS, MS, hMS⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdraw
  obtain ⟨cS, dS, hleS⟩ := htS.exists_le
  let TS : ℕ → ℕ := fun κ => cS * (κ + 1) ^ dS
  have hTS_poly : PolynomiallyBounded TS :=
    (PolynomiallyBounded.const cS).mul ((PolynomiallyBounded.id.add (.const 1)).pow dS)
  have hS_ctrl : ComputesInControlTimeOn encUnary encBits kS (Nat.card StateS) tS draw :=
    ⟨kS, StateS, hfinS, MS, le_rfl, le_rfl, hMS⟩
  have hS_comp : ComputesInTimeOn encUnary encBits tS draw := hS_ctrl.computesInTimeOn
  obtain ⟨tZ, htZ, _, kZ, ControlZ, hfinZ, MZ, hMZ⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ
  obtain ⟨cZ, dZ, hleZ⟩ := htZ.exists_le
  let TZ : ℕ → ℕ := fun κ => cZ * (2 * κ + 2 * cap κ + TS κ + 3) ^ dZ
  have hTZ_poly : PolynomiallyBounded TZ :=
    (PolynomiallyBounded.const cZ).mul
      ((((((PolynomiallyBounded.const 2).mul .id).add
        ((PolynomiallyBounded.const 2).mul hcap)).add hTS_poly).add (.const 3)).pow dZ)
  let budget : ℕ → RuntimeBudget := fun κ =>
    ⟨⟨kZ, Nat.card ControlZ, TZ κ⟩, ⟨kS, Nat.card StateS, TS κ⟩, cap κ, TS κ⟩
  refine ⟨budget, ⟨⟨fun _ => rfl, fun _ => rfl, hTZ_poly⟩,
    ⟨fun _ => rfl, fun _ => rfl, hTS_poly⟩, hcap, hTS_poly⟩, fun _ => le_rfl, fun κ => ?_⟩
  have htS_le : tS κ ≤ TS κ := by
    simpa only [TS, encUnary_apply, List.length_replicate] using hleS κ
  refine ⟨⟨tZ, kZ, ControlZ, hfinZ, MZ, le_rfl, le_rfl, fun rc hrc z hz => ?_, hMZ⟩,
    ⟨tS, htS_le, hS_ctrl⟩, fun z hz => (hS_comp.length_le κ hz).trans htS_le⟩
  have hlen : (encEnvParam ⟨κ, rc, z⟩).length + 1 ≤ 2 * κ + 2 * cap κ + TS κ + 3 := by
    have hrc' : rc ≤ cap κ := hrc
    have hz' : z.length ≤ TS κ := hz
    enc_len [encEnvParam_apply, encEnvParamFields]
  exact (hleZ ⟨κ, rc, z⟩).trans (Nat.mul_le_mul_left cZ (Nat.pow_le_pow_left hlen dZ))

/-! ### 2. Concrete halting-step to query-bounded reduction -/

private theorem runWith_lowerWith_of_inv {ι : Type} {E : ι → Type} {α σ : Type}
    (I : WordInterface E) {limit : ℕ} (oracle : (q : ι) → StateT σ PMF (E q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit ∧ inv x.2)
    (program : ProbOracleComp E α) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (program.lowerWith I limit) s =
      ProbOracleComp.runWith oracle program s := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.runWith_simulate_eta]
  have h := ProbOracleComp.runWith_map_state_of_invariant oracle
    (fun q state => ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery limit q) state)
    id inv (fun q s hs a s' hm => (hstep q s hs (a, s') hm).2) (fun q s hs => ?_) program s hs
  · simpa only [id_eq, Prod.mk.eta, Probability.PMF.map_id'] using h.symm
  · uc_norm [runWith_norm, WordInterface.lowerQuery, WordInterface.encodeOracle_eq_functionOracle,
      WordInterface.toOracleCodec, OracleCodec.functionOracle, I.decodeQuery_request, ↓reduceIte,
      show (⇑(I.reply q) <$> oracle q) s = (oracle q s).map (Prod.map (I.reply q) id) from rfl]
    refine (PMF.bind_pure _).symm.trans (PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hm => ?_)
    simp only [Function.comp_def, List.take_of_length_le (hstep q s hs (r, s') hm).1,
      I.decodeReply_reply]

private theorem isQueryBounded_ptm_runFrom {k : ℕ} {Control Op : Type} [DecidableEq Op]
    (M : MultiTapePTM k Bool Control Op) {inp : List Bool} (fuel : ℕ)
    (cfg : MultiTapeMachine.Config k Bool Control Op inp) :
    OracleComp.IsQueryBounded (M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op w => ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
      fuel cfg) (2 * fuel) := by
  induction fuel generalizing cfg with
  | zero =>
    rw [MultiTapePTM.runFrom_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ f ih =>
    rw [MultiTapePTM.runFrom_succ]
    cases cfg.tapes.state with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some ctrl =>
      refine ((Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform Bool)).bind
        (m := 1 + 2 * f) fun coin => ?_).mono (by omega)
      cases M.tr ctrl cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
      | step _ _ _ => exact (ih _).mono (by omega)
      | query _ _ => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind
          fun _ => ih _).mono (by omega)

private theorem isExtQueryBounded_ptm_runFrom {k : ℕ} {Control Op : Type} [DecidableEq Op]
    (M : MultiTapePTM k Bool Control Op) {inp : List Bool} (fuel : ℕ)
    (cfg : MultiTapeMachine.Config k Bool Control Op inp) :
    ProbOracleComp.IsQueryBounded (M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op w => ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
      fuel cfg) fuel := by
  induction fuel generalizing cfg with
  | zero =>
    rw [MultiTapePTM.runFrom_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ f ih =>
    rw [MultiTapePTM.runFrom_succ]
    cases cfg.tapes.state with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some ctrl =>
      have hcoin : ProbOracleComp.IsQueryBounded
          (ProbOracleComp.sample (spec := fun _ : Op × List Bool => List Bool)
            (ProbComp.uniform Bool)) 0 := by
        rw [ProbOracleComp.sample, ProbComp.uniform]
        have hq : OracleComp.IsCostBounded
            (spec := probOracleSpec fun _ : Op × List Bool => List Bool)
            (Sum.elim (fun _ => 0) (fun _ => 1)) (OracleComp.query (Sum.inl 1)) 0 :=
          (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
            (Sum.inl 1)).mono (by simp only [Sum.elim_inl, le_refl])
        exact (hq.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      refine (hcoin.bind (m := f + 1) fun coin => ?_).mono (by omega)
      cases M.tr ctrl cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
      | step _ _ _ => exact (ih _).mono (by omega)
      | query _ _ =>
        refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (Sum.inr _)).bind fun _ => ih _).mono ?_
        simp only [Sum.elim_inr]
        omega

/-- **Concrete runtime-to-query extraction:** if an environment `Z` satisfies
`WithinEnvControlTime party control κ replyCap auxLen b Z`, then for every reply cap
`rc ≤ replyCap`, there exists an environment `Z'` making at most `2 * b.steps` total calls
(oracle queries plus coin draws) and at most `b.steps` external oracle queries on every input,
whose output law against every stateful oracle preserving an invariant with reply lengths `≤ rc`
equals that of `Z κ z` for all `z.length ≤ auxLen`. -/
theorem exists_queryBounded_equiv_of_withinEnvControlTime
    {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ replyCap auxLen rc : ℕ} {b : StageControlBudget} {Z : Environment n I O Q R}
    (hZ : WithinEnvControlTime party control κ replyCap auxLen b Z)
    (hrc : rc ≤ replyCap) :
    ∃ Z' : Environment n I O Q R,
      (∀ κ' z', OracleComp.IsQueryBounded (Z' κ' z') (2 * b.steps)) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
      ∀ z, z.length ≤ auxLen →
        ∀ {σ : Type}
          (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
          (inv : σ → Prop),
          (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
            ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2) →
          ∀ s, inv s →
            (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
              (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst := by
  obtain ⟨T, k, Control, _, M, _, _, hTle, hM⟩ := hZ
  let iface := WordInterface.exec party control
  let lift (cw : iface.Channel × List Bool) : ProbOracleComp (execSpec n I O Q R) (List Bool) :=
    iface.reply (iface.decodeQuery cw.1 cw.2) <$>
      ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)
  let Z' : Environment n I O Q R := fun _ z => Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))
  refine ⟨Z', fun _ z => ?_, fun _ z => ?_, fun z hz σ oracle inv hstep s hs => ?_⟩
  · have hsimB : OracleComp.IsQueryBounded (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) (2 * b.steps) := by
      rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
      exact (isQueryBounded_ptm_runFrom M _ _).interpret fun
        | .inl m => OracleComp.IsCostBounded.query (Sum.inl m)
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hsimB
  · have hsimExt : ProbOracleComp.IsQueryBounded (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) b.steps := by
      rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
      refine (isExtQueryBounded_ptm_runFrom M _ _).interpret fun
        | .inl m => OracleComp.IsCostBounded.query (Sum.inl m)
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (Sum.inr _))
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hsimExt
  · have hsim : ProbOracleComp.runWith oracle (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) s =
        ProbOracleComp.runWith (iface.encodeOracle oracle)
          (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s := by
      uc_norm [runWith_norm, lift]
      congr 1
      funext ⟨ch, w⟩ t
      exact (iface.encodeOracle_apply oracle ch w t).symm
    obtain ⟨hlaw, hhalt⟩ := hM ⟨κ, rc, z⟩ σ (iface.encodeOracle oracle) s
    have hpad : ProbOracleComp.runWith (iface.encodeOracle oracle)
          (M.runOracle (T ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)) s =
        ProbOracleComp.runWith (iface.encodeOracle oracle)
          (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s := by
      rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted M (iface.encodeOracle oracle)
          (M.initialConfig (encEnvParam ⟨κ, rc, z⟩)) (hTle rc hrc z hz) s hhalt]
    change PMF.map Prod.fst (ProbOracleComp.runWith oracle (Z κ z) s) =
      PMF.map Prod.fst (ProbOracleComp.runWith oracle (Decoder.bool.decode <$>
        ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) s)
    rw [ProbOracleComp.runWith_map, hsim, ← hpad, ← hlaw]
    uc_norm [runWith_norm, Decoder.decode_enc]
    rw [runWith_lowerWith_of_inv iface oracle inv hstep (Z κ z) s hs]

/-! ### 3. Runtime-indexed `ConcreteProfile` and asymptotic recovery -/

section RuntimeProfile

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ NQ NR Q R : Type}

/-- Lift an asymptotic `UC.Computational.Profile` and reply-cap floor `minCap : ℕ → ℕ` into a
`RuntimeBudget`-indexed `ConcreteProfile`. -/
@[expose] def ConcreteProfile.ofRuntime
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) (minCap : ℕ → ℕ) :
    ConcreteProfile n I O NQ NR Q R RuntimeBudget where
  adversary := p.Eligible control
  tester κ b A C Z draw :=
    p.tester A C Z ∧ minCap κ ≤ b.replyCap ∧ WithinRuntime party control κ b Z draw

/-- **Concrete-to-asymptotic recovery for `RuntimeBudget` (`ConcreteWitness`):** lifts a
`ConcreteWitness` on `ConcreteProfile.ofRuntime` (with polynomially bounded reply-cap floor
`minCap₁`) to an asymptotic `UC.Computational.Witness`. -/
theorem ConcreteWitness.toWitness_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → RuntimeBudget → RuntimeBudget} {ε : ℕ → RuntimeBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (w : ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂) X F A S Φ ε)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    Witness party control p t X F A S :=
  w.toWitness RuntimeBudget.IsPolynomial id
    (fun _ _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ := exists_polyRuntimeSchedule hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- **Concrete-to-asymptotic recovery for `RuntimeBudget` (`ConcreteEmulates`):** lifts a
`ConcreteEmulates` on `ConcreteProfile.ofRuntime` to asymptotic `UC.Computational.EmulatesOn`. -/
theorem ConcreteEmulates.toEmulatesOn_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → RuntimeBudget → RuntimeBudget} {ε : ℕ → RuntimeBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (h : ConcreteEmulates (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂) X F Φ ε)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    EmulatesOn party control p t X F :=
  fun A hA => let ⟨S, w⟩ := h A hA; ⟨S, w.toWitness_runtime hcap hneg⟩

end RuntimeProfile

/-! ### 4. Parameterized `< 1` concrete runtime sharpness and non-vacuity witness -/

private def bitUnitPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def bitBoolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def bitPartyPort : WordPort (Fin 1 × Bool) (Option Bool) := WordPort.party bitBoolPort

private def bitNetPort : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort bitUnitPort

private def silentBitProto : Protocol 1 Bool Bool Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle := fun q s => match q with
    | .inl _ => pure (some false, s)
    | .inr _ => pure ((), s)
}

private noncomputable def dyadicBitProto (b num : ℕ) : Protocol 1 Bool Bool Unit Unit :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun q s => match q with
      | .inl (_, trigger) =>
        if trigger then do
          let bit ← ProbOracleComp.sample (ProbComp.sampleDyadicCoin (2 ^ (b - 1)) num)
          pure (some bit, s)
        else pure (some false, s)
      | .inr _ => pure ((), s)
  }

private def headBitEnv :
    Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) := fun _ z =>
  match z with
  | [] => pure false
  | bit :: _ => do
    let r ← queryParty (Out := Bool) (AdvQ := RoutedNetQ 1 Bool Unit)
      (AdvR := RoutedNetR Bool Unit) (0 : Fin 1) bit
    pure (r.getD false)

private theorem isOraclePPTOn_headBitQuery :
    let iface := WordInterface.exec bitPartyPort bitNetPort
    IsOraclePPTOn (Operation := iface.Channel) encEnvParam encBool fun e =>
      (fun r => (bitPartyPort.replyDecoder.decode r).getD false) <$>
        (iface.reply (.inl ((0 : Fin 1), e.aux.headD false)) <$>
          ProbOracleComp.lowerWith iface e.replyBound
            (ProbOracleComp.query (spec := execSpec 1 Bool Bool
              (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
              (.inl ((0 : Fin 1), e.aux.headD false)))) := by
  let iface := WordInterface.exec bitPartyPort bitNetPort
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    have h : ComputableInPolyTime (fun l : List Bool => l.headD false) encBits encBool := by
      have hhd : ComputableInPolyTime (fun l : List Bool => l.head?)
          encBits (encSilentOption encBool) := by
        realize_ppt
      exact (ComputableInPolyTime.optionGetDWithInput
        hhd (ComputableInPolyTime.const false)).of_enc_eq fun l => by cases l <;> rfl
    exact h.comp (by realize_ppt)
  have hcall := iface.isOraclePPTOn_lowerWith_query
    (input := encEnvParam)
    (query := fun e : EnvParam =>
      (Sum.inl ((0 : Fin 1), e.aux.headD false) : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit))
    (limit := fun e : EnvParam => e.replyBound)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => (Sum.inl () : iface.Channel))
        encEnvParam (encFinite iface.Channel)
      realize_ppt)
    (by
      change ComputableInPolyTime
        (fun e : EnvParam =>
          encProd (encFinEnum (Fin 1)) encBool ((0 : Fin 1), e.aux.headD false))
        encEnvParam encBits
      realize_ppt)
    (by realize_ppt)
  have hdec : ComputableInPolyTime
      (fun w : List Bool => (bitPartyPort.replyDecoder.decode w).getD false)
      encBits encBool := by
    have h1 := bitPartyPort.replyDecoder.computableInPolyTime
    have h2 : ComputableInPolyTime (fun o : Option Bool => o.getD false)
        bitPartyPort.reply encBool := by
      change ComputableInPolyTime (fun o : Option Bool => o.getD false)
        (encSilentOption encBool) encBool
      exact ComputableInPolyTime.optionGetDWithInput
        ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    exact h2.comp h1
  exact hcall.map hdec

private theorem isPPT_headBitEnv : headBitEnv.IsPPT bitPartyPort bitNetPort := by
  let iface := WordInterface.exec bitPartyPort bitNetPort
  have hcond : ComputableInPolyTime (fun e : EnvParam => e.aux.isEmpty) encEnvParam encBool := by
    have h : ComputableInPolyTime (fun l : List Bool => l.isEmpty) encBits encBool := by
      realize_ppt
    exact h.comp (by realize_ppt)
  refine (IsOraclePPTOn.cond hcond
    ((ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
      false).isPPTOn.isOraclePPTOn) isOraclePPTOn_headBitQuery).congr fun e State oracle s => ?_
  cases h : e.aux with
  | nil =>
    simp only [headBitEnv, List.isEmpty_nil, ↓reduceIte, ProbOracleComp.lowerWith_pure,
      ProbOracleComp.runWith_sample, ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure]
  | cons bit rest =>
    have hfun :
        (fun a : Option Bool =>
          (bitPartyPort.replyDecoder.decode (iface.reply (.inl ((0 : Fin 1), bit)) a)).getD false) =
        fun r => r.getD false := by
      funext r
      exact congrArg (·.getD false) (bitPartyPort.replyDecoder.decode_enc r)
    simp only [headBitEnv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, queryParty, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
    rw [Functor.map_map, hfun, map_eq_bind_pure_comp]
    rfl

private theorem eval_exec_bitProto (π : Protocol 1 Bool Bool Unit Unit) (κ : ℕ)
    (s₀ : (corruptRouter (∅ : Finset (Fin 1)) (π κ ∅)).State)
    (outDist : Bool → ProbComp Bool)
    (hinit : (corruptRouter (∅ : Finset (Fin 1)) (π κ ∅)).init.eval = PMF.pure s₀)
    (hstep : ∀ (bit : Bool) (s : (π κ ∅).State),
      Machine.closeEval (((π κ ∅).handle (.inl (0, bit))).run s) =
        (outDist bit).eval.map (fun b => (some b, s)))
    (z : List Bool) :
    (exec π (dummyAdversary 1 _ _) ∅ headBitEnv κ z).eval =
      match z with
      | [] => PMF.pure false
      | bit :: _ => (outDist bit).eval := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind]
  cases z with
  | nil =>
    simp only [headBitEnv, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | cons bit _ =>
    dsimp only [headBitEnv, queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem ∅ (π κ ∅) (by decide),
      Machine.closeEval_bind, PMF.map_bind]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    erw [hstep bit s₀, PMF.bind_map]
    exact PMF.bind_pure _

private theorem advantage_sampleDyadicCoin_pow {b num : ℕ} (hb : 1 ≤ b) (hlt : num < 2 ^ b) :
    Game.advantage (PMF.pure false)
      (ProbComp.eval (ProbComp.sampleDyadicCoin (2 ^ (b - 1)) num)) =
      (num : ℝ≥0) / (2 : ℝ≥0) ^ b := by
  have hsz : Probability.dyadicSize (2 ^ (b - 1)) = 2 ^ b := by
    rw [Probability.dyadicSize, Nat.log_pow (by decide : 1 < 2), Nat.sub_add_cancel hb]
  rw [Game.advantage_pure_false_left, Game.succProbability, ProbComp.eval_sampleDyadicCoin_true,
    hsz, Nat.min_eq_right hlt.le, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_natCast, Nat.cast_pow, Nat.cast_ofNat]

private theorem length_bitExecReply_le
    (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit)
    (r : execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q) :
    ((WordInterface.exec bitPartyPort bitNetPort).reply q r).length ≤ 3 := by
  have hopt : ∀ o : Option Bool, (encSilentOption encBool o).length ≤ 2 := by
    rintro (_ | (_ | _)) <;> decide
  have hsum : ∀ x : Option Bool ⊕ Unit,
      (encSum (encSilentOption encBool) encUnit x).length ≤ 3 := fun
    | .inl none => by decide
    | .inl (some false) => by decide
    | .inl (some true) => by decide
    | .inr () => by decide
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | ⟨⟩)
  · exact (hopt r).trans (by decide)
  · exact hsum r
  · exact hsum r

private theorem closeTo_silent_dyadic_handle {b num : ℕ} (hb : 1 ≤ b) (hlt : num < 2 ^ b)
    (κ : ℕ) (C : Finset (Fin 1)) (q : (Fin 1 × Bool) ⊕ Unit) (s : Unit) :
    CloseTo ((Machine.closeEval (((silentBitProto κ C).handle q).run s)).map (Prod.map id id))
      (Machine.closeEval (((dyadicBitProto b num κ C).handle q).run s))
      (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
  rcases q with ⟨i, bit⟩ | ⟨⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    cases bit
    · simp only [silentBitProto, dyadicBitProto, Bool.false_eq_true, ↓reduceIte, StateT.run,
        Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map,
        Prod.map_apply, id_eq]
      exact (CloseTo.refl _).mono zero_le
    · have hbool : CloseTo (PMF.pure false)
          (ProbComp.eval (ProbComp.sampleDyadicCoin (2 ^ (b - 1)) num))
          (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) :=
        Game.closeTo_iff_advantage_le.mpr (advantage_sampleDyadicCoin_pow hb hlt).le
      dsimp only [silentBitProto, dyadicBitProto, StateT.run, Machine.closeEval]
      simp only [↓reduceIte, Machine.closeProgram_pure, Machine.closeProgram_bind,
        Machine.closeProgram_sample, ProbComp.eval_pure, ProbComp.eval_bind,
        PMF.pure_map, Prod.map_apply, id_eq]
      simpa only [PMF.map, PMF.pure_bind, Function.comp_def] using hbool.map (fun x => (some x, s))
  · simp only [silentBitProto, dyadicBitProto, StateT.run, Machine.closeEval,
      Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    exact (CloseTo.refl _).mono zero_le

private theorem eval_exec_bitProto_eq_of_runEq (π : Protocol 1 Bool Bool Unit Unit)
    (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool)
    {Z Z' : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)}
    (s₀ : (corruptRouter C (π κ C)).State)
    (hinit : (corruptRouter C (π κ C)).init.eval = PMF.pure s₀)
    (hEq : ∀ {σ : Type}
      (oracle : (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit) →
        StateT σ PMF (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q))
      (inv : σ → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
        ((WordInterface.exec bitPartyPort bitNetPort).reply q x.1).length ≤ 3 ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
          (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst) :
    (exec π (dummyAdversary 1 _ _) C Z κ z).eval =
      (exec π (dummyAdversary 1 _ _) C Z' κ z).eval := by
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, PMF.pure_bind,
    Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  exact hEq _ (fun _ => True)
    (fun q _ _ x _ => ⟨length_bitExecReply_le q x.1, trivial⟩) s₀ trivial

private theorem concreteWitness_silent_dyadic (b num : ℕ) (hb : 1 ≤ b) (hlt : num < 2 ^ b) :
    let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
    let p := ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3)
    ConcreteWitness p p silentBitProto (dyadicBitProto b num) A A (fun _ r => r)
      (fun _ r => (r.env.steps : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩, fun _ _ _ _ _ h => h,
    fun κ r C Z draw h => ?_⟩
  obtain ⟨_, hcap, hEnv, _, hAux⟩ := h
  obtain ⟨Z', _, hExt, hEq⟩ := exists_queryBounded_equiv_of_withinEnvControlTime hEnv hcap
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hR := eval_exec_bitProto_eq_of_runEq silentBitProto C κ z () rfl (hEq z (hAux z hz))
  have hI := eval_exec_bitProto_eq_of_runEq (dyadicBitProto b num) C κ z () rfl (hEq z (hAux z hz))
  rw [hR, hI, exec_dummyAdversary, exec_dummyAdversary]
  have hclos := Machine.indistinguishableWithin_run
    (fun κ' => corruptRouter C (silentBitProto κ' C))
    (fun κ' => corruptRouter C (dyadicBitProto b num κ' C))
    (fun _ => id) (δ := fun _ => 0) (ε := fun _ => (num : ℝ≥0) / (2 : ℝ≥0) ^ b)
    (fun _ => by
      simp only [corruptRouter, silentBitProto, dyadicBitProto, ProbComp.eval_pure, PMF.pure_map,
        id_eq]
      exact CloseTo.refl _)
    (fun κ' q s => closeTo_closeEval_corruptRouter_handle C
      (silentBitProto κ' C) (dyadicBitProto b num κ' C) id
      (closeTo_silent_dyadic_handle hb hlt κ' C) q s)
    κ r.env.steps (fun κ' => Z' κ' z) (hExt κ z)
  simpa only [zero_add] using hclos

/-- **Parameterized `< 1` sharpness and input-reading non-vacuity witness for concrete runtime UC:**
for every binary precision `b` and `0 < num < 2 ^ b`, there exist protocols `X, Y`, word ports
`party, net`, and an unrestricted `RuntimeBudget` concrete profile `p = ConcreteProfile.ofRuntime
party net (Profile.all net) (fun _ => 3)` such that:
1. `(X, Y)` admits a genuine concrete runtime `ConcreteWitness` with error
   `(r.env.steps : ℝ≥0) * ((num : ℝ≥0) / 2 ^ b)` across all static corruption sets and all
   `WithinRuntime` environments and samplers;
2. an explicit input-reading strict-PPT environment `Z` and input-reading strict-PPT sampler
   `draw` satisfy `WithinRuntime` along a `RuntimeBudget.IsPolynomial` schedule `budget` (with
   `3 ≤ (budget κ).replyCap`), attaining exact distinguishing advantage `(num : ℝ≥0) / 2 ^ b < 1`
   at every `κ`;
3. this refutes every concrete `ConcreteWitness` bound strictly smaller than `(num : ℝ≥0) / 2 ^ b`
   at some `(κ, budget κ)`, as well as asymptotic `UC.Computational.Witness`. -/
theorem exists_runtime_concreteWitness_sharpness (b num : ℕ) (hpos : 0 < num) (hlt : num < 2 ^ b) :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      let p := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      ConcreteWitness p p X Y A A (fun _ r => r)
        (fun _ r => (r.env.steps : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
      ∃ (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        (draw : Sampler) (budget : ℕ → RuntimeBudget),
        Z.IsPPT party net ∧
        IsPPTOn encUnary encBits draw ∧
        RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, 3 ≤ (budget κ).replyCap) ∧
        (∀ κ, WithinRuntime party net κ (budget κ) Z draw) ∧
        (∀ κ, Game.advantage (sampled (exec X A ∅ Z) draw κ)
          (sampled (exec Y A ∅ Z) draw κ) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b < 1) ∧
        (∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
          (∃ κ, ε κ (budget κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteWitness p p X Y A A Φ ε) ∧
        ¬ Witness party net (Profile.all net) (Profile.all net) X Y A A := by
  have hb : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [pow_zero] at hlt
    omega
  refine ⟨silentBitProto, dyadicBitProto b num, bitPartyPort, bitNetPort,
    concreteWitness_silent_dyadic b num hb hlt, ?_⟩
  let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
  have hdraw : IsPPTOn encUnary encBits draw :=
    ((show ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary by
      realize_ppt).of_enc_eq fun κ => by
        simp only [encUnary_apply, encBits_apply, List.replicate_succ]).isPPTOn
  obtain ⟨budget, hpoly, hcap, hrun⟩ :=
    exists_polyRuntimeSchedule isPPT_headBitEnv hdraw (fun _ => 3) (.const 3)
  have hadv : ∀ κ, Game.advantage
      (sampled (exec silentBitProto (dummyAdversary 1 _ _) ∅ headBitEnv) draw κ)
      (sampled (exec (dyadicBitProto b num) (dummyAdversary 1 _ _) ∅ headBitEnv) draw κ) =
      (num : ℝ≥0) / (2 : ℝ≥0) ^ b := fun κ => by
    have hS : (exec silentBitProto (dummyAdversary 1 _ _) ∅ headBitEnv κ
        (true :: List.replicate κ true)).eval = PMF.pure false :=
      eval_exec_bitProto silentBitProto κ () (fun _ => pure false) rfl
        (fun _ _ => by
          simp only [silentBitProto, StateT.run, Machine.closeEval, Machine.closeProgram_pure,
            ProbComp.eval_pure, PMF.pure_map]) _
    have hD : (exec (dyadicBitProto b num) (dummyAdversary 1 _ _) ∅ headBitEnv κ
        (true :: List.replicate κ true)).eval =
        ProbComp.eval (ProbComp.sampleDyadicCoin (2 ^ (b - 1)) num) :=
      eval_exec_bitProto (dyadicBitProto b num) κ ()
        (fun bit => if bit then ProbComp.sampleDyadicCoin (2 ^ (b - 1)) num else pure false) rfl
        (fun bit _ => by
          cases bit <;> dsimp only [dyadicBitProto, StateT.run, Machine.closeEval]
          · simp only [Bool.false_eq_true, ↓reduceIte, Machine.closeProgram_pure,
              ProbComp.eval_pure, PMF.pure_map]
          · simp only [↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_sample,
              Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_pure]
            rfl) _
    simp only [draw, sampled, ProbComp.eval_pure, PMF.pure_bind, hS, hD,
      advantage_sampleDyadicCoin_pow hb hlt]
  refine ⟨headBitEnv, draw, budget, isPPT_headBitEnv, hdraw, hpoly, hcap, hrun, hadv, ?_, ?_, ?_⟩
  · have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos _
    rw [div_lt_one hpow]
    exact_mod_cast hlt
  · rintro Φ ε ⟨κ, hκ⟩
    exact ConcreteWitness.not_of_lt κ (budget κ) ∅ headBitEnv draw
      ⟨trivial, hcap κ, hrun κ⟩ (by simpa only [hadv κ] using hκ)
  · intro hW
    have hlim := hW.close ∅ headBitEnv ⟨isPPT_headBitEnv, trivial⟩ draw hdraw 0
    simp only [hadv, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
    have hpos_frac : (0 : ℝ≥0) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b :=
      div_pos (Nat.cast_pos.mpr hpos) (pow_pos two_pos _)
    exact hpos_frac.ne' hlim

end Cslib.Crypto.Protocols.UC.Computational
