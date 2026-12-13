/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control, linking, and runtime security bounds for UC PPT

Bridges the strict-PPT UC layer (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Execution.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/FiniteNetwork.lean`) with finite-control multi-tape PTM
resource budgets (`ControlTime`, `ComputesOracleInTimeAndQueriesOn`, `RuntimeConcrete`)
and machine-polymorphic concrete UC security (`ConcreteSecurity`, `ConcreteProfile`,
`ConcreteWitness`, `ConcreteEmulates`):

1. **Concrete `PPTCertificate` and `Machine.comp` extraction:** finite-control `init` bounds
   (`ComputesInControlTimeOn`, encoded initial state length), explicit halting-step and query-count
   bounds for `wordHandle` (`ComputesOracleInTimeAndQueriesOn`), explicit bounds for
   `PPTCertificate.ofFiniteNetwork`, polynomial majorants on `PPTCertificate.compOfBoundedState`
   growth and `Machine.IsReplyBounded.comp`, and multi-activation state-length / query-count /
   request-length invariants along truncated runs.
2. **Concrete execution and linking runtime schedules:** explicit `RuntimeBudget.IsPolynomial` and
   `WithinRuntime` schedules across `Machine.link`, `absorbAdversary`, and `absorbHybrid`, together
   with finite-control `ControlProfile` extraction for `exec` and `sampled (exec ...) draw`.
3. **Query- and request-length concrete UC budgets (`PPTEnvBudget`, `WithinPPTEnv`) and PPT
   transfer:** extracts `(queries, reqLen, replyCap, auxLen)` bounds from `WithinRuntime` (upgrading
   `exists_queryBounded_equiv_of_withinEnvControlTime` with normalized request-length bounds via
   `WordInterface.computable_requestNormalize`), transports `WithinPPTEnv` across `Machine.link`,
   `absorbAdversary`, and `absorbHybrid` for any reply-bounded `PPTCertificate` machine without an
   input-independent `PolyBounded` call assumption, and transfers dummy-adversary / single-child
   concrete witnesses onto `ConcreteProfile.ofRuntime` (recovering asymptotic `Witness` and
   `EmulatesOn`), together with a parameterized `< 1` concrete PPT-adversary sharpness witness.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model; no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.PPTEnvBudget`,
  `Cslib.Crypto.Protocols.UC.Computational.PPTEnvBudget.Le`,
  `Cslib.Crypto.Protocols.UC.Computational.PPTEnvBudget.IsPolynomial`: concrete query-count,
  normalized request-length, reply-cap, and auxiliary-input budget.
* `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv`: concrete `(queries, reqLen, replyCap,
  auxLen)` admissibility up to `replyCap`-bounded oracle equivalence.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofPPTBudget`: `PPTEnvBudget`-indexed
  concrete UC profile.

## Main results

* `Cslib.Crypto.Protocols.UC.PPTCertificate.init_controlTime`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.init_length_le`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.handle_timeAndQueries`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.exists_handle_activation_bounds`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.ofFiniteNetwork_bounds`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.compOfBoundedState_growth_poly_le`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.comp_bound`: concrete `PPTCertificate` and
  `A.comp D` bounds.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.exists_runFrom_bounded_equiv`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.exists_link_bounded_equiv`: multi-activation
  reply-truncated simulation equivalence with explicit polynomial query and request-length bounds.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.exists_polyRuntimeSchedule_link`,
  `.exists_polyRuntimeSchedule_absorbAdversary`, `.exists_polyRuntimeSchedule_absorbHybrid`,
  `Cslib.Crypto.Protocols.UC.isPPT_exec_controlProfile`,
  `Cslib.Crypto.Protocols.UC.isPPT_sampled_exec_controlProfile`: concrete runtime and control
  profiles for PPT UC linking and execution.
* `Cslib.Crypto.Protocols.UC.Computational.withinPPTEnv_of_withinRuntime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.link_of_bound`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.link`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.absorbAdversary`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinPPTEnv.absorbHybrid`: runtime-to-`PPTEnvBudget`
  extraction and strict-PPT linking cost transformers.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_dummy_ppt_of_bound`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_dummy_ppt`,
  `Cslib.Crypto.Protocols.UC.Computational.concreteOneChildWitness_ppt`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_pptBudget_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.of_pptBudget_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_ppt_concreteWitness_sharpness`: concrete PPT UC
  transfers, runtime recovery, and `< 1` sharpness witness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC polynomial time,
  the dummy adversary, and UC composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security reductions and resource mapping.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete finite-control, query, and state bounds for `PPTCertificate` -/

private theorem length_encPPTParam_le {n : ℕ} (p : PPTParam n) :
    (encPPTParam n p).length ≤
      2 * p.secParam + 2 * p.replyBound + Nat.card (Finset (Fin n)) + 2 := by
  have hcor := length_encFinite_lt p.corrupted
  enc_len [encPPTParam_apply, encPPTParamFields]

private theorem length_encHandlerCall_ppt_le {n : ℕ} {ch : Type} [Finite ch]
    (p : PPTParam n) (c : ch) (req st : List Bool) :
    (encHandlerCall (encPPTParam n) (encFinite ch) encBits (p, (c, req), st)).length ≤
      4 * p.secParam + 4 * p.replyBound + 2 * Nat.card (Finset (Fin n)) +
        4 * Nat.card ch + 2 * req.length + st.length + 8 := by
  have hp := length_encPPTParam_le p
  have hc := length_encFinite_lt c
  enc_len [encHandlerCall]

private theorem exists_le_gluePoly_of_polyBounded {α : Type*} {size u : α → ℕ}
    (h : PolyBounded size u) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ a, u a ≤ gluePoly c d (size a) := by
  obtain ⟨bound, hbound, hle⟩ := h
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_le_gluePoly hbound
  exact ⟨c, d, hc, hd, fun a => (hle a).trans (hcd (size a))⟩

/-- Concrete finite-control halting realization for a machine family's state initializer
`cert.init`, with explicit tape count, control-state cardinality, and polynomial
`gluePoly c d` step schedule. -/
theorem PPTCertificate.init_controlTime {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ tapes states c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesInControlTimeOn (encPPTParam n) encBits tapes states
        (fun p => gluePoly c d (encPPTParam n p).length)
        (fun p => (cert.codec p.secParam p.corrupted).enc <$> (M p.secParam p.corrupted).init) :=
  ControlTime.exists_computesInControlTimeOn_of_isPPTOn cert.init

/-- Explicit polynomial bound on every supported initial encoded state word of a
`PPTCertificate`. -/
theorem PPTCertificate.init_length_le {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (κ rc : ℕ) (C : Finset (Fin n)) (s₀ : (M κ C).State),
      s₀ ∈ (M κ C).init.eval.support →
      ((cert.codec κ C).enc s₀).length ≤
        gluePoly c d (2 * κ + 2 * rc + Nat.card (Finset (Fin n)) + 2) := by
  obtain ⟨tapes, states, c, d, hc, hd, hctrl⟩ := cert.init_controlTime
  refine ⟨c, d, hc, hd, fun κ rc C s₀ hs₀ => ?_⟩
  let p : PPTParam n := ⟨κ, rc, C⟩
  have hmem : (cert.codec κ C).enc s₀ ∈
      (ProbComp.eval ((cert.codec p.secParam p.corrupted).enc <$>
        (M p.secParam p.corrupted).init)).support := by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨s₀, hs₀, rfl⟩
  exact (hctrl.length_le p hmem).trans (gluePoly_mono_right c d (length_encPPTParam_le p))

/-- Concrete halting time-and-query realization (`ComputesOracleInTimeAndQueriesOn`) for
one activation `wordHandle M iI iE cert.codec`, with explicit `gluePoly c d` clock and query
bounds. -/
theorem PPTCertificate.handle_timeAndQueries {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesOracleInTimeAndQueriesOn
        (Operation := iI.Channel)
        (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
        (encProd encBits encBits)
        (fun x => gluePoly c d
          (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits x).length)
        (fun x => gluePoly c d
          (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits x).length)
        (fun ⟨p, call, st⟩ => wordHandle M iI iE cert.codec p call st) := by
  obtain ⟨t, ht, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp cert.handle
  obtain ⟨c, d, hc, hd, hle⟩ := exists_le_gluePoly_of_polyBounded ht
  exact ⟨c, d, hc, hd, (hcomp.mono hle).computesOracleInTimeAndQueriesOn⟩

/-- Explicit per-activation query-count, external request-length, reply-length, and output-state
length bounds extracted from `cert.handle` and `cert.growth_poly`. -/
theorem PPTCertificate.exists_handle_activation_bounds {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d cG dG : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (p : PPTParam n) (ch : iE.Channel) (req st : List Bool),
        let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
          2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
          2 * req.length + st.length + 8)
        (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B ∧
        (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy
          (fun cw => cw.2.length ≤ B) ∧
        (∀ r ∈ OracleComp.support (wordHandle M iI iE cert.codec p (ch, req) st),
          r.1.length ≤ B ∧ r.2.length ≤ B) ∧
        cert.growth p req ≤ gluePoly cG dG (4 * p.secParam + 4 * p.replyBound +
          2 * Nat.card (Finset (Fin n)) + req.length + 6) := by
  obtain ⟨c, d, hc, hd, hcomp⟩ := cert.handle_timeAndQueries
  obtain ⟨cG, dG, hcG, hdG, hgle⟩ := exists_le_gluePoly_of_polyBounded cert.growth_poly
  refine ⟨c, d, cG, dG, hc, hd, hcG, hdG, fun p ch req st => ?_⟩
  let x : PPTParam n × (iE.Channel × List Bool) × List Bool := (p, (ch, req), st)
  let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
    2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 2 * req.length + st.length + 8)
  have hmono : gluePoly c d
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits x).length ≤ B :=
    gluePoly_mono_right c d (length_encHandlerCall_ppt_le p ch req st)
  have hq : (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B :=
    (hcomp.2 x).mono hmono
  have hsat : (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy
      (fun cw => cw.2.length ≤ B) :=
    (hcomp.1.queriesSatisfy_length_le x).mono fun _ h => h.trans hmono
  have hlen : ∀ r ∈ OracleComp.support (wordHandle M iI iE cert.codec p (ch, req) st),
      r.1.length ≤ B ∧ r.2.length ≤ B := fun r hr => by
    obtain ⟨OracleState, oracle, s, _, hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hr
    rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
    have hle_out := (hcomp.1.length_le x oracle s _ hmem).trans hmono
    dsimp only [B, gluePoly] at hle_out ⊢
    enc_len at hle_out
  refine ⟨hq, hsat, hlen, (hgle (p, req)).trans (gluePoly_mono_right cG dG ?_)⟩
  have hp := length_encPPTParam_le p
  enc_len

/-- Concrete finite-control, encoded-state, and query bounds for a finite-state network handler
constructed by `PPTCertificate.ofFiniteNetwork`. -/
theorem PPTCertificate.ofFiniteNetwork_bounds {n : ℕ} {State AQ AR NQ NR : Type}
    [Finite State] [Finite AQ]
    (initial : State) (step : Finset (Fin n) → AQ → State →
      ProbOracleComp (netSpec NQ NR) (AR × State))
    (ideal : WordPort NQ NR) (real : WordPort AQ AR)
    (enc : State ↪ List Bool) (decoder : Decoder enc) (capacity : ℕ)
    (fits : ∀ s, (enc s).length ≤ capacity)
    (lower : ∀ C q s, IsOraclePPTOn (Operation := Unit) encUnary (encProd real.reply enc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit (step C q s))) :
    let cert := PPTCertificate.ofFiniteNetwork initial step ideal real enc decoder capacity
      fits lower
    (enc initial).length ≤ capacity ∧
    (∀ p w, cert.growth p w = capacity) ∧
    (∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ComputesOracleInTimeAndQueriesOn (Operation := Unit)
        (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
        (encProd encBits encBits)
        (fun x => gluePoly c d
          (encHandlerCall (encPPTParam n) (encFinite Unit) encBits x).length)
        (fun x => gluePoly c d
          (encHandlerCall (encPPTParam n) (encFinite Unit) encBits x).length)
        (fun ⟨p, call, st⟩ =>
          wordHandle (fun _ C => { State := State, init := pure initial, handle := step C })
            (WordInterface.net ideal) (WordInterface.net real) cert.codec p call st)) :=
  ⟨fits initial, fun _ _ => rfl, (PPTCertificate.ofFiniteNetwork initial step ideal real enc
    decoder capacity fits lower).handle_timeAndQueries⟩

section CompositionBounds

variable {n : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
  {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

/-- Explicit concrete polynomial growth majorant for `PPTCertificate.compOfBoundedState`. -/
theorem PPTCertificate.compOfBoundedState_growth_poly_le (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D iI iJ) (L : PPTParam n → ℕ)
    (hL : ComputableInPolyTime L (encPPTParam n) encUnary)
    (B : PPTParam n → ℕ) (hB : PolyBounded (fun p => (encPPTParam n p).length) B)
    (returned : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) → (iJ.reply q y.1).length ≤ L p)
    (boundedState : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((d.codec p.secParam p.corrupted).enc s).length) :
    ∃ c dC : ℕ, 1 ≤ c ∧ 1 ≤ dC ∧ ∀ (p : PPTParam n) (w : List Bool),
      (a.compOfBoundedState d L hL B hB returned boundedState).growth p w ≤
        gluePoly c dC (encProd (encPPTParam n) encBits (p, w)).length := by
  obtain ⟨c, dC, hc, hdC, hle⟩ := exists_le_gluePoly_of_polyBounded
    (a.compOfBoundedState d L hL B hB returned boundedState).growth_poly
  exact ⟨c, dC, hc, hdC, fun p w => hle (p, w)⟩

/-- Concrete `gluePoly` reply bound for `Machine.IsReplyBounded.comp`. -/
theorem Machine.IsReplyBounded.comp_bound
    (ha : Machine.IsReplyBounded A iJ iE) (hd : Machine.IsReplyBounded D iI iJ) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (p : PPTParam n) (q : ιE)
      (s : ((A p.secParam p.corrupted).comp (D p.secParam p.corrupted)).State)
      (x : E q × ((A p.secParam p.corrupted).comp (D p.secParam p.corrupted)).State),
      x ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        ((((A p.secParam p.corrupted).comp (D p.secParam p.corrupted)).handle q).run s)) →
      (iE.reply q x.1).length ≤ gluePoly c d (encPPTParam n p).length := by
  obtain ⟨bound, hpoly, hle⟩ := ha.comp hd
  obtain ⟨c, d, hc, hdC, hcd⟩ := exists_le_gluePoly_of_polyBounded hpoly
  exact ⟨c, d, hc, hdC, fun p q s x hx => (hle p q s x hx).trans (hcd p)⟩

end CompositionBounds

/-! ### 2. Multi-activation truncated runs and concrete state/query bounds (`PPTCertificate`) -/

private noncomputable def truncateTypedQuery {ι : Type} {E : ι → Type}
    (i : WordInterface E) (rc : ℕ) (q : ι) : ProbOracleComp E (E q) :=
  (fun r => i.decodeReply q (List.take rc (i.reply q r))) <$> ProbOracleComp.query q

private noncomputable def truncateTyped {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc : ℕ) (prog : ProbOracleComp E α) : ProbOracleComp E α :=
  ProbOracleComp.simulate (truncateTypedQuery i rc) prog

private noncomputable def truncateRunFrom {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ)
    (prog : ProbOracleComp E α) (s : M.State) : ProbOracleComp I (α × M.State) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun q => StateT.mk fun st => truncateTyped iI rc ((M.handle q).run st)))
    prog).run s

private noncomputable def truncateLink {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ)
    (prog : ProbOracleComp E α) : ProbOracleComp I α := do
  let s₀ ← ProbOracleComp.sample M.init
  Prod.fst <$> truncateRunFrom M iI rc prog s₀

private theorem runWith_invariant {ι α σ : Type} {E : ι → Type}
    (oracle : (q : ι) → StateT σ PMF (E q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, inv x.2)
    (prog : ProbOracleComp E α) (s : σ) (hs : inv s)
    {x : α × σ} (hx : x ∈ (ProbOracleComp.runWith oracle prog s).support) :
    inv x.2 := by
  induction prog generalizing s with
  | pure a =>
    change x ∈ (ProbOracleComp.runWith oracle (pure a) s).support at hx
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    exact hx ▸ hs
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s).support at hx
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.bind_map, PMF.mem_support_bind_iff] at hx
      obtain ⟨u, _, hu⟩ := hx
      exact ih u s hs hu
    | inr q =>
      change x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.query q >>= cont) s).support at hx
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx'⟩ := hx
      exact ih y.1 y.2 (hstep q s hs y hy) hx'

private theorem runWith_truncateTyped_of_inv {ι α σ : Type} {E : ι → Type}
    (i : WordInterface E) {rc : ℕ} (oracle : (q : ι) → StateT σ PMF (E q))
    (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (i.reply q x.1).length ≤ rc ∧ inv x.2)
    (prog : ProbOracleComp E α) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle (truncateTyped i rc prog) s =
      ProbOracleComp.runWith oracle prog s := by
  rw [truncateTyped, ProbOracleComp.runWith_simulate_eta]
  have h := ProbOracleComp.runWith_map_state_of_invariant oracle
    (fun q st => ProbOracleComp.runWith oracle (truncateTypedQuery i rc q) st)
    id inv (fun q st hst a st' hm => (hstep q st hst (a, st') hm).2)
    (fun q st hst => ?_) prog s hs
  · simpa only [id_eq, Prod.mk.eta, Probability.PMF.map_id'] using h.symm
  · simp only [truncateTypedQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    refine PMF.map_congr_on_support (oracle q st) _ _ fun ⟨r, st'⟩ hm => ?_
    simp only [Prod.map, id_eq,
      List.take_of_length_le (hstep q st hst (r, st') hm).1, i.decodeReply_reply]

private theorem mem_support_lowerWith_of_truncateTyped {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc : ℕ) (prog : ProbOracleComp E α) {a : α}
    (ha : a ∈ OracleComp.support (truncateTyped i rc prog)) :
    a ∈ OracleComp.support (ProbOracleComp.lowerWith i rc prog) := by
  induction prog generalizing a with
  | pure x =>
    simpa [truncateTyped, ProbOracleComp.lowerWith] using ha
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change a ∈ OracleComp.support
        (truncateTyped i rc (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) at ha
      rw [truncateTyped, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample] at ha
      supp_cases ha with ⟨u, -, hu⟩
      change a ∈ OracleComp.support
        (ProbOracleComp.lowerWith i rc (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨u, by simp [PMF.uniformOfFintype_apply], ih u hu⟩
    | inr q =>
      change a ∈ OracleComp.support (truncateTyped i rc (ProbOracleComp.query q >>= cont)) at ha
      rw [truncateTyped, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query] at ha
      obtain ⟨b, hb, hcont⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
      simp only [truncateTypedQuery, OracleComp.mem_supportWith_map_iff] at hb
      obtain ⟨r, -, rfl⟩ := hb
      change a ∈ OracleComp.support
        (ProbOracleComp.lowerWith i rc (ProbOracleComp.query q >>= cont))
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery]
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨_, ?_, ih _ hcont⟩
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨List.take rc (i.reply q r), ?_, rfl⟩
      exact OracleComp.mem_supportWith_map_iff.mpr
        ⟨i.reply q r, by simp [ProbOracleComp.query], rfl⟩

private theorem isQueryBounded_truncateTyped_of_lowerWith {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc n : ℕ) (prog : ProbOracleComp E α)
    (h : (ProbOracleComp.lowerWith i rc prog).IsQueryBounded n) :
    (truncateTyped i rc prog).IsQueryBounded n := by
  induction prog generalizing n with
  | pure x => exact .pure x n
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change (ProbOracleComp.lowerWith i rc
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).IsQueryBounded n at h
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at h
      obtain ⟨-, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      change (truncateTyped i rc
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).IsQueryBounded n
      rw [truncateTyped, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun u =>
        ih u _ (hcont u)).mono (by omega)
    | inr q =>
      change (ProbOracleComp.lowerWith i rc (ProbOracleComp.query q >>= cont)).IsQueryBounded n at h
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery] at h
      simp only [bind_map_left] at h
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      change (truncateTyped i rc (ProbOracleComp.query q >>= cont)).IsQueryBounded n
      rw [truncateTyped, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      simp only [truncateTypedQuery, bind_map_left]
      refine ((ProbOracleComp.isCostBounded_query _ q).bind fun r =>
        ih _ _ (hcont (i.reply q r))).mono ?_
      simp only [Sum.elim_inr] at hle ⊢
      omega

private theorem queriesSatisfy_truncateTyped_of_lowerWith {ι α : Type} {E : ι → Type}
    (i : WordInterface E) (rc B : ℕ) (prog : ProbOracleComp E α)
    (h : (ProbOracleComp.lowerWith i rc prog).QueriesSatisfy (fun cw => cw.2.length ≤ B)) :
    (truncateTyped i rc prog).QueriesSatisfy (fun q => (i.request q).length ≤ B) := by
  induction prog with
  | pure x => exact .pure x
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change (ProbOracleComp.lowerWith i rc
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).QueriesSatisfy _ at h
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at h
      have hcont := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).2
      change (truncateTyped i rc
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).QueriesSatisfy _
      rw [truncateTyped, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun u => ih u (hcont u)
    | inr q =>
      change (ProbOracleComp.lowerWith i rc (ProbOracleComp.query q >>= cont)).QueriesSatisfy _ at h
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery] at h
      simp only [bind_map_left] at h
      obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
      change (truncateTyped i rc (ProbOracleComp.query q >>= cont)).QueriesSatisfy _
      rw [truncateTyped, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      simp only [truncateTypedQuery, bind_map_left]
      exact (ProbOracleComp.QueriesSatisfy.query
        (by simpa [ProbOracleComp.query] using hq)).bind fun r => ih _ (hcont (i.reply q r))

private theorem runWith_truncateRunFrom_of_inv {ιI ιE α σ : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) {rc : ℕ}
    (oracle : (q : ιI) → StateT σ PMF (I q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (iI.reply q x.1).length ≤ rc ∧ inv x.2)
    (prog : ProbOracleComp E α) (st : M.State) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle (truncateRunFrom M iI rc prog st) s =
      ProbOracleComp.runWith oracle (M.runFrom prog st) s := by
  induction prog generalizing st s with
  | pure a =>
    change ProbOracleComp.runWith oracle (truncateRunFrom M iI rc (pure a) st) s =
      ProbOracleComp.runWith oracle (M.runFrom (pure a) st) s
    simp [truncateRunFrom, Machine.runFrom, OracleComp.interpret_pure]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change ProbOracleComp.runWith oracle
        (truncateRunFrom M iI rc (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st) s =
        ProbOracleComp.runWith oracle
          (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st) s
      rw [truncateRunFrom, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_lift_sample, bind_map_left, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, PMF.bind_map]
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun u _ => ih u st s hs
    | inr q =>
      change ProbOracleComp.runWith oracle
        (truncateRunFrom M iI rc (ProbOracleComp.query q >>= cont) st) s =
        ProbOracleComp.runWith oracle (M.runFrom (ProbOracleComp.query q >>= cont) st) s
      rw [truncateRunFrom, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.interpret_query, ProbOracleComp.runWith_bind]
      change (ProbOracleComp.runWith oracle
          (truncateTyped iI rc ((M.handle q).run st)) s).bind _ = _
      rw [runWith_truncateTyped_of_inv iI oracle inv
        (fun q s hs x hx => hstep q s hs x hx) ((M.handle q).run st) s hs,
        Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.runWith_bind]
      refine PMF.bind_congr_on_support _ _ _ fun x hmem => ?_
      exact ih x.1.1 x.1.2 x.2
        (runWith_invariant oracle inv (fun q s hs y hy => (hstep q s hs y hy).2)
          ((M.handle q).run st) s hs hmem)

private theorem runWith_truncateLink_eq_link {ιI ιE α σ : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) {rc : ℕ}
    (oracle : (q : ιI) → StateT σ PMF (I q)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ (oracle q s).support, (iI.reply q x.1).length ≤ rc ∧ inv x.2)
    (prog : ProbOracleComp E α) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle (truncateLink M iI rc prog) s =
      ProbOracleComp.runWith oracle (M.link prog) s := by
  simp only [truncateLink, Machine.link, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map]
  refine PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_
  obtain ⟨st₀, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs₀
  rw [runWith_truncateRunFrom_of_inv M iI oracle inv hstep prog st₀ s hs]

private theorem truncateRunFrom_step_concrete {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d cG dG κ rc : ℕ) (C : Finset (Fin n)) (R maxS cur : ℕ)
    (hstep : ∀ (p : PPTParam n) (ch : iE.Channel) (req st : List Bool),
      let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
        2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
        2 * req.length + st.length + 8)
      (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B ∧
      (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy
        (fun cw => cw.2.length ≤ B) ∧
      (∀ r ∈ OracleComp.support (wordHandle M iI iE cert.codec p (ch, req) st),
        r.1.length ≤ B ∧ r.2.length ≤ B) ∧
      cert.growth p req ≤ gluePoly cG dG (4 * p.secParam + 4 * p.replyBound +
        2 * Nat.card (Finset (Fin n)) + req.length + 6))
    (q : ιE) (hq : (iE.request q).length ≤ R)
    (s : (M κ C).State) (hs : ((cert.codec κ C).enc s).length ≤ cur) (hmax : cur ≤ maxS) :
    let G := gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6)
    let B := gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card iE.Channel + 2 * R + maxS + 8)
    (truncateTyped iI rc (((M κ C).handle q).run s)).IsQueryBounded B ∧
    (truncateTyped iI rc (((M κ C).handle q).run s)).QueriesSatisfy
      (fun qI => (iI.request qI).length ≤ B) ∧
    ∀ res ∈ OracleComp.support (truncateTyped iI rc (((M κ C).handle q).run s)),
      ((cert.codec κ C).enc res.2).length ≤ cur + G := by
  let p : PPTParam n := ⟨κ, rc, C⟩
  let st := (cert.codec κ C).enc s
  obtain ⟨hqB, hsatB, -, hgB⟩ := hstep p (iE.channel q) (iE.request q) st
  have hmonoB : gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card iE.Channel + 2 * (iE.request q).length + st.length + 8) ≤
      gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
        4 * Nat.card iE.Channel + 2 * R + maxS + 8) :=
    gluePoly_mono_right c d (by dsimp only [st]; omega)
  have hwh : wordHandle M iI iE cert.codec p (iE.channel q, iE.request q) st =
      (fun res => (iE.reply q res.1, (cert.codec κ C).enc res.2)) <$>
        ProbOracleComp.lowerWith iI rc (((M κ C).handle q).run s) := by
    simp only [wordHandle, p, st, (cert.codec κ C).decode_enc]
    generalize hqdec : iE.decodeQuery (iE.channel q) (iE.request q) = q'
    have hqe : q' = q := hqdec.symm.trans (iE.decodeQuery_request q)
    subst hqe
    rfl
  rw [hwh] at hqB hsatB
  change OracleComp.IsCostBounded _ (_ <$> _) _ at hqB
  change OracleComp.QueriesSatisfy _ (_ <$> _) at hsatB
  rw [OracleComp.isCostBounded_map_iff] at hqB
  rw [OracleComp.queriesSatisfy_map_iff] at hsatB
  refine ⟨isQueryBounded_truncateTyped_of_lowerWith iI rc _ _ (hqB.mono hmonoB),
    queriesSatisfy_truncateTyped_of_lowerWith iI rc _ _
      (hsatB.mono fun | .inl _ => _root_.id | .inr _ => fun h => h.trans hmonoB),
    fun res hres => ?_⟩
  have hmem := mem_support_lowerWith_of_truncateTyped iI rc _ hres
  have hwhMem : (iE.reply q res.1, (cert.codec κ C).enc res.2) ∈
      OracleComp.support (wordHandle M iI iE cert.codec p (iE.channel q, iE.request q) st) := by
    rw [hwh]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨res, hmem, rfl⟩
  have hpres := cert.preserve p (iE.channel q, iE.request q) s _ hwhMem
  have hgMono : cert.growth p (iE.request q) ≤
      gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6) :=
    hgB.trans (gluePoly_mono_right cG dG (by dsimp only [p]; omega))
  dsimp only [p, st] at hpres hgMono
  omega

private theorem truncateRunFrom_concrete_aux {n : ℕ} {ιI ιE α : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (c d cG dG κ rc : ℕ) (C : Finset (Fin n)) (R maxS : ℕ)
    (hstep : ∀ (p : PPTParam n) (ch : iE.Channel) (req st : List Bool),
      let B := gluePoly c d (4 * p.secParam + 4 * p.replyBound +
        2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
        2 * req.length + st.length + 8)
      (wordHandle M iI iE cert.codec p (ch, req) st).IsQueryBounded B ∧
      (wordHandle M iI iE cert.codec p (ch, req) st).QueriesSatisfy
        (fun cw => cw.2.length ≤ B) ∧
      (∀ r ∈ OracleComp.support (wordHandle M iI iE cert.codec p (ch, req) st),
        r.1.length ≤ B ∧ r.2.length ≤ B) ∧
      cert.growth p req ≤ gluePoly cG dG (4 * p.secParam + 4 * p.replyBound +
        2 * Nat.card (Finset (Fin n)) + req.length + 6))
    (prog : ProbOracleComp E α) (k cur : ℕ)
    (hQ : prog.IsQueryBounded k)
    (hR : prog.QueriesSatisfy fun q => (iE.request q).length ≤ R)
    (s : (M κ C).State) (hs : ((cert.codec κ C).enc s).length ≤ cur)
    (hbudget : cur + k * gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6) ≤
      maxS) :
    let B := gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
      4 * Nat.card iE.Channel + 2 * R + maxS + 8)
    (truncateRunFrom (M κ C) iI rc prog s).IsQueryBounded (k * B) ∧
    (truncateRunFrom (M κ C) iI rc prog s).QueriesSatisfy
      (fun qI => (iI.request qI).length ≤ B) := by
  let G := gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6)
  let B := gluePoly c d (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
    4 * Nat.card iE.Channel + 2 * R + maxS + 8)
  induction prog generalizing k cur s with
  | pure a =>
    exact ⟨.pure _ _, .pure _⟩
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      change (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont).IsQueryBounded k at hQ
      change (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont).QueriesSatisfy _ at hR
      obtain ⟨-, hQc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hQ
      have hRc := (OracleComp.QueriesSatisfy.liftBind_iff.mp hR).2
      change (truncateRunFrom (M κ C) iI rc
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) s).IsQueryBounded (k * B) ∧
        (truncateRunFrom (M κ C) iI rc
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) s).QueriesSatisfy _
      rw [truncateRunFrom, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_lift_sample, bind_map_left]
      exact ⟨(OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.sample _)
          fun u _ => (ih u k cur (hQc u) (hRc u) s hs hbudget).1).mono (by rw [Nat.zero_add]),
        (OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.QueriesSatisfy.sample _)
          fun u _ => (ih u k cur (hQc u) (hRc u) s hs hbudget).2).mono (by rw [Nat.zero_add])⟩
    | inr q =>
      change (ProbOracleComp.query q >>= cont).IsQueryBounded k at hQ
      change (ProbOracleComp.query q >>= cont).QueriesSatisfy _ at hR
      obtain ⟨hkpos, hQc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hQ
      obtain ⟨hqR, hRc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hR
      simp only [Sum.elim_inr] at hkpos hqR
      have hst := truncateRunFrom_step_concrete cert c d cG dG κ rc C R maxS cur hstep q hqR s hs
        (Nat.le_trans (Nat.le_add_right _ _) hbudget)
      change (truncateRunFrom (M κ C) iI rc (ProbOracleComp.query q >>= cont) s).IsQueryBounded
          (k * B) ∧
        (truncateRunFrom (M κ C) iI rc (ProbOracleComp.query q >>= cont) s).QueriesSatisfy _
      rw [truncateRunFrom, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.interpret_query]
      have ih_step : ∀ y ∈ OracleComp.support (truncateTyped iI rc (((M κ C).handle q).run s)),
          (truncateRunFrom (M κ C) iI rc (cont y.1) y.2).IsQueryBounded ((k - 1) * B) ∧
          (truncateRunFrom (M κ C) iI rc (cont y.1) y.2).QueriesSatisfy
            (fun qI => (iI.request qI).length ≤ B) := fun y hy => by
        refine ih y.1 (k - 1) (cur + G) (hQc y.1) (hRc y.1) y.2 (hst.2.2 y hy) ?_
        have hmul : (k - 1) * G + G = k * G := by
          calc (k - 1) * G + G = (k - 1 + 1) * G := (Nat.succ_mul (k - 1) G).symm
            _ = k * G := by rw [Nat.sub_add_cancel hkpos]
        dsimp only [G] at hmul hbudget ⊢
        omega
      refine ⟨(OracleComp.IsCostBounded.bind_on_support hst.1 fun y hy =>
          (ih_step y hy).1).mono (le_of_eq ?_),
        (OracleComp.IsCostBounded.bind_on_support hst.2.1 fun y hy =>
          (ih_step y hy).2).mono (by rw [Nat.zero_add])⟩
      calc B + (k - 1) * B
          = 1 * B + (k - 1) * B := by rw [one_mul]
        _ = (1 + (k - 1)) * B := (Nat.add_mul 1 (k - 1) B).symm
        _ = k * B := by rw [Nat.add_comm 1 (k - 1), Nat.sub_add_cancel hkpos]

private theorem truncateRunFrom_concrete_poly {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α : Type} (κ rc Q R cur : ℕ) (C : Finset (Fin n))
      (prog : ProbOracleComp E α) (s₀ : (M κ C).State),
      prog.IsQueryBounded Q →
      prog.QueriesSatisfy (fun q => (iE.request q).length ≤ R) →
      ((cert.codec κ C).enc s₀).length ≤ cur →
      let B := gluePoly c d (κ + Q + R + rc + cur)
      (truncateRunFrom (M κ C) iI rc prog s₀).IsQueryBounded B ∧
      (truncateRunFrom (M κ C) iI rc prog s₀).QueriesSatisfy
        (fun qI => (iI.request qI).length ≤ B) := by
  obtain ⟨cH, dH, cG, dG, hcH, hdH, hcG, hdG, hstep⟩ := cert.exists_handle_activation_bounds
  let kG := 2 * Nat.card (Finset (Fin n)) + 7
  let kB := 4 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel + 10
  let S0 := cG * kG ^ dG
  refine ⟨cH * (2 * (kB + 1 + S0)) ^ dH + 1, dH * (dG + 1) + 1, by omega, by omega, ?_⟩
  intro α κ rc Q R cur C prog s₀ hQ hR hs₀
  let u := κ + Q + R + rc + cur
  let G := gluePoly cG dG (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6)
  let maxS := cur + Q * G
  let B := gluePoly cH dH (4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) +
    4 * Nat.card iE.Channel + 2 * R + maxS + 8)
  have haux := truncateRunFrom_concrete_aux cert cH dH cG dG κ rc C R maxS hstep prog Q cur
    hQ hR s₀ hs₀ le_rfl
  have hG : G ≤ S0 * (u + 1) ^ dG := by
    have hle : 4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + R + 6 + 1 ≤ kG * (u + 1) := by
      dsimp only [kG, u]; nlinarith
    have hpow := Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hle dG)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at hpow
    exact hpow
  have hmaxS : maxS ≤ (1 + S0) * (u + 1) ^ (dG + 1) := by
    have hcur : cur ≤ 1 * (u + 1) ^ (dG + 1) := by
      have h1 : cur ≤ (u + 1) ^ 1 := by rw [pow_one]; dsimp only [u]; omega
      exact (Nat.le_trans h1 (Nat.pow_le_pow_right (Nat.succ_pos u)
        (Nat.le_add_left 1 dG))).trans (by rw [one_mul])
    have hQle : Q ≤ (u + 1) ^ 1 := by rw [pow_one]; dsimp only [u]; omega
    have hQG : Q * G ≤ S0 * (u + 1) ^ (dG + 1) := by
      have := Nat.mul_le_mul hQle hG
      calc Q * G ≤ (u + 1) ^ 1 * (S0 * (u + 1) ^ dG) := this
        _ = S0 * (u + 1) ^ (dG + 1) := by ring
    dsimp only [maxS]; nlinarith
  have hB : B ≤ cH * (2 * (kB + 1 + S0)) ^ dH * (u + 1) ^ (dH * (dG + 1)) := by
    have harg : 4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
        2 * R + maxS + 8 + 1 ≤ 2 * (kB + 1 + S0) * (u + 1) ^ (dG + 1) := by
      have hu1 : (u + 1) ≤ (u + 1) ^ (dG + 1) := Nat.le_self_pow (by omega) (u + 1)
      have hconst : 4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
          2 * R + 8 + 1 ≤ kB * (u + 1) ^ (dG + 1) := by
        have hk : 4 * κ + 4 * rc + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
            2 * R + 9 ≤ kB * (u + 1) := by
          dsimp only [kB, u]; nlinarith
        exact hk.trans (Nat.mul_le_mul_left kB hu1)
      nlinarith
    have hpow := Nat.mul_le_mul_left cH (Nat.pow_le_pow_left harg dH)
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (dG + 1) dH, ← Nat.mul_assoc] at hpow
    exact hpow
  have hQB : Q * B ≤ gluePoly (cH * (2 * (kB + 1 + S0)) ^ dH + 1) (dH * (dG + 1) + 1) u := by
    have hQle : Q ≤ (u + 1) ^ 1 := by rw [pow_one]; dsimp only [u]; omega
    have h1 := Nat.mul_le_mul hQle hB
    have heq : (u + 1) ^ 1 * (cH * (2 * (kB + 1 + S0)) ^ dH * (u + 1) ^ (dH * (dG + 1))) =
        (cH * (2 * (kB + 1 + S0)) ^ dH) * (u + 1) ^ (dH * (dG + 1) + 1) := by ring
    rw [heq] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hBle : B ≤ gluePoly (cH * (2 * (kB + 1 + S0)) ^ dH + 1) (dH * (dG + 1) + 1) u :=
    hB.trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (by omega)))
  exact ⟨haux.1.mono hQB, haux.2.mono fun _ h => h.trans hBle⟩

/-- **Multi-activation truncated run extraction for `PPTCertificate`:** for any `PPTCertificate`
machine family `M`, there exist explicit polynomial constants `(c, d)` such that any query- and
request-length-bounded caller `(Q, R)` starting from an encoded initial state of length `≤ cur`
admits a reply-truncated execution `prog'` making at most `gluePoly c d (κ + Q + R + rc + cur)`
imported queries of request length at most `gluePoly c d (κ + Q + R + rc + cur)`, matching
`(M κ C).runFrom prog s₀` identically against every `rc`-reply-bounded stateful oracle. -/
theorem PPTCertificate.exists_runFrom_bounded_equiv {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α : Type} (κ rc Q R cur : ℕ) (C : Finset (Fin n))
      (prog : ProbOracleComp E α) (s₀ : (M κ C).State),
      prog.IsQueryBounded Q →
      prog.QueriesSatisfy (fun q => (iE.request q).length ≤ R) →
      ((cert.codec κ C).enc s₀).length ≤ cur →
      ∃ prog' : ProbOracleComp I (α × (M κ C).State),
        let B := gluePoly c d (κ + Q + R + rc + cur)
        prog'.IsQueryBounded B ∧
        prog'.QueriesSatisfy (fun qI => (iI.request qI).length ≤ B) ∧
        ∀ {σ : Type} (oracle : (q : ιI) → StateT σ PMF (I q)) (inv : σ → Prop),
          (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
            (iI.reply q x.1).length ≤ rc ∧ inv x.2) →
          ∀ s, inv s →
            ProbOracleComp.runWith oracle prog' s =
              ProbOracleComp.runWith oracle ((M κ C).runFrom prog s₀) s := by
  obtain ⟨c, d, hc, hd, hpoly⟩ := truncateRunFrom_concrete_poly cert
  refine ⟨c, d, hc, hd, fun κ rc Q R cur C prog s₀ hQ hR hs₀ => ?_⟩
  obtain ⟨hq, hsat⟩ := hpoly κ rc Q R cur C prog s₀ hQ hR hs₀
  exact ⟨truncateRunFrom (M κ C) iI rc prog s₀, hq, hsat,
    fun oracle inv hstepO s hs => runWith_truncateRunFrom_of_inv (M κ C) iI oracle inv hstepO
      prog s₀ s hs⟩

private theorem truncateLink_concrete_bounds {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α : Type} (κ rc Q R : ℕ) (C : Finset (Fin n))
      (prog : ProbOracleComp E α),
      prog.IsQueryBounded Q →
      prog.QueriesSatisfy (fun q => (iE.request q).length ≤ R) →
      let B := gluePoly c d (κ + Q + R + rc)
      (truncateLink (M κ C) iI rc prog).IsQueryBounded B ∧
      (truncateLink (M κ C) iI rc prog).QueriesSatisfy (fun qI => (iI.request qI).length ≤ B) := by
  obtain ⟨cI, dI, hcI, hdI, hinit⟩ := cert.init_length_le
  obtain ⟨cR, dR, hcR, hdR, hrun⟩ := truncateRunFrom_concrete_poly cert
  let kI := Nat.card (Finset (Fin n)) + 3
  let c0 := cI * kI ^ dI + 2
  refine ⟨cR * (2 * c0) ^ dR, dR * dI + 1, Nat.mul_pos hcR (pow_pos (by omega) _), by omega, ?_⟩
  intro α κ rc Q R C prog hQ hR
  let u := κ + Q + R + rc
  let cur := gluePoly cI dI (2 * κ + 2 * rc + Nat.card (Finset (Fin n)) + 2)
  have hcur : cur ≤ c0 * (u + 1) ^ dI := by
    have hk : 2 * κ + 2 * rc + Nat.card (Finset (Fin n)) + 2 + 1 ≤ kI * (u + 1) := by
      dsimp only [kI, u]; nlinarith
    have hpow := Nat.mul_le_mul_left cI (Nat.pow_le_pow_left hk dI)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at hpow
    exact hpow.trans (Nat.mul_le_mul_right _ (by dsimp only [c0]; omega))
  have hstep : gluePoly cR dR (κ + Q + R + rc + cur) ≤
      gluePoly (cR * (2 * c0) ^ dR) (dR * dI + 1) u := by
    have hu : κ + Q + R + rc + cur + 1 ≤ 2 * c0 * (u + 1) ^ dI := by
      have hu1 : u + 1 ≤ (u + 1) ^ dI := Nat.le_self_pow (by omega) (u + 1)
      have hc0 : 1 ≤ c0 := by dsimp only [c0]; omega
      dsimp only [u] at hu1 hcur ⊢
      nlinarith
    have hpow := Nat.mul_le_mul_left cR (Nat.pow_le_pow_left hu dR)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_comm dI dR] at hpow
    exact hpow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hbindQ : (truncateLink (M κ C) iI rc prog).IsQueryBounded
      (gluePoly (cR * (2 * c0) ^ dR) (dR * dI + 1) u) := by
    change (ProbOracleComp.sample (M κ C).init >>= fun s₀ =>
        Prod.fst <$> truncateRunFrom (M κ C) iI rc prog s₀).IsQueryBounded _
    refine (OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.IsQueryBounded.sample _)
        fun s₀ hs₀ => ?_).mono (by rw [Nat.zero_add])
    rw [ProbOracleComp.support_sample] at hs₀
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((hrun κ rc Q R cur C prog s₀ hQ hR (hinit κ rc C s₀ hs₀)).1.mono hstep)
  have hbindSat : (truncateLink (M κ C) iI rc prog).QueriesSatisfy
      (fun qI => (iI.request qI).length ≤ gluePoly (cR * (2 * c0) ^ dR) (dR * dI + 1) u) := by
    change (ProbOracleComp.sample (M κ C).init >>= fun s₀ =>
        Prod.fst <$> truncateRunFrom (M κ C) iI rc prog s₀).QueriesSatisfy _
    refine (OracleComp.IsCostBounded.bind_on_support (ProbOracleComp.QueriesSatisfy.sample _)
      fun s₀ hs₀ => ?_).mono (by rw [Nat.zero_add])
    rw [ProbOracleComp.support_sample] at hs₀
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      ((hrun κ rc Q R cur C prog s₀ hQ hR (hinit κ rc C s₀ hs₀)).2.mono fun _ h => h.trans hstep)
  exact ⟨hbindQ, hbindSat⟩

/-- **Multi-activation truncated linking extraction for `PPTCertificate`:** upgrades
`PPTCertificate.exists_runFrom_bounded_equiv` across `M.init` (`cert.init_length_le`), giving an
explicit polynomial `gluePoly c d (κ + Q + R + rc)` bound on `prog'` matching `M.link prog`
against every `rc`-reply-bounded stateful oracle. -/
theorem PPTCertificate.exists_link_bounded_equiv {n : ℕ} {ιI ιE : Type}
    {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {α : Type} (κ rc Q R : ℕ) (C : Finset (Fin n))
      (prog : ProbOracleComp E α),
      prog.IsQueryBounded Q →
      prog.QueriesSatisfy (fun q => (iE.request q).length ≤ R) →
      ∃ prog' : ProbOracleComp I α,
        let B := gluePoly c d (κ + Q + R + rc)
        prog'.IsQueryBounded B ∧
        prog'.QueriesSatisfy (fun qI => (iI.request qI).length ≤ B) ∧
        ∀ {σ : Type} (oracle : (q : ιI) → StateT σ PMF (I q)) (inv : σ → Prop),
          (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
            (iI.reply q x.1).length ≤ rc ∧ inv x.2) →
          ∀ s, inv s →
            ProbOracleComp.runWith oracle prog' s =
              ProbOracleComp.runWith oracle ((M κ C).link prog) s := by
  obtain ⟨c, d, hc, hd, hpoly⟩ := truncateLink_concrete_bounds cert
  refine ⟨c, d, hc, hd, fun κ rc Q R C prog hQ hR => ?_⟩
  obtain ⟨hq, hsat⟩ := hpoly κ rc Q R C prog hQ hR
  exact ⟨truncateLink (M κ C) iI rc prog, hq, hsat,
    fun oracle inv hstepO s hs => runWith_truncateLink_eq_link (M κ C) iI oracle inv hstepO
      prog s hs⟩

/-! ### 3. Concrete runtime schedules and `ControlProfile` extraction (`UC.PPT.Execution`) -/

/-- Extract a `RuntimeBudget.IsPolynomial` schedule and `WithinRuntime` proof for
`(M κ C).link (Z κ z)` from `Environment.IsPPT.link`. -/
theorem Environment.IsPPT.exists_polyRuntimeSchedule_link
    {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    {draw : Computational.Sampler} {cap : ℕ → ℕ}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (hMR : Machine.IsReplyBounded M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (C : Finset (Fin n)) (hdraw : IsPPTOn encUnary encBits draw) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, Computational.WithinRuntime party' adv' κ (budget κ)
        (fun κ z => (M κ C).link (Z κ z)) draw) :=
  Computational.exists_polyRuntimeSchedule (hZ.link hM hMR C) hdraw cap hcap

/-- Extract a `RuntimeBudget.IsPolynomial` schedule for `(M κ C).link (Z κ z)` under a
reachable `ComputableInPolyTime` reply cap (`Environment.IsPPT.link_of_reachable`). -/
theorem Environment.IsPPT.exists_polyRuntimeSchedule_link_of_reachable
    {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    {draw : Computational.Sampler} {cap_out : ℕ → ℕ}
    (hZ : Z.IsPPT party adv)
    (hM : Machine.IsPPTFamily M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (State : Type)
      (oracle : (WordInterface.exec party' adv').Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      RepliesFitOn (M e.secParam C) (WordInterface.exec party' adv') (WordInterface.exec party adv)
        e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO)
    (hdraw : IsPPTOn encUnary encBits draw) (hcap_out : PolynomiallyBounded cap_out) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap_out κ ≤ (budget κ).replyCap) ∧
      (∀ κ, Computational.WithinRuntime party' adv' κ (budget κ)
        (fun κ z => (M κ C).link (Z κ z)) draw) :=
  Computational.exists_polyRuntimeSchedule (hZ.link_of_reachable hM C cap hcap hreach)
    hdraw cap_out hcap_out

/-- Extract a `RuntimeBudget.IsPolynomial` schedule for `absorbAdversary C A Z`. -/
theorem Environment.IsPPT.exists_polyRuntimeSchedule_absorbAdversary
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR} {A : Adversary n AdvQ AdvR NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {draw : Computational.Sampler} {cap : ℕ → ℕ}
    (hZ : Z.IsPPT party adv) (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv))
    (C : Finset (Fin n)) (hdraw : IsPPTOn encUnary encBits draw) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, Computational.WithinRuntime party net κ (budget κ)
        (UC.absorbAdversary C A Z) draw) :=
  Computational.exists_polyRuntimeSchedule (hZ.absorbAdversary hA hAR C) hdraw cap hcap

/-- Extract a `RuntimeBudget.IsPolynomial` schedule for `absorbHybrid C ρ Z`. -/
theorem Environment.IsPPT.exists_polyRuntimeSchedule_absorbHybrid
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {draw : Computational.Sampler} {cap : ℕ → ℕ}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net subParty) (WordInterface.protocol party net))
    (C : Finset (Fin n)) (hdraw : IsPPTOn encUnary encBits draw) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, Computational.WithinRuntime subParty (WordPort.sum subParty nq) κ (budget κ)
        (UC.absorbHybrid C ρ Z) draw) :=
  Computational.exists_polyRuntimeSchedule (hZ.absorbHybrid hparty hρ hρR C) hdraw cap hcap

/-- Concrete finite-control `ControlProfile` realization for a full strict-PPT UC
execution `exec π A C Z` as a uniform program of `(κ, z)`. -/
theorem isPPT_exec_controlProfile {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsPPT party net)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol party net))
    (hA : A.IsPPT (WordPort.sum party net) adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv))
    (hZ : Z.IsPPT party adv) (C : Finset (Fin n)) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      ∀ k, WithinControlProfile (encProd encUnary encBits) encBool k b
        (fun x => exec π A C Z x.1 x.2) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_exec hparty hπ hπR hA hAR hZ C).on

/-- Concrete finite-control `ControlProfile` realization (`samplePrepareControlProfile`) for
sampling an auxiliary input `z ← draw κ` and running `exec π A C Z κ z`, matching
`Computational.sampled (exec π A C Z) draw`. -/
theorem isPPT_sampled_exec_controlProfile {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {draw : Computational.Sampler}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : π.IsPPT party net)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol party net))
    (hA : A.IsPPT (WordPort.sum party net) adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv))
    (hZ : Z.IsPPT party adv) (C : Finset (Fin n))
    (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ κ, (draw κ >>= fun z => exec π A C Z κ z).eval =
        Computational.sampled (exec π A C Z) draw κ) ∧
      ∀ k, WithinControlProfile encUnary encBool k B
        (fun κ => draw κ >>= fun z => exec π A C Z κ z) := by
  obtain ⟨b, hbPoly, hb⟩ := isPPT_exec_controlProfile hparty hπ hπR hA hAR hZ C
  obtain ⟨kG, sG, c, d, -, -, hsp⟩ := ControlTime.exists_withinControlProfile_samplePrepare
    hdraw (ComputableInPolyTime.of_eq (encIn := encProd encUnary encBits)
      (encOut := encProd encUnary encBits) (f := id) fun _ => rfl)
  refine ⟨samplePrepareControlProfile kG sG c d b,
    polynomiallyBounded_samplePrepareSteps hbPoly, fun κ => by
      simp only [Computational.sampled, ProbComp.eval_bind], fun k => hsp k b _ (hb k)⟩

end Cslib.Crypto.Protocols.UC

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols.UC _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 4. Concrete query-and-request UC budgets (`PPTEnvBudget`, `WithinPPTEnv`) and PPT linking -/

/-- Concrete query-count, normalized request-length, reply-truncation, and auxiliary-input budget
for a UC environment–sampler pair `(Z, draw)` at one security parameter. -/
structure PPTEnvBudget where
  /-- Maximum number of external oracle queries issued by the equivalent bounded environment. -/
  queries : ℕ
  /-- Maximum encoded `WordInterface.request` payload length of any external query. -/
  reqLen : ℕ
  /-- Reply-prefix truncation cap covered by the execution. -/
  replyCap : ℕ
  /-- Upper bound on auxiliary-input word lengths emitted by `draw κ`. -/
  auxLen : ℕ
  deriving DecidableEq

/-- Componentwise order on `PPTEnvBudget`. -/
@[expose] def PPTEnvBudget.Le (a b : PPTEnvBudget) : Prop :=
  a.queries ≤ b.queries ∧ a.reqLen ≤ b.reqLen ∧ a.replyCap ≤ b.replyCap ∧ a.auxLen ≤ b.auxLen

/-- A schedule `budget : ℕ → PPTEnvBudget` is polynomial when each of its four coordinates is
`PolynomiallyBounded` in `κ`. -/
structure PPTEnvBudget.IsPolynomial (budget : ℕ → PPTEnvBudget) : Prop where
  /-- Query count bound is polynomially bounded. -/
  queries_poly : PolynomiallyBounded fun κ => (budget κ).queries
  /-- Request payload length bound is polynomially bounded. -/
  reqLen_poly : PolynomiallyBounded fun κ => (budget κ).reqLen
  /-- Reply-prefix cap is polynomially bounded. -/
  replyCap_poly : PolynomiallyBounded fun κ => (budget κ).replyCap
  /-- Auxiliary-input length bound is polynomially bounded. -/
  auxLen_poly : PolynomiallyBounded fun κ => (budget κ).auxLen

/-- Concrete `(queries, reqLen, replyCap, auxLen)` UC environment–sampler admissibility at `κ`:
`draw` emits words of length at most `b.auxLen`, and `Z κ z` agrees on every
`b.replyCap`-reply-bounded stateful oracle (for all `z.length ≤ b.auxLen`) with an environment
`Z'` making at most `b.queries` external queries whose encoded `WordInterface.request` lengths
are at most `b.reqLen`. -/
@[expose] def WithinPPTEnv {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ : ℕ) (b : PPTEnvBudget) (Z : Environment n I O Q R) (draw : Sampler) : Prop :=
  WithinAuxLen κ b.auxLen draw ∧
  ∃ Z' : Environment n I O Q R,
    (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.queries) ∧
    (∀ κ' z', (Z' κ' z').QueriesSatisfy fun q =>
      ((WordInterface.exec party control).request q).length ≤ b.reqLen) ∧
    ∀ z, z.length ≤ b.auxLen →
      ∀ {σ : Type}
        (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
        (inv : σ → Prop),
        (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
          ((WordInterface.exec party control).reply q x.1).length ≤ b.replyCap ∧ inv x.2) →
        ∀ s, inv s →
          (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
            (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst

/-- Monotonicity of `WithinPPTEnv` in `(queries, reqLen, auxLen)` when keeping `replyCap` fixed. -/
theorem WithinPPTEnv.mono_bounds {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ : ℕ} {b₁ b₂ : PPTEnvBudget} {Z : Environment n I O Q R} {draw : Sampler}
    (h : WithinPPTEnv party control κ b₁ Z draw)
    (hq : b₁.queries ≤ b₂.queries) (hr : b₁.reqLen ≤ b₂.reqLen)
    (hc : b₂.replyCap = b₁.replyCap) (ha : b₁.auxLen = b₂.auxLen) :
    WithinPPTEnv party control κ b₂ Z draw := by
  rcases h with ⟨haux, Z', hZ'q, hZ'r, hEq⟩
  refine ⟨ha ▸ haux, Z', fun κ' z' => (hZ'q κ' z').mono hq,
    fun κ' z' => (hZ'r κ' z').mono fun _ h => h.trans hr, ?_⟩
  intro z hz σ oracle inv hstep s hs
  exact hEq z (ha ▸ hz) oracle inv (fun q st hst x hx =>
    ⟨(hstep q st hst x hx).1.trans hc.le, (hstep q st hst x hx).2⟩) s hs

private theorem runWith_lowerWith_of_inv_ppt {ι : Type} {E : ι → Type} {α σ : Type}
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
  · simp only [WordInterface.lowerQuery, WordInterface.encodeOracle_eq_functionOracle,
      WordInterface.toOracleCodec, OracleCodec.functionOracle, I.decodeQuery_request, ↓reduceIte,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    change (oracle q s).map (Prod.map id id) = _
    rw [show (⇑(I.reply q) <$> oracle q) (id s) =
        (oracle q s).map (Prod.map (I.reply q) id) from rfl, PMF.map_comp, PMF.map_comp]
    refine PMF.map_congr_on_support (oracle q s) _ _ fun ⟨r, s'⟩ hm => ?_
    simp only [Function.comp_def, Prod.map, id_eq,
      List.take_of_length_le (hstep q s hs (r, s') hm).1, I.decodeReply_reply]

private theorem queriesSatisfy_simulate_of {ι₁ ι₂ α : Type} {S₁ : ι₁ → Type} {S₂ : ι₂ → Type}
    {p₁ : ι₁ → Prop} {p₂ : ι₂ → Prop}
    {handler : (q : ι₁) → ProbOracleComp S₂ (S₁ q)}
    (hh : ∀ q, p₁ q → (handler q).QueriesSatisfy p₂)
    {prog : ProbOracleComp S₁ α} (hp : prog.QueriesSatisfy p₁) :
    (ProbOracleComp.simulate handler prog).QueriesSatisfy p₂ := by
  induction prog with
  | pure a => exact .pure a
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont).QueriesSatisfy p₁ at hp
      have hcont := (OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2
      change (ProbOracleComp.simulate handler
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).QueriesSatisfy p₂
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun u => ih u (hcont u)
    | inr q =>
      change (ProbOracleComp.query q >>= cont).QueriesSatisfy p₁ at hp
      obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
      change (ProbOracleComp.simulate handler (ProbOracleComp.query q >>= cont)).QueriesSatisfy p₂
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      exact (hh q hq).bind fun a => ih a (hcont a)

private theorem exists_requestNormalize_poly_le {ι : Type} {E : ι → Type} (i : WordInterface E) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (ch : i.Channel) (w : List Bool),
      (i.requestNormalize ch w).length ≤
        gluePoly c d (2 * Nat.card i.Channel + w.length + 2) := by
  obtain ⟨c, d, hc, hd, hle⟩ :=
    exists_le_gluePoly_of_polyBounded i.computable_requestNormalize.polyBounded_length
  refine ⟨c, d, hc, hd, fun ch w => (hle (ch, w)).trans (gluePoly_mono_right c d ?_)⟩
  have hch := length_encFinite_lt ch
  enc_len

/-- **Upgraded runtime-to-query-and-request extraction:** from `WithinEnvControlTime` at
`replyCap`, extracts for every `rc ≤ replyCap` an equivalent environment `Z'` making at most
`b.steps` external oracle queries whose `WordInterface.request` bit-lengths are bounded by
`gluePoly cN dN (2 * Nat.card iface.Channel + b.steps + 2)`. -/
theorem exists_queryAndReqBounded_equiv_of_withinEnvControlTime
    {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R} :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ∀ {κ replyCap auxLen rc : ℕ} {b : StageControlBudget} {Z : Environment n I O Q R},
        WithinEnvControlTime party control κ replyCap auxLen b Z → rc ≤ replyCap →
        ∃ Z' : Environment n I O Q R,
          (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
          (∀ κ' z', (Z' κ' z').QueriesSatisfy fun q =>
            ((WordInterface.exec party control).request q).length ≤
              gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
                b.steps + 2)) ∧
          ∀ z, z.length ≤ auxLen →
            ∀ {σ : Type}
              (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
              (inv : σ → Prop),
              (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
                ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2) →
              ∀ s, inv s →
                (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
                  (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst := by
  let iface := WordInterface.exec party control
  obtain ⟨cN, dN, hcN, hdN, hnorm⟩ := exists_requestNormalize_poly_le iface
  refine ⟨cN, dN, hcN, hdN, fun {κ replyCap auxLen rc b Z} hZ hrc => ?_⟩
  obtain ⟨T, k, Control, _, M, _, _, hTle, hM⟩ := hZ
  let lift (cw : iface.Channel × List Bool) : ProbOracleComp (execSpec n I O Q R) (List Bool) :=
    iface.reply (iface.decodeQuery cw.1 cw.2) <$>
      ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)
  let Z' : Environment n I O Q R := fun κ' z => Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ', rc, z⟩))
  refine ⟨Z', fun κ' z => ?_, fun κ' z => ?_, fun z hz σ oracle inv hstep s hs => ?_⟩
  · have hsimExt : ProbOracleComp.IsQueryBounded (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ', rc, z⟩))) b.steps := by
      rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
      refine (M.query_bounds_runOracle b.steps (encEnvParam ⟨κ', rc, z⟩)).1.interpret fun
        | .inl m => OracleComp.IsCostBounded.query (Sum.inl m)
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (Sum.inr _))
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hsimExt
  · dsimp only [Z']
    change OracleComp.QueriesSatisfy _ (_ <$> _)
    rw [OracleComp.queriesSatisfy_map_iff]
    refine queriesSatisfy_simulate_of (p₁ := fun cw => cw.2.length ≤ b.steps) (fun cw hcw => ?_)
      (M.query_bounds_runOracle b.steps (encEnvParam ⟨κ', rc, z⟩)).2
    change OracleComp.QueriesSatisfy _ (_ <$> _)
    rw [OracleComp.queriesSatisfy_map_iff]
    refine ProbOracleComp.QueriesSatisfy.query ?_
    rw [(iface.request_decodeQuery cw.1 cw.2).2]
    dsimp only [iface] at hnorm hcw ⊢
    exact (hnorm cw.1 cw.2).trans (gluePoly_mono_right cN dN (by omega))
  · have hsim : ProbOracleComp.runWith oracle (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) s =
        ProbOracleComp.runWith (iface.encodeOracle oracle)
          (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s := by
      rw [ProbOracleComp.runWith_simulate_eta]
      congr 1; funext ⟨ch, w⟩ t
      simp only [lift, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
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
    rw [ProbOracleComp.runWith_map, hsim, ← hpad, ← hlaw, ProbOracleComp.runWith_map,
      PMF.map_comp, PMF.map_comp]
    have hid : ((Prod.fst ∘ Prod.map Decoder.bool.decode (id : σ → σ)) ∘
        Prod.map (⇑encBool) (id : σ → σ)) = Prod.fst := by
      funext ⟨b', t⟩
      simp only [Function.comp_def, Prod.map, id_eq, Decoder.decode_enc]
    rw [hid, runWith_lowerWith_of_inv_ppt iface oracle inv hstep (Z _ z) s hs]

/-- Extract `WithinPPTEnv` from `WithinRuntime` with explicit polynomial request-length bound
in `b.env.steps`. -/
theorem withinPPTEnv_of_withinRuntime {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R} :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ∀ {κ : ℕ} {b : RuntimeBudget} {Z : Environment n I O Q R} {draw : Sampler},
        WithinRuntime party control κ b Z draw →
        WithinPPTEnv party control κ
          ⟨b.env.steps, gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
            b.env.steps + 2), b.replyCap, b.auxLen⟩ Z draw := by
  obtain ⟨cN, dN, hcN, hdN, hex⟩ := exists_queryAndReqBounded_equiv_of_withinEnvControlTime
    (party := party) (control := control)
  refine ⟨cN, dN, hcN, hdN, fun h => ?_⟩
  obtain ⟨hEnv, -, hAux⟩ := h
  obtain ⟨Z', hZ'q, hZ'r, hEq⟩ := hex hEnv le_rfl
  exact ⟨hAux, Z', hZ'q, hZ'r, hEq⟩

private theorem runWith_fst_truncateRunFrom {ιI ιE α External : Type}
    {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (rc : ℕ)
    (oracle : (q : ιI) → StateT External PMF (I q))
    (prog : ProbOracleComp E α) (h : M.State) (ext : External) :
    let oracleM : (q : ιE) → StateT (M.State × External) PMF (E q) := fun q st =>
      (ProbOracleComp.runWith oracle (truncateTyped iI rc ((M.handle q).run st.1)) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    (ProbOracleComp.runWith oracle (Prod.fst <$> truncateRunFrom M iI rc prog h) ext).map
        Prod.fst =
      (ProbOracleComp.runWith oracleM prog (h, ext)).map Prod.fst := by
  intro oracleM
  rw [ProbOracleComp.runWith_map, truncateRunFrom, ProbOracleComp.runWith_run_interpret]
  simp only [PMF.map_comp, Function.comp_def, oracleM]
  rfl

/-- **Explicit-bound PPT linking transformer on `WithinPPTEnv`:** given any `PPTCertificate` machine
`M` and explicit reply bound `boundM : ℕ → ℕ → ℕ` covering `M`'s exported replies along
`lowerWith`, linking `M κ C` preserves `WithinPPTEnv` with explicit `gluePoly` cost transformer in
`(κ, b.queries, b.reqLen, rcOut)`. -/
theorem WithinPPTEnv.link_of_bound {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    (cert : PPTCertificate M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (boundM : ℕ → ℕ → ℕ)
    (hMR : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ AdvQ)
      (s : (M κ C).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party' adv') rcOut
          (((M κ C).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundM κ rcOut) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
      {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
      boundM κ rcOut ≤ b.replyCap →
      WithinPPTEnv party adv κ b Z draw →
      WithinPPTEnv party' adv' κ
        ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
          gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
        (fun κ' z => (M κ' C).link (Z κ' z)) draw := by
  let iI := WordInterface.exec party' adv'
  let iE := WordInterface.exec party adv
  obtain ⟨c, d, hc, hd, hlink⟩ := truncateLink_concrete_bounds cert
  refine ⟨c, d, hc, hd, fun {κ rcOut} C {b Z draw} hcap ⟨haux, Z', hZq, hZr, hEqZ⟩ => ?_⟩
  refine ⟨haux, fun κ' z' => truncateLink (M κ C) iI rcOut (Z' κ' z'),
    fun κ' z' => (hlink (α := Bool) κ rcOut b.queries b.reqLen C (Z' κ' z') (hZq κ' z')
      (hZr κ' z')).1,
    fun κ' z' => (hlink (α := Bool) κ rcOut b.queries b.reqLen C (Z' κ' z') (hZq κ' z')
      (hZr κ' z')).2,
    fun z hz σ oracle inv hstepO s hs => ?_⟩
  have htrL := congrArg (PMF.map Prod.fst)
    (runWith_truncateLink_eq_link (M κ C) iI oracle inv hstepO (Z κ z) s hs)
  rw [← htrL]
  let oracleM : (q : (Fin n × In) ⊕ AdvQ) → StateT ((M κ C).State × σ) PMF _ := fun q st =>
    (ProbOracleComp.runWith oracle (truncateTyped iI rcOut (((M κ C).handle q).run st.1)) st.2).map
      fun ⟨⟨a, b'⟩, c'⟩ => (a, b', c')
  have hstepM : ∀ q st, inv st.2 → ∀ x ∈ (oracleM q st).support,
      (iE.reply q x.1).length ≤ b.replyCap ∧ inv x.2.2 := by
    rintro q ⟨sM, t⟩ ht ⟨r, sM', t'⟩ hx
    simp only [oracleM, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨⟨r', sM''⟩, t''⟩, hmem, heq⟩
    cases heq
    have hinv' : inv t'' := runWith_invariant oracle inv
      (fun q' st' hst' y hy => (hstepO q' st' hst' y hy).2) _ t ht hmem
    have hlow : (r', sM'') ∈ OracleComp.support
        (ProbOracleComp.lowerWith iI rcOut (((M κ C).handle q).run sM)) :=
      mem_support_lowerWith_of_truncateTyped iI rcOut _
        (ProbOracleComp.mem_support_of_mem oracle hmem)
    exact ⟨(hMR κ rcOut C q sM _ hlow).trans hcap, hinv'⟩
  simp only [truncateLink, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_
  obtain ⟨st₀, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs₀
  rw [runWith_fst_truncateRunFrom (M κ C) iI rcOut oracle (Z κ z) st₀ s,
    runWith_fst_truncateRunFrom (M κ C) iI rcOut oracle (Z' κ z) st₀ s]
  exact hEqZ z hz oracleM (fun st => inv st.2) hstepM (st₀, s) hs

/-- **General PPT linking transformer on `WithinPPTEnv`:** upgrades `WithinPPTEnv.link_of_bound`
using any `Machine.IsReplyBounded M`, extracting the polynomial reply-cap floor `gluePoly cR dR`
alongside the `gluePoly c d` query-and-request transformer. -/
theorem WithinPPTEnv.link {n : ℕ} {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    (cert : PPTCertificate M (WordInterface.exec party' adv') (WordInterface.exec party adv))
    (hMR : Machine.IsReplyBounded M
      (WordInterface.exec party' adv') (WordInterface.exec party adv)) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
        {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
        gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
        WithinPPTEnv party adv κ b Z draw →
        WithinPPTEnv party' adv' κ
          ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
            gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
          (fun κ' z => (M κ' C).link (Z κ' z)) draw := by
  obtain ⟨bound, hpoly, hle⟩ := hMR
  obtain ⟨cR, dR, hcR, hdR, hcd⟩ := exists_le_gluePoly_of_polyBounded hpoly
  let boundM : ℕ → ℕ → ℕ := fun κ rc =>
    gluePoly cR dR (2 * κ + 2 * rc + Nat.card (Finset (Fin n)) + 2)
  have hMR' : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ AdvQ)
      (s : (M κ C).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party' adv') rcOut
          (((M κ C).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundM κ rcOut :=
    fun κ rcOut C q s x hx =>
    (hle ⟨κ, rcOut, C⟩ q s x hx).trans
      ((hcd ⟨κ, rcOut, C⟩).trans
        (gluePoly_mono_right cR dR (length_encPPTParam_le ⟨κ, rcOut, C⟩)))
  obtain ⟨c, d, hc, hd, hlink⟩ := WithinPPTEnv.link_of_bound cert boundM hMR'
  refine ⟨c, d, cR, dR, hc, hd, hcR, hdR, fun {κ rcOut} C {b Z draw} hcap h => ?_⟩
  exact hlink C hcap h

/-- Concrete adversary absorption (`absorbAdversary C A Z`) on `WithinPPTEnv` under an explicit
reply-cap bound for `liftAdversary A`. -/
theorem WithinPPTEnv.absorbAdversary_of_bound {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hA : A.IsPPT net adv) (boundA : ℕ → ℕ → ℕ)
    (hAR : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ AdvQ)
      (s : (liftAdversary (A κ C)).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party net) rcOut
          (((liftAdversary (A κ C)).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundA κ rcOut) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
      {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
      boundA κ rcOut ≤ b.replyCap →
      WithinPPTEnv party adv κ b Z draw →
      WithinPPTEnv party net κ
        ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
          gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
        (absorbAdversary C A Z) draw := by
  obtain ⟨cert⟩ := hA.liftAdversary (party := party)
  exact WithinPPTEnv.link_of_bound cert boundA hAR

/-- General concrete adversary absorption (`absorbAdversary C A Z`) on `WithinPPTEnv` for any
reply-bounded strict-PPT adversary `A` (`A.IsPPT` + `Machine.IsReplyBounded`). -/
theorem WithinPPTEnv.absorbAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR} {A : Adversary n AdvQ AdvR NetQ NetR}
    (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv)) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
        {Z : Environment n In Out AdvQ AdvR} {draw : Sampler},
        gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
        WithinPPTEnv party adv κ b Z draw →
        WithinPPTEnv party net κ
          ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
            gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
          (absorbAdversary C A Z) draw := by
  obtain ⟨cert⟩ := hA.liftAdversary (party := party)
  exact WithinPPTEnv.link cert (hAR.liftRight (iL := WordInterface.net party))

/-- General concrete hybrid protocol absorption (`absorbHybrid C ρ Z`) on `WithinPPTEnv` for any
reply-bounded strict-PPT hybrid protocol `ρ` (`ρ.IsPPT` + `Machine.IsReplyBounded`). -/
theorem WithinPPTEnv.absorbHybrid {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net subParty)
      (WordInterface.protocol party net)) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
        {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))} {draw : Sampler},
        gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
        WithinPPTEnv party (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq)))
          κ b Z draw →
        WithinPPTEnv subParty (WordPort.sum subParty nq) κ
          ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
            gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
          (absorbHybrid C ρ Z) draw := by
  obtain ⟨cert⟩ := (hρ.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt hparty
  exact WithinPPTEnv.link cert (hρR.hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt

/-! ### 5. `ConcreteProfile.ofPPTBudget`, PPT witness transfers, runtime bridge, and sharpness -/

/-- Lift an asymptotic `UC.Computational.Profile` and reply-cap floor `minCap : ℕ → ℕ` into a
`PPTEnvBudget`-indexed `ConcreteProfile`. -/
@[expose] def ConcreteProfile.ofPPTBudget {n : ℕ} {I O NQ NR Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) (minCap : ℕ → ℕ) :
    ConcreteProfile n I O NQ NR Q R PPTEnvBudget where
  adversary := p.Eligible control
  tester κ b A C Z draw :=
    p.tester A C Z ∧ minCap κ ≤ b.replyCap ∧ WithinPPTEnv party control κ b Z draw

/-- Extract a `PPTEnvBudget.IsPolynomial` schedule for any strict-PPT `(Z, draw)` and polynomial
reply-cap schedule `cap`. -/
theorem exists_polyPPTEnvSchedule {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {Z : Environment n I O Q R} {draw : Sampler}
    (hZ : Z.IsPPT party control) (hdraw : IsPPTOn encUnary encBits draw)
    (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → PPTEnvBudget,
      PPTEnvBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinPPTEnv party control κ (budget κ) Z draw) := by
  obtain ⟨cN, dN, -, -, hex⟩ := withinPPTEnv_of_withinRuntime (party := party) (control := control)
  obtain ⟨rb, hrbPoly, hcapR, hrun⟩ := exists_polyRuntimeSchedule hZ hdraw cap hcap
  let budget : ℕ → PPTEnvBudget := fun κ =>
    ⟨(rb κ).env.steps,
      gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
        (rb κ).env.steps + 2),
      (rb κ).replyCap, (rb κ).auxLen⟩
  have hreqPoly : PolynomiallyBounded fun κ => (budget κ).reqLen := by
    change PolynomiallyBounded fun κ => cN * (2 * Nat.card _ + (rb κ).env.steps + 2 + 1) ^ dN
    exact (PolynomiallyBounded.const cN).mul
      ((((PolynomiallyBounded.const (2 * Nat.card _)).add hrbPoly.env_poly.steps_poly).add
        (.const 3)).pow dN)
  exact ⟨budget, ⟨hrbPoly.env_poly.steps_poly, hreqPoly, hrbPoly.replyCap_poly,
    hrbPoly.auxLen_poly⟩, hcapR, fun κ => hex (hrun κ)⟩

/-- Concrete-to-asymptotic recovery from `ConcreteProfile.ofPPTBudget` to
`UC.Computational.Witness`. -/
theorem ConcreteWitness.toWitness_pptBudget {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (w : ConcreteWitness (ConcreteProfile.ofPPTBudget party control p minCap₁)
      (ConcreteProfile.ofPPTBudget party control t minCap₂) X F A S Φ ε)
    (hneg : ∀ budget : ℕ → PPTEnvBudget, PPTEnvBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    Witness party control p t X F A S :=
  w.toWitness PPTEnvBudget.IsPolynomial id
    (fun _ _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ := exists_polyPPTEnvSchedule hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- **Concrete black-box dummy-adversary lift (explicit reply bound):** lifts any dummy-adversary
`ConcreteWitness` on `ConcreteProfile.ofPPTBudget` to any `Adversary.IsPPT` satisfying an
explicit reply bound `boundA` (`boundA κ (targetCap κ) ≤ minCap κ`), with concrete `gluePoly`
adversary-absorption cost transformer and no `A.PolyBounded` call assumption. -/
theorem ConcreteWitness.of_dummy_ppt_of_bound {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {ResDum₂ : Type*}
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {adv : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {pDum : Profile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {minCap minCap' minCapDum targetCap : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {Φ_D : ℕ → PPTEnvBudget → ResDum₂} {ε_D : ℕ → PPTEnvBudget → ℝ≥0}
    (child : ConcreteWitness (ConcreteProfile.ofPPTBudget party net pDum minCapDum) tDum
      X F (dummyAdversary n _ _) D Φ_D ε_D)
    (hA : A.IsPPT net adv)
    (boundA : ℕ → ℕ → ℕ)
    (hAR : ∀ (κ rcOut : ℕ) (C : Finset (Fin n)) (q : (Fin n × I) ⊕ Q)
      (s : (liftAdversary (A κ C)).State), ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.exec party net) rcOut
          (((liftAdversary (A κ C)).handle q).run s)),
      ((WordInterface.exec party adv).reply q x.1).length ≤ boundA κ rcOut)
    (hsim : (ConcreteProfile.ofPPTBudget party adv t minCap').adversary (compSim D A))
    (htarg : ∀ κ, minCapDum κ ≤ targetCap κ)
    (hcapA : ∀ κ, boundA κ (targetCap κ) ≤ minCap κ)
    (hmin : ∀ κ, minCap' κ ≤ minCap κ)
    (hpDum_asym : ∀ C Z, p.tester A C Z → pDum.tester (dummyAdversary n _ _) C
      (absorbAdversary C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim D A) C Z) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ConcreteWitness (ConcreteProfile.ofPPTBudget party adv p minCap)
        (ConcreteProfile.ofPPTBudget party adv t minCap') X F A (compSim D A)
        (fun _ r => r)
        (fun κ r => ε_D κ ⟨gluePoly c d (κ + r.queries + r.reqLen + targetCap κ),
          gluePoly c d (κ + r.queries + r.reqLen + targetCap κ), targetCap κ, r.auxLen⟩) := by
  obtain ⟨c, d, hc, hd, habs⟩ := WithinPPTEnv.absorbAdversary_of_bound hA boundA hAR
  refine ⟨c, d, hc, hd, ?_⟩
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    ⟨gluePoly c d (κ + r.queries + r.reqLen + targetCap κ),
      gluePoly c d (κ + r.queries + r.reqLen + targetCap κ), targetCap κ, r.auxLen⟩
  exact ConcreteWitness.of_dummy child Φ_absorb (fun _ r => r) hsim
    (fun κ r C Z draw hp => ⟨hpDum_asym C Z hp.1, htarg κ,
      habs C ((hcapA κ).trans hp.2.1) hp.2.2⟩)
    (fun κ r C Z draw hp _ => ⟨ht_asym C Z hp.1, (hmin κ).trans hp.2.1, hp.2.2⟩)

/-- **General concrete black-box dummy-adversary lift:** lifts any dummy-adversary
`ConcreteWitness` on `ConcreteProfile.ofPPTBudget` to any reply-bounded `A.IsPPT` (without
`A.PolyBounded`), deriving `gluePoly cR dR` and `gluePoly c d` directly from
`Machine.IsReplyBounded`. -/
theorem ConcreteWitness.of_dummy_ppt {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type} {ResDum₂ : Type*}
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {adv : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {pDum : Profile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) ResDum₂}
    {minCap minCap' minCapDum : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {Φ_D : ℕ → PPTEnvBudget → ResDum₂} {ε_D : ℕ → PPTEnvBudget → ℝ≥0}
    (child : ConcreteWitness (ConcreteProfile.ofPPTBudget party net pDum minCapDum) tDum
      X F (dummyAdversary n _ _) D Φ_D ε_D)
    (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv))
    (hsim : (ConcreteProfile.ofPPTBudget party adv t minCap').adversary (compSim D A))
    (hmin : ∀ κ, minCap' κ ≤ minCap κ)
    (hpDum_asym : ∀ C Z, p.tester A C Z → pDum.tester (dummyAdversary n _ _) C
      (absorbAdversary C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim D A) C Z) :
    ∃ c d cR dR : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ((∀ κ, gluePoly cR dR
          (2 * κ + 2 * minCapDum κ + Nat.card (Finset (Fin n)) + 2) ≤ minCap κ) →
        ConcreteWitness (ConcreteProfile.ofPPTBudget party adv p minCap)
          (ConcreteProfile.ofPPTBudget party adv t minCap') X F A (compSim D A)
          (fun _ r => r)
          (fun κ r => ε_D κ ⟨gluePoly c d (κ + r.queries + r.reqLen + minCapDum κ),
            gluePoly c d (κ + r.queries + r.reqLen + minCapDum κ), minCapDum κ, r.auxLen⟩)) := by
  obtain ⟨c, d, cR, dR, hc, hd, hcR, hdR, habs⟩ := WithinPPTEnv.absorbAdversary hA hAR
  refine ⟨c, d, cR, dR, hc, hd, hcR, hdR, fun hcap => ?_⟩
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    ⟨gluePoly c d (κ + r.queries + r.reqLen + minCapDum κ),
      gluePoly c d (κ + r.queries + r.reqLen + minCapDum κ), minCapDum κ, r.auxLen⟩
  exact ConcreteWitness.of_dummy child Φ_absorb (fun _ r => r) hsim
    (fun κ r C Z draw hp => ⟨hpDum_asym C Z hp.1, le_rfl,
      habs C ((hcap κ).trans hp.2.1) hp.2.2⟩)
    (fun κ r C Z draw hp _ => ⟨ht_asym C Z hp.1, (hmin κ).trans hp.2.1, hp.2.2⟩)

/-- **Concrete single-child UC composition for strict-PPT hybrid protocols:** lifts any
dummy-adversary child `ConcreteWitness` through a reply-bounded strict-PPT hybrid protocol `P`
(`P.IsPPT` + `Machine.IsReplyBounded`) on `ConcreteProfile.ofPPTBudget` with an explicit
`gluePoly` hybrid absorption transformer. -/
theorem concreteOneChildWitness_ppt {n : ℕ}
    {I O N B J K XQ XR FQ FR Q R : Type} {ResChild₂ : Type*}
    {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
    {sub : WordPort (Fin n × J) (Option K)} {subNetX : WordPort XQ XR}
    {adv : WordPort Q R}
    (P : HybridProtocol n I O N B J K)
    (X : Protocol n J K XQ XR) (F : Protocol n J K FQ FR)
    (D : ExecAdversary n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR))
    {p : Profile n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R}
    {t : Profile n I O (N ⊕ RoutedNetQ n J FQ) (B ⊕ RoutedNetR K FR) Q R}
    {px : Profile n J K XQ XR (RoutedNetQ n J XQ) (RoutedNetR K XR)}
    {pf : ConcreteProfile n J K FQ FR (RoutedNetQ n J XQ) (RoutedNetR K XR) ResChild₂}
    {minCap minCap' minCapChild : ℕ → ℕ}
    {Φ_child : ℕ → PPTEnvBudget → ResChild₂} {ε_child : ℕ → PPTEnvBudget → ℝ≥0}
    (child : ConcreteWitness
      (ConcreteProfile.ofPPTBudget sub (WordPort.sum sub subNetX) px minCapChild)
      pf X F (dummyAdversary n _ _) D Φ_child ε_child)
    (A : ExecAdversary n I O (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hP : P.IsPPT party raw sub)
    (hPR : Machine.IsReplyBounded P (WordInterface.net sub) (WordInterface.protocol party raw))
    (hA : A.IsPPT (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNetX))) adv)
    (hAR : Machine.IsReplyBounded A
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNetX))))
      (WordInterface.net adv))
    (hsim : (ConcreteProfile.ofPPTBudget party adv t minCap').adversary (compSim (hybridSim D) A))
    (hmin : ∀ κ, minCap' κ ≤ minCap κ)
    (hpx_asym : ∀ C Z, p.tester A C Z →
      px.tester (dummyAdversary n _ _) C (innerTester P C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim (hybridSim D) A) C Z) :
    ∃ cA dA cRA dRA cP dP cRP dRP : ℕ,
      1 ≤ cA ∧ 1 ≤ dA ∧ 1 ≤ cRA ∧ 1 ≤ dRA ∧ 1 ≤ cP ∧ 1 ≤ dP ∧ 1 ≤ cRP ∧ 1 ≤ dRP ∧
      (∀ rcMid : ℕ → ℕ,
        (∀ κ, gluePoly cRA dRA
          (2 * κ + 2 * rcMid κ + Nat.card (Finset (Fin n)) + 2) ≤ minCap κ) →
        (∀ κ, gluePoly cRP dRP
          (2 * κ + 2 * minCapChild κ + Nat.card (Finset (Fin n)) + 2) ≤ rcMid κ) →
        ConcreteWitness (ConcreteProfile.ofPPTBudget party adv p minCap)
          (ConcreteProfile.ofPPTBudget party adv t minCap')
          (compose P X) (compose P F) A (compSim (hybridSim D) A)
          (fun _ r => r)
          (fun κ r =>
            let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
            ε_child κ ⟨gluePoly cP dP (κ + mid + mid + minCapChild κ),
              gluePoly cP dP (κ + mid + mid + minCapChild κ), minCapChild κ, r.auxLen⟩)) := by
  obtain ⟨cA, dA, cRA, dRA, hcA, hdA, hcRA, hdRA, habsA⟩ :=
    WithinPPTEnv.absorbAdversary hA hAR
  obtain ⟨cP, dP, cRP, dRP, hcP, hdP, hcRP, hdRP, habsP⟩ :=
    WithinPPTEnv.absorbHybrid (nq := subNetX) hparty hP hPR
  refine ⟨cA, dA, cRA, dRA, cP, dP, cRP, dRP,
    hcA, hdA, hcRA, hdRA, hcP, hdP, hcRP, hdRP, fun rcMid hcapA hcapP => ?_⟩
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
    ⟨gluePoly cP dP (κ + mid + mid + minCapChild κ),
      gluePoly cP dP (κ + mid + mid + minCapChild κ), minCapChild κ, r.auxLen⟩
  refine concreteOneChildWitness P X F D child A Φ_absorb (fun _ r => r) hsim ?_ ?_
  · intro κ r C Z draw hp
    refine ⟨hpx_asym C Z hp.1, le_rfl, ?_⟩
    have hZ' := habsA C ((hcapA κ).trans hp.2.1) hp.2.2
    exact habsP C (hcapP κ) hZ'
  · intro κ r C Z draw hp _
    exact ⟨ht_asym C Z hp.1, (hmin κ).trans hp.2.1, hp.2.2⟩

/-- Lift any `ConcreteWitness` over `ConcreteProfile.ofPPTBudget` to `ConcreteProfile.ofRuntime`,
mapping `RuntimeBudget` steps through `withinPPTEnv_of_withinRuntime`. -/
theorem ConcreteWitness.of_pptBudget_runtime {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (w : ConcreteWitness (ConcreteProfile.ofPPTBudget party control p minCap₁)
      (ConcreteProfile.ofPPTBudget party control t minCap₂) X F A S Φ ε)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester S C Z) :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
        (ConcreteProfile.ofRuntime party control t minCap₂) X F A S
        (fun _ r => r)
        (fun κ r => ε κ ⟨r.env.steps,
          gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
            r.env.steps + 2),
          r.replyCap, r.auxLen⟩) := by
  obtain ⟨cN, dN, hcN, hdN, hex⟩ :=
    withinPPTEnv_of_withinRuntime (party := party) (control := control)
  refine ⟨cN, dN, hcN, hdN, w.eligible, fun κ r C Z draw h => ?_, fun κ r C Z draw h => ?_⟩
  · exact ⟨ht_asym C Z h.1, (hmin κ).trans h.2.1, h.2.2⟩
  · exact w.bound κ _ C Z draw ⟨h.1, h.2.1, hex h.2.2⟩

/-- Lift any `ConcreteEmulates` over `ConcreteProfile.ofPPTBudget` to
`ConcreteProfile.ofRuntime`. -/
theorem ConcreteEmulates.of_pptBudget_runtime {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}
    (h : ConcreteEmulates (ConcreteProfile.ofPPTBudget party control p minCap₁)
      (ConcreteProfile.ofPPTBudget party control t minCap₂) X F Φ ε)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (ht_asym : ∀ A S C Z, p.Eligible control A → t.Eligible control S →
      p.tester A C Z → t.tester S C Z) :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ConcreteEmulates (ConcreteProfile.ofRuntime party control p minCap₁)
        (ConcreteProfile.ofRuntime party control t minCap₂) X F
        (fun _ r => r)
        (fun κ r => ε κ ⟨r.env.steps,
          gluePoly cN dN (2 * Nat.card (WordInterface.exec party control).Channel +
            r.env.steps + 2),
          r.replyCap, r.auxLen⟩) := by
  obtain ⟨cN, dN, hcN, hdN, hex⟩ :=
    withinPPTEnv_of_withinRuntime (party := party) (control := control)
  refine ⟨cN, dN, hcN, hdN, fun A hA => ?_⟩
  obtain ⟨S, w⟩ := h A hA
  refine ⟨S, w.eligible, fun κ r C Z draw hr => ?_, fun κ r C Z draw hr => ?_⟩
  · exact ⟨ht_asym A S C Z hA w.eligible hr.1, (hmin κ).trans hr.2.1, hr.2.2⟩
  · exact w.bound κ _ C Z draw ⟨hr.1, hr.2.1, hex hr.2.2⟩

/-! ### 6. Concrete strict-PPT adversary instantiation and `< 1` sharpness witness -/

section PPTSharpness

open UCSharpnessInternal

private def bitNetStep (_ : Finset (Fin 1)) (q : RoutedNetQ 1 Bool Unit) (_ : Bool) :
    ProbOracleComp (netSpec (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (RoutedNetR Bool Unit × Bool) :=
  (fun r => (r, true)) <$> queryNet q

private noncomputable def twoStateRelayAdv :
    Adversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  fun _ C => { State := Bool, init := pure false, handle := bitNetStep C }

private theorem twoStateRelayAdv_isPPT :
    twoStateRelayAdv.IsPPT bitNetPort bitNetPort := by
  let dec : Decoder encBool := Decoder.bool
  refine ⟨PPTCertificate.ofFiniteNetwork false bitNetStep bitNetPort bitNetPort encBool dec 1
    (fun s => by cases s <;> simp [encBool_apply]) fun C q s => ?_⟩
  have hquery := (WordInterface.net bitNetPort).isOraclePPTOn_lowerWith_query
    (input := encUnary) (query := fun _ : ℕ => q) (limit := id)
    (ComputableInPolyTime.const ())
    (ComputableInPolyTime.const ((WordInterface.net bitNetPort).request q))
    ComputableInPolyTime.id'
  have hmap : ComputableInPolyTime
      (fun w : List Bool => (bitNetPort.replyDecoder.decode w, true))
      encBits (encProd bitNetPort.reply encBool) := by
    have _ := bitNetPort.replyDecoder.computableInPolyTime
    polytime
  refine (hquery.map hmap).congr fun limit _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  rw [bitNetStep, queryNet]
  simp only [id_eq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  rw [Functor.map_map, Functor.map_map]
  have hrep : (WordInterface.net bitNetPort).reply q = bitNetPort.reply := rfl
  have hdec : (WordInterface.net bitNetPort).decodeReply q = bitNetPort.replyDecoder.decode := rfl
  simp only [hrep, hdec, bitNetPort.replyDecoder.decode_enc]
  rw [Functor.map_map]
  rfl

private theorem length_bitNetReply_le (r : RoutedNetR Bool Unit) :
    (bitNetPort.reply r).length ≤ 3 := by
  rcases r with o | u
  · cases o with
    | none => decide
    | some b => cases b <;> decide
  · cases u; decide

private theorem length_bitExecReply_le (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit) :
    ∀ r : execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q,
      ((WordInterface.exec bitPartyPort bitNetPort).reply q r).length ≤ 3 := by
  rcases q with ⟨i, x⟩ | q
  · fin_cases i
    cases x <;>
      · rintro (_ | b)
        · decide
        · cases b <;> decide
  · exact fun r => length_bitNetReply_le r

private theorem twoStateRelayAdv_ne_dummy :
    twoStateRelayAdv ≠ dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) := by
  intro h
  have hcard : Nat.card (twoStateRelayAdv 0 ∅).State =
      Nat.card ((dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) 0 ∅).State :=
    congrArg (fun f => Nat.card (f 0 ∅).State) h
  simp [twoStateRelayAdv, dummyAdversary, Machine.id] at hcard

private noncomputable def pptZeroProto : Protocol 1 Bool Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => pure (some false)
        | .inr _ => pure () }

private noncomputable def pptCoinProto (b num : ℕ) : Protocol 1 Bool Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, x) =>
          if x then StateT.lift (ProbOracleComp.sample
            ((fun k => some (decide (k < num))) <$> ProbComp.sampleBinaryNat b))
          else pure (some false)
        | .inr _ => pure () }

private noncomputable def pptTriggerEnv :
    Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => (fun r => r.getD false) <$> queryParty 0 true

private theorem isPPT_pptTriggerEnv : pptTriggerEnv.IsPPT bitPartyPort bitNetPort := by
  let iface := WordInterface.exec bitPartyPort bitNetPort
  have hq := iface.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ : EnvParam => (Sum.inl (0, true) : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit))
    (limit := fun e => e.replyBound)
    (ComputableInPolyTime.const (iface.channel (.inl (0, true))))
    (ComputableInPolyTime.const (iface.request (.inl (0, true))))
    (by polytime)
  have hmap : ComputableInPolyTime
      (fun w : List Bool => (bitPartyPort.replyDecoder.decode w).getD false)
      encBits encBool := by
    have _ := bitPartyPort.replyDecoder.computableInPolyTime
    polytime
  refine (hq.map hmap).congr fun e _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  rw [pptTriggerEnv, queryParty]
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  rw [Functor.map_map, Functor.map_map]
  have hrep : iface.reply (.inl (0, true)) = bitPartyPort.reply := rfl
  have hdec : iface.decodeReply (.inl (0, true)) = bitPartyPort.replyDecoder.decode := rfl
  simp only [hrep, hdec, bitPartyPort.replyDecoder.decode_enc]
  dsimp only [iface] at hdec ⊢
  rw [hdec, Functor.map_map]
  rfl

private theorem eval_pptCoin (b num : ℕ) (hlt : num < 2 ^ b) :
    (ProbComp.eval ((fun k => decide (k < num)) <$> ProbComp.sampleBinaryNat b)) true =
      ((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) := by
  rw [ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp, PMF.map_apply]
  simp only [Function.comp_def]
  have hcard :
      ((Finset.univ : Finset (Fin (2 ^ b))).filter (fun i : Fin (2 ^ b) => (i : ℕ) < num)).card =
        num := by
    let s := Finset.range num
    have hbij : ((Finset.univ : Finset (Fin (2 ^ b))).filter
        (fun i : Fin (2 ^ b) => (i : ℕ) < num)).card = s.card := by
      refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_range] at hi ⊢
        exact hi
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        simp only [s, Finset.mem_range] at hk
        exact ⟨⟨k, hk.trans hlt⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := true),
    decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard,
    div_eq_mul_inv]
  push_cast
  rfl

private theorem closeTo_pptZero_pptCoin_handle (b num : ℕ) (hlt : num < 2 ^ b) (κ : ℕ)
    (C : Finset (Fin 1)) (q : (Fin 1 × Bool) ⊕ Unit) (s : Unit) :
    CloseTo
      ((Machine.closeEval (((pptZeroProto κ C).handle q).run s)).map (Prod.map _root_.id id))
      (Machine.closeEval (((pptCoinProto b num κ C).handle q).run s))
      (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hx : x = true
    · subst hx
      cases s
      simp only [pptZeroProto, pptCoinProto, StateT.run_pure, Machine.closeEval_pure,
        PMF.pure_map, Prod.map, id_eq]
      have hcoin : CloseTo (PMF.pure false)
          (ProbComp.eval ((fun k => decide (k < num)) <$> ProbComp.sampleBinaryNat b))
          (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
        rw [Game.closeTo_iff_advantage_le, Game.advantage_pure_false_left, Game.succProbability,
          eval_pptCoin b num hlt, ENNReal.toNNReal_coe]
      have hmap := hcoin.map (fun bit : Bool => (some bit, ()))
      rw [show ((if True then StateT.lift (ProbOracleComp.sample
          ((fun k => some (decide (k < num))) <$> ProbComp.sampleBinaryNat b))
          else pure (some false)).run PUnit.unit) =
          (fun a => (a, PUnit.unit)) <$> ProbOracleComp.sample
            ((fun k => some (decide (k < num))) <$> ProbComp.sampleBinaryNat b) by
        simp only [ite_true, StateT.run_lift, map_eq_bind_pure_comp]
        rfl]
      rw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp]
      simp only [PMF.pure_map, PMF.map_comp, ProbComp.eval_map, Function.comp_def] at hmap
      simpa only [Function.comp_def] using hmap
    · have hxf : x = false := by cases x <;> simp_all
      subst hxf
      simp only [pptZeroProto, pptCoinProto, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        Machine.closeEval_pure, PMF.pure_map, Prod.map, id_eq]
      exact (CloseTo.refl _).mono zero_le
  · simp only [pptZeroProto, pptCoinProto, StateT.run_pure, Machine.closeEval_pure,
      PMF.pure_map, Prod.map, id_eq]
    exact (CloseTo.refl _).mono zero_le

private theorem closeEval_runFrom_eq_runWith {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) (s : M.State) :
    Machine.closeEval (M.runFrom prog s) =
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s := by
  induction prog generalizing s with
  | pure a =>
    change Machine.closeEval (M.runFrom (pure a) s) =
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) (pure a) s
    rw [Machine.runFrom_pure, Machine.closeEval_pure, ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      change Machine.closeEval (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) s) =
        ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st))
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) s
      rw [Machine.runFrom_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        Machine.closeEval_bind, Machine.runFrom_sample, Machine.closeEval_map,
        Machine.closeEval_sample, PMF.bind_map, PMF.bind_map]
      simp only [Function.comp_def]
      exact PMF.bind_congr_on_support _ _ _ fun u _ => ih u s
    | inr q =>
      change Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
        ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st))
          (ProbOracleComp.query q >>= cont) s
      rw [Machine.runFrom_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        Machine.closeEval_bind, Machine.runFrom_query]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ _ => ih a s'

private theorem concreteWitness_pptSharpness_dummy (b num : ℕ) (hlt : num < 2 ^ b) :
    let p := ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort
      (Profile.all bitNetPort) (fun _ => 3)
    ConcreteWitness p p pptZeroProto (pptCoinProto b num)
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (fun _ r => r)
      (fun _ r => (r.queries : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
  intro p
  refine ⟨⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩, fun _ _ _ _ _ h => h, ?_⟩
  intro κ r C Z draw ⟨_, hcap, haux, Z', hZq, _, hEqZ⟩
  rw [← Game.closeTo_iff_advantage_le]
  refine CloseTo.bind_right (draw κ).eval fun z hz => ?_
  have hzLen : z.length ≤ r.auxLen := haux z hz
  let M₁ := corruptRouter C (pptZeroProto κ C)
  let M₂ := corruptRouter C (pptCoinProto b num κ C)
  have heq1 : (M₁.run (Z κ z)).eval = (M₁.run (Z' κ z)).eval := by
    rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    refine PMF.bind_congr_on_support _ _ _ fun s₀ _ => ?_
    rw [closeEval_runFrom_eq_runWith, closeEval_runFrom_eq_runWith]
    exact hEqZ z hzLen (fun q s => Machine.closeEval ((M₁.handle q).run s)) (fun _ => True)
      (fun q s _ x _ => ⟨(length_bitExecReply_le q x.1).trans hcap, trivial⟩) s₀ trivial
  have heq2 : (M₂.run (Z κ z)).eval = (M₂.run (Z' κ z)).eval := by
    rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    refine PMF.bind_congr_on_support _ _ _ fun s₀ _ => ?_
    rw [closeEval_runFrom_eq_runWith, closeEval_runFrom_eq_runWith]
    exact hEqZ z hzLen (fun q s => Machine.closeEval ((M₂.handle q).run s)) (fun _ => True)
      (fun q s _ x _ => ⟨(length_bitExecReply_le q x.1).trans hcap, trivial⟩) s₀ trivial
  rw [exec_dummyAdversary, exec_dummyAdversary]
  change CloseTo (M₁.run (Z κ z)).eval (M₂.run (Z κ z)).eval _
  rw [heq1, heq2]
  have hinit : CloseTo (M₁.init.eval.map id) M₂.init.eval 0 := by
    change CloseTo ((PMF.pure ()).map id) (PMF.pure ()) 0
    rw [PMF.map_id]
    exact (CloseTo.refl _).mono zero_le
  have hc := Machine.closeTo_eval_run_of_isQueryBounded M₁ M₂ id
    (δ := 0) (ε := (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞))
    hinit
    (fun q s => closeTo_closeEval_corruptRouter_handle C (pptZeroProto κ C) (pptCoinProto b num κ C)
      id (fun q' s' => closeTo_pptZero_pptCoin_handle b num hlt κ C q' s') q s)
    (hZq κ z)
  rw [zero_add, ← ENNReal.coe_natCast, ← ENNReal.coe_mul] at hc
  exact hc

private theorem eval_exec_pptZeroProto
    (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    (κ : ℕ) (z : List Bool) :
    (exec pptZeroProto A ∅ pptTriggerEnv κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hstep : ∀ s, (Machine.closeEval
      ((execMachine pptZeroProto A κ ∅).runFrom (pptTriggerEnv κ z) s)).map Prod.fst =
      PMF.pure false := fun s => by
    rw [pptTriggerEnv, Machine.runFrom_map, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem pptZeroProto A κ ∅ (by simp)]
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter] at s ⊢
    rw [show ((pptZeroProto κ ∅).handle (.inl (0, true))).run s.2 = pure (some false, s.2) from rfl]
    rw [Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_pure,
      PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl
  simp_rw [hstep]
  exact PMF.bind_const _ _

private theorem eval_exec_pptCoinProto (b num : ℕ)
    (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    (κ : ℕ) (z : List Bool) :
    (exec (pptCoinProto b num) A ∅ pptTriggerEnv κ z).eval =
      ProbComp.eval ((fun k => decide (k < num)) <$> ProbComp.sampleBinaryNat b) := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hstep : ∀ s, (Machine.closeEval
      ((execMachine (pptCoinProto b num) A κ ∅).runFrom (pptTriggerEnv κ z) s)).map Prod.fst =
      ProbComp.eval ((fun k => decide (k < num)) <$> ProbComp.sampleBinaryNat b) := fun s => by
    rw [pptTriggerEnv, Machine.runFrom_map, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem (pptCoinProto b num) A κ ∅ (by simp)]
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter] at s ⊢
    rw [show ((pptCoinProto b num κ ∅).handle (.inl (0, true))).run s.2 =
        (fun a => (a, s.2)) <$> ProbOracleComp.sample
          ((fun k => some (decide (k < num))) <$> ProbComp.sampleBinaryNat b) from by
      dsimp only [pptCoinProto]
      simp only [↓reduceIte, StateT.run_lift, map_eq_bind_pure_comp]
      rfl]
    rw [Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_map,
      Machine.closeEval_sample, ProbComp.eval_map, ProbComp.eval_map,
      PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    simp only [Function.comp_def, Prod.map, Option.getD_some]
  simp_rw [hstep]
  exact PMF.bind_const _ _

private theorem twoStateRelayAdv_compSim_isPPT :
    (compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      twoStateRelayAdv).IsPPT bitNetPort bitNetPort :=
  twoStateRelayAdv_isPPT.comp_of_replyBounded_subsingleton
    (Adversary.isPPT_dummyAdversary 1 bitNetPort)
    ⟨fun _ => 3, PolyBounded.const 3, fun _ _ _ x _ => length_bitNetReply_le x.1⟩
    fun _ _ => inferInstanceAs (Subsingleton PUnit)

private theorem exists_twoStateRelayAdv_lift_constants :
    ∃ c d cN dN : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cN ∧ 1 ≤ dN ∧
      ∀ b num : ℕ, num < 2 ^ b →
        let pPPT := ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort
          (Profile.all bitNetPort) (fun _ => 3)
        let pRun := ConcreteProfile.ofRuntime bitPartyPort bitNetPort
          (Profile.all bitNetPort) (fun _ => 3)
        let S := compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
          twoStateRelayAdv
        ConcreteWitness pPPT pPPT pptZeroProto (pptCoinProto b num) twoStateRelayAdv S
          (fun _ r => r)
          (fun κ r => (gluePoly c d (κ + r.queries + r.reqLen + 3) : ℝ≥0) *
            ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
        ConcreteWitness pRun pRun pptZeroProto (pptCoinProto b num) twoStateRelayAdv S
          (fun _ r => r)
          (fun κ r =>
            (gluePoly c d (κ + r.env.steps +
              gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
                r.env.steps + 2) + 3) : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
  obtain ⟨c, d, hc, hd, habs⟩ := WithinPPTEnv.absorbAdversary_of_bound twoStateRelayAdv_isPPT
    (fun _ _ => 3) fun _ _ _ q _ x _ => length_bitExecReply_le q x.1
  obtain ⟨cN, dN, hcN, hdN, hex⟩ :=
    withinPPTEnv_of_withinRuntime (party := bitPartyPort) (control := bitNetPort)
  refine ⟨c, d, cN, dN, hc, hd, hcN, hdN, fun b num hlt => ?_⟩
  let S := compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    twoStateRelayAdv
  let pPPT := ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort
    (Profile.all bitNetPort) (fun _ => 3)
  let pRun := ConcreteProfile.ofRuntime bitPartyPort bitNetPort
    (Profile.all bitNetPort) (fun _ => 3)
  have hW_ppt : ConcreteWitness pPPT pPPT pptZeroProto (pptCoinProto b num) twoStateRelayAdv S
      (fun _ r => r)
      (fun κ r => (gluePoly c d (κ + r.queries + r.reqLen + 3) : ℝ≥0) *
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) := by
    refine ConcreteWitness.of_dummy (p := pPPT) (t := pPPT)
      (concreteWitness_pptSharpness_dummy b num hlt)
      (fun κ r => ⟨gluePoly c d (κ + r.queries + r.reqLen + 3),
        gluePoly c d (κ + r.queries + r.reqLen + 3), 3, r.auxLen⟩)
      (fun _ r => r) ⟨twoStateRelayAdv_compSim_isPPT, trivial⟩ ?_ ?_
    · intro κ r C Z draw hp
      exact ⟨trivial, le_rfl, habs C hp.2.1 hp.2.2⟩
    · intro κ r C Z draw hp _
      exact hp
  have hW_run : ConcreteWitness pRun pRun pptZeroProto (pptCoinProto b num) twoStateRelayAdv S
      (fun _ r => r)
      (fun κ r =>
        (gluePoly c d (κ + r.env.steps +
          gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
            r.env.steps + 2) + 3) : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) :=
    ⟨⟨twoStateRelayAdv_compSim_isPPT, trivial⟩, fun _ _ _ _ _ h => h, fun κ r C Z draw h => by
      let rP : PPTEnvBudget :=
        ⟨r.env.steps,
          gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
            r.env.steps + 2),
          r.replyCap, r.auxLen⟩
      exact hW_ppt.bound κ rP C Z draw ⟨trivial, h.2.1, hex h.2.2⟩⟩
  exact ⟨hW_ppt, hW_run⟩

/-- **Parameterized `< 1` concrete PPT-adversary sharpness and non-vacuity witness:**
constructs a concrete non-dummy two-state strict-PPT adversary `A` (`A.IsPPT net net`,
`A ≠ dummyAdversary`), explicit `ConcreteWitness`es on both `ConcreteProfile.ofPPTBudget` and
`ConcreteProfile.ofRuntime`, polynomial schedules witnessing exact distinguishing advantage
`(num / 2 ^ b : ℝ≥0) < 1`, refutations of `ConcreteWitness` / `ConcreteEmulates` below
`num / 2 ^ b` on both profiles, and asymptotic `¬ Witness` / `¬ EmulatesOn`. -/
theorem exists_ppt_concreteWitness_sharpness (b num : ℕ) (hnum : 0 < num) (hlt : num < 2 ^ b) :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (A S : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (c d cN dN : ℕ),
      1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cN ∧ 1 ≤ dN ∧
      A.IsPPT net net ∧
      A ≠ dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) ∧
      let pPPT := ConcreteProfile.ofPPTBudget party net (Profile.all net) (fun _ => 3)
      let pRun := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      ConcreteWitness pPPT pPPT X Y A S (fun _ r => r)
        (fun κ r => (gluePoly c d (κ + r.queries + r.reqLen + 3) : ℝ≥0) *
          ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
      ConcreteWitness pRun pRun X Y A S (fun _ r => r)
        (fun κ r =>
          (gluePoly c d (κ + r.env.steps +
            gluePoly cN dN (2 * Nat.card (WordInterface.exec party net).Channel +
              r.env.steps + 2) + 3) : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b)) ∧
      ∃ (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
        (draw : Sampler) (budgetPPT : ℕ → PPTEnvBudget) (budgetRun : ℕ → RuntimeBudget),
        Z.IsPPT party net ∧
        IsPPTOn encUnary encBits draw ∧
        PPTEnvBudget.IsPolynomial budgetPPT ∧
        (∀ κ, 3 ≤ (budgetPPT κ).replyCap) ∧
        (∀ κ, WithinPPTEnv party net κ (budgetPPT κ) Z draw) ∧
        RuntimeBudget.IsPolynomial budgetRun ∧
        (∀ κ, 3 ≤ (budgetRun κ).replyCap) ∧
        (∀ κ, WithinRuntime party net κ (budgetRun κ) Z draw) ∧
        (∀ S' κ, Game.advantage (sampled (exec X A ∅ Z) draw κ)
          (sampled (exec Y S' ∅ Z) draw κ) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b < 1) ∧
        (∀ S' Φ ε, (∃ κ, ε κ (budgetPPT κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteWitness pPPT pPPT X Y A S' Φ ε) ∧
        (∀ Φ ε, (∃ κ, ε κ (budgetPPT κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteEmulates pPPT pPPT X Y Φ ε) ∧
        (∀ S' Φ ε, (∃ κ, ε κ (budgetRun κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteWitness pRun pRun X Y A S' Φ ε) ∧
        (∀ Φ ε, (∃ κ, ε κ (budgetRun κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteEmulates pRun pRun X Y Φ ε) ∧
        (∀ S', ¬ Witness party net (Profile.all net) (Profile.all net) X Y A S') ∧
        ¬ EmulatesOn party net (Profile.all net) (Profile.all net) X Y := by
  obtain ⟨c, d, cN, dN, hc, hd, hcN, hdN, hLift⟩ := exists_twoStateRelayAdv_lift_constants
  obtain ⟨hW_ppt, hW_run⟩ := hLift b num hlt
  let draw : Sampler := fun _ => pure [true]
  have hdraw : IsPPTOn encUnary encBits draw :=
    show IsPPTOn encUnary encBits (fun _ => pure [true]) by realize_ppt
  obtain ⟨budgetPPT, hpolyPPT, hcapPPT, hwithinPPT⟩ :=
    exists_polyPPTEnvSchedule isPPT_pptTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  obtain ⟨budgetRun, hpolyRun, hcapRun, hwithinRun⟩ :=
    exists_polyRuntimeSchedule isPPT_pptTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  have hadv : ∀ S' κ, Game.advantage (sampled (exec pptZeroProto twoStateRelayAdv ∅ pptTriggerEnv)
      draw κ) (sampled (exec (pptCoinProto b num) S' ∅ pptTriggerEnv) draw κ) =
      (num : ℝ≥0) / (2 : ℝ≥0) ^ b := fun S' κ => by
    simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind, eval_exec_pptZeroProto,
      eval_exec_pptCoinProto, Game.advantage_pure_false_left, Game.succProbability,
      eval_pptCoin b num hlt, ENNReal.toNNReal_coe]
  have hlt_one : ((num : ℝ≥0) / (2 : ℝ≥0) ^ b) < 1 :=
    (div_lt_one (pow_pos two_pos b)).mpr (by exact_mod_cast hlt)
  have hpos_adv : (0 : ℝ≥0) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b :=
    div_pos (Nat.cast_pos.mpr hnum) (pow_pos two_pos b)
  have not_cw : ∀ {Res : Type}
      (p : ConcreteProfile 1 Bool Bool Unit Unit
        (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) Res) (r : ℕ → Res),
      (∀ κ, p.tester κ (r κ) twoStateRelayAdv ∅ pptTriggerEnv draw) →
      ∀ S' Φ ε, (∃ κ, ε κ (r κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
        ¬ ConcreteWitness p p pptZeroProto (pptCoinProto b num) twoStateRelayAdv S' Φ ε :=
    fun _ r hr S' Φ ε ⟨κ, hltε⟩ hw => by
      have hb := hw.bound κ (r κ) ∅ pptTriggerEnv draw (hr κ)
      rw [hadv S' κ] at hb
      exact absurd (hb.trans_lt hltε) (lt_irrefl _)
  have hP : ∀ κ, (ConcreteProfile.ofPPTBudget bitPartyPort bitNetPort (Profile.all bitNetPort)
      (fun _ => 3)).tester κ (budgetPPT κ) twoStateRelayAdv ∅ pptTriggerEnv draw :=
    fun κ => ⟨trivial, hcapPPT κ, hwithinPPT κ⟩
  have hR : ∀ κ, (ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort)
      (fun _ => 3)).tester κ (budgetRun κ) twoStateRelayAdv ∅ pptTriggerEnv draw :=
    fun κ => ⟨trivial, hcapRun κ, hwithinRun κ⟩
  have not_w : ∀ S', ¬ Witness bitPartyPort bitNetPort (Profile.all bitNetPort)
      (Profile.all bitNetPort) pptZeroProto (pptCoinProto b num) twoStateRelayAdv S' :=
    fun S' hw => by
      have hneg := hw.close ∅ pptTriggerEnv ⟨isPPT_pptTriggerEnv, trivial⟩ draw hdraw
      have hEq : (fun κ => Game.advantage
          (sampled (exec pptZeroProto twoStateRelayAdv ∅ pptTriggerEnv) draw κ)
          (sampled (exec (pptCoinProto b num) S' ∅ pptTriggerEnv) draw κ)) =
          fun _ => (num : ℝ≥0) / (2 : ℝ≥0) ^ b := funext (hadv S')
      have hlim := hneg 0
      simp only [hEq, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
      exact hpos_adv.ne' hlim
  exact ⟨pptZeroProto, pptCoinProto b num, bitPartyPort, bitNetPort, twoStateRelayAdv,
    compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) twoStateRelayAdv,
    c, d, cN, dN, hc, hd, hcN, hdN, twoStateRelayAdv_isPPT, twoStateRelayAdv_ne_dummy,
    hW_ppt, hW_run, pptTriggerEnv, draw, budgetPPT, budgetRun, isPPT_pptTriggerEnv, hdraw,
    hpolyPPT, hcapPPT, hwithinPPT, hpolyRun, hcapRun, hwithinRun, hadv, hlt_one,
    not_cw _ budgetPPT hP,
    fun Φ ε hltε hCE => let ⟨S', hw⟩ := hCE twoStateRelayAdv ⟨twoStateRelayAdv_isPPT, trivial⟩
      not_cw _ budgetPPT hP S' Φ ε hltε hw,
    not_cw _ budgetRun hR,
    fun Φ ε hltε hCE => let ⟨S', hw⟩ := hCE twoStateRelayAdv ⟨twoStateRelayAdv_isPPT, trivial⟩
      not_cw _ budgetRun hR S' Φ ε hltε hw,
    not_w,
    fun hE => let ⟨S', hw⟩ := hE twoStateRelayAdv ⟨twoStateRelayAdv_isPPT, trivial⟩; not_w S' hw⟩

/-- Non-trivial `< 1` regime instantiation of `exists_ppt_concreteWitness_sharpness`: exhibits
concrete protocols, a strict-PPT non-dummy adversary `A`, a concrete sampler/environment pair, and
explicit `PPTEnvBudget` / `RuntimeBudget` witnesses whose concrete `ConcreteWitness` error bounds
on both `ConcreteProfile.ofPPTBudget` and `ConcreteProfile.ofRuntime` are strictly below `1` while
the distinguishing advantage is strictly positive. -/
theorem exists_ppt_concreteWitness_lt_one :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (A S : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (εPPT : ℕ → PPTEnvBudget → ℝ≥0) (εRun : ℕ → RuntimeBudget → ℝ≥0)
      (rPPT : PPTEnvBudget) (rRun : RuntimeBudget)
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (draw : Sampler),
      let pPPT := ConcreteProfile.ofPPTBudget party net (Profile.all net) (fun _ => 3)
      let pRun := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      A.IsPPT net net ∧
      ConcreteWitness pPPT pPPT X Y A S (fun _ r => r) εPPT ∧
      ConcreteWitness pRun pRun X Y A S (fun _ r => r) εRun ∧
      WithinPPTEnv party net 0 rPPT Z draw ∧ 3 ≤ rPPT.replyCap ∧
      WithinRuntime party net 0 rRun Z draw ∧ 3 ≤ rRun.replyCap ∧
      εPPT 0 rPPT < 1 ∧
      εRun 0 rRun < 1 ∧
      0 < Game.advantage (sampled (exec X A ∅ Z) draw 0)
        (sampled (exec Y S ∅ Z) draw 0) := by
  obtain ⟨c, d, cN, dN, -, -, -, -, hLift⟩ := exists_twoStateRelayAdv_lift_constants
  let draw : Sampler := fun _ => pure [true]
  have hdraw : IsPPTOn encUnary encBits draw := by
    change IsPPTOn encUnary encBits (fun _ => pure [true])
    realize_ppt
  obtain ⟨budgetPPT, -, hcapPPT, hwithinPPT⟩ :=
    exists_polyPPTEnvSchedule isPPT_pptTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  obtain ⟨budgetRun, -, hcapRun, hwithinRun⟩ :=
    exists_polyRuntimeSchedule isPPT_pptTriggerEnv hdraw (fun _ => 3) (PolynomiallyBounded.const 3)
  let rP := budgetPPT 0
  let rR := budgetRun 0
  let kPPT := gluePoly c d (0 + rP.queries + rP.reqLen + 3)
  let kRun := gluePoly c d (0 + rR.env.steps +
    gluePoly cN dN (2 * Nat.card (WordInterface.exec bitPartyPort bitNetPort).Channel +
      rR.env.steps + 2) + 3)
  let b := max kPPT kRun + 1
  have hlt : 1 < 2 ^ b := by
    have : b ≥ 1 := by omega
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) this
  obtain ⟨hW_ppt, hW_run⟩ := hLift b 1 hlt
  have hkPPT_lt : kPPT < 2 ^ b :=
    (Nat.le_max_left kPPT kRun).trans_lt ((Nat.lt_succ_self _).trans
      (Nat.lt_pow_self (a := 2) (n := b) (by decide)))
  have hkRun_lt : kRun < 2 ^ b :=
    (Nat.le_max_right kPPT kRun).trans_lt ((Nat.lt_succ_self _).trans
      (Nat.lt_pow_self (a := 2) (n := b) (by decide)))
  refine ⟨pptZeroProto, pptCoinProto b 1, bitPartyPort, bitNetPort, twoStateRelayAdv,
    compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) twoStateRelayAdv,
    _, _, rP, rR, pptTriggerEnv, draw, twoStateRelayAdv_isPPT, hW_ppt, hW_run,
    hwithinPPT 0, hcapPPT 0, hwithinRun 0, hcapRun 0, ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos b
    simp only [Nat.cast_one, mul_one_div, div_lt_one hpos]
    exact_mod_cast hkPPT_lt
  · have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos b
    simp only [Nat.cast_one, mul_one_div, div_lt_one hpos]
    exact_mod_cast hkRun_lt
  · have hL : sampled (exec pptZeroProto twoStateRelayAdv ∅ pptTriggerEnv) draw 0 =
        PMF.pure false := by
      simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind, eval_exec_pptZeroProto]
    have hR : sampled (exec (pptCoinProto b 1)
        (compSim (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
          twoStateRelayAdv) ∅ pptTriggerEnv) draw 0 =
        ProbComp.eval ((fun k => decide (k < 1)) <$> ProbComp.sampleBinaryNat b) := by
      simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind, eval_exec_pptCoinProto]
    rw [hL, hR, Game.advantage_pure_false_left, Game.succProbability, eval_pptCoin b 1 hlt,
      ENNReal.toNNReal_coe]
    exact div_pos (by norm_num : (0 : ℝ≥0) < (1 : ℕ)) (pow_pos (two_pos : (0 : ℝ≥0) < 2) b)

end PPTSharpness

end Cslib.Crypto.Protocols.UC.Computational
