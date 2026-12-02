/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Interactive.AuxZK
import CslibFrontier.Computability.Interactive.Sumcheck
import CslibFrontierTests.EfficientSimulators
import CslibFrontierTests.InteractiveKnowledgeSound
import CslibFrontierTests.UnboundedSimulators

/-!
# Tests for auxiliary-input zero knowledge and product composition of interactive reductions

This test module exercises `CslibFrontier.Computability.Interactive.AuxZK`:

1. **Auxiliary-input zero knowledge** (`PerfectHVZK`, `AuxHVZK`, `PerfectAuxHVZK`,
   `Reduction.UnboundedAuxZK`, `Reduction.UnboundedIOPAuxZK`, `EfficientAuxHVZK`,
   `EfficientAuxZKFor`, `ComputationalHVZK`, `ComputationalAuxHVZK`, `ComputationalAuxZKFor`):
   * Positive instances on `sendWitness (fun x w => w = x)` and `Sumcheck.round`, including
     statistical full-message malicious-verifier zero knowledge (`Reduction.UnboundedAuxZK`,
     unbounded simulator and verifier) and its specialization to `AuxHVZK` via
     `Reduction.UnboundedAuxZK.auxHVZK`, lifting from `HVZK` / `PerfectHVZK` / `EfficientHVZK` /
     `ComputationalHVZK`, and the statistical-to-computational bridges.
   * Separation between unbounded and efficient malicious-verifier ZK on `sendWitnessDL`
     (`unboundedAuxZK_sendWitnessDL` vs. `not_efficientAuxZKFor_sendWitnessDL` under discrete log).
   * Separation between `OracleInterface`-respecting `Reduction.UnboundedIOPAuxZK` and full-message
     `Reduction.UnboundedAuxZK` via 2-coordinate XOR secret sharing (`xorShareReduction`).
   * Negative separation for `AuxHVZK` when two witnesses produce distinct transcripts
     (`not_auxHVZK_sendWitness_twoWitness`), and negative separation for `EfficientAuxHVZK` on
     `sendWitnessDL` under the discrete-logarithm assumption (`not_efficientAuxHVZK_sendWitnessDL`).
2. **Product (AND) and disjunctive (OR) relations and product composition** (`relProd`, `relDisj`,
   `Verifier.seqProd`, `Reduction.seqProd`):
   * Completeness (`Reduction.Complete.seqProd_zero`), soundness (`Verifier.Sound.seqProd`),
     straight-line knowledge soundness (`Verifier.KnowledgeSound.seqProd`), and `HVZK` /
     `PerfectHVZK` / `AuxHVZK` / `PerfectAuxHVZK` preservation (`Reduction.HVZK.seqProd`,
     `Reduction.PerfectHVZK.seqProd`, `Reduction.AuxHVZK.seqProd`,
     `Reduction.PerfectAuxHVZK.seqProd`) on concrete product reductions (`sendWitness` products and
     two-instance `Sumcheck.round` products).
-/

namespace CslibFrontierTests.InteractiveReduction

open Cslib Cslib.Interactive Spec Probability Turing.MultiTapeTM Crypto
open CslibFrontierTests.InteractiveKnowledgeSound
open CslibFrontierTests.UnboundedSimulators
open CslibFrontierTests.EfficientSimulators
open scoped ENNReal NNReal

/-! ### Part 1: Auxiliary-input zero knowledge and malicious-verifier ZK -/

/-- The equality relation `w = x` on bit words. -/
abbrev eqRel (x w : List Bool) : Prop := w = x

/-- `sendWitness eqRel` is perfectly HVZK: on valid `(x, w)` with `w = x`, the honest transcript is
deterministically `(x, ())`. -/
theorem perfectHVZK_sendWitness_eqRel :
    (sendWitness eqRel).PerfectHVZK eqRel (fun x => pure (x, ())) := by
  intro x w hxw
  rw [Reduction.honestTranscript, sendWitness_transcript, hxw, ProbComp.eval_pure]

/-- Lifting `perfectHVZK_sendWitness_eqRel` yields `PerfectAuxHVZK` for any auxiliary input type
`Aux`. -/
example {Aux : Type} :
    (sendWitness eqRel).PerfectAuxHVZK eqRel (fun x (_ : Aux) => pure (x, ())) :=
  perfectHVZK_sendWitness_eqRel.perfectAuxHVZK

/-- Lifting `perfectHVZK_sendWitness_eqRel` yields `0`-error `AuxHVZK` for any auxiliary input type
`Aux`. -/
example {Aux : Type} :
    (sendWitness eqRel).AuxHVZK eqRel (fun x (_ : Aux) => pure (x, ())) (fun _ _ => 0) :=
  perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK

/-- Malicious-verifier simulator for `sendWitness eqRel`: run `Vstar x z` in the plain model and
feed the statement `x` as the prover's message. -/
noncomputable def simMaliciousSendWitness {Aux View : Type}
    (Vstar : List Bool → Aux →
      ProbOracleComp OracleSpec.empty
        (VerifierStrategy (ProbOracleComp OracleSpec.empty) (witnessSpec (List Bool)) View))
    (x : List Bool) (z : Aux) : ProbComp View :=
  closeProgram do
    let v ← Vstar x z
    let v' ← v x
    v'

/-- `sendWitness eqRel` satisfies statistical full-message malicious-verifier auxiliary-input zero
knowledge (`Reduction.UnboundedAuxZK`, unbounded simulator and verifier) with error `0`. -/
theorem unboundedAuxZK_sendWitness_eqRel {Aux View : Type} :
    (sendWitness eqRel).UnboundedAuxZK eqRel
      (simMaliciousSendWitness (Aux := Aux) (View := View)) (fun _ _ => 0) := by
  intro Vstar x w z hxw
  rw [simMaliciousSendWitness, eval_closeProgram, Reduction.viewOf, hxw]
  have heq :
      (plainLaw do
        let p ← (sendWitness eqRel).prover x x
        let v ← Vstar x z
        let r ← runAgainst (witnessSpec (List Bool)) p v
        return r.2.2) =
      (plainLaw do
        let v ← Vstar x z
        let v' ← v x
        v') := by
    simp [sendWitness, runAgainst, plainLaw_bind]
  rw [heq]
  exact CloseTo.refl _

/-- Specializing `unboundedAuxZK_sendWitness_eqRel` via `Reduction.UnboundedAuxZK.auxHVZK` recovers
`AuxHVZK` against the honest verifier. -/
example {Aux : Type} :
    (sendWitness eqRel).AuxHVZK eqRel
      (simMaliciousSendWitness
        (fun _ (_ : Aux) =>
          pure (honestVerifierStrategy (witnessSpec (List Bool))
            (sendWitness eqRel).verifier.samplers)))
      (fun _ _ => 0) :=
  (unboundedAuxZK_sendWitness_eqRel (Aux := Aux)).auxHVZK

/-- **Negative test for `AuxHVZK`**: `sendWitness (fun _ _ => True)` reveals the witness bit, so no
auxiliary-input simulator can be `ε`-close to both honest transcripts when `2 * ε () z₀ < 1`. -/
theorem not_auxHVZK_sendWitness_twoWitness {Aux : Type} (z₀ : Aux)
    (Sim : Unit → Aux → ProbComp (Transcript (witnessSpec Bool)))
    {ε : Unit → Aux → ℝ≥0∞} (hε : 2 * ε () z₀ < 1) :
    ¬ (sendWitness fun (_ : Unit) (_ : Bool) => True).AuxHVZK (fun _ _ => True) Sim ε :=
  fun h => not_sendWitness_hvzk (fun x => Sim x z₀) hε (h.hvzk z₀ fun _ => le_rfl)

/-! ### Separation between `UnboundedIOPAuxZK` and full-message `UnboundedAuxZK` -/

/-- One prover message `(Bool → Bool)` accessed only at single coordinates via
`OracleInterface.coord Bool Bool`. -/
abbrev xorShareSpec : Spec := [.prover (Bool → Bool) (OracleInterface.coord Bool Bool)]

/-- Two-share XOR secret sharing of a bit `w` with mask `r`: coordinate `false` holds `r` and
coordinate `true` holds `xor w r`. -/
def xorShare (w r : Bool) : Bool → Bool :=
  fun b => if b then xor w r else r

/-- Interactive oracle reduction whose prover sends a fresh 2-out-of-2 XOR secret sharing of its
witness bit `w : Bool` under `OracleInterface.coord Bool Bool`. -/
noncomputable def xorShareReduction :
    Reduction OracleSpec.empty OracleSpec.empty xorShareSpec Unit Bool Unit Unit where
  prover _ w := pure (show ProbOracleComp OracleSpec.empty ((Bool → Bool) × (Unit × Unit)) from do
    let r ← ProbOracleComp.sample (ProbComp.uniform Bool)
    return (xorShare w r, ((), ())))
  verifier :=
    { samplers := ()
      decide := fun _ _ => return some () }

/-- Accumulated one-round prover oracle specification for `xorShareSpec`. -/
abbrev XorShareSeen :=
  OracleSpec.empty ⊕ₒ (OracleInterface.coord Bool Bool).Response

/-- Simulator oracle for `1`-query IOP verifiers against `xorShareReduction`: answer any coordinate
query with an independent uniform bit. -/
noncomputable def simXorShareOracle :
    (q : Empty ⊕ (OracleInterface.coord Bool Bool).Query) → ProbComp (XorShareSeen q)
  | .inl e => e.elim
  | .inr _ => ProbComp.uniform Bool

/-- Simulator for `1`-query IOP verifiers against `xorShareReduction`: answer any single coordinate
query with an independent uniform bit. -/
noncomputable def simIOPXorShare {Aux View : Type}
    (Vstar : Unit → Aux → ProbComp (IOPVerifierStrategy xorShareSpec View))
    (x : Unit) (z : Aux) : ProbComp View := do
  let v ← Vstar x z
  v.run simXorShareOracle

private theorem map_xorShare_uniform_bool (w idx : Bool) :
    (PMF.uniformOfFintype Bool).map (fun r => xorShare w r idx) = PMF.uniformOfFintype Bool := by
  ext b
  cases w <;> cases idx <;> cases b <;>
    simp [xorShare, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]

private theorem run_congr_of_isQueryBounded_zero {Query α : Type} {spec : Query → Type}
    {v : ProbOracleComp spec α} (h0 : v.IsQueryBounded 0)
    (O₁ O₂ : (q : Query) → ProbComp (spec q)) :
    v.run O₁ = v.run O₂ := by
  induction v using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.sample_unifFin] at h0
    obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample]
    congr 1
    funext i
    exact ih i
      (by simpa only [Sum.elim_inl, Nat.sub_zero, PFunctor.FreeM.pure_bind] using hcont i)
  | query_bind q cont _ =>
    change OracleComp.IsCostBounded _
      (OracleComp.query (spec := probOracleSpec spec) (Sum.inr q) >>= cont) 0 at h0
    obtain ⟨hq, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h0
    simp only [Sum.elim_inr] at hq
    omega

private abbrev realXorShareOracle (w r : Bool) :
    (q : Empty ⊕ (OracleInterface.coord Bool Bool).Query) → ProbComp (XorShareSeen q) :=
  fun q => pure (match q with
    | .inl q => q.elim
    | .inr q => (OracleInterface.coord Bool Bool).answer (xorShare w r) q)

private theorem eval_bind_uniform_run_xorShare {α : Type} (w : Bool)
    {v : ProbOracleComp XorShareSeen α}
    (h1 : v.IsQueryBounded 1) :
    (ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun r => ProbComp.eval (v.run (realXorShareOracle w r))) =
      ProbComp.eval (v.run simXorShareOracle) := by
  induction v using ProbOracleComp.induction with
  | pure _ =>
    simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | sample_bind n cont ih =>
    rw [ProbOracleComp.sample_unifFin] at h1
    obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h1
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    congr 1
    funext i
    exact ih i (by simpa only [Sum.elim_inl, Nat.sub_zero, PFunctor.FreeM.pure_bind] using hcont i)
  | query_bind q cont _ =>
    cases q with
    | inl e => exact e.elim
    | inr idx =>
      change OracleComp.IsCostBounded _
        (OracleComp.query (spec := probOracleSpec XorShareSeen)
          (Sum.inr (Sum.inr idx)) >>= cont) 1 at h1
      obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h1
      have hzero : ∀ ans, (cont ans).IsQueryBounded 0 := fun ans => by
        simpa only [Sum.elim_inr, Nat.sub_self, PFunctor.FreeM.pure_bind] using hcont ans
      let idxB : Bool := idx
      let k : Bool → PMF α := fun a => ProbComp.eval ((cont a).run simXorShareOracle)
      have hreal (r : Bool) :
          ProbComp.eval
              ((ProbOracleComp.query (spec := XorShareSeen) (Sum.inr idx) >>= cont).run
                (realXorShareOracle w r)) =
            k (xorShare w r idxB) := by
        rw [ProbOracleComp.run_bind, ProbOracleComp.run_query, realXorShareOracle, pure_bind,
          run_congr_of_isQueryBounded_zero (hzero _) _ simXorShareOracle]
        rfl
      have hsim :
          ProbComp.eval
              ((ProbOracleComp.query (spec := XorShareSeen) (Sum.inr idx) >>= cont).run
                simXorShareOracle) =
            (PMF.uniformOfFintype Bool).bind k := by
        rw [ProbOracleComp.run_bind, ProbOracleComp.run_query]
        change ProbComp.eval (ProbComp.uniform Bool >>= fun a => (cont a).run simXorShareOracle) = _
        rw [ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [ProbComp.eval_uniform, hsim]
      refine (PMF.bind_congr_on_support _ _ _ fun r _ => hreal r).trans ?_
      exact (PMF.bind_map (PMF.uniformOfFintype Bool) (fun r => xorShare w r idxB) k).symm.trans
        (congrArg (fun p => p.bind k) (map_xorShare_uniform_bool w idxB))

/-- **Positive `1`-query IOP zero knowledge**: `xorShareReduction` satisfies `0`-error
`Reduction.UnboundedIOPAuxZK` against all `1`-query `OracleInterface`-respecting IOP verifiers. -/
theorem unboundedIOPAuxZK_xorShareReduction {Aux View : Type} :
    xorShareReduction.UnboundedIOPAuxZK (fun _ _ => True) 1
      (simIOPXorShare (Aux := Aux) (View := View)) (fun _ _ => 0) := by
  intro Vstar x w z hqb _
  have heq :
      xorShareReduction.iopViewOf Vstar x w z = ProbComp.eval (simIOPXorShare Vstar x z) := by
    simp only [Reduction.iopViewOf, xorShareReduction, runAgainstIOP, runAgainstIOPAux,
      simIOPXorShare, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_pure, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    have hv1 : v.IsQueryBounded 1 := hqb v ((ProbComp.support_eval _).symm ▸ hv)
    refine Eq.trans ?_ (eval_bind_uniform_run_xorShare (v := v) w hv1)
    apply congrArg (ProbComp.eval (ProbComp.uniform Bool)).bind
    funext a
    apply congrArg ProbComp.eval
    apply congrArg (ProbOracleComp.run v)
    funext q
    cases q with
    | inl e => exact e.elim
    | inr _ => rfl
  rw [heq]
  exact CloseTo.refl _

/-- **Negative full-message malicious-verifier test**: `xorShareReduction` is NOT `UnboundedAuxZK`
when `2 * ε () z₀ < 1`, because a full-message `VerifierStrategy` ignores `OracleInterface.coord`
and XORs both coordinates to recover `w` with certainty. -/
theorem not_unboundedAuxZK_xorShareReduction {Aux : Type} (z₀ : Aux)
    (Sim : (Unit → Aux →
        ProbOracleComp OracleSpec.empty
          (VerifierStrategy (ProbOracleComp OracleSpec.empty) xorShareSpec Bool)) →
      Unit → Aux → ProbComp Bool)
    {ε : Unit → Aux → ℝ≥0∞} (hε : 2 * ε () z₀ < 1) :
    ¬ xorShareReduction.UnboundedAuxZK (fun _ _ => True) Sim ε := by
  intro h
  let Vfull : Unit → Aux →
      ProbOracleComp OracleSpec.empty
        (VerifierStrategy (ProbOracleComp OracleSpec.empty) xorShareSpec Bool) :=
    fun _ _ => pure fun msg => pure (pure (xor (msg false) (msg true)))
  have hview (w : Bool) : xorShareReduction.viewOf Vfull () w z₀ = PMF.pure w := by
    have hxor (r : Bool) : xor (xorShare w r false) (xorShare w r true) = w := by
      cases w <;> cases r <;> rfl
    simp only [Reduction.viewOf, xorShareReduction, Vfull, runAgainst, plainLaw_bind,
      plainLaw_pure, plainLaw_sample, PMF.bind_bind, PMF.pure_bind, hxor, PMF.bind_const]
  have htrue := h Vfull () true z₀ trivial
  have hfalse := h Vfull () false z₀ trivial
  rw [hview true] at htrue
  rw [hview false] at hfalse
  have hclose := (htrue.trans hfalse.symm) {true}
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte,
    zero_add] at hclose
  have htwo : (1 : ℝ≥0∞) ≤ 2 * ε () z₀ := by simpa only [two_mul] using hclose
  exact not_lt_of_ge htwo hε

/-- Two-prover-round IOP specification: Round 1 sends a coordinate-queried table and Round 2 sends
`(idx, masked)` in full, testing persistent cross-round oracle access in `IOPVerifierStrategy`. -/
abbrev delayedIndexXorSpec : Spec :=
  [.prover (Bool → Bool) (OracleInterface.coord Bool Bool),
   .prover (Bool × Bool) (OracleInterface.full (Bool × Bool))]

/-- Two-prover-round protocol whose Round 1 hides `r` at random coordinate `idx` under
`OracleInterface.coord` and whose Round 2 reveals `(idx, xor w r)` under `OracleInterface.full`. -/
noncomputable def delayedIndexXorReduction :
    Reduction OracleSpec.empty OracleSpec.empty delayedIndexXorSpec Unit Bool Unit Unit where
  prover _ w := pure
    (show ProbOracleComp OracleSpec.empty
        ((Bool → Bool) × ProbOracleComp OracleSpec.empty ((Bool × Bool) × (Unit × Unit))) from do
      let idx ← ProbOracleComp.sample (ProbComp.uniform Bool)
      let r ← ProbOracleComp.sample (ProbComp.uniform Bool)
      return (fun b => if b == idx then r else false,
        pure ((idx, xor w r), ((), ()))))
  verifier :=
    { samplers := ()
      decide := fun _ _ => return some () }

/-- Accumulated two-round prover oracle specification for `delayedIndexXorSpec`. -/
abbrev DelayedIndexSeen :=
  (OracleSpec.empty ⊕ₒ (OracleInterface.coord Bool Bool).Response) ⊕ₒ
    (OracleInterface.full (Bool × Bool)).Response

/-- Adaptive `2`-query IOP verifier that reads `(idx, masked)` from Round 2's `.full` oracle first
and then queries Round 1's persistent `.coord` oracle at `idx` to recover `w`. -/
def delayedIndexVerifier : IOPVerifierStrategy delayedIndexXorSpec Bool :=
  ProbOracleComp.query (spec := DelayedIndexSeen) (.inr ()) >>= fun p =>
    ProbOracleComp.query (spec := DelayedIndexSeen) (.inl (.inr p.1)) >>= fun r =>
      pure (xor p.2 r)

theorem isQueryBounded_delayedIndexVerifier :
    IOPVerifierStrategy.IsQueryBounded delayedIndexVerifier 2 := by
  change ProbOracleComp.IsQueryBounded delayedIndexVerifier (1 + (1 + 0))
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun p => ?_
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- **Persistent multi-round oracle check**: `delayedIndexXorReduction` is NOT `2`-query
`UnboundedIOPAuxZK` when `2 * ε () z₀ < 1`, because `delayedIndexVerifier` queries Round 2 first
and then queries Round 1's oracle at the revealed index `idx`. -/
theorem not_unboundedIOPAuxZK_two_delayedIndexXorReduction {Aux : Type} (z₀ : Aux)
    (Sim : (Unit → Aux → ProbComp (IOPVerifierStrategy delayedIndexXorSpec Bool)) →
      Unit → Aux → ProbComp Bool)
    {ε : Unit → Aux → ℝ≥0∞} (hε : 2 * ε () z₀ < 1) :
    ¬ delayedIndexXorReduction.UnboundedIOPAuxZK (fun _ _ => True) 2 Sim ε := by
  intro h
  let Vstar : Unit → Aux → ProbComp (IOPVerifierStrategy delayedIndexXorSpec Bool) :=
    fun _ _ => pure delayedIndexVerifier
  have hqb (v : IOPVerifierStrategy delayedIndexXorSpec Bool)
      (hv : v ∈ (Vstar () z₀).support) : IOPVerifierStrategy.IsQueryBounded v 2 := by
    have hv' : v = delayedIndexVerifier := by
      simpa only [Vstar, ← ProbComp.support_eval, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] using hv
    exact hv' ▸ isQueryBounded_delayedIndexVerifier
  have hview (w : Bool) : delayedIndexXorReduction.iopViewOf Vstar () w z₀ = PMF.pure w := by
    simp only [Reduction.iopViewOf, delayedIndexXorReduction, Vstar, runAgainstIOP,
      runAgainstIOPAux, plainLaw_bind, plainLaw_pure, plainLaw_sample, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_pure]
    have hstep (idx r : Bool) :
        ProbComp.eval (delayedIndexVerifier.run fun q =>
          pure (match q with
            | .inl q =>
              match q with
              | .inl q => q.elim
              | .inr q => (OracleInterface.coord Bool Bool).answer
                  (fun b => if b == idx then r else false) q
            | .inr q => (OracleInterface.full (Bool × Bool)).answer (idx, xor w r) q)) =
          PMF.pure w := by
      let O : (q : (Empty ⊕ (OracleInterface.coord Bool Bool).Query) ⊕
          (OracleInterface.full (Bool × Bool)).Query) → ProbComp (DelayedIndexSeen q) := fun q =>
        pure (match q with
          | .inl q =>
            match q with
            | .inl q => q.elim
            | .inr q => (OracleInterface.coord Bool Bool).answer
                (fun b => if b == idx then r else false) q
          | .inr q => (OracleInterface.full (Bool × Bool)).answer (idx, xor w r) q)
      let k₁ := fun p : DelayedIndexSeen (.inr ()) =>
        ProbOracleComp.query (spec := DelayedIndexSeen) (.inl (.inr p.1)) >>= fun r' =>
          pure (xor p.2 r')
      have h1 : delayedIndexVerifier.run O = (k₁ (idx, xor w r)).run O := by
        refine (ProbOracleComp.run_bind _ k₁ O).trans ?_
        refine (congrArg (· >>= fun p => (k₁ p).run O)
          (ProbOracleComp.run_query (.inr ()) O)).trans ?_
        exact pure_bind (idx, xor w r) (fun p => (k₁ p).run O)
      have h2 : (k₁ (idx, xor w r)).run O =
          pure (xor (xor w r) (if idx == idx then r else false)) := by
        refine (ProbOracleComp.run_bind _ _ O).trans ?_
        refine (congrArg (· >>= _)
          (ProbOracleComp.run_query (.inl (.inr idx)) O)).trans ?_
        exact (pure_bind _ _).trans (ProbOracleComp.run_pure _ O)
      have h3 : xor (xor w r) (if idx == idx then r else false) = w := by
        cases w <;> cases idx <;> cases r <;> rfl
      exact (congrArg ProbComp.eval (h1.trans (h2.trans (congrArg pure h3)))).trans
        (ProbComp.eval_pure w)
    have hinner (idx : Bool) :
        ((ProbComp.eval (ProbComp.uniform Bool)).bind fun r =>
          ProbComp.eval (delayedIndexVerifier.run fun q =>
            pure (match q with
              | .inl q =>
                match q with
                | .inl q => q.elim
                | .inr q => (OracleInterface.coord Bool Bool).answer
                    (fun b => if b == idx then r else false) q
              | .inr q => (OracleInterface.full (Bool × Bool)).answer (idx, xor w r) q))) =
          PMF.pure w :=
      (congrArg (ProbComp.eval (ProbComp.uniform Bool)).bind (funext (hstep idx))).trans
        (PMF.bind_const (ProbComp.eval (ProbComp.uniform Bool)) (PMF.pure w))
    exact (congrArg (ProbComp.eval (ProbComp.uniform Bool)).bind (funext hinner)).trans
      (PMF.bind_const (ProbComp.eval (ProbComp.uniform Bool)) (PMF.pure w))
  have htrue := h Vstar () true z₀ hqb trivial
  have hfalse := h Vstar () false z₀ hqb trivial
  rw [hview true] at htrue
  rw [hview false] at hfalse
  have hclose := (htrue.trans hfalse.symm) {true}
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte,
    zero_add] at hclose
  have htwo : (1 : ℝ≥0∞) ≤ 2 * ε () z₀ := by simpa only [two_mul] using hclose
  exact not_lt_of_ge htwo hε

/-! ### Efficient and computational auxiliary-input HVZK and malicious-verifier ZK -/

/-- `sendWitness eqRel` is efficiently HVZK with zero simulation and realization error. -/
theorem efficientHVZK_sendWitness_eqRel :
    Reduction.EfficientHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding (fun _ x => pure (x, ())) (fun _ => 0) (fun _ => 0) where
  hvzk _ := perfectHVZK_sendWitness_eqRel.hvzk
  realized := ⟨fun p => pure p.2, (ComputableInPolyTime.snd _ _).isPPTOn, fun _ x => by
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    exact CloseTo.refl (PMF.pure x)⟩

/-- `sendWitness eqRel` satisfies `EfficientAuxZKFor` against the honest verifier strategy, and
therefore `ComputationalAuxZKFor`. -/
theorem efficientAuxZKFor_sendWitness_eqRel {AuxI : ℕ → Type} (encAux : ∀ n, AuxI n ↪ List Bool) :
    Reduction.EfficientAuxZKFor (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding encAux wordEncoding.transcript
      (fun _ _ _ => pure (honestVerifierStrategy (witnessSpec (List Bool))
        (sendWitness eqRel).verifier.samplers))
      (fun _ x _ => pure (x, ())) (fun _ => 0) (fun _ => 0) where
  viewClose _ x w z hxw := by
    rw [Reduction.viewOf_honestVerifierStrategy]
    exact perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK x w z hxw
  realized := (efficientHVZK_sendWitness_eqRel.efficientAuxHVZK encAux).realized

/-- `efficientAuxZKFor_sendWitness_eqRel` implies `ComputationalAuxZKFor`. -/
theorem exists_computationalAuxZKFor_sendWitness_eqRel
    {AuxI : ℕ → Type} (encAux : ∀ n, AuxI n ↪ List Bool) :
    ∃ program, Reduction.ComputationalAuxZKFor (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding encAux wordEncoding.transcript
      (fun _ _ _ => pure (honestVerifierStrategy (witnessSpec (List Bool))
        (sendWitness eqRel).verifier.samplers)) program :=
  (efficientAuxZKFor_sendWitness_eqRel encAux).exists_computationalAuxZKFor (η := fun _ => 0)
    (fun _ => by simp only [add_zero, ENNReal.coe_zero, le_refl])
    (fun _ _ => negligible_zero)

/-- Lifting `efficientHVZK_sendWitness_eqRel` yields `EfficientAuxHVZK` for any encoded auxiliary
input family `encAux`. -/
theorem efficientAuxHVZK_sendWitness_eqRel {AuxI : ℕ → Type} (encAux : ∀ n, AuxI n ↪ List Bool) :
    Reduction.EfficientAuxHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding encAux (fun _ x _ => pure (x, ()))
      (fun _ => 0) (fun _ => 0) :=
  efficientHVZK_sendWitness_eqRel.efficientAuxHVZK encAux

/-- `efficientHVZK_sendWitness_eqRel` implies `ComputationalHVZK`. -/
theorem exists_computationalHVZK_sendWitness_eqRel :
    ∃ program, Reduction.ComputationalHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding program :=
  efficientHVZK_sendWitness_eqRel.exists_computationalHVZK_zero

/-- Lifting `ComputationalHVZK` yields `ComputationalAuxHVZK` for any encoded auxiliary input
family `encAux`. -/
theorem exists_computationalAuxHVZK_sendWitness_eqRel
    {AuxI : ℕ → Type} (encAux : ∀ n, AuxI n ↪ List Bool) :
    ∃ program, Reduction.ComputationalAuxHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding encAux program := by
  obtain ⟨program, hcomp⟩ := exists_computationalHVZK_sendWitness_eqRel
  exact ⟨_, hcomp.computationalAuxHVZK encAux⟩

/-- Unbounded malicious-verifier simulator for `sendWitnessDL`: pick the unique discrete-logarithm
witness via `Classical.choose` and feed it to `Vstar`. -/
noncomputable def simMaliciousSendWitnessDL (F : PrimeOrderGroupFamily) (i : ℕ × F.Desc)
    {Aux View : Type}
    (Vstar : F.Carrier i.2 → Aux →
      ProbOracleComp OracleSpec.empty
        (VerifierStrategy (ProbOracleComp OracleSpec.empty)
          (witnessSpec (ZMod (F.order i.2))) View))
    (u : F.Carrier i.2) (z : Aux) : ProbComp View :=
  closeProgram do
    let v ← Vstar u z
    let v' ← v (dlRel_total i u).choose
    v'

/-- **Unbounded malicious-verifier ZK holds even when sending the discrete-logarithm witness**:
because `Reduction.UnboundedAuxZK` places no efficiency constraint on `Sim`, `sendWitnessDL` is
`0`-error `UnboundedAuxZK` at every index. -/
theorem unboundedAuxZK_sendWitnessDL {F : PrimeOrderGroupFamily} (i : ℕ × F.Desc)
    {Aux View : Type} :
    (sendWitnessDL F i).UnboundedAuxZK (dlStmtRel F i)
      (simMaliciousSendWitnessDL F i (Aux := Aux) (View := View)) (fun _ _ => 0) := by
  intro Vstar u w z huw
  have hchoose : (dlRel_total i u).choose = w :=
    dlRel_unique i (dlRel_total i u).choose_spec huw
  rw [simMaliciousSendWitnessDL, hchoose, eval_closeProgram, Reduction.viewOf]
  have heq :
      (plainLaw do
        let p ← (sendWitnessDL F i).prover u w
        let v ← Vstar u z
        let r ← runAgainst (witnessSpec (ZMod (F.order i.2))) p v
        return r.2.2) =
      (plainLaw do
        let v ← Vstar u z
        let v' ← v w
        v') := by
    simp [sendWitnessDL, sendWitness, runAgainst, plainLaw_bind]
  rw [heq]
  exact CloseTo.refl _

/-- **Negative test for `EfficientAuxHVZK` under the discrete-logarithm assumption**: sending the
discrete-logarithm witness is not `EfficientAuxHVZK` with `ε i + δ i ≤ 1 / 2`, even for trivial
(`Unit`) auxiliary inputs. -/
theorem not_efficientAuxHVZK_sendWitnessDL {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup)
    (Sim : ∀ i : ℕ × F.Desc, F.Carrier i.2 → Unit →
      ProbComp (Transcript (witnessSpec (ZMod (F.order i.2)))))
    {ε δ : ℕ × F.Desc → ℝ≥0∞} (hεδ : ∀ i, ε i + δ i ≤ 1 / 2) :
    ¬ Reduction.EfficientAuxHVZK (sendWitnessDL F) (dlStmtRel F) (sendWitnessDLEncoding F)
      (fun _ => encUnit) Sim ε δ := by
  intro h
  refine not_efficientHVZK_sendWitnessDL hDL (fun i x => Sim i x ()) hεδ ?_
  refine ⟨fun i => (h.auxHVZK i).hvzk () fun _ => le_rfl, ?_⟩
  obtain ⟨program, hppt, hreal⟩ := h.realized
  refine ⟨fun p => program (p.1, p.2, encUnit ()), ?_, fun i x => hreal i x ()⟩
  exact hppt.preprocess
    (prepare := fun p : (ℕ × F.Desc) × List Bool => (p.1, p.2, encUnit ())) (by fun_prop)

/-- **Separation between `UnboundedAuxZK` and `EfficientAuxZKFor` under discrete log**: whereas
`unboundedAuxZK_sendWitnessDL` holds with `0` error, no simulator family makes `sendWitnessDL`
satisfy `EfficientAuxZKFor` (even against `honestVerifierStrategy`) with `ε i + δ i ≤ 1 / 2`. -/
theorem not_efficientAuxZKFor_sendWitnessDL {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup)
    (Sim : ∀ i : ℕ × F.Desc, F.Carrier i.2 → Unit →
      ProbComp (Transcript (witnessSpec (ZMod (F.order i.2)))))
    {ε δ : ℕ × F.Desc → ℝ≥0∞} (hεδ : ∀ i, ε i + δ i ≤ 1 / 2) :
    ¬ Reduction.EfficientAuxZKFor (sendWitnessDL F) (dlStmtRel F) (sendWitnessDLEncoding F)
      (fun _ => encUnit) (sendWitnessDLEncoding F).transcript
      (fun i _ _ => pure (honestVerifierStrategy (witnessSpec (ZMod (F.order i.2)))
        (sendWitnessDL F i).verifier.samplers))
      Sim ε δ :=
  fun h => not_efficientAuxHVZK_sendWitnessDL hDL Sim hεδ h.efficientAuxHVZK

/-! ### Part 2: Product (AND) and disjunctive (OR) relations and `seqProd` -/

/-- Product of two `sendWitness` reductions over `s₁ ++ s₂`. -/
noncomputable abbrev sendWitnessProd {X₁ W₁ X₂ W₂ : Type}
    (rel₁ : X₁ → W₁ → Prop) (rel₂ : X₂ → W₂ → Prop)
    [∀ x₁ w₁, Decidable (rel₁ x₁ w₁)] [∀ x₂ w₂, Decidable (rel₂ x₂ w₂)] :
    Reduction OracleSpec.empty OracleSpec.empty
      (witnessSpec W₁ ++ witnessSpec W₂) (X₁ × X₂) (W₁ × W₂) (Unit × Unit) (Unit × Unit) :=
  (sendWitness rel₁).seqProd (sendWitness rel₂)

section ProductTests

variable {X₁ W₁ X₂ W₂ : Type}
  (rel₁ : X₁ → W₁ → Prop) (rel₂ : X₂ → W₂ → Prop)
  [∀ x₁ w₁, Decidable (rel₁ x₁ w₁)] [∀ x₂ w₂, Decidable (rel₂ x₂ w₂)]

/-- `sendWitnessProd` is perfectly complete for `relProd rel₁ rel₂`. -/
theorem sendWitnessProd_complete :
    (sendWitnessProd rel₁ rel₂).Complete World.plain
      (relProd rel₁ rel₂) (relProd Accept Accept) 0 :=
  (sendWitness_complete rel₁).seqProd_zero (sendWitness_complete rel₂)

/-- The verifier of `sendWitnessProd` is straight-line knowledge sound with error `0` using the
product extractor `Verifier.extractSeqProd`. -/
theorem sendWitnessProd_knowledgeSound :
    (sendWitnessProd rel₁ rel₂).verifier.KnowledgeSound
      (relProd rel₁ rel₂) (relProd Accept Accept)
      (Verifier.extractSeqProd (fun _ (τ₁ : Transcript (witnessSpec W₁)) _ => τ₁.1)
        (fun _ (τ₂ : Transcript (witnessSpec W₂)) _ => τ₂.1)) 0 := by
  simpa using (sendWitness_knowledgeSound rel₁).seqProd (sendWitness_knowledgeSound rel₂)

/-- The verifier of `sendWitnessProd` has soundness error `0` for `language (relProd rel₁ rel₂)`. -/
theorem sendWitnessProd_sound :
    (sendWitnessProd rel₁ rel₂).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (relProd rel₁ rel₂)) (language (relProd Accept Accept)) 0 := by
  rw [language_relProd, language_relProd]
  simpa using (sound_of_knowledgeSound (sendWitness_knowledgeSound rel₁)).seqProd
    (sound_of_knowledgeSound (sendWitness_knowledgeSound rel₂))

end ProductTests

/-- Product of two `sendWitness eqRel` reductions is perfectly HVZK
(`Reduction.PerfectHVZK.seqProd`). -/
theorem perfectHVZK_sendWitnessProd_eqRel :
    (sendWitnessProd eqRel eqRel).PerfectHVZK (relProd eqRel eqRel)
      (simSeqProd (fun x => pure (x, ())) (fun x => pure (x, ()))) :=
  perfectHVZK_sendWitness_eqRel.seqProd perfectHVZK_sendWitness_eqRel

/-- Product of two `sendWitness eqRel` reductions is `0`-error HVZK (`Reduction.HVZK.seqProd`). -/
example :
    (sendWitnessProd eqRel eqRel).HVZK (relProd eqRel eqRel)
      (simSeqProd (fun x => pure (x, ())) (fun x => pure (x, ()))) 0 := by
  simpa using perfectHVZK_sendWitness_eqRel.hvzk.seqProd perfectHVZK_sendWitness_eqRel.hvzk

/-- Product of two `sendWitness eqRel` reductions is `PerfectAuxHVZK`
(`Reduction.PerfectAuxHVZK.seqProd`). -/
example {Aux : Type} :
    (sendWitnessProd eqRel eqRel).PerfectAuxHVZK (relProd eqRel eqRel)
      (auxSimSeqProd (fun x (_ : Aux) => pure (x, ())) (fun x (_ : Aux) => pure (x, ()))) :=
  perfectHVZK_sendWitness_eqRel.perfectAuxHVZK.seqProd
    perfectHVZK_sendWitness_eqRel.perfectAuxHVZK

/-- Product of two `sendWitness eqRel` reductions is `0`-error `AuxHVZK`
(`Reduction.AuxHVZK.seqProd`). -/
example {Aux : Type} :
    (sendWitnessProd eqRel eqRel).AuxHVZK (relProd eqRel eqRel)
      (auxSimSeqProd (fun x (_ : Aux) => pure (x, ())) (fun x (_ : Aux) => pure (x, ())))
      (fun _ _ => 0) := by
  simpa using
    (perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK (Aux := Aux)).seqProd
      (perfectHVZK_sendWitness_eqRel.hvzk.auxHVZK (Aux := Aux))

/-! ### Product of two sumcheck rounds -/

section SumcheckProduct

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
  (d₁ d₂ : ℕ) (P₁ P₂ : MvPolynomial (Fin n) F)

/-- Perfect completeness of the product of two sumcheck rounds. -/
example (hP₁ : ∀ j, P₁.degreeOf j ≤ d₁) (hP₂ : ∀ j, P₂.degreeOf j ≤ d₂)
    {i : ℕ} (hi : i < n) :
    ((Sumcheck.round d₁ P₁ i).seqProd (Sumcheck.round d₂ P₂ i)).Complete World.plain
      (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i))
      (relProd (Sumcheck.rel P₁ (i + 1)) (Sumcheck.rel P₂ (i + 1))) 0 :=
  (Sumcheck.round_complete d₁ P₁ hP₁ hi).seqProd_zero (Sumcheck.round_complete d₂ P₂ hP₂ hi)

/-- Soundness of the product of two sumcheck rounds with degree bounds `d₁` and `d₂`, achieving
error `max (d₁ / |F|) (d₂ / |F|)`. -/
example (hP₁ : ∀ j, P₁.degreeOf j ≤ d₁) (hP₂ : ∀ j, P₂.degreeOf j ≤ d₂)
    {i : ℕ} (hi : i < n) :
    ((Sumcheck.round d₁ P₁ i).verifier.seqProd (Sumcheck.round d₂ P₂ i).verifier).Sound
      (oP := OracleSpec.empty) World.plain
      (language (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i)))
      (language (relProd (Sumcheck.rel P₁ (i + 1)) (Sumcheck.rel P₂ (i + 1))))
      (max ((d₁ : ℝ≥0∞) / Fintype.card F) ((d₂ : ℝ≥0∞) / Fintype.card F)) := by
  rw [language_relProd, language_relProd]
  have hs₁ : (Sumcheck.round d₁ P₁ i).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel P₁ i)) (language (Sumcheck.rel P₁ (i + 1)))
      ((d₁ : ℝ≥0∞) / Fintype.card F) := by
    simpa [PerChallenge.sum] using (Sumcheck.round_rbrSound d₁ P₁ hP₁ hi).sound
  have hs₂ : (Sumcheck.round d₂ P₂ i).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel P₂ i)) (language (Sumcheck.rel P₂ (i + 1)))
      ((d₂ : ℝ≥0∞) / Fintype.card F) := by
    simpa [PerChallenge.sum] using (Sumcheck.round_rbrSound d₂ P₂ hP₂ hi).sound
  exact hs₁.seqProd hs₂

/-- Auxiliary-input HVZK of the product of two sumcheck rounds. -/
example {Aux : Type} (i : ℕ) :
    ((Sumcheck.round d₁ P₁ i).seqProd (Sumcheck.round d₂ P₂ i)).AuxHVZK
      (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i))
      (auxSimSeqProd (fun x (_ : Aux) => roundSim P₁ i x) (fun x (_ : Aux) => roundSim P₂ i x))
      (fun _ _ => 0) := by
  simpa using
    ((sumcheck_round_hvzk d₁ P₁ i).auxHVZK (Aux := Aux)).seqProd
      ((sumcheck_round_hvzk d₂ P₂ i).auxHVZK (Aux := Aux))

end SumcheckProduct

end CslibFrontierTests.InteractiveReduction
