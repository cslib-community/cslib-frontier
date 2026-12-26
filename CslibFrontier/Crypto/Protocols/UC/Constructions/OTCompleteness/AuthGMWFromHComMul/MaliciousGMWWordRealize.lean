/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Tactic.RealizePPT

/-!
# Intermediate Synchronous-Barrier Strict-PPT Composition of Malicious GMW over `fHComMulWord`

Intermediate `#1212` composition milestone (falls short of a distributed, party-local,
circuit-independent strict-PPT UC realization because it composes `maliciousGMWAuthHybrid 2 wIn
wOut C` with `authGMW2WordProtocol (gmwCap 2 wIn wOut C)`, inheriting `authGMW2HybridWord`'s
monolithic `finalizeWire` synchronous barrier, cross-party `wireCmd` reads, `i ∈ C`
short-circuiting, atomic honest `ready` logs via `agmwSetReadyWord`, and `Finset.Nonempty`-gated
`AGMWNetQ.abort` via `agmwSetAbortWord`, plus fixed `(wIn, wOut, C)` circuit uniformity;
`#1212`, `#5285`, `#5293`, and `#10521` remain open). Composes `maliciousGMWAuthHybrid 2 wIn wOut C`
(`MaliciousGMW`) with `authGMW2WordProtocol (gmwCap 2 wIn wOut C)` (`AuthGMWFromHComMul.WordState`)
as `maliciousGMW2WordProtocol wIn wOut C` directly over `fHComMulWord` and certifies uniform strict
PPT (`maliciousGMW2WordProtocol_isPPT`), concrete `RuntimeBudget`-indexed emulation
(`maliciousGMW2Word_concreteEmulates_of_syncBarrier`), and asymptotic runtime emulation
(`maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier`) against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` across all four static corruption sets
`C ∈ {∅, {0}, {1}, {0, 1}}` (#1212, #5285, #5293, #8377, #10521, #11047).

## Model boundary

Every result is an intermediate step toward #1212 (not a registered textbook endpoint and not
unrestricted `Computational.Realizes`) in this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with zero computational hardness assumptions and ideal
`fHComMulWord (authGMW2MulCap (gmwCap 2 wIn wOut C))` as the hybrid functionality. No equivalence
to interactive Turing machine UC [Canetti2020] is claimed:

* `maliciousGMW2WordProtocol wIn wOut C` fixes `(wIn, wOut, C)` at the protocol level via
  `maliciousGMWAuthHybrid 2 wIn wOut C` and `gmwCap 2 wIn wOut C`; uniform growing-circuit-family
  SFE remains tracked in #5285.
* `maliciousGMW2WordSource wIn wOut control` uses `maliciousGMW2WordRealNetPort wIn wOut`, imposes
  `SteadyAdversaryAdmissible` on general adversaries `A` (excluding stateful adversaries whose
  additive growth depends on `PPTParam.replyBound` or whose per-activation request cost depends on
  untruncated replies; #5293), and imposes no extra restriction (`tester := fun _ _ _ => True`)
  on strict-PPT environments `Z`.
* Against `dummyAdversary 2 (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
  (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR))`,
  `maliciousGMW2WordDummySim wIn wOut C` and `maliciousGMW2WordDummyWitness_of_syncBarrier`
  establish simulation directly with `steadyAdversaryAdmissible_dummy` and
  `maliciousGMW2WordDummySim_isPPT`.
* The target profile is uncapped `maliciousGMWAuthTarget 2 wIn wOut Q R` at `gmwAuthIdealNetPort 2
  wIn wOut` without an `ExecCap` bound (#10521). Although `fsfe` has constant-length replies,
  `maliciousGMW2WordRealNetPort wIn wOut` carries `agmwRealNetPort` replies (`HComMulOutput` and
  `HComMulBackR` payloads such as `openedLin` lists and `mulStatus` specs) whose lengths are not
  bounded independently of environment queries and state.
* Because `(exec (maliciousGMW2WordProtocol wIn wOut C) A Cset Z κ z).eval` matches
  `(exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol _ Cset Z κ z).eval` with exact
  distinguishing error `0` for every `(A, Cset, Z, κ, z)` (composed via `exec_eq_exec_dummy`,
  `exec_compose_dummy`, `eval_exec_authGMW2Word_dummy_eq`, `eval_exec_fAuthGMWWord_eq`,
  `eval_exec_compose_hybridSim`, `exec_maliciousGMWAuth_eq`, and `exec_compSim`),
  `Computational.ConcreteWitness.of_eval_eq` and
  `Computational.ConcreteEmulates.toEmulatesOn_runtime` yield both `Computational.ConcreteEmulates`
  and `Computational.EmulatesOn` without the uniform `κ`-only `IsBounded` adversary bound or
  `ExecReplyBoundedOn` assumptions of
  `CslibFrontier/Crypto/Protocols/UC/RuntimeCompositionConcrete.lean` (which cannot hold for
  `dummyAdversary` over `maliciousGMW2WordRealNetPort`).
* `authGMW2HybridWord`'s outer-network `finalizeWire` activation remains a monolithic synchronous
  public-control barrier and `AGMWNetQ.abort` branches directly on `Finset.Nonempty` with zero
  `fHComMulWord` calls; `fHComMulWord` itself remains an ideal hybrid functionality not yet realized
  from bit OT under #1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordCompNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordRealNetPort`: unrouted and routed composed network
  word ports for `maliciousGMW2WordProtocol`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocol`: two-party composed protocol
  `compose (maliciousGMWAuthHybrid 2 wIn wOut C) (authGMW2WordProtocol (gmwCap 2 wIn wOut C))`
  directly over `fHComMulWord (authGMW2MulCap (gmwCap 2 wIn wOut C))`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySim`: composed straight-line dummy simulator
  `compSim (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C)))`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordRuntimeSource`: asymptotic and
  `RuntimeBudget`-indexed admissibility profiles at `maliciousGMW2WordRealNetPort wIn wOut`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocol_isPPT`: uniform strict-PPT certificate for
  `maliciousGMW2WordProtocol wIn wOut C` over `(sfePartyPort 2 wIn wOut,
  maliciousGMW2WordCompNetPort)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2WordSim`: uniform strict-PPT simulator
  certificates against `gmwAuthIdealNetPort 2 wIn wOut`.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2Word_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2Word_eq`: exact zero-error execution
  identities against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2Word_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2Word_concreteEmulates_of_syncBarrier`:
  synchronous-barrier `RuntimeBudget`-indexed strict-PPT witnesses and concrete emulation of
  `fsfe`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier`:
  synchronous-barrier asymptotic strict-PPT UC witnesses and emulation directly over
  `fHComMulWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.Encoding Cslib.Circuits

/-! ### Ports, protocol, simulator, and admissibility profiles -/

/-- Unrouted network port of `maliciousGMW2WordProtocol`: the outer `Unit` trigger port of
`maliciousGMWAuthHybrid` beside the routed network port `agmwRealNetPort` of `authGMW2WordProtocol`
over `fHComMulWord`. -/
abbrev maliciousGMW2WordCompNetPort : WordPort (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) agmwRealNetPort

/-- Routed real-world network port of `maliciousGMW2WordProtocol wIn wOut`: routes outer SFE party
inputs/outputs beside `maliciousGMW2WordCompNetPort`. -/
abbrev maliciousGMW2WordRealNetPort (wIn wOut : ℕ) :
    WordPort (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR)) :=
  WordPort.sum (sfePartyPort 2 wIn wOut) maliciousGMW2WordCompNetPort

/-- Composed two-party malicious GMW protocol directly over `fHComMulWord`, obtained by composing
`maliciousGMWAuthHybrid 2 wIn wOut C` with `authGMW2WordProtocol (gmwCap 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordProtocol (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Protocol 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C) (authGMW2WordProtocol (gmwCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2WordProtocol wIn wOut C` against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordDummySim (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR))
      (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut) :=
  compSim (maliciousGMWAuthSim 2 wIn wOut C)
    (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C)))

/-- Source profile for `maliciousGMW2WordProtocol` at control port `control`: admits every
adversary satisfying `SteadyAdversaryAdmissible (maliciousGMW2WordRealNetPort wIn wOut) control`
and places no extra tester restriction on strict-PPT environments `Z`. -/
@[expose] def maliciousGMW2WordSource (wIn wOut : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R where
  network := maliciousGMW2WordRealNetPort wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMW2WordRealNetPort wIn wOut) control
  tester := fun _ _ _ => True

/-- Concrete `RuntimeBudget`-indexed source profile corresponding to
`maliciousGMW2WordSource wIn wOut control`, with reply-cap floor `0`. -/
@[expose] def maliciousGMW2WordRuntimeSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
    (maliciousGMW2WordSource wIn wOut control) (fun _ => 0)

/-! ### Strict-PPT composition helpers and `maliciousGMW2WordProtocol_isPPT` -/

private abbrev agmw2WordRouter (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    ℕ → Finset (Fin 2) →
      Machine OracleSpec.empty
        (protocolSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) :=
  fun κ Cset => corruptRouter Cset (authGMW2WordProtocol (gmwCap 2 wIn wOut C) κ Cset)

private abbrev agmw2RealIfc :
    WordInterface (protocolSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) :=
  WordInterface.protocol (authGMWPartyPort 2) agmwRealNetPort

private abbrev agmw2CompIfc (wIn wOut : ℕ) :
    WordInterface (protocolSpec 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR)) :=
  WordInterface.protocol (sfePartyPort 2 wIn wOut) maliciousGMW2WordCompNetPort

private abbrev agmw2CompMach (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (p : PPTParam 2) :
    Machine OracleSpec.empty
      (protocolSpec 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR)) :=
  (hybridWrap (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted)).comp
    (agmw2WordRouter wIn wOut C p.secParam p.corrupted)

private noncomputable def maliciousGMWAuthHybridWordCert (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    PPTCertificate (maliciousGMWAuthHybrid 2 wIn wOut C)
      (WordInterface.net (authGMWPartyPort 2))
      (WordInterface.protocol (sfePartyPort 2 wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) :=
  let iI := WordInterface.net (authGMWPartyPort 2)
  let iE := WordInterface.protocol (sfePartyPort 2 wIn wOut)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)
  let orig : PPTCertificate (maliciousGMWAuthHybrid 2 wIn wOut C) iI iE :=
    Classical.choice (maliciousGMWAuthHybrid_isPPT 2 wIn wOut C)
  let codec : StateCodec (maliciousGMWAuthHybrid 2 wIn wOut C) :=
    fun _ _ => orig.codec 0 ∅
  let B : ℕ := Finset.univ.sup fun t : Fin 2 → Bool => ((orig.codec 0 ∅).enc t).length
  { codec := codec
    init := (ComputableInPolyTime.const
        ((orig.codec 0 ∅).enc (fun _ : Fin 2 => false))).isPPTOn.congr fun _ => by
      dsimp only [maliciousGMWAuthHybrid, codec]
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
    handle := by
      let eIn := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
      have hp : ComputableInPolyTime
          (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
            (⟨0, x.1.replyBound, ∅⟩, x.2)) eIn eIn := by
        unfold eIn encHandlerCall
        realize_ppt
      exact orig.handle.preprocess hp
    normalize := by
      have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
          ((⟨0, x.1.replyBound, ∅⟩ : PPTParam 2), x.2))
          (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) := by
        realize_ppt
      exact orig.normalize.comp hp
    growth := fun _ _ => B
    growth_poly := .const B
    preserve := fun _ _ _ _ hres => by
      dsimp only [wordHandle] at hres
      rw [OracleComp.mem_supportWith_map_iff] at hres
      rcases hres with ⟨⟨_, t⟩, _, rfl⟩
      let t' : Fin 2 → Bool := t
      exact (Finset.le_sup (f := fun x : Fin 2 → Bool => ((orig.codec 0 ∅).enc x).length)
        (Finset.mem_univ t')).trans (Nat.le_add_left _ _) }

private noncomputable abbrev agmw2HybridWrapCert (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :=
  (maliciousGMWAuthHybridWordCert wIn wOut C).hybridWrap
    (NQ := RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ)
    (NR := RoutedNetR AuthGMWOutput AGMWCompNetR) (nq := agmwRealNetPort)

private theorem maliciousGMWAuthHybridWordCert_enc_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ) (Cset : Finset (Fin 2))
    (t : Fin 2 → Bool) :
    (((maliciousGMWAuthHybridWordCert wIn wOut C).codec κ Cset).enc t).length ≤
      (maliciousGMWAuthHybridWordCert wIn wOut C).growth ⟨0, 0, ∅⟩ [] := by
  dsimp only [maliciousGMWAuthHybridWordCert]
  exact Finset.le_sup (f := fun x : Fin 2 → Bool =>
    (((Classical.choice (maliciousGMWAuthHybrid_isPPT 2 wIn wOut C)).codec 0 ∅).enc x).length)
    (Finset.mem_univ t)

private theorem prob_isQueryBounded_of_oracle {Query α : Type} {spec : Query → Type}
    {prog : ProbOracleComp spec α} {k : ℕ} (h : OracleComp.IsQueryBounded prog k) :
    ProbOracleComp.IsQueryBounded prog k := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q cont m hq ih =>
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ?_
    rcases q with _ | _
    · simp only [Sum.elim_inl, Nat.zero_le, Nat.sub_zero, true_and]
      exact fun r => (ih r).mono (Nat.le_succ m)
    · simp only [Sum.elim_inr]
      exact ⟨Nat.le_add_left 1 m, fun r => by
        rw [Nat.add_sub_cancel]
        exact ih r⟩

private theorem lowerWith_stateT_lift_outerReply_support {Out NetR OuterR₁ OuterR₂ : Type}
    {ι : Type} {spec : ι → Type} (I : WordInterface spec) (b : ℕ) {σ : Type}
    (prog : ProbOracleComp spec (RoutedNetR Out (NetR ⊕ OuterR₂))) (s : σ)
    (y : RoutedNetR Out (NetR ⊕ OuterR₁) × σ)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith I b
      ((StateT.lift (outerReply <$> prog) :
        StateT σ (ProbOracleComp spec) (RoutedNetR Out (NetR ⊕ OuterR₁))).run s))) :
    ∃ x : RoutedNetR Out (NetR ⊕ OuterR₂), y = (outerReply x, s) := by
  dsimp only [StateT.lift, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [OracleComp.support, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hy
  rcases hy with ⟨r, hr, hy⟩
  rw [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hy
  rw [map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind] at hr
  simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hr
  rcases hr with ⟨x, _, hr⟩
  dsimp only [Function.comp_def] at hr
  rw [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
  rw [hr] at hy
  exact ⟨x, hy⟩

private theorem probOracleComp_queriesSatisfy_sup {Query α : Type} {spec : Query → Type}
    [∀ q, Finite (spec q)] (cost : Query → ℕ) (prog : ProbOracleComp spec α) :
    ∃ M : ℕ, ProbOracleComp.QueriesSatisfy (fun q => cost q ≤ M) prog := by
  classical
  induction prog with
  | pure a => exact ⟨0, OracleComp.QueriesSatisfy.pure a⟩
  | liftBind q cont ih =>
    have hbind : PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) := rfl
    rcases q with k | q
    · choose f hf using ih
      let _ : Fintype (Fin (k + 1)) := Fintype.ofFinite _
      exact ⟨Finset.univ.sup f, hbind ▸ OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.query trivial) fun r =>
        (hf r).mono fun _ h => h.trans (Finset.le_sup (Finset.mem_univ r))⟩
    · choose f hf using ih
      let _ : Fintype (spec q) := Fintype.ofFinite _
      exact ⟨max (cost q) (Finset.univ.sup f), hbind ▸ OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.query (le_max_left (cost q) (Finset.univ.sup f))) fun r =>
        (hf r).mono fun _ h =>
          h.trans ((Finset.le_sup (Finset.mem_univ r)).trans (le_max_right _ _))⟩

private theorem repliesFitOn_liftParty_const {n : ℕ} {SubIn SubOut NQ NR α ιI : Type}
    {I : ιI → Type} {subNet : WordPort NQ NR} {m : Machine I (protocolSpec n SubIn SubOut NQ NR)}
    {iI : WordInterface I} (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {b L : ℕ} {State : Type} (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (hL : ∀ r : Option SubOut, (subParty.reply r).length ≤ L)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) α) (s0 : m.State) (s : State) :
    RepliesFitOn m iI (WordInterface.protocol subParty subNet) b L oracle
      (liftParty (NetQ := NQ) (NetR := NR) prog) s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact RepliesFitOn.pure a s0 s
  | liftBind q cont ih =>
    rcases q with _ | _
    · exact RepliesFitOn.coin fun r => ih r s0 s
    · exact RepliesFitOn.query (fun y _ => hL y.1.1) (fun y _ => ih y.1.1 y.1.2 y.2)

private theorem runFrom_liftParty_lowerWith_step_le {n : ℕ} {SubIn SubOut NQ NR α ιI : Type}
    {I : ιI → Type} {m : Machine I (protocolSpec n SubIn SubOut NQ NR)}
    (iI : WordInterface I) (iJ : WordInterface (protocolSpec n SubIn SubOut NQ NR))
    (codec : WordCodec m.State) (lim M G : ℕ)
    (hstep : ∀ q s, (iJ.request (.inl q)).length ≤ M →
      ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim ((m.handle (.inl q)).run s)),
        (codec.enc y.2).length ≤ (codec.enc s).length + G)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) α)
    (hq : ProbOracleComp.QueriesSatisfy (fun q => (iJ.request (.inl q)).length ≤ M) prog)
    {k : ℕ} (hc : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog k)
    (s : m.State) :
    ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim (m.runFrom (liftParty prog) s)),
      (codec.enc y.2).length ≤ (codec.enc s).length + k * G := by
  classical
  induction hc generalizing s with
  | pure a _ =>
    intro y hy
    simp only [liftParty_pure, Machine.runFrom_pure, ProbOracleComp.lowerWith_pure,
      OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Nat.le_add_right _ _
  | liftBind q cont k₀ _ ih =>
    obtain ⟨h0, hcont⟩ := (OracleComp.IsCostBounded.liftBind_iff).mp hq
    rw [Nat.zero_sub] at hcont
    have hq₀ : Sum.elim (fun _ => True) (fun pq => (iJ.request (.inl pq)).length ≤ M) q := by
      by_contra hbad
      simp [hbad] at h0
    rcases q with m₀ | ⟨i, x⟩
    · intro y hy
      rw [liftParty, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, Machine.runFrom_bind] at hy
      have hrun : m.runFrom (OracleComp.query (Sum.inl m₀)) s =
          (fun a => (a, s)) <$> ProbOracleComp.sample (ProbComp.unifFin m₀) := by
        simp only [Machine.runFrom, OracleComp.interpret_query, Machine.handler,
          StateT.run_lift, bind_pure_comp]
      rw [hrun, map_eq_bind_pure_comp, bind_assoc] at hy
      simp only [pure_bind, Function.comp_def, ProbOracleComp.lowerWith_bind, OracleComp.support,
        OracleComp.supportWith_bind, Set.mem_iUnion₂] at hy
      rcases hy with ⟨r, _, hy⟩
      simpa only [Sum.elim_inl, Nat.add_zero] using ih r (hcont r) s y hy
    · intro y hy
      rw [liftParty, OracleComp.interpret_bind, OracleComp.interpret_query] at hy
      dsimp only [OracleComp.sumHandler, queryParty] at hy
      rw [Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.lowerWith_bind,
        OracleComp.support, OracleComp.supportWith_bind, Set.mem_iUnion₂] at hy
      rcases hy with ⟨z, hz, hy⟩
      have hz_le := hstep (i, x) s hq₀ z hz
      have hy_le := ih z.1 (hcont z.1) z.2 y hy
      dsimp only [Sum.elim_inr]
      have : k₀ * G + G = (k₀ + 1) * G := by rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem mem_support_wordHandle_self {ιI ιJ : Type} {I : ιI → Type} {J : ιJ → Type}
    (M : ℕ → Finset (Fin 2) → Machine I J) (iI : WordInterface I) (iJ : WordInterface J)
    (codec : StateCodec M) (p : PPTParam 2) (q : ιJ) (s : (M p.secParam p.corrupted).State)
    (y : J q × (M p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
      (((M p.secParam p.corrupted).handle q).run s))) :
    (iJ.reply q y.1, (codec p.secParam p.corrupted).enc y.2) ∈ OracleComp.support
      (wordHandle M iI iJ codec p (iJ.channel q, iJ.request q)
        ((codec p.secParam p.corrupted).enc s)) := by
  dsimp only [wordHandle]
  rw [WordCodec.decode_enc, WordInterface.decodeQuery_request, OracleComp.mem_supportWith_map_iff]
  exact ⟨y, hy, rfl⟩

private theorem decodeQuery_compNet_inr_le {wIn wOut : ℕ} {reqBits : List Bool} {sq : AGMWRealQ}
    {cQ dQ : ℕ}
    (hcQ : ∀ w : List Bool, (match maliciousGMW2WordCompNetPort.queryDecoder.decode w with
        | .inl _ => 0 | .inr q => (agmwRealNetPort.query q).length) ≤ cQ * (w.length + 1) ^ dQ)
    (hq : (agmw2CompIfc wIn wOut).decodeQuery (.inr ()) reqBits = .inr (.inr sq)) :
    (agmw2RealIfc.request (.inr sq)).length ≤ cQ * (reqBits.length + 1) ^ dQ := by
  change Sum.inr (maliciousGMW2WordCompNetPort.queryDecoder.decode reqBits) =
    Sum.inr (Sum.inr sq) at hq
  have hreq_eq : maliciousGMW2WordCompNetPort.queryDecoder.decode reqBits = .inr sq :=
    Sum.inr.inj hq
  have hqbound := hcQ reqBits
  rw [hreq_eq] at hqbound
  exact hqbound

private theorem maliciousGMW2Word_hd_grow {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    (d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc)
    {cG dG : ℕ}
    (hcG : ∀ x, d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam 2) encBits x).length + 1) ^ dG)
    (p : PPTParam 2) (q : Fin 2 × AuthGMWInput 2 ⊕ AGMWRealQ) (sD0 : _) (y : _ × _)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((agmw2WordRouter wIn wOut C p.secParam p.corrupted).handle q).run sD0))) :
    ((d.codec p.secParam p.corrupted).enc y.2).length ≤
      ((d.codec p.secParam p.corrupted).enc sD0).length + cG * (2 * (encPPTParam 2 p).length +
        2 * (agmw2RealIfc.request q).length + 8) ^ dG := by
  have hy' := mem_support_wordHandle_self (agmw2WordRouter wIn wOut C)
    WordInterface.empty agmw2RealIfc d.codec p q sD0 y hy
  have hpr := (d.preserve p (agmw2RealIfc.channel q, agmw2RealIfc.request q) sD0 _ hy').trans
    (Nat.add_le_add_left (hcG (p, agmw2RealIfc.request q)) _)
  have henc : (encBits (agmw2RealIfc.request q)).length = (agmw2RealIfc.request q).length := rfl
  have hlen : (encProd (encPPTParam 2) encBits (p, agmw2RealIfc.request q)).length + 1 ≤
      2 * (encPPTParam 2 p).length + 2 * (agmw2RealIfc.request q).length + 8 := by
    rw [length_encProd, henc]
    dsimp only
    omega
  exact hpr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hlen dG)) _)

private noncomputable def maliciousGMW2WordGrowth (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (Mreq cG dG cQ dQ : ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  2 * (maliciousGMWAuthHybridWordCert wIn wOut C).growth p w + 2 +
    (gmwHybridBudget 2 wIn wOut C + 1) * (cG *
      (2 * (encPPTParam 2 p).length + 2 * (Mreq + cQ * (w.length + 1) ^ dQ) + 8) ^ dG)

private theorem maliciousGMW2Word_hgrowth (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Mreq cG dG cQ dQ : ℕ) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      fun x => maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ x.1 x.2 := by
  have h1 := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  have h2 : PolyBounded (fun x : PPTParam 2 × List Bool =>
      (encProd (encPPTParam 2) encBits x).length) fun x => x.2.length :=
    (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length.mono fun _ => le_rfl
  have hbase := ((PolyBounded.const 2).mul h1).add ((PolyBounded.const 2).mul
    ((PolyBounded.const Mreq).add ((PolyBounded.const cQ).mul ((h2.add (.const 1)).pow dQ))))
  exact (((PolyBounded.const 2).mul (maliciousGMWAuthHybridWordCert wIn wOut C).growth_poly).add
    (.const 2)).add ((PolyBounded.const (gmwHybridBudget 2 wIn wOut C + 1)).mul
      ((PolyBounded.const cG).mul ((hbase.add (.const 8)).pow dG)))

private theorem maliciousGMW2Word_hcomp_len {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    {d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc}
    (Mreq cG dG cQ dQ : ℕ) (p : PPTParam 2) (req : (agmw2CompIfc wIn wOut).Channel × List Bool)
    (sA : (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State)
    (sD : (agmw2WordRouter wIn wOut C p.secParam p.corrupted).State)
    (y : (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State × _)
    (hy : ((d.codec p.secParam p.corrupted).enc y.2).length ≤
      ((d.codec p.secParam p.corrupted).enc sD).length +
        (gmwHybridBudget 2 wIn wOut C + 1) * (cG * (2 * (encPPTParam 2 p).length +
          2 * (Mreq + cQ * (req.2.length + 1) ^ dQ) + 8) ^ dG)) :
    (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc y).length ≤
      (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc
        (sA, sD)).length + maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ p req.2 := by
  rcases y with ⟨y1, y2⟩
  change (encProd (((maliciousGMWAuthHybridWordCert wIn wOut C).codec p.secParam p.corrupted).enc)
      ((d.codec p.secParam p.corrupted).enc) (y1, y2)).length ≤
    (encProd (((maliciousGMWAuthHybridWordCert wIn wOut C).codec p.secParam p.corrupted).enc)
      ((d.codec p.secParam p.corrupted).enc) (sA, sD)).length +
      maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ p req.2
  rw [length_encProd, length_encProd]
  have ha_le := maliciousGMWAuthHybridWordCert_enc_le wIn wOut C p.secParam p.corrupted y1
  have hgr_eq : (maliciousGMWAuthHybridWordCert wIn wOut C).growth ⟨0, 0, ∅⟩ [] =
      (maliciousGMWAuthHybridWordCert wIn wOut C).growth p req.2 := rfl
  rw [hgr_eq] at ha_le
  dsimp only [maliciousGMW2WordGrowth] at hy ⊢
  omega

private theorem maliciousGMW2Word_fit_net_encLen (cQ dQ cN dN : ℕ)
    (p : PPTParam 2) (req stateWord decState : List Bool) (sq : AGMWRealQ)
    (hs2 : decState.length ≤ cN * (2 * (encPPTParam 2 p).length + 1 + stateWord.length + 1) ^ dN)
    (hreq : (agmw2RealIfc.request (.inr sq)).length ≤ cQ * (req.length + 1) ^ dQ) :
    (encHandlerCall (encPPTParam 2) (encFinite agmw2RealIfc.Channel) encBits
      (p, (agmw2RealIfc.channel (.inr sq), agmw2RealIfc.request (.inr sq)), decState)).length ≤
      2 * (encPPTParam 2 p).length + 2 * (cQ * (req.length + 1) ^ dQ) +
        2 * (cN * (2 * (encPPTParam 2 p).length + 1 + stateWord.length + 1) ^ dN) + 32 := by
  dsimp only [encHandlerCall]
  rw [length_encProd, length_encProd, length_encProd]
  dsimp only
  have henc_eq : ∀ l, (encBits l).length = l.length := fun _ => rfl
  rw [henc_eq, henc_eq]
  have hcard : Nat.card agmw2RealIfc.Channel = 2 := by
    change Nat.card (Unit ⊕ Unit) = 2
    simp
  have hch_len := length_encFinite_lt (agmw2RealIfc.channel (.inr sq))
  rw [hcard] at hch_len
  omega

private theorem maliciousGMW2Word_fit_net {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    (d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc)
    {tD : PPTParam 2 × (agmw2RealIfc.Channel × List Bool) × List Bool → ℕ}
    (hMD : ComputesOracleInTimeOn
      (encHandlerCall (encPPTParam 2) (encFinite agmw2RealIfc.Channel) encBits)
      (encProd encBits encBits) tD
      (fun x => wordHandle (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc d.codec
        x.1 x.2.1 x.2.2))
    {cH dH cN dN cQ dQ bParty : ℕ}
    (hcH : ∀ x, tD x ≤ cH * ((encHandlerCall (encPPTParam 2)
      (encFinite agmw2RealIfc.Channel) encBits x).length + 1) ^ dH)
    (hcN : ∀ x, (encBits ((d.codec x.1.secParam x.1.corrupted).enc
      ((d.codec x.1.secParam x.1.corrupted).decode x.2))).length ≤
        cN * ((encProd (encPPTParam 2) encBits x).length + 1) ^ dN)
    (hcQ : ∀ w : List Bool, (match maliciousGMW2WordCompNetPort.queryDecoder.decode w with
        | .inl _ => 0 | .inr q => (agmwRealNetPort.query q).length) ≤
        cQ * ((encBits w).length + 1) ^ dQ)
    (p : PPTParam 2) (req stateWord : List Bool) {sq : AGMWRealQ}
    (hq : (agmw2CompIfc wIn wOut).decodeQuery (.inr ()) req = .inr (.inr sq))
    {σ : Type} (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) (t : σ) :
    ∀ x ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((agmw2WordRouter wIn wOut C p.secParam p.corrupted).handle (.inr sq)).run
        ((d.codec p.secParam p.corrupted).decode (Encoding.dropDelimited stateWord)))) t).support,
      (agmw2RealIfc.reply (.inr sq) x.1.1).length ≤
        bParty + cH * (2 * (encPPTParam 2 p).length + 2 * (cQ * (req.length + 1) ^ dQ) +
          2 * (cN * (2 * (encPPTParam 2 p).length + 1 + stateWord.length + 1) ^ dN) + 33) ^ dH := by
  intro x hx
  let decState := (d.codec p.secParam p.corrupted).enc
    ((d.codec p.secParam p.corrupted).decode (Encoding.dropDelimited stateWord))
  let call : PPTParam 2 × (agmw2RealIfc.Channel × List Bool) × List Bool :=
    (p, (agmw2RealIfc.channel (.inr sq), agmw2RealIfc.request (.inr sq)), decState)
  have hx_wh : ((agmw2RealIfc.reply (.inr sq) x.1.1,
      (d.codec p.secParam p.corrupted).enc x.1.2), x.2) ∈
      (ProbOracleComp.runWith o (wordHandle (agmw2WordRouter wIn wOut C)
        WordInterface.empty agmw2RealIfc d.codec call.1 call.2.1 call.2.2) t).support := by
    dsimp only [wordHandle, call, decState]
    rw [WordCodec.decode_enc, WordInterface.decodeQuery_request,
      ProbOracleComp.runWith_map, PMF.mem_support_map_iff]
    exact ⟨x, hx, rfl⟩
  have henc_eq : ∀ l, (encBits l).length = l.length := fun _ => rfl
  have hlen_out := ComputesOracleInTimeOn.length_le hMD call o t x.2 hx_wh
  have hlen_prod : (agmw2RealIfc.reply (.inr sq) x.1.1).length ≤ (encProd encBits encBits
      (agmw2RealIfc.reply (.inr sq) x.1.1, (d.codec p.secParam p.corrupted).enc x.1.2)).length := by
    rw [length_encProd, henc_eq]
    dsimp only
    omega
  have hs2_len : decState.length ≤
      cN * (2 * (encPPTParam 2 p).length + 1 + stateWord.length + 1) ^ dN := by
    change (encBits decState).length ≤ _
    refine (hcN (p, Encoding.dropDelimited stateWord)).trans
      (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left ?_ dN))
    have := Encoding.length_dropDelimited_le stateWord
    rw [length_encProd, henc_eq]
    dsimp only
    omega
  have hin_len := maliciousGMW2Word_fit_net_encLen cQ dQ cN dN p req stateWord decState sq
    hs2_len (decodeQuery_compNet_inr_le hcQ hq)
  exact hlen_prod.trans (hlen_out.trans ((hcH _).trans
    ((Nat.mul_le_mul_left cH (Nat.pow_le_pow_left (Nat.succ_le_succ hin_len) dH)).trans
      (Nat.le_add_left _ _))))

private theorem maliciousGMW2Word_queriesBounded (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    ∃ M : ℕ, ∀ (q : (Fin 2 × SFEInput (BitString wIn)) ⊕ Unit) (sA : Fin 2 → Bool),
      ProbOracleComp.QueriesSatisfy (fun pq => (agmw2RealIfc.request (.inl pq)).length ≤ M)
        ((maliciousGMWAuthHybridHandle 2 wIn wOut C q).run sA) := by
  classical
  have : Finite AuthGMWOutput := finite_authGMWOutput
  have _ : Finite (SFEInput (BitString wIn)) := Finite.of_equiv (Option (BitString wIn))
    ⟨fun | some x => .input x | none => .query, fun | .input x => some x | .query => none,
     fun | some _ => rfl | none => rfl, fun | .input _ => rfl | .query => rfl⟩
  let _ : Fintype ((Fin 2 × SFEInput (BitString wIn)) ⊕ Unit) := Fintype.ofFinite _
  let _ : Fintype (Fin 2 → Bool) := Fintype.ofFinite _
  choose f hf using fun p : ((Fin 2 × SFEInput (BitString wIn)) ⊕ Unit) × (Fin 2 → Bool) =>
    probOracleComp_queriesSatisfy_sup (fun pq => (agmw2RealIfc.request (.inl pq)).length)
      ((maliciousGMWAuthHybridHandle 2 wIn wOut C p.1).run p.2)
  exact ⟨Finset.univ.sup f, fun q sA => (hf (q, sA)).mono fun _ h =>
    h.trans (Finset.le_sup (Finset.mem_univ (q, sA)))⟩

private noncomputable def agmwPartyReplyBound : ℕ :=
  let _ : Finite AuthGMWOutput := finite_authGMWOutput
  let _ : Fintype (Option AuthGMWOutput) := Fintype.ofFinite _
  Finset.univ.sup fun r : Option AuthGMWOutput => ((authGMWPartyPort 2).reply r).length

private noncomputable def maliciousGMW2WordRouterCert (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    PPTCertificate
      (fun κ Cset => corruptRouter Cset (authGMW2WordProtocol (gmwCap 2 wIn wOut C) κ Cset))
      WordInterface.empty (WordInterface.protocol (authGMWPartyPort 2) agmwRealNetPort) :=
  Classical.choice (Protocol.IsPPT.corruptRouter
    (WordPort.computable_partyIndex (authGMWInputPort 2))
    (authGMW2WordProtocol_isPPT (cap := gmwCap 2 wIn wOut C) (.const (gmwCapVal 2 wIn wOut C))))

private theorem maliciousGMW2Word_subQ_poly :
    PolyBounded (fun w : List Bool => w.length) fun w =>
      match maliciousGMW2WordCompNetPort.queryDecoder.decode w with
      | .inl _ => 0 | .inr sq => (agmwRealNetPort.query sq).length := by
  have _ := maliciousGMW2WordCompNetPort.queryDecoder.computableInPolyTime
  have _ := agmwRealNetPort.queryDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun w : List Bool =>
      match maliciousGMW2WordCompNetPort.queryDecoder.decode w with
      | .inl _ => ([] : List Bool) | .inr sq => agmwRealNetPort.query sq) encBits encBits := by
    realize_ppt
  exact hfin.polyBounded_length.mono fun w => by
    cases maliciousGMW2WordCompNetPort.queryDecoder.decode w
    · exact Nat.zero_le _
    · exact Nat.le_refl _

private theorem maliciousGMW2Word_budget_mul_le (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (cG dG cQ dQ Mreq len B k : ℕ) (hB : B ≤ Mreq + cQ * (len + 1) ^ dQ) :
    cG * (2 * k + 2 * B + 8) ^ dG ≤
      (gmwHybridBudget 2 wIn wOut C + 1) *
        (cG * (2 * k + 2 * (Mreq + cQ * (len + 1) ^ dQ) + 8) ^ dG) := by
  have hpow : (2 * k + 2 * B + 8) ^ dG ≤
      (2 * k + 2 * (Mreq + cQ * (len + 1) ^ dQ) + 8) ^ dG :=
    Nat.pow_le_pow_left (by omega) dG
  have h1 := Nat.mul_le_mul_left cG hpow
  have h2 := Nat.mul_le_mul (Nat.le_add_left 1 (gmwHybridBudget 2 wIn wOut C)) h1
  rw [one_mul] at h2
  exact h2

private theorem maliciousGMW2Word_prodAssoc_support {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)} (p : PPTParam 2)
    {R : Type} (rep0 : R) (y : (agmw2CompMach wIn wOut C p).State)
    (prog : ProbOracleComp (protocolSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
      (R × (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State))
    (sD : (agmw2WordRouter wIn wOut C p.secParam p.corrupted).State)
    (h : (rep0, y) ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (Equiv.prodAssoc R (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State
          (agmw2WordRouter wIn wOut C p.secParam p.corrupted).State <$>
          (agmw2WordRouter wIn wOut C p.secParam p.corrupted).runFrom prog sD))) :
    ∃ (sA' : (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State)
      (sD' : (agmw2WordRouter wIn wOut C p.secParam p.corrupted).State),
      y = (sA', sD') ∧
        ((rep0, sA'), sD') ∈ OracleComp.support
          (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
            ((agmw2WordRouter wIn wOut C p.secParam p.corrupted).runFrom prog sD)) := by
  dsimp only [agmw2CompMach, hybridWrap, hybridWrapWith, Machine.comp, Machine.State] at y
  rw [map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind] at h
  change (rep0, y) ∈ OracleComp.support _ at h
  simp only [OracleComp.support, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at h
  rcases h with ⟨⟨⟨r', sA'⟩, sD'⟩, hz, hy⟩
  dsimp only [Function.comp_def] at hy
  rw [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hy
  rcases hy with ⟨rfl, rfl⟩
  exact ⟨sA', sD', rfl, hz⟩

private theorem maliciousGMW2Word_preserve_lift {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    (d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc)
    {Mreq cG dG cQ dQ : ℕ}
    (hcG : ∀ x : PPTParam 2 × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam 2) encBits x).length + 1) ^ dG)
    (p : PPTParam 2) (req : (agmw2CompIfc wIn wOut).Channel × List Bool)
    (sA : (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State)
    (sD : (agmw2WordRouter wIn wOut C p.secParam p.corrupted).State) {R : Type}
    (prog : ProbOracleComp (partySpec 2 (AuthGMWInput 2) AuthGMWOutput)
      (R × (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State))
    (hqSat : ProbOracleComp.QueriesSatisfy
      (fun pq => (agmw2RealIfc.request (.inl pq)).length ≤ Mreq) prog)
    (hqBnd : ProbOracleComp.IsQueryBounded prog (gmwHybridBudget 2 wIn wOut C))
    (rep : R) (sA' : (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State)
    (sD' : (agmw2WordRouter wIn wOut C p.secParam p.corrupted).State)
    (hz : ((rep, sA'), sD') ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((agmw2WordRouter wIn wOut C p.secParam p.corrupted).runFrom (liftParty prog) sD))) :
    (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc
      (sA', sD')).length ≤
    (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc
      (sA, sD)).length + maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ p req.2 := by
  have hrun := runFrom_liftParty_lowerWith_step_le WordInterface.empty agmw2RealIfc
    (d.codec p.secParam p.corrupted) p.replyBound Mreq
    (cG * (2 * (encPPTParam 2 p).length + 2 * Mreq + 8) ^ dG)
    (fun q sD0 _ z hz => (maliciousGMW2Word_hd_grow d hcG p (.inl q) sD0 z hz).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by omega) dG)) _))
    prog hqSat hqBnd sD
  refine maliciousGMW2Word_hcomp_len Mreq cG dG cQ dQ p req sA sD (sA', sD')
    ((hrun ((rep, sA'), sD') hz).trans (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.le_succ _)
        (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by omega) dG))) _))

private theorem maliciousGMW2Word_preserve_hybrid {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    (d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc)
    {Mreq cG dG cQ dQ : ℕ}
    (hMreq : ∀ (q : (Fin 2 × SFEInput (BitString wIn)) ⊕ Unit) (sA : Fin 2 → Bool),
      ProbOracleComp.QueriesSatisfy (fun pq => (agmw2RealIfc.request (.inl pq)).length ≤ Mreq)
        ((maliciousGMWAuthHybridHandle 2 wIn wOut C q).run sA))
    (hcG : ∀ x : PPTParam 2 × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam 2) encBits x).length + 1) ^ dG)
    (p : PPTParam 2) (req : (agmw2CompIfc wIn wOut).Channel × List Bool)
    (s : (agmw2CompMach wIn wOut C p).State)
    (q₀ : (Fin 2 × SFEInput (BitString wIn)) ⊕ Unit)
    (rep0 : protocolSpec 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) (Sum.elim Sum.inl (fun u => .inr (.inl u)) q₀))
    (y : (agmw2CompMach wIn wOut C p).State)
    (hsup : (rep0, y) ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((agmw2CompMach wIn wOut C p).handle
          (Sum.elim Sum.inl (fun u => .inr (.inl u)) q₀)).run s))) :
    (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc y).length ≤
      (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc s).length +
        maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ p req.2 := by
  rcases q₀ with ⟨i, xIn⟩ | u
  · dsimp only [agmw2CompMach, hybridWrap, hybridWrapWith, Machine.comp, Machine.State,
      StateT.run, Sum.elim] at s y hsup
    rcases s with ⟨sA, sD⟩
    have hqb : ProbOracleComp.IsQueryBounded
        ((maliciousGMWAuthHybridHandle 2 wIn wOut C (.inl (i, xIn))).run sA)
        (gmwHybridBudget 2 wIn wOut C) :=
      prob_isQueryBounded_of_oracle
        (isQueryBounded_maliciousGMWAuthHybridHandle 2 wIn wOut C (.inl (i, xIn)) sA)
    rcases maliciousGMW2Word_prodAssoc_support p rep0 y _ sD hsup with ⟨sA', sD', rfl, hz⟩
    exact maliciousGMW2Word_preserve_lift d hcG p req sA sD _ (hMreq (.inl (i, xIn)) sA) hqb
      rep0 sA' sD' hz (cQ := cQ) (dQ := dQ)
  · dsimp only [Sum.elim] at rep0
    dsimp only [agmw2CompMach, hybridWrap, hybridWrapWith, Machine.comp, Machine.State,
      StateT.run, Sum.elim] at s y hsup
    rcases s with ⟨sA, sD⟩
    have hqb : ProbOracleComp.IsQueryBounded
        ((maliciousGMWAuthHybridHandle 2 wIn wOut C (.inr u)).run sA)
        (gmwHybridBudget 2 wIn wOut C) :=
      prob_isQueryBounded_of_oracle
        (isQueryBounded_maliciousGMWAuthHybridHandle 2 wIn wOut C (.inr u) sA)
    rcases maliciousGMW2Word_prodAssoc_support p rep0 y _ sD hsup with ⟨sA', sD', rfl, hz⟩
    change ((rep0, sA'), sD') ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        ((agmw2WordRouter wIn wOut C p.secParam p.corrupted).runFrom (liftParty (StateT.run
          (Sum.inl <$> (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).handle (.inr u))
          sA)) sD)) at hz
    rw [StateT.run_map, map_eq_bind_pure_comp, liftParty_bind, Machine.runFrom_bind,
      ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hz
    rcases hz with ⟨⟨⟨rep1, sA1⟩, sD1⟩, hz0, hy⟩
    dsimp only [Function.comp_def] at hy
    rw [liftParty_pure, Machine.runFrom_pure, ProbOracleComp.lowerWith_pure,
      OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨⟨_, rfl⟩, rfl⟩
    exact maliciousGMW2Word_preserve_lift d hcG p req sA sD _ (hMreq (.inr u) sA) hqb
      rep1 sA' sD' hz0 (cQ := cQ) (dQ := dQ)

private theorem maliciousGMW2Word_preserve_sq {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    (d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc)
    {Mreq cG dG cQ dQ : ℕ}
    (hcG : ∀ x : PPTParam 2 × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam 2) encBits x).length + 1) ^ dG)
    (hcQ : ∀ w : List Bool,
      (match maliciousGMW2WordCompNetPort.queryDecoder.decode w with
        | .inl _ => 0 | .inr sq => (agmwRealNetPort.query sq).length) ≤ cQ * (w.length + 1) ^ dQ)
    (p : PPTParam 2) (req : (agmw2CompIfc wIn wOut).Channel × List Bool)
    (s : (agmw2CompMach wIn wOut C p).State) {sq : AGMWRealQ}
    (hq : (agmw2CompIfc wIn wOut).decodeQuery req.1 req.2 = .inr (.inr sq))
    (rep0 : Unit ⊕ AGMWRealR) (y : (agmw2CompMach wIn wOut C p).State)
    (hsup : (rep0, y) ∈ OracleComp.supportWith (fun _ => Set.univ)
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((agmw2CompMach wIn wOut C p).handle (.inr (.inr sq))).run s))) :
    (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc y).length ≤
      (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc s).length +
        maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ p req.2 := by
  simp only [StateT.run] at hsup
  dsimp only [agmw2CompMach, hybridWrap, hybridWrapWith, Machine.comp, Machine.State,
    StateT.run, StateT.lift] at s y hsup
  rcases s with ⟨sA, sD⟩
  rcases maliciousGMW2Word_prodAssoc_support p rep0 y _ sD hsup with ⟨sA0, sD0, rfl, hz0⟩
  rw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query, map_eq_bind_pure_comp,
    bind_assoc, ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hz0
  rcases hz0 with ⟨⟨r_sub, sD'⟩, hz, hy⟩
  dsimp only [Function.comp_def, Prod.map] at hy
  rw [pure_bind, Machine.runFrom_pure, ProbOracleComp.lowerWith_pure,
    OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hy
  rcases hy with ⟨⟨_, hA_eq⟩, hD_eq⟩
  rw [hA_eq, hD_eq]
  rcases hch : req.1 with _ | ⟨⟩
  · simp [agmw2CompIfc, WordInterface.protocol, WordInterface.sum, hch] at hq
  · rw [hch] at hq
    refine maliciousGMW2Word_hcomp_len Mreq cG dG cQ dQ p req sA sD (sA, sD')
      ((maliciousGMW2Word_hd_grow d hcG p (.inr sq) sD (r_sub, sD') hz).trans
        (Nat.add_le_add_left (maliciousGMW2Word_budget_mul_le wIn wOut C cG dG cQ dQ Mreq
          req.2.length _ (encPPTParam 2 p).length ((decodeQuery_compNet_inr_le hcQ hq).trans
            (Nat.le_add_left _ _))) _))

private noncomputable def maliciousGMW2WordSubLen (wIn wOut cQ dQ cN dN : ℕ)
    (x : PPTParam 2 × ((agmw2CompIfc wIn wOut).Channel × List Bool) × List Bool) : ℕ :=
  2 * (encPPTParam 2 x.1).length + 2 * (cQ * (x.2.1.2.length + 1) ^ dQ) +
    2 * (cN * (2 * (encPPTParam 2 x.1).length + 1 + x.2.2.length + 1) ^ dN) + 32

private noncomputable def maliciousGMW2WordCap (wIn wOut cH dH cQ dQ cN dN : ℕ)
    (x : PPTParam 2 × ((agmw2CompIfc wIn wOut).Channel × List Bool) × List Bool) : ℕ :=
  agmwPartyReplyBound + cH * (maliciousGMW2WordSubLen wIn wOut cQ dQ cN dN x + 1) ^ dH

private theorem maliciousGMW2Word_hcap (wIn wOut cH dH cQ dQ cN dN : ℕ) :
    ComputableInPolyTime (maliciousGMW2WordCap wIn wOut cH dH cQ dQ cN dN)
      (encHandlerCall (encPPTParam 2) (encFinite (agmw2CompIfc wIn wOut).Channel) encBits)
      encUnary := by
  unfold maliciousGMW2WordCap maliciousGMW2WordSubLen encHandlerCall
  realize_ppt

private theorem agmwPartyReply_le (r : Option AuthGMWOutput) :
    ((authGMWPartyPort 2).reply r).length ≤ agmwPartyReplyBound := by
  have : Finite AuthGMWOutput := finite_authGMWOutput
  let _ : Fintype (Option AuthGMWOutput) := Fintype.ofFinite _
  exact Finset.le_sup (f := fun r' : Option AuthGMWOutput =>
    ((authGMWPartyPort 2).reply r').length) (Finset.mem_univ r)

private theorem maliciousGMW2Word_preserve {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)}
    (d : PPTCertificate (agmw2WordRouter wIn wOut C) WordInterface.empty agmw2RealIfc)
    {Mreq cG dG cQ dQ : ℕ}
    (hMreq : ∀ (q : (Fin 2 × SFEInput (BitString wIn)) ⊕ Unit) (sA : Fin 2 → Bool),
      ProbOracleComp.QueriesSatisfy (fun pq => (agmw2RealIfc.request (.inl pq)).length ≤ Mreq)
        ((maliciousGMWAuthHybridHandle 2 wIn wOut C q).run sA))
    (hcG : ∀ x : PPTParam 2 × List Bool,
      d.growth x.1 x.2 ≤ cG * ((encProd (encPPTParam 2) encBits x).length + 1) ^ dG)
    (hcQ : ∀ w : List Bool,
      (match maliciousGMW2WordCompNetPort.queryDecoder.decode w with
        | .inl _ => 0 | .inr sq => (agmwRealNetPort.query sq).length) ≤ cQ * (w.length + 1) ^ dQ)
    (p : PPTParam 2) (req : (agmw2CompIfc wIn wOut).Channel × List Bool)
    (s : (agmw2CompMach wIn wOut C p).State) {r : List Bool × List Bool}
    (hr : r ∈ OracleComp.support (wordHandle
      (fun κ Cset => (hybridWrap (maliciousGMWAuthHybrid 2 wIn wOut C κ Cset)).comp
        (agmw2WordRouter wIn wOut C κ Cset))
      WordInterface.empty (agmw2CompIfc wIn wOut)
      ((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec) p req
      (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc s))) :
    r.2.length ≤
      (((agmw2HybridWrapCert wIn wOut C).codec.comp d.codec p.secParam p.corrupted).enc s).length +
        maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ p req.2 := by
  dsimp only [wordHandle] at hr
  rw [WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at hr
  rcases hq : (agmw2CompIfc wIn wOut).decodeQuery req.1 req.2 with ⟨i, xIn⟩ | (u | sq)
  · rw [hq] at hr
    rcases hr with ⟨⟨rep0, y⟩, hsup, rfl⟩
    exact maliciousGMW2Word_preserve_hybrid d hMreq hcG p req s (.inl (i, xIn)) rep0 y hsup
  · rw [hq] at hr
    rcases hr with ⟨⟨rep0, y⟩, hsup, rfl⟩
    exact maliciousGMW2Word_preserve_hybrid d hMreq hcG p req s (.inr u) rep0 y hsup
  · rw [hq] at hr
    rcases hr with ⟨⟨rep0, y⟩, hsup, rfl⟩
    exact maliciousGMW2Word_preserve_sq d hcG hcQ (Mreq := Mreq) p req s hq rep0 y hsup

/-- Composing `maliciousGMWAuthHybrid 2 wIn wOut C` with
`authGMW2WordProtocol (gmwCap 2 wIn wOut C)` preserves uniform strict PPT over party port
`sfePartyPort 2 wIn wOut` and unrouted network port `maliciousGMW2WordCompNetPort`. -/
theorem maliciousGMW2WordProtocol_isPPT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordProtocol wIn wOut C).IsPPT
      (sfePartyPort 2 wIn wOut) maliciousGMW2WordCompNetPort := by
  let a := agmw2HybridWrapCert wIn wOut C
  let d := maliciousGMW2WordRouterCert wIn wOut C
  obtain ⟨Mreq, hMreq⟩ := maliciousGMW2Word_queriesBounded wIn wOut C
  obtain ⟨tD, htD, hMD⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp d.handle
  obtain ⟨cH, dH, hcH⟩ := htD.exists_le
  obtain ⟨cN, dN, hcN⟩ := d.normalize.polyBounded_length.exists_le
  obtain ⟨cG, dG, hcG⟩ := d.growth_poly.exists_le
  obtain ⟨cQ, dQ, hcQ⟩ := maliciousGMW2Word_subQ_poly.exists_le
  refine ⟨PPTCertificate.compOfReachable a d (maliciousGMW2WordCap wIn wOut cH dH cQ dQ cN dN)
    (maliciousGMW2Word_hcap wIn wOut cH dH cQ dQ cN dN) ?_
    (maliciousGMW2WordGrowth wIn wOut C Mreq cG dG cQ dQ)
    (maliciousGMW2Word_hgrowth wIn wOut C Mreq cG dG cQ dQ) ?_⟩
  · rintro ⟨p, ⟨ch, req⟩, stateWord⟩ σ o t
    dsimp only
    set s := (a.codec.comp d.codec p.secParam p.corrupted).decode stateWord
    cases ch with
    | inl _ =>
      exact repliesFitOn_liftParty_const (authGMWPartyPort 2) o
        (fun r => (agmwPartyReply_le r).trans (Nat.le_add_right _ _)) _ s.2 t
    | inr chR =>
      rcases hq : (agmw2CompIfc wIn wOut).decodeQuery (.inr chR) req with ⟨_, _⟩ | (u | sq)
      · exact (by cases hq)
      · dsimp only [a, hybridWrap, hybridWrapWith, StateT.run]
        exact repliesFitOn_liftParty_const (authGMWPartyPort 2) o
          (fun r => (agmwPartyReply_le r).trans (Nat.le_add_right _ _)) _ s.2 t
      · dsimp only [a, hybridWrap, hybridWrapWith, StateT.lift]
        rw [map_eq_bind_pure_comp]
        exact RepliesFitOn.query
          (maliciousGMW2Word_fit_net d hMD hcH hcN hcQ (bParty := agmwPartyReplyBound)
            p req stateWord (Subsingleton.elim () chR ▸ hq) o t)
          fun _ _ => RepliesFitOn.pure _ _ _
  · intro p req s _codec w r hr
    exact maliciousGMW2Word_preserve d hMreq hcG hcQ p req s hr

/-! ### Simulator uniform strict-PPT certificates -/

private theorem authGMW2SimWord_preserve_aux (cap : ℕ → ℕ)
    (qPoly : PolyBounded (fun w : List Bool => (encBits w).length)
      fun w => (agmwRealNetPort.query (agmwRealNetPort.queryDecoder.decode w)).length)
    (p : PPTParam 2) (req : (WordInterface.net agmwRealNetPort).Channel × List Bool)
    (res : List Bool × List Bool) (s : AGMWSimWordState)
    (hres : res ∈ OracleComp.support (wordHandle (authGMW2SimWord cap)
      (WordInterface.net (authGMWIdealNetPort 2)) (WordInterface.net agmwRealNetPort)
      (fun _ _ => WordCodec.ofDecoder agmwSimWordStateDecoder) p req (encAGMWSimWordState s))) :
    res.2.length ≤ (encAGMWSimWordState s).length + 2 ^ 16 *
      (qPoly.exists_le.choose * (req.2.length + 1) ^ qPoly.exists_le.choose_spec.choose + 1) := by
  dsimp only [wordHandle] at hres
  rw [agmwSimWordStateDecoder.decode_enc, OracleComp.mem_supportWith_map_iff] at hres
  rcases hres with ⟨⟨r, s'⟩, hy, rfl⟩
  have hgr := authGMW2SimWord_growth cap p.secParam p.corrupted p.replyBound
    (agmwRealNetPort.queryDecoder.decode req.2) s (r, s') hy
  have hcQ := qPoly.exists_le.choose_spec.choose_spec req.2
  have henc : (encBits req.2).length = req.2.length := rfl
  rw [henc] at hcQ
  exact hgr.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

private noncomputable def authGMW2SimWordCert (cap : ℕ → ℕ)
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMW2SimWord cap)
      (WordInterface.net (authGMWIdealNetPort 2))
      (WordInterface.net agmwRealNetPort) :=
  let dec := agmwSimWordStateDecoder
  let qPoly := agmwRealNetPort.queryDecoder.computableInPolyTime.polyBounded_length
  let cQ := qPoly.exists_le.choose
  let dQ := qPoly.exists_le.choose_spec.choose
  { codec := fun _ _ => WordCodec.ofDecoder dec
    init := by
      have hc0 : ComputableInPolyTime (fun p : PPTParam 2 => decide ((0 : Fin 2) ∈ p.corrupted))
          (encPPTParam 2) encBool := by
        have _ : ComputableInPolyTime (fun c : Finset (Fin 2) => decide ((0 : Fin 2) ∈ c))
            (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
        realize_ppt
      have hc1 : ComputableInPolyTime (fun p : PPTParam 2 => decide ((1 : Fin 2) ∈ p.corrupted))
          (encPPTParam 2) encBool := by
        have _ : ComputableInPolyTime (fun c : Finset (Fin 2) => decide ((1 : Fin 2) ∈ c))
            (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
        realize_ppt
      have hi : ComputableInPolyTime
          (fun p : PPTParam 2 => AGMWSimWordState.init (cap p.secParam) p.corrupted)
          (encPPTParam 2) encAGMWSimWordState := by
        unfold AGMWSimWordState.init HComMulWordState.init HComAndWordState.init HCom2WordState.init
          HComWordState.init
        realize_ppt
      have henc : ComputableInPolyTime encAGMWSimWordState encAGMWSimWordState encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      exact (hi.isPPTOn.map henc).congr fun _ => by
        dsimp only [authGMW2SimWord]
        rfl
    handle := isOraclePPTOn_authGMW2SimWord_wordHandle hcap
    normalize := by
      have _ := dec.computableInPolyTime
      realize_ppt
    growth := fun _ w => 2 ^ 16 * (cQ * (w.length + 1) ^ dQ + 1)
    growth_poly := by
      have h2 : PolyBounded (fun x : PPTParam 2 × List Bool =>
          (encProd (encPPTParam 2) encBits x).length) fun x => x.2.length :=
        (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length.mono fun _ => le_rfl
      exact (PolyBounded.const (2 ^ 16)).mul
        (((PolyBounded.const cQ).mul ((h2.add (.const 1)).pow dQ)).add (.const 1))
    preserve := fun p req s res hres => authGMW2SimWord_preserve_aux cap qPoly p req res s hres }

/-- Uniform strict-PPT certificate for the dummy-adversary simulator
`maliciousGMW2WordDummySim wIn wOut C` over `(gmwAuthIdealNetPort 2 wIn wOut,
maliciousGMW2WordRealNetPort wIn wOut)`. -/
theorem maliciousGMW2WordDummySim_isPPT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordDummySim wIn wOut C).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) (maliciousGMW2WordRealNetPort wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim 2 wIn wOut C (maliciousGMW2WordRealNetPort wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort 2 wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2SimWord_isPPT (cap := gmwCap 2 wIn wOut C) (.const (gmwCapVal 2 wIn wOut C))))

private theorem finiteOptSFEOutput (wOut : ℕ) :
    Finite (Option (SFEOutput (BitString wOut))) :=
  Finite.of_equiv (Option (Option (BitString wOut)))
    ⟨Option.map (fun o => o.elim SFEOutput.aborted SFEOutput.output),
     Option.map (fun | SFEOutput.output x => some x | SFEOutput.aborted => none),
     fun x => by rcases x with _ | (_ | _) <;> rfl,
     fun x => by rcases x with _ | (_ | _) <;> rfl⟩

private noncomputable def maliciousGMW2WordOutBound (wIn wOut : ℕ) : ℕ :=
  let _ := finiteOptSFEOutput wOut
  let _ : Fintype (Option (SFEOutput (BitString wOut))) := Fintype.ofFinite _
  let bOut : ℕ := Finset.univ.sup fun r : Option (SFEOutput (BitString wOut)) =>
    ((sfePartyPort 2 wIn wOut).reply r).length
  max (bOut + 4) (2 ^ 16)

private theorem hybridSim_inr_inr_support (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (p : PPTParam 2)
    (subQ : RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ)
    (s : (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State)
    (y : netSpec (RoutedNetQ 2 (SFEInput (BitString wIn))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
      (RoutedNetR (SFEOutput (BitString wOut))
        (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR)) (.inr (.inr subQ)) ×
      (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (gmwAuthRealNetPort 2 wIn wOut)) p.replyBound
      (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
        (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).handle
          subQ).run s)))) :
    ∃ r_sub, y.1 = .inr (.inr r_sub) ∧
      (r_sub, y.2) ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (authGMWIdealNetPort 2))
        (p.replyBound + (((authGMWPartyPort 2).sum (authGMWBackPort 2)).reply (.inl none)).length)
        (((authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).handle subQ).run s)) := by
  rw [StateT.run_map, liftSubNet, OracleComp.interpret_map, map_eq_bind_pure_comp,
    ProbOracleComp.lowerWith_bind] at hy
  simp only [OracleComp.support, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hy
  rcases hy with ⟨⟨r_sub, s'⟩, hz, hy⟩
  dsimp only [Function.comp_def] at hy
  rw [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hy
  rw [hy]
  exact ⟨r_sub, rfl, support_lowerWith_liftSubNet (sfePartyPort 2 wIn wOut)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWPartyPort 2) (authGMWBackPort 2)
    p.replyBound
    (((authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).handle subQ).run s) hz⟩

private theorem maliciousGMW2Word_outerReply_le (wIn wOut : ℕ) {OuterR₂ : Type}
    (x : RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ OuterR₂)) :
    ((maliciousGMW2WordRealNetPort wIn wOut).reply (outerReply x)).length ≤
      maliciousGMW2WordOutBound wIn wOut := by
  let _ := finiteOptSFEOutput wOut
  let _ : Fintype (Option (SFEOutput (BitString wOut))) := Fintype.ofFinite _
  rcases x with o | (⟨⟩ | _)
  · have := Finset.le_sup (f := fun r : Option (SFEOutput (BitString wOut)) =>
      ((sfePartyPort 2 wIn wOut).reply r).length) (Finset.mem_univ o)
    change ((sfePartyPort 2 wIn wOut).reply o).length + 1 ≤ _
    dsimp only [maliciousGMW2WordOutBound]
    omega
  · change 2 ≤ maliciousGMW2WordOutBound wIn wOut
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 16) (le_max_right _ _)
  · have := Finset.le_sup (f := fun r : Option (SFEOutput (BitString wOut)) =>
      ((sfePartyPort 2 wIn wOut).reply r).length) (Finset.mem_univ none)
    change ((sfePartyPort 2 wIn wOut).reply none).length + 1 ≤ _
    dsimp only [maliciousGMW2WordOutBound]
    omega

private theorem maliciousGMW2Word_sim_inr_inr_bound (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (p : PPTParam 2)
    (subQ : RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ)
    (s0 y2 : (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State)
    (r_sub : RoutedNetR AuthGMWOutput AGMWCompNetR)
    (hy2 : (r_sub, y2) ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort 2))
      (p.replyBound + (((authGMWPartyPort 2).sum (authGMWBackPort 2)).reply (.inl none)).length)
      (((authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).handle subQ).run s0))) :
    (agmwRealNetPort.reply r_sub).length + 2 ≤ (encAGMWSimWordState s0).length +
      maliciousGMW2WordOutBound wIn wOut *
        (((maliciousGMW2WordRealNetPort wIn wOut).query (.inr (.inr subQ))).length + 1) ∧
      (encAGMWSimWordState y2).length ≤ (encAGMWSimWordState s0).length +
        maliciousGMW2WordOutBound wIn wOut *
          (((maliciousGMW2WordRealNetPort wIn wOut).query (.inr (.inr subQ))).length + 1) := by
  have hgr := authGMW2SimWord_growth (gmwCap 2 wIn wOut C) p.secParam p.corrupted _ subQ s0
    (r_sub, y2) hy2
  dsimp only at hgr
  have hK : 2 ^ 16 ≤ maliciousGMW2WordOutBound wIn wOut := le_max_right _ _
  have hq : (agmwRealNetPort.query subQ).length + 2 ≤
      ((maliciousGMW2WordRealNetPort wIn wOut).query (.inr (.inr subQ))).length + 1 := by
    change (agmwRealNetPort.query subQ).length + 2 ≤
      ((agmwRealNetPort.query subQ).length + 1) + 1 + 1
    omega
  have h1 := Nat.add_le_add (Nat.mul_le_mul_right ((agmwRealNetPort.query subQ).length + 1) hK)
    (le_trans (by decide : 2 ≤ 2 ^ 16) hK)
  have h2 := Nat.mul_le_mul_left (maliciousGMW2WordOutBound wIn wOut) hq
  exact ⟨by
      have := hgr.1
      nlinarith,
    hgr.2.trans (Nat.add_le_add_left (Nat.mul_le_mul hK (by omega)) _)⟩

private theorem maliciousGMW2Word_simCert_enc_len (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (p : PPTParam 2)
    (s : (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State) :
    ((((authGMW2SimWordCert (gmwCap 2 wIn wOut C) (.const _)).hybridSim
      (sfePartyPort 2 wIn wOut) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWPartyPort 2) agmwCompNetPort (authGMWBackPort 2)).codec
      p.secParam p.corrupted).enc s).length = (encAGMWSimWordState s).length := rfl

private theorem maliciousGMW2Word_realNet_reply_inr_inr (wIn wOut : ℕ)
    (r_sub : RoutedNetR AuthGMWOutput AGMWCompNetR) :
    ((maliciousGMW2WordRealNetPort wIn wOut).reply (.inr (.inr r_sub))).length =
      (agmwRealNetPort.reply r_sub).length + 2 := rfl

private theorem hybridSim_outerReply_bound {wIn wOut : ℕ} {OuterR₂ : Type}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (p : PPTParam 2)
    (prog : ProbOracleComp (netSpec (GMWAuthRealQ 2 wIn) (GMWAuthRealR 2 wOut))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ OuterR₂)))
    (s0 : (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State)
    (y : RoutedNetR (SFEOutput (BitString wOut))
        (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR) ×
      (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (gmwAuthRealNetPort 2 wIn wOut)) p.replyBound
      ((StateT.lift (outerReply <$> prog) : StateT _ (ProbOracleComp _)
        (RoutedNetR (SFEOutput (BitString wOut))
          (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR))).run s0)))
    (qLen : ℕ) :
    ((maliciousGMW2WordRealNetPort wIn wOut).reply y.1).length ≤
      (encAGMWSimWordState s0).length + maliciousGMW2WordOutBound wIn wOut * (qLen + 1) ∧
      (encAGMWSimWordState y.2).length ≤
        (encAGMWSimWordState s0).length + maliciousGMW2WordOutBound wIn wOut * (qLen + 1) := by
  rcases lowerWith_stateT_lift_outerReply_support _ p.replyBound prog s0 y hy with ⟨x, hy'⟩
  subst hy'
  have hr_le := maliciousGMW2Word_outerReply_le wIn wOut x
  exact ⟨(hr_le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans (Nat.le_add_left _ _),
    Nat.le_add_right _ _⟩

/-- Every `SteadyAdversaryAdmissible` adversary `A` attacking
`maliciousGMW2WordRealNetPort wIn wOut` compiles via `maliciousGMWAuthSim` and
`hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))` to a uniform strict-PPT simulator against
`gmwAuthIdealNetPort 2 wIn wOut`. -/
theorem isPPT_compSim_maliciousGMW2WordSim (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMW2WordRealNetPort wIn wOut) control A) :
    (compSim (maliciousGMWAuthSim 2 wIn wOut C)
      (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) control := by
  refine isPPT_compSim_maliciousGMWAuthSim 2 wIn wOut C control ?_
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  let simCert := (authGMW2SimWordCert (gmwCap 2 wIn wOut C) (.const _)).hybridSim
    (sfePartyPort 2 wIn wOut) (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (authGMWPartyPort 2) agmwCompNetPort (authGMWBackPort 2)
  let K : ℕ := maliciousGMW2WordOutBound wIn wOut
  refine PPTCertificate.isPPT_comp_of_steady a simCert hsteady budget hbudget
    (fun p req s => by simpa only [WordInterface.net] using hsends p req.2 s)
    (fun _ => K) (ComputableInPolyTime.const K) ?_
  intro p q s y hy
  let s0 : (authGMW2SimWord (gmwCap 2 wIn wOut C) p.secParam p.corrupted).State := s
  rcases q with pq | (⟨⟩ | subQ)
  · dsimp only [hybridSim, hybridSimMachine] at hy
    exact hybridSim_outerReply_bound C p _ s0 y hy _
  · dsimp only [hybridSim, hybridSimMachine] at hy
    exact hybridSim_outerReply_bound C p _ s0 y hy _
  · dsimp only [hybridSim, hybridSimMachine] at hy
    rcases hybridSim_inr_inr_support wIn wOut C p subQ s0 y hy with ⟨r_sub, hy1, hy2⟩
    have hb := maliciousGMW2Word_sim_inr_inr_bound wIn wOut C p subQ s0 y.2 r_sub hy2
    have hs_enc := maliciousGMW2Word_simCert_enc_len wIn wOut C p y.2
    have hs0_enc : ((simCert.codec p.secParam p.corrupted).enc s).length =
        (encAGMWSimWordState s0).length := maliciousGMW2Word_simCert_enc_len wIn wOut C p s0
    dsimp only [K, WordInterface.net] at hs_enc hs0_enc ⊢
    rw [hy1, maliciousGMW2Word_realNet_reply_inr_inr, hs_enc, hs0_enc]
    exact hb

/-! ### Exact zero-error execution identities and UC realization theorems -/

/-- **Exact zero-error dummy execution identity:** for every static coalition `Cset`, environment
`Z`, security parameter `κ`, and auxiliary input `z`, executing `maliciousGMW2WordProtocol` with
the dummy adversary equals executing `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with
`maliciousGMW2WordDummySim`. -/
theorem eval_exec_maliciousGMW2Word_dummy_eq {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2WordProtocol wIn wOut C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (maliciousGMW2WordDummySim wIn wOut C) Cset Z κ z).eval := by
  rw [maliciousGMW2WordProtocol, exec_compose_dummy, eval_exec_authGMW2Word_dummy_eq,
    eval_exec_fAuthGMWWord_eq, ← eval_exec_compose_hybridSim]
  change (exec (maliciousGMWAuthProtocol 2 wIn wOut C)
      (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) Cset Z κ z).eval = _
  rw [exec_eq_exec_dummy, exec_maliciousGMWAuth_eq, ← exec_compSim]
  rfl

/-- **Exact zero-error general-adversary execution identity:** for every adversary `A` attacking
`maliciousGMW2WordRealNetPort wIn wOut`, static coalition `Cset`, environment `Z`, security
parameter `κ`, and auxiliary input `z`, executing `maliciousGMW2WordProtocol` with `A` equals
executing `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with the composed simulator. -/
theorem eval_exec_maliciousGMW2Word_eq {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2WordProtocol wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim 2 wIn wOut C)
          (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A))
        Cset Z κ z).eval := by
  have hZ :
      absorbAdversary Cset
          (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A) Z =
        absorbAdversary Cset (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C)))
          (absorbAdversary Cset A Z) := by
    funext κ' z'
    simp only [absorbAdversary, compSim, Machine.liftRight_comp, Machine.link_comp]
  rw [exec_eq_exec_dummy, eval_exec_maliciousGMW2Word_dummy_eq, maliciousGMW2WordDummySim,
    exec_compSim, exec_compSim, hZ]

/-- **Synchronous-barrier concrete UC witness:** under `authGMW2HybridWord`'s synchronous
`finalizeWire` barrier, fixed `(wIn, wOut, C)`, `SteadyAdversaryAdmissible` gate, and uncapped
target profile, every admissible adversary `A` has an explicit strict-PPT simulator witnessing
zero-error `RuntimeBudget`-indexed concrete emulation of `fsfe` over `fHComMulWord`. -/
theorem maliciousGMW2Word_concreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2WordSource wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMW2WordRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A))
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_maliciousGMW2WordSim wIn wOut C hA.2, trivial⟩
    (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
    (fun Cset Z κ z => eval_exec_maliciousGMW2Word_eq C A Cset Z κ z)

/-- **Synchronous-barrier concrete UC emulation:** under `authGMW2HybridWord`'s synchronous
`finalizeWire` barrier, fixed `(wIn, wOut, C)`, `SteadyAdversaryAdmissible` gate, and uncapped
target profile, `maliciousGMW2WordProtocol wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over `fHComMulWord` with exact error `0`
across all `RuntimeBudget` resources. -/
theorem maliciousGMW2Word_concreteEmulates_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMW2WordRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, maliciousGMW2Word_concreteWitness_of_syncBarrier C control hA⟩

/-- **Synchronous-barrier dummy-adversary UC witness:** against `dummyAdversary` at
`maliciousGMW2WordRealNetPort wIn wOut`, `maliciousGMW2WordDummySim wIn wOut C` directly witnesses
asymptotic strict-PPT UC emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` over
`fHComMulWord` across all four static corruption sets. -/
theorem maliciousGMW2WordDummyWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut) (maliciousGMW2WordRealNetPort wIn wOut)
      (maliciousGMW2WordSource wIn wOut (maliciousGMW2WordRealNetPort wIn wOut))
      (maliciousGMWAuthTarget 2 wIn wOut
        (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR)))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySim wIn wOut C) :=
  Computational.ConcreteWitness.toWitness_runtime (PolynomiallyBounded.const 0)
    (Computational.ConcreteWitness.of_eval_eq ⟨maliciousGMW2WordDummySim_isPPT wIn wOut C, trivial⟩
      (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
      (fun Cset Z κ z => eval_exec_maliciousGMW2Word_dummy_eq C Cset Z κ z))
    (fun _ _ => negligible_zero)

/-- **Synchronous-barrier asymptotic UC witness:** for every `control` port and admissible
adversary `A`, the composed simulator witnesses `Computational.Witness` for
`maliciousGMW2WordProtocol wIn wOut C` realizing `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`
directly over `fHComMulWord`. -/
theorem maliciousGMW2WordWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2WordSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordSource wIn wOut control) (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)) :=
  Computational.ConcreteWitness.toWitness_runtime (PolynomiallyBounded.const 0)
    (maliciousGMW2Word_concreteWitness_of_syncBarrier C control hA)
    (fun _ _ => negligible_zero)

/-- **Synchronous-barrier asymptotic UC emulation:** under `authGMW2HybridWord`'s synchronous
`finalizeWire` barrier, fixed `(wIn, wOut, C)`, `SteadyAdversaryAdmissible` gate, and uncapped
target profile, `maliciousGMW2WordProtocol wIn wOut C` strictly-PPT UC-emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly over `fHComMulWord` across all static
corruptions `Cset ∈ {∅, {0}, {1}, {0, 1}}`. -/
theorem maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordSource wIn wOut control) (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  (maliciousGMW2Word_concreteEmulates_of_syncBarrier C control).toEmulatesOn_runtime
    (PolynomiallyBounded.const 0) (fun _ _ => negligible_zero)

end Cslib.Crypto.Protocols.UC
