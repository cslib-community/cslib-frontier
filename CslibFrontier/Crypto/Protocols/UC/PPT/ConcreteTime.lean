/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Explicit concrete TM step-and-query certificates for UC machines

Library infrastructure toward #11047, #6043, and #4088 (no cited result): equips UC machine
families (`Machine`, `Protocol`, `Adversary`), environments (`Environment`), and word reply bounds
with explicit concrete Turing-machine halting-time and oracle-query certificates built on
`Cslib.Probability.ComputesInTimeOn`, `Cslib.Probability.ComputesOracleInTimeAndQueriesOn`, and
`Turing.MultiTapeTM.ComputableInTimeAndSpace`, avoiding any existential hiding where closed-form
schedules are available.

* **Componentwise unit purity.** Every certificate tracks initialization steps (`initTime`),
  per-activation halting steps (`stepTime`), oracle query counts (`queryBound`), state
  renormalization time/space (`normTime`, `normSpace`), additive encoded-state growth (`growth`),
  and reply-length bounds (`replyCap`) separately without collapsing them into a single scalar.
* **Exact closed-form dummy adversary.** Because `WordInterface.net` uses a single channel `()`,
  `dummyAdversaryConcreteStepCertificate` proves an explicit, existential-free TM step
  formula via `ComputesOracleInTimeOn.query_take` and `ComputesOracleInTimeAndQueriesOn.map`, with
  exact query bound `1`, initialization time `2`, normalization time `2`, and zero state growth.
* **Exact algebraic query composition.** Query-count propagation through `Machine.id`,
  `routeCorrupt`, `Machine.liftRight`, `hybridWrap`, `Machine.comp`, `Machine.link`,
  `absorbAdversary`, `absorbHybrid`, and `exec` uses constant-free multiplicative/additive bounds
  (`q_A * q_D`, `q_Z * q_M`, `0` for closed execution) independent of polynomiality.
* **Two-way strict-PPT bridges and `WithinTimeAndQueries`.** Polynomially bounded concrete
  certificates convert to `PPTCertificate` / `Machine.IsPPTFamily` / `Environment.IsPPT` and back,
  and closed `exec` runs yield `ComputesInTime` and `Game.WithinTime` concrete security
  witnesses. Multi-round stateful step bounds for `comp`, `link`, `absorbAdversary`,
  `absorbHybrid`, and `exec` inherit their compiled TM step schedules from `PPT.Composition`,
  `PPT.Link`, and `PPT.Execution` while retaining exact algebraic query counts.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ConcreteStepCertificate`: concrete TM halting-time, query-count,
  normalization, and state-growth certificate for a UC machine family.
* `Cslib.Crypto.Protocols.UC.Machine.ComputesInTime`,
  `Cslib.Crypto.Protocols.UC.Protocol.ComputesInTime`,
  `Cslib.Crypto.Protocols.UC.Adversary.ComputesInTime`,
  `Cslib.Crypto.Protocols.UC.HybridProtocol.ComputesInTime`: propositional concrete TM certificate
  wrappers for machines, protocols, adversaries, and hybrid protocols.
* `Cslib.Crypto.Protocols.UC.Environment.ComputesInTime`: concrete `(t, q)` certificate for a
  lowered UC environment.
* `Cslib.Crypto.Protocols.UC.Machine.IsConcreteReplyBounded`: explicit reply-length cap for
  lowered machine activations.

## Main results

* `Cslib.Crypto.Protocols.UC.ConcreteStepCertificate.toPPTCertificate`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.exists_concreteStepCertificate`: two-way equivalence
  with strict-PPT machine certificates.
* `Cslib.Crypto.Protocols.UC.Environment.ComputesInTime.isPPT`,
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT.exists_computesInTime`: two-way equivalence with
  `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.UC.dummyAdversaryConcreteStepCertificate`,
  `Cslib.Crypto.Protocols.UC.dummyAdversary_concreteStepCertificate`: closed-form explicit TM step
  and `1`-query certificates for `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_wordHandle_comp`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_lowerWith_link`,
  `Cslib.Crypto.Protocols.UC.ConcreteStepCertificate.compOfBoundedState`,
  `Cslib.Crypto.Protocols.UC.Environment.ComputesInTime.absorbAdversary`,
  `Cslib.Crypto.Protocols.UC.Environment.ComputesInTime.absorbHybrid`,
  `Cslib.Crypto.Protocols.UC.Environment.ComputesInTime.innerTester_of_cuts`: concrete composition
  certificates preserving exact query bounds.
* `Cslib.Crypto.Protocols.UC.exec_computesInTime`,
  `Cslib.Crypto.Protocols.UC.exec_withinTime`,
  `Cslib.Crypto.Protocols.UC.Environment.ComputesInTime.withinTimeAndQueries`: bridges to
  closed concrete execution and `Game.WithinTimeAndQueries`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

section Certificates

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}

/-- Binary encoding of a parameter, request, and state word passed to `wordHandle`. -/
noncomputable abbrev encUCWordCall (n : ℕ) (Ch : Type) [Finite Ch] :
    PPTParam n × (Ch × List Bool) × List Bool ↪ List Bool :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

/-- Binary encoding of `(p, w) : PPTParam n × List Bool` for state normalization and growth. -/
noncomputable abbrev encUCParamBits (n : ℕ) : PPTParam n × List Bool ↪ List Bool :=
  encProd (encPPTParam n) encBits

/-- Concrete Turing-machine step, query, normalization, and state-growth certificate for a UC
machine family `M` in the word model. All resource coordinates remain distinct. -/
structure ConcreteStepCertificate
    (M : ℕ → Finset (Fin n) → Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (initTime : PPTParam n → ℕ)
    (stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ)
    (normTime normSpace : PPTParam n → List Bool → ℕ)
    (growth : PPTParam n → List Bool → ℕ) : Type where
  /-- Binary presentation of the family's private states. -/
  codec : StateCodec M
  /-- Initializing the machine and encoding its state halts within `initTime` steps. -/
  init : ComputesInTimeOn (encPPTParam n) encBits initTime
    (fun p => (codec p.secParam p.corrupted).enc <$> (M p.secParam p.corrupted).init)
  /-- One lowered activation halts within `stepTime` steps and issues at most `queryBound`
  external word queries. -/
  handle : ComputesOracleInTimeAndQueriesOn (Operation := iI.Channel)
    (encUCWordCall n iE.Channel) (encProd encBits encBits)
    (fun ⟨p, req, state⟩ => stepTime p req state)
    (fun ⟨p, req, state⟩ => queryBound p req state)
    (fun ⟨p, req, state⟩ => wordHandle M iI iE codec p req state)
  /-- Re-encoding an arbitrary decoded state word computes within `normTime` steps and
  `normSpace` workspace. -/
  normalize : ComputableInTimeAndSpace
    (fun ⟨p, w⟩ =>
      (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode w))
    (encUCParamBits n) encBits
    (fun ⟨p, w⟩ => normTime p w) (fun ⟨p, w⟩ => normSpace p w)
  /-- Starting from any encoded state, every supported activation grows the encoded state by
  at most `growth p request.2` bits. -/
  preserve : ∀ (p : PPTParam n) (request : iE.Channel × List Bool)
    (s : (M p.secParam p.corrupted).State),
    ∀ result ∈ OracleComp.support
      (wordHandle M iI iE codec p request ((codec p.secParam p.corrupted).enc s)),
      result.2.length ≤ ((codec p.secParam p.corrupted).enc s).length + growth p request.2

/-- A UC machine family runs within concrete initialization time `initTime`, activation time
`stepTime`, query bound `queryBound`, normalization `(normTime, normSpace)`, and state growth
`growth`. -/
@[expose] def Machine.ComputesInTime
    (M : ℕ → Finset (Fin n) → Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (initTime : PPTParam n → ℕ)
    (stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ)
    (normTime normSpace : PPTParam n → List Bool → ℕ)
    (growth : PPTParam n → List Bool → ℕ) : Prop :=
  Nonempty (ConcreteStepCertificate M iI iE
    initTime stepTime queryBound normTime normSpace growth)

/-- Concrete TM step-and-query certificate predicate for a UC protocol relative to `party` and
`net` word ports. -/
abbrev Protocol.ComputesInTime {In Out NetQ NetR : Type}
    (π : Protocol n In Out NetQ NetR)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (initTime : PPTParam n → ℕ)
    (stepTime queryBound : PPTParam n →
      (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ)
    (normTime normSpace : PPTParam n → List Bool → ℕ)
    (growth : PPTParam n → List Bool → ℕ) : Prop :=
  Machine.ComputesInTime π WordInterface.empty (WordInterface.protocol party net)
    initTime stepTime queryBound normTime normSpace growth

/-- Concrete TM step-and-query certificate predicate for a UC adversary relative to `net` and
`control` word ports. -/
abbrev Adversary.ComputesInTime {AdvQ AdvR NetQ NetR : Type}
    (A : Adversary n AdvQ AdvR NetQ NetR)
    (net : WordPort NetQ NetR) (control : WordPort AdvQ AdvR)
    (initTime : PPTParam n → ℕ)
    (stepTime queryBound : PPTParam n →
      (WordInterface.net control).Channel × List Bool → List Bool → ℕ)
    (normTime normSpace : PPTParam n → List Bool → ℕ)
    (growth : PPTParam n → List Bool → ℕ) : Prop :=
  Machine.ComputesInTime A (WordInterface.net net) (WordInterface.net control)
    initTime stepTime queryBound normTime normSpace growth

namespace ConcreteStepCertificate

variable {M : ℕ → Finset (Fin n) → Machine I E}
  {iI : WordInterface I} {iE : WordInterface E}
  {initTime initTime' : PPTParam n → ℕ}
  {stepTime stepTime' queryBound queryBound' :
    PPTParam n → iE.Channel × List Bool → List Bool → ℕ}
  {normTime normTime' normSpace normSpace' : PPTParam n → List Bool → ℕ}
  {growth growth' : PPTParam n → List Bool → ℕ}

/-- Monotonically relax every coordinate of a `ConcreteStepCertificate` without altering the
state codec or realizing machines. -/
def mono
    (cert : ConcreteStepCertificate M iI iE
      initTime stepTime queryBound normTime normSpace growth)
    (hinit : ∀ p, initTime p ≤ initTime' p)
    (hstep : ∀ p req state, stepTime p req state ≤ stepTime' p req state)
    (hquery : ∀ p req state, queryBound p req state ≤ queryBound' p req state)
    (hnorm : ∀ p w, normTime p w ≤ normTime' p w)
    (hspace : ∀ p w, normSpace p w ≤ normSpace' p w)
    (hgrowth : ∀ p w, growth p w ≤ growth' p w) :
    ConcreteStepCertificate M iI iE
      initTime' stepTime' queryBound' normTime' normSpace' growth' where
  codec := cert.codec
  init := cert.init.mono hinit
  handle := cert.handle.mono (fun ⟨p, req, s⟩ => hstep p req s)
    (fun ⟨p, req, s⟩ => hquery p req s)
  normalize := cert.normalize.mono (fun ⟨p, w⟩ => hnorm p w) (fun ⟨p, w⟩ => hspace p w)
  preserve p req s r hr :=
    (cert.preserve p req s r hr).trans (Nat.add_le_add_left (hgrowth p req.2) _)

/-- Every supported activation makes at most `queryBound` external word queries. -/
theorem isQueryBounded
    (cert : ConcreteStepCertificate M iI iE
      initTime stepTime queryBound normTime normSpace growth)
    (p : PPTParam n) (req : iE.Channel × List Bool) (state : List Bool) :
    (wordHandle M iI iE cert.codec p req state).IsQueryBounded (queryBound p req state) :=
  cert.handle.2 (p, req, state)

/-- Every supported word activation returns an encoded reply and next state whose lengths sum
plus `2` are at most `stepTime p req state`. -/
theorem reply_add_state_length_le
    (cert : ConcreteStepCertificate M iI iE
      initTime stepTime queryBound normTime normSpace growth)
    (p : PPTParam n) (req : iE.Channel × List Bool) (state : List Bool)
    {State : Type} (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (s s' : State) {result : List Bool × List Bool}
    (hmem : (result, s') ∈
      (ProbOracleComp.runWith oracle (wordHandle M iI iE cert.codec p req state) s).support) :
    result.1.length + result.2.length ≤ stepTime p req state := by
  have hlen := cert.handle.1.length_le (p, req, state) oracle s s' hmem
  simp only [length_encProd, encBits_apply] at hlen
  omega

/-- Every supported typed activation has encoded reply length at most `stepTime` at the encoded
pre-state. -/
theorem replyLength_le
    (cert : ConcreteStepCertificate M iI iE
      initTime stepTime queryBound normTime normSpace growth)
    (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State)
    (result : E q × (M p.secParam p.corrupted).State)
    (hresult : result ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI p.replyBound (((M p.secParam p.corrupted).handle q).run s))) :
    (iE.reply q result.1).length ≤
      stepTime p (iE.channel q, iE.request q) ((cert.codec p.secParam p.corrupted).enc s) := by
  have hmem : (iE.reply q result.1, (cert.codec p.secParam p.corrupted).enc result.2) ∈
      OracleComp.support (wordHandle M iI iE cert.codec p (iE.channel q, iE.request q)
        ((cert.codec p.secParam p.corrupted).enc s)) := by
    rw [wordHandle, iE.decodeQuery_request, (cert.codec p.secParam p.corrupted).decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨result, hresult, rfl⟩
  rw [ProbOracleComp.mem_support_iff_exists] at hmem
  obtain ⟨State, oracle, σ, σ', hrun⟩ := hmem
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
  have hle := cert.reply_add_state_length_le p (iE.channel q, iE.request q)
    ((cert.codec p.secParam p.corrupted).enc s) oracle σ σ' hrun
  dsimp only at hle
  omega

end ConcreteStepCertificate

/-- Concrete `(stepTime, queryBound)` certificate for a lowered UC environment `Z` relative to
`party` and `adv` word ports. -/
@[expose] def Environment.ComputesInTime {In Out AdvQ AdvR : Type}
    (Z : Environment n In Out AdvQ AdvR)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (stepTime queryBound : EnvParam → ℕ) : Prop :=
  ComputesOracleInTimeAndQueriesOn (Operation := (WordInterface.exec party adv).Channel)
    encEnvParam encBool stepTime queryBound
    (fun e => ProbOracleComp.lowerWith (WordInterface.exec party adv) e.replyBound
      (Z e.secParam e.aux))

namespace Environment.ComputesInTime

variable {In Out AdvQ AdvR : Type} {Z : Environment n In Out AdvQ AdvR}
  {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
  {t₁ t₂ q₁ q₂ : EnvParam → ℕ}

/-- Monotonically relax the step and query bounds of `Environment.ComputesInTime`. -/
theorem mono (h : Environment.ComputesInTime Z party adv t₁ q₁)
    (ht : ∀ e, t₁ e ≤ t₂ e) (hq : ∀ e, q₁ e ≤ q₂ e) :
    Environment.ComputesInTime Z party adv t₂ q₂ :=
  ComputesOracleInTimeAndQueriesOn.mono h ht hq

/-- A lowered environment certified at `queryBound` makes at most `queryBound e` queries. -/
theorem isQueryBounded (h : Environment.ComputesInTime Z party adv t₁ q₁) (e : EnvParam) :
    (ProbOracleComp.lowerWith (WordInterface.exec party adv) e.replyBound
      (Z e.secParam e.aux)).IsQueryBounded (q₁ e) :=
  h.2 e

end Environment.ComputesInTime

/-- Concrete per-parameter reply-length cap for all lowered activations of machine family `M`. -/
@[expose] def Machine.IsConcreteReplyBounded
    (M : ℕ → Finset (Fin n) → Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (replyCap : PPTParam n → ℕ) : Prop :=
  ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State),
    ∀ result ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI p.replyBound (((M p.secParam p.corrupted).handle q).run s)),
      (iE.reply q result.1).length ≤ replyCap p

/-- Monotonically relax the per-parameter reply cap of `Machine.IsConcreteReplyBounded`. -/
theorem Machine.IsConcreteReplyBounded.mono
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {cap₁ cap₂ : PPTParam n → ℕ}
    (h : Machine.IsConcreteReplyBounded M iI iE cap₁) (hle : ∀ p, cap₁ p ≤ cap₂ p) :
    Machine.IsConcreteReplyBounded M iI iE cap₂ :=
  fun p q s r hr => (h p q s r hr).trans (hle p)

end Certificates

section Bridges

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}

private theorem polyBounded_of_bounds_le {α : Type} (enc : α ↪ List Bool) {t : α → ℕ}
    (ht : PolyBounded (fun a => (enc a).length) t) :
    ∃ (T : ℕ → ℕ), PolynomiallyBounded T ∧ ∀ a, t a ≤ T (enc a).length := by
  obtain ⟨c, d, hle⟩ := ht.exists_le
  exact ⟨fun len => c * (len + 1) ^ d,
    polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩, hle⟩

private theorem polyBounded_of_polynomiallyBounded {α : Type} (enc : α ↪ List Bool) {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolyBounded (fun a => (enc a).length) (fun a => t (enc a).length) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp ht
  exact PolyBounded.of_forall_le c d fun a => hle (enc a).length

/-- Any concrete step certificate whose schedules are polynomially bounded yields a strict-PPT
`PPTCertificate`. -/
@[expose] noncomputable def ConcreteStepCertificate.toPPTCertificate
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {initTime : PPTParam n → ℕ}
    {stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ}
    {normTime normSpace : PPTParam n → List Bool → ℕ}
    {growth : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate M iI iE
      initTime stepTime queryBound normTime normSpace growth)
    (hinit : PolyBounded (fun p => (encPPTParam n p).length) initTime)
    (hstep : PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
      (fun ⟨p, req, state⟩ => stepTime p req state))
    (hnorm : PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => normTime p w))
    (hgrowth : PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => growth p w)) :
    PPTCertificate M iI iE where
  codec := cert.codec
  init := cert.init.isPPTOn hinit
  handle := cert.handle.1.isOraclePPTOn hstep
  normalize := by
    obtain ⟨T, hTpoly, hTle⟩ := polyBounded_of_bounds_le (encUCParamBits n) hnorm
    exact (cert.normalize.mono (fun ⟨p, w⟩ => hTle (p, w))
      (fun _ => le_rfl)).computableInPolyTime hTpoly
  growth := growth
  growth_poly := hgrowth
  preserve := cert.preserve

/-- A polynomially bounded concrete machine certificate implies `Machine.IsPPTFamily`. -/
theorem Machine.ComputesInTime.isPPTFamily
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {initTime : PPTParam n → ℕ}
    {stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ}
    {normTime normSpace : PPTParam n → List Bool → ℕ}
    {growth : PPTParam n → List Bool → ℕ}
    (hM : Machine.ComputesInTime M iI iE initTime stepTime queryBound normTime normSpace growth)
    (hinit : PolyBounded (fun p => (encPPTParam n p).length) initTime)
    (hstep : PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
      (fun ⟨p, req, state⟩ => stepTime p req state))
    (hnorm : PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => normTime p w))
    (hgrowth : PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => growth p w)) :
    Machine.IsPPTFamily M iI iE :=
  let ⟨cert⟩ := hM
  ⟨cert.toPPTCertificate hinit hstep hnorm hgrowth⟩

/-- Extract a polynomially bounded `ConcreteStepCertificate` from any `PPTCertificate`, using the
step schedule as the uniform query bound. -/
theorem PPTCertificate.exists_concreteStepCertificate
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) :
    ∃ (initTime : PPTParam n → ℕ)
      (stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ)
      (normTime normSpace : PPTParam n → List Bool → ℕ),
      PolyBounded (fun p => (encPPTParam n p).length) initTime ∧
      PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime p req state) ∧
      PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
        (fun ⟨p, req, state⟩ => queryBound p req state) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime p w) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normSpace p w) ∧
      Nonempty (ConcreteStepCertificate M iI iE
        initTime stepTime queryBound normTime normSpace cert.growth) := by
  obtain ⟨initTime, hinitPoly, hinit⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp cert.init
  obtain ⟨stepRaw, hstepPoly, hstep⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp cert.handle
  obtain ⟨tn, sn, htnPoly, hsnPoly, hnorm⟩ := cert.normalize.exists_bounds
  let stepTime : PPTParam n → iE.Channel × List Bool → List Bool → ℕ :=
    fun p req st => stepRaw (p, req, st)
  let normTime : PPTParam n → List Bool → ℕ := fun p w => tn (encUCParamBits n (p, w)).length
  let normSpace : PPTParam n → List Bool → ℕ := fun p w => sn (encUCParamBits n (p, w)).length
  refine ⟨initTime, stepTime, stepTime, normTime, normSpace,
    hinitPoly, hstepPoly, hstepPoly,
    polyBounded_of_polynomiallyBounded (encUCParamBits n) htnPoly,
    polyBounded_of_polynomiallyBounded (encUCParamBits n) hsnPoly, ⟨{
      codec := cert.codec
      init := hinit
      handle := hstep.computesOracleInTimeAndQueriesOn
      normalize := hnorm
      preserve := cert.preserve }⟩⟩

/-- Extract a polynomially bounded `Machine.ComputesInTime` witness from `Machine.IsPPTFamily`. -/
theorem Machine.IsPPTFamily.exists_computesInTime
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (hM : Machine.IsPPTFamily M iI iE) :
    ∃ (initTime : PPTParam n → ℕ)
      (stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ)
      (normTime normSpace : PPTParam n → List Bool → ℕ)
      (growth : PPTParam n → List Bool → ℕ),
      PolyBounded (fun p => (encPPTParam n p).length) initTime ∧
      PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime p req state) ∧
      PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
        (fun ⟨p, req, state⟩ => queryBound p req state) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime p w) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normSpace p w) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => growth p w) ∧
      Machine.ComputesInTime M iI iE
        initTime stepTime queryBound normTime normSpace growth := by
  obtain ⟨cert⟩ := hM
  obtain ⟨it, st, qb, nt, ns, hit, hst, hqb, hnt, hns, hcert⟩ :=
    cert.exists_concreteStepCertificate
  exact ⟨it, st, qb, nt, ns, cert.growth, hit, hst, hqb, hnt, hns, cert.growth_poly, hcert⟩

/-- A polynomially bounded concrete environment certificate implies `Environment.IsPPT`. -/
theorem Environment.ComputesInTime.isPPT {In Out AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {t q : EnvParam → ℕ}
    (ht : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) t)
    (hZ : Environment.ComputesInTime Z party adv t q) :
    Z.IsPPT party adv :=
  hZ.1.isOraclePPTOn ht

/-- Any `Environment.IsPPT` environment admits polynomially bounded concrete `(t, q)` bounds. -/
theorem Environment.IsPPT.exists_computesInTime {In Out AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    (hZ : Z.IsPPT party adv) :
    ∃ t q : EnvParam → ℕ,
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) t ∧
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) q ∧
      Environment.ComputesInTime Z party adv t q := by
  obtain ⟨t, ht, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ
  exact ⟨t, t, ht, ht, hcomp.computesOracleInTimeAndQueriesOn⟩

/-- A polynomially bounded concrete reply cap implies `Machine.IsReplyBounded`. -/
theorem Machine.IsConcreteReplyBounded.isReplyBounded
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {replyCap : PPTParam n → ℕ}
    (hpoly : PolyBounded (fun p => (encPPTParam n p).length) replyCap)
    (hcap : Machine.IsConcreteReplyBounded M iI iE replyCap) :
    Machine.IsReplyBounded M iI iE :=
  ⟨replyCap, hpoly, fun p q s r hr => hcap p q s r hr⟩

/-- Any `Machine.IsReplyBounded` family admits a polynomially bounded concrete reply cap. -/
theorem Machine.IsReplyBounded.exists_concrete
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (hR : Machine.IsReplyBounded M iI iE) :
    ∃ replyCap : PPTParam n → ℕ,
      PolyBounded (fun p => (encPPTParam n p).length) replyCap ∧
      Machine.IsConcreteReplyBounded M iI iE replyCap := by
  obtain ⟨cap, hpoly, hcap⟩ := hR
  exact ⟨cap, hpoly, fun p q s r hr => hcap p q s r hr⟩

end Bridges

section DummyAdversary

variable {n : ℕ}

private theorem almostConstTime_nil {α : Type} (encIn : α ↪ List Bool) :
    almostConstTime encIn encBits (fun _ : α => ([] : List Bool)) ∅ [] = 2 := by
  simp [almostConstTime]

private theorem computable_nil {α : Type} (encIn : α ↪ List Bool) :
    ComputableInTimeAndSpace (fun _ : α => ([] : List Bool)) encIn encBits
      (fun _ => 2) (fun _ => 0) := by
  rw [← almostConstTime_nil encIn]
  exact computableInTimeAndSpace_almostConstTime _ ∅ [] fun _ _ => rfl

/-- Distributional equality rewriting `wordHandle` of `dummyAdversary` to one bounded query
followed by reply normalization and pairing with `[]`. -/
private theorem wordHandle_dummyAdversary_eq {NetQ NetR : Type} (net : WordPort NetQ NetR)
    (p : PPTParam n) (req : Unit × List Bool) (state : List Bool) :
    wordHandle (dummyAdversary n NetQ NetR) (WordInterface.net net) (WordInterface.net net)
        (fun _ _ => punitWordCodec) p req state =
      (fun r => (net.reply (net.replyDecoder.decode r), ([] : List Bool))) <$>
        (List.take p.replyBound <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool)
          ((), net.query (net.queryDecoder.decode req.2))) := by
  simp only [wordHandle, dummyAdversary, Machine.id, punitWordCodec, WordInterface.net,
    StateT.run, StateT.lift, ProbOracleComp.lowerWith, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply]
  rfl

/-- **Explicit closed-form TM certificate for `dummyAdversary`.** Given deterministic TM bounds
`hqPrep` and `hrPost` for the `WordPort` request and reply normalizers, `dummyAdversary` admits a
constant-free `ConcreteStepCertificate` with initialization time `2`, normalization time `2`, zero
space/state growth, exact query bound `1`, and explicit step schedule. -/
noncomputable def dummyAdversaryConcreteStepCertificate
    {NetQ NetR : Type} (net : WordPort NetQ NetR)
    {tPrep sPrep : PPTParam n × (Unit × List Bool) × List Bool → ℕ}
    {tPost sPost : List Bool → ℕ}
    {tPostCap : PPTParam n → Unit × List Bool → List Bool → ℕ}
    (hqPrep : ComputableInTimeAndSpace
      (fun ⟨p, req, _⟩ => (net.query (net.queryDecoder.decode req.2), p.replyBound))
      (encUCWordCall n Unit) (encProd encBits encUnary) tPrep sPrep)
    (hrPost : ComputableInTimeAndSpace
      (fun r : List Bool => (net.reply (net.replyDecoder.decode r), ([] : List Bool)))
      encBits (encProd encBits encBits) tPost sPost)
    (hrCap : ∀ p req state r, r.length ≤ p.replyBound → tPost r ≤ tPostCap p req state) :
    ConcreteStepCertificate (dummyAdversary n NetQ NetR)
      (WordInterface.net net) (WordInterface.net net)
      (fun _ => 2)
      (fun p req state =>
        2 * (2 * tPrep (p, req, state) +
          (4 * (net.query (net.queryDecoder.decode req.2)).length + 2 * p.replyBound + 6) + 4) +
          tPostCap p req state + 4)
      (fun _ _ _ => 1)
      (fun _ _ => 2)
      (fun _ _ => 0)
      (fun _ _ => 0) where
  codec := fun _ _ => punitWordCodec
  init := (computable_nil (encPPTParam n)).computesInTimeOn
  handle := by
    have hq := ComputesOracleInTimeOn.query_take (Operation := Unit) () hqPrep
    have hqFull : ComputesOracleInTimeAndQueriesOn (Operation := Unit)
        (encUCWordCall n Unit) encBits
        (fun ⟨p, req, state⟩ => 2 * tPrep (p, req, state) +
          (4 * (net.query (net.queryDecoder.decode req.2)).length + 2 * p.replyBound + 6) + 4)
        (fun _ => 1)
        (fun ⟨p, req, _⟩ => List.take p.replyBound <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool)
          ((), net.query (net.queryDecoder.decode req.2))) :=
      ⟨hq, fun ⟨p, req, _⟩ => ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        .pure _ 0).mono (by simp)⟩
    have hmap := ComputesOracleInTimeAndQueriesOn.map
        (tf' := fun ⟨p, req, state⟩ => tPostCap p req state) hqFull hrPost ?_
    · refine ⟨hmap.1.congr ?_, fun x => ?_⟩
      · rintro ⟨p, req, state⟩ State oracle s
        dsimp only
        erw [wordHandle_dummyAdversary_eq]
      · rcases x with ⟨p, req, state⟩
        dsimp only
        erw [wordHandle_dummyAdversary_eq]
        exact hmap.2 (p, req, state)
    · rintro ⟨p, req, state⟩ State oracle s s' r hr
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        PMF.mem_support_map_iff] at hr
      rcases hr with ⟨⟨w, _⟩, _, heq⟩
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      exact hrCap p req state (List.take p.replyBound w) (List.length_take_le _ _)
  normalize := computable_nil (encUCParamBits n)
  preserve p req s result hresult := by
    erw [wordHandle_dummyAdversary_eq] at hresult
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact Nat.le_refl 0

/-- Every `dummyAdversary` on an arbitrary `WordPort NetQ NetR` admits a polynomially bounded
`ConcreteStepCertificate` with exact query bound `1`, initialization time `2`, normalization
time `2`, and zero state growth. -/
theorem dummyAdversary_concreteStepCertificate (n : ℕ) {NetQ NetR : Type}
    (net : WordPort NetQ NetR) :
    ∃ (stepTime : PPTParam n →
        (WordInterface.net net).Channel × List Bool → List Bool → ℕ),
      PolyBounded (fun x => (encUCWordCall n Unit x).length)
        (fun ⟨p, req, state⟩ => stepTime p req state) ∧
      Adversary.ComputesInTime (dummyAdversary n NetQ NetR) net net
        (fun _ => 2) stepTime (fun _ _ _ => 1) (fun _ _ => 2) (fun _ _ => 0) (fun _ _ => 0) := by
  have hqPoly : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
        (net.query (net.queryDecoder.decode x.2.1.2), x.1.replyBound))
      (encUCWordCall n Unit) (encProd encBits encUnary) := by
    unfold encUCWordCall encHandlerCall
    have hqDec := net.queryDecoder.computableInPolyTime
    fun_prop
  have hrPoly : ComputableInPolyTime
      (fun r : List Bool => (net.reply (net.replyDecoder.decode r), ([] : List Bool)))
      encBits (encProd encBits encBits) := by
    have hrDec := net.replyDecoder.computableInPolyTime
    fun_prop
  obtain ⟨tp, sp, htpPoly, -, hqPrep⟩ := hqPoly.exists_bounds
  obtain ⟨tr, sr, htrPoly, -, hrPost⟩ := hrPoly.exists_bounds
  obtain ⟨cr, dr, htrLe⟩ := polynomiallyBounded_iff_le.mp htrPoly
  let tPostCap : PPTParam n → Unit × List Bool → List Bool → ℕ :=
    fun p _ _ => cr * (p.replyBound + 1) ^ dr
  let cert := dummyAdversaryConcreteStepCertificate net hqPrep hrPost
    (tPostCap := tPostCap) fun p _ _ r hr =>
      (htrLe r.length).trans (Nat.mul_le_mul_left cr (Nat.pow_le_pow_left (by omega) dr))
  have htpPB : PolyBounded (fun x => (encUCWordCall n Unit x).length)
      (fun x => tp (encUCWordCall n Unit x).length) :=
    polyBounded_of_polynomiallyBounded (encUCWordCall n Unit) htpPoly
  have hreqLenPB : PolyBounded (fun x => (encUCWordCall n Unit x).length)
      (fun x => (net.query (net.queryDecoder.decode x.2.1.2)).length) :=
    (net.queryDecoder.computableInPolyTime.comp
      (show ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
          x.2.1.2)
        (encUCWordCall n Unit) encBits by
          unfold encUCWordCall encHandlerCall; fun_prop)).polyBounded_length
  have hrepPB : PolyBounded (fun x => (encUCWordCall n Unit x).length)
      (fun x => x.1.replyBound) :=
    (show ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
        x.1.replyBound) (encUCWordCall n Unit) encUnary by
      unfold encUCWordCall encHandlerCall; fun_prop).polyBounded_length.mono fun x => by simp
  refine ⟨_, ?_, ⟨cert⟩⟩
  exact ((((PolyBounded.const 2).mul htpPB).add
    ((((PolyBounded.const 4).mul hreqLenPB).add ((PolyBounded.const 2).mul hrepPB)).add
      (.const 6))).add (.const 4) |> (PolyBounded.const 2).mul).add
      (((PolyBounded.const cr).mul ((hrepPB.add (.const 1)).pow dr)).add (.const 4))

end DummyAdversary

section QueryComposition

variable {n : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

private theorem isCostBounded_const_mul {Query : Type} {spec : Query → Type} {α : Type}
    {prog : ProbOracleComp spec α} {q k : ℕ} (h : prog.IsQueryBounded q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => k)) prog (q * k) := by
  induction prog generalizing q with
  | pure a => exact .pure a (q * k)
  | liftBind op cont ih =>
    dsimp only [ProbOracleComp.IsQueryBounded] at h
    rw [OracleComp.IsCostBounded.liftBind_iff] at h
    rw [OracleComp.IsCostBounded.liftBind_iff]
    cases op with
    | inl m =>
      refine ⟨Nat.zero_le _, fun a => ?_⟩
      simpa using ih a (by simpa using h.2 a)
    | inr u =>
      have hk : k ≤ q * k := by simpa using Nat.mul_le_mul_right k h.1
      refine ⟨hk, fun a => ?_⟩
      have hsub : q * k - k = (q - 1) * k := by rw [Nat.sub_mul, Nat.one_mul]
      simpa [hsub] using ih a (by simpa using h.2 a)

/-- Every word activation of `Machine.id` issues at most `1` external query. -/
theorem isQueryBounded_wordHandle_id (I : WordInterface E)
    (p : PPTParam n) (req : I.Channel × List Bool) (state : List Bool) :
    (wordHandle (fun _ _ => Machine.id E) I I
      (fun _ _ => punitWordCodec) p req state).IsQueryBounded 1 := by
  simp only [wordHandle, Machine.id, punitWordCodec, StateT.run, StateT.lift,
    ProbOracleComp.lowerWith]
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by simp)

/-- `Machine.id` over any `WordInterface E` admits a concrete step certificate with exact query
bound `1`, initialization time `2`, normalization time `2`, and zero state growth. -/
theorem Machine.id_exists_concreteStepCertificate (I : WordInterface E) :
    ∃ (stepTime : PPTParam n → I.Channel × List Bool → List Bool → ℕ),
      PolyBounded (fun x => (encUCWordCall n I.Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime p req state) ∧
      Machine.ComputesInTime (fun _ _ => Machine.id E) I I
        (fun _ => 2) stepTime (fun _ _ _ => 1) (fun _ _ => 2) (fun _ _ => 0) (fun _ _ => 0) := by
  have hquery : IsOraclePPTOn (encUCWordCall n I.Channel) encBits
      (fun x : PPTParam n × (I.Channel × List Bool) × List Bool =>
        I.reply (I.decodeQuery x.2.1.1 x.2.1.2) <$>
          ProbOracleComp.lowerWith I x.1.replyBound
            (ProbOracleComp.query (I.decodeQuery x.2.1.1 x.2.1.2))) := by
    refine I.isOraclePPTOn_lowerWith_decodeQuery
      (ch := fun x : PPTParam n × (I.Channel × List Bool) × List Bool => x.2.1.1)
      (word := fun x => x.2.1.2) (limit := fun x => x.1.replyBound) ?_ ?_ ?_ <;>
      (unfold encUCWordCall encHandlerCall; fun_prop)
  have hpair : IsOraclePPTOn (encUCWordCall n I.Channel) (encProd encBits encBits)
      (fun ⟨p, req, state⟩ =>
        wordHandle (fun _ _ => Machine.id E) I I (fun _ _ => punitWordCodec) p req state) := by
    refine (hquery.map (f := fun w => (w, ([] : List Bool))) (by fun_prop)).congr
      fun ⟨p, req, state⟩ _ _ _ => ?_
    simp only [wordHandle, Machine.id, punitWordCodec, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  obtain ⟨stepRaw, hstepPoly, hstep⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hpair
  refine ⟨fun p req st => stepRaw (p, req, st), hstepPoly, ⟨{
    codec := fun _ _ => punitWordCodec
    init := (computable_nil (encPPTParam n)).computesInTimeOn
    handle := ⟨hstep, fun ⟨p, req, state⟩ => isQueryBounded_wordHandle_id I p req state⟩
    normalize := computable_nil (encUCParamBits n)
    preserve := fun p req s result hresult => by
      dsimp only [wordHandle] at hresult
      rw [OracleComp.mem_supportWith_map_iff] at hresult
      rcases hresult with ⟨_, _, rfl⟩
      exact Nat.le_refl 0 }⟩⟩

/-- Running `prog` against a stateful word handler whose activations each issue at most `qD`
external queries issues at most `qA * qD` external queries in total. -/
theorem isQueryBounded_run_interpret_wordHandle
    {M : ℕ → Finset (Fin n) → Machine I J}
    (iI : WordInterface I) (iJ : WordInterface J) (codec : StateCodec M)
    (p : PPTParam n) {α : Type}
    (prog : ProbOracleComp (fun _ : iJ.Channel × List Bool => List Bool) α)
    {qA qD : ℕ} (hqA : prog.IsQueryBounded qA)
    (hqD : ∀ req s, (wordHandle M iI iJ codec p req s).IsQueryBounded qD) (s : List Bool) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (wordHandle M iI iJ codec p)) prog).run s).IsQueryBounded (qA * qD) :=
  ProbOracleComp.IsCostBounded.run_interpret
    (fun req state => hqD req state) (isCostBounded_const_mul hqA) s

/-- Running an open program `prog` through `M.runFrom` under a `RepliesFitOn` certificate at
truncation cap `L` issues at most `qProg * qM` external queries whenever the `L`-lowered `prog`
issues at most `qProg` queries and every activation of `M` issues at most `qM` queries. -/
theorem isQueryBounded_lowerWith_runFrom_of_repliesFit
    (M : ℕ → Finset (Fin n) → Machine I J)
    (iI : WordInterface I) (iJ : WordInterface J) (codec : StateCodec M)
    (p : PPTParam n) (L : ℕ) {α : Type} (prog : ProbOracleComp J α)
    (s0 : (M p.secParam p.corrupted).State) {qProg qM : ℕ}
    (hqProg : (ProbOracleComp.lowerWith iJ L prog).IsQueryBounded qProg)
    (hqM : ∀ req s, (wordHandle M iI iJ codec p req s).IsQueryBounded qM)
    (hfit : ∀ (State : Type) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
      (s : State), RepliesFitOn (M p.secParam p.corrupted) iI iJ p.replyBound L oracle prog s0 s) :
    (ProbOracleComp.lowerWith iI p.replyBound
      ((M p.secParam p.corrupted).runFrom prog s0)).IsQueryBounded (qProg * qM) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' result
      transcript hmem => ?_
  have heq := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    M iI iJ codec p L prog (OracleComp.withTranscript oracle) s0 (s, [])
    (hfit _ (OracleComp.withTranscript oracle) (s, []))
  have hmap : ((result.1, (codec p.secParam p.corrupted).enc result.2), s', transcript) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        ((OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordHandle M iI iJ codec p)) (ProbOracleComp.lowerWith iJ L prog)).run
          ((codec p.secParam p.corrupted).enc s0)) (s, [])).support := by
    rw [heq]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(result, s', transcript), hmem, rfl⟩
  exact (isQueryBounded_run_interpret_wordHandle iI iJ codec p
    (ProbOracleComp.lowerWith iJ L prog) hqProg hqM
    ((codec p.secParam p.corrupted).enc s0)).length_transcript_le oracle hmap

/-- Composite machine `(A.comp D)` makes at most `qA * qD` external queries when caller `A`
makes at most `qA` calls to `D` at internal cap `L`, callee `D` makes at most `qD` external
queries per activation, and reachable internal replies fit within `L`. -/
theorem isQueryBounded_wordHandle_comp
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    (iI : WordInterface I) (iJ : WordInterface J) (iE : WordInterface E)
    (ca : StateCodec A) (cd : StateCodec D)
    (p : PPTParam n) (req : iE.Channel × List Bool) (state : List Bool)
    (L qA qD : ℕ)
    (hqA : (wordHandle A iJ iE ca ⟨p.secParam, L, p.corrupted⟩ req (undelimit state)).IsQueryBounded
      qA)
    (hqD : ∀ reqD sD, (wordHandle D iI iJ cd p reqD sD).IsQueryBounded qD)
    (hfit : ∀ (State : Type) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
      (s : State),
      RepliesFitOn (D p.secParam p.corrupted) iI iJ p.replyBound L oracle
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run
          ((ca p.secParam p.corrupted).decode (undelimit state)))
        ((cd p.secParam p.corrupted).decode (dropDelimited state)) s) :
    (wordHandle (fun κ C => (A κ C).comp (D κ C)) iI iE (StateCodec.comp ca cd)
      p req state).IsQueryBounded (qA * qD) := by
  let sa := (ca p.secParam p.corrupted).decode (undelimit state)
  let sd := (cd p.secParam p.corrupted).decode (dropDelimited state)
  let q := iE.decodeQuery req.1 req.2
  have hprog :
      (ProbOracleComp.lowerWith iJ L (((A p.secParam p.corrupted).handle q).run sa)).IsQueryBounded
        qA := by
    have hqA' : ((fun result => (iE.reply q result.1, (ca p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith iJ L (((A p.secParam p.corrupted).handle q).run sa)).IsQueryBounded
        qA := by
      simpa only [wordHandle, sa, q, WordCodec.decode_enc] using hqA
    exact (OracleComp.isCostBounded_map_iff _ _ _).mp hqA'
  have hrf := isQueryBounded_lowerWith_runFrom_of_repliesFit D iI iJ cd p L
    (((A p.secParam p.corrupted).handle q).run sa) sd hprog hqD hfit
  dsimp only [wordHandle, Machine.comp, StateT.run, StateCodec.comp]
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (by simpa only [ProbOracleComp.lowerWith, StateT.run, sa, sd, q] using hrf))

/-- Linking a lowered environment `Z` against a reply-fitting machine `M` at corruption set `C`
and cap `L` yields a lowered environment making at most `qZ * qM` external queries. -/
theorem isQueryBounded_lowerWith_link
    {In Out AdvQ AdvR : Type}
    (M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out AdvQ AdvR))
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (codec : StateCodec M) (Z : Environment n In Out AdvQ AdvR)
    (C : Finset (Fin n)) (e : EnvParam) (L qZ qM : ℕ)
    (hqZ : (ProbOracleComp.lowerWith (WordInterface.exec party adv) L
      (Z e.secParam e.aux)).IsQueryBounded qZ)
    (hqM : ∀ req s,
      (wordHandle M iI (WordInterface.exec party adv) codec
        ⟨e.secParam, e.replyBound, C⟩ req s).IsQueryBounded qM)
    (s0 : (M e.secParam C).State)
    (hfit : ∀ (State : Type) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
      (s : State),
      RepliesFitOn (M e.secParam C) iI (WordInterface.exec party adv) e.replyBound L oracle
        (Z e.secParam e.aux) s0 s) :
    (ProbOracleComp.lowerWith iI e.replyBound
      ((M e.secParam C).runFrom (Z e.secParam e.aux) s0)).IsQueryBounded (qZ * qM) :=
  isQueryBounded_lowerWith_runFrom_of_repliesFit M iI (WordInterface.exec party adv) codec
    ⟨e.secParam, e.replyBound, C⟩ L (Z e.secParam e.aux) s0 hqZ hqM hfit

/-- A lowered `Machine.link` preserves the product query bound `qZ * qM` when every reachable
initial state obeys `RepliesFitOn` at cap `L`. -/
theorem isQueryBounded_link
    {In Out AdvQ AdvR : Type}
    (M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out AdvQ AdvR))
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (codec : StateCodec M) (Z : Environment n In Out AdvQ AdvR)
    (C : Finset (Fin n)) (e : EnvParam) (L qZ qM : ℕ)
    (hqZ : (ProbOracleComp.lowerWith (WordInterface.exec party adv) L
      (Z e.secParam e.aux)).IsQueryBounded qZ)
    (hqM : ∀ req s,
      (wordHandle M iI (WordInterface.exec party adv) codec
        ⟨e.secParam, e.replyBound, C⟩ req s).IsQueryBounded qM)
    (hfit : ∀ s0 ∈ (M e.secParam C).init.eval.support,
      ∀ (State : Type) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
        (s : State),
      RepliesFitOn (M e.secParam C) iI (WordInterface.exec party adv) e.replyBound L oracle
        (Z e.secParam e.aux) s0 s) :
    (ProbOracleComp.lowerWith iI e.replyBound
      ((M e.secParam C).link (Z e.secParam e.aux))).IsQueryBounded (qZ * qM) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' result
      transcript hmem => ?_
  have hfst : ∀ x : (M e.secParam C).State,
      Prod.fst <$> (M e.secParam C).runFrom (Z e.secParam e.aux) x =
        ((M e.secParam C).runFrom (Z e.secParam e.aux) x) >>= pure ∘ Prod.fst := fun x => by
    rw [map_eq_bind_pure_comp]
  dsimp only [Machine.link] at hmem
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
    PMF.mem_support_bind_iff] at hmem
  obtain ⟨s0, hs0, hrun⟩ := hmem
  dsimp only [Function.comp_def] at hrun
  rw [hfst, ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
    PMF.mem_support_bind_iff] at hrun
  obtain ⟨⟨res0, s1, tr1⟩, hrun0, hrest⟩ := hrun
  dsimp only [Function.comp_apply] at hrest
  rw [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrest
  obtain ⟨_, hrest2⟩ := Prod.mk.inj hrest
  obtain ⟨_, rfl⟩ := Prod.mk.inj hrest2
  exact (isQueryBounded_lowerWith_link M iI party adv codec Z C e L qZ qM hqZ hqM s0
    (hfit s0 hs0)).length_transcript_le oracle hrun0

/-- A closed UC execution makes `0` external queries. -/
theorem isQueryBounded_exec
    {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.sample (exec π A C Z κ z) : WordOracleComp Empty (Bool)).IsQueryBounded 0 :=
  ProbOracleComp.IsQueryBounded.sample _

end QueryComposition

section WrappersAndComp

variable {n : ℕ} {ιI ιJ ιE ιL ιR : Type}
  {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type} {L : ιL → Type} {R : ιR → Type}

/-- Query count of `routeCorrupt C (M κ C)` is bounded per activation by the maximum of the
underlying machine's party and network branch query bounds. -/
theorem isQueryBounded_wordHandle_routeCorrupt
    {In Out NetQ NetR : Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    (codec : StateCodec M)
    {qM : PPTParam n → (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ}
    (hqM : ∀ p req st,
      (wordHandle M iI (WordInterface.protocol party net) codec p req st).IsQueryBounded
        (qM p req st))
    (p : PPTParam n)
    (req : (WordInterface.protocol party (WordPort.sum party net)).Channel × List Bool)
    (state : List Bool) :
    (wordHandle (fun κ C => UC.routeCorrupt C (M κ C)) iI
      (WordInterface.protocol party (WordPort.sum party net)) codec p req state).IsQueryBounded
      (match req.1 with
      | .inl () => qM p (.inl (), req.2) state
      | .inr () => max (qM p (.inl (), req.2.tail) state) (qM p (.inr (), req.2.tail) state)) := by
  rcases req with ⟨ch | ch, w⟩
  · cases ch
    dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      UC.routeCorrupt]
    by_cases hmem : (party.queryDecoder.decode w).1 ∈ p.corrupted
    · simp only [hmem, ↓reduceIte, StateT.run_pure, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure, map_pure]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · simp only [hmem, ↓reduceIte]
      exact hqM p (.inl (), w) state
  · cases ch
    dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      UC.routeCorrupt, WordPort.sum, Decoder.sum]
    cases hhead : w.headD false with
    | true =>
      simp only [↓reduceIte, routeNet]
      rw [StateT.run_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mp
            (hqM p (.inr (), w.tail) state)))).mono (le_max_right _ _)
    | false =>
      by_cases hmem : (party.queryDecoder.decode w.tail).1 ∈ p.corrupted
      · simp only [Bool.false_eq_true, ↓reduceIte, routeNet, hmem]
        rw [StateT.run_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((OracleComp.isCostBounded_map_iff _ _ _).mp
              (hqM p (.inl (), w.tail) state)))).mono (le_max_left _ _)
      · simp only [Bool.false_eq_true, ↓reduceIte, routeNet, hmem, StateT.run_pure,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure]
        exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- Every `ConcreteStepCertificate` with polynomially bounded schedules induces a concrete
certificate for `routeCorrupt`, preserving exact branch-wise query bounds. -/
theorem ConcreteStepCertificate.routeCorrupt
    {In Out NetQ NetR : Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {initTime : PPTParam n → ℕ}
    {stepTime queryBound : PPTParam n →
      (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ}
    {normTime normSpace : PPTParam n → List Bool → ℕ}
    {growth : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate M iI (WordInterface.protocol party net)
      initTime stepTime queryBound normTime normSpace growth)
    (hinit : PolyBounded (fun p => (encPPTParam n p).length) initTime)
    (hstep : PolyBounded (fun x => (encUCWordCall n
      (WordInterface.protocol party net).Channel x).length)
      (fun ⟨p, req, state⟩ => stepTime p req state))
    (hnorm : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime p w))
    (hgrowth : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => growth p w)) :
    ∃ (stepTime' : PPTParam n →
        (WordInterface.protocol party (WordPort.sum party net)).Channel × List Bool →
          List Bool → ℕ),
      PolyBounded (fun x => (encUCWordCall n
        (WordInterface.protocol party (WordPort.sum party net)).Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime' p req state) ∧
      Machine.ComputesInTime (fun κ C => UC.routeCorrupt C (M κ C)) iI
        (WordInterface.protocol party (WordPort.sum party net))
        initTime stepTime'
        (fun p req st => match req.1 with
          | .inl () => queryBound p (.inl (), req.2) st
          | .inr () => max (queryBound p (.inl (), req.2.tail) st)
            (queryBound p (.inr (), req.2.tail) st))
        normTime normSpace (fun p w => growth p w + growth p w.tail) := by
  let ppt := (cert.toPPTCertificate hinit hstep hnorm hgrowth).routeCorrupt hparty
  obtain ⟨stRaw, hst, hstepRaw⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp ppt.handle
  refine ⟨fun p req st => stRaw (p, req, st), hst, ⟨{
    codec := cert.codec
    init := cert.init
    handle := ⟨hstepRaw, fun ⟨p, req, state⟩ =>
      isQueryBounded_wordHandle_routeCorrupt cert.codec cert.isQueryBounded p req state⟩
    normalize := cert.normalize
    preserve := ppt.preserve }⟩⟩

private theorem isQueryBounded_lowerWith_liftRightProgram {α : Type}
    (iL : WordInterface L) (iR : WordInterface R) (b q : ℕ) (prog : ProbOracleComp R α)
    (hq : (ProbOracleComp.lowerWith iR b prog).IsQueryBounded q) :
    (ProbOracleComp.lowerWith (iL.sum iR) b
      (Machine.liftRightProgram L prog)).IsQueryBounded q := by
  induction prog generalizing q with
  | pure a =>
    exact OracleComp.IsCostBounded.pure a q
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιR) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      have hsam :
          ProbOracleComp.simulate ((iL.sum iR).lowerQuery b)
            (OracleComp.interpret (fun k => OracleComp.query (Sum.inl k)) (ProbComp.unifFin k)) =
            ProbOracleComp.sample (ProbComp.unifFin k) := by
        change ProbOracleComp.simulate ((iL.sum iR).lowerQuery b)
          (ProbOracleComp.sample (ProbComp.unifFin k)) = _
        exact ProbOracleComp.simulate_sample ((iL.sum iR).lowerQuery b) (ProbComp.unifFin k)
      rw [hk, Machine.liftRightProgram, ProbOracleComp.lowerWith]
      simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
        ProbOracleComp.simulate_bind]
      rw [hsam]
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ _)
        (fun a => ProbOracleComp.lowerWith (iL.sum iR) b
          (Machine.liftRightProgram L (cont a)))) q
      change ProbOracleComp.IsQueryBounded
        (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ iR.Channel × List Bool)
          (fun a => ProbOracleComp.lowerWith iR b (cont a))) q at hq
      dsimp only [ProbOracleComp.IsQueryBounded] at hq ⊢
      rw [OracleComp.IsCostBounded.liftBind_iff] at hq ⊢
      exact ⟨hq.1, fun a => ih a q (hq.2 a)⟩
    | inr r =>
      have hr : PFunctor.FreeM.liftBind (Sum.inr r : ℕ ⊕ ιR) cont =
          (ProbOracleComp.query r >>= cont) := rfl
      rw [hr, Machine.liftRightProgram, ProbOracleComp.lowerWith]
      simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, WordInterface.sum, map_eq_bind_pure_comp,
        Function.comp_apply, bind_assoc, pure_bind]
      simp only [hr, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_eq_bind_pure_comp,
        Function.comp_apply, bind_assoc, pure_bind] at hq
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind
        (Sum.inr (Sum.map iL.channel iR.channel (Sum.inr r),
          Sum.elim iL.request iR.request (Sum.inr r)) : ℕ ⊕ _) _) q
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind
        (Sum.inr (iR.channel r, iR.request r) : ℕ ⊕ _) _) q at hq
      dsimp only [ProbOracleComp.IsQueryBounded] at hq ⊢
      rw [OracleComp.IsCostBounded.liftBind_iff] at hq ⊢
      exact ⟨hq.1, fun w => ih _ (q - 1) (by
        simpa [ProbOracleComp.IsQueryBounded, ProbOracleComp.lowerWith, pure_bind] using hq.2 w)⟩

/-- Every `ConcreteStepCertificate` with polynomially bounded schedules lifts past a left
interface `iL` via `Machine.liftRight` (and `liftAdversary`), preserving exact query bounds on
right channels and issuing `1` query on forwarded left channels. -/
theorem ConcreteStepCertificate.liftRight
    {M : ℕ → Finset (Fin n) → Machine R E}
    {iR : WordInterface R} {iE : WordInterface E}
    (iL : WordInterface L)
    {initTime : PPTParam n → ℕ}
    {stepTime queryBound : PPTParam n → iE.Channel × List Bool → List Bool → ℕ}
    {normTime normSpace : PPTParam n → List Bool → ℕ}
    {growth : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate M iR iE
      initTime stepTime queryBound normTime normSpace growth)
    (hinit : PolyBounded (fun p => (encPPTParam n p).length) initTime)
    (hstep : PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
      (fun ⟨p, req, state⟩ => stepTime p req state))
    (hnorm : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime p w))
    (hgrowth : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => growth p w)) :
    ∃ (stepTime' : PPTParam n → (iL.sum iE).Channel × List Bool → List Bool → ℕ),
      PolyBounded (fun x => (encUCWordCall n (iL.sum iE).Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime' p req state) ∧
      Machine.ComputesInTime (fun κ C => Machine.liftRight L (M κ C)) (iL.sum iR) (iL.sum iE)
        initTime stepTime'
        (fun p req st => match req.1 with
          | .inl _ => 1
          | .inr chE => queryBound p (chE, req.2) st)
        normTime normSpace growth := by
  let ppt := (cert.toPPTCertificate hinit hstep hnorm hgrowth).liftRight iL
  obtain ⟨stRaw, hst, hstepRaw⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp ppt.handle
  refine ⟨fun p req st => stRaw (p, req, st), hst, ⟨{
    codec := cert.codec
    init := cert.init
    handle := ⟨hstepRaw, fun ⟨p, req, state⟩ => ?_⟩
    normalize := cert.normalize
    preserve := ppt.preserve }⟩⟩
  rcases req with ⟨cL | cE, w⟩
  · simp only [wordHandle, WordInterface.sum, Machine.liftRight, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith]
    exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by simp)
  · have hq := cert.isQueryBounded p (cE, w) state
    unfold wordHandle at hq ⊢
    dsimp only [WordInterface.sum, Machine.liftRight]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_lowerWith_liftRightProgram iL iR p.replyBound (queryBound p (cE, w) state)
        _ ((OracleComp.isCostBounded_map_iff _ _ _).mp hq))

/-- Lift an adversary's `ConcreteStepCertificate` past the party port (`liftAdversary`). -/
theorem ConcreteStepCertificate.liftAdversary
    {In Out NetQ NetR AdvQ AdvR : Type}
    {A : Adversary n AdvQ AdvR NetQ NetR}
    {netPort : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    (party : WordPort (Fin n × In) (Option Out))
    {initTime : PPTParam n → ℕ}
    {stepTime queryBound : PPTParam n →
      (WordInterface.net adv).Channel × List Bool → List Bool → ℕ}
    {normTime normSpace : PPTParam n → List Bool → ℕ}
    {growth : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate A (WordInterface.net netPort) (WordInterface.net adv)
      initTime stepTime queryBound normTime normSpace growth)
    (hinit : PolyBounded (fun p => (encPPTParam n p).length) initTime)
    (hstep : PolyBounded (fun x => (encUCWordCall n
      (WordInterface.net adv).Channel x).length)
      (fun ⟨p, req, state⟩ => stepTime p req state))
    (hnorm : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime p w))
    (hgrowth : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => growth p w)) :
    ∃ (stepTime' : PPTParam n →
        (WordInterface.exec party adv).Channel × List Bool → List Bool → ℕ),
      PolyBounded (fun x => (encUCWordCall n
        (WordInterface.exec party adv).Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime' p req state) ∧
      Machine.ComputesInTime (fun κ C => UC.liftAdversary (In := In) (Out := Out) (A κ C))
        (WordInterface.protocol party netPort) (WordInterface.exec party adv)
        initTime stepTime'
        (fun p req st => match req.1 with
          | .inl _ => 1
          | .inr ch => queryBound p (ch, req.2) st)
        normTime normSpace growth := by
  let ppt := (cert.toPPTCertificate hinit hstep hnorm hgrowth).liftAdversary party
  obtain ⟨stRaw, hst, hstepRaw⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp ppt.handle
  refine ⟨fun p req st => stRaw (p, req, st), hst, ⟨{
    codec := cert.codec
    init := cert.init
    handle := ⟨hstepRaw, fun ⟨p, req, state⟩ => ?_⟩
    normalize := cert.normalize
    preserve := ppt.preserve }⟩⟩
  rcases req with ⟨cL | cE, w⟩
  · simp only [wordHandle, WordInterface.exec, WordInterface.protocol, WordInterface.sum,
      UC.liftAdversary, Machine.liftRight, StateT.run, StateT.lift, ProbOracleComp.lowerWith]
    exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by simp)
  · have hq := cert.isQueryBounded p (cE, w) state
    unfold wordHandle at hq ⊢
    dsimp only [WordInterface.exec, WordInterface.protocol, WordInterface.sum,
      UC.liftAdversary, Machine.liftRight]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_lowerWith_liftRightProgram (WordInterface.net party)
        (WordInterface.net netPort) p.replyBound (queryBound p (cE, w) state)
        _ ((OracleComp.isCostBounded_map_iff _ _ _).mp hq))

/-- Concrete TM step-and-query certificate predicate for a UC hybrid protocol. -/
abbrev HybridProtocol.ComputesInTime {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (initTime : PPTParam n → ℕ)
    (stepTime queryBound : PPTParam n →
      (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ)
    (normTime normSpace : PPTParam n → List Bool → ℕ)
    (growth : PPTParam n → List Bool → ℕ) : Prop :=
  Machine.ComputesInTime ρ (WordInterface.net subParty) (WordInterface.protocol party net)
    initTime stepTime queryBound normTime normSpace growth

private theorem isQueryBounded_lowerWith_liftParty {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (b q : ℕ) (prog : ProbOracleComp (partySpec n SubIn SubOut) α)
    (hq : (ProbOracleComp.lowerWith (WordInterface.net subParty) b prog).IsQueryBounded q) :
    (ProbOracleComp.lowerWith (WordInterface.protocol subParty nq) b
      (liftParty (NetQ := NQ) (NetR := NR) prog)).IsQueryBounded q := by
  induction prog generalizing q with
  | pure a => exact OracleComp.IsCostBounded.pure a q
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Fin n × SubIn) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      have hsam : ProbOracleComp.simulate ((WordInterface.protocol subParty nq).lowerQuery b)
          (OracleComp.interpret (fun k => OracleComp.query (Sum.inl k)) (ProbComp.unifFin k)) =
          ProbOracleComp.sample (ProbComp.unifFin k) := by
        change ProbOracleComp.simulate ((WordInterface.protocol subParty nq).lowerQuery b)
          (ProbOracleComp.sample (ProbComp.unifFin k)) = _
        exact ProbOracleComp.simulate_sample ((WordInterface.protocol subParty nq).lowerQuery b)
          (ProbComp.unifFin k)
      rw [hk, liftParty, ProbOracleComp.lowerWith]
      simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
        ProbOracleComp.simulate_bind]
      rw [hsam]
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ _)
        (fun a => ProbOracleComp.lowerWith (WordInterface.protocol subParty nq) b
          (liftParty (cont a)))) q
      change ProbOracleComp.IsQueryBounded
        (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ (WordInterface.net subParty).Channel × List Bool)
          (fun a => ProbOracleComp.lowerWith (WordInterface.net subParty) b
            (cont a))) q at hq
      dsimp only [ProbOracleComp.IsQueryBounded] at hq ⊢
      rw [OracleComp.IsCostBounded.liftBind_iff] at hq ⊢
      exact ⟨hq.1, fun a => ih a q (hq.2 a)⟩
    | inr r =>
      have hr : PFunctor.FreeM.liftBind (Sum.inr r : ℕ ⊕ Fin n × SubIn) cont =
          (ProbOracleComp.query r >>= cont) := rfl
      rw [hr, liftParty, ProbOracleComp.lowerWith]
      simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_query, queryParty,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        WordInterface.protocol, WordInterface.sum, WordInterface.net,
        map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
      simp only [hr, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
        map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind] at hq
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inl (), subParty.query r) : ℕ ⊕ _) _) q
      change ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind
        (Sum.inr ((), subParty.query r) : ℕ ⊕ _) _) q at hq
      dsimp only [ProbOracleComp.IsQueryBounded] at hq ⊢
      rw [OracleComp.IsCostBounded.liftBind_iff] at hq ⊢
      exact ⟨hq.1, fun w => ih _ (q - 1) (by
        simpa [ProbOracleComp.IsQueryBounded, ProbOracleComp.lowerWith, WordInterface.net,
          pure_bind] using hq.2 w)⟩

private theorem liftParty_map_sumInl {n : ℕ} {SubIn SubOut NQ NR α β S : Type}
    (x : StateT S (ProbOracleComp (partySpec n SubIn SubOut)) α) (s : S) :
    StateT.run (fun t => liftParty (NetQ := NQ) (NetR := NR) ((Sum.inl (β := β) <$> x).run t))
        s =
      (fun p => (Sum.inl (β := β) p.1, p.2)) <$>
        liftParty (NetQ := NQ) (NetR := NR) (x.run s) := by
  change liftParty (NetQ := NQ) (NetR := NR) ((Sum.inl (β := β) <$> x).run s) = _
  rw [StateT.run_map, liftParty, OracleComp.interpret_map]; rfl

/-- Query count of `hybridWrap (ρ κ C)` preserves `ρ`'s query bound on party and parent-network
branches and issues `1` query on forwarded subroutine-network branches. -/
theorem isQueryBounded_wordHandle_hybridWrap
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (codec : StateCodec ρ)
    {qρ : PPTParam n → (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ}
    (hqρ : ∀ p req st, (wordHandle ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) codec p req st).IsQueryBounded (qρ p req st))
    (p : PPTParam n)
    (req : (WordInterface.protocol party (WordPort.sum net nq)).Channel × List Bool)
    (state : List Bool) :
    (wordHandle (fun κ C => UC.hybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.protocol subParty nq)
      (WordInterface.protocol party (WordPort.sum net nq)) codec p req state).IsQueryBounded
      (match req.1 with
      | .inl () => qρ p (.inl (), req.2) state
      | .inr () => if req.2.headD false then 1 else qρ p (.inr (), req.2.tail) state) := by
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
  · have hq := hqρ p (.inl (), w) state
    unfold wordHandle at hq ⊢
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, UC.hybridWrap]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_lowerWith_liftParty subParty nq p.replyBound (qρ p (.inl (), w) state)
        _ ((OracleComp.isCostBounded_map_iff _ _ _).mp hq))
  · dsimp only [wordHandle]
    generalize hqeq :
      (WordInterface.protocol party (WordPort.sum net nq)).decodeQuery (.inr ()) w = q0
    by_cases hw : w.headD false = true
    · have hval : q0 = Sum.inr (Sum.inr (nq.queryDecoder.decode w.tail)) := by
        rw [← hqeq]; cases w with
        | nil => simp at hw
        | cons b bs => cases b <;> [simp at hw; rfl]
      subst hval
      dsimp only [UC.hybridWrap]
      simp only [StateT.run_lift, ProbOracleComp.lowerWith, queryAdv]
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).mono (by cases w <;> simp_all)
    · have hval : q0 = Sum.inr (Sum.inl (net.queryDecoder.decode w.tail)) := by
        rw [← hqeq]; cases w with
        | nil => rfl
        | cons b bs => cases b <;> [rfl; simp at hw]
      subst hval
      have hq := hqρ p (.inr (), w.tail) state
      unfold wordHandle at hq
      have hdec' : (WordInterface.protocol party net).decodeQuery (.inr ()) w.tail =
          Sum.inr (net.queryDecoder.decode w.tail) := rfl
      rw [hdec'] at hq
      dsimp only [UC.hybridWrap]
      change ProbOracleComp.IsQueryBounded
        ((fun result : _ × (ρ p.secParam p.corrupted).State =>
          (((WordInterface.protocol party (WordPort.sum net nq)).reply
            (Sum.inr (Sum.inl (net.queryDecoder.decode w.tail)))) result.1,
            (codec p.secParam p.corrupted).enc result.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.protocol subParty nq) p.replyBound _) _
      rw [liftParty_map_sumInl, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
      change ProbOracleComp.IsQueryBounded
        (_ <$> (_ <$> ProbOracleComp.lowerWith _ _ (liftParty _))) _
      refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isQueryBounded_lowerWith_liftParty subParty nq p.replyBound
            (qρ p (.inr (), w.tail) state) _
            ((OracleComp.isCostBounded_map_iff _ _ _).mp hq)))).mono ?_
      cases w <;> simp_all

/-- Every `ConcreteStepCertificate` for a hybrid protocol induces a concrete certificate for
`hybridWrap` preserving exact query bounds on party and network branches. -/
theorem ConcreteStepCertificate.hybridWrap
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} (nq : WordPort NQ NR)
    {initTime : PPTParam n → ℕ}
    {stepTime queryBound : PPTParam n →
      (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ}
    {normTime normSpace : PPTParam n → List Bool → ℕ}
    {growth : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate ρ (WordInterface.net subParty)
      (WordInterface.protocol party net)
      initTime stepTime queryBound normTime normSpace growth)
    (hinit : PolyBounded (fun p => (encPPTParam n p).length) initTime)
    (hstep : PolyBounded (fun x => (encUCWordCall n
      (WordInterface.protocol party net).Channel x).length)
      (fun ⟨p, req, state⟩ => stepTime p req state))
    (hnorm : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime p w))
    (hgrowth : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => growth p w)) :
    ∃ (stepTime' : PPTParam n →
        (WordInterface.protocol party (WordPort.sum net nq)).Channel × List Bool →
          List Bool → ℕ),
      PolyBounded (fun x => (encUCWordCall n
        (WordInterface.protocol party (WordPort.sum net nq)).Channel x).length)
        (fun ⟨p, req, state⟩ => stepTime' p req state) ∧
      Machine.ComputesInTime (fun κ C => UC.hybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
        (WordInterface.protocol subParty nq)
        (WordInterface.protocol party (WordPort.sum net nq))
        initTime stepTime'
        (fun p req st => match req.1 with
          | .inl () => queryBound p (.inl (), req.2) st
          | .inr () => if req.2.headD false then 1 else queryBound p (.inr (), req.2.tail) st)
        normTime normSpace (fun p w => growth p w + growth p w.tail) := by
  let ppt := (cert.toPPTCertificate hinit hstep hnorm hgrowth).hybridWrap (nq := nq)
  obtain ⟨stRaw, hst, hstepRaw⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp ppt.handle
  refine ⟨fun p req st => stRaw (p, req, st), hst, ⟨{
    codec := cert.codec
    init := cert.init
    handle := ⟨hstepRaw, fun ⟨p, req, state⟩ =>
      isQueryBounded_wordHandle_hybridWrap cert.codec cert.isQueryBounded p req state⟩
    normalize := cert.normalize
    preserve := ppt.preserve }⟩⟩

/-- Concrete composition of two `ConcreteStepCertificate`s under a machine-wide internal reply
cap `L p` and callee state capacity `B p`: yields a concrete certificate for `(A.comp D)` with
explicit multiplicative query bound
`qbA ⟨p.secParam, L p, p.corrupted⟩ req (undelimit st) * qDMax p`. -/
theorem ConcreteStepCertificate.compOfBoundedState
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    {itA itD : PPTParam n → ℕ}
    {stA qbA : PPTParam n → iE.Channel × List Bool → List Bool → ℕ}
    {stD qbD : PPTParam n → iJ.Channel × List Bool → List Bool → ℕ}
    {ntA nsA ntD nsD gA gD : PPTParam n → List Bool → ℕ}
    (ca : ConcreteStepCertificate A iJ iE itA stA qbA ntA nsA gA)
    (cd : ConcreteStepCertificate D iI iJ itD stD qbD ntD nsD gD)
    (hitA : PolyBounded (fun p => (encPPTParam n p).length) itA)
    (hstA : PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
      (fun ⟨p, req, st⟩ => stA p req st))
    (hntA : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => ntA p w))
    (hgA : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => gA p w))
    (hitD : PolyBounded (fun p => (encPPTParam n p).length) itD)
    (hstD : PolyBounded (fun x => (encUCWordCall n iJ.Channel x).length)
      (fun ⟨p, req, st⟩ => stD p req st))
    (hntD : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => ntD p w))
    (hgD : PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => gD p w))
    (L : PPTParam n → ℕ) (hL : ComputableInPolyTime L (encPPTParam n) encUnary)
    (B : PPTParam n → ℕ) (hB : PolyBounded (fun p => (encPPTParam n p).length) B)
    (returned : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      (iJ.reply q y.1).length ≤ L p)
    (boundedState : ∀ (p : PPTParam n) q s (y : J q × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((cd.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((cd.codec p.secParam p.corrupted).enc s).length)
    (qDMax : PPTParam n → ℕ)
    (hqDMax : ∀ p reqD sD, qbD p reqD sD ≤ qDMax p) :
    ∃ (initTime' : PPTParam n → ℕ)
      (stepTime' : PPTParam n → iE.Channel × List Bool → List Bool → ℕ)
      (normTime' normSpace' growth' : PPTParam n → List Bool → ℕ),
      PolyBounded (fun p => (encPPTParam n p).length) initTime' ∧
      PolyBounded (fun x => (encUCWordCall n iE.Channel x).length)
        (fun ⟨p, req, st⟩ => stepTime' p req st) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normTime' p w) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => normSpace' p w) ∧
      PolyBounded (fun x => (encUCParamBits n x).length) (fun ⟨p, w⟩ => growth' p w) ∧
      Machine.ComputesInTime (fun κ C => (A κ C).comp (D κ C)) iI iE
        initTime' stepTime'
        (fun p req st => qbA ⟨p.secParam, L p, p.corrupted⟩ req (undelimit st) * qDMax p)
        normTime' normSpace' growth' := by
  let pa : PPTCertificate A iJ iE := ca.toPPTCertificate hitA hstA hntA hgA
  let pd : PPTCertificate D iI iJ := cd.toPPTCertificate hitD hstD hntD hgD
  let ppt := pa.compOfBoundedState pd L hL B hB
    (fun p q s y hy => returned p q s y hy)
    (fun p q s y hy => boundedState p q s y hy)
  obtain ⟨it, hit, hinit⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp ppt.init
  obtain ⟨stRaw, hst, hhandle⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp ppt.handle
  obtain ⟨tn, sn, htnPoly, hsnPoly, hnorm⟩ := ppt.normalize.exists_bounds
  have hcod : ppt.codec = ca.codec.comp cd.codec :=
    PPTCertificate.compOfBoundedState_codec pa pd L hL B hB _ _
  refine ⟨it, fun p req st => stRaw (p, req, st),
    fun p w => tn (encUCParamBits n (p, w)).length,
    fun p w => sn (encUCParamBits n (p, w)).length,
    ppt.growth, hit, hst,
    polyBounded_of_polynomiallyBounded (encUCParamBits n) htnPoly,
    polyBounded_of_polynomiallyBounded (encUCParamBits n) hsnPoly,
    ppt.growth_poly, ⟨{
      codec := ppt.codec
      init := hinit
      handle := ⟨hhandle, fun ⟨p, req, stWord⟩ => ?_⟩
      normalize := hnorm
      preserve := ppt.preserve }⟩⟩
  rw [hcod]
  exact isQueryBounded_wordHandle_comp iI iJ iE ca.codec cd.codec p req stWord (L p)
    (qbA ⟨p.secParam, L p, p.corrupted⟩ req (undelimit stWord)) (qDMax p)
    (ca.isQueryBounded _ req (undelimit stWord))
    (fun reqD sD => (cd.isQueryBounded p reqD sD).mono (hqDMax p reqD sD))
    fun State o t => RepliesFitOn.of_global (D p.secParam p.corrupted) iI iJ p.replyBound (L p) o
      (returned p) _ _ t

end WrappersAndComp

section EnvironmentAndExec

variable {n : ℕ} {ιI : Type} {I : ιI → Type}

/-- Concrete `(t, q)` environment preservation under `Machine.link` with an explicit reachable
reply cap `cap` and uniform machine query cap `qM`. -/
theorem Environment.ComputesInTime.link_of_reachable
    {In Out AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {iI : WordInterface I}
    {M : ℕ → Finset (Fin n) → Machine I (execSpec n In Out AdvQ AdvR)}
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party adv tZ qZ)
    {itM : PPTParam n → ℕ}
    {stM qbM : PPTParam n → (WordInterface.exec party adv).Channel × List Bool → List Bool → ℕ}
    {ntM nsM gM : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate M iI (WordInterface.exec party adv)
      itM stM qbM ntM nsM gM)
    (hitM : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itM)
    (hstM : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.exec party adv).Channel x).length)
      (fun ⟨p, req, st⟩ => stM p req st))
    (hntM : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntM p w))
    (hgM : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gM p w))
    (C : Finset (Fin n)) (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (qM : EnvParam → ℕ)
    (hqM : ∀ e req st, qbM ⟨e.secParam, e.replyBound, C⟩ req st ≤ qM e)
    (hreach : ∀ (e : EnvParam) (State : Type)
      (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (M e.secParam C).init.eval.support →
      RepliesFitOn (M e.secParam C) iI (WordInterface.exec party adv) e.replyBound
        (cap e) oracle (Z e.secParam e.aux) s0 sO) :
    ∃ tOut : EnvParam → ℕ,
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tOut ∧
      ComputesOracleInTimeAndQueriesOn (Operation := iI.Channel) encEnvParam encBool
        tOut (fun e => qZ ⟨e.secParam, cap e, e.aux⟩ * qM e)
        (fun e => ProbOracleComp.lowerWith iI e.replyBound
          ((M e.secParam C).link (Z e.secParam e.aux))) := by
  have hppt : IsOraclePPTOn (Operation := iI.Channel) encEnvParam encBool
      (fun e : EnvParam => ProbOracleComp.lowerWith iI e.replyBound
        ((M e.secParam C).link (Z e.secParam e.aux))) :=
    (hZ.isPPT htZ).isOraclePPTOn_lowerWith_link_of_reachable
      ⟨cert.toPPTCertificate hitM hstM hntM hgM⟩ C cap hcap hreach
  obtain ⟨tOut, htOut, hcomp⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hppt
  refine ⟨tOut, htOut, hcomp, fun e => ?_⟩
  exact isQueryBounded_link M iI party adv cert.codec Z C e (cap e)
    (qZ ⟨e.secParam, cap e, e.aux⟩) (qM e) (hZ.isQueryBounded ⟨e.secParam, cap e, e.aux⟩)
    (fun req s => (cert.isQueryBounded ⟨e.secParam, e.replyBound, C⟩ req s).mono (hqM e req s))
    fun s0 hs0 State oracle s => hreach e State oracle s s0 hs0

/-- Concrete `(t, q)` environment preservation under `Machine.link` for a concretely
reply-bounded machine family. -/
theorem Environment.ComputesInTime.link
    {In Out AdvQ AdvR In' Out' Q' R' : Type}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {party' : WordPort (Fin n × In') (Option Out')} {adv' : WordPort Q' R'}
    {Z : Environment n In Out AdvQ AdvR}
    {M : ℕ → Finset (Fin n) →
      Machine (execSpec n In' Out' Q' R') (execSpec n In Out AdvQ AdvR)}
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party adv tZ qZ)
    {itM : PPTParam n → ℕ}
    {stM qbM : PPTParam n → (WordInterface.exec party adv).Channel × List Bool → List Bool → ℕ}
    {ntM nsM gM : PPTParam n → List Bool → ℕ}
    (cert : ConcreteStepCertificate M (WordInterface.exec party' adv')
      (WordInterface.exec party adv) itM stM qbM ntM nsM gM)
    (hitM : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itM)
    (hstM : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.exec party adv).Channel x).length)
      (fun ⟨p, req, st⟩ => stM p req st))
    (hntM : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntM p w))
    (hgM : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gM p w))
    {replyCap : PPTParam n → ℕ}
    (hcapPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) replyCap)
    (hcap : Machine.IsConcreteReplyBounded M (WordInterface.exec party' adv')
      (WordInterface.exec party adv) replyCap)
    (C : Finset (Fin n)) (qM : EnvParam → ℕ)
    (hqM : ∀ e req st, qbM ⟨e.secParam, e.replyBound, C⟩ req st ≤ qM e) :
    ∃ (cap : EnvParam → ℕ) (tOut : EnvParam → ℕ),
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tOut ∧
      Environment.ComputesInTime (fun κ z => (M κ C).link (Z κ z)) party' adv'
        tOut (fun e => qZ ⟨e.secParam, cap e, e.aux⟩ * qM e) := by
  obtain ⟨cap, hcompCap, hreach⟩ :=
    Computational.ReplyCap.of_global Z C (hcap.isReplyBounded hcapPoly)
  obtain ⟨tOut, htOut, hres⟩ :=
    hZ.link_of_reachable htZ cert hitM hstM hntM hgM C cap hcompCap qM hqM hreach
  exact ⟨cap, tOut, htOut, hres⟩

/-- Absorbing a concretely certified, reply-bounded adversary into a concretely certified
environment preserves `Environment.ComputesInTime` with explicit query bound. -/
theorem Environment.ComputesInTime.absorbAdversary
    {In Out NetQ NetR AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR}
    {A : Adversary n AdvQ AdvR NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)}
    {net : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party adv tZ qZ)
    {itA : PPTParam n → ℕ}
    {stA qbA : PPTParam n → (WordInterface.net adv).Channel × List Bool → List Bool → ℕ}
    {ntA nsA gA : PPTParam n → List Bool → ℕ}
    (certA : ConcreteStepCertificate A (WordInterface.net net) (WordInterface.net adv)
      itA stA qbA ntA nsA gA)
    (hitA : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itA)
    (hstA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.net adv).Channel x).length)
      (fun ⟨p, req, st⟩ => stA p req st))
    (hntA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntA p w))
    (hgA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gA p w))
    {replyCap : PPTParam n → ℕ}
    (hcapPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) replyCap)
    (hAR : Machine.IsConcreteReplyBounded A
      (WordInterface.net net) (WordInterface.net adv) replyCap)
    (C : Finset (Fin n)) (qA : EnvParam → ℕ)
    (hqA : ∀ e ch w st, qbA ⟨e.secParam, e.replyBound, C⟩ (ch, w) st ≤ qA e) :
    ∃ (cap : EnvParam → ℕ) (tOut : EnvParam → ℕ),
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tOut ∧
      Environment.ComputesInTime (absorbAdversary C A Z) party net
        tOut (fun e => qZ ⟨e.secParam, cap e, e.aux⟩ * max 1 (qA e)) := by
  obtain ⟨stL, hstL, ⟨certL⟩⟩ := certA.liftAdversary party hitA hstA hntA hgA
  obtain ⟨capL, hcapLPoly, hcapL⟩ :=
    (hAR.isReplyBounded hcapPoly).liftRight (iL := WordInterface.net party)
  refine hZ.link htZ certL hitA hstL hntA hgA hcapLPoly hcapL C (fun e => max 1 (qA e)) ?_
  rintro e ⟨⟨⟩ | ⟨⟩, w⟩ st
  · exact le_max_left _ _
  · exact (hqA e () w st).trans (le_max_right _ _)

private theorem polyBounded_tail_add {g : PPTParam n → List Bool → ℕ}
    (hg : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => g p w)) :
    Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => g p w + g p w.tail) :=
  hg.add (hg.comp (g := fun x : PPTParam n × List Bool => (x.1, x.2.tail))
    (PolyBounded.self.mono fun x => by
      simp only [length_encProd, encBits_apply, List.length_tail]; omega))

/-- Absorbing a concretely certified, reply-bounded hybrid protocol into a concretely certified
environment preserves `Environment.ComputesInTime` with explicit query bound. -/
theorem Environment.ComputesInTime.absorbHybrid
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party
      (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))) tZ qZ)
    {itρ : PPTParam n → ℕ}
    {stρ qbρ : PPTParam n → (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ}
    {ntρ nsρ gρ : PPTParam n → List Bool → ℕ}
    (certρ : ConcreteStepCertificate ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) itρ stρ qbρ ntρ nsρ gρ)
    (hitρ : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itρ)
    (hstρ : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.protocol party net).Channel x).length)
      (fun ⟨p, req, st⟩ => stρ p req st))
    (hntρ : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntρ p w))
    (hgρ : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gρ p w))
    {replyCap : PPTParam n → ℕ}
    (hcapPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) replyCap)
    (hρR : Machine.IsConcreteReplyBounded ρ (WordInterface.net subParty)
      (WordInterface.protocol party net) replyCap)
    (C : Finset (Fin n)) (qρ : EnvParam → ℕ)
    (hqρ : ∀ e ch w st, qbρ ⟨e.secParam, e.replyBound, C⟩ (ch, w) st ≤ qρ e) :
    ∃ (cap : EnvParam → ℕ) (tOut : EnvParam → ℕ),
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tOut ∧
      Environment.ComputesInTime (UC.absorbHybrid C ρ Z) subParty (WordPort.sum subParty nq)
        tOut (fun e => qZ ⟨e.secParam, cap e, e.aux⟩ * max 1 (qρ e)) := by
  obtain ⟨stW, hstW, ⟨certW⟩⟩ := certρ.hybridWrap (WordPort.sum subParty nq) hitρ hstρ hntρ hgρ
  let gW : PPTParam n → List Bool → ℕ := fun p w => gρ p w + gρ p w.tail
  have hgW := polyBounded_tail_add (g := gρ) hgρ
  let gR : PPTParam n → List Bool → ℕ := fun p w => gW p w + gW p w.tail
  have hgR := polyBounded_tail_add (g := gW) hgW
  obtain ⟨stR, hstR, ⟨certR⟩⟩ := certW.routeCorrupt hparty hitρ hstW hntρ hgW
  obtain ⟨capR, hcapRPoly, hcapR⟩ :=
    ((hρR.isReplyBounded hcapPoly).hybridWrap (nq := WordPort.sum subParty nq)).routeCorrupt
  have hcapR' : Machine.IsConcreteReplyBounded
      (fun κ C => UC.routeCorrupt C (UC.hybridWrap (ρ κ C)))
      (WordInterface.exec subParty (WordPort.sum subParty nq))
      (WordInterface.exec party
        (WordPort.sum party (WordPort.sum net (WordPort.sum subParty nq))))
      capR := hcapR
  refine hZ.link htZ (gM := gR) certR hitρ hstR hntρ
    hgR hcapRPoly hcapR' C (fun e => max 1 (qρ e)) ?_
  rintro e ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩ st
  · exact (hqρ e (.inl ()) w st).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact (hqρ e (.inl ()) w.tail st).trans (le_max_right _ _)
    · split_ifs
      · exact le_max_left _ _
      · exact (hqρ e (.inr ()) w.tail.tail st).trans (le_max_right _ _)

/-- Concrete execution `exec π A C Z` runs in halting fair-coin time (`ComputesInTime encBool`)
whenever `π`, `A`, and `Z` satisfy concrete step-and-reply certificates. -/
theorem exec_computesInTime
    {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {itπ : PPTParam n → ℕ}
    {stπ qbπ : PPTParam n → (WordInterface.protocol party net).Channel × List Bool → List Bool → ℕ}
    {ntπ nsπ gπ : PPTParam n → List Bool → ℕ}
    (certπ : ConcreteStepCertificate π WordInterface.empty (WordInterface.protocol party net)
      itπ stπ qbπ ntπ nsπ gπ)
    (hitπ : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itπ)
    (hstπ : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.protocol party net).Channel x).length)
      (fun ⟨p, req, st⟩ => stπ p req st))
    (hntπ : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntπ p w))
    (hgπ : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gπ p w))
    {capπ : PPTParam n → ℕ}
    (hcapπPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) capπ)
    (hπR : Machine.IsConcreteReplyBounded π WordInterface.empty
      (WordInterface.protocol party net) capπ)
    {itA : PPTParam n → ℕ}
    {stA qbA : PPTParam n → (WordInterface.net adv).Channel × List Bool → List Bool → ℕ}
    {ntA nsA gA : PPTParam n → List Bool → ℕ}
    (certA : ConcreteStepCertificate A (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv) itA stA qbA ntA nsA gA)
    (hitA : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itA)
    (hstA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.net adv).Channel x).length)
      (fun ⟨p, req, st⟩ => stA p req st))
    (hntA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntA p w))
    (hgA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gA p w))
    {capA : PPTParam n → ℕ}
    (hcapAPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) capA)
    (hAR : Machine.IsConcreteReplyBounded A (WordInterface.net (WordPort.sum party net))
      (WordInterface.net adv) capA)
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party adv tZ qZ)
    (C : Finset (Fin n)) :
    ∃ tExec : ℕ → ℕ → ℕ,
      Turing.MultiTapeTM.PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry tExec) ∧
      ComputesInTime encBool tExec (fun κ z => exec π A C Z κ z) := by
  have hppt := isPPT_exec hparty ⟨certπ.toPPTCertificate hitπ hstπ hntπ hgπ⟩
    (hπR.isReplyBounded hcapπPoly) ⟨certA.toPPTCertificate hitA hstA hntA hgA⟩
    (hAR.isReplyBounded hcapAPoly) (hZ.isPPT htZ) C
  exact isPPT_iff_exists_polyBounded_computesInTime.mp hppt

/-- Concrete `Game.WithinTime` specialization of `exec_computesInTime` on empty auxiliary
input. -/
theorem exec_withinTime
    {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {Z : Environment n In Out AdvQ AdvR}
    {tExec : ℕ → ℕ → ℕ} (C : Finset (Fin n))
    (ht : ComputesInTime encBool tExec (fun κ z => exec π A C Z κ z)) (κ : ℕ) :
    Game.WithinTime encBool κ (tExec κ 0) (fun κ z => exec π A C Z κ z) :=
  Game.withinTime_iff.mpr ⟨tExec, le_rfl, ht⟩

/-- Any concretely certified UC environment `Z` lowered at constant reply bound `replyCap`
satisfies `Game.WithinTimeAndQueries` at `κ` with exact query budget `qZ ⟨κ, replyCap, []⟩`. -/
theorem Environment.ComputesInTime.withinTimeAndQueries
    {In Out AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR}
    {party : WordPort (Fin n × In) (Option Out)} {adv : WordPort AdvQ AdvR}
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party adv tZ qZ) (replyCap : ℕ) (κ : ℕ) :
    ∃ T : ℕ → ℕ → ℕ,
      Turing.MultiTapeTM.PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      Game.WithinTimeAndQueries encBool κ (T κ 0, qZ ⟨κ, replyCap, []⟩)
        (fun sec aux => ProbOracleComp.lowerWith (WordInterface.exec party adv) replyCap
          (Z sec aux)) := by
  have hprep : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        ({ secParam := x.1, replyBound := replyCap, aux := x.2 } : EnvParam))
      (encProd encUnary encBits) encEnvParam := by
    have hc : ComputableInPolyTime (fun _ : ℕ × List Bool => replyCap)
        (encProd encUnary encBits) encUnary := ComputableInPolyTime.const replyCap
    fun_prop
  have hppt : IsOraclePPT encBool
      (fun sec aux => ProbOracleComp.lowerWith (WordInterface.exec party adv) replyCap
        (Z sec aux)) :=
    ((hZ.isPPT htZ).preprocess hprep).isOraclePPT
  obtain ⟨T, hT, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hppt
  refine ⟨T, hT, Game.withinOracleTime_iff.mpr ⟨T, le_rfl, hcomp⟩, ?_⟩
  exact hZ.isQueryBounded ⟨κ, replyCap, []⟩

/-- Concrete `(t, q)` environment preservation for the single-child tester `innerTester P C A Z`
under concrete adversary and parent step certificates and reachable reply cuts. -/
theorem Environment.ComputesInTime.innerTester_of_cuts
    {In Out N B J K XQ XR Q R : Type}
    {P : HybridProtocol n In Out N B J K}
    {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort N B}
    {sub : WordPort (Fin n × J) (Option K)} {subNet : WordPort XQ XR} {control : WordPort Q R}
    {A : ExecAdversary n In Out (N ⊕ RoutedNetQ n J XQ) (B ⊕ RoutedNetR K XR) Q R}
    {C : Finset (Fin n)} {Z : Environment n In Out Q R}
    (hidx : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {itP : PPTParam n → ℕ}
    {stP qbP : PPTParam n → (WordInterface.protocol party raw).Channel × List Bool → List Bool → ℕ}
    {ntP nsP gP : PPTParam n → List Bool → ℕ}
    (certP : ConcreteStepCertificate P (WordInterface.net sub)
      (WordInterface.protocol party raw) itP stP qbP ntP nsP gP)
    (hitP : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itP)
    (hstP : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.protocol party raw).Channel x).length)
      (fun ⟨p, req, st⟩ => stP p req st))
    (hntP : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntP p w))
    (hgP : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gP p w))
    {itA : PPTParam n → ℕ}
    {stA qbA : PPTParam n → (WordInterface.net control).Channel × List Bool → List Bool → ℕ}
    {ntA nsA gA : PPTParam n → List Bool → ℕ}
    (certA : ConcreteStepCertificate A
      (WordInterface.net (Computational.outerNetPort party raw sub subNet))
      (WordInterface.net control) itA stA qbA ntA nsA gA)
    (hitA : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) itA)
    (hstA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCWordCall n
      (WordInterface.net control).Channel x).length)
      (fun ⟨p, req, st⟩ => stA p req st))
    (hntA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => ntA p w))
    (hgA : Turing.MultiTapeTM.PolyBounded (fun x => (encUCParamBits n x).length)
      (fun ⟨p, w⟩ => gA p w))
    {tZ qZ : EnvParam → ℕ}
    (htZ : Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tZ)
    (hZ : Environment.ComputesInTime Z party control tZ qZ)
    (capA capP : EnvParam → ℕ)
    (hcapA : ComputableInPolyTime capA encEnvParam encUnary)
    (hcapP : ComputableInPolyTime capP encEnvParam encUnary)
    (qA qP : EnvParam → ℕ)
    (hqA : ∀ e ch w st, qbA ⟨e.secParam, e.replyBound, C⟩ (ch, w) st ≤ qA e)
    (hqP : ∀ e ch w st, qbP ⟨e.secParam, e.replyBound, C⟩ (ch, w) st ≤ qP e)
    (fitA : ∀ (e : EnvParam) (State : Type)
      (oracle : (WordInterface.exec party
        (Computational.outerNetPort party raw sub subNet)).Channel × List Bool →
        StateT State PMF (List Bool))
      (sO : State) (s0 : (liftAdversary (A e.secParam C)).State),
      s0 ∈ (liftAdversary (A e.secParam C)).init.eval.support →
      RepliesFitOn (liftAdversary (A e.secParam C))
        (WordInterface.exec party (Computational.outerNetPort party raw sub subNet))
        (WordInterface.exec party control) e.replyBound (capA e) oracle (Z e.secParam e.aux) s0
        sO)
    (fitP : ∀ (e : EnvParam) (State : Type)
      (oracle : (WordInterface.exec sub (WordPort.sum sub subNet)).Channel × List Bool →
        StateT State PMF (List Bool))
      (sO : State) (s0 : (routeCorrupt C (hybridWrap (P e.secParam C))).State),
      s0 ∈ (routeCorrupt C (hybridWrap (P e.secParam C))).init.eval.support →
      RepliesFitOn (routeCorrupt C (hybridWrap (P e.secParam C)))
        (WordInterface.exec sub (WordPort.sum sub subNet))
        (WordInterface.exec party (Computational.outerNetPort party raw sub subNet))
        e.replyBound (capP e) oracle (UC.absorbAdversary C A Z e.secParam e.aux) s0 sO) :
    ∃ tIn : EnvParam → ℕ,
      Turing.MultiTapeTM.PolyBounded (fun e : EnvParam => (encEnvParam e).length) tIn ∧
      Environment.ComputesInTime (Computational.innerTester P C A Z)
        sub (WordPort.sum sub subNet) tIn
        (fun e =>
          (qZ ⟨e.secParam, capA ⟨e.secParam, capP e, e.aux⟩, e.aux⟩ *
            max 1 (qA ⟨e.secParam, capP e, e.aux⟩)) *
          max 1 (qP e)) := by
  obtain ⟨stL, hstL, ⟨certL⟩⟩ := certA.liftAdversary party hitA hstA hntA hgA
  obtain ⟨tAZ, htAZ, hAZ⟩ := hZ.link_of_reachable htZ certL hitA hstL hntA hgA C capA hcapA
    (fun e => max 1 (qA e)) (fun e ⟨ch, w⟩ st => by
      rcases ch with ⟨⟩ | ⟨⟩
      · exact le_max_left _ _
      · exact (hqA e () w st).trans (le_max_right _ _)) fitA
  obtain ⟨stW, hstW, ⟨certW⟩⟩ := certP.hybridWrap (WordPort.sum sub subNet) hitP hstP hntP hgP
  let gW : PPTParam n → List Bool → ℕ := fun p w => gP p w + gP p w.tail
  have hgW := polyBounded_tail_add (g := gP) hgP
  let gR : PPTParam n → List Bool → ℕ := fun p w => gW p w + gW p w.tail
  have hgR := polyBounded_tail_add (g := gW) hgW
  obtain ⟨stR, hstR, ⟨certR⟩⟩ := certW.routeCorrupt hidx hitP hstW hntP hgW
  have hAZ' : Environment.ComputesInTime (UC.absorbAdversary C A Z) party
      (Computational.outerNetPort party raw sub subNet) tAZ
      (fun e => qZ ⟨e.secParam, capA e, e.aux⟩ * max 1 (qA e)) := hAZ
  refine hAZ'.link_of_reachable htAZ (gM := gR) certR hitP hstR
    hntP hgR C capP hcapP (fun e => max 1 (qP e)) (fun e ⟨ch, w⟩ st => by
      rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · exact (hqP e (.inl ()) w st).trans (le_max_right _ _)
      · refine max_le ((hqP e (.inl ()) w.tail st).trans (le_max_right _ _)) ?_
        split_ifs
        · exact le_max_left _ _
        · exact (hqP e (.inr ()) w.tail.tail st).trans (le_max_right _ _)) fitP

end EnvironmentAndExec

end Cslib.Crypto.Protocols.UC
