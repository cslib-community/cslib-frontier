/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.IdleElim
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.PolyTime
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Word-Port UC Emulation of `fHComWord` over Bit OT

Intermediate step toward #1212. It falls short of unrestricted
`Cslib.Crypto.Protocols.UC.Computational.Realizes` and of an explicit authenticated-channel
realization; see the model boundary below.

This module replaces the ideal dynamic-SID `Cslib.Crypto.Protocols.UC.fotFixedLen` subroutine of
`Cslib.Crypto.Protocols.UC.hComHybrid0Word` directly with the word-state bit-OT-to-string-OT
protocol `Cslib.Crypto.Protocols.UC.stringOTWordProtocol` (at width
`Cslib.Crypto.Protocols.UC.hComOTLen`) via `Cslib.Crypto.Protocols.UC.composeDynWord`, yielding
`Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol` over ideal 1-out-of-2 bit OT
`Cslib.Crypto.Protocols.UC.fot` on Booleans, and pairs it with the composed computable word-state
simulator `Cslib.Crypto.Protocols.UC.hComBitOTSimWord`. Both endpoints and the simulator are
certified uniform strict PPT when the capacity schedule is computable in polynomial time from unary
to unary.

Because honest parties in `Cslib.Crypto.Protocols.UC.hComHybrid0Word` only open string-OT sessions
with identifier strictly below `4 * κ`, every session with identifier at least `4 * κ` receives only
network-port queries. Under a corrupted verifier (`0 ∉ C` and `1 ∈ C`), any such idle session
behaves identically and deterministically in both `Cslib.Crypto.Protocols.UC.stringOTWordProtocol`
and the simulated ideal `Cslib.Crypto.Protocols.UC.fotFixedLen` session. Separating those idle
sessions before applying the finite hybrid bound limits the string-OT simulation loss to `4 * κ`
sessions of error `2⁻¹ ^ (κ + 1)`, i.e. `2 * κ * 2⁻¹ ^ κ`, with no query bound on the environment.
Under the remaining three static corruption sets (`0 ∈ C` or `1 ∉ C`), the string-OT step has exact
zero error, leaving only the outer commitment loss `(κ + 1) * 2⁻¹ ^ κ` (and exact zero error when
both parties have the same corruption status).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model with no computational hardness assumption. No equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

* **Adversaries.** `Cslib.Crypto.Protocols.UC.hComBitOTSource` restricts general adversaries to
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` (#5293). Off-trace states of
  `Cslib.Crypto.Protocols.UC.hComSim0Word` (and hence of
  `Cslib.Crypto.Protocols.UC.hComBitOTSimWord`) hold un-normalized cached messages and are not
  globally `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded`, so
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded` alone does not suffice with the current
  composition certificates. Strict-PPT environments are not restricted further, and
  `Cslib.Crypto.Protocols.UC.hComBitOTWordDummyWitness` pairs
  `Cslib.Crypto.Protocols.UC.dummyAdversary` directly with
  `Cslib.Crypto.Protocols.UC.hComBitOTSimWord`.
* **Uncapped target and reply lengths.** The ideal-world profile reuses
  `Cslib.Crypto.Protocols.UC.hComTarget`, which has no execution reply-cap bound (#10521). Moreover,
  when verifier 1 is honest, polling a linear opening echoes the queried index list verbatim, so
  `Cslib.Crypto.Protocols.UC.hComHybrid0Word` does not admit a query-independent reply cap. Because
  the statistical bound is unconditional, `Cslib.Crypto.Protocols.UC.hComBitOTRuntimeSource` uses
  reply-cap floor 0 and requires no separate call-budget or reply-cap hypotheses.
* **Inline authenticated channels.** Both the outer commitment network port
  `Cslib.Crypto.Protocols.UC.HCom.HComNetQ` and each inner string-OT network port
  `Cslib.Crypto.Protocols.UC.StringOTNetQ` model authenticated communication between honest parties
  inline rather than factoring over an explicit authenticated-channel functionality.
* **Hybrid functionality and auxiliary input.** The remaining ideal subroutine is nested dynamic-SID
  `Cslib.Crypto.Protocols.UC.fot` on Booleans (outer `ℕ`-indexed string-OT sessions, each holding
  inner `ℕ`-indexed bit-OT sessions in finite association lists).
  `Cslib.Crypto.Protocols.UC.Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice, while the pointwise statistical bounds hold for every
  capacity schedule, every (possibly unbounded) adversary and environment, and every auxiliary input
  bit string.
* **Capacity.** The strict-PPT and computational emulation theorems assume the capacity schedule is
  computable in polynomial time from `Turing.MultiTapeTM.encUnary` to
  `Turing.MultiTapeTM.encUnary`, matching the string width `cap κ + κ`. Both
  `Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol` (certified here) and
  `Cslib.Crypto.Protocols.UC.fHComWord` (via `Cslib.Crypto.Protocols.UC.fHComWord_isPPT`) are
  uniform strict PPT; the abstract `Cslib.Crypto.Protocols.UC.fHCom` has function-valued state and
  is reached by execution equivalence.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComBitOTCompNetQ`, `Cslib.Crypto.Protocols.UC.HComBitOTCompNetR`:
  composed network query and reply types over `Cslib.Crypto.Protocols.UC.StringOTCompNetQ` and
  `Cslib.Crypto.Protocols.UC.StringOTCompNetR`.
* `Cslib.Crypto.Protocols.UC.hComBitOTRealNetPort`,
  `Cslib.Crypto.Protocols.UC.hComBitOTRoutedNetPort`: unrouted and statically routed binary word
  ports for the composed protocol.
* `Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol`: word-state homomorphic commitment protocol
  composed directly over `Cslib.Crypto.Protocols.UC.stringOTWordProtocol`.
* `Cslib.Crypto.Protocols.UC.hComBitOTSimWord`: computable word-state straight-line composed
  simulator.
* `Cslib.Crypto.Protocols.UC.hComBitOTSource`,
  `Cslib.Crypto.Protocols.UC.hComBitOTRuntimeSource`: asymptotic and runtime-indexed real-world
  computational UC profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.hComBitOTSource_eligible_dummy`: eligibility of
  `Cslib.Crypto.Protocols.UC.dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.hComBitOTSimWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComBitOTSimWord`: uniform strict-PPT certificates for
  the composed protocol, the composed simulator, and its composition with any
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` adversary.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComBitOTWord_dummy_eq`: exact zero-error simulation when
  `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`.
* `Cslib.Crypto.Protocols.UC.advantage_hComBitOTWord_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hComBitOTWord_compSim_le`: unconditional pointwise
  distinguishing advantage bound `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` across all static corruption sets.
* `Cslib.Crypto.Protocols.UC.hComBitOTWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_concreteEmulates`: runtime-indexed concrete UC emulation
  of `Cslib.Crypto.Protocols.UC.fHComWord` with the identity budget map.
* `Cslib.Crypto.Protocols.UC.hComBitOTWordDummyWitness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWordWitness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_emulatesOn_fHComWord_admissible`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_emulatesOn_admissible`: asymptotic uniform strict-PPT UC
  emulation witnesses and `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` for
  `Cslib.Crypto.Protocols.UC.fHComWord` and `Cslib.Crypto.Protocols.UC.fHCom`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: unconditional reduction from
  bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC realization and composition in the hybrid model, adapted here to this library's
  static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `Cslib.Crypto.Protocols.UC.fHCom`.
* [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional equivalence of oblivious transfer flavours.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc)
open HCom HComWordInternal StringOTSimWord.Internal
open scoped NNReal

/-! ### 1. Ports, composed protocol, simulator, and profiles -/

/-- Composed network query type of `hComBitOTWordProtocol`, combining `HCom.HComNetQ` with
`ℕ`-indexed routed `stringOTWordProtocol` network queries. -/
abbrev HComBitOTCompNetQ : Type :=
  DynNetQ ℕ HCom.HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)

/-- Composed network reply type of `hComBitOTWordProtocol`, combining `HCom.HComNetR` with routed
`stringOTWordProtocol` network replies. -/
abbrev HComBitOTCompNetR : Type :=
  HCom.HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR

/-- Certified binary word port for the unrouted composed network interface of
`hComBitOTWordProtocol`. -/
noncomputable abbrev hComBitOTRealNetPort : WordPort HComBitOTCompNetQ HComBitOTCompNetR :=
  WordPort.dynNet Decoder.nat hComNetPort stringOTRoutedNetPort

/-- Certified statically routed real-world network word port for `hComBitOTWordProtocol` and
`hComBitOTSimWord`, definitionally equal to `WordPort.sum hcomPartyPort hComBitOTRealNetPort`. -/
noncomputable abbrev hComBitOTRoutedNetPort :
    WordPort (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
      (RoutedNetR HComOutput HComBitOTCompNetR) :=
  dynOuterNetPort Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort stringOTRealNetPort

/-- Word-state linear-homomorphic commitment protocol for committer `0` realized directly over
nested dynamic-SID `fot Bool` sessions by composing `hComHybrid0Word cap` with
`stringOTWordProtocol (hComOTLen cap)` via `composeDynWord`. -/
abbrev hComBitOTWordProtocol (cap : ℕ → ℕ) :=
  composeDynWord (hComHybrid0Word cap) (stringOTWordProtocol (hComOTLen cap))

/-- Computable word-state straight-line dummy-adversary simulator for `hComBitOTWordProtocol cap`
against `(fHComWord 0 cap).toProtocol`, composing `hComSim0Word cap` with
`dynHybridSimWord (stringOTSimWord (hComOTLen cap))`. -/
@[expose] def hComBitOTSimWord (cap : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR)
      (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput)) :=
  compSim (hComSim0Word cap) (dynHybridSimWord (stringOTSimWord (hComOTLen cap)))

/-- Library construction (no cited definition): real-world computational UC profile for
`hComBitOTWordProtocol cap` over control port `control` (#1212). It uses `hComBitOTRoutedNetPort`,
requires `SteadyAdversaryAdmissible` of adversaries (#5293), and places no condition on
environments beyond strict PPT. -/
@[expose] noncomputable def hComBitOTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R where
  network := hComBitOTRoutedNetPort
  adversary A := SteadyAdversaryAdmissible hComBitOTRoutedNetPort control A
  tester _ _ _ := True

/-- `hComBitOTSource control` indexed by `Computational.RuntimeBudget` with reply-cap floor `0`
(#11047, #1212). -/
@[expose] noncomputable def hComBitOTRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hComBitOTSource control)
    (fun _ => 0)

/-- `dummyAdversary` satisfies `hComBitOTSource` eligibility over `hComBitOTRoutedNetPort`. -/
theorem hComBitOTSource_eligible_dummy :
    (hComBitOTSource hComBitOTRoutedNetPort).Eligible hComBitOTRoutedNetPort
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
        (RoutedNetR HComOutput HComBitOTCompNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hComBitOTRoutedNetPort,
    steadyAdversaryAdmissible_dummy 2 hComBitOTRoutedNetPort⟩

/-! ### 2. Uniform strict-PPT certificate for `hComBitOTWordProtocol` -/

section ProtocolPPT

private theorem computable_hComOTLen {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (hComOTLen cap) encUnary encUnary := by
  realize_ppt [hComOTLen]

private theorem isCostBounded_sample_bind_of_support {Query : Type} {spec : Query → Type}
    {α β : Type} {cost : Query → ℕ} {s : ProbComp α} {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a ∈ s.eval.support,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (ProbOracleComp.sample s >>= next) n := by
  induction s using OracleComp.induction with
  | pure a =>
    simpa only [ProbOracleComp.sample_pure, pure_bind] using
      hnext a (by simp [ProbComp.eval_pure])
  | query_bind q k ih =>
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (ProbOracleComp.sample (ProbComp.unifFin q >>= k) >>= next) n
    rw [ProbOracleComp.sample_bind, bind_assoc]
    refine (ProbOracleComp.isCostBounded_sample cost (ProbComp.unifFin q)).bind_zero_left fun r =>
      ih r fun a ha => hnext a ?_
    change a ∈ (ProbComp.unifFin q >>= k).eval.support
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨r, by simp [ProbComp.eval_unifFin], ha⟩

private noncomputable abbrev strOTReqCost :
    ℕ ⊕ DynSessionCall ℕ 2 (OTInput (List Bool)) → ℕ :=
  (WordInterface.net (WordPort.dynParty Decoder.nat fotFixedLenPartyPort)).requestCost

private theorem length_fotFixedLenPartyPort_send_le {L : ℕ} {m₀ m₁ : List Bool}
    (h₀ : m₀.length ≤ L) (h₁ : m₁.length ≤ L) :
    (fotFixedLenPartyPort.query (0, .send ⟨m₀, m₁⟩)).length ≤ 3 * L + 8 := by
  have hm : (encOTBitsMsgs ⟨m₀, m₁⟩).length ≤ 3 * L + 1 := by
    rw [length_encOTBitsMsgs]
    dsimp only
    omega
  have hi : (encOTBitsInput (.send ⟨m₀, m₁⟩)).length ≤ 3 * L + 2 := by
    rw [encOTBitsInput, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    dsimp only [otInputEquiv, Equiv.coe_fn_mk]
    enc_len
  change (encProd (encFinEnum (Fin 2)) encOTBitsInput (0, .send ⟨m₀, m₁⟩)).length ≤ _
  enc_len [encFinEnum_fin_apply]

private theorem strOTReqCost_step {α β : Type} {N L k : ℕ} (hk : k < N)
    {prev : ProbOracleComp StringOTDynSpec α}
    (hprev : OracleComp.IsCostBounded strOTReqCost prev (k * (2 * N + 3 * L + 10)))
    (i : Fin 2) (x : OTInput (List Bool))
    (hx : (fotFixedLenPartyPort.query (i, x)).length ≤ 3 * L + 8)
    (f : α → Option (OTOutput (List Bool)) → β) :
    OracleComp.IsCostBounded strOTReqCost (prev >>= fun a =>
        ProbOracleComp.query (spec := StringOTDynSpec) ⟨k, i, x⟩ >>= fun r => pure (f a r))
      ((k + 1) * (2 * N + 3 * L + 10)) := by
  have hnat : (encNat k).length ≤ N :=
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans hk.le
  have hcall : strOTReqCost (.inr ⟨k, i, x⟩) ≤ 2 * N + 3 * L + 10 := by
    change (encProd encNat fotFixedLenPartyPort.query (k, (i, x))).length + 1 ≤ _
    enc_len
  exact (hprev.bind fun a => ((OracleComp.IsCostBounded.query (cost := strOTReqCost)
    (.inr ⟨k, i, x⟩)).bind_pure (f := f a)).mono hcall).mono (Nat.succ_mul k _).ge

private theorem isCostBounded_sendStringOTLoop (N L : ℕ) (r : List Bool) (m0s : List (List Bool))
    (hm : ∀ m ∈ m0s, m.length = L) :
    ∀ k, k ≤ N → OracleComp.IsCostBounded strOTReqCost (sendStringOTLoop L r m0s k)
      (k * (2 * N + 3 * L + 10))
  | 0, _ => .pure _ _
  | k + 1, hk => by
    have hm0 : (m0s.getD k []).length ≤ L := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : m0s[k]? with
      | none => simp
      | some m => simp [hm m (List.mem_of_getElem? hget)]
    have hm1 : (listXor L [m0s.getD k [], r]).length ≤ L := (length_listXor L _).le
    exact strOTReqCost_step (Nat.lt_of_succ_le hk)
      (isCostBounded_sendStringOTLoop N L r m0s hm k (Nat.le_of_succ_le hk))
      0 (.send ⟨m0s.getD k [], listXor L [m0s.getD k [], r]⟩)
      (length_fotFixedLenPartyPort_send_le hm0 hm1) (fun _ _ => ())

private theorem isCostBounded_chooseStringOTLoop (N L : ℕ) (delta : List Bool) :
    ∀ k, k ≤ N → OracleComp.IsCostBounded strOTReqCost (chooseStringOTLoop delta k)
      (k * (2 * N + 3 * L + 10))
  | 0, _ => .pure _ _
  | k + 1, hk => by
    have hq : (fotFixedLenPartyPort.query (1, .choose (delta.getD k false))).length ≤ 8 := by
      cases delta.getD k false <;> decide
    exact strOTReqCost_step (Nat.lt_of_succ_le hk)
      (isCostBounded_chooseStringOTLoop N L delta k (Nat.le_of_succ_le hk))
      1 (.choose (delta.getD k false)) (by omega) (fun _ _ => ())

private theorem isCostBounded_pollStringOTLoop (N L : ℕ) :
    ∀ k, k ≤ N → OracleComp.IsCostBounded strOTReqCost (pollStringOTLoop k)
      (k * (2 * N + 3 * L + 10))
  | 0, _ => .pure _ _
  | k + 1, hk => by
    have hq : (fotFixedLenPartyPort.query (1, .query)).length ≤ 8 := by decide
    let stepFn (acc : StringOTPollResult) (o : Option (OTOutput (List Bool))) :
        StringOTPollResult :=
      match acc, o with
      | .aborted, _ => .aborted
      | _, some .aborted => .aborted
      | .ready qs, some (.delivered q) => .ready (qs ++ [q])
      | _, _ => .pending
    have heq : pollStringOTLoop (k + 1) = pollStringOTLoop k >>= fun acc =>
        ProbOracleComp.query (spec := StringOTDynSpec) ⟨k, 1, .query⟩ >>= fun o =>
          pure (stepFn acc o) := by
      dsimp only [pollStringOTLoop]
      exact bind_congr fun acc => bind_congr fun o => by
        cases acc <;> rcases o with _ | (_ | _) <;> rfl
    rw [heq]
    exact strOTReqCost_step (Nat.lt_of_succ_le hk)
      (isCostBounded_pollStringOTLoop N L k (Nat.le_of_succ_le hk))
      1 .query (by omega) stepFn

private theorem isCostBounded_hComHybrid0Word (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComInput) ⊕ HComNetQ) (s : HComHybridWordState) :
    OracleComp.IsCostBounded strOTReqCost (((hComHybrid0Word cap κ C).handle q).run s)
      (hComOTCount κ * (2 * hComOTCount κ + 3 * hComOTLen cap κ + 10)) := by
  set N := hComOTCount κ
  set L := hComOTLen cap κ
  rcases q with ⟨i, x⟩ | nq
  · exact .pure _ _
  · cases nq with
    | startCommitterSetup =>
      dsimp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netStartCommitterSetup]
      split_ifs
      · exact .pure _ _
      · refine ProbOracleComp.isCostBounded_sample_bind fun r =>
          isCostBounded_sample_bind_of_support fun m0s hm0s => ?_
        have hmem := (ProbComp.mem_support_replicate_iff N (uniformBits (cap κ + κ)) m0s).mp hm0s
        have hlen : ∀ m ∈ m0s, m.length = L := fun m hm => by
          have hu := hmem.2 m hm
          rw [eval_uniformBits] at hu
          exact length_of_mem_support_uniformList hu
        exact (isCostBounded_sendStringOTLoop N L r m0s hlen N le_rfl).bind_pure
    | startVerifierSetup =>
      dsimp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netStartVerifierSetup]
      split_ifs
      · exact .pure _ _
      · exact ProbOracleComp.isCostBounded_sample_bind fun delta =>
          (isCostBounded_chooseStringOTLoop N L delta N le_rfl).bind_pure
    | sendSetupChallenge =>
      dsimp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netSendSetupChallenge]
      cases s.receiver.chal with
      | some _ => split_ifs <;> exact .pure _ _
      | none =>
        dsimp only
        split_ifs
        · exact .pure _ _
        · exact .pure _ _
        · refine (isCostBounded_pollStringOTLoop N L N le_rfl).bind_zero_right fun res => ?_
          cases res with
          | ready _ => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
          | aborted | pending => exact .pure _ 0
    | sendSetupResponse _ | verifySetup _ | sendCommit _ | recvCommit _ _
    | sendOpen _ | recvOpen _ _ _ => exact .pure _ _

/-- `hComBitOTWordProtocol cap` is uniform strict PPT over
`(hcomPartyPort, hComBitOTRealNetPort)` whenever `cap` is computable in polynomial time from unary
`κ` to unary `cap κ`. -/
theorem hComBitOTWordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComBitOTWordProtocol cap).IsPPT hcomPartyPort hComBitOTRealNetPort := by
  have hlen := computable_hComOTLen hcap
  let budget (p : PPTParam 2) (_ : List Bool) : ℕ :=
    hComOTCount p.secParam *
      (2 * hComOTCount p.secParam + 3 * hComOTLen cap p.secParam + 10)
  have hB : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt [budget, hComOTCount, hComOTLen]
  exact composeDynWord_isPPT_of_replyBounded Decoder.nat
    (WordPort.computable_partyIndex fotBitsIn)
    (hComHybrid0Word_isPPT hcap) (stringOTWordProtocol_isPPT hlen)
    (stringOTWordProtocol_isReplyBounded hlen.polynomiallyBounded)
    budget hB.polyBounded fun p req s =>
      isCostBounded_hComHybrid0Word cap p.secParam p.corrupted
        ((WordInterface.protocol hcomPartyPort hComNetPort).decodeQuery req.1 req.2) s

end ProtocolPPT

/-! ### 3. Uniform strict-PPT certificates for `hComBitOTSimWord` -/

section SimPPT

private abbrev hComSimRate (cap : ℕ → ℕ) (p : PPTParam 2) : ℕ :=
  368 * (p.secParam + 1) * (cap p.secParam + p.secParam + 1) + 128

private noncomputable def mkHComSimCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    PPTCertificate (hComSim0Word cap)
      (WordInterface.net hComIdealNetPort) (WordInterface.net hComRealNetPort) :=
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    16 * (hComRealNetPort.query (hComRealNetPort.queryDecoder.decode w)).length + hComSimRate cap p
  have hg : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => g x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hComRealNetPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [g, hComSimRate]
  { codec := fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encHComSimWordState {})).isPPTOn.congr fun _ => by
        simp only [hComSim0Word, map_pure]
        rfl
    handle := isOraclePPTOn_hComSim0Word_wordHandle hcap
    normalize := WordCodec.computable_normalize_ofDecoder hComSimWordStateDecoder
    growth := g
    growth_poly := hg.polyBounded
    preserve := fun p req s _ hr => by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨⟨r, s'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      have hle := (length_hComSim0Word_handle_le cap p.secParam p.replyBound p.corrupted
        (hComRealNetPort.queryDecoder.decode req.2) s hy).2
      change (encHComSimWordState s').length ≤ (encHComSimWordState s).length + g p req.2
      dsimp only [g, hComSimRate]
      simp only [Nat.add_assoc] at hle ⊢
      exact hle }

private noncomputable def mkStringOTSimCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    PPTCertificate (stringOTSimWord len)
      (WordInterface.net (WordPort.sum fotFixedLenPartyPort fotBoolBackPort))
      (WordInterface.net (WordPort.sum fotFixedLenPartyPort stringOTRealNetPort)) :=
  let g (p : PPTParam 2) (w : List Bool) : ℕ :=
    simStepGrowth len p.secParam
      (stringOTRoutedNetPort.query (stringOTRoutedNetPort.queryDecoder.decode w)).length
  have hg : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => g x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := stringOTRoutedNetPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [g, simStepGrowth, stringOTCount, stringOTHashInput]
  { codec := fun _ _ => WordCodec.ofDecoder stringOTSimWordStateDecoder
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encStringOTSimWordState {})).isPPTOn.congr fun _ => by
        simp only [stringOTSimWord, map_pure]
        rfl
    handle := isOraclePPTOn_stringOTSimWord_wordHandle hlen
    normalize := WordCodec.computable_normalize_ofDecoder stringOTSimWordStateDecoder
    growth := g
    growth_poly := hg.polyBounded
    preserve := fun p req s _ hr => by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (bounds_simHandleWord len p.secParam p.corrupted _ s y
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2 }

private theorem support_liftDynSubNet_subset {α : Type} (sid : ℕ)
    (prog : ProbOracleComp StringOT.IdealNetSpec α) :
    OracleComp.support (liftDynSubNet (In := HComInput) (Out := HComOutput)
      (NetQ := HComNetQ) (NetR := HComNetR) sid prog) ⊆ OracleComp.support prog := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro x hx
    simpa [liftDynSubNet] using hx
  | query_bind q k ih =>
    intro x hx
    change x ∈ OracleComp.support (liftDynSubNet sid (OracleComp.query q >>= k)) at hx
    dsimp only [liftDynSubNet] at hx
    rw [OracleComp.interpret_bind] at hx
    supp_cases hx with ⟨r, _, hkx⟩
    change x ∈ OracleComp.support (OracleComp.query q >>= k)
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨r, by simp, ih r hkx⟩

private theorem length_dynOuter_sub_query {NQ NR : Type} (subNet : WordPort NQ NR)
    (sid : ℕ) (sq : RoutedNetQ 2 (OTInput (List Bool)) NQ) :
    ((dynOuterNetPort Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort subNet).query
      (.inr (.sub sid sq))).length =
      2 * (encNat sid).length + ((WordPort.sum fotFixedLenPartyPort subNet).query sq).length + 3 :=
  by
    change (encSum hcomPartyPort.query
      (encSum hComNetPort.query (encProd encNat (WordPort.sum fotFixedLenPartyPort subNet).query))
      (.inr (.inr (sid, sq)))).length = _
    enc_len

private noncomputable abbrev dynSimGrowth (len : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  let ql := (hComBitOTRoutedNetPort.query (hComBitOTRoutedNetPort.queryDecoder.decode w)).length
  2 * ql + 2 * (encStringOTSimWordState {}).length + 2 * simStepGrowth len p.secParam ql + 3

private theorem mem_support_dynStringOTSim_sub (len : ℕ → ℕ) (p : PPTParam 2)
    (sid : ℕ) (sq : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (tbl : List (ℕ × StringOTSimWordState))
    {r : RoutedNetR HComOutput HComBitOTCompNetR} {tbl' : List (ℕ × StringOTSimWordState)}
    (hy : (r, tbl') ∈ OracleComp.support
      (((dynHybridSimWord (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ)
        (NetR := HComNetR) (stringOTSimWord len) p.secParam p.corrupted).handle
        (.inr (.sub sid sq))).run tbl)) :
    ∃ sr st', r = .inr (.inr sr) ∧ tbl' = upsertAssoc sid st' tbl ∧
      (sr, st') ∈ OracleComp.support
        (simHandleWord len p.secParam p.corrupted sq ((tbl.lookup sid).getD {})) := by
  have hsub : (r, tbl') ∈ OracleComp.support (liftDynSubNet (In := HComInput) (Out := HComOutput)
      (NetQ := HComNetQ) (NetR := HComNetR) sid
      ((fun x => (Sum.inr (Sum.inr x.1), upsertAssoc sid x.2 tbl)) <$>
        simHandleWord len p.secParam p.corrupted sq ((tbl.lookup sid).getD {}))) := by
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, stringOTSimWord, StateT.run] at hy
    cases hlk : tbl.lookup sid <;> rw [hlk] at hy <;> exact hy
  obtain ⟨⟨sr, st'⟩, hz, heq⟩ :=
    OracleComp.mem_supportWith_map_iff.mp (support_liftDynSubNet_subset sid _ hsub)
  exact ⟨sr, st', (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm, hz⟩

private theorem preserve_dynStringOTSim (len : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComInput HComBitOTCompNetQ) (tbl : List (ℕ × StringOTSimWordState))
    {r : RoutedNetR HComOutput HComBitOTCompNetR} {tbl' : List (ℕ × StringOTSimWordState)}
    (hy : (r, tbl') ∈ OracleComp.support
      (((dynHybridSimWord (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ)
        (NetR := HComNetR) (stringOTSimWord len) p.secParam p.corrupted).handle q).run tbl)) :
    let ql := (hComBitOTRoutedNetPort.query q).length
    (encList (encProd encNat encStringOTSimWordState) tbl').length ≤
      (encList (encProd encNat encStringOTSimWordState) tbl).length +
        (2 * ql + 2 * (encStringOTSimWordState {}).length +
          2 * simStepGrowth len p.secParam ql + 3) := by
  intro ql
  have hpass (q' : RoutedNetQ 2 HComInput HComCompNetQ)
      (hp : (r, tbl') ∈ OracleComp.support ((StateT.lift (outerReply
        (OuterR₁ := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) <$>
        ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 HComInput HComCompNetQ)
          (RoutedNetR HComOutput HComCompNetR)) q')).run tbl)) :
      (encList (encProd encNat encStringOTSimWordState) tbl').length ≤
        (encList (encProd encNat encStringOTSimWordState) tbl).length +
          (2 * ql + 2 * (encStringOTSimWordState {}).length +
            2 * simStepGrowth len p.secParam ql + 3) := by
    rw [StateT.run_lift] at hp
    obtain ⟨_, _, heq⟩ := OracleComp.mem_supportWith_bind_iff.mp hp
    rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at heq
    rw [(Prod.mk.inj heq).2]
    exact Nat.le_add_right _ _
  rcases q with pq | (nq | ⟨sid, sq⟩)
  · exact hpass (.inl pq) hy
  · exact hpass (.inr (.outer nq)) hy
  · have hql : ql = 2 * (encNat sid).length + (stringOTRoutedNetPort.query sq).length + 3 :=
      length_dynOuter_sub_query stringOTRealNetPort sid sq
    obtain ⟨_, st', _, rfl, hz⟩ := mem_support_dynStringOTSim_sub len p sid sq tbl hy
    have hstep := (bounds_simHandleWord len p.secParam p.corrupted sq _ _ hz).2
    dsimp only [simStateLen, simStepGrowth] at hstep ⊢
    cases hlk : tbl.lookup sid with
    | some st =>
      rw [hlk, Option.getD_some] at hstep
      have hbal := length_encList_upsertAssoc_of_some
        (encProd encNat encStringOTSimWordState) st' hlk
      enc_len at hbal ⊢
    | none =>
      rw [hlk, Option.getD_none] at hstep
      have hadd := length_encList_upsertAssoc_of_none
        (encProd encNat encStringOTSimWordState) st' hlk
      enc_len at hadd ⊢

private noncomputable def mkDynStringOTSimCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    PPTCertificate
      (dynHybridSimWord (SID := ℕ) (In := HComInput) (Out := HComOutput)
        (NetQ := HComNetQ) (NetR := HComNetR) (stringOTSimWord len))
      (WordInterface.net hComRealNetPort) (WordInterface.net hComBitOTRoutedNetPort) :=
  let base := (mkStringOTSimCert hlen).dynHybridSimWord Decoder.nat hcomPartyPort hComNetPort
  have hg : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => dynSimGrowth len x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hComBitOTRoutedNetPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [dynSimGrowth, simStepGrowth, stringOTCount, stringOTHashInput]
  { base with
    growth := dynSimGrowth len
    growth_poly := hg.polyBounded
    preserve := fun p req tbl _ hr => by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨⟨r, tbl'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      have hy' := ProbOracleComp.support_lowerWith_subset _ _ _ hy
      dsimp only [base]
      rw [PPTCertificate.dynHybridSimWord_codec]
      exact preserve_dynStringOTSim len p
        (hComBitOTRoutedNetPort.queryDecoder.decode req.2) tbl hy' }

private theorem isCostBounded_liftDynSubNet {α : Type} (sid : ℕ)
    {prog : ProbOracleComp StringOT.IdealNetSpec α} {B : ℕ}
    (h : OracleComp.IsCostBounded (WordInterface.net fotFixedLenIdealNetPort).requestCost prog B) :
    OracleComp.IsCostBounded (WordInterface.net hComRealNetPort).requestCost
      (liftDynSubNet (In := HComInput) (Out := HComOutput)
        (NetQ := HComNetQ) (NetR := HComNetR) sid prog)
      ((2 * (encNat sid).length + 4) * B) := by
  rw [Nat.mul_comm]
  refine (h.mul_of_le (cost' := fun q =>
      (WordInterface.net fotFixedLenIdealNetPort).requestCost q * (2 * (encNat sid).length + 4))
      fun _ => le_rfl).interpret fun q => ?_
  rcases q with m | iq
  · simpa using OracleComp.IsCostBounded.query
      (cost := (WordInterface.net hComRealNetPort).requestCost) (.inl m)
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.net hComRealNetPort).requestCost)
      (Sum.inr (.inr (.sub sid iq)))).mono ?_)
    have hsub := length_dynOuter_sub_query fotBoolBackPort sid iq
    change ((dynOuterNetPort Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort
      fotBoolBackPort).query (.inr (.sub sid iq))).length + 1 ≤
      (((fotFixedLenPartyPort.sum fotBoolBackPort).query iq).length + 1) *
        (2 * (encNat sid).length + 4)
    rw [hsub]
    nlinarith

private noncomputable abbrev dynSimBudget (len : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  ((hComBitOTRoutedNetPort.query (hComBitOTRoutedNetPort.queryDecoder.decode w)).length + 1) *
    (3 * len p.secParam + 32)

private theorem isCostBounded_dynStringOTSim (len : ℕ → ℕ) (p : PPTParam 2) (w : List Bool)
    (tbl : List (ℕ × StringOTSimWordState)) :
    OracleComp.IsCostBounded (WordInterface.net hComRealNetPort).requestCost
      (((dynHybridSimWord (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ)
        (NetR := HComNetR) (stringOTSimWord len) p.secParam p.corrupted).handle
        (hComBitOTRoutedNetPort.queryDecoder.decode w)).run tbl)
      (dynSimBudget len p w) := by
  dsimp only [dynSimBudget]
  generalize hComBitOTRoutedNetPort.queryDecoder.decode w = q
  have hfwd (q' : RoutedNetQ 2 HComInput HComCompNetQ)
      (hlen : (hComRealNetPort.query q').length = (hComBitOTRoutedNetPort.query q).length) :
      OracleComp.IsCostBounded (WordInterface.net hComRealNetPort).requestCost
        ((StateT.lift (outerReply
          (OuterR₁ := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) <$>
          ProbOracleComp.query (spec := netSpec
            (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
            q')).run tbl)
        (((hComBitOTRoutedNetPort.query q).length + 1) * (3 * len p.secParam + 32)) := by
    dsimp only [StateT.run_lift]
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query
        (cost := (WordInterface.net hComRealNetPort).requestCost) (.inr q'))).bind_pure).mono ?_
    change (hComRealNetPort.query q').length + 1 ≤ _
    rw [hlen]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rcases q with pq | (nq | ⟨sid, sq⟩)
  · exact hfwd (.inl pq) rfl
  · exact hfwd (.inr (.outer nq)) rfl
  · have hql := length_dynOuter_sub_query stringOTRealNetPort sid sq
    have hrun (st : StringOTSimWordState) :=
      (isCostBounded_liftDynSubNet sid ((OracleComp.isCostBounded_map_iff
        (fun x => ((Sum.inr (Sum.inr x.1) : RoutedNetR HComOutput HComBitOTCompNetR),
          upsertAssoc sid x.2 tbl)) _ _).mpr
        (isCostBounded_simHandleWord len p.secParam p.corrupted sq st))).mono
        (Nat.mul_le_mul_right (3 * len p.secParam + 32)
          (show 2 * (encNat sid).length + 4 ≤
            (hComBitOTRoutedNetPort.query (.inr (.sub sid sq))).length + 1 by
              change _ ≤ ((dynOuterNetPort Decoder.nat hcomPartyPort hComNetPort
                fotFixedLenPartyPort stringOTRealNetPort).query (.inr (.sub sid sq))).length + 1
              omega))
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, stringOTSimWord, StateT.run]
    cases tbl.lookup sid with
    | some st => simpa only [pure_bind] using hrun st
    | none => simpa only [ProbOracleComp.sample_pure, pure_bind] using hrun {}

private theorem exists_hComBitOTSimWord_cert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ∃ cert : PPTCertificate (hComBitOTSimWord cap)
        (WordInterface.net hComIdealNetPort) (WordInterface.net hComBitOTRoutedNetPort),
      cert.codec = (mkDynStringOTSimCert (computable_hComOTLen hcap)).codec.comp
        (mkHComSimCert hcap).codec := by
  have hlen := computable_hComOTLen hcap
  have hbudget : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => dynSimBudget (hComOTLen cap) x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hComBitOTRoutedNetPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [dynSimBudget, hComOTLen]
  have hK : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => hComSimRate cap x.1)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt [hComSimRate]
  refine (mkDynStringOTSimCert hlen).exists_comp_of_steady_budget (mkHComSimCert hcap)
    (fun _ _ _ => le_rfl) (dynSimBudget (hComOTLen cap)) (fun p _ => hComSimRate cap p)
    hbudget hK (fun p req tbl => isCostBounded_dynStringOTSim (hComOTLen cap) p req.2 tbl)
    fun p _ q s y _ hy => ?_
  have hstep := length_hComSim0Word_handle_le cap p.secParam p.replyBound p.corrupted q s hy
  have h16 : 16 * (hComRealNetPort.query q).length ≤
      hComSimRate cap p * (hComRealNetPort.query q).length :=
    Nat.mul_le_mul_right _ ((by decide : 16 ≤ 128).trans (Nat.le_add_left 128 _))
  refine ⟨hstep.1, ?_⟩
  have h2 : (encHComSimWordState y.2).length ≤
      (encHComSimWordState s).length +
        (16 * (hComRealNetPort.query q).length + hComSimRate cap p) := by
    have hs := hstep.2
    rw [Nat.add_assoc, Nat.add_assoc] at hs
    exact hs
  refine h2.trans (Nat.add_le_add_left ?_ _)
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right h16 _

/-- Uniform strict-PPT certificate for the composed simulator `hComBitOTSimWord cap` over
`hComIdealNetPort` and `hComBitOTRoutedNetPort`, whenever `cap` is computable in polynomial time
from unary `κ` to unary `cap κ`. -/
theorem hComBitOTSimWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComBitOTSimWord cap).IsPPT hComIdealNetPort hComBitOTRoutedNetPort :=
  let ⟨cert, _⟩ := exists_hComBitOTSimWord_cert hcap
  ⟨cert⟩

private theorem fst_mem_support_of_runFrom {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (prog : ProbOracleComp E α) :
    ∀ (s : M.State) {a : α} {s' : M.State},
      (a, s') ∈ OracleComp.support (M.runFrom prog s) → a ∈ OracleComp.support prog := by
  induction prog using OracleComp.induction with
  | pure b =>
    intro s a s' h
    rw [Machine.runFrom_pure] at h
    rw [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at h ⊢
    exact (Prod.mk.inj h).1
  | query_bind q k ih =>
    intro s a s' h
    change (a, s') ∈ OracleComp.support (M.runFrom (OracleComp.query q >>= k) s) at h
    rw [Machine.runFrom_bind] at h
    supp_cases h with ⟨⟨r, s₁⟩, _, hrest⟩
    change a ∈ OracleComp.support (OracleComp.query q >>= k)
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨r, by simp, ih r s₁ hrest⟩

private theorem length_outerReply_le (r : RoutedNetR HComOutput HComCompNetR) :
    (hComBitOTRoutedNetPort.reply
      (outerReply (OuterR₁ := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) r)).length ≤
      (hComRealNetPort.reply r).length := by
  rcases r with o | (nr | sr)
  · exact le_rfl
  · exact le_rfl
  · have hnone : (hcomPartyPort.reply none).length = 0 := by decide
    change (false :: hcomPartyPort.reply none).length ≤
      (true :: true :: fotFixedLenIdealNetPort.reply sr).length
    simp only [List.length_cons, hnone]
    omega

private theorem length_hComBitOTSimWord_fwd_le (cap : ℕ → ℕ) (p : PPTParam 2)
    (q' : RoutedNetQ 2 HComInput HComCompNetQ)
    (tbl : List (ℕ × StringOTSimWordState))
    (sH : (hComSim0Word cap p.secParam p.corrupted).State)
    {r : RoutedNetR HComOutput HComBitOTCompNetR}
    {st' : List (ℕ × StringOTSimWordState) × (hComSim0Word cap p.secParam p.corrupted).State}
    (hf : (r, st') ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net hComIdealNetPort) p.replyBound
      (Equiv.prodAssoc _ _ _ <$>
        (hComSim0Word cap p.secParam p.corrupted).runFrom
          ((StateT.lift (outerReply
            (OuterR₁ := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) <$>
            ProbOracleComp.query (spec := netSpec
              (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
              q')).run tbl) sH))) :
    (hComBitOTRoutedNetPort.reply r).length ≤ (encHComSimWordState sH).length +
      hComSimRate cap p * ((hComRealNetPort.query q').length + 1) := by
  rw [ProbOracleComp.lowerWith_map] at hf
  supp_cases hf with ⟨⟨⟨r₁, _⟩, _⟩, hv, heq⟩
  have hr : r = r₁ := (Prod.mk.inj heq).1.symm
  rw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_map] at hv
  simp only [Machine.runFrom_pure, ProbOracleComp.lowerWith_pure] at hv
  supp_cases hv with ⟨_, ⟨⟨r₀, _⟩, hr₀, rfl⟩, ⟨hr₁, _⟩, _⟩
  rw [hr, hr₁]
  exact (length_outerReply_le r₀).trans
    (length_hComSim0Word_handle_le cap p.secParam p.replyBound p.corrupted q' sH hr₀).1

private theorem length_hComBitOTSimWord_reply_le (cap : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComInput HComBitOTCompNetQ)
    (tbl : List (ℕ × StringOTSimWordState)) (sH : HComSimWordState)
    {r : RoutedNetR HComOutput HComBitOTCompNetR}
    {st' : List (ℕ × StringOTSimWordState) × HComSimWordState}
    (hy : (r, st') ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net hComIdealNetPort) p.replyBound
      (((hComBitOTSimWord cap p.secParam p.corrupted).handle q).run (tbl, sH)))) :
    (hComBitOTRoutedNetPort.reply r).length ≤ (encHComSimWordState sH).length +
      (hComSimRate cap p + simReplyBound (hComOTLen cap) p.secParam + 2) *
        ((hComBitOTRoutedNetPort.query q).length + 1) := by
  have hK₁ : hComSimRate cap p ≤
      hComSimRate cap p + simReplyBound (hComOTLen cap) p.secParam + 2 := by omega
  rcases q with pq | (nq | ⟨sid, sq⟩)
  · exact (length_hComBitOTSimWord_fwd_le cap p (.inl pq) tbl sH hy).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK₁) _)
  · exact (length_hComBitOTSimWord_fwd_le cap p (.inr (.outer nq)) tbl sH hy).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK₁) _)
  · have hy₀ := ProbOracleComp.support_lowerWith_subset _ _ _ hy
    obtain ⟨⟨⟨r₁, tbl₁⟩, sH₁⟩, hv, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy₀
    have hr : r = r₁ := (Prod.mk.inj heq).1.symm
    have hdyn := fst_mem_support_of_runFrom (hComSim0Word cap p.secParam p.corrupted)
      (((dynHybridSimWord (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ)
        (NetR := HComNetR) (stringOTSimWord (hComOTLen cap)) p.secParam p.corrupted).handle
        (.inr (.sub sid sq))).run tbl) sH hv
    obtain ⟨sr, _, rfl, _, hsr⟩ :=
      mem_support_dynStringOTSim_sub (hComOTLen cap) p sid sq tbl hdyn
    have hb := (bounds_simHandleWord (hComOTLen cap) p.secParam p.corrupted sq _ _ hsr).1
    dsimp only at hb
    have hrep : (hComBitOTRoutedNetPort.reply r).length ≤
        simReplyBound (hComOTLen cap) p.secParam + 2 := by
      rw [hr]
      change (true :: true :: stringOTRoutedNetPort.reply sr).length ≤ _
      simp only [List.length_cons]
      omega
    have hK₂ : simReplyBound (hComOTLen cap) p.secParam + 2 ≤
        hComSimRate cap p + simReplyBound (hComOTLen cap) p.secParam + 2 := by omega
    exact hrep.trans ((hK₂.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      (Nat.le_add_left _ _))

/-- Uniform strict-PPT closure of `compSim (hComBitOTSimWord cap) A` for every
`SteadyAdversaryAdmissible` adversary `A` targeting `hComBitOTRoutedNetPort` (#5293), whenever `cap`
is computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem isPPT_compSim_hComBitOTSimWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible hComBitOTRoutedNetPort control A) :
    (compSim (hComBitOTSimWord cap) A).IsPPT hComIdealNetPort control := by
  obtain ⟨certA, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  obtain ⟨certS, hcodec⟩ := exists_hComBitOTSimWord_cert hcap
  let K (p : PPTParam 2) : ℕ :=
    hComSimRate cap p + simReplyBound (hComOTLen cap) p.secParam + 2
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by
    realize_ppt [K, hComSimRate, simReplyBound, stringOTHashInput, hComOTLen]
  refine certA.isPPT_comp_of_steady_of_reply_le certS hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK ?_
  rintro p q ⟨tbl, sH⟩ ⟨r, st'⟩ hy
  have hrep := length_hComBitOTSimWord_reply_le cap p q tbl sH hy
  have hsH : (encHComSimWordState sH).length ≤
      ((certS.codec p.secParam p.corrupted).enc (tbl, sH)).length := by
    rw [hcodec]
    change (encHComSimWordState sH).length ≤
      (encProd _ encHComSimWordState (tbl, sH)).length
    rw [length_encProd]
    dsimp only
    exact Nat.le_add_left _ _
  exact hrep.trans (Nat.add_le_add_right hsH _)

end SimPPT

/-! ### 4. Unconditional statistical simulation bounds -/

section Statistical

private theorem queriesSatisfy_sendLoop (m L : ℕ) (r : List Bool) (m0s : List (List Bool)) :
    ∀ k, k ≤ m → (sendStringOTLoop L r m0s k).QueriesSatisfy fun c => c.sid < m
  | 0, _ => .pure _
  | k + 1, hk =>
    (queriesSatisfy_sendLoop m L r m0s k (Nat.le_of_succ_le hk)).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (spec := StringOTDynSpec) (p := fun c => c.sid < m)
        (q := { sid := k, party := 0, input := _ }) (Nat.lt_of_succ_le hk)).bind fun _ => .pure _

private theorem queriesSatisfy_chooseLoop (m : ℕ) (delta : List Bool) :
    ∀ k, k ≤ m → (chooseStringOTLoop delta k).QueriesSatisfy fun c => c.sid < m
  | 0, _ => .pure _
  | k + 1, hk =>
    (queriesSatisfy_chooseLoop m delta k (Nat.le_of_succ_le hk)).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (spec := StringOTDynSpec) (p := fun c => c.sid < m)
        (q := { sid := k, party := 1, input := _ }) (Nat.lt_of_succ_le hk)).bind fun _ => .pure _

private theorem queriesSatisfy_pollLoop (m : ℕ) :
    ∀ k, k ≤ m → (pollStringOTLoop k).QueriesSatisfy fun c => c.sid < m
  | 0, _ => .pure _
  | k + 1, hk =>
    (queriesSatisfy_pollLoop m k (Nat.le_of_succ_le hk)).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (spec := StringOTDynSpec) (p := fun c => c.sid < m)
        (q := { sid := k, party := 1, input := .query }) (Nat.lt_of_succ_le hk)).bind
        fun _ => .pure _

private theorem queriesSatisfy_hComHybrid0Word (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComInput) ⊕ HComNetQ) (s : HComHybridWordState) :
    (((hComHybrid0Word cap κ C).handle q).run s).QueriesSatisfy fun c => c.sid < 4 * κ := by
  rcases q with ⟨_, _⟩ | nq
  · exact .pure _
  · cases nq with
    | startCommitterSetup =>
      dsimp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netStartCommitterSetup]
      split_ifs
      · exact .pure _
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun r =>
          (ProbOracleComp.QueriesSatisfy.sample _).bind fun m0s =>
            (queriesSatisfy_sendLoop (4 * κ) _ r m0s (4 * κ) le_rfl).bind fun _ => .pure _
    | startVerifierSetup =>
      dsimp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netStartVerifierSetup]
      split_ifs
      · exact .pure _
      · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun delta =>
          (queriesSatisfy_chooseLoop (4 * κ) delta (4 * κ) le_rfl).bind fun _ => .pure _
    | sendSetupChallenge =>
      dsimp only [hComHybrid0Word, StateT.run, HComHybridWordState.netHandle,
        HComHybridWordState.netSendSetupChallenge]
      cases s.receiver.chal with
      | some _ => split_ifs <;> exact .pure _
      | none =>
        dsimp only
        split_ifs
        · exact .pure _
        · exact .pure _
        · refine (queriesSatisfy_pollLoop (4 * κ) (4 * κ) le_rfl).bind fun res => ?_
          cases res with
          | ready _ => exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
          | aborted | pending => exact .pure _
    | sendSetupResponse _ | verifySetup _ | sendCommit _ | recvCommit _ _
    | sendOpen _ | recvOpen _ _ _ => exact .pure _

private theorem eval_exec_hComProtocol0Word_eq_ideal_of_not_corruptCommitter (cap : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0Word cap)
        (dynHybridSimWord (stringOTSimWord (hComOTLen cap))) C Z κ z).eval =
      (exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C Z κ z).eval := by
  rw [hComBitOTSimWord, exec_eq_exec_dummy, exec_compSim, eval_exec_hComProtocol0Word_eq,
    eval_exec_fHComWord_hComSim0Word_eq]
  exact eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hC _ κ z

/-- Exact zero-error execution equality between `hComBitOTWordProtocol cap` (with `dummyAdversary`)
and `(fHComWord 0 cap).toProtocol` (with `hComBitOTSimWord cap`) whenever both parties share the
same corruption status (`C = ∅` or `C = {0, 1}`), for every capacity `cap`, environment, security
parameter, and auxiliary input. -/
theorem eval_exec_hComBitOTWord_dummy_eq (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComWord 0 cap).toProtocol (hComBitOTSimWord cap) C Z κ z).eval := by
  have h1 : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C := by tauto
  have h2 : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C := by tauto
  exact (eval_exec_composeDynWord_stringOT_eq_of_not_corruptReceiver (hComHybrid0Word cap)
    (hComOTLen cap) (hComHybrid0Word_polyBounded cap κ C) h1 Z z).trans
    (eval_exec_hComProtocol0Word_eq_ideal_of_not_corruptCommitter cap h2 Z κ z)

/-- Unconditional pointwise distinguishing advantage at most `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` between
`hComBitOTWordProtocol cap` with `dummyAdversary` and `(fHComWord 0 cap).toProtocol` with
`hComBitOTSimWord cap`, for every capacity `cap`, static corruption set, environment, security
parameter, and auxiliary input. -/
theorem advantage_hComBitOTWord_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComBitOTCompNetQ) (RoutedNetR HComOutput HComBitOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 _ _) (hComBitOTSimWord cap) C Z κ z ≤
      ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C
  · have hmid : (exec (hComBitOTWordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
        (exec (hComProtocol0Word cap)
          (dynHybridSimWord (stringOTSimWord (hComOTLen cap))) C Z κ z).eval :=
      eval_exec_composeDynWord_stringOT_eq_of_not_corruptReceiver (hComHybrid0Word cap)
        (hComOTLen cap) (hComHybrid0Word_polyBounded cap κ C) hC Z z
    rw [advantage, hmid, hComBitOTSimWord]
    exact (advantage_hComProtocol0Word_compSim_le cap _ C Z κ z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) zero_le)
  · push Not at hC
    rw [advantage,
      ← eval_exec_hComProtocol0Word_eq_ideal_of_not_corruptCommitter cap (Or.inl hC.1) Z κ z]
    have hmid : advantage (hComBitOTWordProtocol cap) (hComProtocol0Word cap)
        (dummyAdversary 2 _ _) (dynHybridSimWord (stringOTSimWord (hComOTLen cap))) C Z κ z ≤
        ((4 * κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
      advantage_composeDynWord_stringOT_le_of_corruptReceiver (hComHybrid0Word cap)
        (hComOTLen cap) (hComHybrid0Word_polyBounded cap κ C)
        (queriesSatisfy_hComHybrid0Word cap κ C) hC.1 hC.2 Z z
    have h4 : ((4 * κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) =
        ((2 * κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
      rw [pow_succ]
      push_cast
      ring_nf
    exact (hmid.trans_eq h4).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) zero_le)

/-- Unconditional pointwise distinguishing advantage at most `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` between
`hComBitOTWordProtocol cap` with any adversary `A` and `(fHComWord 0 cap).toProtocol` with
`compSim (hComBitOTSimWord cap) A`, for every capacity `cap`, static corruption set, environment,
security parameter, and auxiliary input. -/
theorem advantage_hComBitOTWord_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol A
      (compSim (hComBitOTSimWord cap) A) C Z κ z ≤
      ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_hComBitOTWord_dummy_le cap C (absorbAdversary C A Z) κ z

end Statistical

/-! ### 5. Concrete and asymptotic uniform strict-PPT UC emulation -/

section Emulation

private theorem negligible_hComBitOT_err :
    Negligible (fun κ => ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  have hpoly : PolynomiallyBounded (fun κ : ℕ => max (κ + 1) (2 * κ)) :=
    (by fun_prop : PolynomiallyBounded (fun κ : ℕ => 2 * κ + 1)).mono
      (Filter.Eventually.of_forall fun κ => show max (κ + 1) (2 * κ) ≤ 2 * κ + 1 by omega)
  simpa only [inv_pow] using hpoly.negligible_mul_inv_two_pow

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, `hComTarget` is uncapped, `#10521`, and authenticated channels
are modeled inline): `Computational.ConcreteWitness` pairing any `hComBitOTSource`-eligible
adversary `A` with `compSim (hComBitOTSimWord cap) A`, for any `cap` computable in polynomial time
from unary to unary, with the identity budget map and error `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`. -/
theorem hComBitOTWord_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTSource control).Eligible control A) :
    Computational.ConcreteWitness (hComBitOTRuntimeSource control) (hComRuntimeTarget control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol A (compSim (hComBitOTSimWord cap) A)
      (fun _ b => b) (fun κ _ => ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_hComBitOTSimWord hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_hComBitOTWord_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, `hComTarget` is uncapped, `#10521`, and authenticated channels
are modeled inline): `Computational.ConcreteEmulates` of `(fHComWord 0 cap).toProtocol` by
`hComBitOTWordProtocol cap` over any control port, for any `cap` computable in polynomial time from
unary to unary, with the identity budget map and error `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`. -/
theorem hComBitOTWord_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComBitOTRuntimeSource control) (hComRuntimeTarget control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      (fun _ b => b) (fun κ _ => ((max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨compSim (hComBitOTSimWord cap) _, hComBitOTWord_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (`hComTarget` is uncapped, `#10521`; inline authenticated
channels; pull-based word-port model over ideal `fot Bool`, not ITM UC [Canetti2020]):
`Computational.Witness` pairing `dummyAdversary` over `hComBitOTRoutedNetPort` directly with
`hComBitOTSimWord cap`, for any `cap` computable in polynomial time from unary to unary. -/
theorem hComBitOTWordDummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hComBitOTRoutedNetPort
      (hComBitOTSource hComBitOTRoutedNetPort)
      (hComTarget (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
        (RoutedNetR HComOutput HComBitOTCompNetR))
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
        (RoutedNetR HComOutput HComBitOTCompNetR))
      (hComBitOTSimWord cap) where
  eligible := ⟨hComBitOTSimWord_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le negligible_hComBitOT_err fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_hComBitOTWord_dummy_le cap C Z κ z

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, `hComTarget` is uncapped, `#10521`, and authenticated channels
are modeled inline; pull-based word-port model over ideal `fot Bool`, not ITM UC [Canetti2020]):
`Computational.Witness` pairing any `hComBitOTSource`-eligible adversary `A` with
`compSim (hComBitOTSimWord cap) A` over any control port, for any `cap` computable in polynomial
time from unary to unary. -/
theorem hComBitOTWordWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control (hComBitOTSource control) (hComTarget Q R)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol A
      (compSim (hComBitOTSimWord cap) A) :=
  (hComBitOTWord_concreteWitness hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_hComBitOT_err

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`; `hComTarget` is uncapped, `#10521`; inline authenticated
channels; pull-based word-port model over ideal `fot Bool`, not ITM UC [Canetti2020]):
`Computational.EmulatesOn` of `(fHComWord 0 cap).toProtocol` by `hComBitOTWordProtocol cap` for all
static corruption sets, for any `cap` computable in polynomial time from unary to unary, with no
computational hardness assumption. -/
theorem hComBitOTWord_emulatesOn_fHComWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hComBitOTSource control) (hComTarget Q R)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol :=
  fun _ hA => ⟨compSim (hComBitOTSimWord cap) _, hComBitOTWordWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (same restrictions as
`hComBitOTWord_emulatesOn_fHComWord_admissible`, `#5293`, `#10521`): `Computational.EmulatesOn` of
the abstract functionality `(fHCom 0 cap).toProtocol` by `hComBitOTWordProtocol cap`, by the
execution equivalence `eval_exec_fHComWord_eq`. -/
theorem hComBitOTWord_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hComBitOTSource control) (hComTarget Q R)
      (hComBitOTWordProtocol cap) (fHCom 0 cap).toProtocol :=
  fun A hA =>
    let w := hComBitOTWordWitness hcap control hA
    ⟨compSim (hComBitOTSimWord cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq (eval_exec_fHComWord_eq 0 cap _ C Z))⟩

end Emulation

end Cslib.Crypto.Protocols.UC

end
