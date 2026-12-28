/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.ClampedReal
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Target Hardening (`Profile.execCut`) for UC Random-Oracle Commitment

Replaces the uncapped target profile `Cslib.Crypto.Protocols.UC.roCommitTarget` from
`ROCommitment.Realize` with `Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` on
`Cslib.Crypto.Protocols.UC.fcomPartyPort` and `Cslib.Crypto.Protocols.UC.fcomBackPort` for
`Cslib.Crypto.Protocols.UC.fcom`, while restricting environments in
`Cslib.Crypto.Protocols.UC.roCommitExecCutSource` to a unary-encoded polynomially bounded
`Cslib.Crypto.Protocols.UC.WordInterface.requestCost` budget (#10521). Reuses the concrete and
asymptotic dummy/admissible distinguishing bounds from `ROCommitment.Realize` without editing any
existing library module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitExecCutSource`: execution-capped computational source
  profile for `Cslib.Crypto.Protocols.UC.roCommitProtocol` over
  `Cslib.Crypto.Protocols.UC.ROCommitFullNetQ`, keeping the
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` adversary class of
  `Cslib.Crypto.Protocols.UC.roCommitSource` and adding the unary
  `Cslib.Crypto.Protocols.UC.WordInterface.requestCost` polynomial bound on environments.
* `Cslib.Crypto.Protocols.UC.roCommitExecCutTarget`:
  `Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` target profile for
  `Cslib.Crypto.Protocols.UC.fcom`.
* `Cslib.Crypto.Protocols.UC.roCommitExecCutRuntimeSource` and
  `Cslib.Crypto.Protocols.UC.roCommitExecCutRuntimeTarget`: concrete
  `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget` profile wrappers for
  `roCommitExecCutSource` and `roCommitExecCutTarget`.

## Main results

* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_roCommitSim`: unconditional
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded` bound for
  `Cslib.Crypto.Protocols.UC.roCommitSim`.
* `Cslib.Crypto.Protocols.UC.fcom_isPPT`, `Cslib.Crypto.Protocols.UC.protocolCap_fcom`,
  `Cslib.Crypto.Protocols.UC.tests_roCommitExecCutTarget_iff`, and
  `Cslib.Crypto.Protocols.UC.execCap_fcom_of_cost`: strict-PPT and execution-cap results for
  `Cslib.Crypto.Protocols.UC.fcom`.
* `Cslib.Crypto.Protocols.UC.execCap_roCommitProtocol_of_cost`: real-protocol
  `Cslib.Crypto.Protocols.UC.Computational.ExecCap` under strictly minimal
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded` and
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT` hypotheses (without requiring
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible`).
* `Cslib.Crypto.Protocols.UC.roCommit_execCut_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.roCommit_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.roCommit_execCut_admissible_witness`, and
  `Cslib.Crypto.Protocols.UC.roCommit_emulatesOn_execCut_admissible`: concrete and asymptotic
  `Profile.execCut` witnesses and `EmulatesOn` emulation theorem.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_roCommit_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_roCommit_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_roCommit_of_cost`, and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_roCommit_execCut`: closed untruncated ideal and real
  execution output PPT laws.

## Model boundaries

Every result lives in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model in the local
programmable random-oracle hybrid (`froDyadic`), with no computational hardness assumption and
standard Lean axioms only: propext, Classical.choice, and Quot.sound.

* **Local vs. global RO and ITM UC [Canetti2020]:** No equivalence with interactive Turing machine
  UC [Canetti2020] is claimed. The random oracle `froDyadic` is composed as a local subroutine
  inside `Cslib.Crypto.Protocols.UC.roCommitProtocol` rather than a global setup, and both
  protocols rely on pull-based network scheduling.
* **`#10521` `Profile.execCut` scope and environment assumption:** Because every encoded reply of
  `Cslib.Crypto.Protocols.UC.fcomIdealNetPort` has at most `4` bits,
  `Cslib.Crypto.Protocols.UC.protocolCap_fcom` holds unconditionally, and
  `Cslib.Crypto.Protocols.UC.tests_roCommitExecCutTarget_iff` reduces target acceptance to
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT` together with
  `Cslib.Crypto.Protocols.UC.Computational.AdversaryCap`.
  `Cslib.Crypto.Protocols.UC.roCommitExecCutSource` restricts environments to a polynomial-time
  computable unary `Cslib.Crypto.Protocols.UC.WordInterface.requestCost` bound over all reply
  sequences, rejecting feedback environments with exponentially growing control replies that the
  uncapped target `Cslib.Crypto.Protocols.UC.roCommitTarget` accepts (and pairing
  `Cslib.Crypto.Protocols.UC.roCommitSource`'s `AdversaryCap` with explicit unary-polytime
  `WordInterface.requestCost` bounds on environments).
* **Clamped reachable proxy for `roCommitProtocol`:** `Cslib.Crypto.Protocols.UC.RandomOracleState`
  stores `secParam` inside its state rather than receiving `κ` in `onBackdoor`, so
  `dyadicSample outBits s.secParam` can depend on `s.secParam` rather than the machine parameter
  `κ` on unreachable off-invariant states. We therefore certify a clamped proxy protocol
  that replaces `s.secParam` with `κ` and clamps off-invariant cache entries above `2 ^ outBits κ`
  to `0`, then transfer `RepliesFitOn` (`ProtocolCap`) and `exec` distributions via the invariant
  `s.secParam = κ` (`Cslib.Crypto.Protocols.UC.roCommitProtocol_preserves_secParam`) and
  `< 2 ^ outBits κ`.
* **Adversary assumption (#5293):** `Cslib.Crypto.Protocols.UC.roCommitExecCutSource` retains
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` from
  `Cslib.Crypto.Protocols.UC.roCommitSource` because `Cslib.Crypto.Protocols.UC.roCommitSim` is
  not globally `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded`, whereas
  `Cslib.Crypto.Protocols.UC.execCap_roCommitProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_roCommit_of_cost`, and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_roCommit_of_cost` require only
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT` and
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  realization and composition in the hybrid model, adapted here to the static-corruption pull-based
  word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment functionality `fcom`.
-/

open Cslib.OracleComp
open Cslib.Probability
open Turing.MultiTapeTM

namespace Cslib.Crypto.Protocols.UC

/-! ### Execution-capped source, target, and runtime profiles -/

/-- Execution-capped computational source profile for `roCommitProtocol` over `ROCommitFullNetQ`.

Retains `roCommitSource`'s `SteadyAdversaryAdmissible` class on strict-PPT adversaries and
constrains environments via a unary-encoded polynomially bounded `WordInterface.requestCost`
budget while remaining independent of both `roCommitProtocol` and `roCommitSim`. -/
@[expose] public noncomputable def roCommitExecCutSource {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR :=
  { roCommitSource control with
    tester := fun _ _ Z =>
      ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ (κ : ℕ) (z : List Bool),
          IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost
            (Z κ z) (B (κ, z)) }

/-- Exec-cut target profile for `fcom` under `Computational.Profile.execCut`. -/
@[expose] public noncomputable def roCommitExecCutTarget {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.execCut fcomPartyPort fcomBackPort control fcom.toProtocol

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `roCommitExecCutSource`. -/
@[expose] public noncomputable def roCommitExecCutRuntimeSource (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
      ROCommitFullNetR AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fcomPartyPort control (roCommitExecCutSource control)
    (roCommitReplyCap saltBits outBits)

/-- Concrete `Computational.RuntimeBudget` target profile wrapping `roCommitExecCutTarget`. -/
@[expose] public noncomputable def roCommitExecCutRuntimeTarget {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fcomPartyPort control (roCommitExecCutTarget control)
    (fun _ => 0)

/-- The dummy adversary is eligible for `roCommitExecCutSource roCommitRealNetPort`. -/
public theorem roCommitExecCutSource_eligible_dummy :
    (roCommitExecCutSource roCommitRealNetPort).Eligible roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) :=
  roCommitSource_eligible_dummy

/-! ### Ideal-side `fcom` PPT, unconditional `ProtocolCap`, and `roCommitSim` request cost -/

private abbrev IdNetSpec :=
  netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))

private theorem isCostBounded_roCommitSim_sample {β : Type} (s : ProbComp β) {α : Type} {n : ℕ}
    (k : β → ProbOracleComp IdNetSpec α)
    (hk : ∀ v, IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost (k v) n) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (ProbOracleComp.sample s >>= k) n :=
  ProbOracleComp.isCostBounded_sample_bind hk

private theorem isCostBounded_simROEval_bind {saltBits outBits : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {α : Type} {n : ℕ} (q : ROCommitQuery)
    (s : (roCommitSim saltBits outBits κ C).State)
    (k : ℕ × (roCommitSim saltBits outBits κ C).State → ProbOracleComp IdNetSpec α)
    (hk : ∀ x, IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost (k x) n) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (simROEval outBits κ q s >>= k) n := by
  dsimp only [simROEval]
  erw [bind_assoc]
  refine isCostBounded_roCommitSim_sample ((Cslib.memoize (fun _ => dyadicSample outBits κ) q).run
    s.cache) _ fun _ => ?_
  erw [pure_bind]
  exact hk _

private abbrev fcomAllowed : List (RoutedNetQ 2 CommitmentInput CommitmentBackdoor) :=
  [.inr .query, .inr .deliverCommit, .inr .deliverOpen,
    .inl (0, .commit false), .inl (0, .commit true), .inl (0, .openCom)]

private theorem isCostBounded_fcom_queryNet
    (q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (hq : q ∈ fcomAllowed) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (queryNet q : ProbOracleComp IdNetSpec _) 5 := by
  refine (OracleComp.IsCostBounded.query
    (cost := (WordInterface.net fcomIdealNetPort).requestCost) _).mono ?_
  simp only [fcomAllowed, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem isCostBounded_fcom_queryBind
    {q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor} (hq : q ∈ fcomAllowed)
    {α : Type} {n : ℕ}
    {k : RoutedNetR CommitmentOutput (Option CommitmentOutput) → ProbOracleComp IdNetSpec α}
    (hk : ∀ r, IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost (k r) n) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      ((queryNet q : ProbOracleComp IdNetSpec _) >>= k) (5 + n) :=
  (isCostBounded_fcom_queryNet q hq).bind hk

private theorem isCostBounded_fcom_query2
    (q₁ q₂ : RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (h₁ : q₁ ∈ fcomAllowed) (h₂ : q₂ ∈ fcomAllowed) {α : Type} (a : α) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      ((queryNet q₁ : ProbOracleComp IdNetSpec _) >>= fun _ =>
        (queryNet q₂ : ProbOracleComp IdNetSpec _) >>= fun _ => pure a) 10 :=
  ((isCostBounded_fcom_queryBind h₁ fun _ =>
    isCostBounded_fcom_queryBind h₂ fun _ => OracleComp.IsCostBounded.pure a 0).mono (by omega))

private theorem isCostBounded_fcom_ifQuery (P : Prop) [Decidable P]
    (q : RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (hq : q ∈ fcomAllowed)
    {α : Type} (a₁ a₂ : α) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (if P then (queryNet q : ProbOracleComp IdNetSpec _) >>= fun _ => pure a₁ else pure a₂)
      5 := by
  split_ifs
  · exact ((isCostBounded_fcom_queryNet q hq).bind fun _ =>
      OracleComp.IsCostBounded.pure a₁ 0).mono (by omega)
  · exact OracleComp.IsCostBounded.pure a₂ 5

private theorem isCostBounded_roCommitSim_deliverCommit (saltBits outBits : ℕ → ℕ) (p : PPTParam 2)
    (c : ℕ) (s : (roCommitSim saltBits outBits p.secParam p.corrupted).State) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (((roCommitSim saltBits outBits p.secParam p.corrupted).handle
        (.inr (.inl (.deliverCommit c)))).run s) 10 := by
  dsimp only [roCommitSim, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [h1, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure _ 10
  · simp only [h1, ↓reduceIte]
    cases s.recState <;> try exact OracleComp.IsCostBounded.pure _ 10
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp only [h0, ↓reduceIte]
      exact isCostBounded_fcom_query2 _ _ (by simp [fcomAllowed]) (by simp [fcomAllowed]) _
    · simp only [h0, ↓reduceIte]
      cases s.simCommit with
      | none =>
        refine (isCostBounded_fcom_queryBind (n := 5) (by simp [fcomAllowed]) fun r => ?_).mono
          (by omega)
        rcases r with _ | (_ | _) <;> try exact OracleComp.IsCostBounded.pure _ 5
        exact isCostBounded_roCommitSim_sample (dyadicSample outBits p.secParam) _ fun h =>
          isCostBounded_fcom_ifQuery (c = h) _ (by simp [fcomAllowed]) _ _
      | some h =>
        exact (isCostBounded_fcom_ifQuery (c = h) _ (by simp [fcomAllowed]) _ _).mono (by omega)

private theorem isCostBounded_roCommitSim_deliverOpen (saltBits outBits : ℕ → ℕ) (p : PPTParam 2)
    (o : ROCommitQuery) (s : (roCommitSim saltBits outBits p.secParam p.corrupted).State) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (((roCommitSim saltBits outBits p.secParam p.corrupted).handle
        (.inr (.inl (.deliverOpen o)))).run s) 10 := by
  dsimp only [roCommitSim, StateT.run]
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [h1, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure _ 10
  · simp only [h1, ↓reduceIte]
    cases s.recState with
    | waiting | opened => exact OracleComp.IsCostBounded.pure _ 10
    | committed h =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [h0, ↓reduceIte]
        refine isCostBounded_simROEval_bind o s _ fun x => ?_
        split_ifs
        · exact isCostBounded_fcom_query2 _ _ (by simp [fcomAllowed]) (by simp [fcomAllowed]) _
        · exact OracleComp.IsCostBounded.pure _ 10
      · simp only [h0, ↓reduceIte]
        cases s.simOpen with
        | some o' =>
          exact (isCostBounded_fcom_ifQuery (o = o') _ (by simp [fcomAllowed]) _ _).mono
            (by omega)
        | none =>
          refine (isCostBounded_fcom_queryBind (n := 5) (by simp [fcomAllowed]) fun r => ?_).mono
            (by omega)
          rcases r with _ | (_ | (_ | b)) <;> try exact OracleComp.IsCostBounded.pure _ 5
          exact isCostBounded_roCommitSim_sample (dyadicSample saltBits p.secParam) _ fun rv =>
            isCostBounded_fcom_ifQuery (o = (b, rv)) _ (by simp [fcomAllowed]) _ _

private theorem isCostBounded_roCommitSim_raw (saltBits outBits : ℕ → ℕ) (p : PPTParam 2)
    (q : ROCommitNetQ) (s : (roCommitSim saltBits outBits p.secParam p.corrupted).State) :
    IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost
      (((roCommitSim saltBits outBits p.secParam p.corrupted).handle (.inr (.inl q))).run s)
      10 := by
  cases q with
  | deliverCommit c => exact isCostBounded_roCommitSim_deliverCommit saltBits outBits p c s
  | deliverOpen o => exact isCostBounded_roCommitSim_deliverOpen saltBits outBits p o s
  | readCommit =>
    dsimp only [roCommitSim, StateT.run]
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp only [h0, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 10
    · simp only [h0, ↓reduceIte]
      cases s.simCommit with
      | some _ => exact OracleComp.IsCostBounded.pure _ 10
      | none =>
        refine (isCostBounded_fcom_queryBind (n := 5) (by simp [fcomAllowed]) fun r => ?_).mono
          (by omega)
        rcases r with _ | (_ | _) <;> try exact OracleComp.IsCostBounded.pure _ 5
        exact isCostBounded_roCommitSim_sample (dyadicSample outBits p.secParam) _ fun _ =>
          OracleComp.IsCostBounded.pure _ 5
  | readOpen =>
    dsimp only [roCommitSim, StateT.run]
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp only [h0, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 10
    · simp only [h0, ↓reduceIte]
      cases s.simOpen with
      | some _ => exact OracleComp.IsCostBounded.pure _ 10
      | none =>
        refine (isCostBounded_fcom_queryBind (n := 5) (by simp [fcomAllowed]) fun r => ?_).mono
          (by omega)
        rcases r with _ | (_ | (_ | b)) <;> try exact OracleComp.IsCostBounded.pure _ 5
        have hcont : ∀ h : ℕ, IsCostBounded (WordInterface.net fcomIdealNetPort).requestCost (do
            let r ← ProbOracleComp.sample (dyadicSample saltBits p.secParam)
            pure ((.inr (.inl (.openMsg (some (b, r)))) : ROCommitRoutedR),
              ROCommitSimState.mk (((b, r), h) :: s.cache) (some h) (some (b, r))
                s.recState s.extracted)) 5 := fun _ =>
          isCostBounded_roCommitSim_sample (dyadicSample saltBits p.secParam) _ fun _ =>
            OracleComp.IsCostBounded.pure _ 5
        cases s.simCommit with
        | none => exact isCostBounded_roCommitSim_sample (dyadicSample outBits p.secParam) _ hcont
        | some h => exact (OracleComp.IsCostBounded.pure h 0).bind hcont

/-- `roCommitSim` issues at most `2` constant-length requests to `fcomIdealNetPort` per
activation, so it satisfies `AdversaryRequestCostBounded` unconditionally for any `saltBits` and
`outBits`. -/
public theorem adversaryRequestCostBounded_roCommitSim (saltBits outBits : ℕ → ℕ) :
    AdversaryRequestCostBounded fcomIdealNetPort roCommitRealNetPort
      (roCommitSim saltBits outBits) := by
  refine ⟨fun _ _ => 10, PolyBounded.const 10, fun p req s => ?_⟩
  rcases roCommitRealNetPort.queryDecoder.decode req with _ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩
  · exact OracleComp.IsCostBounded.pure _ 10
  · exact isCostBounded_roCommitSim_raw saltBits outBits p q s
  · dsimp only [roCommitSim, StateT.run]
    split_ifs
    · exact isCostBounded_simROEval_bind q s _ fun _ => OracleComp.IsCostBounded.pure _ 10
    · exact OracleComp.IsCostBounded.pure _ 10
  · dsimp only [roCommitSim, StateT.run]
    exact isCostBounded_simROEval_bind q s _ fun _ => OracleComp.IsCostBounded.pure _ 10

private def commitmentStateEquiv : CommitmentState ≃ Option (Bool × CommitmentPhase) where
  toFun
    | .idle => none
    | .active v phase => some (v, phase)
  invFun
    | none => .idle
    | some (v, phase) => .active v phase
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

private theorem finite_commitmentState : Finite CommitmentState :=
  Finite.of_equiv _ commitmentStateEquiv.symm

/-- `fcom` is uniform strict PPT over `fcomPartyPort` and `fcomBackPort`. -/
public theorem fcom_isPPT : fcom.IsPPT fcomPartyPort fcomBackPort := by
  have : Finite CommitmentState := finite_commitmentState
  have : Nonempty CommitmentState := ⟨.idle⟩
  have : Finite CommitmentInput := finite_commitmentInput
  have : Finite CommitmentBackdoor := finite_commitmentBackdoor
  let dS : Decoder (encFinite CommitmentState) := Decoder.finite CommitmentState
  let sc : WordCodec CommitmentState := WordCodec.ofDecoder dS
  refine ⟨{
    stateCodec := sc
    init := (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin 2))))
      (encFinite CommitmentState .idle)).isPPTOn
    normalize := dS.computableInPolyTime.encoding_comp
    onInput := wordStep_pure_of_narrow_isPPT fcomPartyPort dS id id
      (fun q s => ValComState.stepInput 0 q.1 q.2 s)
      (fcomPartyPort.queryDecoder.computableInPolyTime) (fun _ _ => rfl)
    onBackdoor := wordStep_pure_of_narrow_isPPT fcomBackPort dS id id
      (fun q s => ValComState.stepBackdoor q s)
      (fcomBackPort.queryDecoder.computableInPolyTime) (fun _ _ => rfl)
    growth := fun _ => Nat.card CommitmentState
    growth_poly := PolyBounded.const (Nat.card CommitmentState)
    preserve_onInput := fun _ _ x _ => by
      have : Finite fcom.State := finite_commitmentState
      exact (length_encFinite_lt x.2).le.trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ x _ => by
      have : Finite fcom.State := finite_commitmentState
      exact (length_encFinite_lt x.2).le.trans (Nat.le_add_left _ _) }⟩

private theorem length_fcomBackPort_reply_le (r : Option CommitmentOutput) :
    (fcomBackPort.reply r).length ≤ 3 :=
  length_fcomPartyPort_reply_le r

private theorem fcom_corruptRouter_isReplyBounded :
    Machine.IsReplyBounded (fun κ C => corruptRouter C (fcom.toProtocol κ C))
      WordInterface.empty (WordInterface.exec fcomPartyPort fcomIdealNetPort) := by
  refine ⟨fun _ => 4, PolyBounded.const 4, fun p q s ⟨r, s'⟩ _ => ?_⟩
  dsimp only
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | q)
  · exact (length_fcomPartyPort_reply_le r).trans (by decide)
  · rcases r with r | r
    · change (false :: fcomPartyPort.reply r).length ≤ 4
      have h := length_fcomPartyPort_reply_le r
      simp only [List.length_cons]
      omega
    · change (true :: fcomBackPort.reply r).length ≤ 4
      have h := length_fcomBackPort_reply_le r
      simp only [List.length_cons]
      omega
  · rcases r with r | r
    · change (false :: fcomPartyPort.reply r).length ≤ 4
      have h := length_fcomPartyPort_reply_le r
      simp only [List.length_cons]
      omega
    · change (true :: fcomBackPort.reply r).length ≤ 4
      have h := length_fcomBackPort_reply_le r
      simp only [List.length_cons]
      omega

/-- Every routed reply of `fcom.toProtocol` has at most `4` bits, so `ProtocolCap` holds
unconditionally for `fcom` against every simulator and every environment. -/
public theorem protocolCap_fcom {AdvQ AdvR : Type}
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    Computational.ProtocolCap fcomPartyPort fcomBackPort fcom.toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C fcom_corruptRouter_isReplyBounded

/-- Under `roCommitExecCutTarget`, `ProtocolCap` is automatic and test acceptance reduces to
`Environment.IsPPT` together with `Computational.AdversaryCap`. -/
@[simp] public theorem tests_roCommitExecCutTarget_iff {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    (roCommitExecCutTarget control).Tests fcomPartyPort control S C Z ↔
      Z.IsPPT fcomPartyPort control ∧
        Computational.AdversaryCap fcomPartyPort fcomIdealNetPort control S C Z := by
  simp only [roCommitExecCutTarget, Computational.Profile.tests_execCut_iff,
    Computational.ExecCap, and_congr_right_iff]
  exact fun _ => ⟨fun h => h.1, fun h => ⟨h, protocolCap_fcom S C Z⟩⟩

/-- Every strict-PPT simulator for `fcom` paired with an environment of polynomially bounded
`WordInterface.requestCost` satisfies full `Computational.ExecCap`. -/
public theorem execCap_fcom_of_cost {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR}
    (hS : S.IsPPT fcomIdealNetPort control) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    Computational.ExecCap fcomPartyPort fcomBackPort control fcom.toProtocol S C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hS.liftAdversary C Z hcost,
    protocolCap_fcom S C Z⟩

/-! ### Clamped real-protocol proxy, strict PPT, and real `ExecCap` -/

private def ROCacheInv (outBits : ℕ → ℕ) (κ : ℕ) (ro : RandomOracleState ROCommitQuery ℕ) :
    Prop :=
  ro.secParam = κ ∧ ∀ e ∈ ro.cache, e.2 < 2 ^ outBits κ

private theorem evalRandomOracle_eq_clamped {outBits : ℕ → ℕ} {κ : ℕ}
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro)
    (q : ROCommitQuery) :
    (evalRandomOracle (fun κ' _ => dyadicSample outBits κ') q).run ro =
      evalClampedRO outBits κ q ro := by
  rcases ro with ⟨sec, cache⟩
  obtain rfl := hinv.1
  dsimp only [evalRandomOracle, evalClampedRO, StateT.run, get, getThe, MonadStateOf.get,
    set, modify, modifyGet, MonadState.modifyGet]
  cases hl : cache.lookup q with
  | none =>
    simp only [Cslib.memoize_of_none _ _ _ hl, bind_assoc, pure_bind]
  | some v =>
    have hmem : (q, v) ∈ cache := by
      obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hl
      rw [hEq]
      simp
    have hlt := hinv.2 (q, v) hmem
    simp only [Cslib.memoize_of_some _ _ _ v hl, pure_bind, hlt, ↓reduceIte]

private theorem roCacheInv_evalClampedRO {outBits : ℕ → ℕ} {κ : ℕ}
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro)
    (q : ROCommitQuery) {v : ℕ} {ro' : RandomOracleState ROCommitQuery ℕ}
    (hv : (v, ro') ∈ (evalClampedRO outBits κ q ro).eval.support) :
    ROCacheInv outBits κ ro' := by
  rw [eval_evalClampedRO] at hv
  cases hl : ro.cache.lookup q with
  | some u =>
    simp only [hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
    exact hv.2 ▸ hinv
  | none =>
    simp only [hl, PMF.mem_support_map_iff, Prod.mk.injEq] at hv
    obtain ⟨w, hw, -, rfl⟩ := hv
    refine ⟨hinv.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact ROCommitmentInternal.lt_two_pow_dyadic hw
    · exact hinv.2 e he'

private theorem closeEval_corruptRouter_roFixed_inv {outBits : ℕ → ℕ} {κ : ℕ}
    (C : Finset (Fin 2)) (rq : Fin 2 × ROCommitQuery ⊕ RoutedNetQ 2 ROCommitQuery ROCommitQuery)
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro) {r}
    {ro₁ : RandomOracleState ROCommitQuery ℕ}
    (hr : (r, ro₁) ∈ (Machine.closeEval
      (((corruptRouter C (roFixedDyadic outBits κ C)).handle rq).run ro)).support) :
    ROCacheInv outBits κ ro₁ := by
  have hsup : ∀ q {R : Type} (r' : R) (f : ℕ → R),
      (r', ro₁) ∈ (PMF.map (fun x : ℕ × RandomOracleState ROCommitQuery ℕ => (f x.1, x.2))
        (evalClampedRO outBits κ q ro).eval).support →
      ROCacheInv outBits κ ro₁ := fun q _ _ _ hpmf => by
    rw [PMF.mem_support_map_iff] at hpmf
    obtain ⟨⟨_, ro₁'⟩, hv, hmk⟩ := hpmf
    exact (Prod.mk.inj hmk).2 ▸ roCacheInv_evalClampedRO hinv q hv
  rcases rq with ⟨i, q⟩ | (⟨i, q⟩ | q)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hr
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
      exact (Prod.mk.inj hr).2 ▸ hinv
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hr
      dsimp only [roFixedDyadic, StateT.run] at hr
      erw [Machine.closeEval_sample, ProbComp.eval_map] at hr
      exact hsup q _ _ hr
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hr
      erw [StateT.run_map, Machine.closeEval_map] at hr
      dsimp only [roFixedDyadic, StateT.run] at hr
      erw [Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp, Function.comp_def] at hr
      exact hsup q r (fun v => Sum.inl (some v)) hr
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hr
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
      exact (Prod.mk.inj hr).2 ▸ hinv
  · rw [corruptRouter_handle_inr_inr] at hr
    erw [StateT.run_map, Machine.closeEval_map] at hr
    dsimp only [roFixedDyadic, StateT.run] at hr
    erw [Machine.closeEval_sample] at hr
    exact hsup q _ _ hr

private theorem closeEval_corruptRouter_fro_handle {outBits : ℕ → ℕ} {κ : ℕ}
    (C : Finset (Fin 2)) (rq : Fin 2 × ROCommitQuery ⊕ RoutedNetQ 2 ROCommitQuery ROCommitQuery)
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro) :
    Machine.closeEval
        (((corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).handle rq).run
          ro) =
      Machine.closeEval (((corruptRouter C (roFixedDyadic outBits κ C)).handle rq).run ro) := by
  have hinl : ∀ (i' : Fin 2) (q' : ROCommitQuery),
      Machine.closeEval ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle
        (.inl (i', q'))).run ro) =
      Machine.closeEval (((roFixedDyadic outBits κ C).handle (.inl (i', q'))).run ro) := by
    intro i' q'
    dsimp only [IdealFunctionality.toProtocol, froDyadic, fro, roFixedDyadic]
    erw [Machine.closeEval_sample, Machine.closeEval_sample, StateT.run_bind, ProbComp.eval_bind,
      ProbComp.eval_map, evalRandomOracle_eq_clamped hinv q']
    simp only [StateT.run_pure]
    erw [← PMF.bind_pure_comp]
    rfl
  rcases rq with ⟨i, q⟩ | (⟨i, q⟩ | q)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
      rfl
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi, corruptRouter_handle_inl_of_notMem _ _ hi]
      exact hinl i q
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi,
        corruptRouter_handle_inr_inl_of_mem _ _ hi]
      erw [StateT.run_map, StateT.run_map, Machine.closeEval_map, Machine.closeEval_map, hinl i q]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi,
        corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
    erw [StateT.run_map, StateT.run_map, Machine.closeEval_map, Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, froDyadic, fro, roFixedDyadic, StateT.run]
    erw [Machine.closeEval_sample, Machine.closeEval_sample]
    change PMF.map _ ((evalRandomOracle (fun κ' _ => dyadicSample outBits κ') q).run ro).eval =
      PMF.map _ (evalClampedRO outBits κ q ro).eval
    rw [evalRandomOracle_eq_clamped hinv q]
    rfl

private theorem closeEval_runFrom_fro_eq_clamped {outBits : ℕ → ℕ} {κ : ℕ} (C : Finset (Fin 2))
    {α : Type} (prog : ProbOracleComp (protocolSpec 2 ROCommitQuery ℕ
      (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ)) α)
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro) :
    Machine.closeEval
        ((corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).runFrom
          prog ro) =
      Machine.closeEval ((corruptRouter C (roFixedDyadic outBits κ C)).runFrom prog ro) ∧
    ∀ (a : α) (ro' : RandomOracleState ROCommitQuery ℕ),
      (a, ro') ∈ (Machine.closeEval
        ((corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).runFrom
          prog ro)).support → ROCacheInv outBits κ ro' := by
  let M₁ := corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)
  let M₂ := corruptRouter C (roFixedDyadic outBits κ C)
  induction prog generalizing ro with
  | pure a =>
    exact ⟨rfl, fun _ _ h => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2 ▸ hinv⟩
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      change Machine.closeEval (M₁.runFrom (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)
          ro) = Machine.closeEval (M₂.runFrom (ProbOracleComp.sample (ProbComp.unifFin m) >>=
          cont) ro) ∧ _
      erw [Machine.closeEval_runFrom_sample_bind M₁, Machine.closeEval_runFrom_sample_bind M₂]
      refine ⟨Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x _ => (ih x hinv).1,
        fun a ro' ha => ?_⟩
      obtain ⟨x, _, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
      exact (ih x hinv).2 a ro' hcont
    | inr rq =>
      change Machine.closeEval (M₁.runFrom (ProbOracleComp.query rq >>= cont) ro) =
        Machine.closeEval (M₂.runFrom (ProbOracleComp.query rq >>= cont) ro) ∧ _
      erw [Machine.closeEval_runFrom_query_bind M₁, Machine.closeEval_runFrom_query_bind M₂]
      have hstep := closeEval_corruptRouter_fro_handle C rq hinv
      refine ⟨?_, fun a ro' ha => ?_⟩
      · rw [hstep]
        exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, ro₁⟩ hr =>
          (ih r (closeEval_corruptRouter_roFixed_inv C rq hinv hr)).1
      · obtain ⟨⟨r, ro₁⟩, hr, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
        exact (ih r (closeEval_corruptRouter_roFixed_inv C rq hinv (hstep ▸ hr))).2 a ro' hcont

private theorem closeEval_run_map {α β State : Type}
    (f : α → β) (x : StateT State (ProbOracleComp OracleSpec.empty) α) (s : State) :
    Machine.closeEval ((f <$> x).run s) =
      PMF.map (fun p : α × State => (f p.1, p.2)) (Machine.closeEval (x.run s)) := by
  rw [StateT.run_map, Machine.closeEval_map]

private theorem roCommitProtocol_closeEval_eq_clamped (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro) :
    Machine.closeEval
        (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle q).run (st, ro)) =
      Machine.closeEval
        (((corruptRouter C (roCommitClamped saltBits outBits κ C)).handle q).run (st, ro)) ∧
    ∀ (r : protocolSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) q)
      (s' : RealSt), (r, s') ∈ (Machine.closeEval (((corruptRouter C
        (roCommitProtocol saltBits outBits κ C)).handle q).run (st, ro))).support →
      ROCacheInv outBits κ s'.2 := by
  let P : ∀ {α : Type}, ProbOracleComp OracleSpec.empty (α × RealSt) →
      ProbOracleComp OracleSpec.empty (α × RealSt) → Prop := fun p₁ p₂ =>
    Machine.closeEval p₁ = Machine.closeEval p₂ ∧
      ∀ r s', (r, s') ∈ (Machine.closeEval p₁).support → ROCacheInv outBits κ s'.2
  have heq : ∀ q', P (((roCommitProtocol saltBits outBits κ C).handle q').run (st, ro))
      (((roCommitClamped saltBits outBits κ C).handle q').run (st, ro)) := by
    intro q'
    dsimp only [P, roCommitProtocol, roCommitClamped, compose, Machine.comp, StateT.run]
    erw [Machine.closeEval_map, Machine.closeEval_map]
    obtain ⟨hc, hs⟩ := closeEval_runFrom_fro_eq_clamped C
      (((hybridWrap (roCommitHybrid saltBits κ C)).handle q').run st) hinv
    exact ⟨congrArg (PMF.map _) hc, fun r s' hrs' =>
      let ⟨⟨⟨r₁, st₁⟩, ro₁⟩, hm₁, hm₂⟩ := (PMF.mem_support_map_iff _ _ _).mp hrs'
      (congrArg Prod.snd (Prod.mk.inj hm₂).2.symm) ▸ hs (r₁, st₁) ro₁ hm₁⟩
  have hmap : ∀ {α β : Type} (inj : α → β) {x₁ x₂ : StateT RealSt _ α},
      P (x₁.run (st, ro)) (x₂.run (st, ro)) →
        P ((inj <$> x₁).run (st, ro)) ((inj <$> x₂).run (st, ro)) := by
    intro _ _ inj _ _ ⟨hc, hs⟩
    dsimp only [P] at hc hs ⊢
    erw [closeEval_run_map inj, closeEval_run_map inj]
    exact ⟨congrArg (PMF.map _) hc, fun r s' hrs' =>
      let ⟨⟨r₁, s₁⟩, hr₁, hm⟩ := (PMF.mem_support_map_iff _ _ _).mp hrs'
      (Prod.mk.inj hm).2 ▸ hs r₁ s₁ hr₁⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
      exact ⟨rfl, fun _ _ h => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
        (Machine.closeEval_pure (none, (st, ro)) ▸ h))).2 ▸ hinv⟩
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi, corruptRouter_handle_inl_of_notMem _ _ hi]
      exact heq (.inl (i, x))
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi, corruptRouter_handle_inr_inl_of_mem _ _ hi]
      exact hmap Sum.inl (heq (.inl (i, x)))
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi,
        corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      exact ⟨rfl, fun _ _ h => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
        (Machine.closeEval_pure (Sum.inl none, (st, ro)) ▸ h))).2 ▸ hinv⟩
  · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
    exact hmap Sum.inr (heq (.inr bq))

private theorem repliesFitOn_of_sameState_closeEval_inv
    {ιE α State : Type} {E : ιE → Type}
    (m₂ : Machine OracleSpec.empty E) (init₁ : ProbComp m₂.State)
    (h₁ : (q : ιE) → StateT m₂.State (ProbOracleComp OracleSpec.empty) (E q))
    (iE : WordInterface E) (b L : ℕ) (inv : m₂.State → Prop)
    (heq : ∀ q s, inv s →
      Machine.closeEval ((h₁ q).run s) = Machine.closeEval ((m₂.handle q).run s) ∧
      ∀ r s', (r, s') ∈ (Machine.closeEval ((h₁ q).run s)).support → inv s')
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (s0 : m₂.State) (h0 : inv s0) (sO : State)
    (hfit : RepliesFitOn m₂ WordInterface.empty iE b L oracle prog s0 sO) :
    RepliesFitOn ⟨m₂.State, init₁, h₁⟩ WordInterface.empty iE b L oracle prog s0 sO := by
  induction hfit with
  | pure a st t => exact RepliesFitOn.pure (m := ⟨m₂.State, init₁, h₁⟩) a st t
  | coin next ih => exact RepliesFitOn.coin (m := ⟨m₂.State, init₁, h₁⟩) fun a => ih a h0
  | @query q cont st t fits next ih =>
    obtain ⟨hclose, hinv⟩ := heq q st h0
    refine RepliesFitOn.query (m := ⟨m₂.State, init₁, h₁⟩) (fun x hx => ?_) (fun x hx => ?_)
    · rw [runWith_lowerWith_empty, hclose, ← runWith_lowerWith_empty] at hx
      exact fits x hx
    · have hx' : x ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith WordInterface.empty b ((h₁ q).run st)) t).support := hx
      rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx'
      obtain ⟨⟨r, s'⟩, hrs', hxEq⟩ := hx'
      have hs' : s' = x.1.2 := (Prod.mk.inj (Prod.mk.inj hxEq).1).2
      have hinv' := hinv r s' hrs'
      rw [hs'] at hinv'
      rw [runWith_lowerWith_empty, hclose, ← runWith_lowerWith_empty] at hx
      exact ih x hx hinv'

private theorem runWith_congr_of_inv
    {ιE α S : Type} {E : ιE → Type}
    (o₁ o₂ : (q : ιE) → S → PMF (E q × S)) (inv : S → Prop)
    (hinvStep : ∀ q s r s', inv s → (r, s') ∈ (o₁ q s).support → inv s')
    (heq : ∀ q s, inv s → o₁ q s = o₂ q s)
    (prog : ProbOracleComp E α) (s : S) (hs : inv s) :
    ProbOracleComp.runWith o₁ prog s = ProbOracleComp.runWith o₂ prog s := by
  induction prog generalizing s with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change ProbOracleComp.runWith o₁ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s =
        ProbOracleComp.runWith o₂ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s
      rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ih a s hs
    | inr q =>
      change ProbOracleComp.runWith o₁ (ProbOracleComp.query q >>= cont) s =
        ProbOracleComp.runWith o₂ (ProbOracleComp.query q >>= cont) s
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, heq q s hs]
      exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hrs =>
        ih r s' (hinvStep q s r s' hs ((heq q s hs).symm ▸ hrs))

private theorem exec_roCommitProtocol_eval_eq_clamped
    (saltBits outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) A C Z κ z).eval =
      (exec (roCommitClamped saltBits outBits) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (roCommitProtocol saltBits outBits), exec_dummyAdversary,
    exec_eq_exec_dummy (roCommitClamped saltBits outBits), exec_dummyAdversary]
  have hinit1 : (corruptRouter C (roCommitProtocol saltBits outBits κ C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := κ, cache := [] }) :=
    closeEval_real_init saltBits outBits κ C
  have hinit2 : (corruptRouter C (roCommitClamped saltBits outBits κ C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := κ, cache := [] }) := by
    simp only [corruptRouter, roCommitClamped, compose, Machine.comp, hybridWrap,
      hybridWrapWith, roCommitHybrid, roFixedDyadic, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
  rw [SSP.eval_run_eq_runWith_of_pure_init _ _ hinit1,
    SSP.eval_run_eq_runWith_of_pure_init _ _ hinit2]
  exact congrArg (PMF.map Prod.fst)
    (runWith_congr_of_inv _ _
      (fun s : RealSt => ROCacheInv outBits κ s.2)
      (fun q s r s' hs hrs => (roCommitProtocol_closeEval_eq_clamped saltBits outBits κ C q s.1
        hs).2 r s' hrs)
      (fun q s hs => (roCommitProtocol_closeEval_eq_clamped saltBits outBits κ C q s.1 hs).1)
      (absorbAdversary C A Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] })
      ⟨rfl, fun _ h => False.elim (by cases h)⟩)

private theorem computable_fcomPartyIndex :
    ComputableInPolyTime (fun w => (fcomPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) := by
  have : Finite CommitmentInput := finite_commitmentInput
  have : Finite (Fin 2 × CommitmentInput) := inferInstance
  exact (ComputableInPolyTime.of_finite (encIn := fcomPartyPort.query)
    (encOut := encFinite (Fin 2)) Prod.fst).comp fcomPartyPort.queryDecoder.computableInPolyTime

private theorem protocolCap_roCommitProtocol_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    Computational.ProtocolCap fcomPartyPort roCommitFullNetPort (roCommitProtocol saltBits outBits)
      A C Z := by
  have hclamped := ((roCommitClamped_isPPT hp).corruptRouter
    computable_fcomPartyIndex).replyCapOn_of_cost
    C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary fcomPartyPort roCommitRealNetPort control hAcost C Z hcost)
  obtain ⟨cap, hcap, hfit⟩ := hclamped
  refine ⟨cap, hcap, fun e State oracle sO s0 hs0 => ?_⟩
  have hinit1 : (corruptRouter C (roCommitProtocol saltBits outBits e.secParam C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := e.secParam, cache := [] }) :=
    closeEval_real_init saltBits outBits e.secParam C
  have hinit2 : (corruptRouter C (roCommitClamped saltBits outBits e.secParam C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := e.secParam, cache := [] }) := by
    simp only [corruptRouter, roCommitClamped, compose, Machine.comp, hybridWrap,
      hybridWrapWith, roCommitHybrid, roFixedDyadic, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
  have hs0' : s0 = ((.idle, .waiting), { secParam := e.secParam, cache := [] }) := by
    erw [hinit1, PMF.mem_support_pure_iff] at hs0
    exact hs0
  subst hs0'
  have hs0'' : (((.idle, .waiting), { secParam := e.secParam, cache := [] }) : RealSt) ∈
      (corruptRouter C (roCommitClamped saltBits outBits e.secParam C)).init.eval.support := by
    erw [hinit2, PMF.mem_support_pure_iff]
    rfl
  exact repliesFitOn_of_sameState_closeEval_inv
    (corruptRouter C (roCommitClamped saltBits outBits e.secParam C))
    (corruptRouter C (roCommitProtocol saltBits outBits e.secParam C)).init
    (corruptRouter C (roCommitProtocol saltBits outBits e.secParam C)).handle
    (WordInterface.exec fcomPartyPort roCommitRealNetPort) e.replyBound (cap e)
    (fun s => ROCacheInv outBits e.secParam s.2)
    (fun q s hs => roCommitProtocol_closeEval_eq_clamped saltBits outBits e.secParam C q s.1 hs)
    oracle ((absorbAdversary C A Z) e.secParam e.aux)
    ((.idle, .waiting), { secParam := e.secParam, cache := [] })
    ⟨rfl, fun _ h => False.elim (by cases h)⟩ sO (hfit e State oracle sO _ hs0'')

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment of
polynomially bounded `WordInterface.requestCost`, `roCommitProtocol saltBits outBits` satisfies
full `Computational.ExecCap`. Does not require `SteadyAdversaryAdmissible`. -/
public theorem execCap_roCommitProtocol_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT roCommitRealNetPort control)
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    Computational.ExecCap fcomPartyPort roCommitFullNetPort control
      (roCommitProtocol saltBits outBits) A C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost,
    protocolCap_roCommitProtocol_of_cost hp hAcost C Z hcost⟩

/-! ### `Profile.execCut` concrete/asymptotic witnesses and emulation -/

/-- Concrete `Computational.RuntimeBudget` witness for `roCommitProtocol saltBits outBits` into
`roCommitExecCutRuntimeTarget`, pairing `dummyAdversary` with `roCommitSim saltBits outBits`
for every `ROCommitParamsEfficient` schedule `(saltBits, outBits)`. -/
public theorem roCommit_execCut_dummy_concreteWitness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    Computational.ConcreteWitness
      (roCommitExecCutRuntimeSource saltBits outBits roCommitRealNetPort)
      (roCommitExecCutRuntimeTarget roCommitRealNetPort)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits)
      (fun _ b => b)
      (fun κ b => roCommitConcreteDummyError saltBits outBits κ (2 * b.env.steps)) := by
  have hd := roCommit_dummy_concreteWitness hp
  refine ⟨⟨isPPT_roCommitSim hp, trivial⟩, fun κ b C Z draw hZ => ?_,
    fun κ b C Z draw hZ => ?_⟩
  · refine ⟨execCap_fcom_of_cost (isPPT_roCommitSim hp) C Z hZ.1, ⟨Nat.zero_le _, hZ.2.2⟩⟩
  · exact hd.bound κ b C Z draw
      ⟨Machine.IsPPTFamily.replyCapOn_of_cost
        (Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort).liftAdversary C Z hZ.1, hZ.2⟩

/-- `Profile.execCut`-hardened dummy-adversary witness for `roCommitProtocol saltBits outBits`
against `fcom`. -/
public theorem roCommit_execCut_dummy_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Computational.Witness fcomPartyPort roCommitRealNetPort
      (roCommitExecCutSource roCommitRealNetPort) (roCommitExecCutTarget roCommitRealNetPort)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits) :=
  { eligible := ⟨isPPT_roCommitSim hp, trivial⟩
    carry := fun C Z hZ => ⟨hZ.1, execCap_fcom_of_cost (isPPT_roCommitSim hp) C Z hZ.2⟩
    close := fun C Z hZ =>
      (roCommit_dummy_witness hp hSalt hOut).close C Z
        ⟨hZ.1, Machine.IsPPTFamily.replyCapOn_of_cost
          (Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort).liftAdversary C Z hZ.2⟩ }

/-- `Profile.execCut`-hardened witness lifting `roCommitSim saltBits outBits` via `compSim` to any
`roCommitExecCutSource`-eligible adversary `A`. -/
public theorem roCommit_execCut_admissible_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : (roCommitExecCutSource control).Eligible control A) :
    Computational.Witness fcomPartyPort control
      (roCommitExecCutSource control) (roCommitExecCutTarget control)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      A (compSim (roCommitSim saltBits outBits) A) :=
  { eligible := ⟨isPPT_compSim_roCommitSim hp hA.2, trivial⟩
    carry := fun C Z hZ =>
      ⟨hZ.1, execCap_fcom_of_cost (isPPT_compSim_roCommitSim hp hA.2) C Z hZ.2⟩
    close := fun C Z hZ =>
      (roCommit_admissible_witness hp hSalt hOut control hA).close C Z
        ⟨hZ.1, Machine.IsPPTFamily.replyCapOn_of_cost hA.1.liftAdversary C Z hZ.2⟩ }

/-- Asymptotic uniform strict-PPT `Computational.EmulatesOn` of `fcom.toProtocol` by
`roCommitProtocol saltBits outBits` into `roCommitExecCutTarget`, for every static corruption
set `C : Finset (Fin 2)` and every control port. -/
public theorem roCommit_emulatesOn_execCut_admissible {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control
      (roCommitExecCutSource control) (roCommitExecCutTarget control)
      (roCommitProtocol saltBits outBits) fcom.toProtocol :=
  fun _ hA => ⟨_, roCommit_execCut_admissible_witness hp hSalt hOut control hA⟩

/-! ### Closed untruncated ideal and real execution `IsPPT` output laws -/

/-- Closed untruncated ideal-world execution output PPT law for `fcom.toProtocol` and
`compSim (roCommitSim saltBits outBits) A` under minimal `AdversaryRequestCostBounded`
hypotheses (does not require `SteadyAdversaryAdmissible`). -/
public theorem isPPT_ideal_exec_roCommit_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT roCommitRealNetPort control)
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : Z.IsPPT fcomPartyPort control)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ z := by
  have hcapA : Computational.AdversaryCap fcomPartyPort roCommitRealNetPort control A C Z :=
    Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost
  have hAZ : (absorbAdversary C A Z).IsPPT fcomPartyPort roCommitRealNetPort :=
    hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostAZ := hasPolyRequestCost_absorbAdversary fcomPartyPort roCommitRealNetPort control
    hAcost C Z hcost
  have hcaps := execCap_fcom_of_cost (isPPT_roCommitSim hp) C (absorbAdversary C A Z) hcostAZ
  refine (isPPT_exec_of_reachable computable_fcomPartyIndex fcom_isPPT.toProtocol
    (isPPT_roCommitSim hp) hAZ C hcaps.1 hcaps.2).congr fun κ z => ?_
  rw [exec_compSim]

/-- Closed untruncated ideal-world execution output PPT law under `roCommitExecCutSource`. -/
public theorem isPPT_ideal_exec_roCommit_execCut {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : (roCommitExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : (roCommitExecCutSource control).Tests fcomPartyPort control A C Z) :
    IsPPT encBool fun κ z =>
      exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ z :=
  isPPT_ideal_exec_roCommit_of_cost hp hA.1 hA.2.requestCostBounded C hZ.1 hZ.2

/-- Closed untruncated real-world execution output PPT law for `roCommitProtocol saltBits outBits`
under minimal `AdversaryRequestCostBounded` hypotheses (does not require
`SteadyAdversaryAdmissible`). -/
public theorem isPPT_real_exec_roCommit_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT roCommitRealNetPort control)
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : Z.IsPPT fcomPartyPort control)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    IsPPT encBool fun κ z => exec (roCommitProtocol saltBits outBits) A C Z κ z := by
  have hcapA : Computational.AdversaryCap fcomPartyPort roCommitRealNetPort control A C Z :=
    Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost
  have hcostAZ := hasPolyRequestCost_absorbAdversary fcomPartyPort roCommitRealNetPort control
    hAcost C Z hcost
  have hcapC := ((roCommitClamped_isPPT hp).corruptRouter
    computable_fcomPartyIndex).replyCapOn_of_cost C (absorbAdversary C A Z) hcostAZ
  refine ((hZ.absorbAdversary_of_reachable hA C hcapA).isPPT_run_of_reachable
    ((roCommitClamped_isPPT hp).corruptRouter computable_fcomPartyIndex) C hcapC).congr
    fun κ z => ?_
  symm
  rw [exec_roCommitProtocol_eval_eq_clamped saltBits outBits A C Z κ z,
    exec_eq_exec_dummy (roCommitClamped saltBits outBits) A C Z κ z, exec_dummyAdversary]

/-- Closed untruncated real-world execution output PPT law under `roCommitExecCutSource`. -/
public theorem isPPT_real_exec_roCommit_execCut {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : (roCommitExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : (roCommitExecCutSource control).Tests fcomPartyPort control A C Z) :
    IsPPT encBool fun κ z => exec (roCommitProtocol saltBits outBits) A C Z κ z :=
  isPPT_real_exec_roCommit_of_cost hp hA.1 hA.2.requestCostBounded C hZ.1 hZ.2

end Cslib.Crypto.Protocols.UC
