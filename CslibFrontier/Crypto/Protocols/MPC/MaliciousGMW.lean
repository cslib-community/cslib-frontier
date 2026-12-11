/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.ActiveSeparation
public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.HybridModel
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind

/-!
# `(F_CT, F_Com, F_ZK, Ω)`-Hybrid Malicious MPC Compiler

This module proves correctness, exact and statistical malicious-with-abort security, and concrete
active-separation results for the `(F_CT, F_Com, F_ZK, Ω)`-hybrid compiler `gmwCompile`,
transforming any semi-honest `m`-party protocol `Protocol m spec sc In Coins Out` (from
`CslibFrontier.Crypto.Protocols.MPC.Basic`) into a maliciously secure protocol with abort
(`Cslib.Crypto.Protocols.MPC.Malicious`) as a hybrid-model step motivated by
[GoldreichMicaliWigderson1987] and [Goldreich2004].

## Main definitions

- `simSteps`, `simPhase23`, `GmwSimState`, `gmwMaliciousSim`: explicit ideal `AbortSimulator`
  constructed from any semi-honest coalition simulator `S_sh` and active adversary `A` (extracting
  committed inputs `x_C` from `F_Com`, programming uniform coins `r_C` from `F_CT` via `S_sh`,
  emulating `F_ZK` locally against `(x_C, r_C, recv_C)`, and aborting on any failed proof or `⊥`).

## Main results

- `gmwCompile_correct`, `gmwCompile_correct_delivered`, `gmwCompile_correct_empty`: honest
  execution of `gmwCompile proto` never aborts and matches `proto.evalWith W x`'s output
  distribution identically.
- `realSteps_eq_evalWith_bind_simSteps`: round-by-round commutation theorem factoring Phase-3
  `F_ZK`-enforced execution into honest `steps.evalWith W` followed by `simSteps` on `C`'s view.
- `gmwCompile_malicious_secure`, `gmwCompile_malicious_secure_le`,
  `gmwCompile_perfectMaliciousSecureWithAbort`: exact `PMF` equality
  `realHybridExec (gmwCompile proto) W C A x = idealWithAbort fOpt C (gmwMaliciousSim ...) x` for
  any `PerfectSemiHonestPrivate` (or threshold `PerfectSemiHonestPrivateLe`) protocol.
- `gmwCompile_malicious_secure_stat`, `gmwCompile_malicious_secure_stat_le`,
  `gmwCompile_malicious_advantage_le`: `ε_sh`-statistical `CloseTo` and distinguishing-advantage
  security bounds for `StatisticallySemiHonestPrivate` protocols.
- `gmwCompile_twoPartyMul_malicious_secure`, `gmwCompile_multiPartyMul_malicious_secure`: direct
  instantiations on `twoPartyMulProtocol` (Goldreich Vol. 2 Construction 7.3.7) and
  `multiPartyMulProtocol m` (Construction 7.5.8) from CslibFrontier.Crypto.Protocols.MPC.SharedMul.
- `gmwCompile_activeSeparation_fix`: concrete 2-party AND-gate separation showing active
  OT-input-flipping achieves distinguishing advantage `1` against uncompiled `twoPartyAndProtocol`,
  whereas `gmwCompile twoPartyAndProtocol` and `gmwCompile twoPartyMulProtocol` achieve
  distinguishing advantage `0` against every active adversary.

## Scope

* Operates in the idealized `(F_CT, F_Com, F_ZK, Ω)`-hybrid model without compiling `F_CT`,
  `F_Com`, or `F_ZK` down to oblivious transfer or certifying polynomial-time simulation.
* Citations to [GoldreichMicaliWigderson1987] rest on DOI metadata only; internal theorem or page
  numbers of the conference proceedings are not claimed.

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to play ANY mental game*, Proceedings of the
  19th Annual ACM Symposium on Theory of Computing (STOC '87), pp. 218–229, ACM (1987),
  doi:10.1145/28395.28420 [GoldreichMicaliWigderson1987].
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press (2004), Section 7.3.3 (Construction 7.3.7) and Section 7.5.2.2 (Construction 7.5.8, via
  CslibFrontier.Crypto.Protocols.MPC.SharedMul), doi:10.1017/CBO9780511721656 [Goldreich2004].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Phase-3 Simulator Emulation (`simSteps`) and Compiled Simulator (`gmwMaliciousSim`) -/

/-- Simulator-side Phase-3 emulation of an active adversary's `RoundStrategy` using ONLY the
corrupted coalition `C`'s committed inputs `x'C`, coins `rC`, state reconstructors `reconC`, and
received transcript `recvC` (never touching any honest party's private inputs or coins).
Returns `(completed, advOut)` where `completed = false` marks an immediate abort. -/
@[expose] noncomputable def simSteps {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (steps : Steps State Out sc)
    (x'C : (i : C) → In i.val) (rC : (i : C) → Coins i.val)
    (reconC : (i : C) → In i.val → Coins i.val → State i.val)
    (recvC : (i : C) → sc.Received i.val)
    (strat : RoundStrategy In Coins C AdvOut sc StA) (stA : StA) :
    PMF (Bool × AdvOut) :=
  match steps, strat with
  | .done _, .done finish =>
    (finish stA).map fun ⟨finOk, a⟩ => (allCorruptTrue C finOk, a)
  | .message (sender := sender) send next, .message act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let okStep : Bool :=
        if allCorruptTrue C cont then
          if hs : sender ∈ C then
            match cand hs with
            | none => false
            | some (msg, wx, wr) =>
              fZKCheckLocal (x'C ⟨sender, hs⟩) (rC ⟨sender, hs⟩) (reconC ⟨sender, hs⟩)
                send msg wx wr
          else true
        else false
      if okStep then
        (recvA stMid (fun i => (recvC i).1)).bind fun stNext =>
          simSteps next x'C rC (fun i xi ri => (reconC i xi ri, (recvC i).1))
            (fun i => (recvC i).2) nextStrat stNext
      else
        (onAbort stMid).map (false, ·)
  | .oracle (op := op) (parties := parties) query next, .oracle act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      let slotOk (s : Fin (spec.arity op)) : Bool :=
        if hs : parties s ∈ C then
          match cand s hs with
          | none => false
          | some (q, wx, wr) =>
            fZKCheckLocal (x'C ⟨parties s, hs⟩) (rC ⟨parties s, hs⟩)
              (reconC ⟨parties s, hs⟩) (query s) q wx wr
        else true
      if allCorruptTrue C cont = true ∧ ∀ s, slotOk s = true then
        (recvA stMid (fun i => (recvC i).1)).bind fun stNext =>
          simSteps next x'C rC (fun i xi ri => (reconC i xi ri, (recvC i).1))
            (fun i => (recvC i).2) nextStrat stNext
      else
        (onAbort stMid).map (false, ·)

@[simp]
theorem simSteps_done {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {C : Finset (Fin m)} {AdvOut StA : Type}
    (output : (i : Fin m) → State i → Out i)
    (x'C : (i : C) → In i.val) (rC : (i : C) → Coins i.val)
    (reconC : (i : C) → In i.val → Coins i.val → State i.val)
    (recvC : (i : C) → Schedule.Received ([] : Schedule m spec) i.val)
    (finish : StA → PMF (((i : C) → Bool) × AdvOut)) (stA : StA) :
    simSteps (Steps.done (spec := spec) output) x'C rC reconC recvC
        (RoundStrategy.done finish) stA =
      (finish stA).map fun ⟨finOk, a⟩ => (allCorruptTrue C finOk, a) := rfl

@[simp]
theorem simSteps_message {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type}
    {sc : Schedule m spec} {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (send : State sender → Msg)
    (next :
      Steps (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i)
        Out sc)
    (x'C : (i : C) → In i.val) (rC : (i : C) → Coins i.val)
    (reconC : (i : C) → In i.val → Coins i.val → State i.val)
    (recvC : (i : C) → Schedule.Received (Round.message (spec := spec) sender receiver Msg :: sc)
      i.val)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((sender ∈ C) → Option (Msg × In sender × Coins sender)) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid →
      ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) → PMF StNext)
    (nextStrat : RoundStrategy In Coins C AdvOut sc StNext) (stA : StA) :
    simSteps (Steps.message send next) x'C rC reconC recvC
        (RoundStrategy.message act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let okStep : Bool :=
          if allCorruptTrue C cont then
            if hs : sender ∈ C then
              match cand hs with
              | none => false
              | some (msg, wx, wr) =>
                fZKCheckLocal (x'C ⟨sender, hs⟩) (rC ⟨sender, hs⟩) (reconC ⟨sender, hs⟩)
                  send msg wx wr
            else true
          else false
        if okStep then
          (recvA stMid (fun i => (recvC i).1)).bind fun stNext =>
            simSteps next x'C rC (fun i xi ri => (reconC i xi ri, (recvC i).1))
              (fun i => (recvC i).2) nextStrat stNext
        else
          (onAbort stMid).map (false, ·) := rfl

@[simp]
theorem simSteps_oracle {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (x'C : (i : C) → In i.val) (rC : (i : C) → Coins i.val)
    (reconC : (i : C) → In i.val → Coins i.val → State i.val)
    (recvC : (i : C) → Schedule.Received (Round.oracle op parties :: sc) i.val)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((s : Fin (spec.arity op)) → (parties s ∈ C) →
          Option (spec.Query op s × In (parties s) × Coins (parties s))) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
    (nextStrat : RoundStrategy In Coins C AdvOut sc StNext) (stA : StA) :
    simSteps (Steps.oracle query next) x'C rC reconC recvC
        (RoundStrategy.oracle act onAbort recvA nextStrat) stA =
      (act stA).bind fun ⟨cont, cand, stMid⟩ =>
        let slotOk (s : Fin (spec.arity op)) : Bool :=
          if hs : parties s ∈ C then
            match cand s hs with
            | none => false
            | some (q, wx, wr) =>
              fZKCheckLocal (x'C ⟨parties s, hs⟩) (rC ⟨parties s, hs⟩)
                (reconC ⟨parties s, hs⟩) (query s) q wx wr
          else true
        if allCorruptTrue C cont = true ∧ ∀ s, slotOk s = true then
          (recvA stMid (fun i => (recvC i).1)).bind fun stNext =>
            simSteps next x'C rC (fun i xi ri => (reconC i xi ri, (recvC i).1))
              (fun i => (recvC i).2) nextStrat stNext
        else
          (onAbort stMid).map (false, ·) := rfl

/-- When `C = ∅` (all parties honest), `simSteps` never aborts: every supported `(ok, a)` has
`ok = true`. -/
theorem simSteps_ok_of_empty {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec} {AdvOut StA : Type}
    (steps : Steps State Out sc)
    (x'C : (i : (∅ : Finset (Fin m))) → In i.val)
    (rC : (i : (∅ : Finset (Fin m))) → Coins i.val)
    (reconC : (i : (∅ : Finset (Fin m))) → In i.val → Coins i.val → State i.val)
    (recvC : (i : (∅ : Finset (Fin m))) → sc.Received i.val)
    (strat : RoundStrategy In Coins (∅ : Finset (Fin m)) AdvOut sc StA) (stA : StA)
    {p : Bool × AdvOut} (hp : p ∈ (simSteps steps x'C rC reconC recvC strat stA).support) :
    p.1 = true := by
  induction steps generalizing StA with
  | done output =>
    cases strat with
    | done finish =>
      simp only [simSteps_done, PMF.mem_support_map_iff] at hp
      rcases hp with ⟨⟨finOk, a⟩, _, rfl⟩
      exact allCorruptTrue_empty finOk
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      simp only [simSteps_message, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨⟨cont, cand, stMid⟩, _, hp⟩
      simp only [allCorruptTrue_empty, Finset.notMem_empty, ↓reduceDIte, ↓reduceIte,
        PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨stNext, _, hp⟩
      exact ih _ _ nextStrat stNext hp
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      simp only [simSteps_oracle, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨⟨cont, cand, stMid⟩, _, hp⟩
      simp only [allCorruptTrue_empty, Finset.notMem_empty, ↓reduceDIte, implies_true, and_self,
        ↓reduceIte, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨stNext, _, hp⟩
      exact ih _ _ nextStrat stNext hp

/-- Simulator-side emulation of Phase 2 (`F_CT`) and Phase 3 (`F_ZK` + `Ω`) given `A`'s Phase-1
state `st1`, extracted coalition inputs `x'C`, and simulated coalition views `vC`. -/
@[expose] noncomputable def simPhase23 {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (st1 : A.State1) (x'C : (i : C) → In i.val)
    (vC : (i : C) → PartyView In Coins sc i.val) : PMF (Bool × AdvOut) :=
  (A.phase2CoinToss st1 (fun i => (vC i).coins)).bind fun ⟨ok2, st2⟩ =>
    if allCorruptTrue C ok2 then
      simSteps proto.steps x'C (fun i => (vC i).coins) (fun _ xi ri => (xi, ri))
        (fun i => (vC i).received) A.phase3 st2
    else
      (A.onAbort2 st2).map (false, ·)

/-- When `C = ∅`, `simPhase23` never aborts. -/
theorem simPhase23_ok_of_empty {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    {AdvOut : Type} (A : ActiveAdversary proto (∅ : Finset (Fin m)) AdvOut)
    (st1 : A.State1) (x'C : (i : (∅ : Finset (Fin m))) → In i.val)
    (vC : (i : (∅ : Finset (Fin m))) → PartyView In Coins sc i.val)
    {p : Bool × AdvOut} (hp : p ∈ (simPhase23 proto ∅ A st1 x'C vC).support) :
    p.1 = true := by
  simp only [simPhase23, PMF.mem_support_bind_iff, allCorruptTrue_empty, ↓reduceIte] at hp
  rcases hp with ⟨⟨_, st2⟩, _, hp⟩
  exact simSteps_ok_of_empty proto.steps x'C _ _ _ A.phase3 st2 hp

/-- Internal state carried between `chooseInput` and `decideDelivery` in `gmwMaliciousSim`. -/
inductive GmwSimState {m : ℕ} {In : Fin m → Type} (C : Finset (Fin m)) (State1 : Type) where
  /-- Adversary aborted during Phase 1 (`F_Com`). -/
  | aborted1 (st1 : State1)
  /-- Adversary committed effective inputs `x'C` in Phase 1 (`F_Com`). -/
  | committed (x'C : (i : C) → In i.val) (st1 : State1)

/-- **Compiled GMW Ideal Simulator (`gmwMaliciousSim`)**: given a semi-honest simulator `S_sh`
for `proto` and an active adversary `A` controlling `C`, builds an `AbortSimulator` that:
1. runs `A.phase1Commit` to extract effective coalition inputs `x'C` (submitting `none` if `A`
   aborts in `F_Com`),
2. queries the ideal functionality `f` to obtain `y_C`,
3. invokes `S_sh C x'C y_C` to sample simulated coalition views `v_C`,
4. feeds `(v_C i).coins` into `F_CT` and `(v_C i).received` into `simSteps`, aborting honest
   delivery iff `A` aborts or fails any `F_ZK` proof. -/
@[expose] noncomputable def gmwMaliciousSim {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut) :
    AbortSimulator (Fin m) In Out C AdvOut where
  State := GmwSimState C A.State1
  chooseInput xC :=
    (A.phase1Commit xC).map fun ⟨comC, st1⟩ =>
      if hcom : ∀ i : C, (comC i).isSome then
        let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
        (fun i => some (x'C i), .committed x'C st1)
      else
        (fun _ => none, .aborted1 st1)
  decideDelivery st yC :=
    match st with
    | .aborted1 st1 => (A.onAbort1 st1).map fun a => (fun _ _ => false, a)
    | .committed x'C st1 =>
      (ProbComp.eval (S_sh C x'C yC)).bind fun vC =>
        (simPhase23 proto C A st1 x'C vC).map fun ⟨ok, a⟩ => (fun _ _ => ok, a)

/-! ### Master Phase-3 Commutation Lemma (`realSteps_eq_evalWith_bind_simSteps`) -/

private theorem message_round_comm {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type}
    {sc : Schedule m spec} {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (send : State sender → Msg)
    (next :
      Steps (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i)
        Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((sender ∈ C) → Option (Msg × In sender × Coins sender)) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid →
      ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) → PMF StNext)
    (nextStrat : RoundStrategy In Coins C AdvOut sc StNext) (stA : StA)
    (ih : ∀ (recon' : (i : Fin m) → In i → Coins i →
        State i × (Round.message (spec := spec) sender receiver Msg).Received i) (stNext : StNext),
      realSteps next W comX comR recon' nextStrat stNext =
        (next.evalWith W (fun i => recon' i (comX i) (comR i))).bind fun r_tail =>
          (simSteps next (C.restrict comX) (C.restrict comR) (fun i => recon' i.val)
              (fun i => r_tail i.val) nextStrat stNext).map fun ⟨ok, a⟩ =>
            ⟨fun i _ =>
              if ok then some (next.outputAt i (recon' i (comX i) (comR i)) (r_tail i)) else none,
              a⟩) :
    realSteps (Steps.message send next) W comX comR recon
        (RoundStrategy.message act onAbort recvA nextStrat) stA =
      ((Steps.message send next).evalWith W (fun i => recon i (comX i) (comR i))).bind fun recv =>
        (simSteps (Steps.message send next) (C.restrict comX) (C.restrict comR)
            (fun i => recon i.val) (fun i => recv i.val)
            (RoundStrategy.message act onAbort recvA nextStrat) stA).map fun ⟨ok, a⟩ =>
          ⟨fun i _ =>
            if ok then some ((Steps.message send next).outputAt i
              (recon i (comX i) (comR i)) (recv i)) else none, a⟩ := by
  let r_hon := Round.deliverMessage (spec := spec) (sender := sender) (receiver := receiver)
    (send (recon sender (comX sender) (comR sender)))
  let recon' := fun i xi ri => (recon i xi ri, r_hon i)
  rw [realSteps_message, Steps.evalWith_message, PMF.bind_map]
  simp only [Function.comp_def, simSteps_message, PMF.map_bind]
  rw [PMF.bind_comm (next.evalWith W (fun i => recon' i (comX i) (comR i))) (act stA)]
  refine congrArg (PMF.bind (act stA)) (funext fun ⟨cont, cand, stMid⟩ => ?_)
  dsimp only
  by_cases hcont : allCorruptTrue C cont = true
  · simp only [hcont, ↓reduceIte]
    by_cases hs : sender ∈ C
    · simp only [hs, ↓reduceDIte]
      cases hcand : cand hs with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def, PMF.bind_const]
      | some triple =>
        rcases triple with ⟨msg, wx, wr⟩
        have hzkEq := fZKProveVerify_eq_local
          (comX := ⟨fun i => some (comX i)⟩) (comR := ⟨comR⟩) (i := sender)
          rfl rfl (recon sender) send msg wx wr
        by_cases hzk :
            fZKCheckLocal (comX sender) (comR sender) (recon sender) send msg wx wr = true
        · have hzk' : fZKProveVerify ⟨fun i => some (comX i)⟩ ⟨comR⟩ sender (recon sender) send
              msg wx wr = true := hzkEq.trans hzk
          have hmsg : msg = send (recon sender (comX sender) (comR sender)) :=
            fZKProveVerify_sound rfl rfl hzk'
          subst hmsg
          simp only [Finset.restrict, hzk', hzk, ↓reduceIte, PMF.map_bind]
          rw [PMF.bind_comm (next.evalWith W (fun i => recon' i (comX i) (comR i)))
            (recvA stMid fun i => r_hon i.val)]
          refine congrArg (PMF.bind (recvA stMid fun i => r_hon i.val)) (funext fun stNext => ?_)
          exact ih recon' stNext
        · have hzk' : fZKProveVerify ⟨fun i => some (comX i)⟩ ⟨comR⟩ sender (recon sender) send
              msg wx wr = false := hzkEq.trans (Bool.eq_false_iff.mpr hzk)
          simp only [Finset.restrict, hzk', hzk, Bool.false_eq_true, ↓reduceIte, PMF.map_comp,
            Function.comp_def, PMF.bind_const]
    · simp only [hs, ↓reduceDIte, ↓reduceIte, PMF.map_bind]
      rw [PMF.bind_comm (next.evalWith W (fun i => recon' i (comX i) (comR i)))
        (recvA stMid fun i => r_hon i.val)]
      refine congrArg (PMF.bind (recvA stMid fun i => r_hon i.val)) (funext fun stNext => ?_)
      exact ih recon' stNext
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def,
      PMF.bind_const]

private theorem oracle_slot_equiv {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {C : Finset (Fin m)}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (cand : (s : Fin (spec.arity op)) → (parties s ∈ C) →
      Option (spec.Query op s × In (parties s) × Coins (parties s)))
    (s : Fin (spec.arity op)) :
    let slotCheck : Option (spec.Query op s) :=
      if hs : parties s ∈ C then
        match cand s hs with
        | none => none
        | some (q, wx, wr) =>
          if fZKProveVerify ⟨fun i => some (comX i)⟩ ⟨comR⟩ (parties s) (recon (parties s))
              (query s) q wx wr then some q else none
      else some (query s (recon (parties s) (comX (parties s)) (comR (parties s))))
    let slotOk : Bool :=
      if hs : parties s ∈ C then
        match cand s hs with
        | none => false
        | some (q, wx, wr) =>
          fZKCheckLocal (comX (parties s)) (comR (parties s)) (recon (parties s))
            (query s) q wx wr
      else true
    slotCheck.isSome = slotOk ∧
      (∀ h : slotCheck.isSome,
        slotCheck.get h = query s (recon (parties s) (comX (parties s)) (comR (parties s)))) := by
  dsimp only
  by_cases hs : parties s ∈ C
  · refine ⟨?_, fun h => ?_⟩
    · simp only [hs, ↓reduceDIte]
      cases cand s hs with
      | none => rfl
      | some triple =>
        rcases triple with ⟨q, wx, wr⟩
        dsimp only
        have hzkEq := fZKProveVerify_eq_local
          (comX := ⟨fun i => some (comX i)⟩) (comR := ⟨comR⟩) (i := parties s)
          rfl rfl (recon (parties s)) (query s) q wx wr
        rw [hzkEq]
        cases fZKCheckLocal (comX (parties s)) (comR (parties s)) (recon (parties s))
          (query s) q wx wr <;> rfl
    · have hget := (Option.some_get h).trans (dite_eq_left hs)
      cases hcand : cand s hs with
      | none => simp [hcand] at hget
      | some triple =>
        rcases triple with ⟨q, wx, wr⟩
        rw [hcand] at hget
        dsimp only at hget
        by_cases hzk : fZKProveVerify ⟨fun i => some (comX i)⟩ ⟨comR⟩ (parties s)
            (recon (parties s)) (query s) q wx wr = true
        · rw [ite_eq_left hzk] at hget
          exact (Option.some.inj hget).trans (fZKProveVerify_sound rfl rfl hzk)
        · rw [ite_eq_right hzk] at hget
          cases hget
  · simp [hs]

private theorem oracle_cond_iff {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {C : Finset (Fin m)}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (cont : (i : C) → Bool)
    (cand : (s : Fin (spec.arity op)) → (parties s ∈ C) →
      Option (spec.Query op s × In (parties s) × Coins (parties s))) :
    (allCorruptTrue C cont = true ∧ ∀ s, (if hs : parties s ∈ C then
        match cand s hs with
        | none => none
        | some (q, wx, wr) =>
          if fZKProveVerify ⟨fun i => some (comX i)⟩ ⟨comR⟩ (parties s) (recon (parties s))
              (query s) q wx wr then some q else none
      else some (query s (recon (parties s) (comX (parties s)) (comR (parties s))))).isSome =
        true) ↔
      (allCorruptTrue C cont = true ∧ ∀ s, (if hs : parties s ∈ C then
        match cand s hs with
        | none => false
        | some (q, wx, wr) =>
          fZKCheckLocal (comX (parties s)) (comR (parties s)) (recon (parties s))
            (query s) q wx wr
      else true) = true) :=
  and_congr_right fun _ => forall_congr' fun s => by
    rw [(oracle_slot_equiv query comX comR recon cand s).1]

private theorem oracle_round_comm {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA →
      PMF (((i : C) → Bool) ×
        ((s : Fin (spec.arity op)) → (parties s ∈ C) →
          Option (spec.Query op s × In (parties s) × Coins (parties s))) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
    (nextStrat : RoundStrategy In Coins C AdvOut sc StNext) (stA : StA)
    (ih : ∀ (recon' : (i : Fin m) → In i → Coins i →
        State i × (Round.oracle op parties).Received i) (stNext : StNext),
      realSteps next W comX comR recon' nextStrat stNext =
        (next.evalWith W (fun i => recon' i (comX i) (comR i))).bind fun r_tail =>
          (simSteps next (C.restrict comX) (C.restrict comR) (fun i => recon' i.val)
              (fun i => r_tail i.val) nextStrat stNext).map fun ⟨ok, a⟩ =>
            ⟨fun i _ =>
              if ok then some (next.outputAt i (recon' i (comX i) (comR i)) (r_tail i)) else none,
              a⟩) :
    realSteps (Steps.oracle query next) W comX comR recon
        (RoundStrategy.oracle act onAbort recvA nextStrat) stA =
      ((Steps.oracle query next).evalWith W (fun i => recon i (comX i) (comR i))).bind fun recv =>
        (simSteps (Steps.oracle query next) (C.restrict comX) (C.restrict comR)
            (fun i => recon i.val) (fun i => recv i.val)
            (RoundStrategy.oracle act onAbort recvA nextStrat) stA).map fun ⟨ok, a⟩ =>
          ⟨fun i _ =>
            if ok then some ((Steps.oracle query next).outputAt i
              (recon i (comX i) (comR i)) (recv i)) else none, a⟩ := by
  let qHon : (s : Fin (spec.arity op)) → spec.Query op s :=
    fun s => query s (recon (parties s) (comX (parties s)) (comR (parties s)))
  rw [realSteps_oracle, Steps.evalWith_oracle, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, simSteps_oracle, PMF.map_bind]
  trans ((act stA).bind fun p =>
      (ProbComp.eval (W op qHon)).bind fun ans =>
        (next.evalWith W (fun i => (recon i (comX i) (comR i),
          Round.deliverOracle parties ans i))).bind fun r_tail =>
          let slotOk (s : Fin (spec.arity op)) : Bool :=
            if hs : parties s ∈ C then
              match p.2.1 s hs with
              | none => false
              | some (q, wx, wr) =>
                fZKCheckLocal (comX (parties s)) (comR (parties s)) (recon (parties s))
                  (query s) q wx wr
            else true
          (if allCorruptTrue C p.1 = true ∧ ∀ s, slotOk s = true then
            (recvA p.2.2 fun i => Round.deliverOracle parties ans i.val).bind fun stNext =>
              simSteps next (C.restrict comX) (C.restrict comR)
                (fun i xi ri => (recon i.val xi ri, Round.deliverOracle parties ans i.val))
                (fun i => r_tail i.val) nextStrat stNext
          else (onAbort p.2.2).map (false, ·)).map fun ⟨ok, a⟩ =>
            ⟨fun i _ => if ok then some (next.outputAt i (recon i (comX i) (comR i),
              Round.deliverOracle parties ans i) (r_tail i)) else none, a⟩)
  · refine congrArg (PMF.bind (act stA)) (funext fun ⟨cont, cand, stMid⟩ => ?_)
    dsimp only
    have heqSlot := fun s => oracle_slot_equiv query comX comR recon cand s
    have hiff := oracle_cond_iff query comX comR recon cont cand
    split_ifs with hcond hcond2 hcond3
    · have hqEq : (fun s => Option.get _ (hcond.2 s)) = qHon :=
        funext fun s => (heqSlot s).2 (hcond.2 s)
      rw [hqEq]
      refine congrArg (PMF.bind (ProbComp.eval (W op qHon))) (funext fun ans => ?_)
      let r_head := Round.deliverOracle parties ans
      let recon' := fun i xi ri => (recon i xi ri, r_head i)
      simp only [PMF.map_bind]
      rw [PMF.bind_comm (next.evalWith W (fun i => recon' i (comX i) (comR i)))
        (recvA stMid fun i => r_head i.val)]
      refine congrArg (PMF.bind (recvA stMid fun i => r_head i.val)) (funext fun stNext => ?_)
      exact ih recon' stNext
    · exact absurd (hiff.mp hcond) hcond2
    · exact absurd (hiff.mpr hcond3) hcond
    · simp only [PMF.map_comp, Function.comp_def, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  · rw [PMF.bind_comm (act stA) (ProbComp.eval (W op qHon))]
    refine congrArg (PMF.bind (ProbComp.eval (W op qHon))) (funext fun ans => ?_)
    exact PMF.bind_comm (act stA) _ _

/-- **Master Commutation Theorem**: Phase-3 real execution of `gmwCompile` in the
`(F_CT, F_Com, F_ZK, Ω)`-hybrid model factors identically as honest `steps.evalWith W` on
`(comX, comR)` followed by simulator-side `simSteps` running solely on coalition `C`'s view. -/
theorem realSteps_eq_evalWith_bind_simSteps {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (steps : Steps State Out sc) (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : RoundStrategy In Coins C AdvOut sc StA) (stA : StA) :
    realSteps steps W comX comR recon strat stA =
      (steps.evalWith W (fun i => recon i (comX i) (comR i))).bind fun recv =>
        (simSteps steps (C.restrict comX) (C.restrict comR) (fun i => recon i.val)
            (fun i => recv i.val) strat stA).map fun ⟨ok, a⟩ =>
          ⟨fun i _ =>
            if ok then some (steps.outputAt i (recon i (comX i) (comR i)) (recv i)) else none,
            a⟩ := by
  induction steps generalizing StA with
  | done output =>
    cases strat with
    | done finish =>
      simp [Steps.outputAt, PMF.map_comp, Function.comp_def]
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      exact message_round_comm send next W comX comR recon act onAbort recvA nextStrat stA
        (fun recon' stNext => ih recon' nextStrat stNext)
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      exact oracle_round_comm query next W comX comR recon act onAbort recvA nextStrat stA
        (fun recon' stNext => ih recon' nextStrat stNext)

/-! ### Phase 1–3 Factorization Helpers -/

/-- Phase 2 + Phase 3 postprocessing kernel `K(vC, y)` shared identically by `realHybridExec` and
`idealWithAbort (gmwMaliciousSim ...)`. -/
private noncomputable def phase23Kernel {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (st1 : A.State1) (x'C : (i : C) → In i.val)
    (p : ((i : C) → PartyView In Coins sc i.val) × ((i : Fin m) → Out i)) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (simPhase23 proto C A st1 x'C p.1).map fun ⟨ok, a⟩ =>
    ⟨fun i _ => if ok then some (p.2 i) else none, a⟩

private theorem realHybridExec_eq_bind_realJoint {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    realHybridExec (gmwCompile proto) W C A x =
      (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (proto.realJoint W C (patchInput C x x'C)).bind (phase23Kernel proto C A st1 x'C)
        else
          (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩ := by
  dsimp only [realHybridExec, gmwCompile]
  refine congrArg (PMF.bind (A.phase1Commit (C.restrict x))) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
    let x' : (i : Fin m) → In i := patchInput C x x'C
    rw [fCTSample, PMF.bind_map, Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.bind_map]
    dsimp only [Function.comp_def, phase23Kernel, simPhase23, Prod.map, Finset.restrict]
    simp_rw [PMF.map_bind]
    rw [PMF.bind_comm (proto.steps.evalWith W fun i => (x' i, r i))
      (A.phase2CoinToss st1 fun i => r i.val)]
    refine congrArg (PMF.bind (A.phase2CoinToss st1 fun i => r i.val))
      (funext fun ⟨ok2, st2⟩ => ?_)
    dsimp only
    by_cases hok2 : allCorruptTrue C ok2 = true
    · simp only [hok2, ↓reduceIte]
      rw [realSteps_eq_evalWith_bind_simSteps proto.steps W x' r (fun _ xi ri => (xi, ri))
        A.phase3 st2]
      refine congrArg (PMF.bind _) (funext fun recv => ?_)
      have hres : C.restrict x' = x'C := restrict_patchInput C x x'C
      simp only [hres, Protocol.outputOfView]
      rfl
    · simp only [hok2, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def,
        PMF.bind_const]
  · rw [dite_eq_right hcom, dite_eq_right hcom]

private theorem idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x =
      (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (ProbComp.eval (idealJoint f C (S_sh C) (patchInput C x x'C))).bind
            (phase23Kernel proto C A st1 x'C)
        else
          (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩ := by
  dsimp only [idealWithAbort, gmwMaliciousSim]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind (A.phase1Commit (C.restrict x))) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only [Function.comp_def]
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
    let x' : (i : Fin m) → In i := patchInput C x x'C
    dsimp only
    rw [patchOptInput_some_patchInput, hfOpt x', eval_idealJoint, PMF.bind_bind]
    refine congrArg (PMF.bind (ProbComp.eval (f x'))) (funext fun y => ?_)
    rw [PMF.bind_map, PMF.map_bind, restrict_patchInput C x x'C]
    refine congrArg (PMF.bind (ProbComp.eval (S_sh C x'C (C.restrict y)))) (funext fun vC => ?_)
    dsimp only [phase23Kernel, Function.comp_def]
    rw [PMF.map_comp]
    refine PMF.map_congr_on_support (simPhase23 proto C A st1 x'C vC) _ _ fun p hp => ?_
    rcases p with ⟨ok, a⟩
    refine ExecutionOutcome.ext (funext fun i => funext fun hi => ?_) rfl
    by_cases hne : C.Nonempty
    · simp [hne]
    · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have hok : ok = true := simPhase23_ok_of_empty proto A st1 x'C vC hp
      simp [hne, hok]
  · rw [dite_eq_right hcom, dite_eq_right hcom]
    dsimp only
    have hne : C.Nonempty := by
      by_contra h
      have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      exact hcom fun i => (Finset.notMem_empty i.val (he ▸ i.property)).elim
    simp only [PMF.map_comp, Function.comp_def, hne, ↓reduceIte, Bool.false_eq_true,
      PMF.bind_const]

/-! ### Headline Theorem 1: Honest Correctness of `gmwCompile` -/

/-- **Honest Correctness (`gmwCompile_correct`)**: under honest execution (`honestAdversary`),
`gmwCompile proto` never aborts and produces the exact same output distribution as `proto`. -/
theorem gmwCompile_correct {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) (x : (i : Fin m) → In i) :
    realHybridExec (gmwCompile proto) W C (honestAdversary proto C) x =
      (proto.evalWith W x).map fun r => ⟨fun i _ => some (r.2 i), ()⟩ := by
  dsimp only [realHybridExec, gmwCompile, honestAdversary]
  rw [PMF.pure_bind]
  dsimp only
  have hcom : ∀ i : C, (some (C.restrict x i)).isSome := fun _ => rfl
  rw [dite_eq_left hcom, fCTSample, PMF.bind_map, Protocol.evalWith_eq, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_def]
  rw [PMF.pure_bind]
  dsimp only
  have hall : allCorruptTrue C (fun _ => true) = true := by simp [allCorruptTrue]
  simp only [Option.get_some]
  rw [ite_eq_left hall, show patchInput C x (C.restrict x) = x from patchInput_restrict C x]
  have hst : (fun i : C => (C.restrict x i, r i.val, (C.restrict x i, r i.val))) =
      fun i : C => (x i.val, r i.val, (x i.val, r i.val)) := rfl
  rw [hst, realSteps_honestRoundStrategy proto.steps W C x r (fun _ xi ri => (xi, ri)),
    PMF.map_comp]
  rfl

/-- Honest execution of `gmwCompile proto` never aborts (`Delivered` on the entire support). -/
theorem gmwCompile_correct_delivered {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) (x : (i : Fin m) → In i)
    {o : ExecutionOutcome (Fin m) Out C Unit}
    (ho : o ∈ (realHybridExec (gmwCompile proto) W C (honestAdversary proto C) x).support) :
    o.Delivered := by
  rw [gmwCompile_correct, PMF.mem_support_map_iff] at ho
  rcases ho with ⟨_, _, rfl⟩
  intro _ _
  rfl

/-- All-honest execution (`C = ∅`) of `gmwCompile proto` against ANY adversary `A` never aborts
and matches `proto`'s output distribution identically. -/
theorem gmwCompile_correct_empty {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) {AdvOut : Type}
    (A : ActiveAdversary proto (∅ : Finset (Fin m)) AdvOut) (x : (i : Fin m) → In i) :
    (realHybridExec (gmwCompile proto) W ∅ A x).map
        (fun o i => o.honestOut i (Finset.notMem_empty i)) =
      (proto.evalWith W x).map (fun r i => some (r.2 i)) := by
  rw [realHybridExec_eq_bind_realJoint]
  have hcom : ∀ (comC : (i : (∅ : Finset (Fin m))) → Option (In i.val)),
      ∀ i : (∅ : Finset (Fin m)), (comC i).isSome :=
    fun _ i => (Finset.notMem_empty i.val i.property).elim
  rw [PMF.map_bind]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨comC, st1⟩ _ => ?_).trans
    (PMF.bind_const _ _)
  dsimp only
  rw [dite_eq_left (hcom comC)]
  have hx : patchInput (∅ : Finset (Fin m)) x (fun i => (comC i).get (hcom comC i)) = x := by
    funext i; simp [patchInput]
  rw [hx, Protocol.realJoint, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind (proto.evalWith W x)) (funext fun r => ?_)
  dsimp only [Function.comp_def, phase23Kernel]
  rw [PMF.map_comp]
  refine (PMF.map_congr_on_support (simPhase23 proto ∅ A st1 _ _) _
    (fun _ i => some (r.2 i)) fun p hp => ?_).trans (PMF.map_const _ _)
  have hok : p.1 = true := simPhase23_ok_of_empty proto A st1 _ _ hp
  funext i
  simp [hok]

/-! ### Headline Theorem 2 (`#1212` Landmark Theorem): Malicious Security of `gmwCompile` -/

/-- **Goldreich–Micali–Wigderson (STOC '87) Malicious Security Theorem (Exact Regime)**:
for ANY perfectly semi-honest private `m`-party protocol `proto` computing `f` in world `W` with
simulator `S_sh`, ANY lifted `OptFunctionality` `fOpt` agreeing with `f` on non-`⊥` inputs, ANY
static coalition `C : Finset (Fin m)`, and ANY active adversary `A`, the compiled protocol
`gmwCompile proto` in the `(F_CT, F_Com, F_ZK, Ω)`-hybrid model satisfies exact distributional
equality `realHybridExec (gmwCompile proto) W C A x = idealWithAbort fOpt C (gmwMaliciousSim ..) x`.
-/
theorem gmwCompile_malicious_secure {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hsh : PerfectSemiHonestPrivate proto W f S_sh)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    realHybridExec (gmwCompile proto) W C A x =
      idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x := by
  rw [realHybridExec_eq_bind_realJoint,
    idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint proto f fOpt hfOpt S_sh C A x]
  refine congrArg (PMF.bind (A.phase1Commit (C.restrict x))) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom, hsh C (patchInput C x fun i => (comC i).get (hcom i))]
  · rw [dite_eq_right hcom, dite_eq_right hcom]

/-- Packaged `PerfectMaliciousSecureWithAbort` statement for `gmwCompile`. -/
theorem gmwCompile_perfectMaliciousSecureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hsh : PerfectSemiHonestPrivate proto W f S_sh) :
    PerfectMaliciousSecureWithAbort (gmwCompile proto) W fOpt :=
  fun C _ A => ⟨gmwMaliciousSim proto S_sh C A,
    gmwCompile_malicious_secure proto W f fOpt hfOpt S_sh hsh C A⟩

/-- Threshold (`C.card ≤ k`) exact malicious security of `gmwCompile`. -/
theorem gmwCompile_malicious_secure_le {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} {k : ℕ} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hsh : PerfectSemiHonestPrivateLe k proto W f S_sh)
    (C : Finset (Fin m)) (hC : C.card ≤ k) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    realHybridExec (gmwCompile proto) W C A x =
      idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x := by
  rw [realHybridExec_eq_bind_realJoint,
    idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint proto f fOpt hfOpt S_sh C A x]
  refine congrArg (PMF.bind (A.phase1Commit (C.restrict x))) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom,
      hsh C hC (patchInput C x fun i => (comC i).get (hcom i))]
  · rw [dite_eq_right hcom, dite_eq_right hcom]

/-- **Statistical Malicious Security of `gmwCompile` (`CloseTo` Regime)**:
if `proto` is `ε_sh`-statistically semi-honest private (`CloseTo ... ε_sh`), then
`gmwCompile proto` is `ε_sh`-statistically maliciously secure with abort (`CloseTo ... ε_sh`)
with zero additive simulation loss! -/
theorem gmwCompile_malicious_secure_stat {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) {ε_sh : ℝ≥0∞}
    (hsh : StatisticallySemiHonestPrivate proto W f S_sh ε_sh)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    CloseTo
      (realHybridExec (gmwCompile proto) W C A x)
      (idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x) ε_sh := by
  rw [realHybridExec_eq_bind_realJoint,
    idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint proto f fOpt hfOpt S_sh C A x]
  refine CloseTo.bind_right (A.phase1Commit (C.restrict x)) fun ⟨comC, st1⟩ _ => ?_
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    exact (hsh C (patchInput C x fun i => (comC i).get (hcom i))).bind_left _
  · rw [dite_eq_right hcom, dite_eq_right hcom]
    exact (CloseTo.refl _).mono bot_le

/-- Packaged `StatisticallyMaliciousSecureWithAbort` statement for `gmwCompile`. -/
theorem gmwCompile_statisticallyMaliciousSecureWithAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) {ε_sh : ℝ≥0∞}
    (hsh : StatisticallySemiHonestPrivate proto W f S_sh ε_sh) :
    StatisticallyMaliciousSecureWithAbort (gmwCompile proto) W fOpt ε_sh :=
  fun C _ A => ⟨gmwMaliciousSim proto S_sh C A,
    gmwCompile_malicious_secure_stat proto W f fOpt hfOpt S_sh hsh C A⟩

/-- Threshold (`C.card ≤ k`) statistical malicious security of `gmwCompile`. -/
theorem gmwCompile_malicious_secure_stat_le {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {k : ℕ}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) {ε_sh : ℝ≥0∞}
    (hsh : StatisticallySemiHonestPrivateLe k proto W f S_sh ε_sh)
    (C : Finset (Fin m)) (hC : C.card ≤ k) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    CloseTo
      (realHybridExec (gmwCompile proto) W C A x)
      (idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x) ε_sh := by
  rw [realHybridExec_eq_bind_realJoint,
    idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint proto f fOpt hfOpt S_sh C A x]
  refine CloseTo.bind_right (A.phase1Commit (C.restrict x)) fun ⟨comC, st1⟩ _ => ?_
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    exact (hsh C hC (patchInput C x fun i => (comC i).get (hcom i))).bind_left _
  · rw [dite_eq_right hcom, dite_eq_right hcom]
    exact (CloseTo.refl _).mono bot_le

/-- Concrete distinguishing-advantage bound (`≤ ε_sh`) for `gmwCompile` in the statistical
regime. -/
theorem gmwCompile_malicious_advantage_le {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) {ε_sh : ℝ≥0}
    (hsh : StatisticallySemiHonestPrivate proto W f S_sh ε_sh)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) (D : ExecutionOutcome (Fin m) Out C AdvOut → Game) :
    maliciousAdvantage
      (realHybridExec (gmwCompile proto) W C A x)
      (idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x) D ≤ ε_sh :=
  Game.advantage_bind_le_of_closeTo
    (gmwCompile_malicious_secure_stat proto W f fOpt hfOpt S_sh hsh C A x) D

/-- Concrete distinguishing advantage `= 0` for `gmwCompile` in the perfect semi-honest regime. -/
theorem gmwCompile_malicious_advantage_eq_zero {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hsh : PerfectSemiHonestPrivate proto W f S_sh)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) (D : ExecutionOutcome (Fin m) Out C AdvOut → Game) :
    maliciousAdvantage
      (realHybridExec (gmwCompile proto) W C A x)
      (idealWithAbort fOpt C (gmwMaliciousSim proto S_sh C A) x) D = 0 := by
  rw [maliciousAdvantage, gmwCompile_malicious_secure proto W f fOpt hfOpt S_sh hsh C A x]
  exact Game.advantage_self _

/-! ### Direct Instantiations on `twoPartyMulProtocol` and `multiPartyMulProtocol` -/

/-- Exact malicious security of `gmwCompile twoPartyMulProtocol` in `ot14World` for
`sharedMulFunctionality 2` (Goldreich Construction 7.3.7 compiled by GMW87). -/
theorem gmwCompile_twoPartyMul_malicious_secure :
    PerfectMaliciousSecureWithAbort (gmwCompile twoPartyMulProtocol) ot14World
      twoPartyMulOptFunctionality :=
  gmwCompile_perfectMaliciousSecureWithAbort twoPartyMulProtocol ot14World
    (sharedMulFunctionality 2) twoPartyMulOptFunctionality
    (optAgreesOnSome_ofTotalFunctionality _ _) twoPartyMulSim
    perfectSemiHonestPrivate_twoPartyMul

/-- Exact malicious security of `gmwCompile (multiPartyMulProtocol m)` in `sharedMulWorld 2` for
`sharedMulFunctionality m` (Goldreich Construction 7.5.8 compiled by GMW87). -/
theorem gmwCompile_multiPartyMul_malicious_secure (m : ℕ) [NeZero m] :
    PerfectMaliciousSecureWithAbort (gmwCompile (multiPartyMulProtocol m)) (sharedMulWorld 2)
      (OptFunctionality.ofTotalFunctionality (fun _ => (false, false))
        (sharedMulFunctionality m)) :=
  gmwCompile_perfectMaliciousSecureWithAbort (multiPartyMulProtocol m) (sharedMulWorld 2)
    (sharedMulFunctionality m)
    (OptFunctionality.ofTotalFunctionality (fun _ => (false, false)) (sharedMulFunctionality m))
    (optAgreesOnSome_ofTotalFunctionality _ _) (multiPartyMulSim m)
    (perfectSemiHonestPrivate_multiPartyMul m)

/-! ### Headline Theorem 3: Active Separation Fix (`gmwCompile_activeSeparation_fix`) -/

/-- **Active Separation and GMW Compiler Fix (`gmwCompile_activeSeparation_fix`)**:
1. Against **uncompiled** `twoPartyAndProtocol` (built directly on `twoPartyMulProtocol`), the
   active OT-input-flipping adversary `otFlipAdversary` achieves exact distinguishing advantage `1`
   against every ideal `AbortSimulator`;
2. Against **compiled** `gmwCompile twoPartyAndProtocol`, every active adversary `A` (for any
   coalition `C`, output type `AdvOut`, input `x`, and distinguisher `D`) has distinguishing
   advantage `0` against `gmwMaliciousSim twoPartyAndProtocol twoPartyAndSim C A`;
3. Against **compiled** `gmwCompile twoPartyMulProtocol`, every active adversary `A` likewise has
   distinguishing advantage `0` against `gmwMaliciousSim twoPartyMulProtocol twoPartyMulSim C A`. -/
theorem gmwCompile_activeSeparation_fix :
    (∀ S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit,
      maliciousAdvantage
        (uncompiledRealExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
          otFlipAdversary andAttackInput)
        (idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S andAttackInput)
        andAttackDistinguisher = 1) ∧
    (∀ (C : Finset (Fin 2)) (AdvOut : Type) (A : ActiveAdversary twoPartyAndProtocol C AdvOut)
        (x : Fin 2 → Bool) (D : ExecutionOutcome (Fin 2) (fun _ => Bool) C AdvOut → Game),
      maliciousAdvantage
        (realHybridExec (gmwCompile twoPartyAndProtocol) ot14World C A x)
        (idealWithAbort twoPartyAndOptFunctionality C
          (gmwMaliciousSim twoPartyAndProtocol twoPartyAndSim C A) x) D = 0) ∧
    (∀ (C : Finset (Fin 2)) (AdvOut : Type) (A : ActiveAdversary twoPartyMulProtocol C AdvOut)
        (x : Fin 2 → Bool × Bool) (D : ExecutionOutcome (Fin 2) (fun _ => Bool) C AdvOut → Game),
      maliciousAdvantage
        (realHybridExec (gmwCompile twoPartyMulProtocol) ot14World C A x)
        (idealWithAbort twoPartyMulOptFunctionality C
          (gmwMaliciousSim twoPartyMulProtocol twoPartyMulSim C A) x) D = 0) :=
  ⟨uncompiled_twoPartyAnd_advantage_eq_one,
   fun C _ A x D => gmwCompile_malicious_advantage_eq_zero twoPartyAndProtocol ot14World
     twoPartyAndFunctionality twoPartyAndOptFunctionality
     (optAgreesOnSome_ofTotalFunctionality _ _) twoPartyAndSim
     perfectSemiHonestPrivate_twoPartyAnd C A x D,
   fun C _ A x D => gmwCompile_malicious_advantage_eq_zero twoPartyMulProtocol ot14World
     (sharedMulFunctionality 2) twoPartyMulOptFunctionality
     (optAgreesOnSome_ofTotalFunctionality _ _) twoPartyMulSim
     perfectSemiHonestPrivate_twoPartyMul C A x D⟩

end Cslib.Crypto.Protocols.MPC.MaliciousGMW
