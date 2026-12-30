/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Completeness
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Call, Query, Fuel, and Honest-Run Budgets for `ComAnd.TypedPush`

Supporting leaf module for `ComAnd.TypedPush` establishing per-activation call and external-query
budgets, reachable-run sampling budgets, ideal zero-timeout completion, and the `5 * κ + 12` query
bound for `comAndHonestEnv` (reusing `comAndHonestEnv`, `deliverAuxComEnv`, and
`deliverAuxOpenEnv` from `ComAnd.Protocol.Completeness`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.comAndSimWordExtQueries`: exact worst-case external
  `fHComAndWord` queries per activation of `comAndSimWord cap` at `C` (`1` for `{0, 1}`, `2`
  otherwise).

## Main results

* `comAndWordProtocol_isBounded`, `comAndSimWord_isBounded`, `comAndSimWord_isExtQueryBounded`,
  `comAndSimWord_isExtQueryBounded_iff`, `isExtQueryBounded_compSim_comAndSimWord`: per-activation
  and composed budgets.
* `isQueryBounded_run_comAndWord_typedPush`, `isQueryBounded_run_fHComAnd_typedPush`,
  `eval_run_fHComAndWord_comAndSimWord_typedPush_none_eq_zero`,
  `eval_run_fHComAndWord_typedPush_none_eq_zero`: reachable-run sampling budgets (stated on the
  ideal side for abstract `(fHComAnd cap).toProtocol` since `fHComAndWord` is unexposed outside
  `Functionality.HomomorphicCommitment.AndWordState`) and ideal zero-timeout completion for
  `(fHComAndWord cap).toProtocol`.
* `comAndHonestEnv_isQueryBounded`: exact `5 * κ + 12` query bound for `comAndHonestEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability
open ComAndProtocolWord ComAndWordInternal

/-! ### Exact external-query and total-call budgets -/

/-- Exact worst-case number of external `fHComAndWord` queries issued by one activation of
`comAndSimWord cap` at static corruption set `C`: `1` for `{0, 1}`, and `2` otherwise. -/
@[expose] def comAndSimWordExtQueries (C : Finset (Fin 2)) : ℕ :=
  if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else 2

private theorem cost_ite_pure {ι α : Type} {spec : ι → Type} {cost : ℕ ⊕ ι → ℕ}
    {P : Prop} [Decidable P] {n : ℕ} {p : ProbOracleComp spec α} {a : α}
    (hp : OracleComp.IsCostBounded cost p n) :
    OracleComp.IsCostBounded cost (if P then p else Pure.pure a) n := by
  split_ifs <;> first | exact hp | exact .pure _ _

private theorem cost_pure_ite {ι α : Type} {spec : ι → Type} {cost : ℕ ⊕ ι → ℕ}
    {P : Prop} [Decidable P] {n : ℕ} {a : α} {q : ProbOracleComp spec α}
    (hq : OracleComp.IsCostBounded cost q n) :
    OracleComp.IsCostBounded cost (if P then Pure.pure a else q) n := by
  split_ifs <;> first | exact .pure _ _ | exact hq

private theorem qb_query_bind {ι β : Type} {spec : ι → Type} {q : ι} {n : ℕ}
    {k : spec q → ProbOracleComp spec β} (hk : ∀ r, OracleComp.IsQueryBounded (k r) n) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := spec) q >>= k) (n + 1) :=
  ((OracleComp.IsCostBounded.query _).bind hk).mono (by omega)

private theorem cost_sampleBits {ι : Type} {spec : ι → Type} (w k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => w) (fun _ : ι => 1))
      (ProbOracleComp.sample (spec := spec) (sampleBits k)) (w * k) := by
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, Nat.mul_comm]
  exact OracleComp.IsCostBounded.interpret (fun _ => .query _)
    ((sampleBits_isQueryBounded k).mul_of_le fun _ => by simp)

private theorem cost_indexedLoop_word {α : Type} {B m : ℕ}
    (body : ℕ → α → ProbOracleComp HCom2PartySpec α) (init : α)
    (hbody : ∀ k a, OracleComp.IsQueryBounded (body k a) B) :
    OracleComp.IsQueryBounded (indexedLoop body init m) (B * m) :=
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr <| OracleComp.IsCostBounded.iterate
    (fun ⟨k, a⟩ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hbody k a)) m (0, init)).mono
    (Nat.mul_comm ..).le

private theorem senderPairLoopWord_qb (p : Fin 2) (q₁ q₂ : ℕ → HComInput) (κ : ℕ) :
    OracleComp.IsQueryBounded (senderPairLoopWord p q₁ q₂ κ) (2 * κ) :=
  cost_indexedLoop_word _ () fun _ _ => qb_query_bind fun _ => qb_query_bind fun _ => .pure _ 0

private theorem partyHandleWord_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (s : ComAndHybridWordState) :
    OracleComp.IsQueryBounded (partyHandleWord cap κ C i x s) (3 * κ + 4) := by
  have hpoll (q : HComInput) : OracleComp.IsQueryBounded (pollHComWord i q s) 1 :=
    (OracleComp.IsCostBounded.query _).bind_pure
  dsimp only [partyHandleWord]
  refine cost_pure_ite ?_
  cases x with
  | commit _ _ | openLin _ =>
    exact cost_ite_pure ((OracleComp.IsCostBounded.query _).bind_pure.mono (by omega))
  | queryCommit _ | queryOpen _ => exact (hpoll _).mono (by omega)
  | proveAnd _ _ _ =>
    exact cost_ite_pure (((Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind
      fun _ => (senderPairLoopWord_qb i _ _ κ).bind_pure).mono (by omega))
  | queryAnd _ _ _ =>
    dsimp only
    cases s.verifierAt (cap κ) κ (1 - i) _ with
    | verified _ _ => exact cost_pure_ite ((hpoll _).mono (by omega))
    | aborted => exact .pure _ _
    | idle | challenged _ _ _ => exact (hpoll _).mono (by omega)

private theorem netHandleWord_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (s : ComAndHybridWordState) :
    OracleComp.IsQueryBounded (netHandleWord cap κ C nq s) (3 * κ + 4) := by
  dsimp only [netHandleWord]
  cases nq with
  | readProof _ _ => exact cost_pure_ite (.pure _ _)
  | sendChallenge sender _ _ idD =>
    refine cost_pure_ite ?_
    cases s.verifierAt (cap κ) κ sender idD with
    | challenged _ _ _ => exact cost_pure_ite (.pure _ _)
    | verified _ _ | aborted => exact .pure _ _
    | idle =>
      have hchk := cost_indexedLoop_word (checkAuxComBody (1 - sender) (cap κ) κ idD) true
        (m := κ) fun _ _ => cost_pure_ite <| qb_query_bind fun _ => qb_query_bind fun _ => .pure _ 0
      exact cost_ite_pure <| (qb_query_bind fun _ => cost_pure_ite <| qb_query_bind fun _ =>
        qb_query_bind fun _ => qb_query_bind fun _ => hchk.bind fun _ =>
          cost_ite_pure
            (Machine.isQueryBounded_sample (sampleBits_isQueryBounded κ)).bind_pure).mono (by omega)
  | deliverChallenge sender idD _ =>
    refine cost_pure_ite ?_
    cases s.proverAt (cap κ) sender idD with
    | committed _ _ _ =>
      exact cost_ite_pure ((senderPairLoopWord_qb sender _ _ κ).bind_pure.mono (by omega))
    | idle | responded _ _ => exact .pure _ _
  | finishVerify sender idD =>
    refine cost_pure_ite ?_
    cases s.verifierAt (cap κ) κ sender idD with
    | challenged idA idB es =>
      have hver := cost_indexedLoop_word (verifyAuxBody (1 - sender) (cap κ) κ idD idA idB es)
        VerifyStatus.accepted (m := κ) fun _ _ => cost_pure_ite <| qb_query_bind fun o1 => by
          cases openedBit? o1
          · exact .pure _ 1
          · exact (OracleComp.IsCostBounded.query _).bind_pure
      exact (qb_query_bind fun _ => cost_pure_ite hver.bind_pure).mono (by omega)
    | idle | verified _ _ | aborted => exact .pure _ _

/-- Every initialization and activation of `comAndWordProtocol cap` makes at most `3 * κ + 4`
calls (each `fHCom2Word` query is pure). -/
theorem comAndWordProtocol_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndWordProtocol cap κ C).IsBounded (3 * κ + 4) := by
  have hsub : (corruptRouter C ((fHCom2Word (extCap cap)).toProtocol κ C)).IsBounded 0 :=
    isBounded_routeCorrupt C
      ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩
  have hwrap : (hybridWrap (NQ := RoutedNetQ 2 HComInput HCom2Backdoor)
      (NR := RoutedNetR HComOutput (Option HComOutput))
      (comAndHybridWord cap κ C)).IsBounded (3 * κ + 4) := by
    refine ⟨.pure _ _, fun q (sH : (comAndHybridWord cap κ C).State) => ?_⟩
    rcases q with ⟨i, x⟩ | nq | q
    · rw [hybridWrap_handle_inl]
      exact isQueryBounded_liftParty (partyHandleWord_isBounded cap κ C i x sH)
    · rw [hybridWrap_handle_inr_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_liftParty (netHandleWord_isBounded cap κ C nq sH))
    · rw [hybridWrap_handle_inr_inr]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).mono (by omega))
  simpa only [comAndWordProtocol, compose, Nat.zero_add, Nat.mul_one, Nat.add_zero] using
    hwrap.comp hsub

private abbrev simWordCost (w : ℕ) : ℕ ⊕ RoutedNetQ 2 HComAndInput HComAndBackdoor → ℕ :=
  Sum.elim (fun _ => w) fun _ => 1

private theorem sim_mem_of_both {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (i : Fin 2) : i ∈ C := by
  fin_cases i <;> assumption

private theorem sim_maybe_cost {w : ℕ} (cond : Bool)
    (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    OracleComp.IsCostBounded (simWordCost w) (maybeQueryNetWord cond q) 1 :=
  cost_ite_pure (OracleComp.IsCostBounded.query (Sum.inr q)).bind_pure

private theorem comAndSimWord_net_isCostBounded (cap : ℕ → ℕ) (κ w : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (s : ComAndSimWordState) :
    OracleComp.IsCostBounded (simWordCost w)
      (comAndSimWordHandle cap κ C (.inr (.inl nq)) s)
      (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (w * κ + 1) 2) := by
  have hproof (sender : Fin 2) (idD : ℕ) :
      OracleComp.IsCostBounded (simWordCost w) (simSyncProofWord C (cap κ) sender idD s) 1 :=
    cost_pure_ite (OracleComp.IsCostBounded.query
      (Sum.inr (Sum.inr (HComAndBackdoor.queryAnd sender idD)))).bind_pure
  dsimp only [comAndSimWordHandle]
  by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
  · cases nq <;> simp only [hboth, and_self, ↓reduceIte, sim_mem_of_both hboth.1 hboth.2] <;>
      exact .pure _ _
  · simp only [hboth, ↓reduceIte]
    cases nq with
    | readProof _ _ => exact cost_pure_ite ((hproof _ _).bind_pure.mono (by omega))
    | sendChallenge sender _ _ idD =>
      refine cost_pure_ite <| ((hproof sender idD).bind (m := w * κ) fun s1 => ?_).mono (by omega)
      cases s1.verifier sender idD with
      | challenged _ _ _ => exact cost_pure_ite (.pure _ _)
      | idle => exact cost_ite_pure (cost_sampleBits w κ).bind_pure
      | verified _ _ | aborted => exact .pure _ _
    | deliverChallenge sender idD _ =>
      refine cost_pure_ite <| ((hproof sender idD).bind (m := w * κ) fun s1 => ?_).mono (by omega)
      cases s1.prover sender idD with
      | committed _ _ => exact cost_ite_pure (cost_sampleBits w κ).bind_pure
      | idle | responded _ _ _ _ => exact .pure _ _
    | finishVerify sender idD =>
      refine cost_pure_ite ?_
      cases s.verifier sender idD with
      | challenged idA idB es =>
        refine cost_pure_ite ?_
        cases evalVerifyAuxWord C (cap κ) κ s sender idD idA idB es κ with
        | accepted =>
          exact ((sim_maybe_cost _ _).bind fun _ =>
            (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure).mono (by simp [simWordCost])
        | rejected =>
          exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure.mono (by simp [simWordCost])
        | waiting => exact .pure _ _
      | idle | verified _ _ | aborted => exact .pure _ _

private theorem comAndSimWord_isCostBounded (cap : ℕ → ℕ) (κ w : ℕ) (C : Finset (Fin 2)) :
    ∀ q s, OracleComp.IsCostBounded (simWordCost w)
      (((comAndSimWord cap κ C).handle q).run s)
      (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (w * κ + 1) 2) := by
  have hsync (skip : Bool) (q : HComAndBackdoor)
      (f : Option HComAndOutput → ComAndSimWordState) (s : ComAndSimWordState) :
      OracleComp.IsCostBounded (simWordCost w) (syncIfWord skip q f s) 1 :=
    cost_pure_ite (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))).bind_pure
  have hstep {sender : Fin 2} {bq : HComBackdoor} {fwd : Bool}
      {sync : ProbOracleComp _ ComAndSimWordState}
      (hsyncB : OracleComp.IsCostBounded (simWordCost w) sync (if sender ∈ C then 0 else 1)) :
      OracleComp.IsCostBounded (simWordCost w)
        (sync.bind fun s1 => simBackdoorStepWord C (cap κ) κ s1 sender bq fwd)
        (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (w * κ + 1) 2) :=
    (hsyncB.bind fun _ => (sim_maybe_cost fwd _).bind_pure).mono <| by
      by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
      · simp [hboth, sim_mem_of_both hboth.1 hboth.2]
      · simp only [hboth, ↓reduceIte]
        split_ifs <;> omega
  intro q s
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
  · exact .pure _ _
  · exact comAndSimWord_net_isCostBounded cap κ w C nq s
  · dsimp only [comAndSimWord, comAndSimWordHandle, StateT.run]
    refine cost_pure_ite ?_
    cases cmd with
    | commit _ _ | openLin _ => exact (sim_maybe_cost _ _).bind_pure.mono (by split_ifs <;> omega)
    | queryCommit _ | queryOpen _ => exact .pure _ _
  · dsimp only [comAndSimWord, comAndSimWordHandle, StateT.run]
    cases bq with
    | queryCommit id | deliverCommit id =>
      refine hstep (by
        dsimp only [simSyncSlotWord]
        by_cases hs : sender ∈ C <;> simp only [hs, ↓reduceIte]
        · exact .pure _ 0
        · split_ifs <;> first | exact hsync _ _ _ _ | exact .pure _ 1)
    | queryOpen ids | deliverOpen ids =>
      refine hstep (by
        dsimp only [simSyncUserOpenWord]
        by_cases hs : sender ∈ C <;> simp only [hs, ↓reduceIte, syncIfWord]
        · exact .pure _ 0
        · exact hsync _ _ _ _)
    | abort =>
      exact ((sim_maybe_cost true _).bind_pure).mono (by split_ifs <;> omega)

/-- Per-activation total-call budget of `comAndSimWord cap`: `1` for `C = {0, 1}` and
`max (κ + 1) 2` otherwise (tighter than `κ + 2`). -/
theorem comAndSimWord_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndSimWord cap κ C).IsBounded
      (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (κ + 1) 2) := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  have h := comAndSimWord_isCostBounded cap κ 1 C q s
  rw [one_mul] at h
  exact h.of_le fun u => by cases u <;> simp

/-- Every activation of `comAndSimWord cap` at `C` makes at most `comAndSimWordExtQueries C`
external `fHComAndWord` queries (independent of `cap`, `κ`, and private coin draws). -/
theorem comAndSimWord_isExtQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndSimWord cap κ C).IsExtQueryBounded (comAndSimWordExtQueries C) := by
  intro q s
  simpa only [simWordCost, zero_mul, zero_add, show max 1 2 = 2 by decide,
    comAndSimWordExtQueries] using comAndSimWord_isCostBounded cap κ 0 C q s

/-- Exact external-query characterization of `comAndSimWord cap` across all `C : Finset (Fin 2)`
and every capacity schedule `cap` and security parameter `κ`. -/
theorem comAndSimWord_isExtQueryBounded_iff (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ) :
    (comAndSimWord cap κ C).IsExtQueryBounded q ↔ comAndSimWordExtQueries C ≤ q := by
  refine ⟨fun h => ?_, (comAndSimWord_isExtQueryBounded cap κ C).mono⟩
  by_contra hlt
  by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
  · simp only [comAndSimWordExtQueries, hboth, and_self, ↓reduceIte, not_le,
      Nat.lt_one_iff] at hlt
    subst hlt
    have hb := h (.inr (.inr (.inr ⟨0, .abort⟩))) (ComAndSimWordState.init (extCap cap κ))
    simp only [comAndSimWord, comAndSimWordHandle, simBackdoorStepWord, maybeQueryNetWord,
      StateT.run, ↓reduceIte, bind_assoc, pure_bind] at hb
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hb).1 (by simp)
  · simp only [comAndSimWordExtQueries, hboth, ↓reduceIte, not_le] at hlt
    let sender : Fin 2 := if (0 : Fin 2) ∉ C then 0 else 1
    have hns : sender ∉ C := by
      dsimp only [sender]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, not_true_eq_false, ↓reduceIte]
        exact fun h1 => hboth ⟨h0, h1⟩
      · simp only [h0, not_false_eq_true, ↓reduceIte]
    have hb := (h (.inr (.inr (.inr ⟨sender, .deliverOpen []⟩)))
      (ComAndSimWordState.init (extCap cap κ))).mono (Nat.le_of_lt_succ hlt)
    simp only [comAndSimWord, comAndSimWordHandle, simSyncUserOpenWord, syncIfWord,
      simBackdoorStepWord, maybeQueryNetWord, StateT.run, hns, List.all_nil, Bool.not_true,
      Bool.false_or, decide_false, ComAndSimWordState.init, HCom2WordState.init,
      HCom2WordState.bank, HComWordState.init, ite_self, List.lookup_nil, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hb
    have hb1 := (OracleComp.IsCostBounded.liftBind_iff.mp hb).2 (Sum.inr none)
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hb1).1 (by simp)

/-! ### Reachable-run sampling budgets and ideal zero-timeout completion -/

section Runs

variable (cap : ℕ → ℕ) {Q R : Type}
  {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
  {C : Finset (Fin 2)} {Z : Environment 2 HComAndInput HComAndOutput Q R}
  {ZD : Environment 2 HComAndInput HComAndOutput
    (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
  {κ bZ tA tZ fuel : ℕ} {z : List Bool}

/-- External-query budget `tA * comAndSimWordExtQueries C` for `compSim (comAndSimWord cap) A`. -/
theorem isExtQueryBounded_compSim_comAndSimWord (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (comAndSimWord cap) A κ C).IsExtQueryBounded (tA * comAndSimWordExtQueries C) :=
  hA.comp (comAndSimWord_isExtQueryBounded cap κ C)

/-- Sampling-call budget for a `fuel`-step typed-push run of `comAndWordProtocol cap`
(`3 * κ + 4` calls per protocol activation). -/
theorem isQueryBounded_run_comAndWord_typedPush (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (comAndWordProtocol cap) A C Z κ) z fuel).IsQueryBounded
      (tA + (3 * κ + 4) + fuel * max tZ (max tA (3 * κ + 4))) :=
  isQueryBounded_run_ucTypedPushSystem (comAndWordProtocol_isBounded cap κ C) hA hZ fuel

/-- Sampling-call budget for a `fuel`-step typed-push run of abstract `(fHComAnd cap).toProtocol`
with `compSim (comAndSimWord cap) A` (`fHComAndWord` is unexposed outside `AndWordState`). -/
theorem isQueryBounded_run_fHComAnd_typedPush (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let sB := if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (κ + 1) 2
    (run (ucTypedPushSystem (fHComAnd cap).toProtocol (compSim (comAndSimWord cap) A) C Z κ)
      z fuel).IsQueryBounded (ucCompSimBound sB tA + fuel * max tZ (ucCompSimBound sB tA)) := by
  dsimp only
  have hF : ((fHComAnd cap).toProtocol κ C).IsBounded 0 :=
    ⟨.pure _ 0, fun q s => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem hF (hA.comp (comAndSimWord_isBounded cap κ C)) hZ fuel

/-- Zero timeout for `(fHComAndWord cap).toProtocol` with direct `comAndSimWord cap` at
`ucPullBridgeFuel bZ (comAndSimWordExtQueries C)`. -/
theorem eval_run_fHComAndWord_comAndSimWord_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (ZD κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ (comAndSimWordExtQueries C) ≤ fuel) :
    (run (ucTypedPushSystem (fHComAndWord cap).toProtocol (comAndSimWord cap) C ZD κ)
      z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C ZD κ z hZ
    (comAndSimWord_isExtQueryBounded cap κ C) hfuel

/-- Zero timeout for `(fHComAndWord cap).toProtocol` with `compSim (comAndSimWord cap) A` at
tight ideal fuel `ucPullBridgeFuel bZ (tA * comAndSimWordExtQueries C)`. -/
theorem eval_run_fHComAndWord_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * comAndSimWordExtQueries C) ≤ fuel) :
    (run (ucTypedPushSystem (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) A) C Z κ)
      z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (isExtQueryBounded_compSim_comAndSimWord cap hA) hfuel

end Runs

/-! ### Query bound for `comAndHonestEnv` -/

private theorem deliverAuxComEnv_qb (sender : Fin 2) (c κ idD : ℕ) :
    ∀ m, OracleComp.IsQueryBounded (deliverAuxComEnv sender c κ idD m) (2 * m)
  | 0 => .pure _ 0
  | k + 1 => ((deliverAuxComEnv_qb sender c κ idD k).bind fun _ =>
      qb_query_bind fun _ => qb_query_bind fun _ => .pure _ 0).mono (by omega)

private theorem deliverAuxOpenEnv_qb (sender : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ∀ m, OracleComp.IsQueryBounded (deliverAuxOpenEnv sender c κ idD idA idB es m) (3 * m)
  | 0 => .pure _ 0
  | k + 1 => ((deliverAuxOpenEnv_qb sender c κ idD idA idB es k).bind fun _ =>
      qb_query_bind fun _ => qb_query_bind fun _ => qb_query_bind fun _ => .pure _ 0).mono
      (by omega)

/-- `comAndHonestEnv cap sender idA idB idD a b κ z` makes at most `5 * κ + 12` total calls
(and external queries). -/
theorem comAndHonestEnv_isQueryBounded (cap : ℕ → ℕ) (sender : Fin 2) (idA idB idD : ℕ)
    (a b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (comAndHonestEnv cap sender idA idB idD a b κ z) (5 * κ + 12) := by
  have htail : ∀ (r : ComAndExecSpec (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))),
      OracleComp.IsQueryBounded (match r with
        | .inr (.inl (.challenge (some es))) => do
          let _ ← ProbOracleComp.query (spec := ComAndExecSpec)
            (.inr (.inr (.inl (.deliverChallenge sender idD es))))
          deliverAuxOpenEnv sender (cap κ) κ idD idA idB es κ
          let _ ← ProbOracleComp.query (spec := ComAndExecSpec)
            (.inr (.inr (.inl (.finishVerify sender idD))))
          let out ← ProbOracleComp.query (spec := ComAndExecSpec)
            (.inl (1 - sender, .queryAnd idA idB idD))
          return decide (out = some (.andVerified sender idA idB idD))
        | _ => return false) (3 * κ + 3) := by
    rintro (r | r | r)
    · exact .pure _ _
    · cases r with
      | challenge es? =>
        cases es? with
        | none => exact .pure _ _
        | some es =>
          exact (qb_query_bind (n := 3 * κ + 2) fun _ =>
            (deliverAuxOpenEnv_qb sender (cap κ) κ idD idA idB es κ).bind (m := 2) fun _ =>
              qb_query_bind (n := 1) fun _ => qb_query_bind (n := 0) fun _ => .pure _ 0).mono
            (by omega)
      | proofAnn _ | ack => exact .pure _ _
    · exact .pure _ _
  have hmid : OracleComp.IsQueryBounded (deliverAuxComEnv sender (cap κ) κ idD κ >>= fun _ =>
      ProbOracleComp.query (spec := ComAndExecSpec)
        (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) >>= _) (5 * κ + 4) :=
    ((deliverAuxComEnv_qb sender (cap κ) κ idD κ).bind (m := 3 * κ + 4) fun _ =>
      qb_query_bind htail).mono (by omega)
  exact (qb_query_bind fun _ => qb_query_bind fun _ => qb_query_bind fun _ =>
    qb_query_bind fun _ => qb_query_bind fun _ => qb_query_bind fun _ =>
    qb_query_bind fun _ => qb_query_bind fun _ => hmid).mono (by omega)

end Cslib.Crypto.Protocols.UC.TypedPush
