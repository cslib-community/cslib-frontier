/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.UpdateSimp

/-!
# Call, Query, Fuel, and Honest-Run Budgets for `ComAnd.TypedPush`

Supporting leaf module for `ComAnd.TypedPush` establishing per-activation call and external-query
budgets, reachable-run sampling budgets, ideal zero-timeout completion, and an exposed
honest-delivery completeness environment `comAndWordHonestEnv` (`5 * κ + 12` queries) with exact
pull-model completion (`eval_exec_comAndWordHonestEnv`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.comAndSimWordExtQueries`: exact worst-case external
  `fHComAndWord` queries per activation of `comAndSimWord cap` at `C` (`1` for `{0, 1}`, `2`
  otherwise).
* `Cslib.Crypto.Protocols.UC.TypedPush.comAndWordHonestEnv`: exposed honest-delivery completeness
  environment matching `comAndHonestEnv` (`ComAnd.Protocol.Completeness` leaves `comAndHonestEnv`
  unexposed, preventing direct query-bound proofs).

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
* `comAndWordHonestEnv_isQueryBounded`, `eval_exec_comAndWordHonestEnv`: exact query bound and
  honest-run completeness (`PMF.pure true`).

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

private theorem cost_sampleBits {ι : Type} {spec : ι → Type} (w k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => w) (fun _ : ι => 1))
      (ProbOracleComp.sample (spec := spec) (sampleBits k)) (w * k) := by
  have h1 : OracleComp.IsCostBounded (fun _ : ℕ => w) (sampleBits k) (k * w) :=
    OracleComp.IsCostBounded.mul_of_le (sampleBits_isQueryBounded k) fun _ => by simp
  rw [Nat.mul_comm] at h1
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret]
  let cost' : ℕ ⊕ ι → ℕ := Sum.elim (fun _ => w) fun _ => 1
  exact OracleComp.IsCostBounded.interpret (cost' := cost')
    (fun m => OracleComp.IsCostBounded.query (cost := cost') (Sum.inl m)) h1

private theorem cost_indexedLoop_word {α : Type}
    (body : ℕ → α → ProbOracleComp HCom2PartySpec α) (init : α) {B m : ℕ}
    (hbody : ∀ k a, OracleComp.IsQueryBounded (body k a) B) :
    OracleComp.IsQueryBounded (indexedLoop body init m) (m * B) := by
  have hgen : ∀ r k a,
      OracleComp.IsQueryBounded (OracleComp.iterate r (indexedStep body) (k, a)) (r * B) := by
    intro r
    induction r with
    | zero =>
      intro _ _
      simpa only [OracleComp.iterate_zero, Nat.zero_mul] using OracleComp.IsCostBounded.pure _ 0
    | succ r ih =>
      intro k a
      rw [OracleComp.iterate_succ_bind, indexedStep, bind_map_left]
      exact ((hbody k a).bind fun a' => ih (k + 1) a').mono (by rw [Nat.succ_mul, Nat.add_comm])
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hgen m 0 init)

private theorem senderPairLoopWord_qb (p : Fin 2) (q₁ q₂ : ℕ → HComInput) (κ : ℕ) :
    OracleComp.IsQueryBounded (senderPairLoopWord p q₁ q₂ κ) (2 * κ) := by
  rw [Nat.mul_comm]
  exact cost_indexedLoop_word (senderPairBody p q₁ q₂) () fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind_pure

private theorem checkAuxComLoopWord_qb (v : Fin 2) (c κ idD : ℕ) :
    OracleComp.IsQueryBounded (checkAuxComLoopWord v c κ idD κ) (2 * κ) := by
  rw [Nat.mul_comm]
  exact cost_indexedLoop_word (checkAuxComBody v c κ idD) true fun _ _ => cost_pure_ite <|
    (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind_pure

private theorem verifyAuxLoopWord_qb (v : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    OracleComp.IsQueryBounded (verifyAuxLoopWord v c κ idD idA idB es κ) (2 * κ) := by
  rw [Nat.mul_comm]
  refine cost_indexedLoop_word (verifyAuxBody v c κ idD idA idB es) VerifyStatus.accepted
    fun _ _ => cost_pure_ite <|
      (OracleComp.IsCostBounded.query _).bind (m := 1) fun o1 => ?_
  cases openedBit? o1
  · exact .pure _ _
  · exact (OracleComp.IsCostBounded.query _).bind_pure

private theorem partyHandleWord_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (s : ComAndHybridWordState) :
    OracleComp.IsQueryBounded (partyHandleWord cap κ C i x s) (3 * κ + 4) := by
  have hpoll (q : HComInput) : OracleComp.IsQueryBounded (pollHComWord i q s) 1 :=
    (OracleComp.IsCostBounded.query _).bind_pure
  have hsample : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := HCom2PartySpec) (sampleBits κ)) κ := by
    have h := cost_sampleBits (spec := HCom2PartySpec) 1 κ
    rw [one_mul] at h
    exact h.of_le fun u => by cases u <;> simp
  dsimp only [partyHandleWord]
  refine cost_pure_ite ?_
  cases x with
  | commit _ _ | openLin _ =>
    exact cost_ite_pure ((OracleComp.IsCostBounded.query _).bind_pure.mono (by omega))
  | queryCommit _ | queryOpen _ => exact (hpoll _).mono (by omega)
  | proveAnd _ _ _ =>
    exact cost_ite_pure ((hsample.bind fun _ =>
      (senderPairLoopWord_qb i _ _ κ).bind_pure).mono (by omega))
  | queryAnd _ _ _ =>
    dsimp only
    cases s.verifierAt (cap κ) κ (1 - i) _ with
    | verified _ _ => exact cost_pure_ite ((hpoll _).mono (by omega))
    | aborted => exact .pure _ _
    | idle | challenged _ _ _ => exact (hpoll _).mono (by omega)

private theorem netHandleWord_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (s : ComAndHybridWordState) :
    OracleComp.IsQueryBounded (netHandleWord cap κ C nq s) (3 * κ + 4) := by
  have hsample : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := HCom2PartySpec) (sampleBits κ)) κ := by
    have h := cost_sampleBits (spec := HCom2PartySpec) 1 κ
    rw [one_mul] at h
    exact h.of_le fun u => by cases u <;> simp
  dsimp only [netHandleWord]
  cases nq with
  | readProof _ _ => exact cost_pure_ite (.pure _ _)
  | sendChallenge sender _ _ idD =>
    refine cost_pure_ite ?_
    cases s.verifierAt (cap κ) κ sender idD with
    | challenged _ _ _ => exact cost_pure_ite (.pure _ _)
    | verified _ _ | aborted => exact .pure _ _
    | idle =>
      exact cost_ite_pure <| ((OracleComp.IsCostBounded.query _).bind (m := 3 * κ + 3) fun _ =>
        cost_pure_ite <| ((OracleComp.IsCostBounded.query _).bind (m := 3 * κ + 2) fun _ =>
          ((OracleComp.IsCostBounded.query _).bind (m := 3 * κ + 1) fun _ =>
            ((OracleComp.IsCostBounded.query _).bind (m := 3 * κ) fun _ =>
              ((checkAuxComLoopWord_qb (1 - sender) (cap κ) κ idD).bind (m := κ) fun _ =>
                cost_ite_pure hsample.bind_pure).mono (by omega)).mono (by omega)).mono
            (by omega)).mono (by omega)).mono (by omega)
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
      exact ((OracleComp.IsCostBounded.query _).bind (m := 2 * κ) fun _ =>
        cost_pure_ite <|
          (verifyAuxLoopWord_qb (1 - sender) (cap κ) κ idD idA idB es).bind_zero_right
            fun st => by cases st <;> exact .pure _ _).mono (by omega)
    | idle | verified _ _ | aborted => exact .pure _ _

/-- Every initialization and activation of `comAndWordProtocol cap` makes at most `3 * κ + 4`
calls (each `fHCom2Word` query is pure). -/
theorem comAndWordProtocol_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndWordProtocol cap κ C).IsBounded (3 * κ + 4) := by
  have hhyb : ∀ q s, OracleComp.IsQueryBounded (((comAndHybridWord cap κ C).handle q).run s)
      (3 * κ + 4) := fun
    | .inl (i, x), s => partyHandleWord_isBounded cap κ C i x s
    | .inr nq, s => netHandleWord_isBounded cap κ C nq s
  have hsub : (corruptRouter C ((fHCom2Word (extCap cap)).toProtocol κ C)).IsBounded 0 :=
    isBounded_routeCorrupt C ⟨.pure _ 0, fun q s => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩
  refine ⟨by
    simp only [comAndWordProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
      comAndHybridWord, corruptRouter, IdealFunctionality.toProtocol, fHCom2Word, pure_bind]
    exact .pure _ _, fun q ⟨sH, sR⟩ => ?_⟩
  let sH' : (comAndHybridWord cap κ C).State := sH
  have hwrap : OracleComp.IsQueryBounded
      (((hybridWrap (NQ := RoutedNetQ 2 HComInput HCom2Backdoor)
        (NR := RoutedNetR HComOutput (Option HComOutput))
        (comAndHybridWord cap κ C)).handle q).run sH') (3 * κ + 4) := by
    rcases q with p | q | q
    · rw [hybridWrap_handle_inl]
      exact isQueryBounded_liftParty (hhyb (.inl p) sH')
    · rw [hybridWrap_handle_inr_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_liftParty (hhyb (.inr q) sH'))
    · rw [hybridWrap_handle_inr_inr]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).mono (by omega))
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q' s' => ?_) hwrap sR)
  rcases q' with k | q'
  · change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') 1
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_sample (.query k))
  · exact (hsub.2 q' s').mono (Nat.zero_le 1)

private abbrev simWordCost (w : ℕ) : ℕ ⊕ RoutedNetQ 2 HComAndInput HComAndBackdoor → ℕ :=
  Sum.elim (fun _ => w) fun _ => 1

private theorem comAndSimWord_net_isCostBounded (cap : ℕ → ℕ) (κ w : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (s : ComAndSimWordState) :
    OracleComp.IsCostBounded (simWordCost w)
      (comAndSimWordHandle cap κ C (.inr (.inl nq)) s)
      (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (w * κ + 1) 2) := by
  have hmem (i : Fin 2) (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) : i ∈ C := by
    fin_cases i <;> assumption
  have hmaybe (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
      OracleComp.IsCostBounded (simWordCost w) (maybeQueryNetWord cond q) 1 :=
    cost_ite_pure (OracleComp.IsCostBounded.query (Sum.inr q)).bind_pure
  have hproof (sender : Fin 2) (idD : ℕ) :
      OracleComp.IsCostBounded (simWordCost w) (simSyncProofWord C (cap κ) sender idD s) 1 :=
    cost_pure_ite (OracleComp.IsCostBounded.query
      (Sum.inr (Sum.inr (HComAndBackdoor.queryAnd sender idD)))).bind_pure
  dsimp only [comAndSimWordHandle]
  by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
  · cases nq <;> simp only [hboth, and_self, ↓reduceIte, hmem _ hboth.1 hboth.2] <;>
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
          exact ((hmaybe _ _).bind fun _ =>
            (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure).mono (by
              dsimp only [simWordCost, Sum.elim_inr]
              omega)
        | rejected =>
          exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure.mono (by
            dsimp only [simWordCost, Sum.elim_inr]
            omega)
        | waiting => exact .pure _ _
      | idle | verified _ _ | aborted => exact .pure _ _

private theorem comAndSimWord_isCostBounded (cap : ℕ → ℕ) (κ w : ℕ) (C : Finset (Fin 2)) :
    ∀ q s, OracleComp.IsCostBounded (simWordCost w)
      (((comAndSimWord cap κ C).handle q).run s)
      (if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then 1 else max (w * κ + 1) 2) := by
  have hmem (i : Fin 2) (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) : i ∈ C := by
    fin_cases i <;> assumption
  have hmaybe (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
      OracleComp.IsCostBounded (simWordCost w) (maybeQueryNetWord cond q) 1 :=
    cost_ite_pure (OracleComp.IsCostBounded.query (Sum.inr q)).bind_pure
  have hsync (skip : Bool) (q : HComAndBackdoor)
      (f : Option HComAndOutput → ComAndSimWordState) (s : ComAndSimWordState) :
      OracleComp.IsCostBounded (simWordCost w) (syncIfWord skip q f s) 1 :=
    cost_pure_ite (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))).bind_pure
  have hback (s : ComAndSimWordState) (sender : Fin 2) (bq : HComBackdoor) (fwd : Bool) :
      OracleComp.IsCostBounded (simWordCost w)
        (simBackdoorStepWord C (cap κ) κ s sender bq fwd) 1 := (hmaybe fwd _).bind_pure
  intro q s
  rcases q with _ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
  · exact .pure _ _
  · exact comAndSimWord_net_isCostBounded cap κ w C nq s
  · dsimp only [comAndSimWord, comAndSimWordHandle, StateT.run]
    refine cost_pure_ite ?_
    cases cmd with
    | commit _ _ | openLin _ =>
      refine (hmaybe _ _).bind_pure.mono ?_
      split_ifs <;> omega
    | queryCommit _ | queryOpen _ => exact .pure _ _
  · dsimp only [comAndSimWord, comAndSimWordHandle, StateT.run]
    cases bq with
    | queryCommit id | deliverCommit id =>
      have hslot : OracleComp.IsCostBounded (simWordCost w)
          (simSyncSlotWord C (cap κ) κ sender id s) (if sender ∈ C then 0 else 1) := by
        dsimp only [simSyncSlotWord]
        by_cases hs : sender ∈ C <;> simp only [hs, ↓reduceIte]
        · exact .pure _ 0
        · split_ifs <;> first | exact hsync _ _ _ _ | exact .pure _ 1
      refine (hslot.bind fun s1 => hback s1 sender _ _).mono ?_
      by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
      · simp [hboth, hmem sender hboth.1 hboth.2]
      · simp only [hboth, ↓reduceIte]
        split_ifs <;> omega
    | queryOpen ids | deliverOpen ids =>
      have hopen : OracleComp.IsCostBounded (simWordCost w)
          (simSyncUserOpenWord C (cap κ) sender ids s) (if sender ∈ C then 0 else 1) := by
        dsimp only [simSyncUserOpenWord]
        by_cases hs : sender ∈ C <;> simp only [hs, ↓reduceIte, syncIfWord]
        · exact .pure _ 0
        · exact hsync _ _ _ _
      refine (hopen.bind fun s1 => hback s1 sender _ _).mono ?_
      by_cases hboth : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C
      · simp [hboth, hmem sender hboth.1 hboth.2]
      · simp only [hboth, ↓reduceIte]
        split_ifs <;> omega
    | abort =>
      refine (hback s sender .abort true).mono ?_
      split_ifs <;> omega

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

/-! ### Exposed honest-delivery completeness environment -/

private abbrev qExec := ProbOracleComp.query (spec := ComAndExecSpec)
private abbrev qBack (sender : Fin 2) (cmd : HComBackdoor) :=
  qExec (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨sender, cmd⟩))))

private def deliverAuxCom (sender : Fin 2) (c κ idD : ℕ) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxCom sender c κ idD k
    let _ ← qBack sender (.deliverCommit (andRSlot c κ idD k))
    let _ ← qBack sender (.deliverCommit (andUSlot c κ idD k))
    pure ()

private def deliverAuxOpen (sender : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxOpen sender c κ idD idA idB es k
    let e := es.getD k false
    let l1 := andLin1 c κ idD idA k e
    let t := match ← qBack sender (.queryOpen l1) with
      | .inr (.inr (.inr (some (.openedLin _ v)))) => v
      | _ => false
    let _ ← qBack sender (.deliverOpen l1)
    let _ ← qBack sender (.deliverOpen (andLin2 c κ idD idB k e t))
    pure ()

/-- Exposed honest-delivery completeness environment for `comAndWordProtocol cap`, exercising a
complete committed-AND proof by `sender` for `d = a && b` on distinct slots `(idA, idB, idD)` and
returning `true` iff verifier `1 - sender` outputs `some (.andVerified sender idA idB idD)`. -/
def comAndWordHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) (idA idB idD : ℕ) (a b : Bool) :
    Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun κ _ => do
    let _ ← qExec (.inl (sender, .commit idA a))
    let _ ← qExec (.inl (sender, .commit idB b))
    let _ ← qExec (.inl (sender, .commit idD (a && b)))
    let _ ← qExec (.inl (sender, .proveAnd idA idB idD))
    let _ ← qExec (.inr (.inr (.inl (.readProof sender idD))))
    let _ ← qBack sender (.deliverCommit idA)
    let _ ← qBack sender (.deliverCommit idB)
    let _ ← qBack sender (.deliverCommit idD)
    deliverAuxCom sender (cap κ) κ idD κ
    match ← qExec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) with
    | .inr (.inl (.challenge (some es))) =>
      let _ ← qExec (.inr (.inr (.inl (.deliverChallenge sender idD es))))
      deliverAuxOpen sender (cap κ) κ idD idA idB es κ
      let _ ← qExec (.inr (.inr (.inl (.finishVerify sender idD))))
      let out ← qExec (.inl (1 - sender, .queryAnd idA idB idD))
      return decide (out = some (.andVerified sender idA idB idD))
    | _ => return false

private theorem deliverAuxCom_qb (sender : Fin 2) (c κ idD : ℕ) :
    ∀ m, OracleComp.IsQueryBounded (deliverAuxCom sender c κ idD m) (2 * m)
  | 0 => .pure _ 0
  | k + 1 => ((deliverAuxCom_qb sender c κ idD k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

private theorem deliverAuxOpen_qb (sender : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ∀ m, OracleComp.IsQueryBounded (deliverAuxOpen sender c κ idD idA idB es m) (3 * m)
  | 0 => .pure _ 0
  | k + 1 => ((deliverAuxOpen_qb sender c κ idD idA idB es k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind_pure).mono (by omega)

/-- `comAndWordHonestEnv cap sender idA idB idD a b κ z` makes at most `5 * κ + 12` total calls
(and external queries). -/
theorem comAndWordHonestEnv_isQueryBounded (cap : ℕ → ℕ) (sender : Fin 2) (idA idB idD : ℕ)
    (a b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (comAndWordHonestEnv cap sender idA idB idD a b κ z) (5 * κ + 12) := by
  have hq {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
      {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec Bool} {n : ℕ}
      (hk : ∀ r, OracleComp.IsQueryBounded (k r) n) :
      OracleComp.IsQueryBounded (qExec q >>= k) (n + 1) :=
    ((OracleComp.IsCostBounded.query _).bind hk).mono (by omega)
  have htail : ∀ (r : ComAndExecSpec (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))),
      OracleComp.IsQueryBounded (match r with
        | .inr (.inl (.challenge (some es))) => do
          let _ ← qExec (.inr (.inr (.inl (.deliverChallenge sender idD es))))
          deliverAuxOpen sender (cap κ) κ idD idA idB es κ
          let _ ← qExec (.inr (.inr (.inl (.finishVerify sender idD))))
          let out ← qExec (.inl (1 - sender, .queryAnd idA idB idD))
          return decide (out = some (.andVerified sender idA idB idD))
        | _ => return false) (3 * κ + 3) := by
    rintro (r | r | r)
    · exact .pure _ _
    · cases r with
      | challenge es? =>
        cases es? with
        | none => exact .pure _ _
        | some es =>
          exact (hq (n := 3 * κ + 2) fun _ =>
            (deliverAuxOpen_qb sender (cap κ) κ idD idA idB es κ).bind (m := 2) fun _ =>
              hq (n := 1) fun _ => hq (n := 0) fun _ => .pure _ 0).mono (by omega)
      | proofAnn _ | ack => exact .pure _ _
    · exact .pure _ _
  have hmid : OracleComp.IsQueryBounded (deliverAuxCom sender (cap κ) κ idD κ >>= fun _ =>
      qExec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) >>= _) (5 * κ + 4) :=
    ((deliverAuxCom_qb sender (cap κ) κ idD κ).bind (m := 3 * κ + 4) fun _ =>
      hq htail).mono (by omega)
  exact (hq fun _ => hq fun _ => hq fun _ => hq fun _ => hq fun _ =>
    hq fun _ => hq fun _ => hq fun _ => hmid).mono (by omega)

/-! ### Exact pull-model completeness for `comAndWordHonestEnv` -/

private abbrev updB (s : HCom2State) (sender : Fin 2) (f : HComState → HComState) : HCom2State :=
  { bank := Function.update s.bank sender (f (s.bank sender)) }

private def setB (s : HCom2State) (sender : Fin 2) (id : ℕ) (v : Bool) : HCom2State :=
  updB s sender fun bk => { bk with bits := Function.update bk.bits id (some v) }

private def delB (s : HCom2State) (sender : Fin 2) (id : ℕ) : HCom2State :=
  updB s sender fun bk => { bk with comDelivered := Function.update bk.comDelivered id true }

private def markPair {α : Type} [DecidableEq α] (f : α → Bool) (a b : ℕ → α) : ℕ → α → Bool
  | 0 => f
  | k + 1 => Function.update (Function.update (markPair f a b k) (a k) true) (b k) true

private theorem markPair_iff {α : Type} [DecidableEq α] (f : α → Bool) (a b : ℕ → α) :
    ∀ k x, markPair f a b k x = true ↔ f x = true ∨ ∃ r < k, x = a r ∨ x = b r
  | 0, _ => by simp [markPair]
  | k + 1, x => by
    dsimp only [markPair]
    have ih := markPair_iff f a b k x
    by_cases hb : x = b k
    · exact iff_of_true (by simp [hb]) (Or.inr ⟨k, Nat.lt_succ_self k, Or.inr hb⟩)
    · by_cases ha : x = a k
      · exact iff_of_true (by update_simp [ha, hb]) (Or.inr ⟨k, Nat.lt_succ_self k, Or.inl ha⟩)
      · update_simp [ha, hb, ih]
        grind

private theorem recordAux_get {bank : HComState} {c κ idD idA idB : ℕ} {es ts : List Bool} :
    ∀ k ≤ κ, ∀ r < k,
      (recordAuxOpen bank c κ idD idA idB es ts k).opened
        (andLin1 c κ idD idA r (es.getD r false)) = some (ts.getD r false) ∧
      (recordAuxOpen bank c κ idD idA idB es ts k).opened
        (andLin2 c κ idD idB r (es.getD r false) (ts.getD r false)) = some false
  | 0, _, _, hr => (Nat.not_lt_zero _ hr).elim
  | k + 1, hk, r, hr => by
    dsimp only [recordAuxOpen]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · have ih := recordAux_get (bank := bank) (c := c) (κ := κ) (idD := idD) (idA := idA)
        (idB := idB) (es := es) (ts := ts) k (Nat.le_of_succ_le hk) r hlt
      have hn1 : andLin1 c κ idD idA r (es.getD r false) ≠
          andLin1 c κ idD idA k (es.getD k false) := fun h => by
        cases h1 : es.getD r false <;> cases h2 : es.getD k false <;>
          simp only [andLin1, h1, h2, ↓reduceIte, Bool.false_eq_true, List.cons.injEq,
            reduceCtorEq, and_false] at h <;>
          exact Nat.ne_of_lt hlt (andRSlot_inj (by omega) (by omega) h.1).2
      have hn2 : andLin2 c κ idD idB r (es.getD r false) (ts.getD r false) ≠
          andLin2 c κ idD idB k (es.getD k false) (ts.getD k false) := fun h =>
        Nat.ne_of_lt hlt (andUSlot_inj (by omega) (by omega) (List.cons.inj h).1).2
      update_simp [andLin1_ne_andLin2, Ne.symm (andLin1_ne_andLin2 c κ _ _ _ _ _ _ _ _ _)] using ih
    · update_simp [andLin1_ne_andLin2]
      exact ⟨rfl, rfl⟩

private noncomputable def hStep (cap : ℕ → ℕ) (κ : ℕ)
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (s : ComAndHybridState × HCom2State) :
    PMF (ComAndExecSpec q × (ComAndHybridState × HCom2State)) :=
  Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle q).run s)

private theorem runWith_hBack {cap : ℕ → ℕ} {κ : ℕ} (b : HCom2Backdoor)
    (sρ : ComAndHybridState) (sσ : HCom2State) :
    hStep cap κ (.inr (.inr (.inr (.inr b)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr (sσ.stepBackdoor b).1)), (sρ, (sσ.stepBackdoor b).2)) :=
  (closeEval_comAndProtocol_subNet cap κ ∅ (.inr b) (sρ, sσ)).trans (by rw [routedPure_inr])

private theorem runWith_hDelCom {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hbi : ((sσ.bank sender).bits id).isSome = true) :
    hStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit id⟩)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr none)), (sρ, delB sσ sender id)) := by
  refine (runWith_hBack ⟨sender, .deliverCommit id⟩ sρ sσ).trans ?_
  simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, delB, updB, hab, hbi,
    Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem runWith_hDelOpen {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {l : List ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hop : ((sσ.bank sender).opened l).isSome = true) :
    hStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .deliverOpen l⟩)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr none)), (sρ, updB sσ sender fun b =>
        { b with openDelivered := Function.update b.openDelivered l true })) := by
  refine (runWith_hBack ⟨sender, .deliverOpen l⟩ sρ sσ).trans ?_
  simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, updB, hab, hop,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem runWith_deliverAuxCom (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (sρ : ComAndHybridState) (sσ : HCom2State) (hab : (sσ.bank sender).aborted = false) :
    ∀ k, (∀ r < k, ((sσ.bank sender).bits (andRSlot (cap κ) κ idD r)).isSome = true ∧
        ((sσ.bank sender).bits (andUSlot (cap κ) κ idD r)).isSome = true) →
      ProbOracleComp.runWith (hStep cap κ) (deliverAuxCom sender (cap κ) κ idD k) (sρ, sσ) =
        PMF.pure ((), (sρ, updB sσ sender fun b =>
          { b with comDelivered :=
              markPair b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) k }))
  | 0, _ => by
    cases sσ
    simp [deliverAuxCom, markPair, updB, runWith_norm]
  | k + 1, hbits => by
    let s1 := updB sσ sender fun b =>
      { b with comDelivered :=
          markPair b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) k }
    have hqR := runWith_hDelCom (cap := cap) (κ := κ) (sender := sender)
      (id := andRSlot (cap κ) κ idD k) (sρ := sρ) (sσ := s1)
      (by simp [s1, hab]) (by simp [s1, (hbits k (Nat.lt_succ_self k)).1])
    have hqU := runWith_hDelCom (cap := cap) (κ := κ) (sender := sender)
      (id := andUSlot (cap κ) κ idD k) (sρ := sρ) (sσ := delB s1 sender (andRSlot (cap κ) κ idD k))
      (by simp [s1, delB, updB, hab]) (by simp [s1, delB, updB, (hbits k (Nat.lt_succ_self k)).2])
    dsimp only [deliverAuxCom]
    simp only [runWith_norm]
    rw [runWith_deliverAuxCom cap κ sender idD sρ sσ hab k fun r hr =>
        hbits r (Nat.lt_succ_of_lt hr), PMF.pure_bind]
    simp only [runWith_norm, s1] at hqR hqU ⊢
    rw [hqR, PMF.pure_bind, hqU, PMF.pure_bind]
    simp only [delB, updB, Function.update_idem, Function.update_self, markPair]

private theorem runWith_deliverAuxOpen (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    {idD idA idB : ℕ} (es ts : List Bool) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hab : (sσ.bank sender).aborted = false) :
    ∀ k, (∀ r < k,
        (sσ.bank sender).opened (andLin1 (cap κ) κ idD idA r (es.getD r false)) =
          some (ts.getD r false) ∧
        (sσ.bank sender).opened
          (andLin2 (cap κ) κ idD idB r (es.getD r false) (ts.getD r false)) = some false) →
      ProbOracleComp.runWith (hStep cap κ)
        (deliverAuxOpen sender (cap κ) κ idD idA idB es k) (sρ, sσ) =
        PMF.pure ((), (sρ, updB sσ sender fun b =>
          let f1 r := andLin1 (cap κ) κ idD idA r (es.getD r false)
          let f2 r := andLin2 (cap κ) κ idD idB r (es.getD r false) (ts.getD r false)
          { b with openDelivered := markPair b.openDelivered f1 f2 k }))
  | 0, _ => by
    cases sσ
    simp [deliverAuxOpen, markPair, updB, runWith_norm]
  | k + 1, hop => by
    obtain ⟨hl1, hl2⟩ := hop k (Nat.lt_succ_self k)
    let f1 r := andLin1 (cap κ) κ idD idA r (es.getD r false)
    let f2 r := andLin2 (cap κ) κ idD idB r (es.getD r false) (ts.getD r false)
    let s1 := updB sσ sender fun b => { b with openDelivered := markPair b.openDelivered f1 f2 k }
    have hq1 : hStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .queryOpen (f1 k)⟩)))) (sρ, s1) =
        PMF.pure (.inr (.inr (.inr (some (.openedLin (f1 k) (ts.getD k false))))), (sρ, s1)) :=
      (runWith_hBack ⟨sender, .queryOpen (f1 k)⟩ sρ s1).trans (by
        simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, s1, updB, Function.update_self,
          f1, hl1, Function.update_idem])
    have hd1 := runWith_hDelOpen (cap := cap) (κ := κ) (sender := sender) (l := f1 k)
      (sρ := sρ) (sσ := s1) (by simp [s1, hab])
      (by
        simp only [s1, Function.update_self, f1]
        exact Option.isSome_iff_exists.mpr ⟨_, hl1⟩)
    let s2 := updB s1 sender fun b =>
      { b with openDelivered := Function.update b.openDelivered (f1 k) true }
    have hd2 := runWith_hDelOpen (cap := cap) (κ := κ) (sender := sender) (l := f2 k)
      (sρ := sρ) (sσ := s2) (by simp [s2, s1, hab])
      (by
        simp only [s2, s1, Function.update_self, f2]
        exact Option.isSome_iff_exists.mpr ⟨_, hl2⟩)
    dsimp only [deliverAuxOpen]
    simp only [runWith_norm]
    rw [runWith_deliverAuxOpen cap κ sender es ts sρ sσ hab k fun r hr =>
        hop r (Nat.lt_succ_of_lt hr), PMF.pure_bind]
    simp only [runWith_norm]
    rw [hq1, PMF.pure_bind, hd1, PMF.pure_bind, hd2, PMF.pure_bind]
    simp only [s2, s1, updB, Function.update_idem, Function.update_self, markPair, f1, f2]

private theorem hStep_commit_pure {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ} (v : Bool)
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hid : id < cap κ) (hρn : (sρ.proverBits sender id).isNone = true)
    (hlt : id < (sσ.bank sender).cap) (hσn : (sσ.bank sender).bits id = none) :
    hStep cap κ (.inl (sender, .commit id v)) (sρ, sσ) =
      PMF.pure (none, (sρ.setBit sender id v, setB sσ sender id v)) := by
  refine (closeEval_real_commit (Finset.notMem_empty sender) id v sρ sσ).trans ?_
  simp only [hid, hρn, decide_true, Bool.and_self, ↓reduceIte, HCom2State.stepInput,
    HComState.stepSender, hlt, hσn, Option.isNone_none, setB, updB]
  rfl

private theorem hStep_qbind {α : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {sρ sρ' : ComAndHybridState} {sσ sσ' : HCom2State} {r : ComAndExecSpec q}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (h : hStep cap κ q (sρ, sσ) = PMF.pure (r, (sρ', sσ'))) :
    ProbOracleComp.runWith (hStep cap κ) (qExec q >>= k) (sρ, sσ) =
      ProbOracleComp.runWith (hStep cap κ) (k r) (sρ', sσ') := by
  simp only [runWith_norm, h, PMF.pure_bind]

private theorem hStep_pbind {α β : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {c : ProbOracleComp ComAndExecSpec α} {k : α → ProbOracleComp ComAndExecSpec β}
    {sρ sρ' : ComAndHybridState} {sσ sσ' : HCom2State} {a : α}
    (h : ProbOracleComp.runWith (hStep cap κ) c (sρ, sσ) = PMF.pure (a, (sρ', sσ'))) :
    ProbOracleComp.runWith (hStep cap κ) (c >>= k) (sρ, sσ) =
      ProbOracleComp.runWith (hStep cap κ) (k a) (sρ', sσ') := by
  simp only [runWith_norm, h, PMF.pure_bind]

private theorem honest_tail_pure {cap : ℕ → ℕ} {sender : Fin 2} {idA idB idD : ℕ}
    {a b : Bool} {κ : ℕ} {rVec v : Fin κ → Bool} {sρ3 : ComAndHybridState} {sσ4 : HCom2State}
    (hpr : sρ3.proverProof sender idD = .committed idA idB (List.ofFn rVec))
    (hvr : sρ3.verifierProof sender idD = .challenged idA idB (List.ofFn v))
    (hpa : sρ3.proverBits sender idA = some a) (hpb : (sσ4.bank sender).bits idA = some a)
    (hbb : (sσ4.bank sender).bits idB = some b) (hbd : (sσ4.bank sender).bits idD = some (a && b))
    (haux : ∀ r : Fin κ,
      (sσ4.bank sender).bits (andRSlot (cap κ) κ idD r.val) = some (rVec r) ∧
      (sσ4.bank sender).bits (andUSlot (cap κ) κ idD r.val) = some (rVec r && b))
    (h4ab : (sσ4.bank sender).aborted = false)
    (hcd4Sent : (sσ4.bank sender).comDelivered (extCap cap κ) = false) :
    (ProbOracleComp.runWith (hStep cap κ) (do
      let _ ← qExec (.inr (.inr (.inl (.deliverChallenge sender idD (List.ofFn v)))))
      deliverAuxOpen sender (cap κ) κ idD idA idB (List.ofFn v) κ
      let _ ← qExec (.inr (.inr (.inl (.finishVerify sender idD))))
      let out ← qExec (.inl (1 - sender, .queryAnd idA idB idD))
      return decide (out = some (.andVerified sender idA idB idD))) (sρ3, sσ4)).map Prod.fst =
      PMF.pure true := by
  let es := List.ofFn v
  let sρ4 := sρ3.setProver sender idD (.responded idA idB)
  let sσ5 := updB sσ4 sender (applyOpenAux · (cap κ) κ idD idA idB a (List.ofFn rVec) es κ)
  let ts := List.ofFn fun r : Fin κ => rVec r ^^ (es.getD r.val false && a)
  obtain ⟨_, _, h5cd, _, h5ab, h5op⟩ := applyOpenAux_spec (sσ4.bank sender) (sσ4.bank sender)
    (cap κ) κ idD idA idB a b rVec es hpb hbb hbd haux (fun _ => by split_ifs <;> rfl) κ le_rfl
  let f1 r := andLin1 (cap κ) κ idD idA r (es.getD r false)
  let f2 r := andLin2 (cap κ) κ idD idB r (es.getD r false) (ts.getD r false)
  have h5op' : ∀ r < κ, (sσ5.bank sender).opened (f1 r) = some (ts.getD r false) ∧
      (sσ5.bank sender).opened (f2 r) = some false := fun r hr => by
    simpa only [sσ5, updB, Function.update_self, h5op, f1, f2, andLin1_not_user, andLin2_not_user,
      Bool.false_eq_true, ↓reduceIte] using recordAux_get κ le_rfl r hr
  let sσ6 := updB sσ5 sender fun bk =>
    { bk with openDelivered := markPair bk.openDelivered f1 f2 κ }
  have h6ab : (sσ6.bank sender).aborted = false := by simp [sσ6, sσ5, h5ab, h4ab]
  have hfv : evalVerifyAux (sσ6.bank sender) (cap κ) κ idD idA idB es κ = .accepted :=
    (evalVerifyAux_accepted_iff ..).mpr fun r hr => by
      simp only [sσ6, Function.update_self]
      exact ⟨ts.getD r false, (markPair_iff ..).mpr (Or.inr ⟨r, hr, Or.inl rfl⟩), (h5op' r hr).1,
        (markPair_iff ..).mpr (Or.inr ⟨r, hr, Or.inr rfl⟩), (h5op' r hr).2⟩
  rw [hStep_qbind (r := Sum.inr (Sum.inl .ack)) (sρ' := sρ4) (sσ' := sσ5)
      ((closeEval_real_deliverChallenge (C := ∅) sender idD es sρ3 sσ4).trans <| by
        simp only [Finset.notMem_empty, ↓reduceIte, es, List.length_ofFn, Option.getD_some,
          hpr, hpa]
        rfl),
    hStep_pbind (runWith_deliverAuxOpen cap κ sender es ts sρ4 sσ5
      (by simp [sσ5, h5ab, h4ab]) κ h5op'),
    hStep_qbind (r := Sum.inr (Sum.inl .ack))
      (sρ' := sρ4.setVerifier sender idD (.verified idA idB))
      (sσ' := sσ6) ((closeEval_real_finishVerify (C := ∅) sender idD sρ4 sσ6
        (by simp [HComState.stepReceiver, sσ6, sσ5, h5cd, hcd4Sent])).trans <| by
        simp only [Finset.notMem_empty, ↓reduceIte, h6ab, Bool.false_eq_true,
          show sρ4.verifierProof sender idD = .challenged idA idB es by simp [sρ4, hvr, es], hfv]
        rfl),
    hStep_qbind (r := some (.andVerified sender idA idB idD))
      (sρ' := sρ4.setVerifier sender idD (.verified idA idB)) (sσ' := sσ6)
      ((closeEval_real_queryAnd (Finset.notMem_empty (1 - sender)) idA idB idD _ sσ6).trans <| by
        simp only [sub_sub_cancel (1 : Fin 2) sender, decide_true, Bool.and_self, ↓reduceIte,
          ComAndHybridState.verifierProof_setVerifier, Function.update_self]
        rfl)]
  simp only [runWith_norm, pmf_norm, decide_true]

private abbrev honestRho (sender : Fin 2) (idA idB idD : ℕ) (a b : Bool) : ComAndHybridState :=
  ((({} : ComAndHybridState).setBit sender idA a).setBit sender idB b).setBit sender idD (a && b)

private abbrev honestSigma (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2) (idA idB idD : ℕ) (a b : Bool) :
    HCom2State :=
  setB (setB (setB (HCom2State.init (extCap cap κ)) sender idA a) sender idB b) sender idD (a && b)

private theorem honest_mid_pure {cap : ℕ → ℕ} {sender : Fin 2} {idA idB idD : ℕ}
    {a b : Bool} {κ : ℕ} {rVec : Fin κ → Bool} {sσ2 : HCom2State}
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD)
    (h2cd : (sσ2.bank sender).comDelivered (extCap cap κ) = false)
    (hab2 : (sσ2.bank sender).aborted = false)
    (h2a : (sσ2.bank sender).bits idA = some a) (h2b : (sσ2.bank sender).bits idB = some b)
    (h2d : (sσ2.bank sender).bits idD = some (a && b))
    (haux2 : ∀ r : Fin κ, (sσ2.bank sender).bits (andRSlot (cap κ) κ idD r.val) = some (rVec r) ∧
      (sσ2.bank sender).bits (andUSlot (cap κ) κ idD r.val) = some (rVec r && b)) :
    let sρ2 := (honestRho sender idA idB idD a b).setProver sender idD
      (.committed idA idB (List.ofFn rVec))
    (ProbOracleComp.runWith (hStep cap κ) (do
      let _ ← qExec (.inr (.inr (.inl (.readProof sender idD))))
      let _ ← qBack sender (.deliverCommit idA)
      let _ ← qBack sender (.deliverCommit idB)
      let _ ← qBack sender (.deliverCommit idD)
      deliverAuxCom sender (cap κ) κ idD κ
      match ← qExec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) with
      | .inr (.inl (.challenge (some es))) =>
        let _ ← qExec (.inr (.inr (.inl (.deliverChallenge sender idD es))))
        deliverAuxOpen sender (cap κ) κ idD idA idB es κ
        let _ ← qExec (.inr (.inr (.inl (.finishVerify sender idD))))
        let out ← qExec (.inl (1 - sender, .queryAnd idA idB idD))
        return decide (out = some (.andVerified sender idA idB idD))
      | _ => return false) (sρ2, sσ2)).map Prod.fst = PMF.pure true := by
  dsimp only
  let sρ1 := honestRho sender idA idB idD a b
  let sρ2 := sρ1.setProver sender idD (.committed idA idB (List.ofFn rVec))
  let sσ3 := delB (delB (delB sσ2 sender idA) sender idB) sender idD
  let sσ4 := updB sσ3 sender fun bk =>
    { bk with comDelivered :=
        markPair bk.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) κ }
  have h4ab : (sσ4.bank sender).aborted = false := by simp [sσ4, sσ3, delB, updB, hab2]
  have hcd4Sent : (sσ4.bank sender).comDelivered (extCap cap κ) = false :=
    Bool.eq_false_iff.mpr fun h => by
      rcases (markPair_iff ..).mp (by simpa [sσ4, updB] using h) with h0 | ⟨r, hr, h1 | h2⟩
      · simp [sσ3, delB, updB, (lt_of_lt_of_le hD (le_extCap cap κ)).ne',
          (lt_of_lt_of_le hB (le_extCap cap κ)).ne', (lt_of_lt_of_le hA (le_extCap cap κ)).ne',
          h2cd] at h0
      · exact (andRSlot_lt hD hr).ne' h1
      · exact (andUSlot_lt hD hr).ne' h2
  have hcd4 {id} (h : (sσ3.bank sender).comDelivered id = true) :
      (sσ4.bank sender).comDelivered id = true :=
    by simpa only [sσ4, updB, Function.update_self] using (markPair_iff ..).mpr (Or.inl h)
  have hch : hStep cap κ (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) (sρ2, sσ4) =
      (PMF.uniformOfFintype (Fin κ → Bool)).map fun v =>
        (.inr (.inl (.challenge (some (List.ofFn v)))),
          (sρ2.setVerifier sender idD (.challenged idA idB (List.ofFn v)), sσ4)) := by
    refine (closeEval_real_sendChallenge (C := ∅) sender idA idB idD sρ2 sσ4
      (by simp [HComState.stepReceiver, hcd4Sent])).trans ?_
    simp only [Finset.notMem_empty, ↓reduceIte, hA, hB, hD, h4ab, decide_true, Bool.not_false,
      Bool.and_true, beq_self_eq_true, show sρ2.verifierProof sender idD = .idle by simp [sρ2, sρ1],
      show (sρ2.proverProof sender idD).ann? = some (idA, idB) by simp [sρ2, ProverProofState.ann?],
      hcd4 (id := idA) (by simp [sσ3, delB, updB, hAD, hAB]),
      hcd4 (id := idB) (by simp [sσ3, delB, updB, hBD]),
      hcd4 (id := idD) (by simp [sσ3, delB, updB]),
      show evalCheckAuxCom (sσ4.bank sender) (cap κ) κ idD κ = true from
        (evalCheckAuxCom_iff ..).mpr fun r hr => by
          simp only [sσ4, Function.update_self]
          exact ⟨(markPair_iff ..).mpr (Or.inr ⟨r, hr, Or.inl rfl⟩),
            (markPair_iff ..).mpr (Or.inr ⟨r, hr, Or.inr rfl⟩)⟩,
      eval_sampleBits, PMF.map_comp, Function.comp_def]
    rfl
  rw [hStep_qbind (closeEval_real_readProof sender idD sρ2 sσ2),
    hStep_qbind (runWith_hDelCom hab2 (by simp [h2a])),
    hStep_qbind (runWith_hDelCom (by simp [delB, updB, hab2]) (by simp [delB, updB, h2b])),
    hStep_qbind (runWith_hDelCom (by simp [delB, updB, hab2]) (by simp [delB, updB, h2d])),
    hStep_pbind (runWith_deliverAuxCom cap κ sender idD sρ2 sσ3 (by simp [sσ3, delB, updB, hab2]) κ
      fun r hr => by simp [sσ3, delB, updB, (haux2 ⟨r, hr⟩).1, (haux2 ⟨r, hr⟩).2])]
  simp only [runWith_norm]
  rw [show hStep cap κ (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))
      (sρ2, updB sσ3 sender fun b =>
        { b with comDelivered :=
            markPair b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) κ }) = _
      from hch]
  simp only [pmf_norm]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun v _ =>
    honest_tail_pure (a := a) (b := b) (rVec := rVec) (v := v)
      (by simp [sρ2]) (by simp [sρ2]) (by simp [sρ2, sρ1, hAB, hAD])
      (by simp [sσ4, sσ3, delB, updB, h2a]) (by simp [sσ4, sσ3, delB, updB, h2b])
      (by simp [sσ4, sσ3, delB, updB, h2d])
      (fun r => by simp [sσ4, sσ3, delB, updB, (haux2 r).1, (haux2 r).2]) h4ab hcd4Sent

/-- Honest-run completeness of `comAndProtocol cap` on `comAndWordHonestEnv`: for any distinct
slots `idA, idB, idD < cap κ` and bits `a, b : Bool`, the pull-model execution outputs
`PMF.pure true`. -/
theorem eval_exec_comAndWordHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) {idA idB idD : ℕ}
    (a b : Bool) (κ : ℕ) (z : List Bool)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD) :
    (UC.exec (comAndProtocol cap) (dummyAdversary 2 _ _) ∅
      (comAndWordHonestEnv cap sender idA idB idD a b) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine ((congrArg (PMF.bind · _) (realMachine_init_eval cap κ ∅)).trans <|
    (PMF.pure_bind ..).trans (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom ..))).trans ?_
  change (ProbOracleComp.runWith (hStep cap κ) _ _).map Prod.fst = _
  have hExt : ∀ {id}, id < cap κ → id < extCap cap κ := fun h => lt_of_lt_of_le h (le_extCap cap κ)
  let sρ1 := honestRho sender idA idB idD a b
  let sσ1 := honestSigma cap κ sender idA idB idD a b
  have hProve : hStep cap κ (.inl (sender, .proveAnd idA idB idD)) (sρ1, sσ1) =
      (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec =>
        (none, (sρ1.setProver sender idD (.committed idA idB (List.ofFn rVec)),
          updB sσ1 sender (applyCommitAux · (cap κ) κ idD b (List.ofFn rVec) κ))) :=
    closeEval_real_proveAnd_go (a := a) (Finset.notMem_empty sender) (by simp [sρ1, honestRho])
      (by simp [sρ1, honestRho, hAB, hAD]) (by simp [sρ1, honestRho, hBD])
      (by simp [sρ1, honestRho])
  rw [comAndWordHonestEnv,
    hStep_qbind (hStep_commit_pure a hA rfl (hExt hA) rfl),
    hStep_qbind (hStep_commit_pure b hB (by simp [hAB.symm])
      (by simp [setB, updB, HCom2State.init, hExt hB])
      (by simp [setB, updB, HCom2State.init, hAB.symm])),
    hStep_qbind (hStep_commit_pure (a && b) hD (by simp [hBD.symm, hAD.symm])
      (by simp [setB, updB, HCom2State.init, hExt hD])
      (by simp [setB, updB, HCom2State.init, hAD.symm, hBD.symm]))]
  simp only [runWith_norm]
  rw [show hStep cap κ (.inl (sender, .proveAnd idA idB idD))
      (honestRho sender idA idB idD a b, honestSigma cap κ sender idA idB idD a b) = _ from hProve]
  simp only [pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rVec _ => ?_
  let sσ2 := updB sσ1 sender (applyCommitAux · (cap κ) κ idD b (List.ofFn rVec) κ)
  obtain ⟨_, h2cd, _, _, h2ab⟩ :=
    applyCommitAux_fields (sσ1.bank sender) (cap κ) κ idD b (List.ofFn rVec) κ
  obtain ⟨hbit_aux, hbit_other⟩ := applyCommitAux_bits (sσ1.bank sender) (cap κ) κ idD b rVec
    (by simp [sσ1, setB, updB, HCom2State.init, extCap]) hD (fun _ _ => by
      simp [sσ1, setB, updB, HCom2State.init, (lt_of_lt_of_le hA (le_andRSlot ..)).ne',
        (lt_of_lt_of_le hB (le_andRSlot ..)).ne', (lt_of_lt_of_le hD (le_andRSlot ..)).ne',
        (lt_of_lt_of_le hA (le_andUSlot ..)).ne', (lt_of_lt_of_le hB (le_andUSlot ..)).ne',
        (lt_of_lt_of_le hD (le_andUSlot ..)).ne']) κ le_rfl
  have hlt : ∀ id < cap κ, (sσ2.bank sender).bits id = (sσ1.bank sender).bits id :=
    fun id _ => by simpa [sσ2, updB] using hbit_other id fun _ _ => ⟨by grind, by grind⟩
  have hmid := honest_mid_pure (sender := sender) (a := a) (b := b) (rVec := rVec) (sσ2 := sσ2)
    hA hB hD hAB hAD hBD
    (by
      simp only [sσ2, Function.update_self, h2cd]
      simp [sσ1, setB, HCom2State.init])
    (by simpa [sσ2, sσ1, honestSigma, setB, updB, HCom2State.init] using h2ab)
    (by simp [hlt idA hA, sσ1, setB, updB, hAB, hAD])
    (by simp [hlt idB hB, sσ1, setB, updB, hBD])
    (by simp [hlt idD hD, sσ1, setB, updB])
    (fun r => by simpa [sσ2, updB] using hbit_aux r r.isLt)
  simp only [runWith_norm, pmf_norm] at hmid
  exact hmid

end Cslib.Crypto.Protocols.UC.TypedPush
