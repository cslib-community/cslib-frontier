/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.TotalOrder.Model
public import Cslib.Computability.Distributed.FLP.Consensus
import Cslib.Computability.Distributed.FLP.FairScheduler
import Cslib.Computability.Distributed.FLP.Impossibility
import CslibFrontier.Foundations.Data.List.IdxOfInjective

/-!
# One-Shot Total-Order Broadcast Reduction to `Cslib.FLP` Consensus & Impossibility

This module adapts any `f`-resilient one-shot `TotalOrderBroadcastAlg P M S Bool` into an
`f`-resilient `Cslib.FLP.Algorithm P M S` (`consensusOfTotalOrderBroadcast`,
`consensusOfTotalOrderBroadcast_consensus`, after [HadzilacosToueg1994], §7.2.1, Figure 13 &
Theorem 13, p. 58; [ChandraToueg1996], §7, p. 249), derives `f ≥ 1` impossibility via
`Cslib.FLP.Consensus.ge_one_not_exists` (`not_exists_oneShotTotalOrderBroadcast_ge_one`), and
proves that non-uniform `SolvesTotalOrderBroadcast f` implies `UniformTotalOrder` across all
reachable configurations (`uniformTotalOrder_of_solvesTotalOrderBroadcast`).

## Main definitions

* `Cslib.Distributed.CausalBroadcast.consensusOfTotalOrderBroadcast`: `Cslib.FLP.Algorithm P M S`
  adapter reducing binary consensus to one-shot `TotalOrderBroadcastAlg`.

## Main results

* `Cslib.Distributed.CausalBroadcast.consensusOfTotalOrderBroadcast_consensus`: any `f`-resilient
  one-shot `TotalOrderBroadcastAlg` over `Bool` yields an `f`-resilient `Cslib.FLP.Algorithm`.
* `Cslib.Distributed.CausalBroadcast.not_exists_oneShotTotalOrderBroadcast_ge_one`: impossibility
  for `f ≥ 1` crash-resilient one-shot `TotalOrderBroadcastAlg` when `2 ≤ Fintype.card P` and
  `[Nontrivial V]`.
* `Cslib.Distributed.CausalBroadcast.uniformTotalOrder_of_solvesTotalOrderBroadcast`: non-uniform
  `SolvesTotalOrderBroadcast f` implies `UniformTotalOrder` across all reachable configurations.

## References

* [T. D. Chandra, S. Toueg, *Unreliable failure detectors for reliable distributed
  systems*][ChandraToueg1996]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
* [H. Völzer, *A constructive proof for FLP*][Volzer2004]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib Cslib.ωSequence Multiset Set

section FLPReduction

variable {P M S : Type*}

/-- Convert a `BcastEvent P M Bool` into the isomorphic `Cslib.FLP.Message P M`. -/
private def bcastEventToFLP (e : BcastEvent P M Bool) : Cslib.FLP.Message P M :=
  ⟨e.dest, e.evt⟩

private theorem bcastEventToFLP_injective : Function.Injective (@bcastEventToFLP P M) := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

/-- One-shot initial-broadcast reduction adapter from `TotalOrderBroadcastAlg P M S Bool` to
`Cslib.FLP.Algorithm P M S` (toward #7297, after [HadzilacosToueg1994], §7.2.1, Figure 13, p. 58
and [ChandraToueg1996], §7, p. 249): each process `p` broadcasts its initial boolean input `inp p`
upon receiving `⟨p, Sum.inl (inp p)⟩` and decides the payload of the first message delivered in its
local delivery log (latched write-once by `Cslib.FLP.Algorithm.recvMsg`). -/
@[expose]
def consensusOfTotalOrderBroadcast (π : TotalOrderBroadcastAlg P M S Bool) :
    Cslib.FLP.Algorithm P M S where
  init := π.init
  next m ps := π.next ⟨m.dest, m.msg⟩ ps.state
  send m ps :=
    (π.send ⟨m.dest, m.msg⟩ ps.state).map (fun env => ⟨env.dest, Sum.inr env.body⟩)
  out m ps := ((π.deliver ⟨m.dest, m.msg⟩ ps.state).head?).map BcastMsg.payload

private def projFLPState (s : BcastState P M S Bool) : Cslib.FLP.State P M S where
  msgs := s.msgs.map bcastEventToFLP
  proc p := ⟨(s.proc p).state, ((s.proc p).delivered.head?).map BcastMsg.payload⟩

private theorem projFLPState_start [Fintype P] (π : TotalOrderBroadcastAlg P M S Bool)
    (inp : P → Bool) :
    projFLPState (π.start inp) = (consensusOfTotalOrderBroadcast π).start inp := by
  simp [projFLPState, TotalOrderBroadcastAlg.start, Cslib.FLP.Algorithm.start,
    consensusOfTotalOrderBroadcast, bcastEventToFLP, Function.comp_def]

private theorem projFLPState_recvEvent [DecidableEq P] [DecidableEq M]
    (π : TotalOrderBroadcastAlg P M S Bool)
    (e : BcastEvent P M Bool) (s : BcastState P M S Bool) :
    projFLPState (π.recvEvent e s) =
      (consensusOfTotalOrderBroadcast π).recvMsg (bcastEventToFLP e) (projFLPState s) := by
  have herase : (s.msgs.erase e).map bcastEventToFLP =
      (s.msgs.map bcastEventToFLP).erase (bcastEventToFLP e) :=
    Multiset.map_erase bcastEventToFLP bcastEventToFLP_injective e s.msgs
  rcases e with ⟨ed, eev⟩
  simp only [projFLPState, TotalOrderBroadcastAlg.recvEvent, Cslib.FLP.Algorithm.recvMsg,
    consensusOfTotalOrderBroadcast, bcastEventToFLP, Multiset.map_add,
    Multiset.map_map, Function.comp_def, herase]
  congr 1
  funext q
  by_cases hq : q = ed
  · subst hq
    simp only [↓reduceIte]
    congr 1
    have hhead : ∀ l₁ l₂ : List (BcastMsg P Bool),
        Option.map BcastMsg.payload (l₁ ++ l₂).head? =
          if (Option.map BcastMsg.payload l₁.head?).isNone = true then
            Option.map BcastMsg.payload l₂.head?
          else Option.map BcastMsg.payload l₁.head? :=
      fun l₁ _ => by cases l₁ <;> rfl
    exact hhead _ _
  · simp [hq]

private def bcastStepOpt {V : Type*} [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V)
    (s : BcastState P M S V) : BcastAction P M V → BcastState P M S V
  | some e => π.recvEvent e s
  | none => s

/-- Crash-faultiness is invariant across runs whose pending message multisets and action streams
are related by a destination-preserving event map `f`. -/
private theorem msgSim_faulty_iff {St₁ St₂ E₁ E₂ : Type*}
    {msgs₁ : St₁ → Multiset E₁} {dest₁ : E₁ → P}
    {msgs₂ : St₂ → Multiset E₂} {dest₂ : E₂ → P}
    {f : E₁ → E₂} (hf_dest : ∀ e, dest₂ (f e) = dest₁ e)
    {ss₁ : ωSequence St₁} {xs₁ : ωSequence (Option E₁)}
    {ss₂ : ωSequence St₂} {xs₂ : ωSequence (Option E₂)}
    (hmsgs : ∀ k, msgs₂ (ss₂ k) = (msgs₁ (ss₁ k)).map f)
    (hxs : ∀ k, xs₂ k = (xs₁ k).map f) (p : P) :
    (∃ k, (∃ e ∈ msgs₁ (ss₁ k), dest₁ e = p) ∧
        ∀ j, k ≤ j → ∀ e', xs₁ j = some e' → dest₁ e' ≠ p) ↔
    (∃ k, (∃ m ∈ msgs₂ (ss₂ k), dest₂ m = p) ∧
        ∀ j, k ≤ j → ∀ m', xs₂ j = some m' → dest₂ m' ≠ p) := by
  constructor
  · rintro ⟨k, ⟨e, he, hdest⟩, hstop⟩
    refine ⟨k, ⟨f e, hmsgs k ▸ Multiset.mem_map_of_mem f he, (hf_dest e).trans hdest⟩,
      fun j hkj m' hxj => ?_⟩
    rw [hxs j, Option.map_eq_some_iff] at hxj
    obtain ⟨e', hxj', rfl⟩ := hxj
    exact (hf_dest e').symm ▸ hstop j hkj e' hxj'
  · rintro ⟨k, ⟨m, hm, hdest⟩, hstop⟩
    rw [hmsgs k, Multiset.mem_map] at hm
    obtain ⟨e, he, rfl⟩ := hm
    exact ⟨k, ⟨e, he, (hf_dest e).symm.trans hdest⟩, fun j hkj e' hxj =>
      (hf_dest e') ▸ hstop j hkj (f e') ((hxs j).trans (congrArg (Option.map f) hxj))⟩

/-- Process fairness is invariant across runs whose pending message multisets and action streams
are related by an injective destination-preserving event map `f`. -/
private theorem msgSim_fair_iff {St₁ St₂ E₁ E₂ : Type*}
    {msgs₁ : St₁ → Multiset E₁} {dest₁ : E₁ → P}
    {msgs₂ : St₂ → Multiset E₂} {dest₂ : E₂ → P}
    {f : E₁ → E₂} (hf_inj : Function.Injective f) (hf_dest : ∀ e, dest₂ (f e) = dest₁ e)
    {ss₁ : ωSequence St₁} {xs₁ : ωSequence (Option E₁)}
    {ss₂ : ωSequence St₂} {xs₂ : ωSequence (Option E₂)}
    (hmsgs : ∀ k, msgs₂ (ss₂ k) = (msgs₁ (ss₁ k)).map f)
    (hxs : ∀ k, xs₂ k = (xs₁ k).map f) (p : P) :
    (∀ e, dest₁ e = p → ∀ k, e ∈ msgs₁ (ss₁ k) → ∃ j, k ≤ j ∧ xs₁ j = some e) ↔
    (∀ m, dest₂ m = p → ∀ k, m ∈ msgs₂ (ss₂ k) → ∃ j, k ≤ j ∧ xs₂ j = some m) := by
  constructor
  · intro hf m hdest k hm
    rw [hmsgs k, Multiset.mem_map] at hm
    obtain ⟨e, he, rfl⟩ := hm
    obtain ⟨j, hkj, hxj⟩ := hf e ((hf_dest e).symm.trans hdest) k he
    exact ⟨j, hkj, (hxs j).trans (congrArg (Option.map f) hxj)⟩
  · intro hf e hdest k he
    obtain ⟨j, hkj, hxj⟩ :=
      hf (f e) ((hf_dest e).trans hdest) k (hmsgs k ▸ Multiset.mem_map_of_mem f he)
    rw [hxs j, Option.map_eq_some_iff] at hxj
    obtain ⟨e', hxj', hfe⟩ := hxj
    exact ⟨j, hkj, hf_inj hfe ▸ hxj'⟩

/-- Transfer `AdmissibleRun` along equivalences of crash-faultiness and process fairness. -/
private theorem bcastAdmissible_of_equiv {V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    {π : TotalOrderBroadcastAlg P M S V} {inp : P → V} {f : ℕ}
    {ss : ωSequence (BcastState P M S V)} {xs : ωSequence (BcastAction P M V)}
    {P_faulty P_fair : P → Prop}
    (h0 : ss 0 = π.start inp) (he : π.lts.OmegaExecution ss xs)
    (hfair_run : ∀ p, P_faulty p ∨ P_fair p) (hnum : {p | P_faulty p}.ncard ≤ f)
    (hfault : ∀ p, P_faulty p ↔ TotalOrderBroadcastAlg.BcastProcFaulty p ss xs)
    (hfair : ∀ p, P_fair p ↔ TotalOrderBroadcastAlg.BcastProcFair p ss xs) :
    π.AdmissibleRun inp f ss xs := by
  refine ⟨h0, he, fun p => (hfair_run p).imp (hfault p).mp (hfair p).mp, ?_⟩
  have hset : {p | TotalOrderBroadcastAlg.BcastProcFaulty p ss xs} = {p | P_faulty p} := by
    ext p
    exact (hfault p).symm
  simpa [TotalOrderBroadcastAlg.bcastNumProcFaulty, hset] using hnum

/-- Shared execution-lifting kernel for `TotalOrderBroadcastAlg`: given any source `Option`-action
execution `(ss₁, xs₁)`, a state simulation relation `Rel`, and a partial event map `liftAct`,
constructs the lifted target execution `(ss₂, xs₂)` preserving `Rel` at every step. -/
private theorem liftBcastRun_of_mapEvt {St₁ E₁ V : Type*}
    [DecidableEq P] [DecidableEq M] [DecidableEq V]
    {lts₁ : LTS St₁ (Option E₁)} {π : TotalOrderBroadcastAlg P M S V}
    (Rel : St₁ → BcastState P M S V → Prop)
    (liftAct : E₁ → Option (BcastEvent P M V))
    (hnone : ∀ {u u'}, lts₁.Tr u none u' → u' = u)
    (hstep : ∀ {u u' e₁ s}, lts₁.Tr u (some e₁) u' → Rel u s →
      ∃ e₂ ∈ s.msgs, liftAct e₁ = some e₂ ∧ Rel u' (π.recvEvent e₂ s))
    {s₀ : BcastState P M S V} {ss₁ : ωSequence St₁} {xs₁ : ωSequence (Option E₁)}
    (h0 : Rel (ss₁ 0) s₀) (he : lts₁.OmegaExecution ss₁ xs₁) :
    ∃ ss₂ xs₂,
      ss₂ 0 = s₀ ∧
      (∀ k, xs₂ k = (xs₁ k).bind liftAct) ∧
      (∀ k, Rel (ss₁ k) (ss₂ k)) ∧
      π.lts.OmegaExecution ss₂ xs₂ := by
  let xs₂ : ωSequence (BcastAction P M V) := xs₁.map (·.bind liftAct)
  let ss₂ : ωSequence (BcastState P M S V) :=
    ωSequence.mk (Nat.rec s₀ fun k acc => bcastStepOpt π acc (xs₂ k))
  have hrel : ∀ k, Rel (ss₁ k) (ss₂ k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have htr := he k
      cases hact : xs₁ k with
      | none =>
        rw [hact] at htr
        simpa [ss₂, xs₂, ωSequence.get_map, bcastStepOpt, hact, hnone htr] using ih
      | some e₁ =>
        rw [hact] at htr
        obtain ⟨e₂, _, hl, hrel'⟩ := hstep htr ih
        simpa [ss₂, xs₂, ωSequence.get_map, bcastStepOpt, hact, hl] using hrel'
  refine ⟨ss₂, xs₂, rfl, fun _ => rfl, hrel, fun k => ?_⟩
  have htr := he k
  cases hact : xs₁ k with
  | none => simp [ss₂, xs₂, ωSequence.get_map, hact, TotalOrderBroadcastAlg.lts, bcastStepOpt]
  | some e₁ =>
    rw [hact] at htr
    obtain ⟨e₂, he₂, hl, _⟩ := hstep htr (hrel k)
    have hxk : xs₂ k = some e₂ := by simp [xs₂, ωSequence.get_map, hact, hl]
    rw [hxk]
    exact ⟨he₂, by simp [ss₂, bcastStepOpt, hxk]⟩

/-- Lift an infinite execution of a `Cslib.FLP.Algorithm` back to a `TotalOrderBroadcastAlg` along
a state projection `proj` and an injective destination-preserving event embedding `mapEvt` with
left partial inverse `unEvt`. -/
private theorem liftFLPToBcast {M' V : Type*}
    [DecidableEq P] [DecidableEq M] [DecidableEq M'] [DecidableEq V]
    {a : Cslib.FLP.Algorithm P M' S} {π : TotalOrderBroadcastAlg P M S V}
    {mapEvt : BcastEvent P M V → Cslib.FLP.Message P M'}
    (hmap_inj : Function.Injective mapEvt) (hmap_dest : ∀ e, (mapEvt e).dest = e.dest)
    (unEvt : Cslib.FLP.Message P M' → Option (BcastEvent P M V))
    (hun : ∀ e, unEvt (mapEvt e) = some e)
    (proj : BcastState P M S V → Cslib.FLP.State P M' S)
    (hproj_msgs : ∀ s, (proj s).msgs = s.msgs.map mapEvt)
    (hproj_step : ∀ e s, proj (π.recvEvent e s) = a.recvMsg (mapEvt e) (proj s))
    {s₀ : BcastState P M S V} {ss : ωSequence (Cslib.FLP.State P M' S)}
    {xs : ωSequence (Cslib.FLP.Action P M')}
    (h0 : ss 0 = proj s₀) (he : a.lts.OmegaExecution ss xs) :
    ∃ ss_b xs_b,
      ss_b 0 = s₀ ∧
      (∀ k, xs_b k = (xs k).bind unEvt) ∧
      (∀ k, ss k = proj (ss_b k)) ∧
      π.lts.OmegaExecution ss_b xs_b ∧
      (∀ p, Cslib.FLP.ProcFaulty p ss xs ↔ TotalOrderBroadcastAlg.BcastProcFaulty p ss_b xs_b) ∧
      (∀ p, Cslib.FLP.ProcFair p ss xs ↔ TotalOrderBroadcastAlg.BcastProcFair p ss_b xs_b) := by
  obtain ⟨ss_b, xs_b, hs0_b, hxs_b, hproj, he_b⟩ :=
    liftBcastRun_of_mapEvt (lts₁ := a.lts) (π := π) (fun u s => u = proj s) unEvt
      (fun htr => (Cslib.FLP.Algorithm.tr_none htr).symm)
      (fun {u u' m s} htr hu => by
        rcases htr with ⟨hmem, rfl⟩
        rw [hu, hproj_msgs, Multiset.mem_map] at hmem
        obtain ⟨e, he_mem, rfl⟩ := hmem
        exact ⟨e, he_mem, hun e, hu.symm ▸ (hproj_step e s).symm⟩) h0 he
  have hxs_map : ∀ k, xs k = (xs_b k).map mapEvt := fun k => by
    have htr := he k
    cases hact : xs k with
    | none => simp [hxs_b k, hact]
    | some m =>
      rw [hact] at htr
      rcases htr with ⟨hmem, _⟩
      rw [hproj k, hproj_msgs, Multiset.mem_map] at hmem
      obtain ⟨e, _, rfl⟩ := hmem
      simp [hxs_b k, hact, hun e]
  have hmsgs : ∀ k, (ss k).msgs = (ss_b k).msgs.map mapEvt := fun k => by
    rw [hproj k, hproj_msgs]
  exact ⟨ss_b, xs_b, hs0_b, hxs_b, hproj, he_b,
    fun p => (msgSim_faulty_iff hmap_dest hmsgs hxs_map p).symm,
    fun p => (msgSim_fair_iff hmap_inj hmap_dest hmsgs hxs_map p).symm⟩

/-- Extend any finite execution `a.lts.MTr s₀ xl s` of a `Cslib.FLP.Algorithm` to an infinite
execution where every process is `Cslib.FLP.ProcFair`. -/
private theorem flp_fair_extension {M' : Type*} [DecidableEq P] [DecidableEq M']
    (a : Cslib.FLP.Algorithm P M' S) {s₀ s : Cslib.FLP.State P M' S}
    {xl : List (Cslib.FLP.Action P M')} (hmtr : a.lts.MTr s₀ xl s) :
    ∃ ss xs_tail, ss 0 = s₀ ∧ ss xl.length = s ∧
      a.lts.OmegaExecution ss (xl ++ω xs_tail) ∧
      ∀ p, Cslib.FLP.ProcFair p ss (xl ++ω xs_tail) := by
  obtain ⟨ss_tail, he_tail, hs0_tail, _, _, _, hfair_tail⟩ :=
    Cslib.FLP.FairScheduler.fair_omegaExecution
      (Cslib.FLP.PseudoConsensus.simpleDeliver_fair (a := a) Set.univ) s trivial
  let xs_tail := (a.fairSegActions (a.simpleDeliver Set.univ) Set.univ s).flatten
  obtain ⟨ss_full, he_full, hs0_full, hsK_full, hdrop_ss⟩ :=
    LTS.OmegaExecution.append hmtr he_tail hs0_tail
  have hfair_full : ∀ p, Cslib.FLP.ProcFair p ss_full (xl ++ω xs_tail) := by
    intro p
    rw [← Cslib.FLP.Algorithm.drop_procFair_iff he_full p xl.length, hdrop_ss,
      ωSequence.drop_append_ωSequence]
    exact hfair_tail p (Set.mem_univ p)
  exact ⟨ss_full, xs_tail, hs0_full, hsK_full, he_full, hfair_full⟩

private theorem liftAdmissibleRun [Fintype P] [DecidableEq P] [DecidableEq M]
    (π : TotalOrderBroadcastAlg P M S Bool) {inp : P → Bool} {f : ℕ}
    {ss : ωSequence (Cslib.FLP.State P M S)} {xs : ωSequence (Cslib.FLP.Action P M)}
    (hadm : (consensusOfTotalOrderBroadcast π).AdmissibleRun inp f ss xs) :
    ∃ ss_b xs_b,
      (∀ k, ss k = projFLPState (ss_b k)) ∧
      π.AdmissibleRun inp f ss_b xs_b ∧
      (∀ p, Cslib.FLP.ProcFair p ss xs ↔ TotalOrderBroadcastAlg.BcastProcFair p ss_b xs_b) := by
  rcases hadm with ⟨hs0, he, hfair_run, hnum⟩
  obtain ⟨ss_b, xs_b, hs0_b, _, hproj, he_b, hfault, hfair⟩ := liftFLPToBcast
    bcastEventToFLP_injective (fun _ => rfl) (fun m => some ⟨m.dest, m.msg⟩) (fun ⟨_, _⟩ => rfl)
    projFLPState (fun _ => rfl) (projFLPState_recvEvent π)
    (hs0.trans (projFLPState_start π inp).symm) he
  exact ⟨ss_b, xs_b, hproj, bcastAdmissible_of_equiv hs0_b he_b hfair_run hnum hfault hfair, hfair⟩

/-- One-shot initial-broadcast reduction step from `TotalOrderBroadcastAlg` to binary Consensus in
`Cslib.FLP` (toward #7297, after [HadzilacosToueg1994], §7.2.1, Figure 13 & Theorem 13, p. 58 and
[ChandraToueg1996], §7, p. 249): for every fault bound `f : ℕ`, if `π` solves `f`-resilient
one-shot `SolvesTotalOrderBroadcast` over `Bool`, then `consensusOfTotalOrderBroadcast π` solves
`f`-resilient `Cslib.FLP.Algorithm.Consensus`. -/
theorem consensusOfTotalOrderBroadcast_consensus [Fintype P] [DecidableEq P] [DecidableEq M]
    {π : TotalOrderBroadcastAlg P M S Bool} {f : ℕ}
    (hπ : π.SolvesTotalOrderBroadcast f) :
    (consensusOfTotalOrderBroadcast π).Consensus f := by
  obtain ⟨⟨hval, hint, hagr⟩, htot⟩ := hπ
  let a := consensusOfTotalOrderBroadcast π
  refine ⟨?_, ?_⟩
  · intro inp s ⟨xl, hmtr⟩
    obtain ⟨ss, xs_tail, hs0, hsK, he, hfair_all⟩ := flp_fair_extension a hmtr
    have hadmf : a.AdmissibleRun inp f ss (xl ++ω xs_tail) :=
      Cslib.FLP.AdmissibleRun.fault_mono (Nat.zero_le f)
        (Cslib.FLP.AdmissibleRun.fault_zero.mpr ⟨hs0, he, hfair_all⟩)
    obtain ⟨ss_b, xs_b, hproj, hadm_b, hfair_iff⟩ := liftAdmissibleRun π hadmf
    have he_b : π.lts.OmegaExecution ss_b xs_b := hadm_b.2.1
    have hfair_b : ∀ p, TotalOrderBroadcastAlg.BcastProcFair p ss_b xs_b := fun p =>
      (hfair_iff p).mp (hfair_all p)
    let K := xl.length
    have hextract_head : ∀ p b, s.ProcDecided p b →
        ∃ d, ((ss_b K).proc p).delivered.head? = some d ∧ d.payload = b := by
      intro p b hdec
      rw [← hsK, hproj K] at hdec
      simp only [Cslib.FLP.State.ProcDecided, projFLPState, Option.map_eq_some_iff] at hdec
      exact hdec
    refine ⟨?_, ?_⟩
    · rintro b₁ b₂ ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
      obtain ⟨d₁, hd₁_head, rfl⟩ := hextract_head p₁ b₁ hp₁
      obtain ⟨d₂, hd₂_head, rfl⟩ := hextract_head p₂ b₂ hp₂
      have hd₁_mem_K : d₁ ∈ ((ss_b K).proc p₁).delivered := List.mem_of_head? hd₁_head
      have hd₂_mem_K : d₂ ∈ ((ss_b K).proc p₂).delivered := List.mem_of_head? hd₂_head
      obtain ⟨K₁, hd₁_p₂⟩ :=
        hagr inp ss_b xs_b hadm_b p₁ p₂ (hfair_b p₁) (hfair_b p₂) d₁ K hd₁_mem_K
      obtain ⟨K₂, hd₂_p₁⟩ :=
        hagr inp ss_b xs_b hadm_b p₂ p₁ (hfair_b p₂) (hfair_b p₁) d₂ K hd₂_mem_K
      let M_idx := max K (max K₁ K₂)
      have hpref : ∀ p k, k ≤ M_idx →
          ((ss_b k).proc p).delivered <+: ((ss_b M_idx).proc p).delivered :=
        fun p _ hk => π.mTr_delivered_prefix (he_b.extract_mTr hk) p
      have hhead : ∀ p d, ((ss_b K).proc p).delivered.head? = some d →
          ∃ l, ((ss_b M_idx).proc p).delivered = d :: l := fun p d h => by
        obtain ⟨t, ht⟩ := hpref p K (Nat.le_max_left _ _)
        obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp h
        exact ⟨l ++ t, by rw [← ht, hl, List.cons_append]⟩
      obtain ⟨l₁, hl₁⟩ := hhead p₁ d₁ hd₁_head
      obtain ⟨l₂, hl₂⟩ := hhead p₂ d₂ hd₂_head
      have hd₂_M₁ := (hpref p₁ K₂ (by omega)).subset hd₂_p₁
      have hd₁_M₂ := (hpref p₂ K₁ (by omega)).subset hd₁_p₂
      by_cases hdeq : d₁ = d₂
      · rw [hdeq]
      · have hord := htot inp ss_b xs_b hadm_b p₁ p₂ (hfair_b p₁) (hfair_b p₂)
          d₁ d₂ M_idx M_idx (by simp [hl₁]) hd₂_M₁ hd₁_M₂ (by simp [hl₂])
        rw [hl₁, hl₂] at hord
        simp [List.idxOf_cons_ne, hdeq, Ne.symm hdeq] at hord
    · rintro b ⟨p, hp⟩
      obtain ⟨d, hd_head, rfl⟩ := hextract_head p b hp
      have hd_mem : d ∈ ((ss_b K).proc p).delivered := List.mem_of_head? hd_head
      have hd_eq := (hint inp ss_b xs_b hadm_b p (hfair_b p) K).2 d hd_mem
      exact ⟨d.sender, (congrArg BcastMsg.payload hd_eq).symm⟩
  · intro inp ss xs hadm p
    rcases hadm.2.2.1 p with hfaulty | hfair
    · exact Or.inl hfaulty
    · right
      obtain ⟨ss_b, xs_b, hproj, hadm_b, hfair_iff⟩ := liftAdmissibleRun π hadm
      obtain ⟨k, hk_mem⟩ := hval inp ss_b xs_b hadm_b p ((hfair_iff p).mp hfair)
      cases hl : ((ss_b k).proc p).delivered with
      | nil => simp [hl] at hk_mem
      | cons d₀ rest =>
        refine ⟨k, d₀.payload, ?_⟩
        rw [hproj k]
        change (((ss_b k).proc p).delivered.head?).map BcastMsg.payload = some d₀.payload
        simp [hl]

/-- Restrict a `TotalOrderBroadcastAlg P M S V` along two distinct values `v₀ ≠ v₁ : V` to obtain a
boolean `TotalOrderBroadcastAlg P M S Bool`. -/
private def comapBoolPayload {V : Type*} [DecidableEq V] (v₀ v₁ : V)
    (π : TotalOrderBroadcastAlg P M S V) : TotalOrderBroadcastAlg P M S Bool where
  init := π.init
  next e st := π.next ⟨e.dest, e.evt.map (fun b => if b then v₁ else v₀) id⟩ st
  send e st := π.send ⟨e.dest, e.evt.map (fun b => if b then v₁ else v₀) id⟩ st
  deliver e st :=
    (π.deliver ⟨e.dest, e.evt.map (fun b => if b then v₁ else v₀) id⟩ st).map
      (fun m => ⟨m.sender, decide (m.payload = v₁)⟩)

private theorem solvesTotalOrderBroadcast_comapBoolPayload [Fintype P]
    [DecidableEq P] [DecidableEq M]
    {V : Type*} [DecidableEq V] {v₀ v₁ : V} (hne : v₀ ≠ v₁)
    {π : TotalOrderBroadcastAlg P M S V} {f : ℕ}
    (hπ : π.SolvesTotalOrderBroadcast f) :
    (comapBoolPayload v₀ v₁ π).SolvesTotalOrderBroadcast f := by
  let enc : Bool → V := fun b => if b then v₁ else v₀
  let dec : V → Bool := fun v => decide (v = v₁)
  have hdec_enc : ∀ b, dec (enc b) = b := fun b => by cases b <;> simp [enc, dec, hne]
  let mapEvt : BcastEvent P M Bool → BcastEvent P M V := fun e => ⟨e.dest, e.evt.map enc id⟩
  have hmapEvt_inj : Function.Injective mapEvt := fun ⟨_, _⟩ ⟨_, _⟩ h => by
    simp only [mapEvt, BcastEvent.mk.injEq] at h
    rw [h.1, Sum.map_injective.2 ⟨Function.LeftInverse.injective hdec_enc,
      Function.injective_id⟩ h.2]
  let mapMsg : BcastMsg P V → BcastMsg P Bool := fun m => ⟨m.sender, dec m.payload⟩
  let πB := comapBoolPayload v₀ v₁ π
  let Rel (sB : BcastState P M S Bool) (sV : BcastState P M S V) : Prop :=
    sV.msgs = sB.msgs.map mapEvt ∧
    ∀ p, (sB.proc p).state = (sV.proc p).state ∧
      (sB.proc p).delivered = ((sV.proc p).delivered).map mapMsg
  have hlift : ∀ inp ssB xsB, πB.AdmissibleRun inp f ssB xsB →
      ∃ ssV xsV, π.AdmissibleRun (enc ∘ inp) f ssV xsV ∧
        (∀ k p, ((ssB k).proc p).delivered = (((ssV k).proc p).delivered).map mapMsg) ∧
        (∀ p, TotalOrderBroadcastAlg.BcastProcFair p ssB xsB ↔
          TotalOrderBroadcastAlg.BcastProcFair p ssV xsV) := by
    rintro inp ssB xsB ⟨hs0B, heB, hfairRunB, hnumB⟩
    obtain ⟨ssV, xsV, hs0V, hxsV, hrel, heV⟩ :=
      liftBcastRun_of_mapEvt (lts₁ := πB.lts) (π := π) (s₀ := π.start (enc ∘ inp)) Rel
        (some ∘ mapEvt) (fun h => h)
        (fun {u u' e s} htr ⟨hmsgs, hproc⟩ => by
          rcases htr with ⟨he_mem, rfl⟩
          refine ⟨mapEvt e, hmsgs ▸ Multiset.mem_map_of_mem mapEvt he_mem, rfl, ?_, fun q => ?_⟩
          · have herase := hmsgs ▸ Multiset.map_erase mapEvt hmapEvt_inj e u.msgs
            simp [TotalOrderBroadcastAlg.recvEvent, πB, comapBoolPayload, Multiset.map_add,
              Multiset.map_map, Function.comp_def, herase, (hproc e.dest).1, mapEvt, enc]
          · by_cases hq : q = e.dest
            · subst hq
              simp [TotalOrderBroadcastAlg.recvEvent, πB, comapBoolPayload, (hproc e.dest).1,
                (hproc e.dest).2, mapEvt, mapMsg, enc, dec]
            · simp [TotalOrderBroadcastAlg.recvEvent, hq, mapEvt, hproc q])
        (hs0B ▸ by
          simp [Rel, TotalOrderBroadcastAlg.start, πB, comapBoolPayload, mapEvt, Function.comp_def])
        heB
    have hxsV_map : ∀ k, xsV k = (xsB k).map mapEvt := fun k => by
      simpa [Option.map_eq_bind] using hxsV k
    have hfair_iff := msgSim_fair_iff (dest₁ := BcastEvent.dest) (dest₂ := BcastEvent.dest)
      hmapEvt_inj (fun _ => rfl) (fun k => (hrel k).1) hxsV_map
    have hfault_iff := msgSim_faulty_iff (dest₁ := BcastEvent.dest) (dest₂ := BcastEvent.dest)
      (f := mapEvt) (fun _ => rfl) (fun k => (hrel k).1) hxsV_map
    exact ⟨ssV, xsV, bcastAdmissible_of_equiv hs0V heV hfairRunB hnumB hfault_iff hfair_iff,
      fun k p => ((hrel k).2 p).2, hfair_iff⟩
  obtain ⟨⟨hval, hint, hagr⟩, htot⟩ := hπ
  have hmapMsg_inj_on : ∀ (inp : P → Bool) {m₁ m₂ : BcastMsg P V},
      m₁ = ⟨m₁.sender, enc (inp m₁.sender)⟩ → m₂ = ⟨m₂.sender, enc (inp m₂.sender)⟩ →
      mapMsg m₁ = mapMsg m₂ → m₁ = m₂ := fun _ _ _ hm₁ hm₂ heq => by
    rw [hm₁, hm₂, congrArg (BcastMsg.sender (P := P) (V := Bool)) heq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro inp ssB xsB hadmB p hfairB
    obtain ⟨ssV, xsV, hadmV, hdel_eq, hfair_iff⟩ := hlift inp ssB xsB hadmB
    obtain ⟨k, hk⟩ := hval (enc ∘ inp) ssV xsV hadmV p ((hfair_iff p).mp hfairB)
    exact ⟨k, hdel_eq k p ▸ List.mem_map.mpr ⟨⟨p, enc (inp p)⟩, hk, by simp [mapMsg, hdec_enc]⟩⟩
  · intro inp ssB xsB hadmB p hfairB k
    obtain ⟨ssV, xsV, hadmV, hdel_eq, hfair_iff⟩ := hlift inp ssB xsB hadmB
    obtain ⟨hnodupV, hintV⟩ := hint (enc ∘ inp) ssV xsV hadmV p ((hfair_iff p).mp hfairB) k
    rw [hdel_eq k p]
    refine ⟨(List.nodup_map_iff_inj_on hnodupV).mpr fun _ h₁ _ h₂ heq =>
        hmapMsg_inj_on inp (hintV _ h₁) (hintV _ h₂) heq, fun mB hmB => ?_⟩
    obtain ⟨mV, hmV, rfl⟩ := List.mem_map.mp hmB
    conv_lhs => rw [hintV mV hmV]
    simp [mapMsg, hdec_enc]
  · intro inp ssB xsB hadmB p q hfairP hfairQ mB k hmB
    obtain ⟨ssV, xsV, hadmV, hdel_eq, hfair_iff⟩ := hlift inp ssB xsB hadmB
    obtain ⟨mV, hmV, rfl⟩ := List.mem_map.mp (hdel_eq k p ▸ hmB)
    obtain ⟨k', hk'⟩ := hagr (enc ∘ inp) ssV xsV hadmV p q
      ((hfair_iff p).mp hfairP) ((hfair_iff q).mp hfairQ) mV k hmV
    exact ⟨k', hdel_eq k' q ▸ List.mem_map.mpr ⟨mV, hk', rfl⟩⟩
  · intro inp ssB xsB hadmB p q hfairP hfairQ m₁ m₂ k₁ k₂ hm₁P hm₂P hm₁Q hm₂Q
    obtain ⟨ssV, xsV, hadmV, hdel_eq, hfair_iff⟩ := hlift inp ssB xsB hadmB
    obtain ⟨_, hintPV⟩ := hint (enc ∘ inp) ssV xsV hadmV p ((hfair_iff p).mp hfairP) k₁
    obtain ⟨_, hintQV⟩ := hint (enc ∘ inp) ssV xsV hadmV q ((hfair_iff q).mp hfairQ) k₂
    rw [hdel_eq k₁ p] at hm₁P hm₂P ⊢
    rw [hdel_eq k₂ q] at hm₁Q hm₂Q ⊢
    obtain ⟨u₁, hu₁P, rfl⟩ := List.mem_map.mp hm₁P
    obtain ⟨u₂, hu₂P, rfl⟩ := List.mem_map.mp hm₂P
    obtain ⟨w₁, hw₁Q, hw₁_eq⟩ := List.mem_map.mp hm₁Q
    obtain ⟨w₂, hw₂Q, hw₂_eq⟩ := List.mem_map.mp hm₂Q
    have hu₁Q := (hmapMsg_inj_on inp (hintQV w₁ hw₁Q) (hintPV u₁ hu₁P) hw₁_eq) ▸ hw₁Q
    have hu₂Q := (hmapMsg_inj_on inp (hintQV w₂ hw₂Q) (hintPV u₂ hu₂P) hw₂_eq) ▸ hw₂Q
    have hinjP : Set.InjOn mapMsg {v | v ∈ ((ssV k₁).proc p).delivered} :=
      fun _ h₁ _ h₂ heq => hmapMsg_inj_on inp (hintPV _ h₁) (hintPV _ h₂) heq
    have hinjQ : Set.InjOn mapMsg {v | v ∈ ((ssV k₂).proc q).delivered} :=
      fun _ h₁ _ h₂ heq => hmapMsg_inj_on inp (hintQV _ h₁) (hintQV _ h₂) heq
    rw [List.idxOf_map_injOn _ mapMsg hinjP hu₁P, List.idxOf_map_injOn _ mapMsg hinjP hu₂P,
      List.idxOf_map_injOn _ mapMsg hinjQ hu₁Q, List.idxOf_map_injOn _ mapMsg hinjQ hu₂Q]
    exact htot (enc ∘ inp) ssV xsV hadmV p q
      ((hfair_iff p).mp hfairP) ((hfair_iff q).mp hfairQ) u₁ u₂ k₁ k₂ hu₁P hu₂P hu₁Q hu₂Q

/-- One-shot initial-broadcast impossibility step for `f ≥ 1` crash faults (toward #7297, after
[HadzilacosToueg1994], §7.2.1, Corollary 2, p. 58 and [ChandraToueg1996], §7, observation (1),
p. 249): for any finite process set `P` with `2 ≤ Fintype.card P`, any nontrivial payload type `V`,
and any fault bound `1 ≤ f`, there is no deterministic asynchronous `f`-resilient one-shot
`TotalOrderBroadcastAlg`.

Proved by reducing binary Consensus to one-shot `TotalOrderBroadcastAlg` via
`consensusOfTotalOrderBroadcast` and applying `Cslib.FLP.Consensus.ge_one_not_exists` directly. -/
theorem not_exists_oneShotTotalOrderBroadcast_ge_one [Fintype P] [DecidableEq P] [DecidableEq M]
    {V : Type*} [DecidableEq V] [Nontrivial V]
    (hc : 2 ≤ Fintype.card P) {f : ℕ} (hf : 1 ≤ f) :
    ¬ ∃ π : TotalOrderBroadcastAlg P M S V, π.SolvesTotalOrderBroadcast f := by
  rintro ⟨π, hπ⟩
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  have hbool := solvesTotalOrderBroadcast_comapBoolPayload hne hπ
  have hcons := consensusOfTotalOrderBroadcast_consensus hbool
  exact Cslib.FLP.Consensus.ge_one_not_exists (P := P) (M := M) (S := S) hc hf ⟨_, hcons⟩

/-- One-shot initial-broadcast uniformity step via `Cslib.FLP.FairScheduler` (toward #7297): in
purely asynchronous crash-stop message passing, non-uniform `SolvesTotalOrderBroadcast f` on a
one-shot `TotalOrderBroadcastAlg` implies `UniformTotalOrder` on all reachable configurations,
because any finite reachable prefix extends to a `0`-fault admissible run in which every process is
`BcastProcFair`. -/
theorem uniformTotalOrder_of_solvesTotalOrderBroadcast [Fintype P] [DecidableEq P] [DecidableEq M]
    {V : Type*} [DecidableEq V] {π : TotalOrderBroadcastAlg P M S V} {f : ℕ}
    (hπ : π.SolvesTotalOrderBroadcast f) :
    π.UniformTotalOrder := by
  intro inp s ⟨xl, hmtr⟩ p q m₁ m₂ hm₁p hm₂p hm₁q hm₂q
  let aWrap : Cslib.FLP.Algorithm P (V ⊕ M) S :=
    { init := π.init
      next := fun m ps => match m.msg with
        | Sum.inl _ => ps.state
        | Sum.inr ev => π.next ⟨m.dest, ev⟩ ps.state
      send := fun m ps => match m.msg with
        | Sum.inl _ => 0
        | Sum.inr ev =>
          (π.send ⟨m.dest, ev⟩ ps.state).map (fun env => ⟨env.dest, Sum.inr (Sum.inr env.body)⟩)
      out := fun _ _ => none }
  let toWrapMsg : BcastEvent P M V → Cslib.FLP.Message P (V ⊕ M) :=
    fun e => ⟨e.dest, Sum.inr e.evt⟩
  let unWrapEvt : Cslib.FLP.Message P (V ⊕ M) → Option (BcastEvent P M V)
    | ⟨dest, Sum.inr ev⟩ => some ⟨dest, ev⟩
    | _ => none
  let toWrapState : BcastState P M S V → Cslib.FLP.State P (V ⊕ M) S :=
    fun st => ⟨st.msgs.map toWrapMsg, fun r => ⟨(st.proc r).state, none⟩⟩
  have htoWrap_inj : Function.Injective toWrapMsg := by
    rintro ⟨d₁, e₁⟩ ⟨d₂, e₂⟩ h
    cases h
    rfl
  have htoWrap_step : ∀ e st,
      toWrapState (π.recvEvent e st) = aWrap.recvMsg (toWrapMsg e) (toWrapState st) := by
    intro e st
    have herase := Multiset.map_erase toWrapMsg htoWrap_inj e st.msgs
    simp only [toWrapMsg, toWrapState, TotalOrderBroadcastAlg.recvEvent,
      Cslib.FLP.Algorithm.recvMsg, aWrap, Multiset.map_add, Multiset.map_map,
      Function.comp_def, herase]
    congr 1
    funext r
    by_cases hr : r = e.dest <;> simp [hr]
  have hmtr_map : ∀ {s₁ s₂ : BcastState P M S V} {acts : List (BcastAction P M V)},
      π.lts.MTr s₁ acts s₂ →
      aWrap.lts.MTr (toWrapState s₁) (acts.map (Option.map toWrapMsg)) (toWrapState s₂) := by
    intro s₁ s₂ acts hm
    induction hm with
    | refl => exact LTS.MTr.refl
    | @stepL _ act _ _ _ htr _ ih =>
      refine LTS.MTr.stepL ?_ ih
      cases act with
      | none => exact congrArg toWrapState htr
      | some e =>
        rcases htr with ⟨he_in, rfl⟩
        exact ⟨Multiset.mem_map_of_mem toWrapMsg he_in, htoWrap_step e _⟩
  obtain ⟨ss_w, xs_tail_w, hs0_w, _, he_w, hfair_w⟩ := flp_fair_extension aWrap (hmtr_map hmtr)
  obtain ⟨ss_full, xs_full, hs0_full, hxs_full, _, he_full, hfault_iff, hfair_iff⟩ :=
    liftFLPToBcast htoWrap_inj (fun _ => rfl) unWrapEvt (fun ⟨_, _⟩ => rfl)
      toWrapState (fun _ => rfl) htoWrap_step hs0_w he_w
  have : π.lts.Deterministic := ⟨fun _ act _ _ h₁ h₂ => by
    cases act with
    | none => exact h₁.trans h₂.symm
    | some _ => exact h₁.2.trans h₂.2.symm⟩
  have hsK_full : ss_full xl.length = s := by
    have h1 := he_full.extract_mTr (Nat.zero_le xl.length)
    have hextr : xs_full.extract 0 xl.length = xl := by
      refine List.ext_getElem (by simp [ωSequence.length_extract]) fun i hi _ => ?_
      have hi' : i < (xl.map (Option.map toWrapMsg)).length := by
        simpa [ωSequence.length_extract] using hi
      rw [ωSequence.get_extract (by simpa [ωSequence.length_extract] using hi),
        Nat.zero_add, hxs_full, ωSequence.get_append_left i _ _ hi', List.getElem_map]
      cases xl[i] with
      | none => rfl
      | some e =>
        cases e
        rfl
    rw [hs0_full, hextr] at h1
    exact LTS.Deterministic.eq_of_mTr h1 hmtr
  have hnum_le : Cslib.FLP.numProcFaulty ss_w (xl.map (Option.map toWrapMsg) ++ω xs_tail_w) ≤ f :=
    le_trans
      (by simpa [Nat.card_eq_fintype_card] using
        Cslib.FLP.numProcFaulty_le_not_procFair (ps := Set.univ) fun r _ => hfair_w r)
      (Nat.zero_le f)
  have hadm_full : π.AdmissibleRun inp f ss_full xs_full :=
    bcastAdmissible_of_equiv hs0_full he_full (fun r => Or.inr (hfair_w r)) hnum_le
      hfault_iff hfair_iff
  rw [← hsK_full] at hm₁p hm₂p hm₁q hm₂q ⊢
  exact hπ.2 inp ss_full xs_full hadm_full p q ((hfair_iff p).mp (hfair_w p))
    ((hfair_iff q).mp (hfair_w q)) m₁ m₂ xl.length xl.length hm₁p hm₂p hm₁q hm₂q

end FLPReduction

end Cslib.Distributed.CausalBroadcast
