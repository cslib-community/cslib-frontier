/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Distributed.ABD.Impossibility
public import CslibFrontier.Computability.Distributed.ABD.Protocol
public import CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Correctness
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
import Mathlib.Data.Fin.VecNotation

/-!
# Hypothesis-Tightness Counterexamples: Bracha, ABD, and Dolev–Strong

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship distributed-systems theorems across Bracha's asynchronous Byzantine reliable broadcast,
ABD asynchronous atomic-register impossibility, and Dolev–Strong authenticated synchronous
broadcast (while keeping all remaining hypotheses intact) falsifies the conclusion.

## Mapping from flagship theorems to counterexamples

* `Cslib.Distributed.AsyncByzantine.solvesReliableBroadcast_bracha` &
  `exists_solvesReliableBroadcast_iff`:
  * Drop `hnt : 3 * t < Fintype.card P`: `bracha_validity_drop_quorum_bound` (`Fin 3`, `t = 1`,
    `F = {2}` silent faulty process; explicit fair admissible run where no honest process ever
    reaches `echoThreshold 3 1 = 3` or delivers `true`, refuting `SolvesReliableBroadcast 1`).
  * Drop `hF : F.card ≤ t` (in `consistency`): `bracha_consistency_drop_fault_bound` (`Fin 4`,
    `t = 1`, `3 * 1 < 4`, `F = {0, 1}`, 6-step reachable split-brain execution where honest `2`
    delivers `false` and honest `3` delivers `true`).
  * Drop `hF : F.card ≤ t` (in `noSpurious`): `bracha_noSpurious_drop_fault_bound` (`Fin 4`,
    `t = 1`, `3 * 1 < 4`, `F = {1, 2}`, honest `dealer = 0` with `input = none`, 3-step reachable
    execution where honest `3` amplifies two faulty `ready` messages and delivers `true`).
  * Drop `[Nonempty V]` in `exists_solvesReliableBroadcast_iff`:
    `exists_solvesReliableBroadcast_iff_drop_nonempty` (`Fin 3`, `V = PEmpty`, `t = 1`:
    `directProtocol` vacuously solves reliable broadcast while `¬ (3 ≤ 2 ∨ 3 * 1 < 3)`).
* `Cslib.Distributed.ABD.Protocol.not_implementsAtomicRegister_of_partition`:
  * Drop `hAB : Disjoint A B`: `abd_partition_drop_disjoint` (`Fin 1`, `t = 1`, `A = B = {0}`).
  * Drop `hcover : ∀ p, p ∈ A ∨ p ∈ B`: `abd_partition_drop_cover` (`Fin 3`, `t = 1`, `A = {0}`,
    `B = {1}`, witnessed by `abdProtocol`).
  * Drop `hA : A.card ≤ t`: `abd_partition_drop_card_A` (`Fin 3`, `t = 1`, `A = {0, 1}`,
    `B = {2}`, witnessed by `abdProtocol`).
  * Drop `hB : B.card ≤ t`: `abd_partition_drop_card_B` (`Fin 3`, `t = 1`, `A = {0}`,
    `B = {1, 2}`, witnessed by `abdProtocol`).
  * Drop `ha₀ : a₀ ∈ A`: `abd_partition_drop_nonempty_A` (`Fin 1`, `t = 1`, `A = ∅`, `B = {0}`).
  * Drop `hb₀ : b₀ ∈ B`: `abd_partition_drop_nonempty_B` (`Fin 1`, `t = 1`, `A = {0}`, `B = ∅`).
  * Drop `hne : v₁ ≠ v₀`: `abd_partition_drop_nontrivial_val` (`Fin 2`, `V = Unit`, `t = 1`,
    `A = {0}`, `B = {1}`, witnessed by `localRegisterProtocol`).
* `Cslib.Distributed.Byzantine.dolevStrong_solvesAuthenticatedBroadcast`:
  * Drop `hR : t + 1 ≤ R` (in `agreement`): `dolevStrong_agreement_drop_round_bound` (`Fin 3`,
    `t = 1`, `R = 1`, `F = {0}`).
  * Drop `hR : t + 1 ≤ R` (in `validity`): `dolevStrong_validity_drop_round_bound` (`Fin 2`,
    `t = 0`, `R = 0`, `F = ∅`).
  * Drop `hF : F.card ≤ t` (in `agreement`): `dolevStrong_agreement_drop_fault_bound` (`Fin 4`,
    `t = 1`, `R = 2`, `F = {0, 1}`).
  * Drop `hunf : Unforgeable F input adv`: `dolevStrong_drop_unforgeable` (`Fin 3`, `t = 1`,
    `R = 2`, `F = {1}`, breaking both `agreement` and `validity`).
  * Drop `hd : dealer ∉ F` (in `validity`): `dolevStrong_validity_drop_dealer_honest` (`Fin 2`,
    `t = 1`, `R = 2`, `F = {0}`).
  * Drop `i ∉ F` (in `agreement`): `dolevStrong_agreement_drop_honest` (`Fin 2`, `t = 1`, `R = 2`,
    `F = {0}`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

/-! ### 1. Bracha Asynchronous Byzantine Reliable Broadcast -/

section Bracha

open Cslib Cslib.Distributed Cslib.Distributed.AsyncByzantine

private abbrev Bracha3 := brachaProtocol (Fin 3) Bool 0 1
private abbrev Bracha4 := brachaProtocol (Fin 4) Bool 0 1

private def brachaNoReadyInv (s : State (Fin 3) (BrachaState (Fin 3) Bool) (BrachaMsg Bool) Bool) :
    Prop :=
  (∀ e ∈ s.msgs, e.src ≠ 2 ∧ ∀ v, e.body ≠ .ready v) ∧
  (∀ p : Fin 3, (s.proc p).state.echoFrom 2 = none ∧
    (s.proc p).state.sentReady = none ∧
    (∀ q, (s.proc p).state.readyFrom q = none) ∧
    (s.proc p).out = none)

private lemma brachaNoReadyInv_start :
    brachaNoReadyInv (Bracha3.start ({2} : Finset (Fin 3)) (some true)) := by
  have hst : ∀ p : Fin 3, ((Bracha3.start ({2} : Finset (Fin 3)) (some true)).proc p).state =
      brachaInit (Fin 3) Bool := fun p => by
    simp only [Protocol.start, Protocol.initState, Bracha3, brachaProtocol, ite_self]
  refine ⟨fun e he => ⟨?_, fun v hv => ?_⟩, fun p =>
    ⟨by rw [hst p]; rfl, by rw [hst p]; rfl, fun _ => by rw [hst p]; rfl, rfl⟩⟩
  · have h := Bracha3.start_msgs_src_notMem ({2} : Finset (Fin 3)) (some true) he
    simpa only [Finset.mem_singleton] using h
  · dsimp only [Protocol.start] at he
    obtain ⟨p, -, hp⟩ := Multiset.mem_bind.mp he
    split_ifs at hp with hpF
    · simp only [Multiset.notMem_zero] at hp
    · simp only [Protocol.initSend, Bracha3, brachaProtocol] at hp
      split_ifs at hp with hpd
      · obtain ⟨_, hbody⟩ := mem_map_tagSender_broadcastAll.mp hp
        cases hbody.symm.trans hv
      · simp only [Multiset.map_zero, Multiset.notMem_zero] at hp

private lemma brachaNoReadyInv_honest_step
    {s s' : State (Fin 3) (BrachaState (Fin 3) Bool) (BrachaMsg Bool) Bool}
    {a : Action (Fin 3) (BrachaMsg Bool)}
    (hinv : brachaNoReadyInv s) (htr : (Bracha3.lts {2}).Tr s a s') (hhon : a.IsHonest) :
    brachaNoReadyInv s' := by
  cases a with
  | stutter => exact htr ▸ hinv
  | byzRecv _ _ _ => exact False.elim hhon
  | deliver e =>
    obtain ⟨hmem, hdest, rfl⟩ := htr
    have hdest_ne : e.dest ≠ 2 := by simpa only [Finset.mem_singleton] using hdest
    obtain ⟨hsrc_ne, hnot_ready⟩ := hinv.1 e hmem
    obtain ⟨hecho2, hsr, hrf, hout⟩ := hinv.2 e.dest
    have hstep :
        (brachaStep (0 : Fin 3) 1 (s.proc e.dest).state e.src e.body).nextState.echoFrom 2 = none ∧
        (brachaStep (0 : Fin 3) 1 (s.proc e.dest).state e.src e.body).nextState.sentReady = none ∧
        (∀ q, (brachaStep (0 : Fin 3) 1 (s.proc e.dest).state e.src e.body).nextState.readyFrom q =
          none) ∧
        (brachaStep (0 : Fin 3) 1 (s.proc e.dest).state e.src e.body).delivered = none ∧
        ∀ qm ∈ (brachaStep (0 : Fin 3) 1 (s.proc e.dest).state e.src e.body).outgoing,
          ∀ v, qm.2 ≠ .ready v := by
      cases hbody : e.body with
      | ready v => exact False.elim (hnot_ready v hbody)
      | initial v =>
        dsimp only [brachaStep]
        split_ifs
        · refine ⟨hecho2, hsr, hrf, rfl, fun qm hqm w => ?_⟩
          dsimp only at hqm
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hqm
          intro h; cases h
        · exact ⟨hecho2, hsr, hrf, rfl, fun _ hqm => False.elim (Multiset.notMem_zero _ hqm)⟩
      | echo v =>
        dsimp only [brachaStep]
        split_ifs with h1 h2
        · exfalso
          let st' : BrachaState (Fin 3) Bool :=
            { (s.proc e.dest).state with
              echoFrom := Function.update (s.proc e.dest).state.echoFrom e.src (some v) }
          have hsub : echoSenders st' v ⊆ Finset.univ.erase (2 : Fin 3) := by
            intro j hj
            simp only [echoSenders, Finset.mem_filter, Finset.mem_univ, true_and, st'] at hj
            refine Finset.mem_erase.mpr ⟨fun hj2 => ?_, Finset.mem_univ j⟩
            rw [hj2, Function.update_of_ne hsrc_ne.symm, hecho2] at hj
            cases hj
          have hcard : (echoSenders st' v).card ≤ (Finset.univ.erase (2 : Fin 3)).card :=
            Finset.card_le_card hsub
          have hthr : echoThreshold (Fintype.card (Fin 3)) 1 = 3 := by decide
          have herase : (Finset.univ.erase (2 : Fin 3)).card = 2 := by decide
          have h2' : echoThreshold (Fintype.card (Fin 3)) 1 ≤ (echoSenders st' v).card := h2.1
          omega
        · refine ⟨?_, hsr, hrf, rfl, fun _ hqm => False.elim (Multiset.notMem_zero _ hqm)⟩
          dsimp only
          rw [Function.update_of_ne hsrc_ne.symm, hecho2]
        · exact ⟨hecho2, hsr, hrf, rfl, fun _ hqm => False.elim (Multiset.notMem_zero _ hqm)⟩
    obtain ⟨hstep_e2, hstep_sr, hstep_rf, hstep_del, hstep_out⟩ := hstep
    refine ⟨fun m hm => ?_, fun p => ?_⟩
    · rcases Multiset.mem_add.mp hm with hm | hm
      · exact hinv.1 m (Multiset.mem_of_mem_erase hm)
      · obtain ⟨qm, hqm, rfl⟩ := Multiset.mem_map.mp hm
        exact ⟨hdest_ne, hstep_out qm hqm⟩
    · simp only [Protocol.recvHonest, Protocol.recvCore]
      split_ifs with hp
      · subst hp
        simp only [Protocol.updateProc, Bracha3, brachaProtocol, hout, Option.isNone_none,
          ↓reduceIte]
        exact ⟨hstep_e2, hstep_sr, hstep_rf, hstep_del⟩
      · exact hinv.2 p

/-- Necessity of `hnt : 3 * t < Fintype.card P` in `solvesReliableBroadcast_bracha`: on `Fin 3`
with `dealer = 0`, `t = 1` (`¬ (3 * 1 < 3)`), and silent faulty `F = {2}` (`F.card ≤ 1`,
`dealer ∉ F`), there is a fair admissible run on `input = some true` in which honest `0` never
delivers `true`, refuting `SolvesReliableBroadcast 1`. -/
theorem bracha_validity_drop_quorum_bound :
    ¬ (3 * 1 < Fintype.card (Fin 3)) ∧
    ∃ (F : Finset (Fin 3)) (ss : ωSequence (State (Fin 3) (BrachaState (Fin 3) Bool)
        (BrachaMsg Bool) Bool)) (xs : ωSequence (Action (Fin 3) (BrachaMsg Bool))),
      F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧
      (brachaProtocol (Fin 3) Bool 0 1).AdmissibleRun F (some true) ss xs ∧
      (∀ k, ¬ (ss k).ProcDecided 0 true) ∧
      ¬ (brachaProtocol (Fin 3) Bool 0 1).SolvesReliableBroadcast 1 := by
  obtain ⟨ss, xs, h0, hexec, hfair, hhon⟩ :=
    Bracha3.exists_fair_omegaExecution ({2} : Finset (Fin 3)) (Bracha3.start {2} (some true))
  have hadm : Bracha3.AdmissibleRun ({2} : Finset (Fin 3)) (some true) ss xs := ⟨h0, hexec, hfair⟩
  have hinv : ∀ k, brachaNoReadyInv (ss k) := fun k => by
    induction k with
    | zero => exact h0.symm ▸ brachaNoReadyInv_start
    | succ k ih => exact brachaNoReadyInv_honest_step ih (hexec k) (hhon k)
  have hno : ∀ k, ¬ (ss k).ProcDecided 0 true := fun k hk => by
    obtain ⟨_, _, _, hout⟩ := (hinv k).2 0
    rw [State.ProcDecided, hout] at hk
    cases hk
  refine ⟨by decide, {2}, ss, xs, by decide, by decide, hadm, hno, fun hsol => ?_⟩
  obtain ⟨k, hk⟩ := hsol.validity {2} (by decide) (by decide) true ss xs hadm 0 (by decide)
  exact hno k hk

private lemma bracha4_step_byz {F : Finset (Fin 4)} {input : Option Bool}
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    (hr : Bracha4.Reachable F input s) {src dest : Fin 4} (hsrc : src ∈ F) (hdest : dest ∉ F)
    (body : BrachaMsg Bool) :
    Bracha4.Reachable F input (Bracha4.recvByz src dest body s) :=
  hr.trans ⟨[.byzRecv src dest body], LTS.MTr.single _ ⟨hsrc, hdest, rfl⟩⟩

private lemma bracha4_step_deliver {F : Finset (Fin 4)} {input : Option Bool}
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    (hr : Bracha4.Reachable F input s) {e : Envelope (Fin 4) (BrachaMsg Bool)}
    (hmem : e ∈ s.msgs) (hdest : e.dest ∉ F) :
    Bracha4.Reachable F input (Bracha4.recvHonest e s) :=
  hr.trans ⟨[.deliver e], LTS.MTr.single _ ⟨hmem, hdest, rfl⟩⟩

private lemma bracha4_proc_ext {a b : ProcState (BrachaState (Fin 4) Bool) Bool}
    (h1 : a.state.sentEcho = b.state.sentEcho)
    (h2 : ∀ i, a.state.echoFrom i = b.state.echoFrom i)
    (h3 : a.state.sentReady = b.state.sentReady)
    (h4 : ∀ i, a.state.readyFrom i = b.state.readyFrom i)
    (h5 : a.out = b.out) : a = b := by
  cases a with | mk sa oa =>
  cases b with | mk sb ob =>
  cases sa; cases sb
  congr 1
  · congr 1
    · exact funext h2
    · exact funext h4

private lemma bracha4_proc_start (F : Finset (Fin 4)) (p : Fin 4) :
    (Bracha4.start F none).proc p = ⟨brachaInit (Fin 4) Bool, none⟩ := by
  simp only [Protocol.start, Protocol.initState, Bracha4, brachaProtocol, ite_self]

private lemma bracha4_proc_recvByz_self
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    {src dest : Fin 4} {body : BrachaMsg Bool}
    {ps ps' : ProcState (BrachaState (Fin 4) Bool) Bool}
    (hp : s.proc dest = ps)
    (hstep : Bracha4.updateProc dest src body ps = ps') :
    (Bracha4.recvByz src dest body s).proc dest = ps' := by
  simp only [Protocol.recvByz, Protocol.recvCore, ↓reduceIte, hp]
  exact hstep

private lemma bracha4_proc_recvByz_ne
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    {src dest q : Fin 4} (hne : q ≠ dest) {body : BrachaMsg Bool} :
    (Bracha4.recvByz src dest body s).proc q = s.proc q := by
  simp only [Protocol.recvByz, Protocol.recvCore, ite_eq_right hne]

private lemma bracha4_proc_recvHonest_self
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    {e : Envelope (Fin 4) (BrachaMsg Bool)}
    {ps ps' : ProcState (BrachaState (Fin 4) Bool) Bool}
    (hp : s.proc e.dest = ps)
    (hstep : Bracha4.updateProc e.dest e.src e.body ps = ps') :
    (Bracha4.recvHonest e s).proc e.dest = ps' := by
  simp only [Protocol.recvHonest, Protocol.recvCore, ↓reduceIte, hp]
  exact hstep

private lemma bracha4_proc_recvHonest_ne
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    {e : Envelope (Fin 4) (BrachaMsg Bool)} {q : Fin 4} (hne : q ≠ e.dest) :
    (Bracha4.recvHonest e s).proc q = s.proc q := by
  simp only [Protocol.recvHonest, Protocol.recvCore, ite_eq_right hne]

private lemma bracha4_mem_recvByz_new (src dest q : Fin 4) (body : BrachaMsg Bool)
    (m : BrachaMsg Bool) (s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool)
    {ps : ProcState (BrachaState (Fin 4) Bool) Bool} (hp : s.proc dest = ps)
    (h : (brachaStep (0 : Fin 4) 1 ps.state src body).outgoing = broadcastAll (Fin 4) m) :
    ⟨dest, q, m⟩ ∈ (Bracha4.recvByz src dest body s).msgs :=
  Multiset.mem_add.mpr (Or.inr (by
    change ⟨dest, q, m⟩ ∈ ((brachaStep (0 : Fin 4) 1 (s.proc dest).state src body).outgoing).map
      (tagSender dest)
    rw [hp, h]
    exact mem_broadcastAll_tag dest q m))

/-- Necessity of `hF : F.card ≤ t` in `solvesReliableBroadcast_bracha`'s `consistency`: on `Fin 4`
with `dealer = 0`, `t = 1` (`3 * 1 < 4` holds), and `F = {0, 1}` (`¬ F.card ≤ 1`), a 6-step
reachable execution drives honest `2` to deliver `false` and honest `3` to deliver `true`. -/
theorem bracha_consistency_drop_fault_bound :
    3 * 1 < Fintype.card (Fin 4) ∧
    ∃ (F : Finset (Fin 4)) (s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool),
      ¬ (F.card ≤ 1) ∧ (brachaProtocol (Fin 4) Bool 0 1).Reachable F none s ∧
      (2 : Fin 4) ∉ F ∧ (3 : Fin 4) ∉ F ∧
      s.ProcDecided 2 false ∧ s.ProcDecided 3 true := by
  let F : Finset (Fin 4) := {0, 1}
  let p0 : ProcState (BrachaState (Fin 4) Bool) Bool := ⟨brachaInit (Fin 4) Bool, none⟩
  let p2a : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := none, echoFrom := fun _ => none,
       readyFrom := ![some false, none, none, none] }, none⟩
  let p2b : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := some false, echoFrom := fun _ => none,
       readyFrom := ![some false, some false, none, none] }, none⟩
  let p2c : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := some false, echoFrom := fun _ => none,
       readyFrom := ![some false, some false, some false, none] }, some false⟩
  let p3a : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := none, echoFrom := fun _ => none,
       readyFrom := ![some true, none, none, none] }, none⟩
  let p3b : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := some true, echoFrom := fun _ => none,
       readyFrom := ![some true, some true, none, none] }, none⟩
  let p3c : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := some true, echoFrom := fun _ => none,
       readyFrom := ![some true, some true, none, some true] }, some true⟩
  let s0 := Bracha4.start F none
  let s1 := Bracha4.recvByz 0 2 (.ready false) s0
  let s2 := Bracha4.recvByz 1 2 (.ready false) s1
  let s3 := Bracha4.recvHonest ⟨2, 2, .ready false⟩ s2
  let s4 := Bracha4.recvByz 0 3 (.ready true) s3
  let s5 := Bracha4.recvByz 1 3 (.ready true) s4
  let s6 := Bracha4.recvHonest ⟨3, 3, .ready true⟩ s5
  have hr0 : Bracha4.Reachable F none s0 := Bracha4.reachable_start F none
  have h2_0 : s0.proc 2 = p0 := bracha4_proc_start F 2
  have h3_0 : s0.proc 3 = p0 := bracha4_proc_start F 3
  have hr1 : Bracha4.Reachable F none s1 := bracha4_step_byz hr0 (by decide) (by decide) _
  have h2_1 : s1.proc 2 = p2a := bracha4_proc_recvByz_self h2_0
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr2 : Bracha4.Reachable F none s2 := bracha4_step_byz hr1 (by decide) (by decide) _
  have h2_2 : s2.proc 2 = p2b := bracha4_proc_recvByz_self h2_1
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have hm2 : ⟨2, 2, .ready false⟩ ∈ s2.msgs :=
    bracha4_mem_recvByz_new _ _ _ _ _ _ h2_1 (by decide)
  have hr3 : Bracha4.Reachable F none s3 := bracha4_step_deliver hr2 hm2 (by decide)
  have h2_3 : s3.proc 2 = p2c := bracha4_proc_recvHonest_self h2_2
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have h3_3 : s3.proc 3 = p0 := by
    rw [bracha4_proc_recvHonest_ne (by decide), bracha4_proc_recvByz_ne (by decide),
      bracha4_proc_recvByz_ne (by decide), h3_0]
  have hr4 : Bracha4.Reachable F none s4 := bracha4_step_byz hr3 (by decide) (by decide) _
  have h3_4 : s4.proc 3 = p3a := bracha4_proc_recvByz_self h3_3
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr5 : Bracha4.Reachable F none s5 := bracha4_step_byz hr4 (by decide) (by decide) _
  have h3_5 : s5.proc 3 = p3b := bracha4_proc_recvByz_self h3_4
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have hm5 : ⟨3, 3, .ready true⟩ ∈ s5.msgs :=
    bracha4_mem_recvByz_new _ _ _ _ _ _ h3_4 (by decide)
  have hr6 : Bracha4.Reachable F none s6 := bracha4_step_deliver hr5 hm5 (by decide)
  have h3_6 : s6.proc 3 = p3c := bracha4_proc_recvHonest_self h3_5
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have h2_6 : s6.proc 2 = p2c := by
    rw [bracha4_proc_recvHonest_ne (by decide), bracha4_proc_recvByz_ne (by decide),
      bracha4_proc_recvByz_ne (by decide), h2_3]
  refine ⟨by decide, F, s6, by decide, hr6, by decide, by decide, ?_, ?_⟩
  · simp only [State.ProcDecided, h2_6, p2c]
  · simp only [State.ProcDecided, h3_6, p3c]

/-- Necessity of `hF : F.card ≤ t` in `solvesReliableBroadcast_bracha`'s `noSpurious`: on `Fin 4`
with `dealer = 0`, `t = 1` (`3 * 1 < 4` holds), honest `dealer = 0 ∉ F` with `input = none`, and
`F = {1, 2}` (`¬ F.card ≤ 1`), two faulty `ready true` messages trigger ready amplification at
honest `3`, which then delivers `true`. -/
theorem bracha_noSpurious_drop_fault_bound :
    3 * 1 < Fintype.card (Fin 4) ∧
    ∃ (F : Finset (Fin 4)) (s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool),
      ¬ (F.card ≤ 1) ∧ (0 : Fin 4) ∉ F ∧ (brachaProtocol (Fin 4) Bool 0 1).Reachable F none s ∧
      (3 : Fin 4) ∉ F ∧ s.ProcDecided 3 true ∧ (none : Option Bool) ≠ some true := by
  let F : Finset (Fin 4) := {1, 2}
  let p0 : ProcState (BrachaState (Fin 4) Bool) Bool := ⟨brachaInit (Fin 4) Bool, none⟩
  let p3a : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := none, echoFrom := fun _ => none,
       readyFrom := ![none, some true, none, none] }, none⟩
  let p3b : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := some true, echoFrom := fun _ => none,
       readyFrom := ![none, some true, some true, none] }, none⟩
  let p3c : ProcState (BrachaState (Fin 4) Bool) Bool :=
    ⟨{ sentEcho := none, sentReady := some true, echoFrom := fun _ => none,
       readyFrom := ![none, some true, some true, some true] }, some true⟩
  let s0 := Bracha4.start F none
  let s1 := Bracha4.recvByz 1 3 (.ready true) s0
  let s2 := Bracha4.recvByz 2 3 (.ready true) s1
  let s3 := Bracha4.recvHonest ⟨3, 3, .ready true⟩ s2
  have hr0 : Bracha4.Reachable F none s0 := Bracha4.reachable_start F none
  have h3_0 : s0.proc 3 = p0 := bracha4_proc_start F 3
  have hr1 : Bracha4.Reachable F none s1 := bracha4_step_byz hr0 (by decide) (by decide) _
  have h3_1 : s1.proc 3 = p3a := bracha4_proc_recvByz_self h3_0
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr2 : Bracha4.Reachable F none s2 := bracha4_step_byz hr1 (by decide) (by decide) _
  have h3_2 : s2.proc 3 = p3b := bracha4_proc_recvByz_self h3_1
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  have hm2 : ⟨3, 3, .ready true⟩ ∈ s2.msgs :=
    bracha4_mem_recvByz_new _ _ _ _ _ _ h3_1 (by decide)
  have hr3 : Bracha4.Reachable F none s3 := bracha4_step_deliver hr2 hm2 (by decide)
  have h3_3 : s3.proc 3 = p3c := bracha4_proc_recvHonest_self h3_2
    (bracha4_proc_ext (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨by decide, F, s3, by decide, by decide, hr3, by decide, ?_, by decide⟩
  simp only [State.ProcDecided, h3_3, p3c]

/-- Necessity of `[Nonempty V]` in `exists_solvesReliableBroadcast_iff`: over the empty value type
`PEmpty` on `Fin 3` with `t = 1`, `directProtocol` vacuously solves reliable broadcast even though
`¬ (Fintype.card (Fin 3) ≤ 2 ∨ 3 * 1 < Fintype.card (Fin 3))`. -/
theorem exists_solvesReliableBroadcast_iff_drop_nonempty :
    ¬ Nonempty PEmpty.{1} ∧
    (∃ (S M : Type) (_ : DecidableEq M) (π : Protocol (Fin 3) S M PEmpty.{1} 0),
      π.SolvesReliableBroadcast 1) ∧
    ¬ (Fintype.card (Fin 3) ≤ 2 ∨ 3 * 1 < Fintype.card (Fin 3)) := by
  refine ⟨fun ⟨v⟩ => v.elim,
    ⟨PUnit.{1}, PEmpty.{1}, inferInstance, directProtocol (Fin 3) PEmpty.{1} 0, ?_⟩, by decide⟩
  exact
    { consistency := fun _ _ _ _ _ _ _ _ _ v₁ _ _ _ => v₁.elim
      noSpurious := fun _ _ _ _ _ _ _ _ v _ => v.elim
      validity := fun _ _ _ v => v.elim
      totality := fun _ _ _ _ _ _ _ _ _ v => v.elim }

end Bracha

/-! ### 2. ABD Asynchronous Atomic Register Partition Impossibility -/

section ABD

open Cslib Cslib.Distributed.ABD

/-- Necessity of `hAB : Disjoint A B` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 1` with `t = 1` and `A = B = {0}`, all other hypotheses hold while
`localRegisterProtocol (Fin 1) Bool false` implements an atomic register. -/
theorem abd_partition_drop_disjoint :
    ∃ (A B : Finset (Fin 1)) (a₀ b₀ : Fin 1) (v₀ v₁ : Bool),
      (∀ p : Fin 1, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ Disjoint A B ∧
      (localRegisterProtocol (Fin 1) Bool v₀).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, {0}, 0, 0, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_local_of_card_le_one (by decide) false 1⟩

/-- Necessity of `hcover : ∀ p, p ∈ A ∨ p ∈ B` in
`Protocol.not_implementsAtomicRegister_of_partition`: on `Fin 3` with `t = 1`, `A = {0}`,
`B = {1}` leaves `2` uncovered, and `abdProtocol (Fin 3) Bool false 1` implements an atomic
register. -/
theorem abd_partition_drop_cover :
    ∃ (A B : Finset (Fin 3)) (a₀ b₀ : Fin 3) (v₀ v₁ : Bool),
      Disjoint A B ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ (∀ p : Fin 3, p ∈ A ∨ p ∈ B) ∧
      (abdProtocol (Fin 3) Bool v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, {1}, 0, 1, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_abd (by decide) false⟩

/-- Necessity of `hA : A.card ≤ t` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 3` with `t = 1`, `A = {0, 1}`, `B = {2}`, all other hypotheses hold while
`abdProtocol (Fin 3) Bool false 1` implements an atomic register. -/
theorem abd_partition_drop_card_A :
    ∃ (A B : Finset (Fin 3)) (a₀ b₀ : Fin 3) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 3, p ∈ A ∨ p ∈ B) ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ (A.card ≤ 1) ∧
      (abdProtocol (Fin 3) Bool v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0, 1}, {2}, 0, 2, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_abd (by decide) false⟩

/-- Necessity of `hB : B.card ≤ t` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 3` with `t = 1`, `A = {0}`, `B = {1, 2}`, all other hypotheses hold while
`abdProtocol (Fin 3) Bool false 1` implements an atomic register. -/
theorem abd_partition_drop_card_B :
    ∃ (A B : Finset (Fin 3)) (a₀ b₀ : Fin 3) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 3, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ (B.card ≤ 1) ∧
      (abdProtocol (Fin 3) Bool v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, {1, 2}, 0, 1, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_abd (by decide) false⟩

/-- Necessity of `ha₀ : a₀ ∈ A` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 1` with `t = 1`, `A = ∅`, `B = {0}`, all other hypotheses hold while
`localRegisterProtocol (Fin 1) Bool false` implements an atomic register. -/
theorem abd_partition_drop_nonempty_A :
    ∃ (A B : Finset (Fin 1)) (b₀ : Fin 1) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 1, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ A.Nonempty ∧
      (localRegisterProtocol (Fin 1) Bool v₀).ImplementsAtomicRegister v₀ 1 :=
  ⟨∅, {0}, 0, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_local_of_card_le_one (by decide) false 1⟩

/-- Necessity of `hb₀ : b₀ ∈ B` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 1` with `t = 1`, `A = {0}`, `B = ∅`, all other hypotheses hold while
`localRegisterProtocol (Fin 1) Bool false` implements an atomic register. -/
theorem abd_partition_drop_nonempty_B :
    ∃ (A B : Finset (Fin 1)) (a₀ : Fin 1) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 1, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ v₁ ≠ v₀ ∧
      ¬ B.Nonempty ∧
      (localRegisterProtocol (Fin 1) Bool v₀).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, ∅, 0, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_local_of_card_le_one (by decide) false 1⟩

private def unitLocalInv (s : State (Fin 2) Unit PUnit Unit) : Prop :=
  (∀ p : Fin 2, (s.proc p).pending = none) ∧
  (∀ (i : ℕ) (hi : i < s.history.length),
    s.history[i].status.isCompleted = true ∧
    s.history[i].status.respStep? = some s.history[i].invStep ∧
    s.history[i].invStep < s.step) ∧
  (∀ (i j : ℕ) (hij : i < j) (hj : j < s.history.length),
    (s.history[i]'(hij.trans hj)).invStep < s.history[j].invStep)

private lemma unitLocalInv_tr :
    (localRegisterProtocol (Fin 2) Unit ()).lts.TrInv unitLocalInv := by
  intro s a s' htr ⟨hpend, hcomp, hmono⟩
  cases a with
  | stutter => exact htr ▸ ⟨hpend, hcomp, hmono⟩
  | deliver e =>
    obtain ⟨_, rfl⟩ := htr
    rw [(localRegisterProtocol (Fin 2) Unit ()).doDeliver_of_resp_eq_none rfl]
    refine ⟨fun p => ?_, fun i hi => ?_, hmono⟩
    · by_cases hp : p = e.dest
      · subst hp; simp only [Function.update_self, hpend e.dest]
      · simp only [Function.update_of_ne hp, hpend p]
    · obtain ⟨h1, h2, h3⟩ := hcomp i hi
      exact ⟨h1, h2, Nat.lt_succ_of_lt h3⟩
  | invoke caller kind =>
    obtain ⟨_, rfl⟩ := htr
    let stDone : OpStatus Unit := match kind with
      | .read => .doneRead s.step ()
      | .write _ => .doneWrite s.step
    let rec' : OpRecord (Fin 2) Unit := ⟨caller, kind, s.step, stDone⟩
    have hhist : ((localRegisterProtocol (Fin 2) Unit ()).doInvoke caller kind s).history =
        s.history ++ [rec'] := by cases kind <;> rfl
    have hproc : ((localRegisterProtocol (Fin 2) Unit ()).doInvoke caller kind s).proc =
        Function.update s.proc caller ⟨(), none⟩ := by cases kind <;> rfl
    refine ⟨fun p => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
    · rw [hproc]
      by_cases hp : p = caller
      · subst hp; simp only [Function.update_self]
      · simp only [Function.update_of_ne hp, hpend p]
    · simp only [hhist] at hi ⊢
      by_cases hlt : i < s.history.length
      · simp only [List.getElem_append_left hlt]
        obtain ⟨h1, h2, h3⟩ := hcomp i hlt
        exact ⟨h1, h2, Nat.lt_succ_of_lt h3⟩
      · obtain rfl : i = s.history.length := by
          simp only [List.length_append, List.length_singleton] at hi
          omega
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        cases kind <;> exact ⟨rfl, rfl, Nat.lt_succ_self _⟩
    · simp only [hhist] at hj ⊢
      by_cases hjl : j < s.history.length
      · simp only [List.getElem_append_left (hij.trans hjl), List.getElem_append_left hjl]
        exact hmono i j hij hjl
      · obtain rfl : j = s.history.length := by
          simp only [List.length_append, List.length_singleton] at hj
          omega
        simp only [List.getElem_append_left hij, List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_singleton]
        obtain ⟨_, _, h3⟩ := hcomp i hij
        exact h3

/-- Necessity of `hne : v₁ ≠ v₀` in `Protocol.not_implementsAtomicRegister_of_partition`: over the
trivial value type `Unit` on `Fin 2` with `t = 1`, `A = {0}`, `B = {1}`, all partition hypotheses
hold yet `localRegisterProtocol (Fin 2) Unit ()` implements a `1`-resilient atomic register. -/
theorem abd_partition_drop_nontrivial_val :
    ∃ (A B : Finset (Fin 2)) (a₀ b₀ : Fin 2) (v₀ v₁ : Unit),
      Disjoint A B ∧ (∀ p : Fin 2, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ ¬ (v₁ ≠ v₀) ∧
      (localRegisterProtocol (Fin 2) Unit v₀).ImplementsAtomicRegister v₀ 1 := by
  refine ⟨{0}, {1}, 0, 1, (), (), by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  have hstart : unitLocalInv (localRegisterProtocol (Fin 2) Unit ()).start :=
    ⟨fun _ => rfl, fun _ hi => by simp only [Protocol.start, List.length_nil] at hi; omega,
      fun _ _ _ hj => by simp only [Protocol.start, List.length_nil] at hj; omega⟩
  have hinv_reach : ∀ s, (localRegisterProtocol (Fin 2) Unit ()).Reachable s →
      unitLocalInv s := fun s ⟨_, hxl⟩ =>
    LTS.mtrInv_of_trInv unitLocalInv_tr _ _ _ hxl hstart
  have hunit_valid : ∀ (s : State (Fin 2) Unit PUnit Unit),
      (localRegisterProtocol (Fin 2) Unit ()).Reachable s →
      seqValid () s.history (List.range s.history.length) := by
    intro s ⟨xl, hxl⟩
    have hinv_seq : (localRegisterProtocol (Fin 2) Unit ()).lts.TrInv
        (fun st => seqValid () st.history (List.range st.history.length)) := by
      intro st a st' htr hv
      cases a with
      | stutter => exact htr ▸ hv
      | deliver e =>
        obtain ⟨_, rfl⟩ := htr
        rwa [(localRegisterProtocol (Fin 2) Unit ()).doDeliver_of_resp_eq_none rfl]
      | invoke caller kind =>
        obtain ⟨_, rfl⟩ := htr
        let stDone : OpStatus Unit := match kind with
          | .read => .doneRead st.step ()
          | .write _ => .doneWrite st.step
        let rec' : OpRecord (Fin 2) Unit := ⟨caller, kind, st.step, stDone⟩
        have hhist : ((localRegisterProtocol (Fin 2) Unit ()).doInvoke caller kind st).history =
            st.history ++ [rec'] := by cases kind <;> rfl
        rw [hhist, List.length_append, List.length_singleton, List.range_succ]
        refine seqValid_append () (st.history ++ [rec']) (List.range st.history.length)
          [st.history.length] (seqValid_append_hist () st.history [rec'] hv) ?_
        refine ⟨by simp, ?_⟩
        cases kind <;> simp [rec', stDone, seqValid]
    exact LTS.mtrInv_of_trInv hinv_seq _ _ _ hxl trivial
  exact
    { linearizable := fun s hr => by
        obtain ⟨_, hcomp, hmono⟩ := hinv_reach s hr
        refine ⟨List.range s.history.length, List.nodup_range,
          fun i hi _ => List.mem_range.mpr hi, ?_, hunit_valid s hr⟩
        intro i _ j _ ⟨hi_lt, hj_lt, r, hr_step, hlt⟩
        have hidx {k : ℕ} (hk : k < s.history.length) :
            (List.range s.history.length).idxOf k = k := by
          simpa using List.Nodup.idxOf_getElem List.nodup_range k
            (hk.trans_eq List.length_range.symm)
        rw [hidx hi_lt, hidx hj_lt]
        obtain ⟨_, hr', _⟩ := hcomp i hi_lt
        cases hr'.symm.trans hr_step
        exact idx_lt_of_invStep_lt hmono hi_lt hj_lt hlt
      terminates := fun _ _ ss xs ha k i hi _ => by
        obtain ⟨_, hcomp, _⟩ := hinv_reach (ss k)
          ((localRegisterProtocol (Fin 2) Unit ()).admissibleRun_reachable ha k)
        exact ⟨k, hi, le_rfl, (hcomp i hi).1⟩ }

end ABD

/-! ### 3. Dolev–Strong Authenticated Synchronous Broadcast -/

section DolevStrong

open Cslib.Distributed.Byzantine

/-- Necessity of `hR : t + 1 ≤ R` in `dolevStrong_solvesAuthenticatedBroadcast`'s `agreement`:
on `Fin 3` with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 1` (`¬ (1 + 1 ≤ 1)`), and `F = {0}`
(`F.card ≤ 1`), a faulty dealer sending `[⟨true, [0]⟩]` only to `1` in round `1` splits honest
`1` and `2` after `R = 1` round. -/
theorem dolevStrong_agreement_drop_round_bound :
    ¬ (1 + 1 ≤ 1) ∧
    ∃ (F : Finset (Fin 3)) (adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool))
      (input : Bool) (i j : Fin 3),
      F.card ≤ 1 ∧ (dolevStrong (Fin 3) Bool 0 false 1).Unforgeable F input adv ∧
      i ∉ F ∧ j ∉ F ∧
      (dolevStrong (Fin 3) Bool 0 false 1).decision F adv input 1 i ≠
        (dolevStrong (Fin 3) Bool 0 false 1).decision F adv input 1 j := by
  let F : Finset (Fin 3) := {0}
  let adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool) :=
    fun r src dst => if r = 0 ∧ src = 0 ∧ dst = 1 then [⟨true, [0]⟩] else []
  refine ⟨by decide, F, adv, false, 1, 2, by decide, ?_, by decide, by decide, ?_⟩
  · intro r j _ dst c hc k hk hkF
    simp only [adv] at hc
    split_ifs at hc with h
    · rw [List.mem_singleton] at hc
      subst hc
      rw [List.mem_singleton] at hk
      subst hk
      exact False.elim (hkF (by decide))
    · cases hc
  · decide

/-- Necessity of `hR : t + 1 ≤ R` in `dolevStrong_solvesAuthenticatedBroadcast`'s `validity`:
on `Fin 2` with `dealer = 0`, `v₀ = false`, `t = 0`, `R = 0` (`¬ (0 + 1 ≤ 0)`), and `F = ∅`,
non-dealer `1` has not yet heard from `0` at round `0` and decides `false ≠ true`. -/
theorem dolevStrong_validity_drop_round_bound :
    ¬ (0 + 1 ≤ 0) ∧
    ∃ (F : Finset (Fin 2)) (adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool))
      (input : Bool) (i : Fin 2),
      F.card ≤ 0 ∧ (0 : Fin 2) ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 0).Unforgeable F input adv ∧
      i ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 0).decision F adv input 0 i ≠ input := by
  let adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool) := fun _ _ _ => []
  refine ⟨by decide, ∅, adv, true, 1, by decide, by decide,
    fun _ _ h => False.elim (Finset.notMem_empty _ h), by decide, by decide⟩

/-- Necessity of `hF : F.card ≤ t` in `dolevStrong_solvesAuthenticatedBroadcast`'s `agreement`:
on `Fin 4` with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 2` (`t + 1 ≤ R`), and `F = {0, 1}`
(`¬ F.card ≤ 1`), faulty `1` injects the unforgeable 2-signer chain `⟨true, [1, 0]⟩` only to `2`
in the final round `r = 1`, splitting honest `2` and `3`. -/
theorem dolevStrong_agreement_drop_fault_bound :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 4)) (adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool))
      (input : Bool) (i j : Fin 4),
      ¬ (F.card ≤ 1) ∧ (dolevStrong (Fin 4) Bool 0 false 1).Unforgeable F input adv ∧
      i ∉ F ∧ j ∉ F ∧
      (dolevStrong (Fin 4) Bool 0 false 1).decision F adv input 2 i ≠
        (dolevStrong (Fin 4) Bool 0 false 1).decision F adv input 2 j := by
  let F : Finset (Fin 4) := {0, 1}
  let adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool) :=
    fun r src dst => if r = 1 ∧ src = 1 ∧ dst = 2 then [⟨true, [1, 0]⟩] else []
  refine ⟨by decide, F, adv, false, 2, 3, by decide, ?_, by decide, by decide, ?_⟩
  · intro r j _ dst c hc k hk hkF
    simp only [adv] at hc
    split_ifs at hc with h
    · rw [List.mem_singleton] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact False.elim (hkF (by decide))
    · cases hc
  · decide

/-- Necessity of `hunf : Unforgeable F input adv` in `dolevStrong_solvesAuthenticatedBroadcast`
(breaking both `agreement` and `validity`): on `Fin 3` with `dealer = 0`, `v₀ = true`, `t = 1`,
`R = 2`, `F = {1}` (`F.card ≤ 1`, `dealer ∉ F`), and `input = false`, faulty `1` forges `0`'s
signature on `true` to `2` in round `2`, making `2` decide `true ≠ false` while `0` decides
`false`. -/
theorem dolevStrong_drop_unforgeable :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 3)) (adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool))
      (input : Bool) (i j : Fin 3),
      F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧
      ¬ (dolevStrong (Fin 3) Bool 0 true 1).Unforgeable F input adv ∧
      i ∉ F ∧ j ∉ F ∧
      (dolevStrong (Fin 3) Bool 0 true 1).decision F adv input 2 i ≠
        (dolevStrong (Fin 3) Bool 0 true 1).decision F adv input 2 j ∧
      (dolevStrong (Fin 3) Bool 0 true 1).decision F adv input 2 j ≠ input := by
  let F : Finset (Fin 3) := {1}
  let adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool) :=
    fun r src dst => if r = 1 ∧ src = 1 ∧ dst = 2 then [⟨true, [1, 0]⟩] else []
  refine ⟨by decide, F, adv, false, 0, 2, by decide, by decide, ?_, by decide, by decide, ?_, ?_⟩
  · intro hunf
    obtain ⟨r', hr', dst, c', hc', hval, _⟩ :=
      hunf 1 1 (by decide) 2 ⟨true, [1, 0]⟩ (by simp [adv]) 0 (by decide) (by decide)
    obtain ⟨_, hc'_rel, _⟩ := (dolevStrong_mem_toRelay_of_send (0 : Fin 3) true 1).mp hc'
    obtain ⟨_, _, _, _, hmem, _⟩ :=
      dolevStrong_toRelay_props (0 : Fin 3) true 1 F adv false hc'_rel
    rw [dolevStrong_state_dealer_extracted (0 : Fin 3) true 1 F adv false r',
      List.mem_singleton] at hmem
    exact Bool.noConfusion (hval.symm.trans hmem)
  · decide
  · decide

/-- Necessity of `hd : dealer ∉ F` in `dolevStrong_solvesAuthenticatedBroadcast`'s `validity`:
on `Fin 2` with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 2`, `F = {0}` (`F.card ≤ 1`,
`dealer ∈ F`), and silent `adv`, honest `1` decides `false ≠ true = input`. -/
theorem dolevStrong_validity_drop_dealer_honest :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 2)) (adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool))
      (input : Bool) (i : Fin 2),
      F.card ≤ 1 ∧ (0 : Fin 2) ∈ F ∧
      (dolevStrong (Fin 2) Bool 0 false 1).Unforgeable F input adv ∧
      i ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 1).decision F adv input 2 i ≠ input := by
  let adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool) := fun _ _ _ => []
  refine ⟨by decide, {0}, adv, true, 1, by decide, by decide,
    (fun _ _ _ _ _ hc => by cases hc), by decide, by decide⟩

/-- Necessity of `i ∉ F` in `dolevStrong_solvesAuthenticatedBroadcast`'s `agreement`: on `Fin 2`
with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 2`, `F = {0}` (`F.card ≤ 1`), `input = true`, and
silent `adv`, faulty `0 ∈ F` decides `true` while honest `1 ∉ F` decides `false`. -/
theorem dolevStrong_agreement_drop_honest :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 2)) (adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool))
      (input : Bool) (i j : Fin 2),
      F.card ≤ 1 ∧ (dolevStrong (Fin 2) Bool 0 false 1).Unforgeable F input adv ∧
      i ∈ F ∧ j ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 1).decision F adv input 2 i ≠
        (dolevStrong (Fin 2) Bool 0 false 1).decision F adv input 2 j := by
  let adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool) := fun _ _ _ => []
  refine ⟨by decide, {0}, adv, true, 0, 1, by decide,
    (fun _ _ _ _ _ hc => by cases hc), by decide, by decide, by decide⟩

end DolevStrong

end CslibFrontierTests.HypothesisTightness
