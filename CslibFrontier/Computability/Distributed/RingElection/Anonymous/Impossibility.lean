/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.RingElection.Anonymous.Waves
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Synchronous and Asynchronous Symmetry Impossibility Steps on Anonymous Rings

Synchronous anonymous ring protocols (`AnonProtocol`) and symmetry-based impossibility steps for
both synchronous rounds (`AnonProtocol.not_electsUniqueLeader_sync_of_two_le`) and asynchronous
sequential FIFO waves (`AnonAsyncProtocol.exists_rotWave_trace_leaders_card_ne_one`) on oriented
rings `Fin n` with `2 ≤ n` (steps towards [Angluin][Angluin1980b]).

## Main definitions

* `Cslib.Distributed.RingElection.AnonProtocol`, `AnonProtocol.unidir`: synchronous bidirectional
  (and unidirectional) anonymous ring protocols, with `stateFrom`, `run`, `leaders`, and
  `ElectsUniqueLeader`.

## Main results

* `Cslib.Distributed.RingElection.AnonProtocol.stateFrom_shift_eq`,
  `Cslib.Distributed.RingElection.AnonProtocol.state_shift_eq`: rotational equivariance and
  invariance of synchronous rounds on `Fin n`.
* `Cslib.Distributed.RingElection.AnonProtocol.leaders_card_eq_zero_or_self`: in any round, either
  `0` or all `n` nodes declare leadership.
* `Cslib.Distributed.RingElection.AnonProtocol.not_electsUniqueLeader_sync_of_two_le`:
  synchronous-round symmetry step on `Fin n` (`2 ≤ n`, after `[Angluin1980b]`).
* `Cslib.Distributed.RingElection.AnonAsyncProtocol.exists_rotWave_trace_leaders_card_ne_one`:
  rotational-wave symmetry step on `Fin n` (`2 ≤ n`, after `[Angluin1980b]`).

## References

* [D. Angluin, *Local and Global Properties in Networks of Processors*][Angluin1980b]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib

/-! ### Synchronous anonymous ring protocols -/

/-- A deterministic synchronous message-passing protocol for an anonymous oriented ring.

Every node starts in the common initial state `init`. In round `r`, each node `i` sends
`toPred r s` counter-clockwise to `i - 1` and `toSucc r s` clockwise to `i + 1`, then updates its
state via `recv r s fromPred fromSucc` where `fromPred` arrived from `i - 1` and `fromSucc`
arrived from `i + 1`. Because an `AnonProtocol` may depend on the ring size `n`, impossibility
applies even when `n` is known to all nodes. -/
structure AnonProtocol (S M : Type*) where
  /-- Common initial local state shared by all nodes before round `0`. -/
  init : S
  /-- Message sent counter-clockwise to predecessor `i - 1` in round `r`. -/
  toPred : ℕ → S → M
  /-- Message sent clockwise to successor `i + 1` in round `r`. -/
  toSucc : ℕ → S → M
  /-- Next state after round `r` from own state, message from `i - 1`, and message from `i + 1`. -/
  recv : ℕ → S → M → M → S
  /-- Boolean output predicate indicating whether a node declares itself leader. -/
  isLeader : S → Bool

namespace AnonProtocol

variable {S M : Type*} (P : AnonProtocol S M)

/-- Embed a unidirectional clockwise anonymous protocol (where each node sends `send r s` only to
`i + 1` and updates solely from its own state and the message received from `i - 1`) as an
`AnonProtocol`. The counter-clockwise field `toPred` is ignored by `recv`. -/
@[expose] def unidir (init : S) (send : ℕ → S → M) (recv : ℕ → S → M → S) (isLeader : S → Bool) :
    AnonProtocol S M where
  init := init
  toPred := send
  toSucc := send
  recv r s fromPred _ := recv r s fromPred
  isLeader := isLeader

/-- State of node `i : Fin n` after `r` synchronous rounds from an arbitrary initial state
assignment `s₀ : Fin n → S`. -/
@[expose] def stateFrom {n : ℕ} [NeZero n] (s₀ : Fin n → S) : ℕ → Fin n → S
  | 0, i => s₀ i
  | r + 1, i =>
    P.recv r (stateFrom s₀ r i)
      (P.toSucc r (stateFrom s₀ r (i - 1)))
      (P.toPred r (stateFrom s₀ r (i + 1)))

/-- State of node `i : Fin n` after `r` synchronous rounds from the anonymous uniform initial
configuration `fun _ => P.init`. -/
@[expose] def run (n : ℕ) [NeZero n] (r : ℕ) (i : Fin n) : S :=
  P.stateFrom (fun _ => P.init) r i

@[simp] theorem stateFrom_zero {n : ℕ} [NeZero n] (s₀ : Fin n → S) (i : Fin n) :
    P.stateFrom s₀ 0 i = s₀ i := rfl

@[simp] theorem run_zero (n : ℕ) [NeZero n] (i : Fin n) : P.run n 0 i = P.init := rfl

/-- Shifting node indices by `+ k` mod `n` commutes with every synchronous round on `Fin n`. -/
theorem stateFrom_shift_eq {n : ℕ} [NeZero n] (s₀ : Fin n → S) (k : Fin n) (r : ℕ) (i : Fin n) :
    P.stateFrom s₀ r (i + k) = P.stateFrom (fun j => s₀ (j + k)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [stateFrom, stateFrom, add_sub_right_comm, add_right_comm, ih, ih, ih]

/-- From a uniform initial state on `Fin n`, shifting any node index by `+ k` mod `n` leaves its
state unchanged after every synchronous round `r`. -/
theorem state_shift_eq (n : ℕ) [NeZero n] (r : ℕ) (i k : Fin n) :
    P.run n r (i + k) = P.run n r i :=
  P.stateFrom_shift_eq (fun _ => P.init) k r i

private theorem run_eq (n : ℕ) [NeZero n] (r : ℕ) (i j : Fin n) :
    P.run n r i = P.run n r j :=
  add_sub_cancel j i ▸ P.state_shift_eq n r j (i - j)

private theorem isLeader_run_forall_of_exists (n : ℕ) [NeZero n] (r : ℕ)
    (hex : ∃ i : Fin n, P.isLeader (P.run n r i) = true) :
    ∀ i : Fin n, P.isLeader (P.run n r i) = true :=
  let ⟨i₀, hi₀⟩ := hex
  fun i => P.run_eq n r i i₀ ▸ hi₀

/-- The set of nodes declaring `isLeader = true` after `r` rounds on `Fin n`. -/
@[expose] def leaders (n : ℕ) [NeZero n] (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => P.isLeader (P.run n r i) = true

/-- Unique leader election at round `r`: exactly one node in `Fin n` declares `isLeader = true`. -/
@[expose] def ElectsUniqueLeader (n : ℕ) [NeZero n] (r : ℕ) : Prop :=
  (P.leaders n r).card = 1

/-- `ElectsUniqueLeader` is equivalent to unique existence
`∃! i, P.isLeader (P.run n r i) = true`. -/
theorem electsUniqueLeader_iff_existsUnique (n : ℕ) [NeZero n] (r : ℕ) :
    P.ElectsUniqueLeader n r ↔ ∃! i : Fin n, P.isLeader (P.run n r i) = true := by
  rw [ElectsUniqueLeader, Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, leaders, Finset.mem_filter, Finset.mem_univ,
    true_and, ExistsUnique]

/-- After any round `r`, the number of leaders in an anonymous `n`-ring is either `0` or `n`. -/
theorem leaders_card_eq_zero_or_self (n : ℕ) [NeZero n] (r : ℕ) :
    (P.leaders n r).card = 0 ∨ (P.leaders n r).card = n := by
  by_cases hex : ∃ i : Fin n, P.isLeader (P.run n r i) = true
  · refine Or.inr (Eq.trans (congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun i => ?_))
      (Fintype.card_fin n))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, P.isLeader_run_forall_of_exists n r hex i⟩
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hex ⟨i, (Finset.mem_filter.mp hi).2⟩))

/-- A synchronous-round symmetry step on anonymous oriented rings `Fin n` (a step towards
[Angluin][Angluin1980b], not the general processor-network covering endpoint): for `2 ≤ n`, no
deterministic `AnonProtocol`—bidirectional or unidirectional, even parameterized by `n`—elects a
unique leader in any synchronous round `r`. -/
theorem not_electsUniqueLeader_sync_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (r : ℕ) :
    ¬ P.ElectsUniqueLeader n r := by
  rw [ElectsUniqueLeader]
  rcases P.leaders_card_eq_zero_or_self n r with h0 | hn_eq <;> omega

end AnonProtocol

/-! ### Asynchronous FIFO rotational-wave impossibility step -/

namespace AnonAsyncProtocol

variable {S M : Type*} (P : AnonAsyncProtocol S M)

/-- A sequential-FIFO-wave symmetry step on anonymous oriented rings `Fin n` (a step towards
[Angluin][Angluin1980b], not the general asynchronous processor-network endpoint): from
`P.initConfig n` (`2 ≤ n`), for every target wave count `W` there exists an enabled multi-step FIFO
trace `sched` in `P.lts n` that either completes `W` nonempty waves or reaches a quiescent terminal
configuration (`(P.lts n).IsTerminal`), with leader cardinality `≠ 1`. -/
theorem exists_rotWave_trace_leaders_card_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (W : ℕ) :
    ∃ sched cfg,
      (P.lts n).MTr (P.initConfig n) sched cfg ∧
      (W * n ≤ sched.length ∨ (P.lts n).IsTerminal cfg) ∧
      (P.configLeaders cfg).card ≠ 1 := by
  have hbuild : ∀ w : ℕ, ∃ sched cfg s cs cp,
      (P.lts n).MTr (P.initConfig n) sched cfg ∧
      cfg.IsUniform s cs cp ∧
      (w * n ≤ sched.length ∨ (cs = [] ∧ cp = [])) := by
    intro w
    induction w with
    | zero =>
      exact ⟨[], P.initConfig n, P.init, P.initToSucc, P.initToPred, LTS.MTr.refl,
        ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, Or.inl (by simp)⟩
    | succ w ih =>
      obtain ⟨sched, cfg, s, cs, cp, hmtr, huni, hlen_or_empty⟩ := ih
      rcases hlen_or_empty with hlen | ⟨hcs, hcp⟩
      · by_cases hcs : cs ≠ []
        · obtain ⟨hw_mtr, s', cs', cp', hw_uni⟩ := P.mtr_rotWave_uniform huni .clockwise
          refine ⟨sched ++ clockwiseWave n, P.exec cfg (clockwiseWave n), s', cs', cp',
            hmtr.comp (P.lts n) (hw_mtr hcs), hw_uni, Or.inl ?_⟩
          simp only [clockwiseWave, List.length_append, List.length_map, List.length_finRange,
            Nat.succ_mul]
          omega
        · by_cases hcp : cp ≠ []
          · obtain ⟨hw_mtr, s', cs', cp', hw_uni⟩ := P.mtr_rotWave_uniform huni .counter
            refine ⟨sched ++ counterWave n, P.exec cfg (counterWave n), s', cs', cp',
              hmtr.comp (P.lts n) (hw_mtr hcp), hw_uni, Or.inl ?_⟩
            simp only [counterWave, List.length_append, List.length_map, List.length_finRange,
              Nat.succ_mul]
            omega
          · exact ⟨sched, cfg, s, cs, cp, hmtr, huni, Or.inr ⟨not_not.mp hcs, not_not.mp hcp⟩⟩
      · exact ⟨sched, cfg, s, cs, cp, hmtr, huni, Or.inr ⟨hcs, hcp⟩⟩
  obtain ⟨sched, cfg, s, cs, cp, hmtr, huni, hdone⟩ := hbuild W
  refine ⟨sched, cfg, hmtr, ?_, ?_⟩
  · exact hdone.imp_right fun ⟨hcs, hcp⟩ ⟨dir, t⟩ _ ⟨hen, _⟩ => by
      cases dir
      · exact hen ((huni.2.1 (t - 1)).trans hcs)
      · exact hen ((huni.2.2 (t + 1)).trans hcp)
  · by_cases hs : P.isLeader s = true <;> simp [configLeaders, huni.1, hs]
    omega

end AnonAsyncProtocol

end Cslib.Distributed.RingElection
