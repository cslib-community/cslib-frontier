/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.MoveHistory
public import Mathlib.Data.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Simulate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Hennie–Stearns theorem

The two-work-tape machine `hennieStearns tm` simulates the first `t` transitions of a
`k`-work-tape source within `(80 k + 2) (t + 1) (log₂ (t + 1) + 1)` steps. The theorem
`hennieStearns_prefix` applies to finite prefixes of both halting and infinite runs.

The machine represents each step of `tm` (`rep_step`) in time `1 + ∑ 80 · 2 ^ j` over the levels
`j` of the moves of the moving tracks. Along the run, the moves of each track have the levels of
a run of moves of a balanced track (`ZTrack.SameLen`). By `ZTrack.cost_le`, the sum of the
weights `2 ^ j` of these moves on each track is at most `t (log₂ (t + 1) + 1)`.

At each live source observation, `Rep` identifies the simulator’s actual tape contents, input
head, control state, and cumulative output. The simulator’s finite control and alphabet depend
on the source machine. A fixed universal interpreter instead takes a description on its input.
The source-space estimate in `hennieStearns_prefix` is an additional bound for this physical
implementation. Each head returns home between rearrangements, and a triggered half-zone
fits in the interval of cells the source head has already visited.

## Main results

* `Turing.MultiTapeTM.hennieStearns_prefix` proves the time simulation of
  [HennieStearns1966], Theorem 1, p. 541. The same observation also bounds visited space
  and recovers the output and halt status.
* `Turing.MultiTapeTM.hennieStearns_spec` specializes the clock and output to halting runs.

## References

* [F. C. Hennie and R. E. Stearns, *Two-tape simulation of multitape Turing
  machines*][HennieStearns1966]
-/

public section

namespace Turing.MultiTapeTM

open HennieStearns

variable {k : ℕ} {Symbol State : Type} (tm : MultiTapeTM k Symbol State)
  {x : List Symbol}

namespace HennieStearns

/-- Reach the represented `n`-th live source configuration with the same physical run
witnessing the amortized clock and the common confinement interval. -/
private theorem reach (x : List Symbol) (n : ℕ) {B : ℕ}
    (hn : (tm.runFrom (tm.initCfg x) n).state ≠ none)
    (hB : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) n).space ≤ B) :
    let start := (hennieStearns tm).initCfg (x.map Sum.inl)
    ∃ T Z J, n ≤ T ∧ Rep (tm.runFrom (tm.initCfg x) n) Z J ((hennieStearns tm).runFrom start T) ∧
      (∀ i, ZTrack.SameLen (Z i) ((blankTrack (Symbol := Symbol)).run 0 (moveHistory tm x n i))) ∧
      T ≤ 1 + n + ∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm x n i) ∧
      ConfinedRun (hennieStearns tm) start ((hennieStearns tm).runFrom start T) T (80 * B + 2) := by
  dsimp only
  induction n with
  | zero =>
    refine ⟨1, fun _ => blankTrack, 0, by omega, rep_init tm x, fun _ _ _ => rfl,
      by simp [moveHistory], ConfinedRun.of_time rfl ?_⟩
    intro i
    change |(0 : ℤ)| + 1 ≤ _
    simp; omega
  | succ n ih =>
    have hn' : (tm.runFrom (tm.initCfg x) n).state ≠ none := by
      intro h
      apply hn
      rw [runFrom_succ, step_of_halt h, h]
    obtain ⟨T, Z, J, hlow, hR, hsame, hT, hwindow⟩ :=
      ih hn' ((space_mono tm _ (Nat.le_succ n)).trans hB)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hn'
    rw [runFrom_succ] at hn ⊢
    set c := tm.runFrom (tm.initCfg x) n
    set a := tm.tr q c.inputSymbol c.workTapeSymbols
    set mv := moves a
    set W := written a Z
    let hist := moveHistory tm x n
    have hext : moveHistory tm x (n + 1) = fun i => recordMove (hist i) (mv i) := by
      funext i
      simp only [moveHistory, show (tm.runFrom (tm.initCfg x) n).state = some q from hq]
      rfl
    have hVW : ∀ i, (W i).Valid J := fun i => (hR.valid i).withCenter _
    have hVY : ∀ i, ((blankTrack (Symbol := Symbol)).run 0 (hist i)).Valid (hist i).length :=
      fun i => by simpa using blankTrack_valid.run (hist i)
    have htrig : ∀ i, (W i).trig J (srcSide mv i) =
        ((blankTrack (Symbol := Symbol)).run 0 (hist i)).trig (0 + (hist i).length)
          (Side.ofSign (mv i)) := fun i => by
      rw [zero_add]
      exact ZTrack.trig_eq_of_sameLen (hVW i) (hVY i) (hsame i) _
    have hb (i : Fin k) (_ : mv i ≠ 0) : 2 ^ (W i).trig J (srcSide mv i) ≤ B := by
      rw [htrig]
      have hr := two_pow_trig_le_spaceUsedByTape tm x (Y := blankTrack) blankTrack_valid
        blankTrack_balanced (List.prefix_rfl (l := moveHistory tm x n i)) (Side.ofSign (mv i))
      exact hr.trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        ((space_mono tm _ (Nat.le_succ n)).trans hB))
    obtain ⟨T', J', hpos, hT', hR', hwindow'⟩ := rep_step_confined tm hR hq hn hb
    rw [← runFrom_add] at hR'
    rw [hext]
    refine ⟨T + T', movedFrom mv 0 W J, J', by omega, hR', fun i => ?_, ?_, ?_⟩
    · simp only [movedFrom, recordMove, zero_le, true_and]
      split_ifs with hm
      · rw [ZTrack.run_append, zero_add]
        exact ZTrack.sameLen_move (hVW i) (hVY i) (hsame i) _
      · exact hsame i
    · have hcost : ∀ i, (blankTrack (Symbol := Symbol)).cost 0 (recordMove (hist i) (mv i)) =
          (blankTrack (Symbol := Symbol)).cost 0 (hist i) +
            (if mv i ≠ 0 then 2 ^ (W i).trig J (srcSide mv i) else 0) := fun i => by
        simp only [recordMove]
        split_ifs
        · rw [ZTrack.cost_append, htrig]
        · rfl
      have hops : opsTime mv 0 W J =
          ∑ i, 80 * (if mv i ≠ 0 then 2 ^ (W i).trig J (srcSide mv i) else 0) := by
        simp only [opsTime, zero_le, true_and]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> rfl
      simp only [hcost, mul_add, Finset.sum_add_distrib]
      change T' ≤ 1 + opsTime mv 0 W J at hT'
      change T ≤ 1 + n + ∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (hist i) at hT
      rw [hops] at hT'
      omega
    · simpa only [← runFrom_add] using hwindow.trans hwindow'

private theorem clock_le {m n T : ℕ} (hm : m ≤ n)
    (hT : T ≤ 2 + m + ∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm x m i)) :
    T ≤ (80 * k + 2) * (n + 1) * (Nat.log 2 (n + 1) + 1) := by
  let L := Nat.log 2 (n + 1) + 1
  have hcost (i : Fin k) :
      (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm x m i) ≤ n * L := by
    have hl := (length_moveHistory_le tm x m i).trans hm
    exact (ZTrack.cost_le _ blankTrack_valid blankTrack_balanced).trans
      (Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1))
  have hsum : (∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm x m i)) ≤
      k * (80 * (n * L)) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => Nat.mul_le_mul_left 80 (hcost i)
  have hl := Nat.le_mul_of_pos_right (n + 1) (show 0 < L from Nat.succ_pos _)
  have hp := Nat.mul_le_mul_left (80 * k) (Nat.mul_le_mul_right L (Nat.le_succ n))
  change T ≤ (80 * k + 2) * (n + 1) * L
  nlinarith

end HennieStearns

/-- **Hennie–Stearns prefix simulation** ([HennieStearns1966], Theorem 1, p. 541). Each prefix
of `n` source transitions through the first halt takes at most
`(80 k + 2) (n + 1) (log₂ (n + 1) + 1)` simulator steps. The paper gives `a n log₂ n` for
`n > 1`. Here one alphabet serves all tapes, so input and output use `Sum.inl`; the paper
enlarges the storage alphabet and sets I/O aside (Sections 2–3, pp. 534–535).

At each live observation, the physical configuration represents every source tape relative to
its head, the input position, and the state. At the first halt the observable result is its
cumulative output and halt status. For this implementation the same time witnesses at most
`320 s + 10` visited work cells, where `s` is the source's total visited work space. Observation
times reach arbitrarily far along an infinite source run. -/
theorem hennieStearns_prefix {n : ℕ}
    (live : ∀ m < n, (tm.runFrom (tm.initCfg x) m).state ≠ none) :
    let start := (hennieStearns tm).initCfg (x.map Sum.inl)
    let source := tm.runFrom (tm.initCfg x) n
    ∃ T ≥ n, T ≤ (80 * k + 2) * (n + 1) * (Nat.log 2 (n + 1) + 1) ∧
      ((hennieStearns tm).runFrom start T).state.isNone = source.state.isNone ∧
      ((hennieStearns tm).runFrom start T).output = source.output.map Sum.inl ∧
      (source.state ≠ none → ∃ Z J, Rep source Z J ((hennieStearns tm).runFrom start T)) ∧
      (MultiTapeNTM.RunPath.ofDeterministic (hennieStearns tm) start T).space ≤
        320 * (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) n).space + 10 := by
  dsimp only
  by_cases hn : (tm.runFrom (tm.initCfg x) n).state = none
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun h =>
      Option.some_ne_none _ (h ▸ hn))
    have hm := live m (Nat.lt_succ_self _)
    obtain ⟨T, Z, J, hlow, hr, _, hT, hc⟩ := reach tm x m hm (space_mono tm _ (Nat.le_succ m))
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hm
    have hterminal := hn
    rw [runFrom_succ] at hn
    obtain ⟨hh, hout⟩ := step_halt tm hr hq hn
    have hlast := hc.trans (ConfinedRun.of_time (a := 1) rfl (by
      intro l; rw [hr.workTapePos]; fin_cases l <;> simp [show |(1 : ℤ)| = 1 by decide]; omega))
    refine ⟨T + 1, by omega, clock_le tm (x := x) (Nat.le_succ m) (by omega), ?_, ?_,
      fun h => (h hterminal).elim, ?_⟩
    · rw [runFrom_add, hh, runFrom_succ, hn]
      rfl
    · rw [runFrom_add, hout, runFrom_succ]
    · exact ((hennieStearns tm).space_le_of_visited_subset_Icc _ _ hlast.confined).trans (by
        dsimp only
        omega)
  · obtain ⟨T, Z, J, hlow, hr, _, hT, hc⟩ := reach tm x n hn le_rfl
    refine ⟨T, hlow, clock_le tm (x := x) (le_refl n) (by omega), ?_,
      congrArg Cfg.output hr.eq, fun _ => ⟨Z, J, hr⟩, ?_⟩
    · rw [congrArg Cfg.state hr.eq]
      simp [hcfg]
    · exact ((hennieStearns tm).space_le_of_visited_subset_Icc _ _ hc.confined).trans (by omega)

/-- Halting-run corollary of `hennieStearns_prefix`. If the source halts on `x` within `t` steps,
the two-work-tape simulator halts on `x.map Sum.inl` with the mapped source output within
`(80 k + 2) (t + 1) (log₂ (t + 1) + 1)` steps. -/
theorem hennieStearns_spec {t : ℕ} (hhalt : (tm.runFrom (tm.initCfg x) t).Halted) :
    ∃ T ≤ (80 * k + 2) * (t + 1) * (Nat.log 2 (t + 1) + 1),
      ((hennieStearns tm).runFrom ((hennieStearns tm).initCfg (x.map Sum.inl)) T).Halted ∧
      ((hennieStearns tm).runFrom ((hennieStearns tm).initCfg (x.map Sum.inl)) T).output =
        (tm.runFrom (tm.initCfg x) t).output.map Sum.inl := by
  obtain ⟨n, hle, hn⟩ := exists_haltsAt hhalt
  obtain ⟨T, _, hT, hh, hout, _⟩ := hennieStearns_prefix tm (fun m hm => hn.not_halted hm)
  refine ⟨T, hT.trans ?_,
    Option.isNone_iff_eq_none.mp (hh.trans (congrArg Option.isNone hn.halted)), ?_⟩
  · gcongr
  · rw [hn.runFrom_eq hle]
    exact hout

end Turing.MultiTapeTM
