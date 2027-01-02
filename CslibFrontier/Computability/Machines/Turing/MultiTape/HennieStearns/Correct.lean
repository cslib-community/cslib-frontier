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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Native Hennie–Stearns simulation with two work tapes

This is a native formulation of the Hennie–Stearns construction. [HennieStearns1966],
Theorem 1 (printed p. 541), sets input and output aside and counts two tapes. The native
simulator `hennieStearns tm` has two work tapes in addition to a read-only input tape and a
write-only output tape. No bridge to the paper's I/O-free model is proved here.

The simulator realizes the first `t` transitions of a `k`-work-tape source within
`(80 k + 2) (t + 1) (log₂ (t + 1) + 1)` steps. For a source with finitely supported work tapes,
`hennieStearns_recorded_prefix` starts the simulator with marked, preloaded zones.
`hennieStearns_prefix` includes the boot from ordinary blank work tapes. Both cover finite
prefixes up to and including the first halt, as well as finite prefixes of infinite runs.

For a source transition with a live successor, `rep_step` gives a representation of that
successor in at most `1 + ∑ 80 · 2 ^ j` simulator steps, summing over the move levels `j` of the
moving tracks. For a terminal source transition, `step_halt` gives one simulator step that halts
with the source's cumulative output mapped by `Sum.inl`; it does not claim a representation of
the terminal configuration.

Along the run, the moves of each track have the levels of a run of moves of a balanced track
(`ZTrack.SameLen`). By `ZTrack.cost_le`, the sum of the weights `2 ^ j` of these moves on each
track is at most `t (log₂ (t + 1) + 1)`.

At each live source observation, `Rep` identifies the simulator’s actual tape contents, input
head, control state, and cumulative output. The simulator’s finite control and alphabet depend
on the source machine. A fixed universal interpreter instead takes a description on its input.
The source-space estimate in `hennieStearns_prefix` is an additional bound for this physical
implementation. Each head returns home between rearrangements, and a triggered half-zone
fits in the interval of cells the source head has already visited.

## Main results

* `Turing.MultiTapeTM.hennieStearns_recorded_prefix` bounds time and visited work space and
  recovers cumulative output and halt status at the same simulator observation.
* `Turing.MultiTapeTM.hennieStearns_spec` specializes the clock and output to halting runs.

## References

* [F. C. Hennie and R. E. Stearns, *Two-tape simulation of multitape Turing
  machines*][HennieStearns1966]
  ([public copy](https://www.ccs.neu.edu/home/viola/classes/papers/HennieStearns66.pdf))
-/

public section

namespace Turing.MultiTapeTM

open HennieStearns

variable {k : ℕ} {Symbol State : Type} (tm : MultiTapeTM k Symbol State)
  {x : List Symbol}

namespace HennieStearns

/-- The clock, physical representation and visited space at a single simulator time. -/
structure PrefixRun (c₀ : Cfg k Symbol State x)
    (start : Cfg 2 (HSym k Symbol) (HState k State) (x.map Sum.inl)) (n T : ℕ) : Prop where
  progress : n ≤ T
  time_le : T ≤ (80 * k + 2) * (n + 1) * (Nat.log 2 (n + 1) + 1)
  halt : ((hennieStearns tm).runFrom start T).state.isNone = (tm.runFrom c₀ n).state.isNone
  output : ((hennieStearns tm).runFrom start T).output = (tm.runFrom c₀ n).output.map Sum.inl
  rep : (tm.runFrom c₀ n).state ≠ none →
    ∃ Z J, Rep (tm.runFrom c₀ n) Z J ((hennieStearns tm).runFrom start T)
  space_le : (MultiTapeNTM.RunPath.ofDeterministic (hennieStearns tm) start T).space ≤
    320 * (MultiTapeNTM.RunPath.ofDeterministic tm c₀ n).space + 10

/-- Both the native boot and the preloaded configuration begin with balanced tracks. -/
private structure Setup (c₀ : Cfg k Symbol State x)
    (start : Cfg 2 (HSym k Symbol) (HState k State) (x.map Sum.inl)) where
  time : ℕ
  time_le : time ≤ 1
  tracks : Fin k → ZTrack Symbol
  levels : ℕ
  rep : Rep c₀ tracks levels ((hennieStearns tm).runFrom start time)
  balanced : ∀ i, (tracks i).Balanced
  margin : ∀ i, |start.workTapePos i| + time ≤ (2 : ℤ)

variable {start : Cfg 2 (HSym k Symbol) (HState k State) (x.map Sum.inl)}

/-- Reach the represented `n`-th live source configuration with the same physical run
witnessing the amortized clock and the common confinement interval. -/
private theorem reach (c₀ : Cfg k Symbol State x) (setup : Setup tm c₀ start) (n : ℕ) {B : ℕ}
    (hn : (tm.runFrom c₀ n).state ≠ none)
    (hB : (MultiTapeNTM.RunPath.ofDeterministic tm c₀ n).space ≤ B) :
    ∃ T Z J, n ≤ T ∧ Rep (tm.runFrom c₀ n) Z J ((hennieStearns tm).runFrom start T) ∧
      (∀ i, ZTrack.SameLen (Z i) ((blankTrack (Symbol := Symbol)).run 0 (moveHistory tm c₀ n i))) ∧
      T ≤ 1 + n + ∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm c₀ n i) ∧
      ConfinedRun (hennieStearns tm) start ((hennieStearns tm).runFrom start T) T (80 * B + 2) := by
  induction n with
  | zero =>
    refine ⟨setup.time, setup.tracks, setup.levels, Nat.zero_le _, setup.rep, ?_, ?_,
      ConfinedRun.of_time rfl (fun i => (setup.margin i).trans (by simp))⟩
    · intro i s j
      exact (setup.balanced i s j).trans (blankTrack_balanced (Symbol := Symbol) s j).symm
    · simpa [moveHistory, ZTrack.cost] using setup.time_le
  | succ n ih =>
    have hn' : (tm.runFrom c₀ n).state ≠ none := by
      intro h
      apply hn
      rw [runFrom_succ, step_of_halt h, h]
    obtain ⟨T, Z, J, hlow, hR, hsame, hT, hwindow⟩ :=
      ih hn' ((space_mono tm _ (Nat.le_succ n)).trans hB)
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hn'
    rw [runFrom_succ] at hn ⊢
    set c := tm.runFrom c₀ n
    set a := tm.tr q c.inputSymbol c.workTapeSymbols
    set mv := moves a
    set W := written a Z
    let hist := moveHistory tm c₀ n
    have hext : moveHistory tm c₀ (n + 1) = fun i => recordMove (hist i) (mv i) := by
      funext i
      simp only [moveHistory, show (tm.runFrom c₀ n).state = some q from hq]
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
      have hr := two_pow_trig_le_spaceUsedByTape tm c₀ (Y := blankTrack) blankTrack_valid
        blankTrack_balanced (List.prefix_rfl (l := moveHistory tm c₀ n i)) (Side.ofSign (mv i))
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

private theorem clock_le (c₀ : Cfg k Symbol State x) {m n T : ℕ} (hm : m ≤ n)
    (hT : T ≤ 2 + m + ∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm c₀ m i)) :
    T ≤ (80 * k + 2) * (n + 1) * (Nat.log 2 (n + 1) + 1) := by
  let L := Nat.log 2 (n + 1) + 1
  have hcost (i : Fin k) :
      (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm c₀ m i) ≤ n * L := by
    have hl := (length_moveHistory_le tm c₀ m i).trans hm
    exact (ZTrack.cost_le _ blankTrack_valid blankTrack_balanced).trans
      (Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1))
  have hsum : (∑ i, 80 * (blankTrack (Symbol := Symbol)).cost 0 (moveHistory tm c₀ m i)) ≤
      k * (80 * (n * L)) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => Nat.mul_le_mul_left 80 (hcost i)
  have hl := Nat.le_mul_of_pos_right (n + 1) (show 0 < L from Nat.succ_pos _)
  have hp := Nat.mul_le_mul_left (80 * k) (Nat.mul_le_mul_right L (Nat.le_succ n))
  change T ≤ (80 * k + 2) * (n + 1) * L
  nlinarith

private theorem prefixFromSetup (c₀ : Cfg k Symbol State x) (setup : Setup tm c₀ start) {n : ℕ}
    (live : ∀ m < n, (tm.runFrom c₀ m).state ≠ none) :
    ∃ T, PrefixRun tm c₀ start n T := by
  obtain rfl | hnpos := Nat.eq_zero_or_pos n
  · have hr := setup.rep
    have hc := ConfinedRun.of_time (tm := hennieStearns tm) rfl (r := 2) setup.margin
    refine ⟨setup.time, Nat.zero_le _, ?_, ?_, congrArg Cfg.output hr.eq,
      fun _ => ⟨_, _, hr⟩, ?_⟩
    · simpa using setup.time_le.trans (show 1 ≤ 80 * k + 2 by omega)
    · rw [congrArg Cfg.state hr.eq]
      change (c₀.state.map HState.apply).isNone = c₀.state.isNone
      simp
    · exact ((hennieStearns tm).space_le_of_visited_subset_Icc _ _ hc.confined).trans (by omega)
  by_cases hn : (tm.runFrom c₀ n).state = none
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    have hm := live m (Nat.lt_succ_self _)
    obtain ⟨T, Z, J, hlow, hr, _, hT, hc⟩ :=
      reach tm c₀ setup m hm (space_mono tm _ (Nat.le_succ m))
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hm
    have hterminal := hn
    rw [runFrom_succ] at hn
    obtain ⟨hh, hout⟩ := step_halt tm hr hq hn
    have hlast := hc.trans (ConfinedRun.of_time (a := 1) rfl (by
      intro l; rw [hr.workTapePos]; fin_cases l <;> simp [show |(1 : ℤ)| = 1 by decide]; omega))
    refine ⟨T + 1, by omega, clock_le tm c₀ (Nat.le_succ m) (by omega), ?_, ?_,
      fun h => (h hterminal).elim, ?_⟩
    · rw [runFrom_add, hh, runFrom_succ, hn]
      rfl
    · rw [runFrom_add, hout, runFrom_succ]
    · exact ((hennieStearns tm).space_le_of_visited_subset_Icc _ _ hlast.confined).trans (by
        dsimp only
        omega)
  · obtain ⟨T, Z, J, hlow, hr, _, hT, hc⟩ := reach tm c₀ setup n hn le_rfl
    refine ⟨T, hlow, clock_le tm c₀ (le_refl n) (by omega), ?_,
      congrArg Cfg.output hr.eq, fun _ => ⟨Z, J, hr⟩, ?_⟩
    · rw [congrArg Cfg.state hr.eq]
      simp [hcfg]
    · exact ((hennieStearns tm).space_le_of_visited_subset_Icc _ _ hc.confined).trans (by omega)

/-- A configuration with the source work tapes already recorded in balanced zones around their
respective heads. The main tape carries level boundaries through level count `J`. -/
noncomputable def recordedCfg (c₀ : Cfg k Symbol State x) (J : ℕ) :
    Cfg 2 (HSym k Symbol) (HState k State) (x.map Sum.inl) :=
  hcfg (c₀.state.map .apply) ⟨c₀.inputPos.val, by simp⟩
    (encA (fun i => ZTrack.ofTape (c₀.workTapes i) (c₀.workTapePos i)) J none)
    (encB [] []) 0 1 (c₀.output.map Sum.inl)

end HennieStearns

/-- **Native prefix simulation from marked preloaded zones.**
A single preloaded configuration of the simulator, with two work tapes and separate input and
output tapes, serves every prefix through the first halt of a source with finitely supported
work tapes. Time and visited space are measured from that configuration, whose marked level
boundaries enclose the recorded data. In contrast, the construction of [HennieStearns1966],
Theorem 1 (printed p. 541), starts with unmarked zones and sets I/O aside.

At a live observation the simulator represents the source's work tapes relative to their heads,
input position and state. At every observation, including the first halt, it recovers cumulative
output and halt status and has visited at most `320 * s + 10` work cells, where `s` is the source's
visited work space. A native transition to `none` may emit a symbol and move a head, unlike the
paper's stopping operation, which leaves its configuration unchanged. -/
theorem hennieStearns_recorded_prefix (c₀ : Cfg k Symbol State x)
    (finite : ∀ i, {z | c₀.workTapes i z ≠ none}.Finite) :
    ∃ J, Rep c₀ (fun i => ZTrack.ofTape (c₀.workTapes i) (c₀.workTapePos i)) J (recordedCfg c₀ J) ∧
      ∀ n, (∀ m < n, (tm.runFrom c₀ m).state ≠ none) →
        ∃ T, PrefixRun tm c₀ (recordedCfg c₀ J) n T := by
  obtain ⟨J, hJ⟩ := ZTrack.exists_level_of_finite_support c₀.workTapes c₀.workTapePos finite
  have hr : Rep c₀ (fun i => ZTrack.ofTape (c₀.workTapes i) (c₀.workTapePos i)) J
      (recordedCfg c₀ J) :=
    ⟨fun i => ZTrack.valid_ofTape (hJ i), fun i => ZTrack.agree_ofTape (hJ i), rfl, rfl⟩
  refine ⟨J, hr, fun n => prefixFromSetup tm c₀ ⟨0, by decide, _, J, hr,
    fun i => ZTrack.balanced_ofTape _ _, ?_⟩⟩
  intro i
  change |(![0, 1] : Fin 2 → ℤ) i| + 0 ≤ 2
  fin_cases i <;> decide

/-- From ordinary blank work tapes the native simulator boots on `x.map Sum.inl`, and the clock
includes that boot. The joint bounds of `PrefixRun` hold for each finite prefix up to and
including the first halt, and for each finite prefix of an infinite run. -/
theorem hennieStearns_prefix {n : ℕ}
    (live : ∀ m < n, (tm.runFrom (tm.initCfg x) m).state ≠ none) :
    ∃ T, PrefixRun tm (tm.initCfg x) ((hennieStearns tm).initCfg (x.map Sum.inl)) n T :=
  prefixFromSetup tm (tm.initCfg x) ⟨1, by decide, _, 0, rep_init tm x,
    fun _ => blankTrack_balanced, fun _ => by change |(0 : ℤ)| + 1 ≤ 2; decide⟩ live

/-- Halting-run corollary of `hennieStearns_prefix`. If the source halts on `x` within `t` steps,
the native simulator, with two work tapes and separate input and output tapes, halts on
`x.map Sum.inl` with the mapped source output within `(80 k + 2) (t + 1) (log₂ (t + 1) + 1)`
steps. -/
theorem hennieStearns_spec {t : ℕ} (hhalt : (tm.runFrom (tm.initCfg x) t).Halted) :
    ∃ T ≤ (80 * k + 2) * (t + 1) * (Nat.log 2 (t + 1) + 1),
      ((hennieStearns tm).runFrom ((hennieStearns tm).initCfg (x.map Sum.inl)) T).Halted ∧
      ((hennieStearns tm).runFrom ((hennieStearns tm).initCfg (x.map Sum.inl)) T).output =
        (tm.runFrom (tm.initCfg x) t).output.map Sum.inl := by
  obtain ⟨n, hle, hn⟩ := exists_haltsAt hhalt
  obtain ⟨T, h⟩ := hennieStearns_prefix tm (fun m hm => hn.not_halted hm)
  refine ⟨T, h.time_le.trans ?_,
    Option.isNone_iff_eq_none.mp (h.halt.trans (congrArg Option.isNone hn.halted)), ?_⟩
  · gcongr
  · rw [hn.runFrom_eq hle]
    exact h.output

end Turing.MultiTapeTM
