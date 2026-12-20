/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.Simulate
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Alphabet reduction

A machine with `k` work tapes over a finite alphabet `Γ`, whose input is binary (embedded in `Γ`
by `ι : Bool ↪ Γ`), is simulated by a machine with `k` work tapes over `Bool` in `3 * w` steps
per step, where `w = ⌈log₂ |Γ|⌉` is the width of a binary block code for `Γ`
(`Turing.MultiTapeTM.alphabetReduce`). The simulator reads the same input unencoded, and emits
`ι⁻¹` of each output symbol of the original machine in the image of `ι`.

This is the *Alphabet-Reduktion* of [Reischuk, Theorem 1.4.10][Reischuk1999], with an explicit
constant. In translation, Reischuk states that every language in `DTimeSpace_k(T, S)` can be
accepted by an `O(T)`-time-bounded and `O(S)`-space-bounded `k`-tape DTM that uses only a
two-element alphabet, such as `{β, 1}`, in its storage, where his proof calls `β` the blank
symbol. Here a function with binary input and output encodings, computed within time `T` and
space `S` by a machine with `k` work tapes over `Γ`, is computed by a machine with `k` work tapes
over `Bool` within time `3 ⌈log₂ |Γ|⌉ T` and space `(2 ⌈log₂ |Γ|⌉ + 1) S`: each work head of the
simulator stays within `⌈log₂ |Γ|⌉` cells of the block of a cell that the original head
visits. As everywhere in this library, the work tapes have a blank besides their
symbols, so their alphabet is `{□, 0, 1}`, one symbol more than Reischuk's. Reischuk introduces
`k`-tape machines (p. 26) with no separate input tape; here the input tape is separate from the
`k` work tapes.

The block code, which maps the blank to an all-blank block, is that of the Isabelle/HOL entry
[Multitape Alphabet Reduction][SalamonWehar2026]. That entry also covers nondeterministic
machines, on `k` tapes (the input included) that are infinite in one direction with a left-end
marker. It processes one tape at a time, so a step takes `k (5w + 2) + 2` steps for
`w = ⌈log₂ |Γ|⌉`, within `(6k + 1) w`. Here the tapes are infinite in both directions, the binary
input is read unencoded and all heads move together, so a step takes `3w` steps for any number
of tapes. [Arora and Barak, Claim 1.8][AroraBarak07]
state the same reduction, over `{0, 1, □, ▷}` within `4 ⌈log |Γ|⌉ T`.

## Main definitions

* `Turing.BlockCode.binary`: a binary block code of width `w` for an alphabet of at most `2 ^ w`
  symbols.

## Main results

* `Turing.MultiTapeTM.alphabetReduce_runFrom`: the simulator halts within `3 * w * t` steps when
  the original machine halts within `t` steps, with the corresponding output.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.alphabetReduce`: the same for computations, within
  `3 * w` times the time and `2 * w + 1` times the space.
* `Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet`: a function computed by
  a machine with `k` work tapes over a finite alphabet, with finitely many states, is computed by
  a machine with `k` work tapes over `Bool`, with finitely many states, within `3 ⌈log₂ |Γ|⌉`
  times the time and `2 ⌈log₂ |Γ|⌉ + 1` times the space.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.of_finite_alphabet`: the same, as computability.

## References

* [K. R. Reischuk, *Komplexitätstheorie (Band I: Grundlagen)*][Reischuk1999]
* [A. Z. Salamon, M. Wehar, *Multitape Alphabet Reduction*, Archive of Formal
  Proofs][SalamonWehar2026]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07]
-/

@[expose] public section

namespace Turing

namespace BlockCode

variable {Γ : Type*} [Fintype Γ]

/-- A binary block code of width `w` for an alphabet of at most `2 ^ w` symbols: each symbol is a
block of `w` bits, and the blank is `w` blanks. -/
noncomputable def binary (w : ℕ) [NeZero w] (h : Fintype.card Γ ≤ 2 ^ w) : BlockCode Γ w :=
  let e : Γ ↪ (Fin w → Bool) := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact h))
  { enc := fun a => match a with
      | none => fun _ => none
      | some a => fun j => some (e a j)
    enc_none := rfl
    injective := by
      rintro (_ | a) (_ | a') h
      · rfl
      · exact absurd (congrFun h 0) (by simp)
      · exact absurd (congrFun h 0) (by simp)
      · congr
        refine e.injective (funext fun j => ?_)
        simpa using congrFun h j }

end BlockCode

namespace MultiTapeTM

open AlphabetReduction

variable {k w : ℕ} [NeZero w] {Γ Q : Type*} {tm : MultiTapeTM k Γ Q} {ι : Bool ↪ Γ}
  {b : BlockCode Γ w} {x : List Bool}

/-- **Alphabet reduction, runs.** If `tm` has halted after `t` steps on `x.map ι`, the simulator
has halted after `3 * w * t` steps on `x`, with the output of `tm` mapped back by `ι`. -/
theorem alphabetReduce_runFrom {t : ℕ} (hhalt : (tm.runFrom (tm.initCfg (x.map ι)) t).Halted) :
    ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).Halted ∧
      ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).output =
        (tm.runFrom (tm.initCfg (x.map ι)) t).output.filterMap (Function.partialInv ι) := by
  rcases sim_runFrom (Or.inl (represents_init (tm := tm) (b := b))) t with hR | ⟨-, hs', hout⟩
  · refine ⟨?_, hR.output⟩
    rw [Cfg.Halted, hR.state, hhalt]
    rfl
  · exact ⟨hs', hout⟩

omit [NeZero w] in
private lemma filterMap_partialInv_map (y : List Bool) :
    (y.map ι).filterMap (Function.partialInv ι) = y := by
  simp [List.filterMap_map, Function.partialInv_left ι.injective]

/-- **Alphabet reduction, computations.** A computation of `tm` from `x.map ι` to `y.map ι` within
time `t` and space `s` is a computation of the simulator from `x` to `y` within time `3 * w * t`
and space `(2 * w + 1) * s`. -/
theorem ComputesInTimeAndSpace.alphabetReduce {y : List Bool} {t s : ℕ}
    (h : tm.ComputesInTimeAndSpace (x.map ι) (y.map ι) t s) :
    (tm.alphabetReduce ι b).ComputesInTimeAndSpace x y (3 * w * t) ((2 * w + 1) * s) := by
  obtain ⟨⟨u, hu, hout⟩, htime, hspace⟩ := h
  have hhalt := runsInTime_iff_halted.mp htime
  have hrun : tm.runFrom (tm.initCfg (x.map ι)) t = tm.runFrom (tm.initCfg (x.map ι)) u := by
    rcases le_total t u with htu | hut
    · exact (runFrom_eq_of_halt tm _ htu hhalt).symm
    · exact runFrom_eq_of_halt tm _ hut hu
  obtain ⟨hhalt', hout'⟩ := alphabetReduce_runFrom (b := b) hhalt
  rw [hrun, hout, filterMap_partialInv_map] at hout'
  refine computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨(MultiTapeNTM.ComputationPath.ofDeterministic _ x (3 * w * t)).toRunPath, rfl, hhalt',
      hout', le_rfl, ?_⟩
  -- each simulator head stays within `w` cells of a block of a cell visited by `tm`
  set P := MultiTapeNTM.ComputationPath.ofDeterministic tm (x.map ι) t
  calc _ ≤ ∑ i, ((MultiTapeNTM.RunPath.visitedByTapeHead P.toRunPath i).biUnion
          fun p => Finset.Icc (w * p - w) (w * p + w)).card :=
        MultiTapeNTM.RunPath.space_le_sum_card _ fun c' ⟨m, hm⟩ i => by
          rw [← hm, runPath_apply_eq_runFrom]
          obtain ⟨v, hv, hmem⟩ := workTapePos_runFrom_mem (tm := tm) (b := b) t
            (Nat.lt_succ_iff.mp m.isLt) i
          exact Finset.mem_biUnion.mpr ⟨_, (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mpr
            ⟨_, ⟨⟨v, Nat.lt_succ_of_le hv⟩, rfl⟩, rfl⟩, hmem⟩
    _ ≤ ∑ i, (2 * w + 1) * P.spaceUsedByTape i := Finset.sum_le_sum fun i _ => by
        refine Finset.card_biUnion_le.trans_eq
          ((Finset.sum_const_nat (m := 2 * w + 1) fun p _ => ?_).trans (Nat.mul_comm _ _))
        rw [Int.card_Icc]
        omega
    _ =(2 * w + 1) * P.space := (Finset.mul_sum ..).symm
    _ ≤ (2 * w + 1) * s := Nat.mul_le_mul_left _ (hspace P)

/-- **Alphabet reduction** [Reischuk, Theorem 1.4.10][Reischuk1999]. A function computed within
time `t` and space `s` by a machine with `k` work tapes and finitely many states over a finite
alphabet `Γ`, on inputs and outputs embedded by `ι : Bool ↪ Γ`, is computed by a machine with `k`
work tapes over `Bool` and finitely many states within time `3 * ⌈log₂ |Γ|⌉ * t` and space
`(2 * ⌈log₂ |Γ|⌉ + 1) * s`. See the module docstring for the deviations from the source. -/
theorem exists_computesFunInTimeAndSpace_of_finite_alphabet {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {Γ Q : Type} [Fintype Γ] [Finite Q]
    (ι : Bool ↪ Γ) (tm : MultiTapeTM k Γ Q) {t s : α → ℕ}
    (h : ∀ a, tm.ComputesInTimeAndSpace ((encIn a).map ι) ((encOut (f a)).map ι) (t a) (s a)) :
    ∃ (State : Type) (_ : Finite State) (tm' : MultiTapeTM k Bool State),
      tm'.ComputesFunInTimeAndSpace encIn encOut f
        (fun a => 3 * Nat.clog 2 (Fintype.card Γ) * t a)
        fun a => (2 * Nat.clog 2 (Fintype.card Γ) + 1) * s a := by
  have hpos : 0 < Nat.clog 2 (Fintype.card Γ) := by
    refine Nat.clog_pos one_lt_two ?_
    have := Fintype.card_le_of_embedding ι
    simp only [Fintype.card_bool] at this
    omega
  have : NeZero (Nat.clog 2 (Fintype.card Γ)) := ⟨hpos.ne'⟩
  exact ⟨_, inferInstance, tm.alphabetReduce ι (BlockCode.binary _ (Nat.le_pow_clog one_lt_two _)),
    fun a => (h a).alphabetReduce⟩

/-- **Alphabet reduction**, as computability: the machine of
`Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet`, without its number of
work tapes. -/
theorem ComputableInTimeAndSpace.of_finite_alphabet {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {Γ Q : Type} [Fintype Γ] [Finite Q]
    (ι : Bool ↪ Γ) (tm : MultiTapeTM k Γ Q) {t s : α → ℕ}
    (h : ∀ a, tm.ComputesInTimeAndSpace ((encIn a).map ι) ((encOut (f a)).map ι) (t a) (s a)) :
    ComputableInTimeAndSpace f encIn encOut (fun a => 3 * Nat.clog 2 (Fintype.card Γ) * t a)
      fun a => (2 * Nat.clog 2 (Fintype.card Γ) + 1) * s a :=
  let ⟨State, hState, tm', h'⟩ := exists_computesFunInTimeAndSpace_of_finite_alphabet ι tm h
  ⟨k, State, hState, tm', h'⟩

end MultiTapeTM

end Turing
