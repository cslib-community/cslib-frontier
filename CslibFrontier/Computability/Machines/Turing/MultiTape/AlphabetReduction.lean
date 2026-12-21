/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.Simulate
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Alphabet reduction

A machine with `k` work tapes over a finite alphabet `Γ`, whose input is binary (embedded in `Γ`
by `ι : Bool ↪ Γ`), is simulated by a machine with `k` work tapes over `Bool`
(`Turing.MultiTapeTM.alphabetReduce`). Each cell of a work tape of the original machine becomes a
block of `w` cells, written with a block code, and each step a round of `3 * w` steps. The
simulator reads the same input unencoded, and emits `ι⁻¹` of each output symbol of the original
machine in the image of `ι`.

With the block code of Reischuk's proof
(`Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero`), each cell of `Γ`, the blank
included, is a string of `w = ⌈log₂ (|Γ| + 1)⌉` bits, and the bit `0` is written as the blank.
The work tapes of the simulator then hold only two values, the blank and `true`
(`Turing.MultiTapeTM.alphabetReduce_workTapes_ne`).

## The model

The machines are those of `Turing.MultiTapeTM`, with the conventions of this library:

* **Tapes.** A read-only input tape holds the input between two blank end cells; its head starts
  on the first input symbol and moves both ways, stopping at the end cells. There are `k` work
  tapes, infinite in both directions and initially blank, each with one head starting at cell
  `0`. A write-only output tape receives at most one symbol per step.
* **Alphabet.** One alphabet `Γ` serves all tapes. A work-tape cell holds a symbol of `Γ` or the
  blank `none`, which is not in `Γ`; there is no start symbol.
* **Halting.** A machine halts by a transition to no state; a halted configuration stays fixed.
* **Time and space** (`Turing.MultiTapeTM.ComputesInTimeAndSpace`). Computing `y` from `x` within
  time `t` and space `s` means halting with output `y` within `t` steps, with no computation path
  visiting more than `s` work-tape cells: the cells each head occupies, its start cell included,
  summed over the tapes. The bounds are per input, not per input length.
* **What is computed.** A function, through encodings of its inputs and outputs as binary
  strings; a language is the case of its characteristic function.

## The sources

**[Reischuk, Theorem 1.4.10][Reischuk1999]** (*Alphabet-Reduktion*): every language in
`DTimeSpace_k(T, S)` is accepted by an `O(T)`-time- and `O(S)`-space-bounded `k`-tape DTM that uses
only a two-element alphabet such as `{β, 1}` in its storage. Against his definitions:

* **Tapes.** His machines have an input over a fixed alphabet `Σ_E` and a storage `G` (p. 49);
  his `k` storage tapes are our `k` work tapes. Nothing here depends on the geometry of his
  tapes.
* **Storage alphabet.** His proof writes each symbol, the blank included, as `log |Σ|` bits with
  the blank `β` for `0`. That is `Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero`,
  and the headline states that the work tapes hold only the blank and `true`.
* **Time.** A `T`-time-bounded machine computes for at most `T(|X|)` steps on every input `X`
  (Definition 1.4.2), as our time bound does, with `t` a function of the input.
* **Space.** His space counts the storage cells a head enters (Definition 1.1.2), as ours does,
  except that a cell entered and never left, with its blank unchanged, is not counted. There is at
  most one such cell per tape, so the two measures differ by at most `k`, and `(2 * w + 1) * s` is
  `O(S)` in his measure when `S ≥ 1`. When `S = 0`, no block simulation (his included) leaves the
  storage unused, since reading a block moves the head.
* **Input alphabet.** His `Σ_E` is arbitrary. Here one alphabet serves all tapes, so the
  simulator, over `Bool`, reads binary input, embedded in `Γ` by `ι`.
* **Acceptance.** His theorem is about languages; ours computes functions.
* **Constants.** His `O(T)` and `O(S)` are `3 * w * T` and `(2 * w + 1) * S` with
  `w = ⌈log₂ (|Γ| + 1)⌉`, where `|Γ| + 1` is the size of his `Σ`, which includes the blank.

**[Arora and Barak, Claim 1.8][AroraBarak07]**: for `f : {0, 1}* → {0, 1}` and time-constructible
`T`, a function computed in time `T(n)` by a machine over `Γ` is computed in time
`4 ⌈log |Γ|⌉ T(n)` by one over `{0, 1, □, ▷}`. Their machines have `k` tapes infinite in one
direction with the start symbol `▷` in the first cell, a head moving left from it staying in
place; the first tape is the read-only input tape and the last is the output tape, which is
read-write. Their `Γ` contains `□` and `▷`. The result here is the same reduction in the model
above, not in theirs:

* our tapes are infinite in both directions, so there is no start symbol;
* their `k` counts the input and output tapes, ours only the work tapes, the output tape being
  separate and write-only;
* neither time-constructibility of `T` nor a Boolean range of `f` is needed;
* their alphabet for a machine over our `Γ` is `Γ ∪ {□, ▷}`, so our `3 ⌈log₂ (|Γ| + 1)⌉ T` is
  within their `4 ⌈log |Γ ∪ {□, ▷}|⌉ T`, and our storage uses two values, not four.

**The Isabelle/HOL entry [Multitape Alphabet Reduction][SalamonWehar2026]** proves the reduction
for nondeterministic machines on `k` tapes (the input included) that are infinite in one direction
with a left-end marker, over `{□, ▷, 0, 1}`. It processes one tape at a time, so a step takes
`k (5w + 2) + 2` steps for `w = ⌈log₂ |Γ|⌉`, within `(6k + 1) w`. Here all heads move together, so
a step takes `3w` steps for any number of tapes.

## Main definitions

* `Turing.MultiTapeTM.AlphabetReduction.BlockCode.TwoValued`: a block code whose blocks use
  only the blank and `true`.
* `Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero`: Reischuk's block code.

## Main results

* `Turing.MultiTapeTM.alphabetReduce_runFrom`: the simulator halts within `3 * w * t` steps when
  the original machine halts within `t` steps, with the corresponding output.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.alphabetReduce`: the same for computations, within
  `3 * w` times the time and `2 * w + 1` times the space.
* `Turing.MultiTapeTM.alphabetReduce_workTapes_ne`: with a two-valued block code, the work tapes
  of the simulator hold only the blank and `true`.
* `Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet`: a function computed by
  a machine with `k` work tapes over a finite alphabet `Γ`, with finitely many states, is computed
  by a machine with `k` work tapes over `Bool`, with finitely many states, whose work tapes hold
  only the blank and `true`, within `3 ⌈log₂ (|Γ| + 1)⌉` times the time and
  `2 ⌈log₂ (|Γ| + 1)⌉ + 1` times the space.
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

namespace MultiTapeTM.AlphabetReduction.BlockCode

variable {Γ : Type*} {w : ℕ}

/-- A block code is *two-valued* if its blocks use only the blank and `true`: no cell of a block
is `false`. -/
def TwoValued (b : BlockCode Γ w) : Prop :=
  ∀ a j, b.enc a j ≠ some false

variable [Fintype Γ]

/-- The block code of [Reischuk, proof of Theorem 1.4.10][Reischuk1999]: each cell of `Γ`, the
blank included, is a string of `w` bits, the blank cell being `w` zeros, and the bit `0` is
written as the blank. It needs `|Γ| + 1 ≤ 2 ^ w`. -/
noncomputable def blankZero (w : ℕ) (h : Fintype.card Γ + 1 ≤ 2 ^ w) : BlockCode Γ w :=
  let e₀ : Option Γ ↪ (Fin w → Bool) := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_option]; exact h))
  let e : Option Γ ↪ (Fin w → Bool) :=
    e₀.trans (Equiv.swap (e₀ none) fun _ => false).toEmbedding
  { enc := fun a j => if e a j then some true else none
    enc_none := by
      funext j
      simp [e]
    injective := by
      intro a a' h
      refine e.injective (funext fun j => ?_)
      have := congrFun h j
      by_cases h₁ : e a j <;> by_cases h₂ : e a' j <;> simp_all }

lemma blankZero_twoValued (w : ℕ) (h : Fintype.card Γ + 1 ≤ 2 ^ w) :
    (blankZero (Γ := Γ) w h).TwoValued := by
  intro a j
  simp only [blankZero]
  split_ifs <;> simp

end MultiTapeTM.AlphabetReduction.BlockCode

namespace MultiTapeTM

/-- A symbol that no action of `tm` writes never appears on a work tape of a run from the initial
configuration. -/
private lemma workTapes_runFrom_initCfg_ne {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {σ : Symbol}
    (hw : ∀ q a r i, ((tm.tr q a r).workTapes i).1 ≠ some (some σ)) (input : List Symbol)
    (t : ℕ) (i : Fin k) (z : ℤ) : (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ some σ := by
  induction t generalizing z with
  | zero => simp [runFrom, Cfg.init]
  | succ t ih =>
    rw [runFrom_succ]
    cases hs : (tm.runFrom (tm.initCfg input) t).state with
    | none => rw [step_of_halt hs]; exact ih z
    | some q =>
      rw [step_workTapes_of_state hs]
      split
      · exact ih z
      · rename_i s hsw
        by_cases hz : z = (tm.runFrom (tm.initCfg input) t).workTapePos i
        · subst hz
          rw [Function.update_self]
          rintro rfl
          exact hw _ _ _ i hsw
        · rw [Function.update_of_ne hz]
          exact ih z

open AlphabetReduction

variable {k w : ℕ} [NeZero w] {Γ Q : Type*} {tm : MultiTapeTM k Γ Q} {ι : Bool ↪ Γ}
  {b : BlockCode Γ w} {x : List Bool}

/-- With a two-valued block code, the simulator writes no `false`. -/
lemma alphabetReduce_tr_ne (hb : b.TwoValued) (q : State k w Γ Q) (inp : Option Bool)
    (work : Fin k → Option Bool) (i : Fin k) :
    (((tm.alphabetReduce ι b).tr q inp work).workTapes i).1 ≠ some (some false) := by
  have hc : ∀ wr j, writeCell b wr j ≠ some (some false) := by
    rintro (_ | a) j
    · simp [writeCell]
    · simpa [writeCell] using hb a j
  rw [alphabetReduce, tr_ofTr]
  cases q with
  | read q j buf =>
    simp only [transition]
    split
    · simp
    · exact hc _ _
  | write q j wr d => exact hc _ _
  | move q c d => simp [transition]

/-- **Two-valued storage.** With a two-valued block code, the work tapes of the simulator hold
only the blank and `true`. -/
theorem alphabetReduce_workTapes_ne (hb : b.TwoValued) (x : List Bool) (t : ℕ) (i : Fin k)
    (z : ℤ) :
    ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) t).workTapes i z ≠
      some false :=
  workTapes_runFrom_initCfg_ne (alphabetReduce_tr_ne hb) x t i z

/-- **Alphabet reduction, runs.** If `tm` has halted after `t` steps on `x.map ι`, the simulator
has halted after `3 * w * t` steps on `x`, with the output of `tm` mapped back by `ι`: an output
symbol of `tm` outside the image of `ι` is dropped. The simulator halts at the first step of the
round of the halting step of `tm`, and then stays halted. -/
theorem alphabetReduce_runFrom {t : ℕ} (hhalt : (tm.runFrom (tm.initCfg (x.map ι)) t).Halted) :
    ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).Halted ∧
      ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).output =
        (tm.runFrom (tm.initCfg (x.map ι)) t).output.filterMap (Function.partialInv ι) := by
  rcases sim_runFrom (Or.inl (represents_init (tm := tm) (b := b))) t with hR | ⟨-, hs', hout⟩
  · refine ⟨?_, hR.output⟩
    rw [Cfg.Halted, hR.state, hhalt]
    rfl
  · exact ⟨hs', hout⟩

/-! ### Width one

Width one is the boundary of the round. A continuing round has no write phase and moves in its
remaining two steps; a halting round stops at its first step. The machine `leftThenHalt` moves its
work head left, then halts emitting `true`. Under the identity block code of width one, the
simulator's work head crosses the origin to `-1` in the first round of `3` steps, and the simulator
halts at the next step, the first of the second round, with output `[true]`; like every decision
step, that step also moves the work head left, to `-2`. -/

/-- Moves its work head left, then halts emitting `true`. -/
private def leftThenHalt : MultiTapeTM 1 Bool Bool :=
  ofTr false fun q _ _ => if q then ⟨.zero, fun _ => (none, .zero), some true, none⟩
    else ⟨.zero, fun _ => (none, .neg), none, some true⟩

/-- The identity block code of width one. -/
private def idCode : BlockCode Bool 1 := ⟨fun a _ => a, rfl, fun _ _ h => congrFun h 0⟩

private example :
    let M := leftThenHalt.alphabetReduce (.refl Bool) idCode
    (M.runFrom (M.initCfg []) 3).state = some (.read true 0 emptyBuf) ∧
      (M.runFrom (M.initCfg []) 3).workTapePos 0 = -1 ∧
      (M.runFrom (M.initCfg []) 3).output = [] ∧
      (M.runFrom (M.initCfg []) 4).state = none ∧
      (M.runFrom (M.initCfg []) 4).workTapePos 0 = -2 ∧
      (M.runFrom (M.initCfg []) 4).output = [true] := by
  intro M
  have hι : Function.partialInv (Function.Embedding.refl Bool) true = some true :=
    Function.partialInv_left (Function.Embedding.refl Bool).injective true
  have h1 : M.runFrom (M.initCfg []) 1 =
      ⟨some (.move true 0 fun _ => .neg), 1, fun _ _ => none, fun _ => -1, []⟩ := by
    rw [runFrom_one, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, leftThenHalt, afterWrite, writeCell, Cfg.init]
  have h2 : M.runFrom (M.initCfg []) 2 =
      ⟨some (.move true 1 fun _ => .neg), 1, fun _ _ => none, fun _ => -1, []⟩ := by
    rw [runFrom_succ, h1, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, moveStep]
  have h3 : M.runFrom (M.initCfg []) 3 =
      ⟨some (.read true 0 emptyBuf), 1, fun _ _ => none, fun _ => -1, []⟩ := by
    rw [runFrom_succ, h2, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, moveStep]
  have h4 : M.runFrom (M.initCfg []) 4 =
      ⟨none, 1, fun _ _ => none, fun _ => -2, [true]⟩ := by
    rw [runFrom_succ, h3, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, leftThenHalt, writeCell, hι]
  rw [h3, h4]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  obtain ⟨hhalt, hout⟩ := ComputesInTimeAndSpace.runFrom_of_le h le_rfl
  obtain ⟨hhalt', hout'⟩ := alphabetReduce_runFrom (b := b) hhalt
  rw [hout, filterMap_partialInv_map] at hout'
  have hspace := h.2.2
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
work tapes over `Bool` and finitely many states within time `3 * ⌈log₂ (|Γ| + 1)⌉ * t` and space
`(2 * ⌈log₂ (|Γ| + 1)⌉ + 1) * s`, whose work tapes hold only the blank and `true`. The module
docstring compares the model with Reischuk's. -/
theorem exists_computesFunInTimeAndSpace_of_finite_alphabet {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {Γ Q : Type} [Fintype Γ] [Finite Q]
    (ι : Bool ↪ Γ) (tm : MultiTapeTM k Γ Q) {t s : α → ℕ}
    (h : ∀ a, tm.ComputesInTimeAndSpace ((encIn a).map ι) ((encOut (f a)).map ι) (t a) (s a)) :
    ∃ (State : Type) (_ : Finite State) (tm' : MultiTapeTM k Bool State),
      tm'.ComputesFunInTimeAndSpace encIn encOut f
        (fun a => 3 * Nat.clog 2 (Fintype.card Γ + 1) * t a)
        (fun a => (2 * Nat.clog 2 (Fintype.card Γ + 1) + 1) * s a) ∧
      ∀ x t' i z, (tm'.runFrom (tm'.initCfg x) t').workTapes i z ≠ some false := by
  have hpos : 0 < Nat.clog 2 (Fintype.card Γ + 1) := by
    refine Nat.clog_pos one_lt_two ?_
    have := Fintype.card_le_of_embedding ι
    simp only [Fintype.card_bool] at this
    omega
  have : NeZero (Nat.clog 2 (Fintype.card Γ + 1)) := ⟨hpos.ne'⟩
  have hb :=
    AlphabetReduction.BlockCode.blankZero_twoValued (Γ := Γ) _ (Nat.le_pow_clog one_lt_two _)
  exact ⟨_, inferInstance, tm.alphabetReduce ι (AlphabetReduction.BlockCode.blankZero _ _),
    fun a => (h a).alphabetReduce, alphabetReduce_workTapes_ne hb⟩

/-- **Alphabet reduction**, as computability: the machine of
`Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet`, without its number of
work tapes. -/
theorem ComputableInTimeAndSpace.of_finite_alphabet {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {Γ Q : Type} [Fintype Γ] [Finite Q]
    (ι : Bool ↪ Γ) (tm : MultiTapeTM k Γ Q) {t s : α → ℕ}
    (h : ∀ a, tm.ComputesInTimeAndSpace ((encIn a).map ι) ((encOut (f a)).map ι) (t a) (s a)) :
    ComputableInTimeAndSpace f encIn encOut (fun a => 3 * Nat.clog 2 (Fintype.card Γ + 1) * t a)
      fun a => (2 * Nat.clog 2 (Fintype.card Γ + 1) + 1) * s a :=
  let ⟨State, hState, tm', h', _⟩ := exists_computesFunInTimeAndSpace_of_finite_alphabet ι tm h
  ⟨k, State, hState, tm', h'⟩

end MultiTapeTM

end Turing
