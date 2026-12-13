/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.LoopPrefix

/-!
# Fixed native word-RAM van Emde Boas code

The same thirty-two-register structured program dispatches insertion, membership, strict
successor, single-recursion deletion, strict predecessor, and cached minimum lookup. It uses only
standard unsigned integer operations, comparisons, loads and stores. The split size and child span
are read from the represented memory; no code is generated from the depth, key or word width.

The minimum is stored outside recursive clusters, following
[Demaine's exposition][Demaine2015VanEmdeBoas] and [CLRS2009], Section 20.3. The lecture notes
credit Michael Bender. The five-word contiguous records and explicit return stack (four-word frames
for successor/predecessor, one-word parent frames for deletion) are engineering choices,
distinguished from the original stratified representation of
[van Emde Boas, Kaas and Zijlstra][VanEmdeBoasKaasZijlstra1977].

These definitions alone establish no operation's correctness, execution bound, initialization
or space use. Each certified operation must supply actual execution and representation proofs.
In particular, a fitting query word may exceed the tree universe; membership, deletion, successor,
and predecessor check the cached bounds before computing a descendant address.

## Main definitions

* `StackRun` tracks a descent and its pending returns. `QueryRun` adds the four-word-frame
  memory guarantee for read-only queries.

* `tag`, `arg`, `out`, `found`, `root`, `stackBase`, `depth`, `tableBase`, `zero`, `one`, `two`,
  `three`, `four`, `five`, `p`, `x`, `q`, `t`, `high`, `low`, `child`, `addr`, `present`, `mn`,
  `mx`, `tmp`, `sp`, `runFlag`, `kind`, `payload`, `frameQ`, `frameT`: the thirty-two named
  registers of the van Emde Boas machine program.
* `StackEntry`: shared constant, stack, and traversal register invariant for stack-backed descents.
* `setup`, `coordinates`, `finishMin`, `finishMax`, `finishNone`, `pushFrame`, `descendCluster`,
  `descendSummary`, `popFrame`: register setup, coordinate splitting, termination, and return-stack
  frame subroutines.
* `program`: one fixed six-operation dispatch over native instructions.
* `memberBody`, `memberLoop`: membership descent with a cached-maximum rejection.
* `insertTail`, `insertBody`, `insertLoop`: native insertion descent.
* `successorDescentBody`, `successorDescent`, `successorUnwindBody`, `successorUnwind`,
  `successorPhase`: native strict-successor descent and return-stack unwinding.
* `eraseTail`, `eraseDescentBody`, `eraseDescent`, `eraseUnwindBody`, `eraseUnwind`, `erasePhase`:
  native single-recursion deletion descent and cached-maximum unwinding.
* `predecessorDescentBody`, `predecessorDescent`, `predecessorUnwindBody`, `predecessorUnwind`,
  `predecessorPhase`: native strict-predecessor descent and return-stack unwinding.
* `minimumPhase`: `O(1)` cached-minimum lookup from the root header.

## Main results

* `program_size`: exact instruction count of the fixed dispatch before halt.
* `program_not_readsWidth`: no instruction reads the selected word width.
* `StackRun.step` and `StackRun.finish` pair a descent with the matching prefix of the return loop.
  `StackRun.execWithin` runs both loops from the root.
* `stack4_push_step`, `stack4_finish`: shared four-word-frame push and base-case loop lemmas
  for `successorPhase` and `predecessorPhase`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 20.3][CLRS2009]
* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
* [P. van Emde Boas, R. Kaas and E. Zijlstra, *Design and implementation of an efficient
  priority queue*][VanEmdeBoasKaasZijlstra1977]
-/

@[expose] public section

namespace Cslib.DataStructure.VanEmdeBoas.WordRAM

open Cslib.WordRAM

/-- Caller-supplied operation tag: insertion = 0, membership = 1, successor = 2, deletion = 3,
predecessor = 4, minimum = 5. -/
abbrev tag : Fin 32 := 0
/-- Caller-supplied key or query word. -/
abbrev arg : Fin 32 := 1
/-- Returned key or Boolean membership word. -/
abbrev out : Fin 32 := 2
/-- Canonical Boolean/presence flag (`0` or `1`) returned by `member`, `minimum`, `successor`,
and `predecessor`. -/
abbrev found : Fin 32 := 3
/-- Persistent base address of the represented tree. -/
abbrev root : Fin 32 := 4
/-- Persistent base address of the reserved return stack. -/
abbrev stackBase : Fin 32 := 5
/-- Reserved register for initialization depth; the dispatch program does not read it. -/
abbrev depth : Fin 32 := 6
/-- Reserved register for initialization metadata; the dispatch program does not read it. -/
abbrev tableBase : Fin 32 := 7
/-- Register holding zero after setup. -/
abbrev zero : Fin 32 := 8
/-- Register holding one after setup. -/
abbrev one : Fin 32 := 9
/-- Register holding two after setup. -/
abbrev two : Fin 32 := 10
/-- Register holding three after setup. -/
abbrev three : Fin 32 := 11
/-- Register holding four after setup. -/
abbrev four : Fin 32 := 12
/-- Register holding the five-word header size after setup. -/
abbrev five : Fin 32 := 13
/-- Current subtree address. -/
abbrev p : Fin 32 := 14
/-- Current local query or inserted key. -/
abbrev x : Fin 32 := 15
/-- Current node's stored split size. -/
abbrev q : Fin 32 := 16
/-- Current node's stored child span. -/
abbrev t : Fin 32 := 17
/-- High part of the current key. -/
abbrev high : Fin 32 := 18
/-- Low part of the current key. -/
abbrev low : Fin 32 := 19
/-- Computed child address. -/
abbrev child : Fin 32 := 20
/-- Scratch address for indexed memory operations. -/
abbrev addr : Fin 32 := 21
/-- Cached presence flag read from the current record. -/
abbrev present : Fin 32 := 22
/-- Cached minimum read from a record. -/
abbrev mn : Fin 32 := 23
/-- Cached maximum read from a record. -/
abbrev mx : Fin 32 := 24
/-- Scratch arithmetic register. -/
abbrev tmp : Fin 32 := 25
/-- Return-stack cursor. -/
abbrev sp : Fin 32 := 26
/-- Whether the descent loop continues. -/
abbrev runFlag : Fin 32 := 27
/-- Return-frame tag: cluster = 0, summary = 1. -/
abbrev kind : Fin 32 := 28
/-- Return-frame payload: cluster offset or parent address. -/
abbrev payload : Fin 32 := 29
/-- Split size loaded from a return frame. -/
abbrev frameQ : Fin 32 := 30
/-- Child span loaded from a return frame. -/
abbrev frameT : Fin 32 := 31

/-- The constant, stack, and traversal registers at entry to a stack-backed descent loop
(`successorDescent`, `predecessorDescent`, `eraseDescent`). -/
structure StackEntry (stackBase₀ sp₀ base key : ℕ) (s : Data 32) : Prop where
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  two_eq : s.regs two = 2
  three_eq : s.regs three = 3
  four_eq : s.regs four = 4
  five_eq : s.regs five = 5
  stackBase_eq : s.regs stackBase = stackBase₀
  sp_eq : s.regs sp = sp₀
  p_eq : s.regs p = base
  x_eq : s.regs x = key
  runFlag_eq : s.regs runFlag = 1

/-- Initialize constants, traversal, result and stack registers in twelve instructions. -/
def setup : Code .standard 32 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; four ← #4; five ← #5;
  p ← root; x ← arg; out ← zero; found ← zero; sp ← stackBase; runFlag ← one ]

/-- Split the key and compute its cluster address using six arithmetic instructions. -/
def coordinates : Code .standard 32 := ram[
  high ← x / q; low ← x % q; tmp ← high + one; tmp ← tmp * t;
  child ← p + five; child ← child + tmp ]

/-- Return the cached minimum and stop descent. -/
def finishMin : Code .standard 32 := ram[
  out ← mn; found ← one; runFlag ← zero ]

/-- Return the cached maximum and stop descent. -/
def finishMax : Code .standard 32 := ram[
  out ← mx; found ← one; runFlag ← zero ]

/-- Return absence and stop descent. -/
def finishNone : Code .standard 32 := ram[
  out ← zero; found ← zero; runFlag ← zero ]

/-- Continuation of `insertBody` after updating the local header's extrema and setting `x` to the
displaced key: stop at depth zero, install into an empty destination cluster, or descend. -/
def insertTail : Code .standard 32 := ram[
  ⟪readAt addr q p three⟫;
  if q = zero then [ runFlag ← zero ] else [
    ⟪readAt addr t p four⟫; ⟪coordinates⟫; present ← *child;
    if present = zero then [
      *child ← one; ⟪writeAt addr child one low⟫; ⟪writeAt addr child two low⟫;
      p ← p + five; x ← high
    ] else [ p ← child; x ← low ]
  ] ]

/-- One native insertion iteration. Empty records and empty destination clusters install their
first key directly in the three-word bounds area. -/
def insertBody : Code .standard 32 := ram[
  present ← *p;
  if present = zero then [
    *p ← one; ⟪writeAt addr p one x⟫; ⟪writeAt addr p two x⟫; runFlag ← zero
  ] else [
    ⟪readAt addr mn p one⟫;
    if x = mn then [ runFlag ← zero ] else [
      if x < mn then [ ⟪writeAt addr p one x⟫; x ← mn ] else [ x ← x ];
      ⟪readAt addr mx p two⟫;
      if mx < x then [ ⟪writeAt addr p two x⟫ ] else [ mx ← mx ];
      ⟪insertTail⟫
    ]
  ] ]

/-- Native insertion descent. -/
def insertLoop : Code .standard 32 := ram[
  while zero < runFlag do [ ⟪insertBody⟫ ] ]

/-- One native membership iteration. The maximum check rejects large queries before descent.
Matching sets both `out` and `found` to `1` so both flat halt output and the canonical
`(found, out)` output bank agree directly. -/
def memberBody : Code .standard 32 := ram[
  present ← *p;
  if present = zero then [ runFlag ← zero ] else [
    ⟪readAt addr mn p one⟫;
    if x = mn then [ out ← one; found ← one; runFlag ← zero ] else [
      ⟪readAt addr mx p two⟫;
      if x = mx then [ out ← one; found ← one; runFlag ← zero ] else [
        if x < mx then [
          ⟪readAt addr q p three⟫;
          if q = zero then [ runFlag ← zero ] else [
            ⟪readAt addr t p four⟫; ⟪coordinates⟫; p ← child; x ← low
          ]
        ] else [ runFlag ← zero ]
      ]
    ]
  ] ]

/-- Native membership descent, with one depth decrease for each continuing iteration. -/
def memberLoop : Code .standard 32 := ram[
  while zero < runFlag do [ ⟪memberBody⟫ ] ]

/-- Push four words: continuation kind, payload, split and child span. -/
def pushFrame : Code .standard 32 := ram[
  *sp ← kind; sp ← sp + one; *sp ← payload; sp ← sp + one;
  *sp ← q; sp ← sp + one; *sp ← t; sp ← sp + one ]

/-- Save a cluster-return continuation and descend into the selected cluster. -/
def descendCluster : Code .standard 32 := ram[
  kind ← zero; payload ← high * q; ⟪pushFrame⟫; p ← child; x ← low ]

/-- Save a summary-return continuation and descend into the summary. -/
def descendSummary : Code .standard 32 := ram[
  kind ← one; payload ← p; ⟪pushFrame⟫; p ← p + five; x ← high ]

/-- One native successor-descent iteration. The cached maximum chooses between early termination,
cluster descent and summary descent. -/
def successorDescentBody : Code .standard 32 := ram[
  present ← *p;
  if present = zero then [ ⟪finishNone⟫ ] else [
    ⟪readAt addr mn p one⟫;
    if x < mn then [ ⟪finishMin⟫ ] else [
      ⟪readAt addr mx p two⟫;
      if x < mx then [
        ⟪readAt addr q p three⟫;
        if q = zero then [ ⟪finishMax⟫ ] else [
          ⟪readAt addr t p four⟫; ⟪coordinates⟫; present ← *child;
          if present = zero then [ ⟪descendSummary⟫ ] else [
            ⟪readAt addr mx child two⟫;
            if low < mx then [ ⟪descendCluster⟫ ] else [ ⟪descendSummary⟫ ]
          ]
        ]
      ] else [ ⟪finishNone⟫ ]
    ]
  ] ]

/-- Native successor descent. -/
def successorDescent : Code .standard 32 := ram[
  while zero < runFlag do [ ⟪successorDescentBody⟫ ] ]

/-- Pop the four-word return frame. -/
def popFrame : Code .standard 32 := ram[
  sp ← sp - one; frameT ← *sp; sp ← sp - one; frameQ ← *sp;
  sp ← sp - one; payload ← *sp; sp ← sp - one; kind ← *sp ]

/-- One native successor-unwind iteration. -/
def successorUnwindBody : Code .standard 32 := ram[
  ⟪popFrame⟫;
  if kind = zero then [ out ← payload + out ] else [
    high ← out; tmp ← high + one; tmp ← tmp * frameT;
    child ← payload + five; child ← child + tmp;
    ⟪readAt addr low child one⟫; out ← high * frameQ; out ← out + low
  ] ]

/-- Reconstruct the answer through cluster and summary return frames. -/
def successorUnwind : Code .standard 32 := ram[
  while stackBase < sp do [ ⟪successorUnwindBody⟫ ] ]

/-- Two-phase native strict-successor routine: descend with saved return frames, then unwind. -/
def successorPhase : Code .standard 32 := ram[
  ⟪successorDescent⟫; ⟪successorUnwind⟫ ]

/-- Continuation of `eraseDescentBody` after locating the target `(high, low, child)` and
promoting `newMin` into `mem[p + 1]` when deleting the local minimum. -/
def eraseTail : Code .standard 32 := ram[
  present ← *child;
  if present = zero then [ runFlag ← zero ] else [
    ⟪readAt addr mn child one⟫;
    ⟪readAt addr mx child two⟫;
    if mn = mx then [
      if low = mn then [
        *child ← zero;
        *sp ← p; sp ← sp + one;
        p ← p + five; x ← high
      ] else [ runFlag ← zero ]
    ] else [
      *sp ← p; sp ← sp + one;
      p ← child; x ← low
    ]
  ] ]

/-- One native deletion-descent iteration. Singleton nodes clear their presence bit in `O(1)`;
internal nodes push `p` and recurse at most once, either on the summary (after clearing a
singleton target cluster in `O(1)`) or on a non-singleton target cluster. -/
def eraseDescentBody : Code .standard 32 := ram[
  present ← *p;
  if present = zero then [ runFlag ← zero ] else [
    ⟪readAt addr mn p one⟫;
    if x < mn then [ runFlag ← zero ] else [
      ⟪readAt addr mx p two⟫;
      if mx < x then [ runFlag ← zero ] else [
        if mn = mx then [ *p ← zero; runFlag ← zero ] else [
          ⟪readAt addr q p three⟫;
          if q = zero then [
            if x = mn then [ ⟪writeAt addr p one mx⟫ ] else [ ⟪writeAt addr p two mn⟫ ];
            runFlag ← zero
          ] else [
            ⟪readAt addr t p four⟫;
            if x = mn then [
              addr ← p + five; ⟪readAt addr high addr one⟫;
              tmp ← high + one; tmp ← tmp * t; child ← p + five; child ← child + tmp;
              ⟪readAt addr low child one⟫;
              mn ← high * q; mn ← mn + low;
              ⟪writeAt addr p one mn⟫
            ] else [ ⟪coordinates⟫ ];
            ⟪eraseTail⟫
          ]
        ]
      ]
    ]
  ] ]

/-- Native single-recursion deletion descent. -/
def eraseDescent : Code .standard 32 := ram[
  while zero < runFlag do [ ⟪eraseDescentBody⟫ ] ]

/-- One native deletion-unwind iteration: pop parent node `p` and recompute its cached maximum
at `mem[p + 2]` from `summary.maximum` and the maximal cluster's cached maximum (or `mem[p + 1]`
when `summary` is empty). -/
def eraseUnwindBody : Code .standard 32 := ram[
  sp ← sp - one; p ← *sp;
  addr ← p + five; present ← *addr;
  if present = zero then [
    ⟪readAt addr mx p one⟫; ⟪writeAt addr p two mx⟫
  ] else [
    ⟪readAt addr high addr two⟫;
    ⟪readAt addr q p three⟫;
    ⟪readAt addr t p four⟫;
    tmp ← high + one; tmp ← tmp * t;
    child ← p + five; child ← child + tmp;
    ⟪readAt addr low child two⟫;
    mx ← high * q; mx ← mx + low;
    ⟪writeAt addr p two mx⟫
  ] ]

/-- Recompute cached maxima along the single deletion path. -/
def eraseUnwind : Code .standard 32 := ram[
  while stackBase < sp do [ ⟪eraseUnwindBody⟫ ] ]

/-- Two-phase native single-recursion deletion routine: descend and update, then unwind maxima. -/
def erasePhase : Code .standard 32 := ram[
  ⟪eraseDescent⟫; ⟪eraseUnwind⟫ ]

/-- One native predecessor-descent iteration. The cached maximum and minimum choose between early
termination, cluster descent and summary descent. -/
def predecessorDescentBody : Code .standard 32 := ram[
  present ← *p;
  if present = zero then [ ⟪finishNone⟫ ] else [
    ⟪readAt addr mx p two⟫;
    if mx < x then [ ⟪finishMax⟫ ] else [
      ⟪readAt addr mn p one⟫;
      if mn < x then [
        ⟪readAt addr q p three⟫;
        if q = zero then [ ⟪finishMin⟫ ] else [
          ⟪readAt addr t p four⟫; ⟪coordinates⟫; present ← *child;
          if present = zero then [ ⟪descendSummary⟫ ] else [
            ⟪readAt addr mn child one⟫;
            if mn < low then [ ⟪descendCluster⟫ ] else [ ⟪descendSummary⟫ ]
          ]
        ]
      ] else [ ⟪finishNone⟫ ]
    ]
  ] ]

/-- Native predecessor descent. -/
def predecessorDescent : Code .standard 32 := ram[
  while zero < runFlag do [ ⟪predecessorDescentBody⟫ ] ]

/-- One native predecessor-unwind iteration. When a summary call returns absence (`found = 0`),
the excluded parent minimum at `payload + 1` is returned instead. -/
def predecessorUnwindBody : Code .standard 32 := ram[
  ⟪popFrame⟫;
  if kind = zero then [ out ← payload + out ] else [
    if found = zero then [ ⟪readAt addr out payload one⟫; found ← one ] else [
      high ← out; tmp ← high + one; tmp ← tmp * frameT;
      child ← payload + five; child ← child + tmp;
      ⟪readAt addr low child two⟫; out ← high * frameQ; out ← out + low
    ]
  ] ]

/-- Reconstruct the predecessor answer through cluster and summary return frames. -/
def predecessorUnwind : Code .standard 32 := ram[
  while stackBase < sp do [ ⟪predecessorUnwindBody⟫ ] ]

/-- Two-phase native strict-predecessor routine: descend with saved return frames, then unwind. -/
def predecessorPhase : Code .standard 32 := ram[
  ⟪predecessorDescent⟫; ⟪predecessorUnwind⟫ ]

/-- Native cached-minimum lookup in `O(1)` instructions from the root header. -/
def minimumPhase : Code .standard 32 := ram[
  present ← *p;
  if present = zero then [ out ← zero; found ← zero ] else [
    ⟪readAt addr out p one⟫; found ← one
  ] ]

/-- One fixed six-operation dispatch program, independent of the universe, query, state and word
width (`0` = insert, `1` = member, `2` = successor, `3` = erase, `4` = predecessor,
`5` = minimum). -/
def program : Code .standard 32 := ram[
  ⟪setup⟫;
  if tag = zero then [ ⟪insertLoop⟫ ] else [
    if tag = one then [ ⟪memberLoop⟫ ] else [
      if tag = two then [ ⟪successorPhase⟫ ] else [
        if tag = three then [ ⟪erasePhase⟫ ] else [
          if tag = four then [ ⟪predecessorPhase⟫ ] else [ ⟪minimumPhase⟫ ]
        ]
      ]
    ]
  ] ]

/-- The fixed six-operation dispatch has 443 instructions before the final compiled halt. -/
theorem program_size : program.size = 443 := by decide

/-- The dispatch never reads the selected word width. -/
theorem program_not_readsWidth : ¬program.ReadsWidth := by decide

/-- At height `d`, budget a descent body costing `D` at each of `d + 1` levels and a return
body costing `U` at each of `d` levels, plus the native loop costs. The postcondition relates
the bottom state to the state after these returns, before any outer caller resumes. -/
def StackRun (w : ℕ) (down up : Code .standard 32) (D U d : ℕ) (s : Data 32)
    (post : Data 32 → Data 32 → Prop) : Prop :=
  ∃ bottom ret, ExecWithin w (.loop (.lt zero runFlag) down) s bottom ((D + 2) * (d + 1) + 2) ∧
    post bottom ret ∧ LoopPrefix w (.lt stackBase sp) up bottom ret ((U + 2) * d)

namespace StackRun

variable {w D U d : ℕ} {down up : Code .standard 32} {s next : Data 32}
  {post childPost : Data 32 → Data 32 → Prop}

/-- Returning directly completes descent with the same bottom and return state. -/
theorem finish (go : (Cond.lt zero runFlag).Holds s)
    (step : ExecWithin w down s next D) (stop : ¬(Cond.lt zero runFlag).Holds next)
    (result : post next next) : StackRun w down up D U d s post :=
  ⟨next, next, (step.loop_once go stop).mono (by rw [Nat.mul_succ]; lia), result, .refl _⟩

/-- Push a frame, follow the child's traversal and pop the frame before the caller resumes.
The caller supplies its own frame layout and the effect of one return on the child result. -/
theorem step (go : (Cond.lt zero runFlag).Holds s) (push : ExecWithin w down s next D)
    (child : StackRun w down up D U d next childPost)
    (pop : ∀ bottom ret, childPost bottom ret → (Cond.lt stackBase sp).Holds ret ∧
      ∃ parent, ExecWithin w up ret parent U ∧ post bottom parent) :
    StackRun w down up D U (d + 1) s post := by
  obtain ⟨bottom, ret, descend, result, unwind⟩ := child
  obtain ⟨more, parent, returnStep, result'⟩ := pop bottom ret result
  refine ⟨bottom, parent, (push.loop_iter go descend).mono (by rw [Nat.mul_succ]; lia), result', ?_⟩
  exact (unwind.trans (.single more returnStep)).mono (by rw [Nat.mul_succ])

/-- At the root there are no further frames. Run descent and all pending returns, including
the exit tests of both loops. -/
theorem execWithin (run : StackRun w down up D U d s post)
    (empty : ∀ bottom ret, post bottom ret → ¬(Cond.lt stackBase sp).Holds ret) :
    ∃ bottom ret, ExecWithin w (.seq (.loop (.lt zero runFlag) down) (.loop (.lt stackBase sp) up))
      s ret ((D + 2) * (d + 1) + (U + 2) * d + 4) ∧ post bottom ret := by
  obtain ⟨bottom, ret, descend, result, unwind⟩ := run
  have back := unwind.finish (empty bottom ret result)
  exact ⟨bottom, ret, (descend.seq back).mono (by lia), result⟩

end StackRun

/-- A query descends through four-word frames. Memory outside the reserved stack interval is
preserved on descent. The query specifies its returned registers and heap relative to the
bottom state's memory. -/
abbrev QueryRun (w : ℕ) (down up : Code .standard 32) (D U d sp₀ : ℕ) (s : Data 32)
    (result : (ℕ → ℕ) → Data 32 → Prop) : Prop :=
  StackRun w down up D U d s fun bottom ret =>
    (∀ a, a < sp₀ ∨ sp₀ + 4 * d ≤ a → bottom.mem a = s.mem a) ∧ result bottom.mem ret

/-- A query pushes its four-word record and descends. The child preserves the record and the
memory below it for use by the caller's return code. -/
theorem stack4_push_step
    {d w stackBase₀ sp₀ base query P X k pay qv tv bodyCost unwindCost : ℕ}
    {descentBody unwindBody : Code .standard 32}
    {Uchild U : (ℕ → ℕ) → Data 32 → Prop} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base query s)
    (hsp_le : stackBase₀ ≤ sp₀) (hfit : Fits w (sp₀ + 4 * (d + 1)))
    (hstep : ∃ next, ExecWithin w descentBody s next bodyCost ∧
      StackEntry stackBase₀ (sp₀ + 4) P X next ∧
      (next.mem sp₀ = k ∧ next.mem (sp₀ + 1) = pay ∧
        next.mem (sp₀ + 2) = qv ∧ next.mem (sp₀ + 3) = tv) ∧
      (∀ a, a < sp₀ ∨ sp₀ + 4 ≤ a → next.mem a = s.mem a))
    (hrec : ∀ {next : Data 32},
      StackEntry stackBase₀ (sp₀ + 4) P X next →
      (∀ a, a < sp₀ ∨ sp₀ + 4 ≤ a → next.mem a = s.mem a) →
      Fits w (sp₀ + 4 + 4 * d) →
      QueryRun w descentBody unwindBody bodyCost unwindCost d (sp₀ + 4) next Uchild)
    (htop : ∀ {mem ret}, Uchild mem ret → ret.regs stackBase = stackBase₀ ∧ ret.regs sp = sp₀ + 4)
    (hclose : ∀ s₁ s₂ : Data 32, Uchild s₁.mem s₂ →
      s₁.mem sp₀ = k → s₁.mem (sp₀ + 1) = pay → s₁.mem (sp₀ + 2) = qv →
      s₁.mem (sp₀ + 3) = tv → (∀ a < sp₀, s₁.mem a = s.mem a) →
      ∃ s₃, ExecWithin w unwindBody s₂ s₃ unwindCost ∧ U s₁.mem s₃) :
    QueryRun w descentBody unwindBody bodyCost unwindCost (d + 1) sp₀ s U := by
  obtain ⟨next, he, hentry, ⟨hw0, hw1, hw2, hw3⟩, haway⟩ := hstep
  have fit := hfit.of_le (show sp₀ + 4 + 4 * d ≤ _ by lia)
  apply StackRun.step (by simp [Cond.holds_lt, hs.zero_eq, hs.runFlag_eq]) he
    (hrec hentry haway fit)
  rintro bottom ret ⟨frame, result⟩
  obtain ⟨hbase, hsp⟩ := htop result
  have saved (a : ℕ) (ha : a < sp₀ + 4) := frame a (Or.inl ha)
  have low (a : ℕ) (ha : a < sp₀) := (saved a (by lia)).trans (haway a (Or.inl ha))
  obtain ⟨parent, pop, hparent⟩ := hclose bottom ret result
    ((saved _ (by lia)).trans hw0) ((saved _ (by lia)).trans hw1)
    ((saved _ (by lia)).trans hw2) ((saved _ (by lia)).trans hw3) low
  refine ⟨by simp only [Cond.holds_lt, hbase, hsp]; lia, parent, pop, ⟨?_, hparent⟩⟩
  rintro a (ha | ha)
  · exact low a ha
  · exact (frame a (Or.inr (by lia))).trans (haway a (Or.inr (by lia)))

/-- A read-only query that clears the descent flag without pushing a frame has no pending
return and preserves all memory. -/
theorem stack4_finish {d w stackBase₀ sp₀ base query bodyCost unwindCost : ℕ}
    {descentBody unwindBody : Code .standard 32}
    {U : (ℕ → ℕ) → Data 32 → Prop} {s : Data 32}
    (hs : StackEntry stackBase₀ sp₀ base query s)
    (hstep : ∃ s₁, ExecWithin w descentBody s s₁ bodyCost ∧
      s₁.regs zero = 0 ∧ s₁.regs runFlag = 0 ∧ s₁.mem = s.mem ∧ U s.mem s₁) :
    QueryRun w descentBody unwindBody bodyCost unwindCost d sp₀ s U := by
  obtain ⟨ret, step, hz, hk, mem, result⟩ := hstep
  exact StackRun.finish (by simp [Cond.holds_lt, hs.zero_eq, hs.runFlag_eq]) step
    (by simp [Cond.holds_lt, hz, hk]) ⟨fun a _ => congrFun mem a, mem ▸ result⟩

end Cslib.DataStructure.VanEmdeBoas.WordRAM
