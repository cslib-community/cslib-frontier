/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.DataStructure.Rope.WordRAM.Encoding
import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.WordStack
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Bulk construction of ropes on the word RAM

`ofListCode` stores `Rope.ofList B xs` in memory, as described in `Rope.WordRAM.Encoding`, for an
input block of `n` words and `0 < B`. It splits the input into `k = ⌈n / B⌉` chunks and builds the
tree that `List.balancedFold` builds, without recursion. A stack of tasks holds the chunk ranges
still to build and the points where two finished subtrees are joined, and a second stack holds the
addresses of the finished subtrees. A range of one chunk becomes a leaf, whose elements
`Cslib.WordRAM.ArrayCopy` copies from the input. A longer range is replaced by its two halves and
a join. A join pops two subtrees and writes a node with the cached length and height that
`Rope.mkNode` computes.

Each leaf costs `31` instructions plus `7` per element, each split `31` and each join `51`. On a
non-empty input this gives `7 * n + 113 * k - 58` in all, and the empty input takes `17`. The
records take `n + 7 * k - 5` words: two header words per leaf with its chunk, and five per node.
A task for a range of `m` chunks needs at most `2 * ⌈log₂ m⌉ + 1` stack entries, itself included,
because each half of a split has at most `⌈m / 2⌉` chunks. Both stacks therefore stay within
`2 * ⌈log₂ k⌉ + 1` entries. Writing the input into memory and loading the six address registers
are not charged.

## Main definitions

* `Rope.WordRAM.ofListCode`: bulk construction over `Basis.standard` with twenty-nine registers.
  The input address is in `rIn`, its length in `rN`, the chunk bound in `rB`, the first free
  address in `rF`, and the bases of the two stacks in `rTasks` and `rVals`. On exit the root
  address is in `rRoot` and the first address after the records in `rF`.

## Main results

* `Rope.WordRAM.ofListCode_spec`: the records of `Rope.ofList B xs` are allocated from `rF` within
  `7 * n + 113 * k + 17` instructions, and memory outside the records and the two stacks is
  unchanged.
* `Rope.WordRAM.ofListCode_linear_spec`: at most `120 * n + 17` instructions.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM
open Cslib.WordRAM.WordStack (wordSpec)

/-! ### The abstract construction -/

/-- The balanced fold of chunks `[lo, hi)` of `cs`. -/
private def seg (cs : List (List ℕ)) (lo hi : ℕ) : Rope ℕ :=
  ((cs.drop lo).take (hi - lo)).balancedFold mkNode .empty leaf

private theorem seg_single {cs : List (List ℕ)} {lo : ℕ} (h : lo < cs.length) :
    seg cs lo (lo + 1) = leaf cs[lo] := by
  simp [seg, List.take_one, List.head?_drop, List.getElem?_eq_getElem h]

private theorem seg_split {cs : List (List ℕ)} {lo hi : ℕ} (h : lo + 2 ≤ hi)
    (hk : hi ≤ cs.length) :
    seg cs lo hi = mkNode (seg cs lo (lo + (hi - lo) / 2)) (seg cs (lo + (hi - lo) / 2) hi) := by
  have hlen : ((cs.drop lo).take (hi - lo)).length = hi - lo := by simp; omega
  rw [seg, List.balancedFold_of_two_le (by omega), hlen, seg, seg, List.take_take,
    List.drop_take, List.drop_drop]
  congr 3 <;> omega

/-- A pending task: build the subtree of chunks `[lo, hi)`, or combine the top two subtrees. -/
private inductive Task where
  | build (lo hi : ℕ)
  | combine

/-- The effect of a task on a stack of subtrees, top first. -/
private def Task.eval (cs : List (List ℕ)) : Task → List (Rope ℕ) → List (Rope ℕ)
  | .build lo hi, vs => seg cs lo hi :: vs
  | .combine, r :: l :: vs => mkNode l r :: vs
  | .combine, vs => vs

/-- The stack of subtrees after running the tasks `ts`, top first. -/
private def run (cs : List (List ℕ)) (ts : List Task) (vs : List (Rope ℕ)) : List (Rope ℕ) :=
  ts.foldl (fun vs t => t.eval cs vs) vs

/-- The tasks `ts` run on a stack of `d` subtrees without underflow and leave one. -/
private def Settles : List Task → ℕ → Prop
  | [], d => d = 1
  | .build _ _ :: ts, d => Settles ts (d + 1)
  | .combine :: ts, d => 2 ≤ d ∧ Settles ts (d - 1)

private theorem Settles.le : ∀ {ts : List Task} {d : ℕ}, Settles ts d → d ≤ ts.length + 1
  | [], _, h => by simp [Settles] at h; omega
  | .build _ _ :: ts, _, h => by have := Settles.le (ts := ts) h; simp; omega
  | .combine :: ts, _, h => by have := Settles.le (ts := ts) h.2; simp; omega

/-- The task-stack entries that a task needs, itself included. -/
private def weight : Task → ℕ
  | .build lo hi => 2 * Nat.clog 2 (hi - lo) + 1
  | .combine => 1

/-- Every task fits in `cap` entries together with the tasks below it. -/
private def Room (cap : ℕ) : List Task → Prop
  | [] => True
  | t :: ts => weight t + ts.length ≤ cap ∧ Room cap ts

/-- The words that the records of chunks `[lo, hi)` occupy. -/
private def segWords (cs : List (List ℕ)) (lo hi : ℕ) : ℕ :=
  (((cs.drop lo).take (hi - lo)).map (·.length + 2)).sum + 5 * (hi - lo - 1)

/-- The words that the tasks still have to allocate. -/
private def words (cs : List (List ℕ)) : List Task → ℕ
  | [] => 0
  | .build lo hi :: ts => segWords cs lo hi + words cs ts
  | .combine :: ts => 5 + words cs ts

/-- The instructions that the construction loop spends on the tasks. -/
private def time (cs : List (List ℕ)) : List Task → ℕ
  | [] => 0
  | .build lo hi :: ts => 7 * segWords cs lo hi + 64 * (hi - lo - 1) + 17 + time cs ts
  | .combine :: ts => 51 + time cs ts

private theorem run_split {cs : List (List ℕ)} {lo hi : ℕ} (h : lo + 2 ≤ hi)
    (hk : hi ≤ cs.length) (ts : List Task) (vs : List (Rope ℕ)) :
    run cs (.build lo (lo + (hi - lo) / 2) :: .build (lo + (hi - lo) / 2) hi :: .combine :: ts) vs
      = run cs (.build lo hi :: ts) vs := by
  simp [run, Task.eval, seg_split h hk]

private theorem segWords_split {cs : List (List ℕ)} {lo hi : ℕ} (h : lo + 2 ≤ hi) :
    segWords cs lo (lo + (hi - lo) / 2) + segWords cs (lo + (hi - lo) / 2) hi + 5 =
      segWords cs lo hi := by
  have e : (cs.drop lo).take (hi - lo) = (cs.drop lo).take ((hi - lo) / 2) ++
      (cs.drop (lo + (hi - lo) / 2)).take (hi - (lo + (hi - lo) / 2)) := by
    rw [← List.take_append_drop ((hi - lo) / 2) ((cs.drop lo).take (hi - lo)), List.take_take,
      List.drop_take, List.drop_drop]
    congr 2 <;> omega
  simp only [segWords, e, List.map_append, List.sum_append]
  rw [show lo + (hi - lo) / 2 - lo = (hi - lo) / 2 by omega]
  omega

private theorem length_toChunks_le {B : ℕ} (hB : 0 < B) (xs : List ℕ) :
    (xs.toChunks B).length ≤ xs.length := by
  have := List.length_le_sum_of_one_le ((xs.toChunks B).map List.length) (by
    simp only [List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    exact (List.length_pos_and_le_of_mem_toChunks hB hc).1)
  simpa [← List.length_flatten] using this

private theorem room_split {cap lo hi : ℕ} {ts : List Task} (h : lo + 2 ≤ hi)
    (hr : Room cap (.build lo hi :: ts)) :
    Room cap
      (.build lo (lo + (hi - lo) / 2) :: .build (lo + (hi - lo) / 2) hi :: .combine :: ts) := by
  have hc := Nat.clog_of_two_le (b := 2) (n := hi - lo) (by omega) (by omega)
  have h₁ := Nat.clog_mono_right 2 (show lo + (hi - lo) / 2 - lo ≤ (hi - lo + 2 - 1) / 2 by omega)
  have h₂ := Nat.clog_mono_right 2
    (show hi - (lo + (hi - lo) / 2) ≤ (hi - lo + 2 - 1) / 2 by omega)
  simp only [Room, weight, List.length_cons] at hr ⊢
  exact ⟨by omega, by omega, by omega, hr.2⟩

private theorem segWords_single {cs : List (List ℕ)} {lo : ℕ} (h : lo < cs.length) :
    segWords cs lo (lo + 1) = cs[lo].length + 2 := by
  simp [segWords, List.take_one, List.head?_drop, List.getElem?_eq_getElem h]

namespace OfListReg
/-- The start of the input block. -/
@[expose] def rIn : Fin 29 := 0
/-- The number of input elements. -/
@[expose] def rN : Fin 29 := 1
/-- The chunk bound `B`. -/
@[expose] def rB : Fin 29 := 2
/-- The allocation frontier; the start of the free region on entry, its new end on exit. -/
@[expose] def rF : Fin 29 := 3
/-- The base of the task stack. -/
@[expose] def rTasks : Fin 29 := 4
/-- The base of the stack of finished subtrees. -/
@[expose] def rVals : Fin 29 := 5
/-- The address of the root on exit. -/
@[expose] def rRoot : Fin 29 := 6
/-- The constant `0`. -/
private def rZero : Fin 29 := 7
/-- The constant `1`, also the width of a subtree entry. -/
private def rOne : Fin 29 := 8
/-- The constant `2`, also the width of a task entry. -/
private def rTwo : Fin 29 := 9
/-- The number of pending tasks. -/
private def rTTop : Fin 29 := 10
/-- The number of finished subtrees on their stack. -/
private def rVTop : Fin 29 := 11
/-- Scratch: a stack cursor. -/
private def rCursor : Fin 29 := 12
/-- Scratch: the first chunk of a task. -/
private def rLo : Fin 29 := 13
/-- Scratch: the end of the chunks of a task. -/
private def rHi : Fin 29 := 14
/-- Scratch: the chunk where a task splits. -/
private def rMid : Fin 29 := 15
/-- Scratch: an address or a word. -/
private def rTmp : Fin 29 := 16
/-- Scratch: a length. -/
private def rLen : Fin 29 := 17
/-- Scratch: the elements left after a chunk start. -/
private def rRem : Fin 29 := 18
/-- Scratch: the left subtree. -/
private def rL : Fin 29 := 19
/-- Scratch: the right subtree. -/
private def rR : Fin 29 := 20
/-- Scratch: a height. -/
private def rHL : Fin 29 := 21
/-- Scratch: a height. -/
private def rHR : Fin 29 := 22
/-- Scratch: the start of the chunk being copied. -/
private def rSrc : Fin 29 := 23
/-- Scratch: the first element word of a new leaf. -/
private def rDst : Fin 29 := 24
/-- Scratch: `ArrayCopy`'s index. -/
private def rIdx : Fin 29 := 25
/-- Scratch: `ArrayCopy`'s address. -/
private def rCAddr : Fin 29 := 26
/-- Scratch: `ArrayCopy`'s value. -/
private def rCVal : Fin 29 := 27
/-- Scratch: `ArrayCopy`'s constant `1`. -/
private def rCOne : Fin 29 := 28
end OfListReg

open OfListReg

/-- `ArrayCopy`'s seven registers, in order: source, destination, length, index, address, value
and the constant `1`. -/
private def copyBank : Fin 7 → Fin 29 := ![rSrc, rDst, rLen, rIdx, rCAddr, rCVal, rCOne]

private theorem copyBank_injective : copyBank.Injective := by decide

/-- Copy the `rLen` elements at `rSrc` to `rDst`, push the leaf at `rF` and advance `rF` past
it. -/
private def leafTail : Code .standard 29 := ram[
  ⟪ArrayCopy.program.rename copyBank⟫;
  ⟪WordStack.push rVals rVTop rCursor rOne rOne ![rF]⟫;
  rF ← rDst + rLen ]

/-- Allocate the leaf for chunk `rLo` at the frontier and push its address. -/
private def makeLeaf : Code .standard 29 := ram[
  rTmp ← rLo * rB;
  rRem ← rN - rTmp;
  if rB < rRem then [ rLen ← rB ] else [ rLen ← rRem ];
  *rF ← rOne;
  rDst ← rF + rOne;
  *rDst ← rLen;
  rDst ← rDst + rOne;
  rSrc ← rIn + rTmp;
  ⟪leafTail⟫ ]

/-- Replace the task `[rLo, rHi)` by its two halves and a combination. -/
private def split : Code .standard 29 := ram[
  rMid ← rTmp / rTwo;
  rMid ← rLo + rMid;
  ⟪WordStack.push rTasks rTTop rCursor rTwo rOne ![rZero, rZero]⟫;
  ⟪WordStack.push rTasks rTTop rCursor rTwo rOne ![rMid, rHi]⟫;
  ⟪WordStack.push rTasks rTTop rCursor rTwo rOne ![rLo, rMid]⟫ ]

/-- The length and height of the node over the subtrees at `rL` and `rR`, in `rLen` and
`rHL`. -/
private def nodeFields : Code .standard 29 := ram[
  rTmp ← rL + rOne;
  rLen ← *rTmp;
  rTmp ← rR + rOne;
  rRem ← *rTmp;
  rLen ← rLen + rRem;
  rTmp ← *rL;
  if rOne < rTmp then [ rTmp ← rL + rTwo; rHL ← *rTmp ] else [ rHL ← #0 ];
  rTmp ← *rR;
  if rOne < rTmp then [ rTmp ← rR + rTwo; rHR ← *rTmp ] else [ rHR ← #0 ];
  if rHL < rHR then [ rHL ← rHR ] else [ rTmp ← #0 ];
  rHL ← rHL + rOne ]

/-- Write the node over `rL` and `rR` at the frontier, push its address and advance the
frontier. -/
private def writeNode : Code .standard 29 := ram[
  *rF ← rTwo;
  rTmp ← rF + rOne;
  *rTmp ← rLen;
  rTmp ← rTmp + rOne;
  *rTmp ← rHL;
  rTmp ← rTmp + rOne;
  *rTmp ← rL;
  rTmp ← rTmp + rOne;
  *rTmp ← rR;
  ⟪WordStack.push rVals rVTop rCursor rOne rOne ![rF]⟫;
  rF ← rTmp + rOne ]

/-- Pop two subtrees, allocate the node over them at the frontier and push its address. -/
private def combine : Code .standard 29 :=
  .seq (WordStack.pop rVals rVTop rCursor rOne rOne ![rR]) <|
    .seq (WordStack.pop rVals rVTop rCursor rOne rOne ![rL]) <| .seq nodeFields writeNode

/-- Run the task on top of the task stack. -/
private def dispatch : Code .standard 29 := ram[
  if rLo < rHi then [
    rTmp ← rHi - rLo;
    if rOne < rTmp then [ ⟪split⟫ ] else [ ⟪makeLeaf⟫ ] ] else [ ⟪combine⟫ ] ]

private def ofListStep : Code .standard 29 :=
  .seq (WordStack.pop rTasks rTTop rCursor rTwo rOne ![rLo, rHi]) dispatch

private def ofListLoop : Code .standard 29 := ram[ while rZero < rTTop do [ ⟪ofListStep⟫ ] ]

/-- Build the subtree of chunks `[0, rHi)` and pop its address into `rRoot`. -/
private def build : Code .standard 29 := ram[
  rLo ← #0;
  ⟪WordStack.push rTasks rTTop rCursor rTwo rOne ![rLo, rHi]⟫;
  ⟪ofListLoop⟫;
  ⟪WordStack.pop rVals rVTop rCursor rOne rOne ![rRoot]⟫ ]

/-- `Rope.ofList` of the `rN` elements at `rIn`, with chunk bound `rB`, allocated at `rF`. -/
def ofListCode : Code .standard 29 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rTTop ← #0;
  rVTop ← #0;
  rHi ← rN / rB;
  rTmp ← rN % rB;
  if rZero < rTmp then [ rHi ← rHi + rOne ] else [ rTmp ← #0 ];
  if rZero < rHi then [ ⟪build⟫ ] else [
    *rF ← rZero;
    rTmp ← rF + rOne;
    *rTmp ← rZero;
    rRoot ← rF;
    rF ← rF + rTwo ] ]

/-! ### Stacks -/

/-- A task as two words: a build as its bounds, a combination as two zeros. -/
private def taskSpec : RecordSpec Task 2 where
  toWords
    | .build lo hi => ![lo, hi]
    | .combine => ![0, 0]

private theorem modifies_eq {base len : ℕ} {m m' : ℕ → ℕ}
    (h : Modifies (Block.mk base len).footprint m m') {b : ℕ} (hb : b < base ∨ base + len ≤ b) :
    m' b = m b :=
  h b (by simp only [Block.mem_footprint, Block.Owns]; omega)

private theorem taskPush_spec {w T cap : ℕ} {ts : List Task} {v : Task} {x : Data 29}
    (fields : Fin 2 → Fin 29) (hcur : ∀ i, fields i ≠ rCursor)
    (hfields : ∀ i, x.regs (fields i) = taskSpec.toWords v i) (hT : x.regs rTasks = T)
    (htop : x.regs rTTop = ts.length) (htwo : x.regs rTwo = 2) (hone : x.regs rOne = 1)
    (hs : WordStack.Holds taskSpec T ts x.mem) (hcap : ts.length < cap)
    (hfit : Fits w (T + cap * 2)) :
    ∃ y, ExecWithin w (WordStack.push rTasks rTTop rCursor rTwo rOne fields) x y 6 ∧
      y.regs rTTop = ts.length + 1 ∧ WordStack.Holds taskSpec T (v :: ts) y.mem ∧
      (∀ b, b < T ∨ T + cap * 2 ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rTTop → i ≠ rCursor → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hs', -, hmod, hregs⟩ := WordStack.push_exec taskSpec rTasks rTTop rCursor
    rTwo rOne fields ts v x (by decide) (by decide) (by decide) hcur hT htop htwo hone hfields hs
    hcap hfit
  exact ⟨y, hy.within, htop', hs', fun b hb => modifies_eq hmod hb,
    fun i h₁ h₂ => hregs i (by simp only [WordStack.PushLocal]; tauto)⟩

private theorem valPush_spec {w V cap a : ℕ} {vs : List ℕ} {x : Data 29}
    (f : Fin 29) (hcur : f ≠ rCursor) (hf : x.regs f = a) (hV : x.regs rVals = V)
    (htop : x.regs rVTop = vs.length) (hone : x.regs rOne = 1)
    (hs : WordStack.Holds wordSpec V vs x.mem) (hcap : vs.length < cap)
    (hfit : Fits w (V + cap * 1)) :
    ∃ y, ExecWithin w (WordStack.push rVals rVTop rCursor rOne rOne ![f]) x y 4 ∧
      y.regs rVTop = vs.length + 1 ∧ WordStack.Holds wordSpec V (a :: vs) y.mem ∧
      (∀ b, b < V ∨ V + cap * 1 ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rVTop → i ≠ rCursor → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hs', -, hmod, hregs⟩ := WordStack.push_exec wordSpec rVals rVTop rCursor
    rOne rOne ![f] vs a x (by decide) (by decide) (by decide) (by simpa using hcur) hV htop
    hone hone (by simpa using hf) hs hcap hfit
  exact ⟨y, hy.within, htop', hs', fun b hb => modifies_eq hmod hb,
    fun i h₁ h₂ => hregs i (by simp only [WordStack.PushLocal]; tauto)⟩

private theorem taskPop_spec {w T : ℕ} {ts : List Task} {v : Task} {x : Data 29}
    (hT : x.regs rTasks = T) (htop : x.regs rTTop = ts.length + 1) (htwo : x.regs rTwo = 2)
    (hone : x.regs rOne = 1) (hs : WordStack.Holds taskSpec T (v :: ts) x.mem)
    (hfit : Fits w (T + ts.length * 2 + 1)) :
    ∃ y, ExecWithin w (WordStack.pop rTasks rTTop rCursor rTwo rOne ![rLo, rHi]) x y 6 ∧
      y.regs rTTop = ts.length ∧ WordStack.Holds taskSpec T ts y.mem ∧
      y.regs rLo = taskSpec.toWords v 0 ∧ y.regs rHi = taskSpec.toWords v 1 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ rTTop → i ≠ rCursor → i ≠ rLo → i ≠ rHi → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hs', hf, hmem, hregs⟩ := WordStack.pop_exec taskSpec rTasks rTTop rCursor
    rTwo rOne ![rLo, rHi] ts v x (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hT htop htwo hone hs hfit
  refine ⟨y, hy.within, htop', hs', by simpa using hf 0, by simpa using hf 1, hmem,
    fun i h₁ h₂ h₃ h₄ => hregs i (WordStack.not_popLocal h₁ h₂ fun j => by fin_cases j <;> simpa)⟩

private theorem valPop_spec {w V a : ℕ} {vs : List ℕ} {x : Data 29} (f : Fin 29)
    (hf₁ : f ≠ rVTop) (hf₂ : f ≠ rCursor) (hf₃ : f ≠ rOne) (hV : x.regs rVals = V)
    (htop : x.regs rVTop = vs.length + 1) (hone : x.regs rOne = 1)
    (hs : WordStack.Holds wordSpec V (a :: vs) x.mem) (hfit : Fits w (V + vs.length)) :
    ∃ y, ExecWithin w (WordStack.pop rVals rVTop rCursor rOne rOne ![f]) x y 4 ∧
      y.regs rVTop = vs.length ∧ WordStack.Holds wordSpec V vs y.mem ∧ y.regs f = a ∧
      y.mem = x.mem ∧ ∀ i, i ≠ rVTop → i ≠ rCursor → i ≠ f → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hs', hfv, hmem, hregs⟩ := WordStack.pop_exec wordSpec rVals rVTop rCursor
    rOne rOne ![f] vs a x (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simpa using hf₁) (by simpa using hf₂) (by simpa using hf₃)
    (by intro i j _; fin_cases i; fin_cases j; rfl) hV htop hone hone hs (by simpa using hfit)
  refine ⟨y, hy.within, htop', hs', by simpa using hfv 0, hmem,
    fun i h₁ h₂ h₃ => hregs i (WordStack.not_popLocal h₁ h₂ fun j => by fin_cases j; simpa)⟩

/-- The registers that hold the construction's parameters and stack heights. -/
private def Kept (i : Fin 29) : Prop :=
  i = rZero ∨ i = rOne ∨ i = rTwo ∨ i = rIn ∨ i = rN ∨ i = rB ∨ i = rTasks ∨ i = rVals ∨
    i = rTTop

private instance : DecidablePred Kept := fun i => by unfold Kept; infer_instance

private theorem Kept.ne {i j : Fin 29} (hi : Kept i) (hj : ¬Kept j := by unfold Kept; decide) :
    i ≠ j := by
  rintro rfl; exact hj hi

private theorem leafTail_spec {w s d l F V cap : ℕ} {vs : List ℕ} {x : Data 29}
    (hs : x.regs rSrc = s) (hd : x.regs rDst = d) (hl : x.regs rLen = l) (hF : x.regs rF = F)
    (hone : x.regs rOne = 1) (hV : x.regs rVals = V) (htop : x.regs rVTop = vs.length)
    (hst : WordStack.Holds wordSpec V vs x.mem) (hcap : vs.length < cap) (hsd : s + l ≤ d)
    (hdV : d + l ≤ V) (hfit : Fits w (V + cap)) (h1 : Fits w 1) :
    ∃ y, ExecWithin w leafTail x y (7 * l + 9) ∧ y.regs rF = d + l ∧
      y.regs rVTop = vs.length + 1 ∧ WordStack.Holds wordSpec V (F :: vs) y.mem ∧
      (∀ q, q < l → y.mem (d + q) = x.mem (s + q)) ∧
      (∀ b, b < d ∨ d + l ≤ b ∧ b < V ∨ V + cap ≤ b → y.mem b = x.mem b) ∧
      ∀ i, Kept i → y.regs i = x.regs i := by
  have hs' : Fits w (s + l) := hfit.of_le (by omega)
  have hd' : Fits w (d + l) := hfit.of_le (by omega)
  wram_exec [leafTail]
  wram_call (ArrayCopy.exec (w := w)) renamed [h1, hs', hd', hsd, hs, hd, hl]
    with y₁ ⟨⟨hm₁, -, hd₁, hl₁⟩, hr₁⟩
  replace hm₁ : y₁.mem = ArrayCopy.copyPrefix x.mem s d l := by rw [hm₁, ← hs, ← hd, ← hl]; rfl
  replace hd₁ : y₁.regs rDst = d := hd₁.trans hd
  replace hl₁ : y₁.regs rLen = l := hl₁.trans hl
  have k₁ : ∀ i, Kept i → y₁.regs i = x.regs i := fun i hi =>
    hr₁ i (by intro j hj; subst hj; revert hi; fin_cases j <;> decide)
  have hst₁ : WordStack.Holds wordSpec V vs y₁.mem := hst.keep (reads := Set.Ici V)
    (fun b hb => by rw [hm₁, ArrayCopy.copyPrefix_outside (by simp at hb; omega)])
    (fun b hb => by simp at hb ⊢; omega)
  have F₁ : y₁.regs rF = F := by
    rw [hr₁ _ (by intro j hj; revert hj; fin_cases j <;> decide)]; exact hF
  have T₁ : y₁.regs rVTop = vs.length := by
    rw [hr₁ _ (by intro j hj; revert hj; fin_cases j <;> decide)]; exact htop
  wram_call (valPush_spec (w := w) (cap := cap) rF (by decide) F₁
    ((k₁ rVals (by simp [Kept])).trans hV) T₁ ((k₁ rOne (by simp [Kept])).trans hone) hst₁ hcap
    (by simpa using hfit))
    with y₂ ⟨htop₂, hst₂, hfr₂, hr₂⟩
  have d₂ : y₂.regs rDst = d := by regs_frame
  have l₂ : y₂.regs rLen = l := by regs_frame
  wram_exec [d₂, l₂]
  have hlen : x.regs (copyBank ArrayCopy.len) = l := hl
  refine ⟨by omega, by wram_simp, by wram_simp [htop₂], hst₂, fun q hq => ?_, fun b hb => ?_,
    fun i hi => ?_⟩
  · rw [Data.set_mem, hfr₂ _ (by omega), hm₁, ArrayCopy.copyPrefix_read hq]
  · rw [Data.set_mem, hfr₂ _ (by omega), hm₁, ArrayCopy.copyPrefix_outside (by omega)]
  · rw [Data.set_regs, Function.update_of_ne hi.ne, hr₂ i hi.ne hi.ne, k₁ i hi]

private theorem makeLeaf_spec {w B I F V cap lo : ℕ} {xs : List ℕ} {vs : List ℕ} {x : Data 29}
    (hlo : lo * B < xs.length) (hin : x.regs rIn = I) (hn : x.regs rN = xs.length)
    (hb : x.regs rB = B) (hF : x.regs rF = F) (hone : x.regs rOne = 1) (hV : x.regs rVals = V)
    (htop : x.regs rVTop = vs.length) (hlo' : x.regs rLo = lo)
    (hs : WordStack.Holds wordSpec V vs x.mem) (hcap : vs.length < cap)
    (hinput : ∀ q (h : q < xs.length), x.mem (I + q) = xs[q]) (hIF : I + xs.length ≤ F)
    (hFV : F + 2 + ((xs.drop (lo * B)).take B).length ≤ V) (hfit : Fits w (V + cap)) :
    ∃ y, ExecWithin w makeLeaf x y (7 * ((xs.drop (lo * B)).take B).length + 19) ∧
      y.regs rF = F + 2 + ((xs.drop (lo * B)).take B).length ∧
      y.regs rVTop = vs.length + 1 ∧ WordStack.Holds wordSpec V (F :: vs) y.mem ∧
      Encodes (F + 2 + ((xs.drop (lo * B)).take B).length) y.mem F
        (.leaf ((xs.drop (lo * B)).take B)) ∧
      (∀ b, b < F ∨ F + 2 + ((xs.drop (lo * B)).take B).length ≤ b ∧ b < V ∨ V + cap ≤ b →
        y.mem b = x.mem b) ∧
      ∀ i, Kept i → y.regs i = x.regs i := by
  set c := (xs.drop (lo * B)).take B with hc
  have hclen : c.length = min B (xs.length - lo * B) := by simp [hc]
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have flo : Fits w (lo * B) := hfit.of_le (by omega)
  have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have fsrc : Fits w (I + lo * B) := hfit.of_le (by omega)
  have hinF : ∀ q (hq : q < c.length), x.mem (I + lo * B + q) = c[q] := by
    intro q hq
    have hq' : lo * B + q < xs.length := by simp [hclen] at hq; omega
    rw [Nat.add_assoc, hinput _ hq']
    simp [hc, List.getElem_take, List.getElem_drop]
  wram_exec [makeLeaf, hlo', hb, hn, hF, hone, hin]
  all_goals
    wram_call (leafTail_spec (w := w) (cap := cap) (s := I + lo * B) (d := F + 1 + 1)
      (l := c.length) (F := F) (x := _) (by wram_simp) (by wram_simp) (by wram_simp; omega)
      (by wram_simp [hF]) (by wram_simp [hone]) (by wram_simp [hV]) (by wram_simp [htop])
      (hs.keep (reads := Set.Ici V) (fun b hb => by
        simp only [Set.mem_Ici] at hb
        simp only [Data.set_mem, Data.write_mem, Function.update_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (fun b hb => by
          simp at hb ⊢; omega))
      hcap (by omega) (by omega) hfit f1) with y ⟨hF', htop', hst', hcp, hfr, hkept⟩
    have hm : ∀ b, b < F + 2 ∨ F + 2 + c.length ≤ b ∧ b < V ∨ V + cap ≤ b →
        y.mem b = if b = F + 1 then c.length else if b = F then 1 else x.mem b := fun b hb => by
      rw [hfr b (by omega)]
      simp only [Data.set_mem, Data.write_mem, Function.update_apply]
      by_cases h₁ : b = F + 1
      · simp [h₁]; omega
      · simp [h₁]
    refine ⟨by omega, by omega, htop', hst', ⟨by omega, by simp [hm F (by omega)],
      by simp [hm (F + 1) (by omega)], fun k hk => ?_⟩, fun b hb => ?_, fun i hi => ?_⟩
    · rw [show F + 2 + k = F + 1 + 1 + k by omega, hcp k (by omega)]
      simp only [Data.set_mem, Data.write_mem, Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hinF k hk
    · rw [hm b (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [hkept i hi]
      simp only [Data.set_regs, Data.write_regs, Function.update_of_ne (hi.ne (j := rTmp)),
        Function.update_of_ne (hi.ne (j := rRem)), Function.update_of_ne (hi.ne (j := rLen)),
        Function.update_of_ne (hi.ne (j := rDst)), Function.update_of_ne (hi.ne (j := rSrc))]

private theorem split_spec {w T cap lo hi : ℕ} {ts : List Task} {x : Data 29}
    (hlohi : lo + 2 ≤ hi) (hlo : x.regs rLo = lo) (hhi : x.regs rHi = hi)
    (htmp : x.regs rTmp = hi - lo) (hzero : x.regs rZero = 0) (hone : x.regs rOne = 1)
    (htwo : x.regs rTwo = 2) (hT : x.regs rTasks = T) (htop : x.regs rTTop = ts.length)
    (hs : WordStack.Holds taskSpec T ts x.mem) (hcap : ts.length + 3 ≤ cap)
    (hfit : Fits w (T + cap * 2)) (hhif : Fits w hi) :
    ∃ y, ExecWithin w split x y 20 ∧ y.regs rTTop = ts.length + 3 ∧
      WordStack.Holds taskSpec T (.build lo (lo + (hi - lo) / 2) ::
        .build (lo + (hi - lo) / 2) hi :: .combine :: ts) y.mem ∧
      (∀ b, b < T ∨ T + cap * 2 ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rMid → i ≠ rTTop → i ≠ rCursor → y.regs i = x.regs i := by
  set m := lo + (hi - lo) / 2 with hm
  have fm : Fits w m := hhif.of_le (by omega)
  have f2 : Fits w ((hi - lo) / 2) := hhif.of_le (by omega)
  wram_exec [split, htmp, htwo, hlo]
  wram_call (taskPush_spec (w := w) (cap := cap) (ts := ts) (v := .combine) (x := _)
    ![rZero, rZero] (by decide) (by intro i; fin_cases i <;> (wram_simp; simp [hzero, taskSpec]))
    (by wram_simp [hT])
    (by wram_simp [htop]) (by wram_simp [htwo]) (by wram_simp [hone])
    (by simpa using hs) (by omega) hfit) with y₁ ⟨htop₁, hs₁, hfr₁, hr₁⟩
  have m₁ : y₁.regs rMid = m := by rw [hr₁ _ (by decide) (by decide)]; wram_simp; exact hm.symm
  have hi₁ : y₁.regs rHi = hi := by regs_frame
  obtain ⟨y₂, hy₂, htop₂, hs₂, hfr₂, hr₂⟩ := taskPush_spec (w := w) (cap := cap)
    (ts := .combine :: ts) (v := .build m hi) ![rMid, rHi] (by decide)
    (by intro i; fin_cases i <;> simp [m₁, hi₁, taskSpec]) (by regs_frame) htop₁ (by regs_frame)
    (by regs_frame) hs₁ (by simp; omega) hfit
  have m₂ : y₂.regs rMid = m := (hr₂ rMid (by decide) (by decide)).trans m₁
  have lo₂ : y₂.regs rLo = lo := by regs_frame
  obtain ⟨y₃, hy₃, htop₃, hs₃, hfr₃, hr₃⟩ := taskPush_spec (w := w) (cap := cap)
    (ts := .build m hi :: .combine :: ts) (v := .build lo m) ![rLo, rMid] (by decide)
    (by intro i; fin_cases i <;> simp [m₂, lo₂, taskSpec]) (by regs_frame) htop₂ (by regs_frame)
    (by regs_frame) hs₂ (by simp; omega) hfit
  refine WP.of_execWithin (hy₂.seq hy₃) ⟨by omega, by rw [htop₃]; simp, hs₃,
    fun b hb => by rw [hfr₃ b hb, hfr₂ b hb, hfr₁ b hb]; wram_simp, by regs_frame⟩

private theorem nodeFields_spec {w F al ar : ℕ} {l r : Rope ℕ} {x : Data 29}
    (hl : Encodes F x.mem al l) (hr : Encodes F x.mem ar r) (hl0 : l.isEmpty = false)
    (hr0 : r.isEmpty = false) (hL : x.regs rL = al) (hR : x.regs rR = ar)
    (hone : x.regs rOne = 1) (htwo : x.regs rTwo = 2) (hfit : Fits w F)
    (hflen : Fits w (l.length + r.length)) (hfh : Fits w (max l.height r.height + 1)) :
    ∃ y, ExecWithin w nodeFields x y 18 ∧ y.regs rLen = l.length + r.length ∧
      y.regs rHL = max l.height r.height + 1 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ rTmp → i ≠ rLen → i ≠ rRem → i ≠ rHL → i ≠ rHR → y.regs i = x.regs i := by
  have hll := hl.length
  have hrl := hr.length
  have fl2 : Fits w (al + 2) := hfit.of_le (by have := hl.le; omega)
  have fr2 : Fits w (ar + 2) := hfit.of_le (by have := hr.le; omega)
  have fl1 : Fits w (al + 1) := hfit.of_le (by have := hl.le; omega)
  have fr1 : Fits w (ar + 1) := hfit.of_le (by have := hr.le; omega)
  have fhl : Fits w (l.height + 1) := hfh.of_le (Nat.succ_le_succ (le_max_left _ _))
  have fhr : Fits w (r.height + 1) := hfh.of_le (Nat.succ_le_succ (le_max_right _ _))
  have fhl' : Fits w l.height := fhl.of_le (Nat.le_succ _)
  have fhr' : Fits w r.height := fhr.of_le (Nat.le_succ _)
  rcases Encodes.tag hl hl0 with ⟨t₁, h₁⟩ | ⟨t₁, h₁⟩ <;>
    rcases Encodes.tag hr hr0 with ⟨t₂, h₂⟩ | ⟨t₂, h₂⟩ <;>
    wram_exec * [nodeFields] <;>
    exact ⟨by wram_simp *, by wram_simp *; omega, rfl, fun i a b c d e => by
      simp only [Data.set_regs, Function.update_of_ne a, Function.update_of_ne b,
        Function.update_of_ne c, Function.update_of_ne d, Function.update_of_ne e]⟩

private theorem writeNode_spec {w F V cap len h al ar : ℕ} {vs : List ℕ} {x : Data 29}
    (hF : x.regs rF = F) (hlen : x.regs rLen = len) (hh : x.regs rHL = h)
    (hL : x.regs rL = al) (hR : x.regs rR = ar) (hone : x.regs rOne = 1)
    (htwo : x.regs rTwo = 2) (hV : x.regs rVals = V) (htop : x.regs rVTop = vs.length)
    (hs : WordStack.Holds wordSpec V vs x.mem) (hcap : vs.length < cap) (hFV : F + 5 ≤ V)
    (hfit : Fits w (V + cap)) :
    ∃ y, ExecWithin w writeNode x y 15 ∧ y.regs rF = F + 5 ∧ y.regs rVTop = vs.length + 1 ∧
      WordStack.Holds wordSpec V (F :: vs) y.mem ∧ y.mem F = 2 ∧ y.mem (F + 1) = len ∧
      y.mem (F + 2) = h ∧ y.mem (F + 3) = al ∧ y.mem (F + 4) = ar ∧
      (∀ b, b < F ∨ F + 5 ≤ b ∧ b < V ∨ V + cap ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rTmp → i ≠ rF → i ≠ rVTop → i ≠ rCursor → y.regs i = x.regs i := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [writeNode, hF, hone, hlen, hh, hL, hR, htwo]
  wram_call (valPush_spec (w := w) (cap := cap) (vs := vs) (a := F) (x := _) rF (by decide)
    (by wram_simp [hF]) (by wram_simp [hV]) (by wram_simp [htop]) (by wram_simp [hone])
    (hs.keep (reads := Set.Ici V) (fun b hb => by
      simp only [Set.mem_Ici] at hb
      simp only [Data.set_mem, Data.write_mem, Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]) (fun b hb => by
        simp at hb ⊢; omega))
    hcap (by simpa using hfit)) with y ⟨htop', hs', hfr, hr⟩
  have hrr : ∀ i, i ≠ rTmp → i ≠ rVTop → i ≠ rCursor → y.regs i = x.regs i := fun i h₁ h₂ h₃ => by
    rw [hr i h₂ h₃]; simp [Data.set_regs, Data.write_regs, Function.update_of_ne h₁]
  have mm : ∀ b, b < V → y.mem b = (if b = F + 4 then ar else if b = F + 3 then al else
      if b = F + 2 then h else if b = F + 1 then len else if b = F then 2 else x.mem b) := by
    intro b hb
    rw [hfr b (by omega)]
    simp only [Data.set_mem, Data.write_mem, Function.update_apply]
  have t₁ : y.regs rTmp = F + 4 := by regs_frame
  have o₁ : y.regs rOne = 1 := by regs_frame
  wram_exec [t₁, o₁]
  refine ⟨by wram_simp, by wram_simp [htop'], hs', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Data.set_mem, mm F (by omega)]; simp
  · rw [Data.set_mem, mm (F + 1) (by omega)]; simp
  · rw [Data.set_mem, mm (F + 2) (by omega)]; simp
  · rw [Data.set_mem, mm (F + 3) (by omega)]; simp
  · rw [Data.set_mem, mm (F + 4) (by omega)]; simp
  · intro b hb
    have n₀ : b ≠ F := by omega
    have n₁ : b ≠ F + 1 := by omega
    have n₂ : b ≠ F + 2 := by omega
    have n₃ : b ≠ F + 3 := by omega
    have n₄ : b ≠ F + 4 := by omega
    rw [Data.set_mem, hfr b (by omega)]
    simp [Data.set_mem, Data.write_mem, n₀, n₁, n₂, n₃, n₄]
  · intro i h₁ h₂ h₃ h₄
    rw [Data.set_regs, Function.update_of_ne h₂, hrr i h₁ h₃ h₄]

private theorem combine_spec {w F V cap al ar : ℕ} {l r : Rope ℕ} {vs : List ℕ} {x : Data 29}
    (hl : Encodes F x.mem al l) (hr : Encodes F x.mem ar r) (hl0 : l.isEmpty = false)
    (hr0 : r.isEmpty = false) (hF : x.regs rF = F) (hone : x.regs rOne = 1)
    (htwo : x.regs rTwo = 2) (hV : x.regs rVals = V) (htop : x.regs rVTop = vs.length + 2)
    (hs : WordStack.Holds wordSpec V (ar :: al :: vs) x.mem) (hcap : vs.length < cap)
    (hFV : F + 5 ≤ V) (hfit : Fits w (V + cap)) (hflen : Fits w (l.length + r.length))
    (hfh : Fits w (max l.height r.height + 1)) :
    ∃ y, ExecWithin w combine x y 41 ∧ y.regs rF = F + 5 ∧ y.regs rVTop = vs.length + 1 ∧
      WordStack.Holds wordSpec V (F :: vs) y.mem ∧ Encodes (F + 5) y.mem F (mkNode l r) ∧
      (∀ b, b < F ∨ F + 5 ≤ b ∧ b < V ∨ V + cap ≤ b → y.mem b = x.mem b) ∧
      ∀ i, Kept i → y.regs i = x.regs i := by
  have fF : Fits w (F + 5) := hfit.of_le (by omega)
  obtain ⟨x₁, h₁, top₁, s₁, R₁, m₁, r₁⟩ := valPop_spec (w := w) (vs := al :: vs) (a := ar) rR
    (by decide) (by decide) (by decide) hV (by simpa using htop) hone hs
    (hfit.of_le (by simp; omega))
  obtain ⟨x₂, h₂, top₂, s₂, L₂, m₂, r₂⟩ := valPop_spec (w := w) rL (by decide) (by decide)
    (by decide) (by regs_frame) top₁ (by regs_frame) s₁ (hfit.of_le (by omega))
  have mem₂ : x₂.mem = x.mem := m₂.trans m₁
  obtain ⟨x₃, h₃, len₃, hl₃, m₃, r₃⟩ := nodeFields_spec (w := w) (mem₂ ▸ hl) (mem₂ ▸ hr) hl0 hr0
    L₂ (by regs_frame) (by regs_frame) (by regs_frame) (fF.of_le (by omega)) hflen hfh
  obtain ⟨y, h₄, F₄, top₄, s₄, w0, w1, w2, w3, w4, fr₄, r₄⟩ := writeNode_spec (w := w) (cap := cap)
    (vs := vs) (by regs_frame) len₃ hl₃ (by regs_frame) (by regs_frame) (by regs_frame)
    (by regs_frame) (by regs_frame) (by regs_frame) (m₃ ▸ s₂) (by omega) hFV hfit
  have mem₄ : ∀ b, b < F → y.mem b = x.mem b := fun b hb => by
    rw [fr₄ b (Or.inl hb), m₃, mem₂]
  refine ⟨y, h₁.seq (h₂.seq (h₃.seq h₄)), F₄, top₄, s₄, ?_, fun b hb => ?_, fun i hi => by
    rw [r₄ i hi.ne hi.ne hi.ne hi.ne, r₃ i hi.ne hi.ne hi.ne hi.ne hi.ne, r₂ i hi.ne hi.ne hi.ne,
      r₁ i hi.ne hi.ne hi.ne]⟩
  · rw [mkNode_of_isEmpty_eq_false hl0 hr0]
    refine ⟨le_rfl, w0, w1, w2, ?_, ?_⟩
    · rw [w3]; exact (hl.congr fun b hb => (mem₄ b hb).symm).mono (by omega)
    · rw [w4]; exact (hr.congr fun b hb => (mem₄ b hb).symm).mono (by omega)
  · rw [fr₄ b hb, m₃, mem₂]

/-! ### The machine invariant -/

/-- The registers that keep their values during the construction. -/
private structure Params (xs : List ℕ) (B I T V : ℕ) (x : Data 29) : Prop where
  zero : x.regs rZero = 0
  one : x.regs rOne = 1
  two : x.regs rTwo = 2
  inp : x.regs rIn = I
  len : x.regs rN = xs.length
  bnd : x.regs rB = B
  tasks : x.regs rTasks = T
  vals : x.regs rVals = V

private theorem Params.of_regs {xs : List ℕ} {B I T V : ℕ} {x y : Data 29}
    (h : Params xs B I T V x) (hr : ∀ i, Kept i → i ≠ rTTop → y.regs i = x.regs i) :
    Params xs B I T V y :=
  ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame⟩

/-- The state between steps of the construction. The pending tasks are `ts` and the finished
subtrees `vs`, both top first. Records are allocated in `[A, F)`. Each stack holds at most `cap`
entries. -/
private structure Inv (xs : List ℕ) (B I A T V cap total : ℕ) (x₀ x : Data 29) (ts : List Task)
    (vs : List Stored) (F : ℕ) : Prop where
  params : Params xs B I T V x
  front : x.regs rF = F
  ttop : x.regs rTTop = ts.length
  vtop : x.regs rVTop = vs.length
  tstack : WordStack.Holds taskSpec T ts x.mem
  vstack : WordStack.Holds wordSpec V (vs.map Stored.addr) x.mem
  enc : ∀ p ∈ vs, Encodes F x.mem p.addr p.rope ∧ p.rope.isEmpty = false
  run : run (xs.toChunks B) ts (vs.map Stored.rope) =
    [seg (xs.toChunks B) 0 (xs.toChunks B).length]
  bal : Settles ts vs.length
  task_ok : ∀ t ∈ ts, t = .combine ∨ ∃ lo hi, t = .build lo hi ∧ lo < hi ∧
    hi ≤ (xs.toChunks B).length
  room : Room cap ts
  sizes : (vs.map fun p => p.rope.length + p.rope.height + 1).sum + A ≤ F
  front_eq : F + words (xs.toChunks B) ts = A + total
  frame : ∀ b, b < A ∨ A + total ≤ b ∧ b < T ∨ T + cap * 2 ≤ b ∧ b < V ∨ V + cap ≤ b →
    x.mem b = x₀.mem b

/-- The state `x₁` after popping the task on top of `x`, whose words are `lo` and `hi`. -/
private structure Popped (T : ℕ) (x x₁ : Data 29) (ts : List Task) (lo hi : ℕ) : Prop where
  top : x₁.regs rTTop = ts.length
  stack : WordStack.Holds taskSpec T ts x₁.mem
  mem : x₁.mem = x.mem
  regs : ∀ i, i ≠ rTTop → i ≠ rCursor → i ≠ rLo → i ≠ rHi → x₁.regs i = x.regs i
  lo : x₁.regs rLo = lo
  hi : x₁.regs rHi = hi

private theorem Popped.kept {T lo hi : ℕ} {x x₁ : Data 29} {ts : List Task}
    (h : Popped T x x₁ ts lo hi) : ∀ i, Kept i → i ≠ rTTop → x₁.regs i = x.regs i :=
  fun i hi' hne => h.regs i hne hi'.ne hi'.ne hi'.ne

/-- After allocating records in `[F, F')`, memory outside the allocation and the value stack
still agrees with the starting memory. -/
private theorem Inv.frame_alloc {xs : List ℕ} {B I A T V cap total F F' : ℕ} {x₀ x : Data 29}
    {ts : List Task} {vs : List Stored} {m : ℕ → ℕ} (hI : Inv xs B I A T V cap total x₀ x ts vs F)
    (hAT : A + total ≤ T) (hTV : T + cap * 2 ≤ V) (hF' : F' ≤ A + total)
    (hm : ∀ b, b < F ∨ F' ≤ b ∧ b < V ∨ V + cap ≤ b → m b = x.mem b) :
    ∀ b, b < A ∨ A + total ≤ b ∧ b < T ∨ T + cap * 2 ≤ b ∧ b < V ∨ V + cap ≤ b →
      m b = x₀.mem b := fun b hb => by
  have := hI.sizes
  have := hI.front_eq
  rw [hm b (by omega)]; exact hI.frame b hb

private theorem Inv.enc_alloc {xs : List ℕ} {B I A T V cap total F F' : ℕ} {x₀ x : Data 29}
    {ts : List Task} {vs : List Stored} {m : ℕ → ℕ} (hI : Inv xs B I A T V cap total x₀ x ts vs F)
    (hF' : F ≤ F') (hm : ∀ b < F, m b = x.mem b) :
    ∀ p ∈ vs, Encodes F' m p.addr p.rope ∧ p.rope.isEmpty = false := fun p hp =>
  ⟨((hI.enc p hp).1.congr fun b hb => (hm b hb).symm).mono hF', (hI.enc p hp).2⟩

private theorem combine_case {w B I A T V cap total F : ℕ} {xs : List ℕ} {x₀ x x₁ : Data 29}
    {ts : List Task} {vs : List Stored} (hAT : A + total ≤ T) (hTV : T + cap * 2 ≤ V)
    (hfit : Fits w (V + cap)) (hI : Inv xs B I A T V cap total x₀ x (.combine :: ts) vs F)
    (hp : Popped T x x₁ ts 0 0) :
    ∃ y, ExecWithin w dispatch x₁ y 43 ∧ ∃ vs' F', Inv xs B I A T V cap total x₀ y ts vs' F' := by
  have hbal := hI.bal
  simp only [Settles] at hbal
  rcases vs with _ | ⟨⟨ar, r⟩, _ | ⟨⟨al, l⟩, vs⟩⟩
  · simp at hbal
  · simp at hbal
  replace hbal : Settles ts (vs.length + 1) := hbal.2
  have hle := hbal.le
  obtain ⟨hroom, hroom'⟩ := hI.room
  have hel := hI.enc ⟨al, l⟩ (by simp)
  have her := hI.enc ⟨ar, r⟩ (by simp)
  dsimp only at hel her
  have hsz := hI.sizes
  simp only [List.map_cons, List.sum_cons] at hsz
  simp only [weight] at hroom
  have hw : F + 5 ≤ A + total := by have := hI.front_eq; simp only [words] at this; omega
  have em : ∀ b < F, x₁.mem b = x.mem b := fun b _ => by rw [hp.mem]
  have hP := hI.params
  have lo₀ := hp.lo
  have hi₀ := hp.hi
  obtain ⟨y, hy, F₂, top₂, s₂, e₂, fr₂, r₂⟩ := combine_spec (w := w) (cap := cap) (V := V)
    (vs := vs.map Stored.addr) (x := x₁) (hel.1.congr fun b hb => (em b hb).symm)
    (her.1.congr fun b hb => (em b hb).symm) hel.2 her.2 (by regs_frame) (by regs_frame)
    (by regs_frame) (by regs_frame) (by rw [List.length_map]; regs_frame)
    (by rw [hp.mem]; simpa using hI.vstack) (by simp; omega) (by omega) hfit
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have hd : ∃ z, ExecWithin w dispatch x₁ z 43 ∧ z = y := by
    wram_exec [dispatch, lo₀, hi₀]
    exact WP.of_execWithin hy ⟨by omega, rfl⟩
  obtain ⟨z, hd, rfl⟩ := hd
  have hm : ∀ b, b < F ∨ F + 5 ≤ b ∧ b < V ∨ V + cap ≤ b → z.mem b = x.mem b := fun b hb => by
    rw [fr₂ b hb, hp.mem]
  rw [mkNode_of_isEmpty_eq_false hel.2 her.2] at e₂
  refine ⟨z, hd, ⟨F, mkNode l r⟩ :: vs, F + 5, ?_⟩
  rw [mkNode_of_isEmpty_eq_false hel.2 her.2]
  exact {
    params := hP.of_regs fun i hi h => (r₂ i hi).trans (hp.kept i hi h)
    front := F₂
    ttop := (r₂ _ (by simp [Kept])).trans hp.top
    vtop := by simpa using top₂
    tstack := hp.stack.keep (reads := Set.Ico T (T + ts.length * 2))
      (fun b hb => fr₂ b (.inr (.inl ⟨by simp at hb; omega, by simp at hb; omega⟩))) subset_rfl
    vstack := by simpa using s₂
    enc := by
      simp only [List.mem_cons, forall_eq_or_imp, isEmpty_node]
      exact ⟨⟨e₂, trivial⟩, fun p hp' => hI.enc_alloc (by omega)
        (fun b hb => hm b (.inl hb)) p (by simp [hp'])⟩
    run := by rw [← mkNode_of_isEmpty_eq_false hel.2 her.2]; exact hI.run
    bal := hbal
    task_ok := fun t ht => hI.task_ok t (.tail _ ht)
    room := hroom'
    sizes := by
      simp only [List.map_cons, List.sum_cons, length_node, height_node]
      have : max l.height r.height ≤ l.height + r.height := max_le (by omega) (by omega)
      omega
    front_eq := by have := hI.front_eq; simp only [words] at this; omega
    frame := hI.frame_alloc hAT hTV hw hm }

private theorem split_case {w B I A T V cap total F lo hi : ℕ} {xs : List ℕ} {x₀ x x₁ : Data 29}
    {ts : List Task} {vs : List Stored} (hlohi : lo + 2 ≤ hi) (hhk : hi ≤ (xs.toChunks B).length)
    (hkn : (xs.toChunks B).length ≤ xs.length) (hAT : A + total ≤ T) (hTV : T + cap * 2 ≤ V)
    (hIA : I + xs.length ≤ A) (hfit : Fits w (V + cap))
    (hI : Inv xs B I A T V cap total x₀ x (.build lo hi :: ts) vs F)
    (hp : Popped T x x₁ ts lo hi) :
    ∃ y, ExecWithin w dispatch x₁ y 23 ∧ Inv xs B I A T V cap total x₀ y
      (.build lo (lo + (hi - lo) / 2) :: .build (lo + (hi - lo) / 2) hi :: .combine :: ts) vs
      F := by
  have hclog : 1 ≤ Nat.clog 2 (hi - lo) := Nat.clog_pos (by omega) (by omega)
  obtain ⟨hroom, -⟩ := hI.room
  simp only [weight] at hroom
  have hP := hI.params
  have lo₀ := hp.lo
  have hi₀ := hp.hi
  have o₁ : x₁.regs rOne = 1 := by rw [hp.kept _ (by simp [Kept]) (by decide)]; exact hP.one
  have fhl : Fits w (hi - lo) := hfit.of_le (by omega)
  wram_exec [dispatch, lo₀, hi₀, o₁]
  wram_call (split_spec (w := w) (T := T) (cap := cap) (ts := ts) (lo := lo) (hi := hi)
    (x := x₁.set rTmp (hi - lo)) (by omega) (by wram_simp [lo₀]) (by wram_simp [hi₀])
    (by wram_simp) (by wram_simp [hp.kept _ (by simp [Kept] : Kept rZero) (by decide), hP.zero])
    (by wram_simp [o₁]) (by wram_simp [hp.kept _ (by simp [Kept] : Kept rTwo) (by decide), hP.two])
    (by wram_simp [hp.kept _ (by simp [Kept] : Kept rTasks) (by decide), hP.tasks])
    (by wram_simp [hp.top]) (by rw [Data.set_mem]; exact hp.stack) (by omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))) with y ⟨top₂, ts₂, fr₂, r₂⟩
  have ry : ∀ i, i ≠ rMid → i ≠ rTTop → i ≠ rCursor → i ≠ rTmp → i ≠ rLo → i ≠ rHi →
      y.regs i = x.regs i := fun i a b c d e f => by
    rw [r₂ i a b c, Data.set_regs, Function.update_of_ne d, hp.regs i b c e f]
  have ey : ∀ b, b < T ∨ T + cap * 2 ≤ b → y.mem b = x.mem b := fun b hb => by
    rw [fr₂ b hb, Data.set_mem, hp.mem]
  refine ⟨by omega, ?_⟩
  exact {
    params := hP.of_regs fun i hi h => ry i hi.ne h hi.ne hi.ne hi.ne hi.ne
    front := by regs_frame
    ttop := by simpa using top₂
    vtop := by regs_frame
    tstack := ts₂
    vstack := hI.vstack.keep (reads := Set.Ico V (V + (vs.map Stored.addr).length * 1))
      (fun b hb => ey b (.inr (by simp at hb; omega))) subset_rfl
    enc := hI.enc_alloc le_rfl fun b hb => ey b (.inl (by have := hI.front_eq; omega))
    run := by rw [run_split (by omega) hhk]; exact hI.run
    bal := by simp only [Settles]; exact ⟨by omega, hI.bal⟩
    task_ok := by
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | ht
      · exact .inr ⟨_, _, rfl, by omega, by omega⟩
      · exact .inr ⟨_, _, rfl, by omega, hhk⟩
      · exact .inl rfl
      · exact hI.task_ok t (.tail _ ht)
    room := room_split (by omega) hI.room
    sizes := hI.sizes
    front_eq := by
      have := segWords_split (cs := xs.toChunks B) (by omega : lo + 2 ≤ hi)
      have := hI.front_eq
      simp only [words] at this ⊢
      omega
    frame := fun b hb => by rw [ey b (by omega)]; exact hI.frame b hb }

private theorem leaf_case {w B I A T V cap total F lo : ℕ} {xs : List ℕ} {x₀ x x₁ : Data 29}
    {ts : List Task} {vs : List Stored} (hB : 0 < B) (hlo : lo < (xs.toChunks B).length)
    (hIA : I + xs.length ≤ A) (hin : ∀ q (h : q < xs.length), x₀.mem (I + q) = xs[q])
    (hAT : A + total ≤ T) (hTV : T + cap * 2 ≤ V) (hfit : Fits w (V + cap))
    (hI : Inv xs B I A T V cap total x₀ x (.build lo (lo + 1) :: ts) vs F)
    (hp : Popped T x x₁ ts lo (lo + 1)) :
    ∃ y, ExecWithin w dispatch x₁ y (7 * (xs.toChunks B)[lo].length + 23) ∧
      Inv xs B I A T V cap total x₀ y ts (⟨F, .leaf (xs.toChunks B)[lo]⟩ :: vs)
        (F + 2 + (xs.toChunks B)[lo].length) := by
  have hc := List.getElem_toChunks hB hlo
  have hcpos := (List.length_pos_and_le_of_mem_toChunks hB (List.getElem_mem hlo)).1
  rw [hc] at hcpos ⊢
  have hloB : lo * B < xs.length := by simp at hcpos; omega
  have hsw := segWords_single (cs := xs.toChunks B) hlo
  rw [hc] at hsw
  obtain ⟨hroom, hroom'⟩ := hI.room
  simp only [weight, Nat.add_sub_cancel_left, Nat.clog_one_right] at hroom
  have hle := (show Settles ts (vs.length + 1) from hI.bal).le
  have hfe := hI.front_eq
  simp only [words] at hfe
  have hP := hI.params
  have lo₀ := hp.lo
  have hi₀ := hp.hi
  have o₁ : x₁.regs rOne = 1 := by regs_frame
  obtain ⟨y, hy, F₂, top₂, s₂, e₂, fr₂, r₂⟩ := makeLeaf_spec (w := w) (I := I) (F := F) (V := V)
    (cap := cap) (vs := vs.map Stored.addr) (x := x₁.set rTmp 1) hloB (by regs_frame)
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by rw [List.length_map]; regs_frame)
    (by regs_frame) (by rw [Data.set_mem, hp.mem]; exact hI.vstack)
    (by simp; omega)
    (fun q hq => by rw [Data.set_mem, hp.mem, hI.frame _ (.inl (by omega))]; exact hin q hq)
    (by have := hI.sizes; omega) (by omega) hfit
  have hd : ∃ z, ExecWithin w dispatch x₁ z (7 * ((xs.drop (lo * B)).take B).length + 23) ∧
      z = y := by
    wram_exec [dispatch, lo₀, hi₀, o₁]
    exact WP.of_execWithin hy ⟨by omega, rfl⟩
  obtain ⟨z, hd, rfl⟩ := hd
  have hm : ∀ b, b < F ∨ F + 2 + ((xs.drop (lo * B)).take B).length ≤ b ∧ b < V ∨ V + cap ≤ b →
      z.mem b = x.mem b := fun b hb => by rw [fr₂ b hb, Data.set_mem, hp.mem]
  refine ⟨z, hd, ?_⟩
  exact {
    params := hP.of_regs fun i hi h => by
      rw [r₂ i hi, Data.set_regs, Function.update_of_ne hi.ne, hp.kept i hi h]
    front := F₂
    ttop := by regs_frame
    vtop := by simpa using top₂
    tstack := hp.stack.keep (reads := Set.Ico T (T + ts.length * 2))
      (fun b hb => by
        rw [fr₂ b (.inr (.inl ⟨by simp at hb; omega, by simp at hb; omega⟩)), Data.set_mem])
      subset_rfl
    vstack := by simpa using s₂
    enc := by
      simp only [List.mem_cons, forall_eq_or_imp, isEmpty_leaf]
      exact ⟨⟨e₂, trivial⟩, hI.enc_alloc (by omega) fun b hb => hm b (.inl hb)⟩
    run := by
      have h := hI.run
      simp only [run, List.foldl_cons, Task.eval, seg_single hlo, hc] at h ⊢
      exact h
    bal := hI.bal
    task_ok := fun t ht => hI.task_ok t (.tail _ ht)
    room := hroom'
    sizes := by
      have := hI.sizes
      simp only [List.map_cons, List.sum_cons, length_leaf, height_leaf]
      omega
    front_eq := by omega
    frame := hI.frame_alloc hAT hTV (by omega) hm }

private theorem step_spec {w B I A T V cap total F : ℕ} {xs : List ℕ} {x₀ x : Data 29} {t : Task}
    {ts : List Task} {vs : List Stored} (hB : 0 < B) (hIA : I + xs.length ≤ A)
    (hin : ∀ q (h : q < xs.length), x₀.mem (I + q) = xs[q]) (hAT : A + total ≤ T)
    (hTV : T + cap * 2 ≤ V) (hfit : Fits w (V + cap))
    (hI : Inv xs B I A T V cap total x₀ x (t :: ts) vs F) :
    ∃ y ts' vs' F' c, ExecWithin w ofListStep x y c ∧
      c + 2 + time (xs.toChunks B) ts' = time (xs.toChunks B) (t :: ts) ∧
      Inv xs B I A T V cap total x₀ y ts' vs' F' := by
  have hkn := length_toChunks_le hB xs
  have hwt : 1 ≤ weight t := by cases t <;> simp [weight]
  have hroom := hI.room.1
  obtain ⟨x₁, h₁, top₁, ts₁, lo₁, hi₁, m₁, r₁⟩ := taskPop_spec (w := w) (ts := ts) (v := t)
    hI.params.tasks (by simpa using hI.ttop) hI.params.two hI.params.one hI.tstack
    (hfit.of_le (by omega))
  have hp : Popped T x x₁ ts (taskSpec.toWords t 0) (taskSpec.toWords t 1) :=
    ⟨top₁, ts₁, m₁, r₁, lo₁, hi₁⟩
  rcases hI.task_ok t (.head _) with rfl | ⟨lo, hi, rfl, hlt, hhk⟩
  · obtain ⟨y, hy, vs', F', hI'⟩ := combine_case hAT hTV hfit hI hp
    exact ⟨y, ts, vs', F', 49, h₁.seq hy, by simp [time], hI'⟩
  · rcases Nat.lt_or_ge (lo + 1) hi with hsp | hlf
    · obtain ⟨y, hy, hI'⟩ := split_case (by omega) hhk hkn hAT hTV hIA hfit hI hp
      refine ⟨y, _, vs, F, 29, h₁.seq hy, ?_, hI'⟩
      have := segWords_split (cs := xs.toChunks B) (by omega : lo + 2 ≤ hi)
      simp only [time]
      omega
    · obtain rfl : hi = lo + 1 := by omega
      obtain ⟨y, hy, hI'⟩ := leaf_case hB hhk hIA hin hAT hTV hfit hI hp
      have hsw := segWords_single (cs := xs.toChunks B) hhk
      exact ⟨y, _, _, _, _, h₁.seq hy, by simp only [time]; omega, hI'⟩

private theorem loop_spec {w B I A T V cap total : ℕ} {xs : List ℕ} {x₀ : Data 29} (hB : 0 < B)
    (hIA : I + xs.length ≤ A) (hin : ∀ q (h : q < xs.length), x₀.mem (I + q) = xs[q])
    (hAT : A + total ≤ T) (hTV : T + cap * 2 ≤ V) (hfit : Fits w (V + cap)) (ts : List Task)
    (vs : List Stored) (F : ℕ) (x : Data 29)
    (hI : Inv xs B I A T V cap total x₀ x ts vs F) :
    ∃ y, ExecWithin w ofListLoop x y (time (xs.toChunks B) ts + 2) ∧
      ∃ vs' F', Inv xs B I A T V cap total x₀ y [] vs' F' := by
  induction h : time (xs.toChunks B) ts using Nat.strong_induction_on
    generalizing ts vs F x with
  | _ R ih =>
    have hcond : (Cond.lt rZero rTTop).Holds x ↔ ts ≠ [] := by
      simp [Cond.holds_lt, hI.params.zero, hI.ttop, List.length_pos_iff]
    match ts with
    | [] => exact ⟨x, (ExecWithin.loop_exit (by simpa using hcond)).mono (by simp),
        vs, F, hI⟩
    | t :: ts =>
      obtain ⟨y, ts', vs', F', c, hy, hc, hI'⟩ := step_spec hB hIA hin hAT hTV hfit hI
      obtain ⟨z, hz, hIz⟩ := ih _ (by omega) ts' vs' F' y hI' rfl
      exact ⟨z, (hy.loop_iter (hcond.2 (by simp)) hz).mono (by omega), hIz⟩

private theorem chunks_eq {B n : ℕ} (hB : 0 < B) :
    n / B + (if 0 < n % B then 1 else 0) = (n + B - 1) / B := by
  have hd := Nat.div_add_mod n B
  have hm := Nat.mod_lt n hB
  have e : n + B - 1 = (n % B + B - 1) + B * (n / B) := by omega
  rw [e, Nat.add_mul_div_left _ _ hB]
  by_cases h : 0 < n % B
  · have h1 : (n % B + B - 1) / B = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h1]; simp [h]; omega
  · have h0 : (n % B + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]; simp [h]

private theorem segWords_all {B : ℕ} (hB : 0 < B) {xs : List ℕ} (hk : xs ≠ []) :
    segWords (xs.toChunks B) 0 (xs.toChunks B).length + 5 =
      xs.length + 7 * (xs.toChunks B).length := by
  have hpos : 0 < (xs.toChunks B).length := by
    rw [List.length_toChunks hB]
    exact Nat.div_pos (by have := List.length_pos_iff.2 hk; omega) hB
  have hsum : ((xs.toChunks B).map (·.length + 2)).sum =
      xs.length + 2 * (xs.toChunks B).length := by
    rw [← List.flatten_toChunks B xs, List.length_flatten, List.flatten_toChunks]
    induction xs.toChunks B with
    | nil => simp
    | cons c cs ih => simp [ih]; omega
  simp only [segWords, List.drop_zero, List.take_length, Nat.sub_zero, hsum]
  omega

private theorem seg_all {B : ℕ} (hB : 0 < B) (xs : List ℕ) :
    seg (xs.toChunks B) 0 (xs.toChunks B).length = ofList B xs := by
  simp [seg, ofList, Nat.max_eq_right hB]

private theorem build_spec {w I A T V cap B : ℕ} {xs : List ℕ} {x : Data 29} (hB : 0 < B)
    (hne : xs ≠ []) (hIA : I + xs.length ≤ A)
    (hAT : A + xs.length + 7 * (xs.toChunks B).length + 2 ≤ T)
    (hcap : 2 * Nat.clog 2 (xs.toChunks B).length + 1 ≤ cap) (hTV : T + cap * 2 ≤ V)
    (hfit : Fits w (V + cap)) (hin : ∀ q (h : q < xs.length), x.mem (I + q) = xs[q])
    (hzero : x.regs rZero = 0) (hone : x.regs rOne = 1) (htwo : x.regs rTwo = 2)
    (httop : x.regs rTTop = 0) (hvtop : x.regs rVTop = 0)
    (hhi : x.regs rHi = (xs.toChunks B).length) (hI : x.regs rIn = I)
    (hn : x.regs rN = xs.length) (hb : x.regs rB = B) (hF : x.regs rF = A)
    (hT : x.regs rTasks = T) (hV : x.regs rVals = V) :
    ∃ y, ExecWithin w build x y (7 * xs.length + 113 * (xs.toChunks B).length - 69) ∧
      y.regs rF + 5 = A + xs.length + 7 * (xs.toChunks B).length ∧
      Encodes (y.regs rF) y.mem (y.regs rRoot) (ofList B xs) ∧
      ∀ b, b < A ∨ A + xs.length + 7 * (xs.toChunks B).length + 2 ≤ b ∧ b < T ∨
        T + cap * 2 ≤ b ∧ b < V ∨ V + cap ≤ b → y.mem b = x.mem b := by
  have hsw := segWords_all hB hne
  have hkn := length_toChunks_le hB xs
  set k := (xs.toChunks B).length with hk
  have hkpos : 0 < k := by
    rw [hk, List.length_toChunks hB]
    exact Nat.div_pos (by have := List.length_pos_iff.2 hne; omega) hB
  have f0 : Fits w 0 := hfit.of_le (by omega)
  have l₀ : (x.set rLo 0).regs rLo = 0 := by wram_simp
  have h₀ : (x.set rLo 0).regs rHi = k := by wram_simp [hhi]
  wram_exec [build, f0]
  wram_call (taskPush_spec (w := w) (T := T) (cap := cap) (ts := []) (v := .build 0 k)
    (x := x.set rLo 0) ![rLo, rHi] (by decide)
    (by intro i; fin_cases i <;> simp [taskSpec, l₀, h₀]) (by wram_simp [hT])
    (by wram_simp [httop, List.length_nil]) (by wram_simp [htwo]) (by wram_simp [hone]) trivial
    (by simp at hcap ⊢; omega) (hfit.of_le (by omega))) with y₁ ⟨top₁, s₁, fr₁, r₁⟩
  have hInv : Inv xs B I A T V cap (segWords (xs.toChunks B) 0 k) x y₁ [.build 0 k] [] A := {
    params := ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame⟩
    front := by regs_frame
    ttop := top₁
    vtop := by regs_frame
    tstack := s₁
    vstack := trivial
    enc := by simp
    run := by simp [run, Task.eval]; rfl
    bal := by simp [Settles]
    task_ok := by simp; omega
    room := by simp only [Room, weight, List.length_nil]; exact ⟨by omega, trivial⟩
    sizes := by simp
    front_eq := by simp [words]
    frame := fun b hb => by rw [fr₁ b (by omega)]; rfl }
  wram_call (loop_spec hB hIA hin (by omega) hTV hfit _ _ _ y₁ hInv) with y₂ ⟨vs, F, hI₂⟩
  have hbal := hI₂.bal
  simp only [Settles] at hbal
  obtain ⟨⟨root, t⟩, rfl⟩ : ∃ p, vs = [p] := List.length_eq_one_iff.1 hbal
  have hrun := hI₂.run
  simp only [run, List.foldl_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    seg_all hB] at hrun
  have hP := hI₂.params
  have hFeq := hI₂.front_eq
  simp only [words] at hFeq
  wram_call (valPop_spec (w := w) (vs := []) (a := root) rRoot (by decide) (by decide) (by decide)
    hP.vals (by simpa using hI₂.vtop) hP.one (by simpa using hI₂.vstack)
    (hfit.of_le (by simp))) with y ⟨-, -, hroot, hm, hr⟩
  have hFy : y.regs rF = F := by regs_frame
  refine ⟨by simp only [time]; omega, by omega, ?_, fun b hb => ?_⟩
  · rw [hFy, hroot, hm, ← hrun]
    exact (hI₂.enc _ (.head _)).1
  · rw [hm]; exact hI₂.frame b (by omega)

/-- `ofListCode` stores `Rope.ofList B xs` for `0 < B`. With `n = xs.length` and
`k = (xs.toChunks B).length` chunks, it takes at most `7 * n + 113 * k + 17` instructions. The input
lies in `[I, I + n)` below the records, which are allocated from `A` and end before
`A + n + 7 * k + 2`. The task stack uses `[T, T + 2 * cap)` and the stack of finished subtrees
`[V, V + cap)`, where `cap` is at least `2 * ⌈log₂ k⌉ + 1`. No other memory changes. -/
theorem ofListCode_spec {w I A T V cap B : ℕ} {xs : List ℕ} {x : Data 29} (hB : 0 < B)
    (hIA : I + xs.length ≤ A) (hAT : A + xs.length + 7 * (xs.toChunks B).length + 2 ≤ T)
    (hcap : 2 * Nat.clog 2 (xs.toChunks B).length + 1 ≤ cap) (hTV : T + cap * 2 ≤ V)
    (hfit : Fits w (V + cap)) (hin : ∀ q (h : q < xs.length), x.mem (I + q) = xs[q])
    (hI : x.regs rIn = I) (hn : x.regs rN = xs.length) (hb : x.regs rB = B)
    (hF : x.regs rF = A) (hT : x.regs rTasks = T) (hV : x.regs rVals = V) :
    ∃ y, ExecWithin w ofListCode x y (7 * xs.length + 113 * (xs.toChunks B).length + 17) ∧
      y.regs rF ≤ A + xs.length + 7 * (xs.toChunks B).length + 2 ∧
      Encodes (y.regs rF) y.mem (y.regs rRoot) (ofList B xs) ∧
      ∀ b, b < A ∨ A + xs.length + 7 * (xs.toChunks B).length + 2 ≤ b ∧ b < T ∨
        T + cap * 2 ≤ b ∧ b < V ∨ V + cap ≤ b → y.mem b = x.mem b := by
  have f0 : Fits w 0 := hfit.of_le (by omega)
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  rcases eq_or_ne xs [] with rfl | hne
  · have hc : ([] : List ℕ).toChunks B = [] := List.eq_nil_of_length_eq_zero (by
      rw [List.length_toChunks hB]; exact Nat.div_eq_of_lt (by simp; omega))
    simp only [hc, List.length_nil] at hAT hcap hn ⊢
    have fA2 : Fits w (A + 2) := hfit.of_le (by omega)
    have fA1 : Fits w (A + 1) := hfit.of_le (by omega)
    unfold ofListCode
    wram_exec [hn, hb, hF, fA2, fA1, Nat.zero_div, Nat.zero_mod]
    refine ⟨by wram_simp; omega, ?_, fun b hb => by wram_simp⟩
    simp only [ofList, Nat.max_eq_right hB, hc, List.balancedFold_nil]
    wram_simp
    exact ⟨le_rfl, by simp, by simp⟩
  · set k := (xs.toChunks B).length with hk
    have hkpos : 0 < k := by
      rw [hk, List.length_toChunks hB]
      exact Nat.div_pos (by have := List.length_pos_iff.2 hne; omega) hB
    have hkn : k ≤ xs.length := length_toChunks_le hB xs
    have hkdef : xs.length / B + (if 0 < xs.length % B then 1 else 0) = k := by
      rw [chunks_eq hB, hk, List.length_toChunks hB]
    have hdiv : xs.length / B ≤ xs.length := Nat.div_le_self _ _
    have hmod : xs.length % B ≤ xs.length := Nat.mod_le _ _
    have fq : Fits w (xs.length / B) := hfit.of_le (by omega)
    have fr : Fits w (xs.length % B) := hfit.of_le (by omega)
    have fk : Fits w (xs.length / B + 1) := hfit.of_le (by split_ifs at hkdef <;> omega)
    unfold ofListCode
    wram_exec [hn, hb, fq, fr, fk]
    · have hk1 : xs.length / B + 1 = k := by simpa [*] using hkdef
      wram_call (build_spec (x := _) hB hne hIA hAT hcap hTV hfit hin (by wram_simp)
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp [hk1, hk])
        (by wram_simp [hI]) (by wram_simp [hn]) (by wram_simp [hb]) (by wram_simp [hF])
        (by wram_simp [hT]) (by wram_simp [hV])) with y ⟨hFy, he, hfr⟩
      exact ⟨by omega, by omega, he, fun b hb => by rw [hfr b hb]; rfl⟩
    · have hk1 : xs.length / B = k := by simpa [*] using hkdef
      wram_call (build_spec (x := _) hB hne hIA hAT hcap hTV hfit hin (by wram_simp)
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp [hk1, hk])
        (by wram_simp [hI]) (by wram_simp [hn]) (by wram_simp [hb]) (by wram_simp [hF])
        (by wram_simp [hT]) (by wram_simp [hV])) with y ⟨hFy, he, hfr⟩
      exact ⟨by omega, by omega, he, fun b hb => by rw [hfr b hb]; rfl⟩
    · split_ifs at hkdef; omega

/-- With at most one chunk per element, `ofListCode` takes at most `120 * n + 17` instructions and
allocates at most `8 * n + 2` words of records, for `n = xs.length`. -/
theorem ofListCode_linear_spec {w I A T V cap B : ℕ} {xs : List ℕ} {x : Data 29} (hB : 0 < B)
    (hIA : I + xs.length ≤ A) (hAT : A + 8 * xs.length + 2 ≤ T)
    (hcap : 2 * Nat.clog 2 xs.length + 1 ≤ cap) (hTV : T + cap * 2 ≤ V)
    (hfit : Fits w (V + cap)) (hin : ∀ q (h : q < xs.length), x.mem (I + q) = xs[q])
    (hI : x.regs rIn = I) (hn : x.regs rN = xs.length) (hb : x.regs rB = B)
    (hF : x.regs rF = A) (hT : x.regs rTasks = T) (hV : x.regs rVals = V) :
    ∃ y, ExecWithin w ofListCode x y (120 * xs.length + 17) ∧
      y.regs rF ≤ A + 8 * xs.length + 2 ∧
      Encodes (y.regs rF) y.mem (y.regs rRoot) (ofList B xs) ∧
      ∀ b, b < A ∨ A + 8 * xs.length + 2 ≤ b ∧ b < T ∨ T + cap * 2 ≤ b ∧ b < V ∨ V + cap ≤ b →
        y.mem b = x.mem b := by
  have hk := length_toChunks_le hB xs
  have hc := Nat.clog_mono_right 2 hk
  obtain ⟨y, hy, hFy, he, hfr⟩ := ofListCode_spec hB hIA (by omega) (by omega) hTV hfit hin hI hn
    hb hF hT hV
  exact ⟨y, hy.mono (by omega), by omega, he, fun b hb => hfr b (by omega)⟩

end Cslib.DataStructure.Rope.WordRAM
