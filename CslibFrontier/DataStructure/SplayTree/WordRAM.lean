/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.PointerMachine.Amortized
public import CslibFrontier.Computability.PointerMachine.WordRAM.NaturalSimulation

/-!
# Compiled standard word-RAM splay trees with amortized `O(log n)` instruction bounds

This module compiles `Cslib.DataStructure.SplayTree.PointerMachine.splayAccess` to a finite
standard word-RAM program (`splayAccessProgram`) via the natural-scalar compiler of
`Cslib.PointerMachine.WordRAM.Natural`.

Because `splayAccess` allocates zero heap records (`KeepsSize`), executes no scalar arithmetic
operations, stores no scalar fields, and tests only `<` (`Natural.Test.lt`):

* the compiler overhead is at most `7` word-RAM instructions per pointer-machine instruction,
  independent of the number of extra payload fields `extra` and extra registers `regs`
  (`Natural.overhead_le_of_no_create`);
* `Fits` is an exact step invariant of the compiled program, so word-width requirements depend
  only on the static heap frontier `nodeAddr L s.heap.length` and the stored/queried keys and
  payloads — never on the access-sequence length `xs.length`;
* sequential accesses execute directly on the same persistent word-RAM memory (`WordRAMAccessSeq`),
  writing only the next query key into `dataReg L 0` and restarting at `pc = 0` without
  re-encoding the heap.

Combining the compiled single-access bound (`≤ 252 * rotations + 147 ≤ 399 * splayCost`) with
Sleator and Tarjan's potential-method theorems yields amortized `O(log n)` standard word-RAM
instructions per access (Balance Theorem) and the Working Set bound in concrete word-RAM
instructions.

## Main definitions

* `splayAccessCode`, `splayAccessProgram`: assembled pointer-machine program and compiled standard
  word-RAM program for self-adjusting splay access.
* `WordRAMAccessSeq`: persistent-memory sequential execution of a standard word-RAM program across
  a list of query keys.

## Main results

* `splayAccess_correct`: single-access compiled standard word-RAM correctness with zero heap
  allocation, payload preservation, and instruction bound `k + 1 ≤ 252 * rotations + 147`
  (`≤ 399 * splayCost`).
* `splayAccessSeq_correct`: multi-access persistent-memory compiled word-RAM correctness and total
  instruction bound `totalSteps ≤ 252 * splaySeqRotations + 147 * xs.length ≤ 399 * splaySeqCost`.
* `splayAccessSeq_amortized_balance`: amortized `O(log n)` standard word-RAM instruction bound
  ([SleatorTarjan1985b], Section 2, Theorem 1, p. 659).
* `splayAccessSeq_amortized_working_set`: working-set bound in standard word-RAM instructions
  ([SleatorTarjan1985b], Section 2, Theorem 4, pp. 659–660).
* `splayAccessSeq_le_splayStrategy`: standard word-RAM instruction count bounded by `399` times
  `SplayTree.splayStrategy`'s `touchedCost` and `stepCost`.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), Sections 2–3, pp. 654–665, 1985.
-/

public section

namespace Cslib.DataStructure.SplayTree.WordRAM

open Cslib.PointerMachine SearchTree.PointerMachine
open Cslib.PointerMachine.WordRAM (nodeAddr regCount Repr Fits encodeState dataReg)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)

variable {extra regs : ℕ}

/-! ### Compiled Program and Persistent-Memory Sequence Semantics -/

/-- Assembled halting pointer-machine program for `splayAccess` over the natural scalar model. -/
@[expose] def splayAccessCode : List (Instr model (layout extra regs)) :=
  (PointerMachine.splayAccess (M := model) (extra := extra) (regs := regs) .lt).program

/-- Standard word-RAM program compiled from `splayAccessCode` using the natural scalar basis. -/
@[expose] def splayAccessProgram :
    Cslib.WordRAM.Program .standard (regCount (layout extra regs)) :=
  (scalars (layout extra regs)).compile (splayAccessCode (extra := extra) (regs := regs))

/-- Concrete persistent-memory sequential execution of a compiled standard word-RAM program `prog`
across a sequence of natural query keys `xs`: each query `x` is placed in `queryReg` on the
current word-RAM memory and registers, `prog` runs from `pc = 0` to a `.halt 0` state in `k₁ + 1`
instructions, and `total` sums all instruction counts (including each halt). -/
inductive WordRAMAccessSeq {r : ℕ} (w : ℕ) (queryReg : Fin r)
    (prog : Cslib.WordRAM.Program .standard r) :
    List ℕ → Cslib.WordRAM.Data r → Cslib.WordRAM.Data r → ℕ → Prop
  | nil (z : Cslib.WordRAM.Data r) : WordRAMAccessSeq w queryReg prog [] z z 0
  | cons {x : ℕ} {xs : List ℕ} {z z₁ z₂ : Cslib.WordRAM.Data r} {pc₁ k₁ k₂ : ℕ}
      (run : Cslib.WordRAM.Runs w prog ⟨0, z.set queryReg x⟩ ⟨pc₁, z₁⟩ k₁)
      (halt : Cslib.WordRAM.step w prog ⟨pc₁, z₁⟩ = .halt 0)
      (tail : WordRAMAccessSeq w queryReg prog xs z₁ z₂ k₂) :
      WordRAMAccessSeq w queryReg prog (x :: xs) z z₂ ((k₁ + 1) + k₂)

/-! ### Exact Word-Fit Preservation and Compilation from Arbitrary `Repr` -/

private theorem fits_effect_of_clean {w : ℕ} {i : Instr model (layout extra regs)}
    {x : State model (layout extra regs)}
    (hclean : (∀ r, i ≠ .create r) ∧ (∀ o d a b, i ≠ .op o d a b) ∧
      (∀ f b s, i ≠ .storeData f b s))
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    Fits (scalars (layout extra regs)).encode w (i.effect x) := by
  cases i with
  | create r => exact (hclean.1 r rfl).elim
  | op o d a b => exact (hclean.2.1 o d a b rfl).elim
  | storeData f b s => exact (hclean.2.2 f b s rfl).elim
  | null _ | movePtr _ _ | goto _ | ifPtrEq _ _ _ | ifTest _ _ _ _ | halt =>
    exact ⟨hfit.free, hfit.data, hfit.heapData⟩
  | moveData s s' =>
    refine ⟨hfit.free, fun r => ?_, hfit.heapData⟩
    simp only [Instr.effect, State.setData, Function.update_apply]
    split_ifs <;> exact hfit.data _
  | loadPtr r f base =>
    simp only [Instr.effect]
    cases x.deref base <;> exact ⟨hfit.free, hfit.data, hfit.heapData⟩
  | loadData s f base =>
    simp only [Instr.effect]
    cases hd : x.deref base with
    | none => exact ⟨hfit.free, hfit.data, hfit.heapData⟩
    | some n =>
      obtain ⟨_, -, ha⟩ := State.deref_eq_some.mp hd
      refine ⟨hfit.free, fun r => ?_, hfit.heapData⟩
      simp only [Option.elim_some, State.setData, Function.update_apply]
      split_ifs
      · exact hfit.heapData n (List.mem_of_getElem? ha) f
      · exact hfit.data r
  | storePtr f base r =>
    refine ⟨by simpa [Instr.effect] using hfit.free, by simpa [Instr.effect] using hfit.data,
      fun n hn g => ?_⟩
    rcases State.mem_heap_modify hn with hm | ⟨m, hm, rfl⟩
    · exact hfit.heapData n hm g
    · exact hfit.heapData m hm g

private theorem fits_runs_splayAccess {w n : ℕ} {x y : State model (layout extra regs)}
    (hr : Runs (splayAccessCode (extra := extra) (regs := regs)) x y n)
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    Fits (scalars (layout extra regs)).encode w y := by
  induction hr with
  | refl => exact hfit
  | tail s _ _ _ hstep ih =>
    obtain ⟨i, hi, -, rfl⟩ := step_eq_some_iff.mp hstep
    have hclean := PointerMachine.mem_splayAccess_program (M := model) .lt
      (List.mem_of_getElem? hi)
    have h := fits_effect_of_clean ⟨hclean.1, hclean.2.1, hclean.2.2.1⟩ ih
    exact ⟨h.free, h.data, h.heapData⟩

private theorem le_foldr_max {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ l.foldr (fun y acc => max (f y) acc) 1 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

private theorem step_compile_halt {w pc : ℕ} {code : List (Instr model (layout extra regs))}
    {x : State model (layout extra regs)}
    {z : Cslib.WordRAM.Data (regCount (layout extra regs))}
    (hh : code[pc]? = some .halt)
    (hzr : Repr (scalars (layout extra regs)).encode x z) :
    Cslib.WordRAM.step w ((scalars (layout extra regs)).compile code)
      ⟨(scalars (layout extra regs)).blockSize code * pc, z⟩ = .halt 0 := by
  let S := scalars (layout extra regs)
  have hlen : ∀ (p : ℕ) (i : Instr model (layout extra regs)), i ∈ code →
      (S.block (S.blockSize code) p i).length = S.blockSize code := by
    intro p i hi
    have hb : (S.effect i).size + 2 ≤ S.blockSize code :=
      le_foldr_max (fun j => (S.effect j).size + 2) hi
    have hr : (S.rawBlock (S.blockSize code) p i).length ≤ S.blockSize code := by
      cases i <;> simp only [Cslib.PointerMachine.WordRAM.Scalars.rawBlock, List.length_append,
        Cslib.WordRAM.Code.length_assemble, List.length_cons, List.length_nil] <;> omega
    simp only [Cslib.PointerMachine.WordRAM.Scalars.block, List.length_append,
      List.length_replicate]
    omega
  have hcont : (S.compile code).Contains (S.blockSize code * pc)
      [.halt (Cslib.PointerMachine.WordRAM.zeroReg _)] := by
    have hstart := Cslib.WordRAM.Program.Contains.self (S.compile code)
    change (S.compile code).Contains 0
      (Cslib.Program.compileBlocks (S.block (S.blockSize code)) 0 code) at hstart
    simpa only [Nat.zero_add, Cslib.PointerMachine.WordRAM.Scalars.rawBlock] using
      (hstart.block (fun p _ hi => hlen p _ hi) hh).append_left
  simpa only [hzr.zero] using
    (Cslib.WordRAM.step_halt (w := w) (s := ⟨S.blockSize code * pc, z⟩) hcont.head)

private theorem executes_splayAccess_compile {w time : ℕ}
    {s t : State model (layout extra regs)}
    {y : Cslib.WordRAM.Data (regCount (layout extra regs))}
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (exec : Executes (splayAccessCode (extra := extra) (regs := regs)) s t time) :
    let S := scalars (layout extra regs)
    ∃ z k, k + 1 ≤ 7 * time ∧
      Cslib.WordRAM.Runs w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨S.blockSize splayAccessCode * s.pc, y⟩
        ⟨S.blockSize splayAccessCode * t.pc, z⟩ k ∧
      Repr S.encode t z ∧
      Cslib.WordRAM.step w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨S.blockSize splayAccessCode * t.pc, z⟩ = .halt 0 ∧
      t.Valid ∧ Fits S.encode w t := by
  let S := scalars (layout extra regs)
  obtain ⟨n, hr, hh, rfl⟩ := exec
  have hsafe : ∀ z m, Runs splayAccessCode s z m → m < n →
      ∀ i, splayAccessCode[z.pc]? = some i → S.Safe w z i := by
    intro z _ _ _ i hi
    have hclean := PointerMachine.mem_splayAccess_program (M := model) .lt
      (List.mem_of_getElem? hi)
    cases i with
    | op o d a b => exact (hclean.2.1 o d a b rfl).elim
    | ifTest p a b l =>
      obtain rfl := hclean.2.2.2 p a b l rfl
      trivial
    | _ => trivial
  obtain ⟨z, k, hk, hrun, hzr⟩ := S.runs_compile valid repr hr
    (fun z _ hz _ => fits_runs_splayAccess hz fit) hsafe
  have hov : S.overhead splayAccessCode ≤ 7 :=
    Cslib.PointerMachine.WordRAM.Natural.overhead_le_of_no_create splayAccessCode
      (fun r h => (PointerMachine.mem_splayAccess_program (M := model) .lt h).1 r rfl)
  have hcost : k + 1 ≤ 7 * (n + 1) := by
    have : S.overhead splayAccessCode * n ≤ 7 * n := Nat.mul_le_mul_right n hov
    omega
  exact ⟨z, k, hcost, hrun, hzr, step_compile_halt hh hzr, hr.valid valid,
    fits_runs_splayAccess hr fit⟩

/-! ### Compiled Single-Access and Amortized Multi-Access Theorems -/

/-- **Compiled standard word-RAM splay access**: executes `splayAccessProgram` from any valid
word-RAM representation `Repr S.encode s y` with `Fits S.encode w s` (for example
`y = encodeState S.encode s` via `repr_encodeState`). Allocates zero heap records, preserves all
node payloads and `Fits`, matches `SplayTree.splay` identically on keys, and halts in at most
`252 * rotations + 147 ≤ 399 * splayCost` standard word-RAM instructions (including halt). -/
theorem splayAccess_correct {w : ℕ}
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) (pc : s.pc = 0) :
    let S := scalars (layout extra regs)
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (k : ℕ),
      PointerMachine.SplayAccessResult s t tree result ∧
      k + 1 ≤ 252 * (SplayTree.splay (s.data 0) (keys tree)).rotations + 147 ∧
      k + 1 ≤ 399 * SplayTree.splayCost (SplayTree.splay (s.data 0) (keys tree)) ∧
      Cslib.WordRAM.Runs w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨0, y⟩ ⟨S.blockSize splayAccessCode * t.pc, z⟩ k ∧
      Cslib.WordRAM.step w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨S.blockSize splayAccessCode * t.pc, z⟩ = .halt 0 ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t := by
  obtain ⟨t, result, time, exec, hrot, hcost, res⟩ :=
    PointerMachine.splayAccess_executes (M := model) .lt (fun _ _ => rfl) s tree rep distinct
      topReg pc
  obtain ⟨z, k, hk, hrun, hzr, hhalt, htvalid, htfit⟩ :=
    executes_splayAccess_compile valid repr fit exec
  refine ⟨t, result, z, k, res, by omega, by omega, ?_, hhalt, hzr, htvalid, htfit⟩
  simpa only [pc, Nat.mul_zero] using hrun

private theorem fits_setData_query {w : ℕ} {s : State model (layout extra regs)} {x : ℕ}
    (fit : Fits (scalars (layout extra regs)).encode w s) (hx : Cslib.WordRAM.Fits w x) :
    Fits (scalars (layout extra regs)).encode w { s.setData 0 x with pc := 0 } where
  free := fit.free
  data r := by
    simp only [State.setData, Function.update_apply]
    split_ifs
    · exact hx
    · exact fit.data r
  heapData := fit.heapData

private theorem valid_setData_query {s : State model (layout extra regs)} {x : ℕ}
    (hv : s.Valid) : ({ s.setData 0 x with pc := 0 } : State model (layout extra regs)).Valid :=
  ⟨hv.1, hv.2⟩

/-- Compile any concrete pointer-machine `AccessSeqExec` of `splayAccessCode` into a
persistent-memory `WordRAMAccessSeq` of `splayAccessProgram` with at most `7x` instruction
overhead, without re-encoding the heap between accesses. -/
private theorem compile_accessSeq {w totalTime : ℕ} {xs : List model.Value}
    {s t : State model (layout extra regs)}
    {y : Cslib.WordRAM.Data (regCount (layout extra regs))}
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (hseq : PointerMachine.AccessSeqExec (splayAccessCode (extra := extra) (regs := regs))
      xs s t totalTime) :
    ∃ z totalSteps,
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      totalSteps ≤ 7 * totalTime ∧
      Repr (scalars (layout extra regs)).encode t z := by
  match xs, hseq with
  | [], .nil _ => exact ⟨y, 0, .nil y, le_rfl, repr⟩
  | x :: xs, .cons head tail =>
    have hReprIn : Repr (scalars (layout extra regs)).encode { s.setData 0 x with pc := 0 }
        (y.set (dataReg (layout extra regs) 0) x) :=
      (repr.setData 0 x).with_pc 0
    have hxFit : Cslib.WordRAM.Fits w x := hxsFit x List.mem_cons_self
    obtain ⟨z₁, k₁, hk₁, hrun₁, hzr₁, hhalt₁, hv₁, hfit₁⟩ :=
      executes_splayAccess_compile (valid_setData_query valid) hReprIn
        (fits_setData_query fit hxFit) head
    obtain ⟨z₂, k₂, hseq₂, hk₂, hzr₂⟩ :=
      compile_accessSeq hv₁ hzr₁ hfit₁ (fun q hq => hxsFit q (List.mem_cons_of_mem x hq)) tail
    refine ⟨z₂, (k₁ + 1) + k₂, .cons ?_ hhalt₁ hseq₂, by omega, hzr₂⟩
    simpa only [Nat.mul_zero] using hrun₁

/-- **Multi-access persistent-memory standard word-RAM splay tree**: executes `splayAccessProgram`
sequentially across `xs` on the same word-RAM memory without heap allocation or re-encoding, under
word width `w` fitting only the initial state (`Fits S.encode w s`) and the query keys
(`∀ x ∈ xs, Fits w x`), with no dependence on `xs.length`. Total standard word-RAM instructions
(including every halt) are at most
`252 * splaySeqRotations + 147 * xs.length ≤ 399 * splaySeqCost`. -/
theorem splayAccessSeq_correct {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      totalSteps ≤ 252 * SplayTree.splaySeqRotations xs (keys tree) + 147 * xs.length ∧
      totalSteps ≤ 399 * SplayTree.splaySeqCost xs (keys tree) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, totalTime, hseq, hrot, hcost, hres⟩ :=
    PointerMachine.splayAccessSeq_correct (M := model) .lt (fun _ _ => rfl) xs s tree rep distinct
      topReg
  obtain ⟨z, totalSteps, hwram, hsteps, hzr⟩ :=
    compile_accessSeq valid repr fit hxsFit hseq
  exact ⟨t, result, z, totalSteps, hwram, by omega, by omega, hres, hzr⟩

/-- **Balance Theorem on the Standard Word-RAM** ([SleatorTarjan1985b], Section 2, Theorem 1,
p. 659): on any nonempty `Ordered` linked tree of `n = (elements (keys tree)).card` keys and any
sequence `xs` of `m = xs.length` word-fitting queries (present or absent), `splayAccessProgram`
runs on persistent word-RAM memory with zero heap allocation in at most
`399 * ((3m + n) log₂ n + m)` total standard word-RAM instructions — amortized `O(log n)`
word-RAM instructions per access. -/
theorem splayAccessSeq_amortized_balance {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree)) (hne : tree ≠ .nil) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      (totalSteps : ℝ) ≤ 399 * ((3 * (xs.length : ℝ) + (SearchTree.elements (keys tree)).card) *
        Real.logb 2 (SearchTree.elements (keys tree)).card + xs.length) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit hxsFit rep distinct topReg
  have hne' : keys tree ≠ .nil := by cases tree <;> simp_all [keys, BinaryTree.map]
  have hbal := SplayTree.splaySeqCost_le_balance xs hord hne'
  have hcast : (totalSteps : ℝ) ≤ 399 * (SplayTree.splaySeqCost xs (keys tree) : ℝ) := by
    exact_mod_cast hcost
  exact ⟨t, result, z, totalSteps, hseq, by linarith, hres, hzr⟩

/-- **Working Set Theorem on the Standard Word-RAM** ([SleatorTarjan1985b], Section 2, Theorem 4,
pp. 659–660): for any `Ordered` linked tree and sequence `xs` of accesses to present keys,
`splayAccessProgram` executes in at most
`399 * (4m + 6 ∑ⱼ log₂(t(j) + 1) + n (1 + 2 log₂ n))` total standard word-RAM instructions. -/
theorem splayAccessSeq_amortized_working_set {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      (totalSteps : ℝ) ≤ 399 * (4 * (xs.length : ℝ) +
        6 * ((SplayTree.workingSetNumbers xs).map fun k : ℕ => Real.logb 2 ((k : ℝ) + 1)).sum +
        (SearchTree.elements (keys tree)).card *
          (1 + 2 * Real.logb 2 (SearchTree.elements (keys tree)).card)) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit hxsFit rep distinct topReg
  have hws := SplayTree.splaySeqCost_le_working_set xs hord hxs
  have hcast : (totalSteps : ℝ) ≤ 399 * (SplayTree.splaySeqCost xs (keys tree) : ℝ) := by
    exact_mod_cast hcost
  exact ⟨t, result, z, totalSteps, hseq, by linarith, hres, hzr⟩

/-- **Standard Word-RAM vs `SplayTree.BSTModel`**: for any `Ordered` linked tree and present
access sequence `xs`, `splayAccessProgram` produces the exact final tree of
`SplayTree.splayStrategy` in at most `399` times its `touchedCost` and `stepCost`. -/
theorem splayAccessSeq_le_splayStrategy {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      keys result = (SplayTree.splayStrategy.execute hord hxs).finalTree ∧
      totalSteps ≤ 399 * (SplayTree.splayStrategy.execute hord hxs).touchedCost ∧
      totalSteps ≤ 399 * (SplayTree.splayStrategy.execute hord hxs).stepCost ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit hxsFit rep distinct topReg
  have hfin := SplayTree.splayStrategy_finalTree hord hxs
  have htouch := SplayTree.splaySeqCost_le_splayStrategy_touchedCost hord hxs
  have hstep := SplayTree.splaySeqCost_le_splayStrategy_stepCost hord hxs
  exact ⟨t, result, z, totalSteps, hseq, hres.keys_eq.trans hfin.symm,
    hcost.trans (Nat.mul_le_mul_left 399 htouch),
    hcost.trans (Nat.mul_le_mul_left 399 hstep), hres, hzr⟩

end Cslib.DataStructure.SplayTree.WordRAM
