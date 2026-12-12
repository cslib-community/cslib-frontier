/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Defs
public import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Pass

/-!
# Correctness, instruction counts, and backend agreement for local-address merge sort

Defines the top-level structured local-address sorter `code` and its interleaved standard Word-RAM
program `wordRAMProgram`, proves static address-arithmetic and fixed-offset invariants, and
establishes stability, exact instruction bounds, and output agreement across both compiled backends
(the packed pointer machine and the 20-register standard Word RAM).

## Main definitions

* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.code`: structured local-address merge sort program.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.wordRAMProgram`: lowered 20-register Word-RAM
  program on interleaved index/reference buffers.

## Main results

* `wordRAM_address_arithmetic`, `wordRAM_offsets`: fixed-offset address arithmetic in
  `wordRAMProgram`.
* `code_exec`: `19 * N * L + 24 * N + 26 * L - 9` structured instruction bound (`L = Nat.clog 2 N`).
* `pointer_sorts`, `pointer_sorts_short`, `pointer_sorts_two`, `pointer_sorts_small`,
  `pointer_exec_small`: stable permutation output and instruction counts on the packed pointer
  machine.
* `wordRAM_sorts`, `wordRAM_executes`, `wordRAM_sorts_small`: stable permutation output and
  instruction counts on the interleaved standard Word RAM.
* `packed_backends_agree`: the Word-RAM and pointer-machine backends return the identical numeric
  permutation.

## Implementation notes

The internal implementation stack (`Local.Pass`, layered over `Local.Merge` and `Local.Simulation`)
is imported privately so only the public programs and theorems enter the exported interface. All
backend sorting results follow from three lockstep theorems (`localCode_both`, `shortCode_both`,
`twoCode_both`) over `BothWithin`, avoiding duplicate correctness proofs between the pointer
machine and the flat Word RAM.
-/

public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef

open Cslib.WordRAM (BinOp Fits Instr Next Runs step_halt)
open Cslib.WordRAM.Local
open Internal
open scoped Internal

/-! ### Top-level programs and static Word-RAM invariants -/

/-- Sort references by key and return the numeric permutation buffer in `resultReg`. -/
def code : Program.Code (Op model 8 11) (Test model 8 11) :=
  .branch (less two len)
    (initEntries ▷ copyScalar width one ▷ .loop (less width len) mergePass)
    (.branch (less one len) sortTwo
      (.branch (less zero len) (instr (.storeData src zero)) .skip))

/-- Standard word-RAM code for the sorter on interleaved index/reference buffers.
The halt returns the base address of the active permutation buffer. -/
def wordRAMProgram : Cslib.WordRAM.Program .standard 20 :=
  (lowerWordCode code).program (ptrReg resultReg)

private def localArithmetic (i : Instr .standard 20) : Bool :=
  match i with
  | .op (.alu (.bin op) dst args) =>
    let args : Fin 2 → Fin 20 := args
    if dst.val < 8 ∨ dst = fieldAddr then
      decide ((op = .add ∨ op = .sub) ∧ (args 0).val < 8 ∧
        (args 1 = scalarReg one ∨ args 1 = scalarReg two))
    else
      decide (8 ≤ (args 0).val ∧ (args 0).val < 19 ∧
        8 ≤ (args 1).val ∧ (args 1).val < 19)
  | .op (.alu .width _ _) => false
  | _ => true

/-- All arithmetic that produces an address uses a cursor and one of the two fixed
offset registers. The other arithmetic uses only scalar operands. -/
theorem wordRAM_address_arithmetic {op : BinOp} {d a b : Fin 20}
    (h : Instr.op (Cslib.WordRAM.Op.bin op d a b) ∈ wordRAMProgram)
    (hd : d.val < 8 ∨ d.val = 19) :
    (op = .add ∨ op = .sub) ∧ a.val < 8 ∧ (b.val = 9 ∨ b.val = 18) := by
  have check : wordRAMProgram.all localArithmetic = true := by decide
  have hl := List.all_eq_true.mp check _ h
  have hd' : d.val < 8 ∨ d = fieldAddr := hd.imp_right fun he => Fin.ext he
  simp only [localArithmetic, Cslib.WordRAM.Op.bin, ite_eq_left hd', decide_eq_true_eq] at hl
  obtain ⟨ho, ha, hb⟩ := hl
  exact ⟨ho, ha, hb.imp (congrArg Fin.val) (congrArg Fin.val)⟩

private def destination : Cslib.WordRAM.Op .standard 20 → Option (Fin 20)
  | .const d _ | .copy d _ | .load d _ | .alu _ d _ => some d
  | .store _ _ => none

private theorem eval_keeps_register {w : ℕ} {x y : WordData}
    {o : Cslib.WordRAM.Op .standard 20} {i : Fin 20}
    (h : o.eval w x = some y) (hi : destination o ≠ some i) : y.regs i = x.regs i := by
  cases o with
  | const =>
    obtain ⟨_, rfl⟩ := Cslib.WordRAM.Data.put_eq_some.mp h
    simp only [destination] at hi
    exact Function.update_of_ne (fun h => hi (congrArg some h.symm)) _ _
  | alu =>
    obtain ⟨_, _, _, rfl⟩ := Cslib.WordRAM.Op.eval_alu_eq_some.mp h
    simp only [destination] at hi
    exact Function.update_of_ne (fun h => hi (congrArg some h.symm)) _ _
  | copy | load =>
    cases h
    simp only [destination] at hi
    exact Function.update_of_ne (fun h => hi (congrArg some h.symm)) _ _
  | store =>
    cases h
    rfl

private theorem step_offsets {w : ℕ} {x y : Cslib.WordRAM.State 20}
    (h : Next w wordRAMProgram x y) (i : Fin 20)
    (hi : i = scalarReg one ∨ i = scalarReg two) : y.data.regs i = x.data.regs i := by
  let keeps (i : Fin 20) : Instr .standard 20 → Bool
    | .op op => decide (destination op ≠ some i)
    | _ => true
  have check : wordRAMProgram.all (keeps i) = true := by
    rcases hi with rfl | rfl <;> decide
  unfold Next Cslib.WordRAM.step at h
  split at h
  · cases h
  · next o ho =>
    have hold := List.all_eq_true.mp check _ (List.mem_of_getElem? ho)
    split at h
    · next z hz =>
      cases h
      exact eval_keeps_register hz (of_decide_eq_true hold)
    · cases h
  all_goals first | (cases h; rfl) | cases h

/-- A run from the prepared input preserves the two fixed address offsets. -/
theorem wordRAM_offsets {w t : ℕ} {keys : List ℕ} {y : Cslib.WordRAM.State 20}
    (h : Runs w wordRAMProgram (wordRAMInput keys) y t) :
    y.data.regs 9 = 1 ∧ y.data.regs 18 = 2 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ _ _ _ hs ih =>
    exact ⟨(step_offsets hs 9 (Or.inl rfl)).trans ih.1,
      (step_offsets hs 18 (Or.inr rfl)).trans ih.2⟩

private theorem wordRAM_finish {w t : ℕ} {keys : List ℕ} {y : WordData}
    (he : Cslib.WordRAM.Exec w (lowerWordCode code) (wordRAMInput keys).data y t) :
    ∃ z : Cslib.WordRAM.State 20, z.data = y ∧
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) z t ∧
      Cslib.WordRAM.step w wordRAMProgram z = .halt (z.data.regs wordRAMResultReg) := by
  let z : Cslib.WordRAM.State 20 := ⟨0 + (lowerWordCode code).size, y⟩
  have hr : Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) z t :=
    he.runs (Cslib.WordRAM.Program.Contains.self wordRAMProgram).append_left
  refine ⟨z, rfl, hr, step_halt ?_⟩
  simp [z, wordRAMProgram, Cslib.WordRAM.Code.program, wordRAMResultReg, resultReg, ptrReg]

/-! ### Unified lockstep execution for general and small inputs -/

private structure LocalOutputReadback (keys : List ℕ)
    (y : MachineState (3 * keys.length)) (base : Fin (3 * keys.length)) : Prop where
  addr_eq : y.addr resultReg = some base
  base_lo : keys.length ≤ base.val
  room : base.val + (permutation y).length ≤ 3 * keys.length
  values : ∀ i (hi : i < (permutation y).length) (h3 : base.val + i < 3 * keys.length),
    y.values ⟨base.val + i, h3⟩ = (permutation y)[i]

private theorem localCode_both (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y, BothWithin keys.length code (inputState keys) y
        (19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
          26 * Nat.clog 2 keys.length - 9)
        (22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
          26 * Nat.clog 2 keys.length - 9) ∧
      (permutation y).Perm (List.range keys.length) ∧
      (permutation y).Pairwise (StableKeyOrder keys) ∧
      ∃ base : Fin (3 * keys.length), LocalOutputReadback keys y base := by
  -- Phase 1: initialize the primary buffer and set `width := 1 = 2 ^ 0`.
  let x := inputState keys
  have hnpos : 0 < keys.length := by omega
  obtain ⟨a, ha, harest, hi⟩ := initEntries_both keys hnpos
  let b := (Op.copyData width one).eval a
  have hb := both_copyData width one a
  have hsc (i : Fin 11) (h₁ : i ≠ width) (h₂ : i ≠ remain) (h₃ : i ≠ lvalue) :
      b.scalars i = x.scalars i :=
    (Function.update_of_ne h₁ _ _ : b.scalars i = a.scalars i).trans (hi.scalars i h₂ h₃)
  have hz : b.scalars zero = 0 := hsc zero (by decide) (by decide) (by decide)
  have ho : b.scalars one = 1 := hsc one (by decide) (by decide) (by decide)
  have ht2 : b.scalars two = 2 := hsc two (by decide) (by decide) (by decide)
  have hl : b.scalars len = keys.length := hsc len (by decide) (by decide) (by decide)
  have hw : b.scalars width = 2 ^ (0 : ℕ) := by
    simp only [b, Op.eval, Function.update_self, pow_zero]
    exact hi.scalars one (by decide) (by decide)
  have hs : localPos (b.addr src) = keys.length := by
    change localPos (a.addr src) = _
    rw [hi.src]
    simp [inputState, hnpos, localPos]
  have hd : localPos (b.addr dst) = 2 * keys.length := by
    change localPos (a.addr dst) = _
    rw [hi.dst]
    simp [inputState, hnpos, localPos, resultReg, dst]
  have hbmodel : LocalSortContents keys b :=
    ⟨hi.keys_eq, Or.inl ⟨hs, hd⟩, ⟨List.range keys.length, fun j hj => by
      simp only [List.length_range] at hj
      refine ⟨⟨keys.length + j, by omega⟩, ⟨j, by omega⟩, by rw [hs], by simp,
        hi.values ⟨j, hj⟩ (by simp [harest, hj]), hi.refs ⟨j, hj⟩ (by simp [harest, hj])⟩,
      .refl _, by
        rw [hw, pow_zero]
        exact stableRuns_range keys⟩⟩
  -- Phase 2: execute the outer run-doubling loop until `keys.length ≤ width`.
  obtain ⟨y, hy, hf, hlarge⟩ := outer_both hbmodel hl hz ho ht2 hw
  obtain ⟨indices, he, hperm, hord⟩ := hf.entries
  have hlen : indices.length = keys.length := by simpa using hperm.length_eq
  have hfinal := localEntries_permutation hnpos he hlen
  have hbuf := hf.buffers
  have hsrcLt : localPos (y.addr src) < 3 * keys.length := by
    unfold LocalBuffers at hbuf
    omega
  obtain ⟨base, hbase, hbval⟩ := localPos_some hsrcLt
  have hlo : keys.length ≤ base.val := by
    rw [hbval]
    unfold LocalBuffers at hbuf
    omega
  have hroom : base.val + keys.length ≤ 3 * keys.length := by
    rw [hbval]
    unfold LocalBuffers at hbuf
    omega
  -- Phase 3: assemble the instruction bounds and buffer readback witness.
  have hbranch : x.scalars two < x.scalars len := hn
  have hcode : BothWithin keys.length code x y
      (8 * keys.length + 3 + (1 + outerBudget 19 keys.length 0) + 1)
      (9 * keys.length + 3 + (1 + outerBudget 22 keys.length 0) + 1) :=
    BothWithin.branch_pos hbranch (ha.seq (hb.seq hy))
  refine ⟨y, hcode.mono ?_ ?_, hfinal ▸ hperm, hfinal ▸ hord.finish (hlen.le.trans hlarge),
    base, hbase, hlo, by
      rw [hfinal, hlen]
      exact hroom, ?_⟩
  · unfold outerBudget
    simp only [Nat.sub_zero, pow_zero, Nat.div_one, Nat.mul_add]
    rw [Nat.mul_comm (Nat.clog 2 keys.length) (19 * keys.length),
      Nat.mul_comm (Nat.clog 2 keys.length) 26]
    omega
  · unfold outerBudget
    simp only [Nat.sub_zero, pow_zero, Nat.div_one, Nat.mul_add]
    rw [Nat.mul_comm (Nat.clog 2 keys.length) (22 * keys.length),
      Nat.mul_comm (Nat.clog 2 keys.length) 26]
    omega
  · intro i hi' h3
    simp only [hfinal] at hi' ⊢
    obtain ⟨a, k, ha, hk, hv, _⟩ := he i hi'
    rw [← hbval] at ha
    have hfin : (⟨base.val + i, h3⟩ : Fin (3 * keys.length)) = a := Fin.ext ha.symm
    rw [hfin, hv, hk]

private theorem shortCode_both (keys : List ℕ) (hn : keys.length ≤ 1) :
    ∃ y, BothWithin keys.length code (inputState keys) y 6 6 ∧
      permutation y = List.range keys.length ∧
      ∀ _ : 0 < keys.length, ∃ base : Fin (3 * keys.length),
        y.addr resultReg = some base ∧ keys.length ≤ base.val ∧
        base.val + keys.length ≤ 3 * keys.length ∧
        ∀ i (hi : i < keys.length), y.values ⟨base.val + i, by omega⟩ = i := by
  let x := inputState keys
  have ht : ¬x.scalars two < x.scalars len := by
    change ¬2 < keys.length
    omega
  have ho : ¬x.scalars one < x.scalars len := by
    change ¬1 < keys.length
    omega
  by_cases hz : 0 < keys.length
  · have hlen1 : keys.length = 1 := by omega
    let base : Fin (3 * keys.length) := ⟨keys.length, by omega⟩
    have hsrc : x.addr src = some base := by
      simp [x, inputState, hz, base, resultReg]
    let y := (Op.storeData src zero).eval x
    have hpos : x.scalars zero < x.scalars len := hz
    have hcode : BothWithin keys.length code x y 6 6 :=
      BothWithin.branch_neg ht (BothWithin.branch_neg ho
        (BothWithin.branch_pos hpos (both_storeData src zero x hsrc)))
    refine ⟨y, hcode, ?_, fun _ => ⟨base, by simp [y, Op.eval, hsrc],
      by simp [base], by
        simp only [base]
        omega, fun i hi => ?_⟩⟩
    · cases keys with
      | nil => simp at hlen1
      | cons a as =>
        obtain rfl : as = [] := by simpa using hlen1
        simp (config := { decide := true }) [y, x, Op.eval, inputState, permutation]
    · obtain rfl : i = 0 := by omega
      simp only [y, Op.eval, hsrc, Option.elim_some, Function.update_self, Nat.add_zero]
      rfl
  · have hzero : keys.length = 0 := by omega
    have hnpos : ¬x.scalars zero < x.scalars len := hz
    have hcode : BothWithin keys.length code x x 6 6 :=
      BothWithin.branch_neg ht (BothWithin.branch_neg ho
        (BothWithin.branch_neg hnpos BothWithin.skip))
    exact ⟨x, hcode, by cases ha : x.addr resultReg <;> simp [permutation, hzero, ha],
      fun hp => (hz hp).elim⟩

private theorem twoCode_both (a b : ℕ) :
    ∃ y, BothWithin 2 code (inputState [a, b]) y 12 12 ∧
      (permutation y).Perm (List.range 2) ∧ (permutation y).Pairwise (StableKeyOrder [a, b]) ∧
      y.addr resultReg = some ⟨2, by decide⟩ ∧
      ∀ i (hi : i < (permutation y).length) (h6 : 2 + i < 6),
        y.values ⟨2 + i, h6⟩ = (permutation y)[i] := by
  -- Phase 1: load both keys into `lvalue` and `rvalue` and prepare the write helper.
  let x : MachineState 6 := inputState [a, b]
  let v := (Op.loadData lvalue key).eval x
  let w := (Op.move .next key key).eval v
  let z := (Op.loadData rvalue key).eval w
  let s := (Op.copyAddr out src).eval z
  have hprefix (q : SortCode) {y : MachineState 6} {l r : ℕ} (h : BothWithin 2 q s y l r) :
      BothWithin 2 (instr (.loadData lvalue key) ▷ next key ▷
        instr (.loadData rvalue key) ▷ copyRef out src ▷ q) x y (1 + (1 + (1 + (1 + l))))
          (1 + (1 + (1 + (1 + r)))) :=
    (both_loadData (n := 2) lvalue key x (a := ⟨0, by decide⟩) rfl).seq
      ((both_next (n := 2) key v (a := ⟨0, by decide⟩) rfl ⟨by decide, rfl⟩).seq
        ((both_loadData (n := 2) rvalue key w (a := ⟨1, by decide⟩) rfl).seq
          ((both_copyAddr (n := 2) out src z).seq h)))
  let writes (i j : Fin 11) := instr (.storeData out i) ▷ next out ▷ instr (.storeData out j)
  have put (i j : Fin 11) :
      ∃ y, BothWithin 2 (writes i j) s y 3 3 ∧ permutation y = [s.scalars i, s.scalars j] ∧
        y.addr resultReg = some ⟨2, by decide⟩ ∧
        y.values ⟨2, by decide⟩ = s.scalars i ∧ y.values ⟨3, by decide⟩ = s.scalars j := by
    let t := (Op.storeData out i).eval s
    let u := (Op.move .next out out).eval t
    let y := (Op.storeData out j).eval u
    have hbw : BothWithin 2 (writes i j) s y 3 3 :=
      (both_storeData (n := 2) out i s (a := ⟨2, by decide⟩) rfl).seq
        ((both_next (n := 2) out t (a := ⟨2, by decide⟩) rfl ⟨by decide, rfl⟩).seq
          (both_storeData (n := 2) out j u (a := ⟨3, by decide⟩) rfl))
    exact ⟨y, hbw, rfl, rfl, rfl, rfl⟩
  have finish {y : MachineState 6} (h : BothWithin 2 sortTwo x y 9 9) :
      BothWithin 2 code x y 12 12 := by
    have hnot2 : ¬(2 : ℕ) < 2 := by decide
    have hlt2 : (1 : ℕ) < 2 := by decide
    exact BothWithin.branch_neg hnot2 (BothWithin.branch_pos hlt2 h)
  have hs1 : s.scalars one = 1 := rfl
  have hs0 : s.scalars zero = 0 := rfl
  -- Phase 2: split on `b < a` to emit either `[1, 0]` or `[0, 1]`.
  by_cases hab : b < a
  · obtain ⟨y, hy, hp, hres, hv0, hv1⟩ := put one zero
    have hcmp : s.scalars rvalue < s.scalars lvalue := hab
    have hsort : BothWithin 2 sortTwo x y 8 8 := by
      unfold sortTwo
      have hb := BothWithin.branch_pos (neg := writes zero one) hcmp hy
      exact hprefix _ hb
    refine ⟨y, finish (hsort.mono (by decide) (by decide)), ?_, ?_, hres, ?_⟩
    · rw [hp, hs1, hs0]
      exact List.Perm.swap 0 1 []
    · rw [hp, hs1, hs0]
      simp [StableKeyOrder, hab]
    · intro i hi h6
      simp only [hp] at hi ⊢
      match i with
      | 0 => exact hv0
      | 1 => exact hv1
  · obtain ⟨y, hy, hp, hres, hv0, hv1⟩ := put zero one
    have hcmp : ¬s.scalars rvalue < s.scalars lvalue := hab
    have hsort : BothWithin 2 sortTwo x y 9 9 := by
      unfold sortTwo
      have hb := BothWithin.branch_neg (pos := writes one zero) hcmp hy
      exact hprefix _ hb
    refine ⟨y, finish hsort, ?_, ?_, hres, ?_⟩
    · rw [hp, hs1, hs0]
      rfl
    · rw [hp, hs1, hs0]
      simp [StableKeyOrder]
      omega
    · intro i hi h6
      simp only [hp] at hi ⊢
      match i with
      | 0 => exact hv0
      | 1 => exact hv1

private theorem pairwise_range_of_lt_two {keys : List ℕ} (h : keys.length < 2) :
    (List.range keys.length).Pairwise (StableKeyOrder keys) := by
  have hcases : keys.length = 0 ∨ keys.length = 1 := by omega
  rcases hcases with hs | hs <;> rw [hs] <;> simp

/-! ### Public sorting and backend-agreement theorems -/

/-- From a prepared input of length at least three, the buffered sorter runs within
`19 * N * L + 24 * N + 26 * L - 9` structured instructions, where `L = Nat.clog 2 N`. -/
theorem code_exec (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y, Program.ExecWithin (instructionSet model (3 * keys.length) 8 11) code (inputState keys) y
      (19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
        26 * Nat.clog 2 keys.length - 9) := by
  obtain ⟨y, h, _⟩ := localCode_both keys hn
  exact ⟨y, h.localExec⟩

/-- The packed pointer-machine program returns the stable numeric permutation of the
original keys within the stated instruction bound, including its final halt. -/
theorem pointer_sorts (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ 19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
        26 * Nat.clog 2 keys.length - 8 ∧
      (pointerPermutation keys.length y).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length y).Pairwise (StableKeyOrder keys) := by
  obtain ⟨y, hboth, hp, ho, _⟩ := localCode_both keys hn
  obtain ⟨t, ht, he⟩ := hboth.localExec
  refine ⟨_, t + 1, executes_compile he, by omega, ?_, ?_⟩
  · rwa [pointerPermutation_encode]
  · rwa [pointerPermutation_encode]

/-- The packed pointer-machine sorter handles the empty list and singleton within
seven instructions, including halt. The output is the stable permutation of the input. -/
theorem pointer_sorts_short (keys : List ℕ) (hn : keys.length ≤ 1) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ 7 ∧ pointerPermutation keys.length y = List.range keys.length := by
  obtain ⟨y, hboth, hy, _⟩ := shortCode_both keys hn
  obtain ⟨t, ht, he⟩ := hboth.localExec
  exact ⟨_, t + 1, executes_compile he, by omega, (pointerPermutation_encode y _).trans hy⟩

/-- The packed pointer-machine sorter returns the stable permutation of two keys. -/
theorem pointer_sorts_two (a b : ℕ) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState [a, b])) y t ∧
      t ≤ 13 ∧ (pointerPermutation 2 y).Perm (List.range 2) ∧
      (pointerPermutation 2 y).Pairwise (StableKeyOrder [a, b]) := by
  obtain ⟨y, hboth, hp, hs, _⟩ := twoCode_both a b
  obtain ⟨t, ht, he⟩ := hboth.localExec
  exact ⟨_, t + 1, executes_compile he, by omega,
    (pointerPermutation_encode y _) ▸ hp, (pointerPermutation_encode y _) ▸ hs⟩

/-- The packed pointer-machine sorter returns a stable permutation for lengths up to two.
The bound includes the final halt. -/
theorem pointer_sorts_small (keys : List ℕ) (hn : keys.length ≤ 2) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ (if keys.length < 2 then 7 else 13) ∧
      (pointerPermutation keys.length y).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length y).Pairwise (StableKeyOrder keys) := by
  by_cases h : keys.length < 2
  · obtain ⟨y, t, hr, ht, he⟩ := pointer_sorts_short keys (by omega)
    exact ⟨y, t, hr, by simpa [h] using ht, he ▸ .refl _, he ▸ pairwise_range_of_lt_two h⟩
  · have hn' : keys.length = 2 := by omega
    match keys with
    | a :: b :: rest =>
      obtain rfl : rest = [] := by simpa using hn'
      exact pointer_sorts_two a b

/-- Small packed pointer-machine inputs halt within seven instructions for lengths zero and
one, or thirteen instructions for length two. -/
theorem pointer_exec_small (keys : List ℕ) (hn : keys.length ≤ 2) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ if keys.length < 2 then 7 else 13 := by
  obtain ⟨y, t, hr, ht, _, _⟩ := pointer_sorts_small keys hn
  exact ⟨y, t, hr, ht⟩

section WordRAMBackends

variable {w : ℕ}

/-- The flat Word RAM sorter halts at the active output buffer and returns the stable sorted
permutation. The run count includes its final halt. The caller supplies a prepared array of
at least three keys and a word width that holds the keys and interleaved buffer addresses. -/
theorem wordRAM_sorts (keys : List ℕ) (hn : 3 ≤ keys.length)
    (hfit : Fits w (5 * keys.length + 2)) (_hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ 22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
        26 * Nat.clog 2 keys.length - 8 ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  obtain ⟨yL, hboth, hperm, hord, base, hrb⟩ := localCode_both keys hn
  obtain ⟨s', ⟨t, ht, he⟩, hsim⟩ :=
    hboth.wordSim w hfit (wordRAMInput keys).data (wordSim_input keys)
  obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
  refine ⟨z, t, permutation yL, hrun, hend, by omega, hperm, hord, ?_⟩
  rw [hzy]
  exact wordSim_readback hsim hrb.addr_eq hrb.base_lo hrb.room
    (fun i hi => hrb.values i hi (by
      have hroom := hrb.room
      omega))

/-- The direct word-RAM implementation halts from the prepared input within the stated
instruction count, including halt. -/
theorem wordRAM_executes (keys : List ℕ) (hn : 3 ≤ keys.length)
    (hfit : Fits w (5 * keys.length + 2)) (hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ base t, Cslib.WordRAM.Executes w wordRAMProgram (wordRAMInput keys) base t ∧
      t ≤ 22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
        26 * Nat.clog 2 keys.length - 8 := by
  obtain ⟨y, t, _, hrun, hend, ht, _⟩ := wordRAM_sorts keys hn hfit hkeys
  exact ⟨_, t + 1, ⟨y, t, hrun, hend, rfl⟩, ht⟩

/-- The standard Word RAM sorter returns a stable permutation for inputs of length at most two.
The bound includes the final halt. -/
theorem wordRAM_sorts_small (keys : List ℕ) (hn : keys.length ≤ 2)
    (hfit : Fits w (5 * keys.length + 2)) (_hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ (if keys.length < 2 then 7 else 13) ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  by_cases h : keys.length < 2
  · obtain ⟨yL, hboth, _, hvals⟩ := shortCode_both keys (by omega)
    obtain ⟨s', ⟨t, ht, he⟩, hsim⟩ :=
      hboth.wordSim w hfit (wordRAMInput keys).data (wordSim_input keys)
    obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
    refine ⟨z, t, List.range keys.length, hrun, hend, by
        rw [ite_eq_left h]
        omega,
      .refl _, pairwise_range_of_lt_two h, ?_⟩
    intro i hi
    simp only [List.length_range] at hi
    obtain ⟨base, hres, hlo, hroom, hv⟩ := hvals (Nat.zero_lt_of_lt hi)
    rw [hzy]
    exact wordSim_readback hsim hres hlo (by simpa using hroom)
      (fun j hj => by simpa using hv j (by simpa using hj)) i (by simpa using hi)
  · have hn' : keys.length = 2 := by omega
    match keys with
    | a :: b :: rest =>
      obtain rfl : rest = [] := by simpa using hn'
      obtain ⟨yL, hboth, hperm, hord, hres, hvals⟩ := twoCode_both a b
      obtain ⟨s', ⟨t, ht, he⟩, hsim⟩ :=
        hboth.wordSim w hfit (wordRAMInput [a, b]).data (wordSim_input [a, b])
      obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
      have hlen : (permutation yL).length = 2 := by simpa using hperm.length_eq
      refine ⟨z, t, permutation yL, hrun, hend, ?_, hperm, hord, ?_⟩
      · change t + 1 ≤ 13
        omega
      · rw [hzy]
        exact wordSim_readback hsim hres (by decide)
          (by
            change 2 + (permutation yL).length ≤ 6
            omega)
          (fun i hi => hvals i hi (by omega))

/-- The packed implementations run to completion and their numeric outputs agree.
The two machine states use their own buffer layouts. -/
theorem packed_backends_agree (keys : List ℕ)
    (hfit : Fits w (5 * keys.length + 2)) (hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (u : Cslib.WordRAM.State 20) (v : PointerMachine.State model (layout 8 11))
      (tWord tPointer : ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) u tWord ∧
      Cslib.WordRAM.step w wordRAMProgram u = .halt (u.data.regs wordRAMResultReg) ∧
      PointerMachine.Executes (compile code).program (encode (inputState keys)) v tPointer ∧
      ((List.range keys.length).map fun i => u.data.mem (u.data.regs wordRAMResultReg + 2 * i)) =
        pointerPermutation keys.length v := by
  -- Phase 1: combine the `≥ 3` and `≤ 2` sorting theorems for both backends.
  have hword : ∃ (u : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) u t ∧
      Cslib.WordRAM.step w wordRAMProgram u = .halt (u.data.regs wordRAMResultReg) ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        u.data.mem (u.data.regs wordRAMResultReg + 2 * i) = output[i] := by
    by_cases hn : 3 ≤ keys.length
    · obtain ⟨u, t, out, hr, hh, _, hs⟩ := wordRAM_sorts keys hn hfit hkeys
      exact ⟨u, t, out, hr, hh, hs⟩
    · obtain ⟨u, t, out, hr, hh, _, hs⟩ := wordRAM_sorts_small keys (by omega) hfit hkeys
      exact ⟨u, t, out, hr, hh, hs⟩
  have hptr : ∃ v t,
      PointerMachine.Executes (compile code).program (encode (inputState keys)) v t ∧
      (pointerPermutation keys.length v).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length v).Pairwise (StableKeyOrder keys) := by
    by_cases hn : 3 ≤ keys.length
    · obtain ⟨v, t, hr, _, hs⟩ := pointer_sorts keys hn
      exact ⟨v, t, hr, hs⟩
    · obtain ⟨v, t, hr, _, hs⟩ := pointer_sorts_small keys (by omega)
      exact ⟨v, t, hr, hs⟩
  -- Phase 2: uniqueness of the strictly `StableKeyOrder`-sorted permutation equates both outputs.
  obtain ⟨u, wt, output, hrun, hhalt, hperm, hord, hread⟩ := hword
  obtain ⟨v, pt, hpExec, hpPerm, hpOrd⟩ := hptr
  have same : output = pointerPermutation keys.length v :=
    List.Perm.eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => (h₁.asym h₂).elim) hord hpOrd (hperm.trans hpPerm.symm)
  refine ⟨u, v, wt, pt, hrun, hhalt, hpExec, ?_⟩
  rw [← same]
  apply List.ext_getElem
  · simpa using hperm.length_eq.symm
  · intro i _ hi
    simpa only [List.getElem_map, List.getElem_range] using hread i hi

end WordRAMBackends

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef
