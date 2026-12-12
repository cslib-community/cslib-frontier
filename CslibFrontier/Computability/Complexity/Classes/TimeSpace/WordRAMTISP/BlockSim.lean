/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.FlatSnap
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockLang
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.BlockStep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Simulation Invariant, Static Guard, and Decider Correctness for `RAMBlockLang`

Defines the simulation invariant `BlockSimInv` linking `BlockSimState` to a concrete
`WordRAM.State r`, proves exact single-step and `k`-step correspondence with `RunsInWriteSet`
(`blockSimStep_iter_iff`) and uniform state bounds along every simulated trajectory
(`blockSimStep_iter_bounds`), defines the initial write table (`ramBlockInitTable`), static guard
(`ramBlockStaticGuard`), and full decider (`ramBlockDecider`), and proves
`ramBlockDecider p A_pow B_pow K_w q = true ↔ q ∈ RAMBlockLang p A_pow B_pow K_w`.

## Main definitions

* `Cslib.WordRAM.BlockSimInv`: 10-field `Prop`-valued structure relating a `BlockSimState` to a
  concrete `WordRAM.State r`.
* `Cslib.WordRAM.BlockSimBounds`: `Prop`-valued structure bundling the uniform word-width, PC,
  register, and write-table invariants preserved along simulated trajectories.
* `Cslib.WordRAM.ramBlockInitTable`: constructs the initial write table indexed by
  `q.endSnap.writes` via `gatherByIndex` and `gatherByKey`.
* `Cslib.WordRAM.ramBlockStaticGuard`: Boolean prefilter and well-formedness guard for
  `RAMBlockStaticOk`.
* `Cslib.WordRAM.ramBlockDecider`: total Boolean decider for `RAMBlockLang`.

## Main results

* `Cslib.WordRAM.blockSimStep_iter_bounds`: every prefix iterate of `blockSimStep` obeys
  `BlockSimBounds`.
* `Cslib.WordRAM.ramBlockStaticGuard_iff`: `ramBlockStaticGuard` decides `RAMBlockStaticOk`.
* `Cslib.WordRAM.ramBlockInitState_inv`: well-formed guarded queries satisfy `BlockSimInv` at the
  initial state.
* `Cslib.WordRAM.ramBlockDecider_iff`: `ramBlockDecider` decides `RAMBlockLang`.

## Implementation notes

* Modeling `BlockSimInv`, `BlockSimBounds`, and `RAMBlockStaticOk` as `Prop`-valued structures
  eliminates deep `.2.2...` projection chains across the simulation and complexity proofs.
* Pattern matching on `ins.tag` inside `blockSimCore` allows every opcode case of
  `blockSimStep_step_iff` to reduce directly without long `simp only` normalizations.
-/

public section

namespace Cslib.WordRAM

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Simulation invariant `BlockSimInv` and single-step correspondence -/

/-- Correctness invariant linking `BlockSimState` to a concrete `WordRAM.State r`. -/
structure BlockSimInv {r : ℕ} (q : RAMBlockQuery r) (st : BlockSimState) (cur : State r) :
    Prop where
  /-- Simulator has not faulted. -/
  ok : st.ok = true
  /-- Word width matches `q.w`. -/
  w_eq : st.w = q.w
  /-- Logical input length matches `q.inputTotalLen`. -/
  inputTotalLen_eq : st.inputTotalLen = q.inputTotalLen
  /-- Explicit input prefix matches `q.inputPrefix`. -/
  inputPrefix_eq : st.inputPrefix = q.inputPrefix
  /-- Program counter matches `cur.pc`. -/
  pc_eq : st.pc = cur.pc
  /-- Register list matches `List.ofFn cur.data.regs`. -/
  regs_eq : st.regs = List.ofFn cur.data.regs
  /-- Tracked write-table addresses match `q.endSnap.writes`. -/
  memTable_addrs : st.memTable.map RAMWriteEntry.addr = q.endSnap.writes.map RAMWriteEntry.addr
  /-- Every write-table entry agrees with `cur.data.mem`. -/
  memTable_vals : ∀ e ∈ st.memTable, e.val = cur.data.mem e.addr
  /-- All register and memory words fit in `q.w` bits. -/
  bounded : cur.data.Bounded q.w
  /-- Addresses outside `q.endSnap.addrSet` hold their initial read-only input values. -/
  outside_eq : ∀ addr, addr ∉ q.endSnap.addrSet →
    cur.data.mem addr = RAMSparseSnapshot.initMemOfPrefix q.inputTotalLen q.inputPrefix addr

/-- Uniform field and word-width bounds maintained along every prefix of a simulated trajectory. -/
structure BlockSimBounds {r : ℕ} (p : Program .additive r) (q : RAMBlockQuery r)
    (st : BlockSimState) : Prop where
  /-- Word width matches `q.w`. -/
  w_eq : st.w = q.w
  /-- Logical input length matches `q.inputTotalLen`. -/
  inputTotalLen_eq : st.inputTotalLen = q.inputTotalLen
  /-- Explicit input prefix matches `q.inputPrefix`. -/
  inputPrefix_eq : st.inputPrefix = q.inputPrefix
  /-- Program counter is bounded by `maxProgPC (progToFlat p)`. -/
  pc_le : st.pc ≤ maxProgPC (progToFlat p)
  /-- Register file length equals `r`. -/
  regs_length : st.regs.length = r
  /-- Every register word fits in `q.w` bits. -/
  regs_fit : ∀ v ∈ st.regs, Fits q.w v
  /-- Write-table length matches `q.endSnap.writes.length`. -/
  memTable_length : st.memTable.length = q.endSnap.writes.length
  /-- Every write-table address fits in `q.w` bits. -/
  memTable_addr_fit : ∀ e ∈ st.memTable, Fits q.w e.addr
  /-- Every write-table value fits in `q.w` bits. -/
  memTable_val_fit : ∀ e ∈ st.memTable, Fits q.w e.val

section SimulationCorrectness

variable {r : ℕ} {p : Program .additive r} {q : RAMBlockQuery r}

private theorem blockSimInv_memLookup {st : BlockSimState} {cur : State r}
    (hinv : BlockSimInv q st cur)
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true) (addr : ℕ) :
    (memTableLookup addr st.memTable).getD (prefixLookup st.inputTotalLen st.inputPrefix addr) =
      cur.data.mem addr := by
  have hsort : RAMSparseSnapshot.writesStrictlySorted st.memTable = true :=
    writesStrictlySorted_of_map_addr_eq hinv.memTable_addrs hend_sort
  rw [memTableLookup_eq_of_strictlySorted addr st.memTable hsort, prefixLookup_eq,
    hinv.inputTotalLen_eq, hinv.inputPrefix_eq]
  cases hf : st.memTable.find? (fun e => decide (e.addr = addr)) with
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    have hmem := List.mem_of_find?_eq_some hf
    have heq : e.addr = addr := by
      have := List.find?_some hf
      simpa using this
    rw [hinv.memTable_vals e hmem, heq]
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have hnot : addr ∉ q.endSnap.addrSet := by
      simp only [RAMSparseSnapshot.addrSet, List.mem_toFinset]
      rw [← hinv.memTable_addrs, List.mem_map]
      rintro ⟨e, he, hea⟩
      have := List.find?_eq_none.mp hf e he
      simp [hea] at this
    exact (hinv.outside_eq addr hnot).symm

private theorem blockSimInv_hasStore_iff {st : BlockSimState} {cur : State r}
    (hinv : BlockSimInv q st cur)
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true) (addr : ℕ) :
    (memTableLookup addr st.memTable).isSome = true ↔ addr ∈ q.endSnap.addrSet := by
  have hsort : RAMSparseSnapshot.writesStrictlySorted st.memTable = true :=
    writesStrictlySorted_of_map_addr_eq hinv.memTable_addrs hend_sort
  rw [memTableLookup_eq_of_strictlySorted addr st.memTable hsort]
  simp only [Option.isSome_map, Option.isSome_iff_exists, RAMSparseSnapshot.addrSet,
    List.mem_toFinset, ← hinv.memTable_addrs, List.mem_map]
  constructor
  · rintro ⟨e, hf⟩
    exact ⟨e, List.mem_of_find?_eq_some hf, by
      have := List.find?_some hf
      simpa using this⟩
  · rintro ⟨e, he, hea⟩
    cases hf : st.memTable.find? (fun x => decide (x.addr = addr)) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      have := List.find?_eq_none.mp hf e he
      simp [hea] at this

private theorem blockSimStep_iff_of_fail {st : BlockSimState} {cur : State r}
    (hfail : (blockSimStep (progToFlat p) st).ok = false)
    (hno : ∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet → False) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  refine ⟨fun h => ?_, fun nxt hn hw => False.elim (hno nxt hn hw)⟩
  rw [hfail] at h
  cases h

private theorem blockSimStep_iff_of_pure_next {st : BlockSimState} {cur : State r} (nxt : State r)
    (hinv : BlockSimInv q st cur) (hstep : WordRAM.step q.w p cur = .next nxt)
    (hmem : nxt.data.mem = cur.data.mem) (hwr : Probe.writes (probes p cur) = ∅)
    (hsim : blockSimStep (progToFlat p) st =
      { st with pc := nxt.pc, regs := List.ofFn nxt.data.regs }) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt', Next q.w p cur nxt' ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt') ∧
    (∀ nxt', Next q.w p cur nxt' → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt') := by
  have hinv' : BlockSimInv q (blockSimStep (progToFlat p) st) nxt := by
    rw [hsim]
    exact ⟨hinv.ok, hinv.w_eq, hinv.inputTotalLen_eq, hinv.inputPrefix_eq, rfl, rfl,
      hinv.memTable_addrs,
      fun e he => (hinv.memTable_vals e he).trans (congrFun hmem.symm e.addr),
      Next.bounded hstep hinv.bounded,
      fun a ha => (congrFun hmem a).trans (hinv.outside_eq a ha)⟩
  refine ⟨fun _ => ⟨nxt, hstep, by simp [hwr], hinv'⟩, fun nxt' hn _ => ?_⟩
  unfold Next at hn
  rw [hstep] at hn
  cases hn
  exact hinv'

private theorem blockSimStep_iff_alu {st : BlockSimState} {cur : State r}
    (hinv : BlockSimInv q st cur)
    {f : Basis.additive.Op} {d : Fin r} {args : Fin (Basis.additive.Arity f) → Fin r}
    (hpc_ins : p[cur.pc]? = some (.op (.alu f d args)))
    (hins_eq : (progToFlat p).getD st.pc faultFlatInstr = instrToFlat (.op (.alu f d args))) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  let i0 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 0
  let i1 : Fin (Basis.additive.Arity f) := Fin.cast (additiveOp_arity f).symm 1
  rcases f with ⟨op, hop⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl
  · let res := cur.data.regs (args i0) + cur.data.regs (args i1)
    have hfl : instrToFlat (Instr.op (Op.alu ⟨.bin .add, hop⟩ d args)) =
        ⟨2, d.val, (args i0).val, (args i1).val⟩ := by simp [instrToFlat, i0, i1]
    have hinterp : Basis.additive.interp q.w ⟨.bin .add, by simp⟩ (cur.data.regs ∘ args) =
        some res := by
      simpa [additiveOpEval, res, i0, i1] using
        additiveOp_interp_eq q.w ⟨.bin .add, by simp⟩ args cur.data.regs
    by_cases hfr : Fits q.w res
    · refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d res⟩ hinv
        (by
          unfold WordRAM.step
          simp [hpc_ins, Op.eval, hinterp, Data.put, hfr]) rfl
        (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq, hfl]
      simp [hinv.ok, hinv.w_eq, hinv.pc_eq, hinv.regs_eq, res, hfr, List.set_ofFn, Data.set]
    · refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        unfold Next WordRAM.step at hn
        simp [hpc_ins, Op.eval, hinterp, Data.put, hfr] at hn
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq, hfl]
      simp [hinv.ok, hinv.w_eq, hinv.regs_eq, res, hfr]
  · let res := cur.data.regs (args i0) - cur.data.regs (args i1)
    have hfl : instrToFlat (Instr.op (Op.alu ⟨.bin .sub, hop⟩ d args)) =
        ⟨3, d.val, (args i0).val, (args i1).val⟩ := by simp [instrToFlat, i0, i1]
    have hfr : Fits q.w res := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hinv.bounded.1 (args i0))
    have hinterp : Basis.additive.interp q.w ⟨.bin .sub, by simp⟩ (cur.data.regs ∘ args) =
        some res := by
      simpa [additiveOpEval, res, i0, i1] using
        additiveOp_interp_eq q.w ⟨.bin .sub, by simp⟩ args cur.data.regs
    refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d res⟩ hinv
      (by
        unfold WordRAM.step
        simp [hpc_ins, Op.eval, hinterp, Data.put, hfr]) rfl
      (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
    dsimp only [blockSimStep, blockSimCore]
    rw [hins_eq, hfl]
    simp [hinv.ok, hinv.pc_eq, hinv.regs_eq, res, List.set_ofFn, Data.set]

private theorem blockSimStep_iff_store
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    {st : BlockSimState} {cur : State r} (hinv : BlockSimInv q st cur)
    {addrReg valReg : Fin r}
    (hpc_ins : p[cur.pc]? = some (.op (.store addrReg valReg)))
    (hins_eq : (progToFlat p).getD st.pc faultFlatInstr =
      instrToFlat (.op (.store addrReg valReg))) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  let addr := cur.data.regs addrReg
  let val := cur.data.regs valReg
  have hstep_eq : WordRAM.step q.w p cur = .next ⟨cur.pc + 1, cur.data.write addr val⟩ := by
    unfold WordRAM.step
    simp [hpc_ins, Op.eval, addr, val]
  have hpw : Probe.writes (probes p cur) = {addr} := by
    simp [probes, hpc_ins, Op.probes, Probe.writes, addr]
  have hhas := blockSimInv_hasStore_iff hinv hend_sort addr
  by_cases ha : addr ∈ q.endSnap.addrSet
  · have hhas_t : (memTableLookup addr st.memTable).isSome = true := hhas.mpr ha
    have hsim : blockSimStep (progToFlat p) st =
        { st with pc := cur.pc + 1, memTable :=
            st.memTable.map fun e => if e.addr == addr then ⟨e.addr, val⟩ else e } := by
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp [hinv.ok, instrToFlat, hinv.regs_eq, addr, val, hhas_t, hinv.pc_eq]
    have hinv' : BlockSimInv q (blockSimStep (progToFlat p) st)
        ⟨cur.pc + 1, cur.data.write addr val⟩ := by
      rw [hsim]
      refine ⟨hinv.ok, hinv.w_eq, hinv.inputTotalLen_eq, hinv.inputPrefix_eq, rfl, hinv.regs_eq,
        ?_, ?_, Next.bounded hstep_eq hinv.bounded, fun a ha' => by
          have hne : a ≠ addr := fun h => ha' (h ▸ ha)
          simp only [Data.write, Function.update_of_ne hne]
          exact hinv.outside_eq a ha'⟩
      · simp only [List.map_map]
        rw [← hinv.memTable_addrs]
        congr 1
        funext e
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl
      · intro e he
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        by_cases hmatch : e₀.addr = addr
        · simp [hmatch, Data.write]
        · simp only [beq_eq_false_iff_ne.2 hmatch, Bool.false_eq_true, ↓reduceIte, Data.write,
            Function.update_of_ne hmatch]
          exact hinv.memTable_vals e₀ he₀
    refine ⟨fun _ => ⟨_, hstep_eq, by
        rw [hpw]
        exact Finset.singleton_subset_iff.mpr ha, hinv'⟩,
      fun nxt hn _ => ?_⟩
    unfold Next at hn
    rw [hstep_eq] at hn
    cases hn
    exact hinv'
  · refine blockSimStep_iff_of_fail ?_ fun _ _ hsub =>
      absurd (Finset.singleton_subset_iff.mp (hpw ▸ hsub)) ha
    have hhas_f : (memTableLookup addr st.memTable).isSome = false :=
      Bool.eq_false_iff.mpr fun h => ha (hhas.mp h)
    dsimp only [blockSimStep, blockSimCore]
    rw [hins_eq]
    simp [hinv.ok, instrToFlat, hinv.regs_eq, addr, hhas_f]

private theorem blockSimStep_step_iff
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    {st : BlockSimState} {cur : State r} (hinv : BlockSimInv q st cur) :
    ((blockSimStep (progToFlat p) st).ok = true →
      ∃ nxt, Next q.w p cur nxt ∧ Probe.writes (probes p cur) ⊆ q.endSnap.addrSet ∧
        BlockSimInv q (blockSimStep (progToFlat p) st) nxt) ∧
    (∀ nxt, Next q.w p cur nxt → Probe.writes (probes p cur) ⊆ q.endSnap.addrSet →
      BlockSimInv q (blockSimStep (progToFlat p) st) nxt) := by
  have hprog_get : (progToFlat p).getD st.pc faultFlatInstr =
      match p[cur.pc]? with | some ins => instrToFlat ins | none => faultFlatInstr := by
    rw [hinv.pc_eq, List.getD_eq_getElem?_getD, progToFlat, List.getElem?_map]
    cases p[cur.pc]? <;> rfl
  cases hpc_ins : p[cur.pc]? with
  | none =>
    refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
      simp [Next, WordRAM.step, hpc_ins] at hn
    dsimp only [blockSimStep, blockSimCore]
    rw [hprog_get, hpc_ins]
    simp [hinv.ok, faultFlatInstr]
  | some ins =>
    have hins_eq : (progToFlat p).getD st.pc faultFlatInstr = instrToFlat ins := by
      rw [hprog_get, hpc_ins]
    cases ins with
    | halt _ | rand _ _ =>
      refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
        simp [Next, WordRAM.step, hpc_ins] at hn
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp [hinv.ok, instrToFlat, faultFlatInstr]
    | jump t =>
      refine blockSimStep_iff_of_pure_next ⟨t, cur.data⟩ hinv
        (by simp [WordRAM.step, hpc_ins]) rfl (by simp [probes, hpc_ins, Probe.writes]) ?_
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      simp [hinv.ok, instrToFlat, hinv.regs_eq]
    | branch c t =>
      let tpc := if c.Holds cur.data then t else cur.pc + 1
      refine blockSimStep_iff_of_pure_next ⟨tpc, cur.data⟩ hinv
        (by simp [WordRAM.step, hpc_ins, tpc]) rfl (by simp [probes, hpc_ins, Probe.writes]) ?_
      dsimp only [blockSimStep, blockSimCore]
      rw [hins_eq]
      cases c with
      | eq a b =>
        by_cases h : cur.data.regs a = cur.data.regs b <;>
          simp [hinv.ok, instrToFlat, hinv.pc_eq, hinv.regs_eq, tpc, Cond.Holds, h]
      | lt a b =>
        by_cases h : cur.data.regs a < cur.data.regs b <;>
          simp [hinv.ok, instrToFlat, hinv.pc_eq, hinv.regs_eq, tpc, Cond.Holds, h]
    | op o =>
      cases o with
      | const d v =>
        by_cases hfv : Fits q.w v
        · refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d v⟩ hinv
            (by simp [WordRAM.step, hpc_ins, Op.eval, Data.put, hfv]) rfl
            (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
          dsimp only [blockSimStep, blockSimCore]
          rw [hins_eq]
          simp [hinv.ok, instrToFlat, hinv.w_eq, hfv, hinv.pc_eq, hinv.regs_eq,
            List.set_ofFn, Data.set]
        · refine blockSimStep_iff_of_fail ?_ fun nxt hn _ => by
            simp [Next, WordRAM.step, hpc_ins, Op.eval, Data.put, hfv] at hn
          dsimp only [blockSimStep, blockSimCore]
          rw [hins_eq]
          simp [hinv.ok, instrToFlat, hinv.w_eq, hfv]
      | copy d s =>
        refine blockSimStep_iff_of_pure_next ⟨cur.pc + 1, cur.data.set d (cur.data.regs s)⟩ hinv
          (by simp [WordRAM.step, hpc_ins, Op.eval]) rfl
          (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
        dsimp only [blockSimStep, blockSimCore]
        rw [hins_eq]
        simp [hinv.ok, instrToFlat, hinv.pc_eq, hinv.regs_eq, List.set_ofFn, Data.set]
      | alu f d args => exact blockSimStep_iff_alu hinv hpc_ins hins_eq
      | load d addrReg =>
        have hlv := blockSimInv_memLookup hinv hend_sort (cur.data.regs addrReg)
        refine blockSimStep_iff_of_pure_next
          ⟨cur.pc + 1, cur.data.set d (cur.data.mem (cur.data.regs addrReg))⟩ hinv
          (by simp [WordRAM.step, hpc_ins, Op.eval]) rfl
          (by simp [probes, hpc_ins, Op.probes, Probe.writes]) ?_
        dsimp only [blockSimStep, blockSimCore]
        rw [hins_eq]
        simp [hinv.ok, instrToFlat, hinv.pc_eq, hinv.regs_eq, hlv, List.set_ofFn, Data.set]
      | store addrReg valReg => exact blockSimStep_iff_store hend_sort hinv hpc_ins hins_eq

private theorem blockSimStep_of_not_ok (prog : List FlatAddInstr) (st : BlockSimState)
    (h : st.ok = false) : blockSimStep prog st = st := by
  cases st
  dsimp only at h
  subst h
  simp [blockSimStep, blockSimCore]

private theorem blockSimStep_iter_iff
    (hend_sort : RAMSparseSnapshot.writesStrictlySorted q.endSnap.writes = true)
    (st₀ : BlockSimState) (s₀ : State r) (hinv₀ : BlockSimInv q st₀ s₀) (k : ℕ) :
    (((blockSimStep (progToFlat p))^[k] st₀).ok = true →
      ∃ s_k, RunsInWriteSet q.w p q.endSnap.addrSet s₀ s_k k ∧
        BlockSimInv q ((blockSimStep (progToFlat p))^[k] st₀) s_k) ∧
    (∀ s_k, RunsInWriteSet q.w p q.endSnap.addrSet s₀ s_k k →
      BlockSimInv q ((blockSimStep (progToFlat p))^[k] st₀) s_k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨s₀, .refl s₀, hinv₀⟩, fun s_k hr => ?_⟩
    cases hr
    exact hinv₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro hok
      have hprev_ok : ((blockSimStep (progToFlat p))^[k] st₀).ok = true := by
        cases h0 : ((blockSimStep (progToFlat p))^[k] st₀).ok
        · rw [blockSimStep_of_not_ok _ _ h0] at hok
          rw [h0] at hok
          cases hok
        · rfl
      obtain ⟨s_k, hrun_k, hinv_k⟩ := ih.1 hprev_ok
      obtain ⟨nxt, hnext, hwr, hinv_nxt⟩ := (blockSimStep_step_iff hend_sort hinv_k).1 hok
      exact ⟨nxt, hrun_k.tail hnext hwr, hinv_nxt⟩
    · intro s_k hr
      cases hr with
      | tail hrun_prev hnext hwr =>
        exact (blockSimStep_step_iff hend_sort (ih.2 _ hrun_prev)).2 _ hnext hwr

private theorem blockSimStep_eq_of_fail (prog : List FlatAddInstr) (st : BlockSimState)
    (hfail : (blockSimStep prog st).ok = false) :
    blockSimStep prog st = { st with ok := false } := by
  have hcore_eq : (blockSimCore prog st
      ((memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0) st.memTable).getD
        (prefixLookup st.inputTotalLen st.inputPrefix
          (st.regs.getD (prog.getD st.pc faultFlatInstr).b 0)))
      (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome) =
      ⟨false, st.pc, st.regs⟩ := by
    dsimp only [blockSimStep] at hfail
    unfold blockSimCore at hfail ⊢
    cases hok : st.ok
    · simp
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfail ⊢
      match htag : (prog.getD st.pc faultFlatInstr).tag with
      | 0 | 2 | 5 =>
        simp only [htag] at hfail ⊢
        split_ifs at hfail ⊢
        simp_all
      | 1 | 3 | 4 | 6 | 7 | 8 =>
        simp only [htag] at hfail
        cases hfail
      | _ + 9 => rfl
  have hmem_eq :
      (if st.ok && ((prog.getD st.pc faultFlatInstr).tag == 5) &&
          (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome
        then
          st.memTable.map fun e =>
            if e.addr == st.regs.getD (prog.getD st.pc faultFlatInstr).a 0 then
              ⟨e.addr, st.regs.getD (prog.getD st.pc faultFlatInstr).b 0⟩
            else e
        else st.memTable) = st.memTable := by
    by_cases hc : (st.ok && ((prog.getD st.pc faultFlatInstr).tag == 5) &&
        (memTableLookup (st.regs.getD (prog.getD st.pc faultFlatInstr).a 0) st.memTable).isSome) =
        true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hok, htag⟩, hhas⟩ := hc
      dsimp only [blockSimStep, blockSimCore] at hfail
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htag, hhas] at hfail
      cases hfail
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  unfold blockSimStep
  dsimp only
  rw [hcore_eq, hmem_eq]

private theorem blockSimInv_bounds (hend_wf : q.endSnap.WellFormed q.w)
    {st : BlockSimState} {s : State r}
    (hinv : BlockSimInv q st s) (hpc : s.pc ≤ maxProgPC (progToFlat p)) :
    BlockSimBounds p q st := by
  have hlen_m : st.memTable.length = q.endSnap.writes.length := by
    have := congrArg List.length hinv.memTable_addrs
    simpa using this
  refine ⟨hinv.w_eq, hinv.inputTotalLen_eq, hinv.inputPrefix_eq, hinv.pc_eq ▸ hpc,
    by rw [hinv.regs_eq, List.length_ofFn], fun v hv => ?_, hlen_m, fun e he => ?_, fun e he => ?_⟩
  · rw [hinv.regs_eq] at hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hinv.bounded.1 i
  · have ha_in : e.addr ∈ q.endSnap.writes.map RAMWriteEntry.addr :=
      hinv.memTable_addrs ▸ List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨e', he', hea⟩ := List.mem_map.mp ha_in
    exact hea ▸ hend_wf.addr_fit e' he'
  · exact hinv.memTable_vals e he ▸ hinv.bounded.2 e.addr

/-- Every iterate `(blockSimStep (progToFlat p))^[k] st₀` preserves `BlockSimBounds`. -/
theorem blockSimStep_iter_bounds (hend_wf : q.endSnap.WellFormed q.w)
    (st₀ : BlockSimState) (s₀ : State r) (hinv₀ : BlockSimInv q st₀ s₀)
    (hpc₀ : s₀.pc ≤ maxProgPC (progToFlat p)) (k : ℕ) :
    BlockSimBounds p q ((blockSimStep (progToFlat p))^[k] st₀) := by
  induction k with
  | zero => exact blockSimInv_bounds hend_wf hinv₀ hpc₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases hok' : (blockSimStep (progToFlat p) ((blockSimStep (progToFlat p))^[k] st₀)).ok with
    | false =>
      rw [blockSimStep_eq_of_fail _ _ hok']
      exact ⟨ih.w_eq, ih.inputTotalLen_eq, ih.inputPrefix_eq, ih.pc_le, ih.regs_length,
        ih.regs_fit, ih.memTable_length, ih.memTable_addr_fit, ih.memTable_val_fit⟩
    | true =>
      have hiter_ok : ((blockSimStep (progToFlat p))^[k + 1] st₀).ok = true := by
        rw [Function.iterate_succ_apply']
        exact hok'
      obtain ⟨s_k1, hrun_k1, hinv_k1⟩ :=
        (blockSimStep_iter_iff hend_wf.writes_sorted st₀ s₀ hinv₀ (k + 1)).1 hiter_ok
      rw [Function.iterate_succ_apply'] at hinv_k1
      have hpc_k1 : s_k1.pc ≤ maxProgPC (progToFlat p) := by
        cases hrun_k1 with
        | tail _ hnext _ => exact next_pc_le_maxProgPC hnext
      exact blockSimInv_bounds hend_wf hinv_k1 hpc_k1

end SimulationCorrectness

/-! ### 2. Initial write table, static guard, and full `ramBlockDecider` -/

/-- Build the initial sparse write table over `q.endSnap.writes`'s addresses using `gatherByIndex`
and `gatherByKey`. -/
@[expose] def ramBlockInitTable {r : ℕ} (q : RAMBlockQuery r) : List RAMWriteEntry :=
  let endAddrs := q.endSnap.writes.map RAMWriteEntry.addr
  let baseVals := gatherByIndex q.w 0 (q.inputTotalLen :: q.inputPrefix) endAddrs
  let startVals := gatherByKey q.w (none : Option ℕ)
    (q.startSnap.writes.map fun e => (e.addr, some e.val)) endAddrs
  let initVals := List.zipWith (fun iv sv => sv.getD iv) baseVals startVals
  List.zipWith (fun a v => ⟨a, v⟩) endAddrs initVals

/-- Boolean static prefilter and well-formedness guard deciding `RAMBlockStaticOk`. -/
@[expose] def ramBlockStaticGuard {r : ℕ} (A_pow B_pow K_w : ℕ) (q : RAMBlockQuery r) : Bool :=
  let N := (encRAMBlockQuery r q).length
  let gSteps := decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow)
  let gWidth := decide (q.w ≤ K_w * (N.size + 1))
  let gFitsLen := decide (q.inputTotalLen.size ≤ q.w)
  let gPrefLen := decide (q.inputPrefix.length ≤ q.inputTotalLen)
  let gPrefFits := prefilterFrames q.w N (encList encNat q.inputPrefix)
  let gStartRegs := prefilterFrames q.w N (encFinFn r encNat q.startSnap.regs)
  let gEndRegs := prefilterFrames q.w N (encFinFn r encNat q.endSnap.regs)
  let gStartWrPre :=
      prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes)
  let gEndWrPre := prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes)
  if gSteps && gWidth && gFitsLen && gPrefLen && gPrefFits && gStartRegs && gEndRegs &&
      gStartWrPre && gEndWrPre then
    if checkWritesWF q.w q.startSnap.writes && checkWritesWF q.w q.endSnap.writes then
      (gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
        (q.startSnap.writes.map RAMWriteEntry.addr)).all id
    else false
  else false

/-- Total Boolean decider for `RAMBlockLang p A_pow B_pow K_w`. -/
@[expose] def ramBlockDecider {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) : Bool :=
  if ramBlockStaticGuard A_pow B_pow K_w q then
    let initMem := ramBlockInitTable q
    if q.steps == 0 then
      (q.startSnap.pc == q.endSnap.pc) &&
      (List.ofFn q.startSnap.regs == List.ofFn q.endSnap.regs) &&
      (initMem == q.endSnap.writes)
    else if decide (q.startSnap.pc < p.length) then
      let st₀ : BlockSimState :=
        ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
          List.ofFn q.startSnap.regs, initMem⟩
      let fin := (blockSimStep (progToFlat p))^[q.steps] st₀
      fin.ok && (fin.pc == q.endSnap.pc) &&
      (fin.regs == List.ofFn q.endSnap.regs) &&
      (fin.memTable == q.endSnap.writes)
    else false
  else false

section DeciderCorrectness

private theorem ramBlockInitTable_spec {r : ℕ} (q : RAMBlockQuery r)
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hstart : q.startSnap.WellFormed q.w) (hend : q.endSnap.WellFormed q.w) :
    (ramBlockInitTable q).map RAMWriteEntry.addr = q.endSnap.writes.map RAMWriteEntry.addr ∧
    ∀ e ∈ ramBlockInitTable q,
      e.val = (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix).data.mem e.addr := by
  unfold ramBlockInitTable
  dsimp only
  have htab_len : (q.inputTotalLen :: q.inputPrefix).length ≤ 2 ^ q.w :=
    Nat.succ_le_of_lt (lt_of_le_of_lt hprefLen hfitLen)
  have hend_lt : ∀ a ∈ q.endSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hend.addr_fit e he
  have hst_nodup : ((q.startSnap.writes.map fun e => (e.addr, some e.val)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact nodup_map_addr_of_strictlySorted _ hstart.writes_sorted
  have hst_lt : ∀ p ∈ q.startSnap.writes.map (fun e => (e.addr, some e.val)), p.1 < 2 ^ q.w := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hstart.addr_fit e he
  rw [gatherByIndex_eq q.w 0 (q.inputTotalLen :: q.inputPrefix) _ htab_len hend_lt,
    gatherByKey_eq q.w (none : Option ℕ) _ _ hst_nodup hst_lt hend_lt]
  have hbase_eq : ∀ a : ℕ, (q.inputTotalLen :: q.inputPrefix).getD a 0 =
      RAMSparseSnapshot.initMemOfPrefix q.inputTotalLen q.inputPrefix a := fun a => by
    cases a <;> rfl
  have hstart_eq : ∀ a : ℕ,
      ((q.startSnap.writes.map fun e => (e.addr, some e.val)).find? fun p => p.1 == a).elim
        (none : Option ℕ) Prod.snd =
      (q.startSnap.writes.find? fun e => decide (e.addr = a)).map RAMWriteEntry.val := fun a => by
    induction q.startSnap.writes with
    | nil => rfl
    | cons e t ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      by_cases h : e.addr = a
      · simp [h]
      · simp only [beq_eq_false_iff_ne.2 h, decide_eq_false h]
        exact ih
  have hzip_eq : ∀ (xs : List ℕ) (f : ℕ → ℕ) (g : ℕ → Option ℕ),
      List.zipWith (fun a v => (⟨a, v⟩ : RAMWriteEntry)) xs
        (List.zipWith (fun iv sv => sv.getD iv) (xs.map f) (xs.map g)) =
      xs.map fun a => ⟨a, (g a).getD (f a)⟩ := by
    intro xs f g
    induction xs with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  rw [hzip_eq]
  refine ⟨by
      rw [List.map_map]
      exact List.map_id _, fun e he => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
  dsimp only [RAMSparseSnapshot.toStatePref]
  rw [applyWrites_eq_of_strictlySorted _ _ hstart.writes_sorted a, hbase_eq a, hstart_eq a]
  cases q.startSnap.writes.find? (fun x => decide (x.addr = a)) <;> rfl

private theorem ramBlock_addrSet_subset_iff {r : ℕ} (q : RAMBlockQuery r)
    (hsw : q.startSnap.WellFormed q.w) (hew : q.endSnap.WellFormed q.w) :
    (gatherByKey q.w false (q.endSnap.writes.map fun e => (e.addr, true))
      (q.startSnap.writes.map RAMWriteEntry.addr)).all id = true ↔
      q.startSnap.addrSet ⊆ q.endSnap.addrSet := by
  have hnd : ((q.endSnap.writes.map fun e => (e.addr, true)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact nodup_map_addr_of_strictlySorted _ hew.writes_sorted
  have hd : ∀ p ∈ q.endSnap.writes.map (fun e => (e.addr, true)), p.1 < 2 ^ q.w := fun p hp => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hew.addr_fit e he
  have hq : ∀ a ∈ q.startSnap.writes.map RAMWriteEntry.addr, a < 2 ^ q.w := fun a ha => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact hsw.addr_fit e he
  rw [gatherByKey_eq q.w false _ _ hnd hd hq, List.all_map]
  simp only [List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro hall a ha
    simp only [RAMSparseSnapshot.addrSet, List.mem_toFinset] at ha ⊢
    have h1 := hall a ha
    cases hf : (q.endSnap.writes.map fun e => (e.addr, true)).find? (fun p => p.1 == a) with
    | none => simp [hf] at h1
    | some p =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      have hea : e.addr = a := by
        have := List.find?_some hf
        simpa using this
      exact List.mem_map.mpr ⟨e, he, hea⟩
  · intro hsub a ha
    have ha_end : a ∈ q.endSnap.writes.map RAMWriteEntry.addr :=
      List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr ha))
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha_end
    cases hf : (q.endSnap.writes.map fun x => (x.addr, true)).find? (fun p => p.1 == e.addr) with
    | none =>
      have := List.find?_eq_none.mp hf (e.addr, true) (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp at this
    | some p =>
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      simp

/-- Exact specification of `ramBlockStaticGuard`: it decides `RAMBlockStaticOk`. -/
theorem ramBlockStaticGuard_iff {r : ℕ} {A_pow B_pow K_w : ℕ} (q : RAMBlockQuery r) :
    ramBlockStaticGuard A_pow B_pow K_w q = true ↔ RAMBlockStaticOk A_pow B_pow K_w q := by
  -- Phase 1: Establish length bounds needed to interpret `prefilterFrames`.
  set N := (encRAMBlockQuery r q).length
  have hlen_pref : q.inputPrefix.length ≤ N :=
    (length_le_length_encList encNat _).trans (encRAMBlockQuery_inputPrefix_length_le r q)
  have hlen_sregs : (List.ofFn q.startSnap.regs).length ≤ N :=
    (length_le_length_encList encNat _).trans
      ((encRAMSparseSnapshot_regs_length_le r q.startSnap).trans
        (encRAMBlockQuery_startSnap_length_le r q))
  have hlen_eregs : (List.ofFn q.endSnap.regs).length ≤ N :=
    (length_le_length_encList encNat _).trans
      ((encRAMSparseSnapshot_regs_length_le r q.endSnap).trans
        (encRAMBlockQuery_endSnap_length_le r q))
  have hlen_swr : q.startSnap.writes.length ≤ N :=
    (length_le_length_encList encRAMWriteEntry _).trans
      ((encRAMSparseSnapshot_writes_length_le r q.startSnap).trans
        (encRAMBlockQuery_startSnap_length_le r q))
  have hlen_ewr : q.endSnap.writes.length ≤ N :=
    (length_le_length_encList encRAMWriteEntry _).trans
      ((encRAMSparseSnapshot_writes_length_le r q.endSnap).trans
        (encRAMBlockQuery_endSnap_length_le r q))
  have hpref_iff : prefilterFrames q.w N (encList encNat q.inputPrefix) = true ↔
      ∀ v ∈ q.inputPrefix, Fits q.w v := by
    rw [prefilterFrames_encList_iff encNat q.inputPrefix hlen_pref]
    refine forall₂_congr fun v _ => ?_
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    rfl
  have hregs_iff : ∀ (regs : Fin r → ℕ), (List.ofFn regs).length ≤ N →
      (prefilterFrames q.w N (encFinFn r encNat regs) = true ↔
        ∀ i : Fin r, Fits q.w (regs i)) := fun regs hlen => by
    change prefilterFrames q.w N (encList encNat (List.ofFn regs)) = true ↔ _
    rw [prefilterFrames_encList_iff encNat _ hlen]
    constructor
    · intro h i
      have := h (regs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le] at this
      exact this
    · intro h v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact h i
  have hsregs_iff := hregs_iff q.startSnap.regs hlen_sregs
  have heregs_iff := hregs_iff q.endSnap.regs hlen_eregs
  -- Phase 2: Prove both directions of the Boolean guard equivalence.
  unfold ramBlockStaticGuard
  dsimp only
  constructor
  · intro h
    split_ifs at h with h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, _⟩, _⟩ := h1
    obtain ⟨hsw_sort, hsw_addr, hsw_val⟩ := (checkWritesWF_iff q.w _).mp h2.1
    obtain ⟨hew_sort, hew_addr, hew_val⟩ := (checkWritesWF_iff q.w _).mp h2.2
    have hsw : q.startSnap.WellFormed q.w := ⟨hsregs_iff.mp hs6, hsw_sort, hsw_addr, hsw_val⟩
    have hew : q.endSnap.WellFormed q.w := ⟨heregs_iff.mp hs7, hew_sort, hew_addr, hew_val⟩
    exact ⟨hs1, hs2, Nat.size_le.mp hs3, hs4, hpref_iff.mp hs5, hsw, hew,
      (ramBlock_addrSet_subset_iff q hsw hew).mp h⟩
  · intro hok
    have hp1 : decide (q.steps ^ A_pow ≤ (N + 1) ^ B_pow) = true := decide_eq_true hok.steps_le
    have hp2 : decide (q.w ≤ K_w * (N.size + 1)) = true := decide_eq_true hok.w_le
    have hp3 : decide (q.inputTotalLen.size ≤ q.w) = true :=
      decide_eq_true (Nat.size_le.mpr hok.inputTotalLen_fits)
    have hp4 : decide (q.inputPrefix.length ≤ q.inputTotalLen) = true :=
      decide_eq_true hok.inputPrefix_len_le
    have hp5 := hpref_iff.mpr hok.inputPrefix_fits
    have hp6 := hsregs_iff.mpr hok.start_wf.regs_fit
    have hp7 := heregs_iff.mpr hok.end_wf.regs_fit
    have hp8 : prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.startSnap.writes) =
        true := (prefilterFrames_encList_iff encRAMWriteEntry _ hlen_swr).mpr fun e he =>
      length_encRAMWriteEntry_le q.w e (hok.start_wf.addr_fit e he) (hok.start_wf.val_fit e he)
    have hp9 : prefilterFrames (3 * q.w + 1) N (encList encRAMWriteEntry q.endSnap.writes) =
        true := (prefilterFrames_encList_iff encRAMWriteEntry _ hlen_ewr).mpr fun e he =>
      length_encRAMWriteEntry_le q.w e (hok.end_wf.addr_fit e he) (hok.end_wf.val_fit e he)
    have hwf1 : checkWritesWF q.w q.startSnap.writes = true :=
      (checkWritesWF_iff q.w _).mpr
        ⟨hok.start_wf.writes_sorted, hok.start_wf.addr_fit, hok.start_wf.val_fit⟩
    have hwf2 : checkWritesWF q.w q.endSnap.writes = true :=
      (checkWritesWF_iff q.w _).mpr
        ⟨hok.end_wf.writes_sorted, hok.end_wf.addr_fit, hok.end_wf.val_fit⟩
    dsimp only [N] at hp1 hp2 hp5 hp6 hp7 hp8 hp9
    rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hwf1, hwf2]
    simp only [Bool.and_self, ↓reduceIte]
    exact (ramBlock_addrSet_subset_iff q hok.start_wf hok.end_wf).mpr hok.addrSet_subset

private theorem blockSimInv_match_iff {r : ℕ} {q : RAMBlockQuery r}
    (hew : q.endSnap.WellFormed q.w) {st : BlockSimState} {s : State r}
    (hinv : BlockSimInv q st s) :
    ((st.pc == q.endSnap.pc) && (st.regs == List.ofFn q.endSnap.regs) &&
      (st.memTable == q.endSnap.writes)) = true ↔
      s = q.endSnap.toStatePref q.inputTotalLen q.inputPrefix := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hpc, hregs⟩, hmem⟩
    ext
    · rw [← hinv.pc_eq, hpc]
      rfl
    · rename_i i
      exact congrFun (List.ofFn_injective (hinv.regs_eq.symm.trans hregs)) i
    · rename_i addr
      dsimp only [RAMSparseSnapshot.toStatePref]
      rw [applyWrites_eq_of_strictlySorted _ _ hew.writes_sorted addr]
      cases hf : q.endSnap.writes.find? (fun e => decide (e.addr = addr)) with
      | some e =>
        have hmem_e : e ∈ st.memTable := hmem ▸ List.mem_of_find?_eq_some hf
        have hea : e.addr = addr := by
          have := List.find?_some hf
          simpa using this
        rw [← hea, ← hinv.memTable_vals e hmem_e]
      | none =>
        have hnot : addr ∉ q.endSnap.addrSet := by
          simp only [RAMSparseSnapshot.addrSet, List.mem_toFinset, List.mem_map, not_exists,
            not_and]
          intro e he hea
          have := List.find?_eq_none.mp hf e he
          simp [hea] at this
        exact hinv.outside_eq addr hnot
  · rintro rfl
    refine ⟨⟨hinv.pc_eq, hinv.regs_eq⟩, ?_⟩
    apply List.ext_getElem (by
      have := congrArg List.length hinv.memTable_addrs
      simpa using this)
    intro j hj1 hj2
    have ha_eq : st.memTable[j].addr = q.endSnap.writes[j].addr := by
      have := congrArg (fun l => l[j]?) hinv.memTable_addrs
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2] at this
      simpa using this
    have hv_eq : st.memTable[j].val = q.endSnap.writes[j].val := by
      rw [hinv.memTable_vals _ (List.getElem_mem hj1), ha_eq]
      dsimp only [RAMSparseSnapshot.toStatePref]
      rw [applyWrites_eq_of_strictlySorted _ _ hew.writes_sorted q.endSnap.writes[j].addr]
      have hmem_j : q.endSnap.writes[j] ∈ q.endSnap.writes := List.getElem_mem hj2
      cases hf : q.endSnap.writes.find? (fun e => decide (e.addr = q.endSnap.writes[j].addr)) with
      | none =>
        have := List.find?_eq_none.mp hf _ hmem_j
        simp at this
      | some e =>
        have hea : e.addr = q.endSnap.writes[j].addr := by
          have := List.find?_some hf
          simpa using this
        have hnd := nodup_map_addr_of_strictlySorted _ hew.writes_sorted
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
        have hkj : k = j := by
          have hidx : (⟨k, by simp [hk]⟩ :
              Fin (q.endSnap.writes.map RAMWriteEntry.addr).length) = ⟨j, by simp [hj2]⟩ :=
            List.nodup_iff_injective_getElem.mp hnd (by simpa using hea)
          exact congrArg Fin.val hidx
        subst hkj
        rfl
    exact congr (congrArg RAMWriteEntry.mk ha_eq) hv_eq

/-- Initial `BlockSimState` built from `ramBlockInitTable q` satisfies `BlockSimInv`. -/
theorem ramBlockInitState_inv {r : ℕ} (q : RAMBlockQuery r)
    (hfitLen : Fits q.w q.inputTotalLen)
    (hprefLen : q.inputPrefix.length ≤ q.inputTotalLen)
    (hprefFit : ∀ v ∈ q.inputPrefix, Fits q.w v)
    (hsw : q.startSnap.WellFormed q.w) (hew : q.endSnap.WellFormed q.w)
    (hsub : q.startSnap.addrSet ⊆ q.endSnap.addrSet) :
    BlockSimInv q ⟨true, q.w, q.inputTotalLen, q.inputPrefix, q.startSnap.pc,
      List.ofFn q.startSnap.regs, ramBlockInitTable q⟩
      (q.startSnap.toStatePref q.inputTotalLen q.inputPrefix) := by
  obtain ⟨haddrs, hvals⟩ := ramBlockInitTable_spec q hfitLen hprefLen hsw hew
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, haddrs, hvals, ⟨hsw.regs_fit, fun addr => ?_⟩,
    fun addr ha => ?_⟩
  · dsimp only [RAMSparseSnapshot.toStatePref]
    rw [applyWrites_eq_of_strictlySorted _ _ hsw.writes_sorted addr]
    cases hf : q.startSnap.writes.find? (fun e => decide (e.addr = addr)) with
    | some e => exact hsw.val_fit e (List.mem_of_find?_eq_some hf)
    | none =>
      cases addr with
      | zero => exact hfitLen
      | succ j =>
        dsimp only [RAMSparseSnapshot.initMemOfPrefix]
        rw [List.getD_eq_getElem?_getD]
        cases hg : q.inputPrefix[j]? with
        | none => exact Nat.two_pow_pos q.w
        | some v => exact hprefFit v (List.mem_of_getElem? hg)
  · dsimp only [RAMSparseSnapshot.toStatePref]
    rw [applyWrites_eq_of_strictlySorted _ _ hsw.writes_sorted addr]
    have hnone : q.startSnap.writes.find? (fun e => decide (e.addr = addr)) = none := by
      rw [List.find?_eq_none]
      intro e he
      simp only [decide_eq_true_eq]
      intro hea
      exact ha (hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, hea⟩)))
    rw [hnone]

/-- Exact correctness of `ramBlockDecider` for `RAMBlockLang`. -/
theorem ramBlockDecider_iff {r : ℕ} (p : Program .additive r) (A_pow B_pow K_w : ℕ)
    (q : RAMBlockQuery r) :
    ramBlockDecider p A_pow B_pow K_w q = true ↔ q ∈ RAMBlockLang p A_pow B_pow K_w := by
  unfold ramBlockDecider RAMBlockLang
  simp only [Set.mem_ofPred_eq]
  by_cases hg : ramBlockStaticGuard A_pow B_pow K_w q = true
  · rw [ite_eq_left hg]
    have hok := (ramBlockStaticGuard_iff q).mp hg
    have hinv₀ := ramBlockInitState_inv q hok.inputTotalLen_fits hok.inputPrefix_len_le
      hok.inputPrefix_fits hok.start_wf hok.end_wf hok.addrSet_subset
    cases hst : q.steps with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [blockSimInv_match_iff hok.end_wf hinv₀]
      constructor
      · intro heq
        exact ⟨hok, heq ▸ .refl _⟩
      · rintro ⟨_, hr⟩
        exact Runs.det (.refl _) hr.runs
    | succ m =>
      have hne : (m + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero m)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hpc_lt : q.startSnap.pc < p.length
      · rw [decide_eq_true hpc_lt, ite_eq_left rfl]
        constructor
        · intro hfin
          simp only [Bool.and_eq_true] at hfin
          obtain ⟨⟨⟨hf_ok, hf_pc⟩, hf_regs⟩, hf_mem⟩ := hfin
          have hiter := blockSimStep_iter_iff (p := p) hok.end_wf.writes_sorted _ _ hinv₀ (m + 1)
          obtain ⟨s_fin, hrun, hinv_fin⟩ := hiter.1 hf_ok
          have heq := (blockSimInv_match_iff hok.end_wf hinv_fin).mp (by
            simp only [Bool.and_eq_true]
            exact ⟨⟨hf_pc, hf_regs⟩, hf_mem⟩)
          exact ⟨hok, heq ▸ hrun⟩
        · rintro ⟨_, hrun⟩
          have hinv_fin :=
            (blockSimStep_iter_iff (p := p) hok.end_wf.writes_sorted _ _ hinv₀ (m + 1)).2 _ hrun
          have hm_ok := (blockSimInv_match_iff hok.end_wf hinv_fin).mpr rfl
          simp only [Bool.and_eq_true] at hm_ok ⊢
          obtain ⟨⟨hm_pc, hm_regs⟩, hm_mem⟩ := hm_ok
          exact ⟨⟨⟨hinv_fin.ok, hm_pc⟩, hm_regs⟩, hm_mem⟩
      · rw [decide_eq_false hpc_lt, ite_eq_right (by decide)]
        constructor
        · intro h
          cases h
        · rintro ⟨_, hrun⟩
          obtain ⟨mid, h1, _⟩ := RunsInWriteSet.split (m₁ := 1) (m₂ := m)
            (by simpa [Nat.add_comm] using hrun)
          cases h1 with
          | tail h0 hnext _ =>
            cases h0
            unfold Next WordRAM.step at hnext
            have hnone : p[q.startSnap.pc]? = none := List.getElem?_eq_none (by omega)
            simp [RAMSparseSnapshot.toStatePref, hnone] at hnext
  · rw [ite_eq_right hg]
    constructor
    · intro h
      cases h
    · rintro ⟨hok, _⟩
      exact absurd ((ramBlockStaticGuard_iff q).mpr hok) hg

end DeciderCorrectness

end Cslib.WordRAM
