/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence

/-!
# Three-Address-Space Word RAM State-Transition Bridge Tests

Concrete satisfying witnesses exercising the public API of
`CslibFrontier.DataStructure.WordRAM.AddressSpace`:

1. A deterministic resizable (`.full`) append-only buffer over `Basis.exact` instantiating
   `StateTransitionImpl.ofFn`, `DSCode.not_readsWidth_mapSimulates`, `.toStandard`,
   `seq_amortized`, `seq_program_amortized`, `not_execProgramSteps_halt`, `.toRandomized`,
   `Randomized.StateTransitionImpl.toObliviousSequenceImpl`, and
   `ObliviousSequenceImpl.seq_toExecProgramDist`.
2. A deterministic fixed-capacity (`.fixed`) single-cell register reusing the same `DSCode` and
   `StateTransitionImpl.ofFn` definitions without duplication.
3. A randomized fixed-capacity register using `CodeExecDist.rand` to sample and resample a uniform
   latent bit mask in `Fin 2`, instantiating `Randomized.StateTransitionImpl.ofFn`,
   `seq_expected_amortized`, `seq_toExecProgramDist`, and
   `Randomized.StateTransitionImpl.not_execProgramSteps_halt`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAMAddressSpace

open Cslib Cslib.WordRAM.AddressSpace Cslib.DataStructure
open Cslib.WordRAM (AddressSpace AddressSpaceStore Basis Cond Fits fits_zero ResizeMode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState SeqOutcome)
open scoped ENNReal

private theorem seqOp {resizeMode : ResizeMode} {B : Basis} {r w n₂ : ℕ}
    {o : Op (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {c₂ : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {x y : Data ThreeAddressSpacePort r}
    {post : Data ThreeAddressSpacePort r → (ThreeAddressSpacePort → ℕ) → Prop}
    (ho : o.eval w x = some y)
    (hc : CodeExecPeak w c₂ y
      (fun z pk => post z fun p => max ((x.addressSpaces p).frontier) (pk p)) n₂) :
    CodeExecPeak w (.seq (.op o) c₂) x post (n₂ + 1) :=
  (CodeExecPeak.seq (CodeExecPeak.op (post := fun z pk =>
      z = y ∧ pk = fun p => (x.addressSpaces p).frontier) ho ⟨rfl, rfl⟩)
    fun _ _ ⟨hy, hp⟩ => hy ▸ hp ▸ hc).mono (fun _ _ h => h) (Nat.add_comm 1 n₂).le

theorem bounded_tag_val (v : Fin 16) : (AddressSpace.ofList 8 [0, v.val]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact fits_zero 8
  · exact Nat.lt_trans v.isLt (by decide)

theorem bounded_tag_one : (AddressSpace.ofList 8 [1]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_singleton] at hx
  exact hx ▸ by decide

/-! ### Witness 1: Deterministic resizable (`.full`) append-only buffer -/

/-- Operations for the resizable append-only buffer witness. -/
inductive BufOp where
  | push (v : Fin 16)
  | len

/-- Result family for `BufOp`. -/
abbrev BufResult : BufOp → Type
  | .push _ => PUnit
  | .len => ℕ

/-- Functional transition function tracking buffer length. -/
@[expose] def bufStep (n : ℕ) : (o : BufOp) → ℕ × BufResult o
  | .push _ => (n + 1, .unit)
  | .len => (n, n)

/-- State-transition specification for the append-only buffer. -/
abbrev bufSpec : StateTransitionSpec := StateTransitionSpec.ofFn bufStep

/-- Resizable three-address-space code appending the input word (overwriting the demonic fill word)
on tag `0` and reporting `.state` frontier on nonzero tag. -/
@[expose] def bufCode : DSCode .full .exact 2 where
  initCode := .skip
  opCode :=
    .seq (.op (.load 0 .input 0))
      (.branch (.eq 0 1)
        (.seq (.grow 0 .state rfl)
          (.seq (.op (.const 1 1))
            (.seq (.op (.load 1 .input 1))
              (.op (.store .state rfl 0 1)))))
        (.seq (.op (.addressSpaceLen 1 .state))
          (.seq (.op (.const 0 0))
            (.op (.store .output rfl 0 1)))))

/-- Encode `BufOp` into a read-only 8-bit `.input` address space. -/
@[expose] def bufEncode : BufOp → AddressSpace
  | .push v => AddressSpace.ofList 8 [0, v.val]
  | .len => AddressSpace.ofList 8 [1]

/-- Output bank frontier allocated for each `BufOp`. -/
@[expose] def bufOutLen : BufOp → ℕ
  | .push _ => 0
  | .len => 1

/-- Decode the result of `BufOp` from the halting `.output` address space. -/
@[expose] def bufDecode : (o : BufOp) → AddressSpace → Option (BufResult o)
  | .push _, _ => some .unit
  | .len, out => out.read? 0

theorem buf_push_exec {n : ℕ} {st : AddressSpace} (v : Fin 16)
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 (n + 1)) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode (.push v)) 8 0))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak (n + 1) 2 0 p) 6 ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n + 1 := by
  have hv8 : Fits 8 v.val := Nat.lt_trans v.isLt (by decide)
  let s0 := callStore st (bufEncode (.push v)) 8 0
  let st' : AddressSpace := ⟨8, n + 1, Function.update st.mem n v.val⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (fun _ : Fin 2 => 0) 0 n) 1 v.val,
      Function.update s0 .state st'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) =
      some ((Data.init (r := 2) s0).set 0 0) := by
    simp [Op.eval, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, fits_zero]
  refine ⟨y, ?_, ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, st'], by simp [y, st']⟩
  · refine seqOp h1 (.branch_pos (by simp [Cond.Holds, Data.init, Data.set]) ?_)
    refine (CodeExecPeak.seq
      (CodeExecPeak.grow (by simpa [Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
          packDSStore, hf] using hfit)
        (post := fun z pk => ∃ fill t', st.push? fill = some t' ∧
          z = (((Data.init (r := 2) s0).set 0 0).setAddressSpace .state t').set 0 n ∧
          pk = fun p => (z.addressSpaces p).frontier)
        fun fill t' ht' => ⟨fill, t', by simpa [Data.init, Data.set, s0, callStore,
          threeAddressSpaceStore, packDSStore] using ht', by simp [Data.init, Data.set, s0,
          callStore, threeAddressSpaceStore, packDSStore, hf], rfl⟩) ?_).mono
      (fun _ _ h => h) (Nat.add_comm 1 3).le
    rintro _ _ ⟨fill, t', ht', rfl, rfl⟩
    obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp ht'
    refine seqOp (by
        simp [Op.eval, Data.put, show Fits 8 1 by decide]
        rfl) ?_
    refine seqOp (by
        simp [Op.eval, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, packDSStore, bufEncode, AddressSpace.ofList, AddressSpace.read?,
          Data.put, hv8]
        rfl) ?_
    refine .op (by
        simp [Op.eval, Data.setAddressSpace, AddressSpace.write?, hw, hf, hv8,
          Function.update_idem]
        rfl) ?_
    refine ⟨by ext i <;> simp [y, s0, callStore, threeAddressSpaceStore, bufEncode,
        AddressSpace.ofList, st'],
      fun p => by cases p <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
        Data.set, Data.setAddressSpace, bufEncode, AddressSpace.ofList, zeroAddressSpace,
        threeAddressSpacePeak, hf]⟩
  · by_cases hEq : a = n
    · simpa [y, st', hEq] using hv8
    · simp only [y, st', Function.update_self] at ha ⊢
      rw [Function.update_of_ne hEq]
      simpa only [hw] using hb.1 a (by omega)
  · simp only [y, st', Function.update_self] at ha ⊢
    simpa only [Function.update_of_ne (show a ≠ n by omega)] using hb.2 a (by omega)

theorem buf_len_exec {n : ℕ} {st : AddressSpace}
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 n) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode .len) 8 1))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak n 1 1 p) 6 ∧
      bufDecode .len (y.addressSpaces .output) = some n ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n := by
  let s0 := callStore st (bufEncode .len) 8 1
  let out' : AddressSpace := ⟨8, 1, Function.update (fun _ => 0) 0 n⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (Function.update (fun _ : Fin 2 => 0) 0 1) 1 n) 0 0,
      Function.update s0 .output out'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) =
      some ((Data.init (r := 2) s0).set 0 1) := by
    simp [Op.eval, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, show Fits 8 1 by decide]
  have hst : (y.addressSpaces .state) = st := by
    simp [y, s0, callStore, threeAddressSpaceStore, packDSStore]
  refine ⟨y, ?_, by simp [y, bufDecode, out', AddressSpace.read?], hst ▸ hb, hst ▸ hw, hst ▸ hf⟩
  refine seqOp h1 (.branch_neg (by simp [Cond.Holds, Data.init, Data.set]) ?_)
  refine seqOp (by
      simp [Op.eval, Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
        packDSStore, Data.put, hf, hfit]
      rfl) ?_
  refine seqOp (by
      simp [Op.eval, Data.put, fits_zero]
      rfl) ?_
  refine .op (by
      simp [Op.eval, Data.set, packDSStore, zeroAddressSpace, AddressSpace.write?, hfit]
      rfl) ?_
  exact ⟨by ext i <;> simp [y, s0, callStore, threeAddressSpaceStore, Data.setAddressSpace,
      zeroAddressSpace, out'],
    fun p => by cases p <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
      Data.set, bufEncode, AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak, hf]⟩

/-- Deterministic `.full` certificate for `bufCode` at width `8`. -/
abbrev bufImpl : StateTransitionImpl bufCode bufSpec 8 8 0 :=
  StateTransitionImpl.ofFn
    (spaceBound := id)
    (peakSpaceBound := fun n o => match o with | .push _ => n + 1 | .len => n)
    (initTime := 0)
    (charge := fun _ _ => 6)
    (rep := fun n st => st.Bounded ∧ st.width = 8 ∧ st.frontier = n)
    (initInput := AddressSpace.empty 8)
    (encodeOp := bufEncode)
    (outLen := bufOutLen)
    (decodeOp := bufDecode)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun o _ =>
      match o with | .push v => bounded_tag_val v | .len => bounded_tag_one)
    (bounded := fun ⟨hb, hw, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf⟩ => hf.le)
    (init_exec := fun _ =>
      ⟨.init (callStore (zeroAddressSpace 8 0) (.empty 8) 8 0),
        .skip ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
        ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩, le_rfl⟩)
    (step_exec := fun o ⟨hb, hw, hf⟩ _ hfit =>
      match o with
      | .push v =>
        let ⟨y, he, hr⟩ := buf_push_exec v hb hw hf hfit
        ⟨y, 6, he, rfl, hr, le_rfl⟩
      | .len =>
        let ⟨y, he, hd, hr⟩ := buf_len_exec hb hw hf hfit
        ⟨y, 6, he, hd, hr, le_rfl⟩)

theorem buf_standard_not_readsWidth : ¬bufCode.toStandard.ReadsWidth :=
  DSCode.not_readsWidth_mapSimulates .exactStandard fun h => by
    rcases h with h | h <;> simp [bufCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h

theorem buf_seq_amortized :
    let ops : List BufOp := [.push ⟨5, by decide⟩, .len]
    ∃ y₀ tr s_fin st_fin t_ops,
      CodeExecPeak 8 bufCode.toStandard.initCode (.init bufImpl.toStandard.initStore)
        (fun z peak => z = y₀ ∧ ∀ p, peak p ≤ bufImpl.toStandard.initPeakBound p) 0 ∧
      bufImpl.toStandard.ExecSteps 0 (y₀.addressSpaces .state) ops tr s_fin st_fin t_ops ∧
      t_ops ≤ 12 := by
  obtain ⟨y₀, tr, s_fin, st_fin, t_ops, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    bufImpl.toStandard.seq_amortized [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, _, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  exact ⟨y₀, tr, s_fin, st_fin, t_ops, hinit, hsteps, by
    simpa [bufSpec, bufStep, StateTransitionImpl.mapSimulates] using hbound⟩

theorem buf_seq_program_amortized :
    ∃ fin₀ tr s_fin st_fin t_prog,
      DemonicHaltsPeak 8 bufCode.initProg (.init bufImpl.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufImpl.initPeakBound p) 1 ∧
      bufImpl.ExecProgramSteps bufCode.opProg 0 (fin₀ .state)
        [.push ⟨5, by decide⟩, .len] tr s_fin st_fin t_prog ∧
      t_prog ≤ 14 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    bufImpl.seq_program_amortized [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, _, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [bufSpec, StateTransitionSpec.canonicalTranscript, StateTransitionSpec.stepFn,
    StateTransitionSpec.totalCostTranscript, bufStep] at hbound
  exact ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, by omega⟩

theorem buf_not_halt {st st_fin : AddressSpace} {tr : bufSpec.Transcript} {s_fin t_prog : ℕ} :
    ¬bufImpl.ExecProgramSteps [.halt] 1 st [.len] tr s_fin st_fin t_prog :=
  bufImpl.not_execProgramSteps_halt fun _ a hstep ⟨hdec, _⟩ => by
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn 1 .len _ a).mp hstep)
    simp [bufDecode, bufOutLen, zeroAddressSpace, AddressSpace.read?, bufSpec, bufStep,
      StateTransitionSpec.stepFn] at hdec

private theorem buf_validTranscript_le : ∀ {s₀ s : ℕ} {tr : bufSpec.Transcript},
    bufSpec.ValidTranscript s₀ tr s → s ≤ s₀ + tr.ops.length
  | _, _, [], .nil _ => le_rfl
  | s₀, _, ⟨.push _, _, s₁⟩ :: tr, .cons _ _ hstep hrest => by
    have ih := buf_validTranscript_le hrest
    obtain ⟨hs', _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ _ _).mp hstep)
    have hEq : s₁ = s₀ + 1 := hs'
    rw [hEq] at ih
    simp only [StateTransitionSpec.Transcript.ops, List.map_cons, List.length_cons] at ih ⊢
    omega
  | s₀, _, ⟨.len, _, s₁⟩ :: tr, .cons _ _ hstep hrest => by
    have ih := buf_validTranscript_le hrest
    obtain ⟨hs', _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ _ _).mp hstep)
    have hEq : s₁ = s₀ := hs'
    rw [hEq] at ih
    simp only [StateTransitionSpec.Transcript.ops, List.map_cons, List.length_cons] at ih ⊢
    omega

theorem buf_toOblivious_program :
    let S := bufSpec.toObliviousSequenceSpec 0
    let C := bufImpl.toRandomized.toObliviousSequenceImpl
      (fun pref => pref.length) (fun pref _ => pref.length + 1) (fun _ => 6)
      (fun _ _ htr => by
        dsimp only [StateTransitionImpl.toRandomized, id]
        have h := buf_validTranscript_le htr
        omega)
      (fun _ _ o htr _ => by
        have h := buf_validTranscript_le htr
        cases o <;> dsimp only [StateTransitionImpl.toRandomized] <;> omega)
    ∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog : ℝ≥0∞),
      S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
      Randomized.ExecProgramSteps S C.Latent 8 8 8 C.spaceBound C.peakSpaceBound C.encodeOp
        C.outLen C.decodeOp bufCode.opProg [] [.push ⟨5, by decide⟩, .len]
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      T_prog ≤ 14 := by
  intro S C
  have hf1 : Fits 8 1 := by decide
  have hf2 : Fits 8 2 := by decide
  obtain ⟨ν₀, ν_final, T_prog, _, hex, _, hcon, hcost⟩ :=
    C.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ ⟨hf1, hf2, trivial⟩
  refine ⟨ν₀, ν_final, T_prog, hcon, hex, ?_⟩
  simp only [C, StateTransitionImpl.toRandomized,
    Randomized.StateTransitionImpl.toObliviousSequenceImpl,
    Randomized.ObliviousSequenceImpl.totalCharge, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, Nat.cast_zero, zero_add] at hcost
  norm_num at hcost
  refine (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp ?_
  norm_num
  exact hcost

/-! ### Witness 2: Deterministic fixed-capacity (`.fixed`) register -/

/-- Operations for the fixed single-cell register witness. -/
inductive RegOp where
  | set (v : Fin 16)
  | get

/-- Result family for `RegOp`. -/
abbrev RegResult : RegOp → Type
  | .set _ => PUnit
  | .get => ℕ

/-- Functional transition function for the fixed single-cell register. -/
@[expose] def regStep (cur : ℕ) : (o : RegOp) → ℕ × RegResult o
  | .set v => (v.val, .unit)
  | .get => (cur, cur)

/-- State-transition specification for the fixed register. -/
abbrev regSpec : StateTransitionSpec := StateTransitionSpec.ofFn regStep

/-- Fixed-capacity three-address-space code sharing `DSCode` with `resizeMode := .fixed`. -/
@[expose] def regCode : DSCode .fixed .standard 2 where
  initCode := .skip
  opCode :=
    .seq (.op (.load 0 .input 0))
      (.branch (.eq 0 1)
        (.seq (.op (.const 1 1))
          (.seq (.op (.load 1 .input 1))
            (.op (.store .state rfl 0 1))))
        (.seq (.op (.const 0 0))
          (.seq (.op (.load 1 .state 0))
            (.op (.store .output rfl 0 1)))))

/-- Encode `RegOp` into a read-only 8-bit `.input` address space. -/
@[expose] def regEncode : RegOp → AddressSpace
  | .set v => AddressSpace.ofList 8 [0, v.val]
  | .get => AddressSpace.ofList 8 [1]

theorem reg_set_exec {st : AddressSpace} (v : Fin 16)
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = 1) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 regCode.opCode (.init (callStore st (regEncode (.set v)) 8 0))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 1 2 0 p) 5 ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = 1 ∧ (y.addressSpaces .state).mem 0 = v.val := by
  have hv8 : Fits 8 v.val := Nat.lt_trans v.isLt (by decide)
  let s0 := callStore st (regEncode (.set v)) 8 0
  let st' : AddressSpace := ⟨8, 1, Function.update st.mem 0 v.val⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (fun _ : Fin 2 => 0) 0 0) 1 v.val,
      Function.update s0 .state st'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) =
      some ((Data.init (r := 2) s0).set 0 0) := by
    simp [Op.eval, Data.init, s0, callStore, threeAddressSpaceStore, packDSStore,
      regEncode, AddressSpace.ofList, AddressSpace.read?, Data.put, fits_zero]
  refine ⟨y, ?_, ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, st'], by simp [y, st'],
    by simp [y, st']⟩
  · refine seqOp h1 (.branch_pos (by simp [Cond.Holds, Data.init, Data.set]) ?_)
    refine seqOp (by
        simp [Op.eval, Data.put, show Fits 8 1 by decide]
        rfl) ?_
    refine seqOp (by
        simp [Op.eval, Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
          packDSStore, regEncode, AddressSpace.ofList, AddressSpace.read?, Data.put, hv8]
        rfl) ?_
    exact .op (by
        simp [Op.eval, Data.setAddressSpace, packDSStore, AddressSpace.write?, hw, hf, hv8]
        rfl)
      ⟨by ext i <;> simp [y, s0, callStore, threeAddressSpaceStore, regEncode,
          AddressSpace.ofList, st'],
        fun p => by cases p <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore,
          Data.init, Data.set, regEncode, AddressSpace.ofList, zeroAddressSpace,
          threeAddressSpacePeak, hf]⟩
  · simp only [y, st', Function.update_self] at ha ⊢
    obtain rfl : a = 0 := by omega
    simpa only [Function.update_self] using hv8
  · simp only [y, st', Function.update_self] at ha ⊢
    simpa only [Function.update_of_ne (show a ≠ 0 by omega)] using hb.2 a (by omega)

theorem reg_get_exec {cur : ℕ} {st : AddressSpace}
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = 1) (hmem : st.mem 0 = cur) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 regCode.opCode (.init (callStore st (regEncode .get) 8 1))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 1 1 1 p) 6 ∧
      (y.addressSpaces .output).read? 0 = some cur ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = 1 ∧ (y.addressSpaces .state).mem 0 = cur := by
  have hcur : Fits 8 cur := hmem ▸ hw ▸ hb.1 0 (by omega)
  let s0 := callStore st (regEncode .get) 8 1
  let out' : AddressSpace := ⟨8, 1, Function.update (fun _ => 0) 0 cur⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (fun _ : Fin 2 => 0) 0 0) 1 cur,
      Function.update s0 .output out'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) =
      some ((Data.init (r := 2) s0).set 0 1) := by
    simp [Op.eval, Data.init, s0, callStore, threeAddressSpaceStore, packDSStore,
      regEncode, AddressSpace.ofList, AddressSpace.read?, Data.put, show Fits 8 1 by decide]
  have hst : (y.addressSpaces .state) = st := by
    simp [y, s0, callStore, threeAddressSpaceStore, packDSStore]
  refine ⟨y, ?_, by simp [y, out', AddressSpace.read?],
    hst ▸ hb, hst ▸ hw, hst ▸ hf, hst ▸ hmem⟩
  refine seqOp h1 (.branch_neg (by simp [Cond.Holds, Data.init, Data.set]) ?_)
  refine seqOp (by
      simp [Op.eval, Data.put, fits_zero]
      rfl) ?_
  refine seqOp (by
      simp [Op.eval, Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
        packDSStore, AddressSpace.read?, hf, hmem, Data.put, hcur]
      rfl) ?_
  refine .op (by
      simp [Op.eval, packDSStore, zeroAddressSpace, AddressSpace.write?, hcur]
      rfl) ?_
  exact ⟨by ext i <;> simp [y, s0, callStore, threeAddressSpaceStore, Data.setAddressSpace,
      zeroAddressSpace, out'],
    fun p => by cases p <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
      Data.set, regEncode, AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak, hf]⟩

/-- Deterministic `.fixed` certificate reusing `StateTransitionImpl.ofFn`. -/
abbrev regImpl : StateTransitionImpl regCode regSpec 8 8 0 :=
  StateTransitionImpl.ofFn
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 0)
    (charge := fun _ _ => 6)
    (rep := fun cur st => st.Bounded ∧ st.width = 8 ∧ st.frontier = 1 ∧ st.mem 0 = cur)
    (initInput := AddressSpace.empty 8)
    (encodeOp := regEncode)
    (outLen := fun o => match o with | .set _ => 0 | .get => 1)
    (decodeOp := fun o out => match o with | .set _ => some .unit | .get => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun o _ =>
      match o with | .set v => bounded_tag_val v | .get => bounded_tag_one)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := fun _ =>
      ⟨.init (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0),
        .skip ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
        ⟨bounded_zeroAddressSpace 8 1, rfl, rfl, rfl⟩, le_rfl⟩)
    (step_exec := fun o ⟨hb, hw, hf, hm⟩ _ _ =>
      match o with
      | .set v =>
        let ⟨y, he, hr⟩ := reg_set_exec v hb hw hf
        ⟨y, 5, he, rfl, hr, by omega⟩
      | .get =>
        let ⟨y, he, hd, hr⟩ := reg_get_exec hb hw hf hm
        ⟨y, 6, he, hd, hr, le_rfl⟩)

theorem reg_fixed_program_amortized :
    ∃ fin₀ tr s_fin st_fin t_prog,
      DemonicHaltsPeak 8 regCode.initProg (.init regImpl.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ regImpl.initPeakBound p) 1 ∧
      regImpl.ExecProgramSteps regCode.opProg 0 (fin₀ .state)
        [.set ⟨9, by decide⟩, .get] tr s_fin st_fin t_prog := by
  have h1 : Fits 8 1 := by decide
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, _⟩ :=
    regImpl.seq_program_amortized [.set ⟨9, by decide⟩, .get] h1
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨h1, fun _ _ _ => ⟨h1, fun _ _ _ => trivial⟩⟩
  exact ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps⟩

/-! ### Witness 3: Genuine randomized witness using `CodeExecDist.rand` -/

/-- Randomized code storing a freshly sampled uniform bit (`Fin 2`) in `.state[0]` during init
and resampling a uniform bit into `.state[0]` while writing `1` to `.output[0]` on each step. -/
@[expose] def coinCode : DSCode .fixed .standard 2 where
  initCode :=
    .seq (.op (.const 1 1))
      (.seq (.rand 1 1)
        (.op (.store .state rfl 0 1)))
  opCode :=
    .seq (.op (.const 1 1))
      (.seq (.rand 1 1)
        (.seq (.op (.store .state rfl 0 1))
          (.seq (.op (.const 1 1))
            (.op (.store .output rfl 0 1)))))

/-- Single-operation specification returning `1 : ℕ` on every call. -/
abbrev pingSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn fun (_ : Unit) (_ : Unit) => ((), (1 : ℕ))

@[expose] def coinInitData (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  ⟨Function.update (fun _ : Fin 2 => 0) 1 k.val,
    Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩⟩

@[expose] def coinStepData (st : AddressSpace) (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let s0 := callStore st (.empty 8) 8 1
  let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 k.val⟩
  ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
    Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩

theorem coin_init_code :
    CodeExecDist 8 coinCode.initCode (.init (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0))
      (threeAddressSpacePeak 1 0 0) 3 ((ProbComp.unifFin 1).eval.map coinInitData) := by
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  have hpeak : ∀ p, (init p).frontier ≤ threeAddressSpacePeak 1 0 0 p := fun p => by
    cases p <;> exact le_rfl
  have h1 : Fits 8 1 := by decide
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) init).set 1 1
  have hrest : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.seq (.rand 1 1) (.op (.store .state rfl 0 1)))
      x1 (threeAddressSpacePeak 1 0 0) 2
      ((ProbComp.unifFin 1).eval.map coinInitData) := by
    let postFn (z : Data ThreeAddressSpacePort 2) : Data ThreeAddressSpacePort 2 :=
      ⟨Function.update (fun _ : Fin 2 => 0) 1 (z.regs 1),
        Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 (z.regs 1)⟩⟩
    have hrand : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
        8 (.rand 1 1) x1 (threeAddressSpacePeak 1 0 0) 1
        ((ProbComp.unifFin 1).eval.map fun k => x1.set 1 k.val) :=
      CodeExecDist.rand hpeak h1
    refine (CodeExecDist.seq_const (B₂ := 1) (μ₂ := fun z => PMF.pure (postFn z)) hrand
      (fun z hz => ?_) (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hk8 : Fits 8 k.val := Nat.lt_trans k.isLt (by decide)
      have hev : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .state rfl 0 1) (x1.set 1 k.val) = some (postFn (x1.set 1 k.val)) := by
        simp [Op.eval, x1, postFn, Data.init, Data.set, Data.setAddressSpace, init, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?, hk8,
          Function.update_idem]
      simpa only [Nat.cast_one] using CodeExecDist.of_codeExecPeak (.op hev ⟨rfl, hpeak⟩)
    · rw [PMF.bind_map]
      exact PMF.bind_pure_comp (fun k : Fin 2 => postFn (x1.set 1 k.val)) (ProbComp.unifFin 1).eval
  have h0 : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.op (.const 1 1)) (.init init) (threeAddressSpacePeak 1 0 0) 1 (PMF.pure x1) := by
    simpa only [Nat.cast_one] using
      CodeExecDist.of_codeExecPeak (w := 8) (x := Data.init (r := 2) init)
        (.op (by simp [Op.eval, Data.put, h1, x1]) ⟨rfl, hpeak⟩)
  exact (CodeExecDist.seq_pure h0 hrest).congr_dist rfl (by norm_num)

theorem coin_step_code {st : AddressSpace} (hw : st.width = 8) (hf : st.frontier = 1) :
    CodeExecDist 8 coinCode.opCode (.init (callStore st (.empty 8) 8 1))
      (threeAddressSpacePeak 1 0 1) 5 ((ProbComp.unifFin 1).eval.map (coinStepData st)) := by
  let s0 := callStore st (.empty 8) 8 1
  have h1 : Fits 8 1 := by decide
  have hpeak : ∀ q, (s0 q).frontier ≤ threeAddressSpacePeak 1 0 1 q := fun q => by
    cases q <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace,
      threeAddressSpacePeak, AddressSpace.empty, hf]
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 1 1
  have hrest : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.seq (.rand 1 1) (.seq (.op (.store .state rfl 0 1))
      (.seq (.op (.const 1 1)) (.op (.store .output rfl 0 1)))))
      x1 (threeAddressSpacePeak 1 0 1) 4
      ((ProbComp.unifFin 1).eval.map (coinStepData st)) := by
    let postFn (z : Data ThreeAddressSpacePort 2) : Data ThreeAddressSpacePort 2 :=
      let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 (z.regs 1)⟩
      ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
        Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩
    have hrand : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
        8 (.rand 1 1) x1 (threeAddressSpacePeak 1 0 1) 1
        ((ProbComp.unifFin 1).eval.map fun k => x1.set 1 k.val) :=
      CodeExecDist.rand hpeak h1
    refine (CodeExecDist.seq_const (B₂ := 3) (μ₂ := fun z => PMF.pure (postFn z)) hrand
      (fun z hz => ?_) (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hk8 : Fits 8 k.val := Nat.lt_trans k.isLt (by decide)
      let st1 : AddressSpace := ⟨8, 1, Function.update st.mem 0 k.val⟩
      let x2 : Data ThreeAddressSpacePort 2 := (x1.set 1 k.val).setAddressSpace .state st1
      have hpeak2 : ∀ q, (x2.addressSpaces q).frontier ≤ threeAddressSpacePeak 1 0 1 q := by
        intro q
        cases q <;> simp [x2, x1, st1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, threeAddressSpacePeak,
          AddressSpace.empty]
      have hev1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .state rfl 0 1) (x1.set 1 k.val) = some x2 := by
        simp [Op.eval, x1, x2, st1, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, packDSStore, AddressSpace.write?, hw, hf, hk8]
      have hev3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .output rfl 0 1) (x2.set 1 1) = some (postFn (x1.set 1 k.val)) := by
        simp [Op.eval, x1, x2, st1, postFn, Data.init, Data.set, Data.setAddressSpace, s0,
          callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          h1, Function.update_idem]
      refine (CodeExecDist.seq_pure (.of_codeExecPeak (.op hev1 ⟨rfl, hpeak⟩))
        (CodeExecDist.seq_pure
          (.of_codeExecPeak (.op (by simp [Op.eval, Data.put, h1]) ⟨rfl, hpeak2⟩))
          (.of_codeExecPeak (.op hev3 ⟨rfl, hpeak2⟩)))).congr_dist rfl (by norm_num)
    · rw [PMF.bind_map]
      exact PMF.bind_pure_comp (fun k : Fin 2 => postFn (x1.set 1 k.val)) (ProbComp.unifFin 1).eval
  have h0 : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.op (.const 1 1)) (.init s0) (threeAddressSpacePeak 1 0 1) 1 (PMF.pure x1) := by
    simpa only [Nat.cast_one] using
      CodeExecDist.of_codeExecPeak (w := 8) (x := Data.init (r := 2) s0)
        (.op (by simp [Op.eval, Data.put, h1, x1]) ⟨rfl, hpeak⟩)
  exact (CodeExecDist.seq_pure h0 hrest).congr_dist rfl (by norm_num)

/-- Genuine randomized `Randomized.StateTransitionImpl` backed by `CodeExecDist.rand`. -/
noncomputable abbrev coinImpl : Randomized.StateTransitionImpl coinCode pingSpec 8 8 () :=
  Randomized.StateTransitionImpl.ofFn
    (Seed := Fin 2)
    (seedLaw := fun _ => (ProbComp.unifFin 1).eval)
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 3)
    (charge := fun _ _ => 5)
    (rep := fun θ _ st => st.Bounded ∧ st.width = 8 ∧ st.frontier = 1 ∧ st.mem 0 = θ.val)
    (initInput := AddressSpace.empty 8)
    (encodeOp := fun _ => AddressSpace.empty 8)
    (outLen := fun _ => 1)
    (decodeOp := fun _ out => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 8)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := fun _ => by
      let ν₀ := (ProbComp.unifFin 1).eval.map fun k => (k, (coinInitData k).addressSpaces)
      refine ⟨ν₀, ⟨_, coin_init_code, ?_⟩,
        fun θ => by simp [ν₀, PMF.map_comp], fun _ hp => ?_⟩
      · rw [PMF.map_comp, PMF.map_comp]
        rfl
      · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
        refine ⟨⟨⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [coinInitData], by simp [coinInitData],
          by simp [coinInitData]⟩, le_rfl⟩
        · simp only [coinInitData, Function.update_self] at ha ⊢
          obtain rfl : a = 0 := by omega
          exact Nat.lt_trans k.isLt (by decide)
        · simp only [coinInitData, Function.update_self] at ha ⊢
          simp [show a ≠ 0 by omega])
    (step_exec := fun _ ν _ _ _ hsupp => by
      let μ_step (p : Fin 2 × AddressSpace) :=
        (ProbComp.unifFin 1).eval.map fun k => (k, (coinStepData p.2 k).addressSpaces)
      refine ⟨μ_step, fun _ => 5, fun p hp => ?_,
        fun θ' => by
          have hm : (ν.bind μ_step).map Prod.fst = (ProbComp.unifFin 1).eval := by
            rw [PMF.map_bind]
            have hconst : (fun p => (μ_step p).map Prod.fst) = fun _ => (ProbComp.unifFin 1).eval :=
              funext fun _ => by
                rw [PMF.map_comp]
                exact PMF.map_id _
            rw [hconst, PMF.bind_const]
          rw [hm, one_mul],
        by simp [ENNReal.tsum_mul_right, ν.tsum_coe]⟩
      obtain ⟨hb, hw, hf, _⟩ := hsupp p hp
      refine ⟨⟨_, coin_step_code hw hf, ?_⟩, fun _ hq => ?_⟩
      · rw [PMF.map_comp, PMF.map_comp]
        rfl
      · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        refine ⟨by simp [coinStepData, AddressSpace.read?],
          ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [coinStepData], by simp [coinStepData],
          by simp [coinStepData]⟩
        · dsimp only at ha ⊢
          have hst : (coinStepData p.2 k).addressSpaces .state =
              ⟨8, 1, Function.update p.2.mem 0 k.val⟩ := by simp [coinStepData]
          rw [hst] at ha ⊢
          dsimp only at ha ⊢
          obtain rfl : a = 0 := by omega
          exact Nat.lt_trans k.isLt (by decide)
        · dsimp only at ha ⊢
          have hst : (coinStepData p.2 k).addressSpaces .state =
              ⟨8, 1, Function.update p.2.mem 0 k.val⟩ := by simp [coinStepData]
          rw [hst] at ha ⊢
          dsimp only at ha ⊢
          simp [show a ≠ 0 by omega, hb.2 a (by omega)])

theorem coin_seq_expected_amortized :
    ∃ (ν₀ : PMF (coinImpl.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops C_ops : ℝ≥0∞),
      Randomized.CodeExecStore 8 coinCode.initCode coinImpl.initStore coinImpl.initPeakBound 3
        (ν₀.map Prod.snd) ∧
      coinImpl.ExecSteps [(), ()] (ν₀.map (CoupledState.lift ())) ν_final T_ops C_ops ∧
      3 + T_ops ≤ 3 + 0 + C_ops := by
  have h1 : Fits 8 1 := by decide
  obtain ⟨ν₀, ν_final, T_ops, C_ops, hinit, _, hex, _, _, hamort⟩ :=
    coinImpl.seq_expected_amortized [(), ()] h1
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨h1, fun _ _ _ => ⟨h1, fun _ _ _ => trivial⟩⟩
  exact ⟨ν₀, ν_final, T_ops, C_ops, hinit, hex, by simpa using hamort⟩

theorem coin_seq_toExecProgramDist :
    ∃ (ν₀ : PMF (coinImpl.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog C_ops : ℝ≥0∞),
      ExecProgramDist 8 coinCode.initProg ⟨0, .init coinImpl.initStore⟩ coinImpl.initPeakBound 4
        (ν₀.map Prod.snd) ∧
      coinImpl.ExecProgramSteps coinCode.opProg [(), ()] (ν₀.map (CoupledState.lift ()))
        ν_final T_prog C_ops ∧
      4 + T_prog ≤ 4 + 0 + C_ops + 2 := by
  have h1 : Fits 8 1 := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, _, hex, _, hamort⟩ :=
    coinImpl.seq_toExecProgramDist [(), ()] h1
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨h1, fun _ _ _ => ⟨h1, fun _ _ _ => trivial⟩⟩
  refine ⟨ν₀, ν_final, T_prog, C_ops, ?_, hex, ?_⟩
  · norm_num at hinit
    exact hinit
  · norm_num at hamort ⊢
    simpa using hamort

theorem coin_not_halt {store : AddressSpaceStore ThreeAddressSpacePort}
    {ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort))}
    {T_prog C_ops : ℝ≥0∞} :
    ¬coinImpl.ExecProgramSteps [.halt] [()] (PMF.pure ⟨(0 : Fin 2), (), store⟩)
      ν_final T_prog C_ops :=
  coinImpl.not_execProgramSteps_halt (t := ⟨(0 : Fin 2), (), store⟩) (by simp)
    fun _ _ a hstep ⟨hdec, _⟩ => by
      obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((pingSpec.step_iff_stepFn () () _ a).mp hstep)
      simp [zeroAddressSpace, AddressSpace.read?, pingSpec] at hdec

end CslibFrontierTests.DataStructure.WordRAMAddressSpace

end
