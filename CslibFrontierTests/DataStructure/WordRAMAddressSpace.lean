/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence

set_option linter.privateModule false

/-!
# Three-Address-Space Word RAM State-Transition Bridge Tests

Concrete private satisfying witnesses and anonymous `example` checks (exporting zero public
declarations) exercising `CslibFrontier.DataStructure.WordRAM.AddressSpace`:

1. A deterministic resizable (`.full`) append-only buffer over `Basis.exact` instantiating
   `StateTransitionImpl.ofFn`, `DSCode.not_readsWidth_mapSimulates`, `.toStandard`, `StepExec`,
   `toImpl`, `toAmortized`, `seq_amortized`, `seq_program_amortized`, `not_execProgramSteps_halt`,
   `.toRandomized`, `Randomized.StateTransitionImpl.toObliviousSequenceImpl`,
   `ObliviousSequenceImpl.seq_toExecProgramDist`, and `Randomized.not_execProgramSteps_halt`.
2. A randomized fixed-capacity (`.fixed`) register reusing `DSCode` with `CodeExecDist.rand` to
   sample and resample a uniform latent bit in `Fin 2`, instantiating
   `Randomized.StateTransitionImpl.ofFn`, `seq_toExecProgramDist`, and
   `Randomized.StateTransitionImpl.not_execProgramSteps_halt`.
-/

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

private theorem bounded_tag_val (v : Fin 16) : (AddressSpace.ofList 8 [0, v.val]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact fits_zero 8
  · exact Nat.lt_trans v.isLt (by decide)

private theorem bounded_tag_one : (AddressSpace.ofList 8 [1]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_singleton] at hx
  exact hx ▸ by decide

/-! ### Witness 1: Deterministic resizable (`.full`) append-only buffer -/

private inductive BufOp where
  | push (v : Fin 16)
  | len

private abbrev BufResult : BufOp → Type
  | .push _ => PUnit
  | .len => ℕ

private def bufStep (n : ℕ) : (o : BufOp) → ℕ × BufResult o
  | .push _ => (n + 1, .unit)
  | .len => (n, n)

private abbrev bufSpec : StateTransitionSpec := StateTransitionSpec.ofFn bufStep

private def bufCode : DSCode .full .exact 2 where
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

private def bufEncode : BufOp → AddressSpace
  | .push v => AddressSpace.ofList 8 [0, v.val]
  | .len => AddressSpace.ofList 8 [1]

private def bufOutLen : BufOp → ℕ
  | .push _ => 0
  | .len => 1

private def bufDecode : (o : BufOp) → AddressSpace → Option (BufResult o)
  | .push _, _ => some .unit
  | .len, out => out.read? 0

private theorem buf_init_exec (_ : Fits 8 0) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.initCode
        (.init (callStore (zeroAddressSpace 8 0) (.empty 8) 8 0))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 0 0 0 p) 0 ∧
      ((y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
        (y.addressSpaces .state).frontier = 0) ∧
      0 ≤ 0 :=
  ⟨.init (callStore (zeroAddressSpace 8 0) (.empty 8) 8 0),
    .skip ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
    ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩, le_rfl⟩

private theorem buf_push_exec {n : ℕ} {st : AddressSpace} (v : Fin 16)
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 (n + 1)) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode (.push v)) 8 0))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak (n + 1) 2 0 p) 6 ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n + 1 := by
  have hv8 : Fits 8 v.val := Nat.lt_trans v.isLt (by decide)
  have h1fit : Fits 8 1 := by decide
  let s0 := callStore st (bufEncode (.push v)) 8 0
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 0 0
  let st' : AddressSpace := ⟨8, n + 1, Function.update st.mem n v.val⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (fun _ : Fin 2 => 0) 0 n) 1 v.val,
      Function.update s0 .state st'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) = some x1 := by
    simp [Op.eval, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, fits_zero]
  refine ⟨y, ?_, ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, st'], by simp [y, st']⟩
  · refine seqOp h1 (.branch_pos (by simp [Cond.Holds, x1, Data.init, Data.set]) ?_)
    refine (CodeExecPeak.seq
      (CodeExecPeak.grow (by simpa [x1, Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
          packDSStore, hf] using hfit)
        (post := fun z pk => ∃ fill t', st.push? fill = some t' ∧
          z = (x1.setAddressSpace .state t').set 0 n ∧ pk = fun p => (z.addressSpaces p).frontier)
        fun fill t' ht' => ⟨fill, t', by simpa [x1, Data.init, Data.set, s0, callStore,
          threeAddressSpaceStore, packDSStore] using ht', by simp [x1, Data.init, Data.set, s0,
          callStore, threeAddressSpaceStore, packDSStore, hf], rfl⟩) ?_).mono
      (fun _ _ h => h) (Nat.add_comm 1 3).le
    rintro _ _ ⟨fill, t', ht', rfl, rfl⟩
    obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp ht'
    let xg : Data ThreeAddressSpacePort 2 :=
      (x1.setAddressSpace .state ⟨st.width, st.frontier + 1,
        Function.update st.mem st.frontier fill⟩).set 0 n
    have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.const 1 1) xg = some (xg.set 1 1) := by
      simp [Op.eval, Data.put, h1fit]
    have h3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.load 1 .input 1) (xg.set 1 1) = some ((xg.set 1 1).set 1 v.val) := by
      simp [Op.eval, xg, x1, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
        threeAddressSpaceStore, packDSStore, bufEncode, AddressSpace.ofList, AddressSpace.read?,
        Data.put, hv8]
    have h4 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.store .state rfl 0 1) ((xg.set 1 1).set 1 v.val) = some y := by
      ext i
      · simp [Op.eval, xg, x1, y, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, AddressSpace.write?, hw, hf, hv8,
          Function.update_idem, st']
    refine seqOp h2 (seqOp h3 (.op h4 ⟨rfl, fun p => by
      cases p <;> simp [xg, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
        Data.set, Data.setAddressSpace, bufEncode, AddressSpace.ofList, zeroAddressSpace,
        threeAddressSpacePeak, hf]⟩))
  · by_cases hEq : a = n
    · simpa [y, st', hEq] using hv8
    · simp only [y, st', Function.update_self] at ha ⊢
      rw [Function.update_of_ne hEq]
      simpa only [hw] using hb.1 a (by omega)
  · simp only [y, st', Function.update_self] at ha ⊢
    simpa only [Function.update_of_ne (show a ≠ n by omega)] using hb.2 a (by omega)

private theorem buf_len_exec {n : ℕ} {st : AddressSpace}
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 n) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode .len) 8 1))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak n 1 1 p) 6 ∧
      bufDecode .len (y.addressSpaces .output) = some n ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n := by
  let s0 := callStore st (bufEncode .len) 8 1
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 0 1
  let out' : AddressSpace := ⟨8, 1, Function.update (fun _ => 0) 0 n⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨((x1.set 1 n).set 0 0).regs, Function.update s0 .output out'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) = some x1 := by
    simp [Op.eval, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, show Fits 8 1 by decide]
  have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.addressSpaceLen 1 .state) x1 = some (x1.set 1 n) := by
    simp [Op.eval, x1, Data.init, Data.set, s0, callStore, threeAddressSpaceStore, packDSStore,
      Data.put, hf, hfit]
  have h3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.const 0 0) (x1.set 1 n) = some ((x1.set 1 n).set 0 0) := by
    simp [Op.eval, Data.put, fits_zero]
  have h4 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.store .output rfl 0 1) ((x1.set 1 n).set 0 0) = some y := by
    simp [Op.eval, x1, y, out', Data.init, Data.set, Data.setAddressSpace, s0, callStore,
      threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?, hfit]
  have hst : y.addressSpaces .state = st := by
    simp [y, s0, callStore, threeAddressSpaceStore, packDSStore]
  refine ⟨y, ?_, by simp [y, bufDecode, out', AddressSpace.read?], hst ▸ hb, hst ▸ hw, hst ▸ hf⟩
  exact seqOp h1 (.branch_neg (by simp [Cond.Holds, x1, Data.init, Data.set])
    (seqOp h2 (seqOp h3 (.op h4 ⟨rfl, fun p => by
      cases p <;> simp [x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
        Data.set, bufEncode, AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak, hf]⟩))))

private abbrev bufImpl : StateTransitionImpl bufCode bufSpec 8 8 0 :=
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
    (init_exec := buf_init_exec)
    (step_exec := fun o ⟨hb, hw, hf⟩ _ hfit =>
      match o with
      | .push v =>
        let ⟨y, he, hr⟩ := buf_push_exec v hb hw hf hfit
        ⟨y, 6, he, rfl, hr, le_rfl⟩
      | .len =>
        let ⟨y, he, hd, hr⟩ := buf_len_exec hb hw hf hfit
        ⟨y, 6, he, hd, hr, le_rfl⟩)

example : ¬bufCode.toStandard.ReadsWidth :=
  DSCode.not_readsWidth_mapSimulates .exactStandard fun h => by
    rcases h with h | h <;> simp [bufCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h

example :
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

example :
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

example :
    let client : bufImpl.withPeakFits.Client ℕ :=
      .liftBind (.push ⟨5, by decide⟩) fun _ => .liftBind .len .pure
    ∃ st_fin traces s_fin tr,
      DataStructure.Executes bufImpl.StepExec client (zeroAddressSpace 8 0) 1 st_fin traces ∧
      bufImpl.withPeakFits.ClientRun (0 : ℕ) client 1 s_fin tr ∧
      bufImpl.toImpl.rep s_fin st_fin ∧
      DataStructure.total id traces ≤ 12 := by
  intro client
  have hrep₀ : bufImpl.toImpl.rep (0 : ℕ) (zeroAddressSpace 8 0) :=
    ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩
  have hvalid : bufImpl.withPeakFits.DemonicValid (0 : ℕ) client := by
    refine .liftBind _ _ ⟨trivial, by decide⟩ fun s₁ a hstep => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
    exact .liftBind _ _ ⟨trivial, by decide⟩ fun s₂ b _ => .pure s₂ b
  obtain ⟨ans, st_fin, traces, s_fin, tr, hex, hrun, hrep_f, _, hcost⟩ :=
    bufImpl.toAmortized.exists_demonic client hrep₀ hvalid
  dsimp only [client] at hex hrun ⊢
  match ans, s_fin, tr, hex, hrun, hrep_f, hcost with
  | _, _, _, hex, hrun@(.liftBind _ _ _ _ hstep₁ (.liftBind _ _ _ _ hstep₂ (.pure _ _))),
      hrep_f, hcost =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep₂
    exact ⟨st_fin, traces, (1 : ℕ), _, hex, hrun, hrep_f, hcost⟩

example {st st_fin : AddressSpace} {tr : bufSpec.Transcript} {s_fin t_prog : ℕ} :
    ¬bufImpl.ExecProgramSteps [.halt] 1 st [.len] tr s_fin st_fin t_prog :=
  bufImpl.not_execProgramSteps_halt fun _ a hstep ⟨hdec, _⟩ => by
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn 1 .len _ a).mp hstep)
    simp [bufDecode, bufOutLen, zeroAddressSpace, AddressSpace.read?, bufSpec, bufStep,
      StateTransitionSpec.stepFn] at hdec

private theorem buf_validTranscript_le : ∀ {s₀ s : ℕ} {tr : bufSpec.Transcript},
    bufSpec.ValidTranscript s₀ tr s → s ≤ s₀ + tr.ops.length
  | _, _, [], .nil _ => le_rfl
  | s₀, _, ⟨o, _, s₁⟩ :: tr, .cons _ _ hstep hrest => by
    have ih := buf_validTranscript_le hrest
    obtain ⟨hs', _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn s₀ o s₁ _).mp hstep)
    cases o <;>
      simp only [bufSpec, bufStep, StateTransitionSpec.stepFn,
        StateTransitionSpec.Transcript.ops, List.map_cons, List.length_cons] at hs' ih ⊢ <;>
      omega

private noncomputable def bufObliv :=
  bufImpl.toRandomized.toObliviousSequenceImpl
    (fun pref => pref.length) (fun pref _ => pref.length + 1) (fun _ => 6)
    (fun _ _ htr => by
      dsimp only [StateTransitionImpl.toRandomized, id]
      have h := buf_validTranscript_le htr
      omega)
    (fun _ _ o htr _ => by
      have h := buf_validTranscript_le htr
      cases o <;> dsimp only [StateTransitionImpl.toRandomized] <;> omega)
    (fun _ _ _ => le_rfl)

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    ∃ (ν₀ : PMF (LatentState bufObliv.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome bufObliv.Latent S.Result
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog : ℝ≥0∞),
      S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
      Randomized.ExecProgramSteps S bufObliv.Latent 8 8 8 bufObliv.spaceBound
        bufObliv.peakSpaceBound bufObliv.encodeOp bufObliv.outLen bufObliv.decodeOp
        bufCode.opProg [] [.push ⟨5, by decide⟩, .len]
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      T_prog ≤ 14 := by
  have hf1 : Fits 8 1 := by decide
  have hf2 : Fits 8 2 := by decide
  obtain ⟨ν₀, ν_final, T_prog, _, hex, _, hcon, hcost⟩ :=
    bufObliv.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ ⟨hf1, hf2, trivial⟩
  refine ⟨ν₀, ν_final, T_prog, hcon, hex, ?_⟩
  simp only [bufObliv, StateTransitionImpl.toRandomized,
    Randomized.StateTransitionImpl.toObliviousSequenceImpl,
    Randomized.ObliviousSequenceImpl.totalCharge, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, Nat.cast_zero, zero_add] at hcost
  norm_num at hcost
  exact hcost

example (store : AddressSpaceStore ThreeAddressSpacePort) (T_prog : ℝ≥0∞) :
    let S := bufSpec.toObliviousSequenceSpec 0
    let t₀ : SeqOutcome bufObliv.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨⟨(), 0, []⟩, store, []⟩
    let t₁ : SeqOutcome bufObliv.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨⟨(), 0, []⟩, store, [⟨.len, 1⟩]⟩
    ¬Randomized.ExecProgramSteps (resizeMode := .full) (B := .exact) (r := 2)
      S bufObliv.Latent 8 8 8 bufObliv.spaceBound bufObliv.peakSpaceBound
      bufObliv.encodeOp bufObliv.outLen bufObliv.decodeOp
      [.halt] [] [.len] (PMF.pure t₀) (PMF.pure t₁) T_prog :=
  Randomized.not_execProgramSteps_halt (t := ⟨⟨(), 0, []⟩, store, []⟩) (by simp)
    fun a hdec _ u hu hpref => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
      have ha0 : a = 0 := Option.some.inj <| by
        simpa [bufObliv, StateTransitionImpl.toRandomized,
          Randomized.StateTransitionImpl.toObliviousSequenceImpl, bufDecode, bufOutLen,
          zeroAddressSpace, AddressSpace.read?] using hdec.symm
      subst ha0
      simp at hpref

/-! ### Witness 2: Genuine randomized fixed-capacity (`.fixed`) witness using `CodeExecDist.rand` -/

private def coinCode : DSCode .fixed .standard 2 where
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

private abbrev pingSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn fun (_ : Unit) (_ : Unit) => ((), (1 : ℕ))

private def coinInitData (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  ⟨Function.update (fun _ : Fin 2 => 0) 1 k.val,
    Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩⟩

private def coinStepData (st : AddressSpace) (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let s0 := callStore st (.empty 8) 8 1
  let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 k.val⟩
  ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
    Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩

private theorem coin_init_code :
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

private theorem coin_step_code {st : AddressSpace} (hw : st.width = 8) (hf : st.frontier = 1) :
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

private def coinRep (θ : Fin 2) (_ : Unit) (st : AddressSpace) : Prop :=
  st.Bounded ∧ st.width = 8 ∧ st.frontier = 1 ∧ st.mem 0 = θ.val

private theorem coin_init_exec (_ : Fits 8 1) :
    ∃ ν₀ : PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort),
      Randomized.CodeExecStore 8 coinCode.initCode
        (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0)
        (threeAddressSpacePeak 1 0 0) 3 (ν₀.map Prod.snd) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (ProbComp.unifFin 1).eval θ) ∧
      ∀ p ∈ ν₀.support, coinRep p.1 () (p.2 .state) ∧ 0 ≤ 0 := by
  let ν₀ := (ProbComp.unifFin 1).eval.map fun k => (k, (coinInitData k).addressSpaces)
  refine ⟨ν₀, ⟨_, coin_init_code, ?_⟩,
    fun θ => by simp [ν₀, PMF.map_comp], fun _ hp => ?_⟩
  · rw [PMF.map_comp, PMF.map_comp]
    rfl
  obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  have hst : (coinInitData k).addressSpaces .state = ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩ :=
    by simp [coinInitData]
  refine ⟨⟨⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [hst], by simp [hst], by simp [hst]⟩, le_rfl⟩
  · simp only [hst] at ha ⊢
    obtain rfl : a = 0 := by omega
    exact Nat.lt_trans k.isLt (by decide)
  · simp only [hst] at ha ⊢
    simp [show a ≠ 0 by omega]

private theorem coin_step_exec {s : Unit} (_ : Unit) (ν : PMF (Fin 2 × AddressSpace))
    (_ : pingSpec.valid s ()) (_ : Fits 8 1)
    (_ : ∀ θ, (ν.map Prod.fst) θ ≤ 1 * (ProbComp.unifFin 1).eval θ)
    (hsupp : ∀ p ∈ ν.support, coinRep p.1 s p.2) :
    ∃ (μ_step : Fin 2 × AddressSpace → PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort))
      (T_step : Fin 2 × AddressSpace → ℝ≥0∞),
      (∀ p ∈ ν.support,
        Randomized.CodeExecStore 8 coinCode.opCode (callStore p.2 (.empty 8) 8 1)
          (threeAddressSpacePeak 1 0 1) (T_step p) ((μ_step p).map Prod.snd) ∧
        ∀ q ∈ (μ_step p).support,
          (q.2 .output).read? 0 = some (pingSpec.stepFn s ()).2 ∧
          coinRep q.1 (pingSpec.stepFn s ()).1 (q.2 .state)) ∧
      (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ 1 * (ProbComp.unifFin 1).eval θ') ∧
      (∑' p, ν p * (T_step p + ∑' q, μ_step p q * ((0 : ℕ) : ℝ≥0∞))) ≤
        ((5 : ℕ) : ℝ≥0∞) + ∑' p, ν p * ((0 : ℕ) : ℝ≥0∞) := by
  let μ_step (p : Fin 2 × AddressSpace) :=
    (ProbComp.unifFin 1).eval.map fun k => (k, (coinStepData p.2 k).addressSpaces)
  refine ⟨μ_step, fun _ => 5, fun p hp => ?_, fun θ' => ?_,
    by simp [ENNReal.tsum_mul_right, ν.tsum_coe]⟩
  · obtain ⟨hb, hw, hf, _⟩ := hsupp p hp
    refine ⟨⟨_, coin_step_code hw hf, ?_⟩, fun _ hq => ?_⟩
    · rw [PMF.map_comp, PMF.map_comp]
      rfl
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      have hst : (coinStepData p.2 k).addressSpaces .state =
          ⟨8, 1, Function.update p.2.mem 0 k.val⟩ := by simp [coinStepData]
      refine ⟨by simp [coinStepData, AddressSpace.read?],
        ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [hst], by simp [hst], by simp [hst]⟩
      · simp only [hst] at ha ⊢
        obtain rfl : a = 0 := by omega
        exact Nat.lt_trans k.isLt (by decide)
      · simp only [hst] at ha ⊢
        simp [show a ≠ 0 by omega, hb.2 a (by omega)]
  · have hconst : (fun p => (μ_step p).map Prod.fst) = fun _ => (ProbComp.unifFin 1).eval :=
      funext fun _ => by
        rw [PMF.map_comp]
        exact PMF.map_id _
    rw [PMF.map_bind, hconst, PMF.bind_const, one_mul]

private noncomputable abbrev coinImpl : Randomized.StateTransitionImpl coinCode pingSpec 8 8 () :=
  Randomized.StateTransitionImpl.ofFn
    (Seed := Fin 2)
    (seedLaw := fun _ => (ProbComp.unifFin 1).eval)
    (seedSlack_ne_top := ENNReal.one_ne_top)
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 3)
    (charge := fun _ _ => 5)
    (rep := coinRep)
    (initInput := AddressSpace.empty 8)
    (encodeOp := fun _ => AddressSpace.empty 8)
    (outLen := fun _ => 1)
    (decodeOp := fun _ out => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 8)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := coin_init_exec)
    (step_exec := coin_step_exec)

example :
    ∃ (ν₀ : PMF (coinImpl.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog C_ops : ℝ≥0∞),
      ExecProgramDist 8 coinCode.initProg ⟨0, .init coinImpl.initStore⟩ coinImpl.initPeakBound 4
        (ν₀.map Prod.snd) ∧
      coinImpl.ExecProgramSteps coinCode.opProg [(), ()] (ν₀.map (CoupledState.lift ()))
        ν_final T_prog C_ops ∧
      T_prog ≤ C_ops + 2 := by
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

example {store : AddressSpaceStore ThreeAddressSpacePort}
    {ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort))}
    {T_prog C_ops : ℝ≥0∞} :
    ¬coinImpl.ExecProgramSteps [.halt] [()] (PMF.pure ⟨(0 : Fin 2), (), store⟩)
      ν_final T_prog C_ops :=
  coinImpl.not_execProgramSteps_halt (t := ⟨(0 : Fin 2), (), store⟩) (by simp)
    fun _ _ a hstep ⟨hdec, _⟩ => by
      obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((pingSpec.step_iff_stepFn () () _ a).mp hstep)
      simp [zeroAddressSpace, AddressSpace.read?, pingSpec] at hdec

end CslibFrontierTests.DataStructure.WordRAMAddressSpace
