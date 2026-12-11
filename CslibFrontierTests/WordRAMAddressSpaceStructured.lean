/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Randomized
import CslibFrontier.Computability.WordRAM.AddressSpace.Rename

/-! Boundary witnesses for `Cslib.WordRAM.AddressSpace.Structured`,
`Cslib.WordRAM.AddressSpace.Randomized`, and `Cslib.WordRAM.AddressSpace.Rename`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceStructured

open Cslib (ProbComp)
open Cslib.WordRAM (Basis Fits AddressSpaceSig AddressSpaceStore AddressSpace fits_one)
open Cslib.WordRAM.AddressSpace

private inductive CopyPort where
  | inp
  | buf
  deriving DecidableEq

private def copySig : AddressSpaceSig CopyPort
  | .inp => .readOnly
  | .buf => .readWrite .full

private def addOp : Basis.additive.Op :=
  ⟨.bin .add, by decide⟩

private def copyBody : Code copySig .additive 5 :=
  .seq (.grow 3 .buf rfl) <|
  .seq (.op (.load 2 .inp 0)) <|
  .seq (.op (.store .buf rfl 3 2)) <|
  .op (.alu addOp 0 ![0, 4])

private def copyGrowCode : Code copySig .additive 5 :=
  .seq (.op (.addressSpaceLen 1 .inp)) <|
  .seq (.op (.const 4 1)) <|
  .loop (.lt 0 1) copyBody

private def copySpec : ProblemSpec copySig where
  pre s := (s .inp).width = 1 ∧ (s .buf).frontier = 0 ∧ 1 ≤ (s .buf).width
  post s fin :=
    (fin .buf).frontier = (s .inp).frontier ∧
      ∀ j < (s .inp).frontier, (fin .buf).read? j = (s .inp).read? j

private def copyAllowed (w : ℕ) (s : AddressSpaceStore CopyPort) : Prop :=
  (s .buf).width ≤ w ∧ Fits w ((s .inp).frontier + 1)

private def copyInv (s : AddressSpaceStore CopyPort) (x : Data CopyPort 5) : Prop :=
  let n := (s .inp).frontier
  ∃ i b g, i ≤ n ∧ x.regs = ![i, n, b, g, 1] ∧
    x.addressSpaces .inp = s .inp ∧ (x.addressSpaces .buf).width = (s .buf).width ∧
    (x.addressSpaces .buf).frontier = i ∧
    ∀ j < i, (x.addressSpaces .buf).read? j = (s .inp).read? j

private theorem copyGrow_body {w : ℕ} {s : AddressSpaceStore CopyPort} {x : Data CopyPort 5}
    (ha : copyAllowed w s) (hb : s.Bounded) (hpre : copySpec.pre s)
    (hinv : copyInv s x) (hlt : x.regs 0 < x.regs 1) :
    CodeExecPeak w copyBody x
      (fun y peak => copyInv s y ∧ (s .inp).frontier - y.regs 0 < (s .inp).frontier - x.regs 0 ∧
        ∀ t, peak t ≤ (s .inp).frontier) 4 := by
  obtain ⟨hwBuf, hnSucc⟩ := ha
  obtain ⟨hinpW, -, hbufW1⟩ := hpre
  obtain ⟨i, b, g, hi, hregs, hinp, hbw, hbf, hcopy⟩ := hinv
  set n := (s .inp).frontier
  have hilt : i < n := by simpa [hregs] using hlt
  have hbit : (s .inp).mem i < 2 := by simpa [Fits, hinpW] using (hb .inp).1 i hilt
  have hbitBuf : Fits (s .buf).width ((s .inp).mem i) :=
    lt_of_lt_of_le hbit (by simpa using Nat.pow_le_pow_right Nat.two_pos hbufW1)
  have hread : (s .inp).read? i = some ((s .inp).mem i) :=
    AddressSpace.read?_eq_some.mpr ⟨hilt, rfl⟩
  refine .seq (n₂ := 3) (mid := fun y peak => ∃ v t₁, (x.addressSpaces .buf).push? v = some t₁ ∧
    y = (x.setAddressSpace .buf t₁).set 3 (x.addressSpaces .buf).frontier ∧
    peak = fun i => (y.addressSpaces i).frontier)
    (.grow (by simpa [hbf] using hnSucc.of_le (by omega))
      fun v t₁ hp => ⟨v, t₁, hp, rfl, rfl⟩)
    fun y1 peak1 ⟨v, t₁, hpush, hy1, hpk1⟩ => ?_
  subst hy1
  subst hpk1
  obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
  let t1 : AddressSpace :=
    ⟨(x.addressSpaces .buf).width, (x.addressSpaces .buf).frontier + 1,
      Function.update (x.addressSpaces .buf).mem (x.addressSpaces .buf).frontier v⟩
  let y1 : Data CopyPort 5 := (x.setAddressSpace .buf t1).set 3 (x.addressSpaces .buf).frontier
  let y2 : Data CopyPort 5 := y1.set 2 ((s .inp).mem i)
  let t2 : AddressSpace :=
    ⟨(x.addressSpaces .buf).width, (x.addressSpaces .buf).frontier + 1,
      Function.update
        (Function.update (x.addressSpaces .buf).mem (x.addressSpaces .buf).frontier v) i
        ((s .inp).mem i)⟩
  let y3 : Data CopyPort 5 := y2.setAddressSpace .buf t2
  let y4 : Data CopyPort 5 := y3.set 0 (i + 1)
  refine .seq (n₂ := 2)
    (mid := fun y peak => y = y2 ∧ peak = fun t => (y1.addressSpaces t).frontier)
    (.op (y := y2) (by simp [Op.eval, y2, y1, t1, Data.set, Data.setAddressSpace, hregs, hinp,
      hread, Data.put, hbitBuf.mono hwBuf]) ⟨rfl, rfl⟩)
    fun _ _ ⟨hEq, hpk2⟩ => ?_
  subst hEq
  subst hpk2
  refine .seq (n₂ := 1)
    (mid := fun y peak => y = y3 ∧ peak = fun t => (y2.addressSpaces t).frontier)
    (.op (y := y3) (by simp [Op.eval, y2, y1, t1, y3, t2, Data.set, Data.setAddressSpace, hregs,
      hbf, hbw, AddressSpace.write?, hbitBuf]) ⟨rfl, rfl⟩)
    fun _ _ ⟨hEq, hpk3⟩ => ?_
  subst hEq
  subst hpk3
  have hdec : n - y4.regs 0 < n - x.regs 0 := by
    simp only [y4, Data.set, Function.update_self, hregs, Matrix.cons_val_zero]
    omega
  have hiFit : Fits w (i + 1) := hnSucc.of_le (by omega)
  refine .op (y := y4) (by simp [Op.eval, addOp, Basis.additive, Basis.restrict,
    Cslib.WordRAM.StandardOp.eval, y2, y1, y3, y4, Data.set, Data.setAddressSpace, hregs, Data.put,
    hiFit]) ⟨?_, hdec, fun t => ?_⟩
  · refine ⟨i + 1, (s .inp).mem i, i, hilt, ?_,
      by simp [y4, y3, y2, y1, Data.set, Data.setAddressSpace, hinp],
      by simp [y4, y3, t2, Data.set, Data.setAddressSpace, hbw],
      by simp [y4, y3, t2, Data.set, Data.setAddressSpace, hbf], fun j hj => ?_⟩
    · ext k
      fin_cases k <;> simp [y4, y3, y2, y1, Data.set, Data.setAddressSpace, hregs, hbf, n]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
      · simpa [y4, y3, t2, Data.set, Data.setAddressSpace, AddressSpace.read?, hbf, hltj,
          Nat.le_of_lt hltj, Nat.ne_of_lt hltj] using hcopy j hltj
      · simp [y4, y3, t2, Data.set, Data.setAddressSpace, AddressSpace.read?, hbf, hilt, n]
  · cases t <;> simp [y1, t1, y2, y3, t2, Data.set, Data.setAddressSpace, hinp, hbf] <;> omega

private theorem copyGrow_halts_peak {w : ℕ} {s : AddressSpaceStore CopyPort}
    (ha : copyAllowed w s) (hb : s.Bounded) (hpre : copySpec.pre s) :
    DemonicHaltsPeak w copyGrowCode.program (.init s)
      (fun fin peak => copySpec.post s fin ∧ peak .buf = (s .inp).frontier)
      (6 * (s .inp).frontier + 5) := by
  have ⟨hwBuf, hnSucc⟩ := ha
  have ⟨_, hbuf0, hbufW1⟩ := hpre
  set n := (s .inp).frontier
  have hn : Fits w n := hnSucc.of_le (Nat.le_succ n)
  have h1 : Fits w 1 := fits_one (by omega)
  let x1 : Data CopyPort 5 := (Data.init s).set 1 n
  let x2 : Data CopyPort 5 := x1.set 4 1
  have hloop : CodeExecPeak w (.loop (.lt 0 1) copyBody) x2
      (fun y peak => copyInv s y ∧ ¬y.regs 0 < y.regs 1 ∧ ∀ t, peak t ≤ n) (n * (4 + 2) + 2) := by
    have hμ0 : n - x2.regs 0 = n := by simp [x2, x1, Data.set, Data.init]
    rw [← hμ0]
    refine CodeExecPeak.loop_invariant (copyInv s) (fun _ => n) (fun x => n - x.regs 0) ?_
      (fun _ => copyGrow_body ha hb hpre) ?_
    · rintro _ t
      cases t <;> simp [x2, x1, Data.set, Data.init, hbuf0, n]
    · refine ⟨0, 0, 0, Nat.zero_le _, ?_, rfl, rfl, hbuf0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      ext k
      match k with
      | 0 | 1 | 2 | 3 | 4 => simp [x2, x1, Data.set, Data.init, n]
  have hcode : CodeExecPeak w copyGrowCode (.init s)
      (fun y peak => copySpec.post s y.addressSpaces ∧ peak .buf ≤ n) (6 * n + 4) := by
    refine .mono (b₁ := 1 + (1 + (n * (4 + 2) + 2))) ?_ (fun _ _ h => h) (by omega)
    refine .seq (mid := fun y peak => y = x1 ∧ peak = fun t => (s t).frontier)
      (.op (y := x1) (by simp [Op.eval, x1, Data.init, Data.put, hn, n]) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .seq (mid := fun y peak => y = x2 ∧ peak = fun t => (s t).frontier)
      (.op (y := x2) (by simp [Op.eval, x1, x2, Data.put, h1]) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine hloop.mono (fun y peak ⟨hinv, hnl, hp⟩ => ?_) le_rfl
    obtain ⟨i, _, _, hi, hregs, _, _, hbf, hcopy⟩ := hinv
    have hieq : i = n := by
      simp [hregs] at hnl
      omega
    exact ⟨⟨hbf.trans hieq, fun j hj => hcopy j (hieq ▸ hj)⟩,
      Nat.max_le.mpr ⟨by simp [hbuf0], Nat.max_le.mpr ⟨by simp [hbuf0], hp .buf⟩⟩⟩
  refine hcode.program_halts.le_peak.mono ?_ le_rfl
  rintro fin peak ⟨⟨y, rfl, hpost, hple⟩, hge⟩
  exact ⟨hpost, le_antisymm hple (by simpa [hpost.1] using (hge .buf).2)⟩

private theorem copyGrow_uniform :
    UniformSolves .additive 5 copyAllowed copySpec (fun _ s => 6 * (s .inp).frontier + 5) :=
  ⟨fun s _ _ => ⟨max (s .buf).width ((s .inp).frontier + 1), le_max_left _ _,
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))⟩,
    copyGrowCode.program,
    fun _ _ ha hb hpre => (copyGrow_halts_peak ha hb hpre).mono (fun _ _ h => h.1) le_rfl⟩

example :
    UniformSolves .standard 5 copyAllowed copySpec (fun _ s => 6 * (s .inp).frontier + 5) :=
  copyGrow_uniform.mapSimulates (.ofHom Basis.additiveHomStandard)

example (w : ℕ) (n : ℕ) (hw : Fits w (n + 1)) :
    copyGrowCode.program.SolvesRandAt w
      ⟨fun s => copySpec.pre s ∧ (s .buf).width = 1 ∧ (s .inp).frontier = n, copySpec.post⟩
      (fun _ => ((6 * n + 5 : ℕ) : ENNReal)) :=
  Program.SolvesAt.toSolvesRandAt fun s hb ⟨hpre, hbw, hnf⟩ => by
    subst hnf
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => by simp [Fits, h0] at hw
    exact (copyGrow_halts_peak ⟨hbw ▸ hw1, hw⟩ hb hpre).mono (fun _ _ h => h.1) le_rfl

private def bitSig : AddressSpaceSig Unit :=
  fun _ => .readWrite .fixed

private def coinProg : Program bitSig .standard 3 :=
  [ .op (.const 0 1)
  , .rand 1 0
  , .op (.store () rfl 2 1)
  , .halt
  ]

private def bitStore (b : ℕ) : AddressSpaceStore Unit :=
  fun _ => ⟨1, 1, Function.update (AddressSpace.ofList 1 [0]).mem 0 b⟩

private def coinSpec : ProblemSpec bitSig where
  pre s := s = fun _ => AddressSpace.ofList 1 [0]
  post _ fin := (fin ()).read? 0 = some 0 ∨ (fin ()).read? 0 = some 1

private theorem runRand_coin (adv : Adv Unit 3) :
    runRand 1 adv coinProg 4 (.next (.init (fun _ => AddressSpace.ofList 1 [0]))) = (do
      let k ← ProbComp.unifFin 1
      pure (.halt (bitStore k.val))) := by
  have hstep : ∀ k : Fin 2,
      (AddressSpace.ofList 1 [0]).write? 0 k.val = some (bitStore k.val ()) := fun k =>
    AddressSpace.write?_eq_some.mpr ⟨by decide, k.isLt, rfl⟩
  let d1 : Data Unit 3 := (Data.init (fun _ => AddressSpace.ofList 1 [0])).set 0 1
  have h0 (fill) : stepRand 1 fill coinProg (.next (.init (fun _ => AddressSpace.ofList 1 [0]))) =
      pure (.next ⟨1, d1⟩) := by
    simp [stepRand, coinProg, stepWith, Op.eval, State.init, Data.init, Data.put, Fits, d1]
  have h1 (fill) : stepRand 1 fill coinProg (.next ⟨1, d1⟩) = (do
        let k ← ProbComp.unifFin 1
        pure (.next ⟨2, d1.set 1 k.val⟩)) := by
    simp only [stepRand, coinProg, List.getElem?_cons_succ, List.getElem?_cons_zero, d1, Data.set,
      Fits, Nat.pow_one, Nat.lt_add_one, ↓reduceIte, Function.update_self]
    rfl
  rw [runRand, h0, pure_bind, runRand, h1, bind_assoc]
  congr 1
  funext k
  have hne0 : (2 : Fin 3) ≠ 0 := by decide
  have hne1 : (2 : Fin 3) ≠ 1 := by decide
  let d3 : Data Unit 3 := (d1.set 1 k.val).setAddressSpace () (bitStore k.val ())
  have h2 (fill) : stepRand 1 fill coinProg (.next ⟨2, d1.set 1 k.val⟩) =
      pure (.next ⟨3, d3⟩) := by
    simp [stepRand, coinProg, stepWith, Op.eval, d1, d3, Data.init, Data.set, hne0, hne1, hstep k]
  have hstore : d3.addressSpaces = bitStore k.val := by
    funext u
    cases u
    rfl
  have hpc3 : coinProg[3]? = some .halt := rfl
  have h3 (fill) : stepRand 1 fill coinProg (.next ⟨3, d3⟩) = pure (.halt (bitStore k.val)) := by
    rw [stepRand, hpc3]
    simp only [stepWith, hpc3, hstore]
  rw [pure_bind, runRand, h2, pure_bind, runRand, h3, pure_bind, runRand]

example (adv : Adv Unit 3) :
    evalRand 1 adv coinProg 4 (.init (fun _ => AddressSpace.ofList 1 [0]))
      (.halt (bitStore 0)) = 2⁻¹ ∧
    evalRand 1 adv coinProg 4 (.init (fun _ => AddressSpace.ofList 1 [0]))
      (.halt (bitStore 1)) = 2⁻¹ := by
  have hne : bitStore 0 ≠ bitStore 1 := fun h => by
    have := congrArg (fun st : AddressSpaceStore Unit => (st ()).mem 0) h
    simp [bitStore] at this
  simp [evalRand, runRand_coin, ProbComp.eval_unifFin, Fin.sum_univ_two, hne, hne.symm]

example : coinProg.SolvesRandAt 1 coinSpec (fun _ => 4) :=
  Program.SolvesRandAt.of_haltedWithin fun s _ hpre adv cfg hcfg => by
    subst hpre
    rw [evalRand, runRand_coin, ProbComp.support_eval] at hcfg
    obtain ⟨k, -, hk⟩ := Cslib.OracleComp.mem_supportWith_bind_iff.mp hcfg
    cases Cslib.OracleComp.eq_of_mem_supportWith_pure hk
    refine ⟨bitStore k.val, rfl, ?_⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl

example (w : ℕ) (fill : State Unit 2 → Unit → ℕ) (s : AddressSpaceStore Unit) :
    stepRand w fill (B := .standard) (σ := bitSig) [.rand 0 1]
      (.next ⟨0, ⟨![0, 2 ^ w], s⟩⟩) = pure .fault ∧
    expectedTime w (B := .standard) (σ := bitSig) [.rand 0 1]
      ⟨0, ⟨![0, 2 ^ w], s⟩⟩ = ⊤ := by
  have hstep : stepRand w fill (B := .standard) (σ := bitSig) [.rand 0 1]
      (.next ⟨0, ⟨![0, 2 ^ w], s⟩⟩) = pure .fault := by
    simp [stepRand, Fits]
  refine ⟨hstep, expectedTime_eq_top_of_fault (adv := fun _ _ _ => 0) (t₀ := 1) ?_⟩
  simp [evalRand, runRand, stepRand, Fits]

example (w : ℕ) (s : AddressSpaceStore Unit) :
    DemonicHalts w (B := .standard) (σ := bitSig) (r := 1) [.halt, .rand 0 0] (.init s)
      (· = s) 1 :=
  runRand_eq_pure_halted_iff.mp fun _ =>
    ⟨s, rfl, by simp [runRand, stepRand, stepWith, State.init, Data.init]⟩

example :
    UniformSolvesRand .additive 5 copyAllowed copySpec
      (fun _ s => ((6 * (s .inp).frontier + 5 : ℕ) : ENNReal)) :=
  let ⟨hadm, p, hp⟩ := copyGrow_uniform
  ⟨hadm, p, fun w => Program.SolvesAt.toSolvesRandAt fun s hb ⟨ha, hpre⟩ => hp w s ha hb hpre⟩

example :
    UniformSolvesRand (ι := ULift.{1} Unit) (σ := fun _ => .readOnly) .standard 2
      (fun w _ => 1 ≤ w) ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ _ => 3) :=
  ⟨fun _ _ _ => ⟨1, le_rfl⟩, [.op (.const 0 1), .rand 1 0, .halt], fun w =>
    Program.SolvesRandAt.of_haltedWithin fun s _ ⟨hw, _⟩ adv cfg hcfg => by
      have hfit : Fits w 1 := fits_one (by omega)
      simp only [evalRand, runRand, stepRand, stepWith, Op.eval, State.init, Data.init, Data.put,
        List.getElem?_cons_zero, List.getElem?_cons_succ, hfit, ↓reduceIte, pure_bind, Data.set,
        Function.update_self, ← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_assoc,
        PFunctor.FreeM.pure_bind, ProbComp.support_eval,
        Cslib.OracleComp.mem_supportWith_freeMBind_iff] at hcfg
      obtain ⟨_, -, hk⟩ := hcfg
      exact ⟨s, Cslib.OracleComp.eq_of_mem_supportWith_pure hk, rfl⟩⟩

example {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    ¬ UniformSolvesRand .standard 0 (fun _ _ => False)
      (⟨fun _ => True, fun _ _ => True⟩ : ProblemSpec σ) (fun _ _ => 0) := by
  rintro ⟨hadm, -⟩
  have hb : AddressSpaceStore.Bounded (fun _ : ι => AddressSpace.empty 0) :=
    fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨_, h⟩ := hadm _ hb trivial
  exact h

private def exactSubCode : Code bitSig .exact 2 :=
  .seq (.op (.const 0 3)) <|
  .seq (.op (.const 1 1)) <|
  .op (.alu (.bin .sub) 0 ![0, 1])

example (s : AddressSpaceStore Unit) :
    CodeExecPeak 4 (exactSubCode.mapSimulates Basis.Simulates.exactStandard) (.init s)
      (fun y _ => y.regs 0 = 2) 3 := by
  let x1 : Data Unit 2 := (Data.init s).set 0 3
  let x2 : Data Unit 2 := x1.set 1 1
  let x3 : Data Unit 2 := x2.set 0 2
  have hex : CodeExecPeak 4 exactSubCode (.init s) (fun y _ => y.regs 0 = 2) 3 := by
    refine .seq (n₂ := 2) (mid := fun y _ => y = x1)
      (.op (y := x1) (by simp [Op.eval, Data.init, x1, Data.put, Fits]) rfl) ?_
    rintro _ _ rfl
    refine .seq (n₂ := 1) (mid := fun y _ => y = x2)
      (.op (y := x2) (by simp [Op.eval, x1, x2, Data.put, Fits]) rfl) ?_
    rintro _ _ rfl
    exact .op (y := x3)
      (by simp [Op.eval, Cslib.WordRAM.StandardOp.evalExact, x1, x2, x3, Data.set, Data.put, Fits])
      (by simp [x3, Data.set])
  exact hex.mapSimulates Basis.Simulates.exactStandard

example : ¬ exactSubCode.ReadsWidth ∧ ¬ exactSubCode.program.ReadsWidth ∧
    ¬ (exactSubCode.mapSimulates Basis.Simulates.exactStandard).ReadsWidth ∧
    (Code.op (σ := bitSig) (B := .exact) (r := 1) (.alu .width 0 Fin.elim0)).ReadsWidth ∧
    ((Code.op (σ := bitSig) (B := .exact) (r := 1) (.alu .width 0 Fin.elim0)).assemble 0).ReadsWidth
      :=
  ⟨by decide, (Code.readsWidth_program _).not.mpr (by decide),
    fun h => absurd (Code.readsWidth_of_mapSimulates .exactStandard h) (by decide),
    by decide, (Code.readsWidth_assemble _ 0).mpr (by decide)⟩

private def exactRandULiftProg : Program (ι := ULift.{1} Unit) (fun _ => .readOnly) .exact 2 :=
  [ .op (.const 0 1)
  , .rand 1 0
  , .op (.alu (.bin .sub) 1 ![0, 1])
  , .halt
  ]

private theorem exactRandULift_solves (w : ℕ) (hw : 1 ≤ w) :
    exactRandULiftProg.SolvesRandAt w ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ => 4) :=
  Program.SolvesRandAt.of_haltedWithin fun s _ _ adv cfg hcfg => by
    have hfit : Fits w 1 := fits_one (by omega)
    have hfit0 : Fits w 0 := Fits.of_le hfit (Nat.zero_le 1)
    simp only [evalRand, exactRandULiftProg, runRand, stepRand, stepWith, State.init,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hfit, ↓reduceIte, pure_bind,
      ← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_assoc, PFunctor.FreeM.pure_bind,
      ProbComp.support_eval, Cslib.OracleComp.mem_supportWith_freeMBind_iff, Op.eval, Data.init,
      Data.put, Data.set, Function.update_self] at hcfg
    obtain ⟨k, -, hk⟩ := hcfg
    fin_cases k <;>
      exact ⟨s, by simpa [Cslib.WordRAM.StandardOp.evalExact, hfit, hfit0, Data.set,
        Data.put] using hk, rfl⟩

example :
    (exactRandULiftProg.mapSimulates Basis.Simulates.exactStandard).SolvesRandAt 1
      ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ => 4) ∧
    UniformSolvesRand (ι := ULift.{1} Unit) (σ := fun _ => .readOnly) .standard 2
      (fun w _ => 1 ≤ w) ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ _ => 4) := by
  have hunif : UniformSolvesRand (ι := ULift.{1} Unit) (σ := fun _ => .readOnly) .exact 2
      (fun w _ => 1 ≤ w) ⟨fun _ => True, fun s fin => fin = s⟩ (fun _ _ => 4) :=
    ⟨fun _ _ _ => ⟨1, le_rfl⟩, exactRandULiftProg, fun w s hb ⟨hw, _⟩ =>
      exactRandULift_solves w hw s hb trivial⟩
  exact ⟨(exactRandULift_solves 1 le_rfl).mapSimulates .exactStandard,
    hunif.mapSimulates .exactStandard⟩

example (s : AddressSpaceStore (ULift.{1} Unit)) (hb : s.Bounded) :
    expectedTime 1 exactRandULiftProg (.init s) =
      ⨆ adv : Adv (ULift.{1} Unit) 2, ∑' t : ℕ,
        (evalRand 1 adv exactRandULiftProg t (.init s)).toOuterMeasure
          {cfg | ∃ u, cfg = .next u} := by
  have hle : expectedTime 1 exactRandULiftProg (.init s) ≤ 4 :=
    (exactRandULift_solves 1 le_rfl s hb trivial).1
  have hff : RandFaultFree 1 exactRandULiftProg (.init s) :=
    fun _ _ hf => absurd (expectedTime_eq_top_of_fault hf) (ne_top_of_le_ne_top (by simp) hle)
  exact hff.expectedTime_eq_tsum_next

namespace Rename

private def fullSig (ι : Type*) : AddressSpaceSig ι :=
  fun _ => .readWrite .full

private def emb : Fin 2 → Fin 4 :=
  ![1, 3]

private theorem emb_inj : Function.Injective emb := by
  decide

private def growAndTag {ι : Type*} (t : ι) : Code (fullSig ι) .standard 2 :=
  .seq (.grow 1 t rfl) (.op (.const 0 5))

private def tagOnly {ι : Type*} : Code (fullSig ι) .standard 2 :=
  .op (.const 0 5)

example (s : AddressSpaceStore Unit) (hs : s.Bounded) :
    let x : Data Unit 4 := ⟨![7, 1, 11, 2], s⟩
    let u : Data Unit 2 := ⟨![5, 0], s⟩
    (u.extend emb x).comap emb = u ∧
    (u.extend emb x).regs 1 = 5 ∧
    (u.extend emb x).regs 0 = 7 ∧
    (u.extend emb x).regs 2 = 11 ∧
    (x.comap emb).Bounded 4 ∧
    (u.extend emb x).Bounded 4 := by
  intro x u
  have hx : x.Bounded 4 := ⟨fun i => by fin_cases i <;> simp [x, Fits], hs⟩
  have hu : u.Bounded 4 := ⟨fun i => by fin_cases i <;> simp [u, Fits], hs⟩
  exact ⟨Data.comap_extend emb_inj u x, Data.extend_regs_apply emb_inj u x 0,
    Data.extend_regs_of_notMem u x (by simp [emb]),
    Data.extend_regs_of_notMem u x (by simp [emb]),
    hx.comap emb, hu.extend fun j _ => hx.1 j⟩

example :
    ¬ ((growAndTag ()).rename emb).ReadsWidth ∧
    ¬ ((growAndTag ()).program.rename emb).ReadsWidth ∧
    ((Code.op (σ := fullSig Unit) (B := .standard) (r := 2) (.alu .width 0 Fin.elim0)).rename
      emb).ReadsWidth :=
  ⟨(Code.readsWidth_rename emb _).not.mpr (by decide),
    (Program.readsWidth_rename emb _).not.mpr ((Code.readsWidth_program _).not.mpr (by decide)),
    (Code.readsWidth_rename emb _).mpr (by decide)⟩

private theorem growAndTag_rename_spec {ι : Type*} [DecidableEq ι] (t : ι)
    (x : Data ι 4) (h0 : (x.addressSpaces t).frontier = 0)
    (hr0 : x.regs 0 = 7) (hr2 : x.regs 2 = 11) :
    CodeExecPeak 4 ((growAndTag t).rename emb) x
      (fun z peak => z.regs 1 = 5 ∧ z.regs 3 = 0 ∧ z.regs 0 = 7 ∧ z.regs 2 = 11 ∧ peak t = 1)
      2 := by
  have hbase : CodeExecPeak 4 (growAndTag t) (x.comap emb)
      (fun u peak => u.regs 0 = 5 ∧ u.regs 1 = 0 ∧ peak t = 1) 2 := by
    refine .seq (n₂ := 1)
      (mid := fun u peak => u.regs 1 = 0 ∧ peak t = 1 ∧ (u.addressSpaces t).frontier = 1)
      (.grow (by simp [h0, Fits]) fun v bank hpush => by
        obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
        simp [Data.set, Data.setAddressSpace, h0])
      fun u peak₁ ⟨hu1, hpk1, hfr1⟩ =>
        .op (y := u.set 0 5) (by simp [Op.eval, Data.put, Fits])
          ⟨by simp [Data.set], by simp [Data.set, hu1], by simp [hpk1, hfr1]⟩
  refine (hbase.rename emb_inj).mono ?_ le_rfl
  rintro _ peak ⟨u, ⟨hu0, hu1, hpk⟩, rfl⟩
  exact ⟨(Data.extend_regs_apply emb_inj u x 0).trans hu0,
    (Data.extend_regs_apply emb_inj u x 1).trans hu1,
    (Data.extend_regs_of_notMem u x (by simp [emb])).trans hr0,
    (Data.extend_regs_of_notMem u x (by simp [emb])).trans hr2, hpk⟩

example (s : AddressSpaceStore (ULift.{1} Unit)) (h0 : (s (ULift.up ())).frontier = 0) :
    let x : Data (ULift.{1} Unit) 4 := ⟨![7, 0, 11, 0], s⟩
    CodeExecPeak 4 ((growAndTag (ULift.up ())).rename emb) x
      (fun z peak => z.regs 1 = 5 ∧ z.regs 3 = 0 ∧ z.regs 0 = 7 ∧ z.regs 2 = 11 ∧
        peak (ULift.up ()) = 1) 2 ∧
    CodeExecPeak 4 ((tagOnly (ι := ULift.{1} Unit)).rename emb) x
      (fun z peak => z = ((x.comap emb).set 0 5).extend emb x ∧
        peak = fun i => (s i).frontier) 1 ∧
    DemonicHaltsPeak 4 ((tagOnly (ι := ULift.{1} Unit)).program.rename emb) ⟨0, x⟩
      (fun fin peak => fin = s ∧ peak = fun i => (s i).frontier) 2 := by
  intro x
  have htag : CodeExecPeak 4 (tagOnly (ι := ULift.{1} Unit)) (x.comap emb)
      (fun u peak => u = (x.comap emb).set 0 5 ∧ peak = fun i => (s i).frontier) 1 :=
    .op (by simp [Op.eval, Data.put, Fits]) ⟨rfl, rfl⟩
  have hhalts : DemonicHaltsPeak 4 (tagOnly (ι := ULift.{1} Unit)).program ⟨0, x.comap emb⟩
      (fun fin peak => fin = s ∧ peak = fun i => (s i).frontier) 2 :=
    htag.program_halts.mono (fun _ _ ⟨_, hfin, hEq, hpk⟩ => ⟨hfin ▸ hEq ▸ rfl, hpk⟩) le_rfl
  exact ⟨growAndTag_rename_spec (ULift.up ()) x h0 rfl rfl,
    htag.rename_eq emb_inj, hhalts.rename emb_inj⟩

end Rename

end CslibFrontierTests.WordRAMAddressSpaceStructured
