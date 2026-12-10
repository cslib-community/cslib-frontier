/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce

/-!
# Witness Tests for Resizable Word-RAM Register-Count Reductions

Checks concrete `Fin 6 → Fin 3` (`resPhysRegs = 3`, `1` persistent register `resBase = 2`)
instantiations exercising `.grow`, `.shrink`, and `.rand`:

* `sixRegResDet_physRegs`: `resPhysRegs 1 1 1 = 3`.
* `sixRegResDetReducedReloc`: deterministic `Resizable.StateTransitionImpl` reduced from `6`
  registers (`2` persistent, `1` runtime init parameter) to `3` (`1` persistent) at `base = 1,
  w = 6` via `reduceResizableStateTransition`, including `.grow` and `.shrink`.
* `sixRegResDetReducedBaseZero`: zero-overhead `base = 0` corollary via
  `reduceResizableStateTransitionBaseZero`.
* `sixRegResRandReducedBaseZero`: randomized `Resizable.Randomized.StateTransitionImpl` using
  `.grow`, `.shrink`, and `.rand`, reduced from `6` to `3` registers via
  `reduceResizableRandStateTransitionBaseZero`.
* `sixRegResOblivReducedBaseZero`: `Resizable.Randomized.ObliviousSequenceImpl` using `.grow`,
  `.shrink`, and `.rand`, reduced from `6` to `3` registers via
  `reduceResizableObliviousSequenceBaseZero`.
* `sixRegResDet_not_readsWidth`: verifies `¬ReadsWidth` preservation.
* `sixRegRes_flatProg`: exercises `compileRCode_toExecRProgramDist_base_zero`.
-/

@[expose] public section

namespace CslibFrontierTests.WordRAMResizableRegisterReduce

open Cslib Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable Cslib.WordRAM.Resizable.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.WordRAM.Resizable.RegisterReduce
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open scoped ENNReal

/-! ## 1. Deterministic resizable `StateTransitionImpl`: `Fin 6 → Fin 3` -/

/-- Single-operation specification returning a fixed `v < 16` provided at initialization. -/
abbrev cellSpec : StateTransitionSpec.{0, 0, 0} where
  State := ℕ
  Op := PUnit
  Result _ := ℕ
  valid s _ := s < 16
  step s _ s' a := s' = s ∧ a = s

/-- `6`-register resizable subroutine (`1` init param in reg `4`, `2` persistent regs `3` and `5`)
growing `1` cell at init, and performing `.grow`, `.shrink`, and `.load` on each operation. -/
def sixRegResDetSub : WordRAM.Resizable.SubroutineCode .standard 6 1 where
  baseReg := 3
  initParams := ⟨fun _ => 4, fun i j _ => Subsingleton.elim i j⟩
  input q := decide (q = 0 ∨ q = 4)
  input_baseReg_false := by decide
  initCode := .seq (.grow 3) (.seq (.op (.store 3 4)) (.op (.copy 5 3)))
  code := .seq (.grow 0) (.seq .shrink (.op (.load 4 5)))

/-- Physical register bank shrinks from `6` to `3`. -/
theorem sixRegResDet_physRegs : resPhysRegs 1 ([4] : List (Fin 6)).length
    ([4] : List (Fin 6)).length = 3 := rfl

/-- Reduction introduces no width-reading instructions. -/
theorem sixRegResDet_not_readsWidth :
    ¬(reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResDetSub [4] [4]).ReadsWidth :=
  reduceResizableSubroutineCode_not_readsWidth exactAdditiveSimStandard
    [4] [4] (by
      simp [WordRAM.Resizable.SubroutineCode.ReadsWidth, sixRegResDetSub, RCode.ReadsWidth,
        Op.ReadsWidth])

private theorem det_init_above {base v : ℕ} {x₀ : RData 6} (hb : base ≤ 1) (hv : v < 16)
    (hx₀ : x₀.Bounded 6) (hfr : x₀.frontier = base) (hpar : x₀.regs 4 = v) :
    let y : RData 6 := ⟨Function.update (Function.update x₀.regs 3 base) 5 base,
      Function.update x₀.mem base v, base + 1⟩
    RDemonicExecAbove 6 base (base + 1) sixRegResDetSub.initCode x₀ 3 (· = y) ∧
      (y.Bounded 6 ∧ y.frontier = base + 1 ∧ y.regs 3 = base ∧ y.regs 5 = base ∧ y.mem base = v) ∧
      ∀ addr < base, y.mem addr = x₀.mem addr := by
  let y : RData 6 := ⟨Function.update (Function.update x₀.regs 3 base) 5 base,
    Function.update x₀.mem base v, base + 1⟩
  have hf1 : Fits 6 (base + 1) := by simp only [Fits]; omega
  have hfv : Fits 6 v := by simp only [Fits]; omega
  have hfb : Fits 6 base := by simp only [Fits]; omega
  have hex : RDemonicExecAbove 6 base (base + 1) sixRegResDetSub.initCode x₀ 3 (· = y) := by
    have h1 : RDemonicExecAbove (B := .standard) 6 base (base + 1) (.grow 3) x₀ 1
        (fun x₁ => ∃ m₁, x₁ = ⟨Function.update x₀.regs 3 x₀.frontier, m₁, x₀.frontier + 1⟩ ∧
          DemonicGrow 6 x₀.frontier 1 x₀.mem m₁) :=
      .grow (by omega) (by rw [hfr]; exact hf1) fun m₁ hm₁ => ⟨m₁, rfl, hm₁⟩
    rw [show (3 : ℕ) = 1 + (1 + 1) from rfl]
    refine h1.seq fun x₁ ⟨m₁, hx₁, hm₁⟩ => ?_
    subst hx₁
    let x₂ : RData 6 :=
      (RData.mk (Function.update x₀.regs 3 x₀.frontier) m₁ (x₀.frontier + 1)).write base v
    have h2 : RDemonicExecAbove (B := .standard) 6 base (base + 1) (.op (.store 3 4))
        ⟨Function.update x₀.regs 3 x₀.frontier, m₁, x₀.frontier + 1⟩ 1 (· = x₂) :=
      .op (by dsimp only; omega) (by simp [evalResizable, hfr, hpar, x₂]) rfl
    have hmem : x₂.mem = Function.update x₀.mem base v := by
      funext a
      by_cases ha : a = base
      · subst ha; simp [x₂, RData.write]
      · simp only [x₂, RData.write_mem, Function.update_of_ne ha]
        by_cases hlt : a < base
        · exact hm₁.1 a (by omega)
        · rw [hm₁.2.2 a (by omega), hx₀.zero_above (by omega)]
    have h3 : RDemonicExecAbove (B := .standard) 6 base (base + 1) (.op (.copy 5 3)) x₂ 1
        (· = y) :=
      .op (by simp [x₂]; omega) (by simpa [evalResizable, x₂, RData.set, hfr, y] using hmem) rfl
    exact h2.seq fun _ hz => hz ▸ h3
  refine ⟨hex, ⟨⟨⟨fun i => ?_, fun a => ?_⟩, hf1, fun a ha => ?_⟩, rfl,
    by simp, by simp, by simp⟩, fun addr hlt => by simp [show addr ≠ base by omega]⟩
  · by_cases h5 : i = 5
    · subst h5; simpa [y] using hfb
    · by_cases h3 : i = 3
      · subst h3; simpa [y, h5] using hfb
      · simpa [y, h5, h3] using hx₀.regs_fits i
  · by_cases ha : a = base
    · subst ha; simpa [y] using hfv
    · simpa [y, ha] using hx₀.mem_fits a
  · dsimp only at ha ⊢
    rw [Function.update_of_ne (by omega : a ≠ base)]
    exact hx₀.zero_above (by omega)

private theorem det_step_above {base v : ℕ} {x : RData 6} (hb : base ≤ 1)
    (hxb : x.Bounded 6) (hfr : x.frontier = base + 1) (h5 : x.regs 5 = base)
    (hm : x.mem base = v) :
    let y : RData 6 := (x.set 0 (base + 1)).set 4 v
    RDemonicExecAbove 6 base (base + 2) sixRegResDetSub.code x 3 (· = y) := by
  let y : RData 6 := (x.set 0 (base + 1)).set 4 v
  have hf2 : Fits 6 (x.frontier + 1) := by simp only [Fits]; omega
  have h1 : RDemonicExecAbove (B := .standard) 6 base (base + 2) (.grow 0) x 1
      (fun x₁ => ∃ m₁, x₁ = ⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ ∧
        DemonicGrow 6 x.frontier 1 x.mem m₁) :=
    .grow (by omega) hf2 fun m₁ hm₁ => ⟨m₁, rfl, hm₁⟩
  rw [show (3 : ℕ) = 1 + (1 + 1) from rfl]
  refine h1.seq fun x₁ ⟨m₁, hx₁, hm₁⟩ => ?_
  subst hx₁
  let x₂ : RData 6 := ⟨Function.update x.regs 0 x.frontier, x.mem, x.frontier⟩
  have hcl : clear m₁ x.frontier 1 = x.mem := clear_demonicGrow_eq hxb hm₁
  have h2 : RDemonicExecAbove (B := .standard) 6 base (base + 2) .shrink
      ⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ 1 (· = x₂) :=
    .shrink (by dsimp only; omega) (by dsimp only; omega)
      (by simp only [x₂, Nat.add_sub_cancel, hcl])
  have h3 : RDemonicExecAbove (B := .standard) 6 base (base + 2) (.op (.load 4 5)) x₂ 1 (· = y) :=
    .op (by simp [x₂]; omega) (by simp [evalResizable, x₂, h5, hfr, hm, RData.set, y]) rfl
  exact h2.seq fun _ hz => hz ▸ h3

/-- Certificate for `sixRegResDetSub` parameterized by `base ≤ 1`. -/
def sixRegResDetCert (base : ℕ) (hb : base ≤ 1) :
    StateTransitionImpl sixRegResDetSub cellSpec 6 base (fun _ => 7) 7 where
  spaceBound _ := 1
  peakSpaceBound _ _ := 2
  initTime := 3
  charge _ _ := 3
  rep s x := x.Bounded 6 ∧ s = 7 ∧ x.frontier = base + 1 ∧ x.regs 3 = base ∧ x.regs 5 = base ∧
    x.mem base = 7
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 4)
  bounded hr := hr.1
  frontier_le hr := ⟨by omega, by omega, hr.2.2.2.1⟩
  rep_supported hreg hfr hmem hb' hr :=
    ⟨hb', hr.2.1, hfr.trans hr.2.2.1, (hreg 3 (by decide)).trans hr.2.2.2.1,
      (hreg 5 (by decide)).trans hr.2.2.2.2.1,
      (hmem base le_rfl (by omega)).trans hr.2.2.2.2.2⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit _ _ _ _ := by decide
  encode_matches _ _ := trivial
  init_exec hx₀ hfr hpar _ := by
    obtain ⟨he, ⟨hyb, hfy, h3, h5, hm⟩, hc⟩ := det_init_above hb (by decide) hx₀ hfr (hpar 0)
    exact ⟨_, he.toRDemonicExec, ⟨hyb, rfl, hfy, h3, h5, hm⟩, le_rfl, hc⟩
  step_exec {s x} _ hr _ _ _ := by
    obtain ⟨hxb, rfl, hfr, h3, h5, hm⟩ := hr
    have he := det_step_above hb hxb hfr h5 hm
    refine ⟨_, 7, 7, 3, he.toRDemonicExec, ⟨rfl, rfl⟩, by simp [RData.set],
      ⟨(hxb.set (by simp only [Fits]; omega)).set (by decide), rfl, by simp [RData.set, hfr],
        by simp [RData.set, h3], by simp [RData.set, h5], hm⟩,
      fun _ _ => rfl, le_rfl⟩

/-- Relocatable (`base = 1`, `w = 6`) reduction of `sixRegResDetCert` from `6` registers (`2`
persistent) down to `3` physical registers (`1` persistent register `resBase = 2`). -/
def sixRegResDetReducedReloc :
    StateTransitionImpl (reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResDetSub [4] [4]) cellSpec 6 1 (fun _ => 7) 7 :=
  reduceResizableStateTransition exactAdditiveSimStandard arity_le_two_standard
    (sixRegResDetCert 1 le_rfl) [4] [4] (by simp) (fun _ _ _ => trivial)
    (fun v hv => by rw [List.mem_singleton] at hv; subst hv; decide)
    (fun _ _ _ h => congrArg some (h 4 List.mem_cons_self))
    (fun hx₀ hfr hpar _ => by
      obtain ⟨he, ⟨hyb, hfy, h3, h5, hm⟩, hc⟩ := det_init_above le_rfl (by decide) hx₀ hfr (hpar 0)
      exact ⟨_, he, ⟨hyb, rfl, hfy, h3, h5, hm⟩, le_rfl, hc⟩)
    (fun _ hr _ _ _ => by
      obtain ⟨hxb, rfl, hfr, h3, h5, hm⟩ := hr
      have he := det_step_above le_rfl hxb hfr h5 hm
      exact ⟨_, 7, 7, 3, he, ⟨rfl, rfl⟩, by simp [sixRegResDetCert, RData.set],
        ⟨(hxb.set (by decide)).set (by decide), rfl, by simp [RData.set, hfr],
          by simp [RData.set, h3], by simp [RData.set, h5], hm⟩,
        fun _ _ => rfl, le_rfl⟩)

/-- Zero-overhead `base = 0` reduction requiring no `RDemonicExecAbove` witnesses. -/
def sixRegResDetReducedBaseZero :
    StateTransitionImpl (reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResDetSub [4] [4]) cellSpec 6 0 (fun _ => 7) 7 :=
  reduceResizableStateTransitionBaseZero exactAdditiveSimStandard arity_le_two_standard
    (sixRegResDetCert 0 (Nat.zero_le _)) [4] [4] (by simp) (fun _ _ _ => trivial)
    (fun v hv => by rw [List.mem_singleton] at hv; subst hv; decide)
    (fun _ _ _ h => congrArg some (h 4 List.mem_cons_self))

/-! ## 2. Randomized resizable `StateTransitionImpl` and `ObliviousSequenceImpl`: `Fin 6 → Fin 3` -/

/-- Specification returning a bit `0` or `1`. -/
abbrev rCoinSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a ≤ 1

/-- `6`-register randomized resizable subroutine growing `1` cell containing `1`, then running
`.grow`, `.shrink`, `.load`, and `.rand` on every call. -/
def sixRegResRandSub : WordRAM.Resizable.SubroutineCode .standard 6 0 where
  baseReg := 3
  initParams := ⟨Fin.elim0, fun i => i.elim0⟩
  input _ := false
  input_baseReg_false := rfl
  initCode := .seq (.op (.const 4 1)) sixRegResDetSub.initCode
  code := .seq sixRegResDetSub.code (.rand 4 4)

/-- Single-step output distribution of `sixRegResRandSub.code`. -/
noncomputable def randStepPMF (x : RData 6) : PMF (RData 6) :=
  (ProbComp.unifFin 1).eval.map fun k : Fin 2 => (x.set 0 1).set 4 k.val

private theorem rand_init_exec0 {x₀ : RData 6} (hx₀ : x₀.Bounded 6) (hfr : x₀.frontier = 0) :
    let x1 := x₀.set 4 1
    let y : RData 6 := ⟨Function.update (Function.update x1.regs 3 0) 5 0,
      Function.update x₀.mem 0 1, 1⟩
    ExecRCodeDist 6 sixRegResRandSub.initCode x₀ (PMF.pure y) 4 1 ∧
      (y.Bounded 6 ∧ y.frontier = 1 ∧ y.regs 3 = 0 ∧ y.regs 5 = 0 ∧ y.mem 0 = 1) := by
  let x1 := x₀.set 4 1
  have h1 : RDemonicExec (B := .standard) 6 1 (.op (.const 4 1)) x₀ 1 (· = x1) :=
    .op (by omega) (by simp [evalResizable, RData.put_of_fits (by decide : Fits 6 1), x1]) rfl
  obtain ⟨he, hinv, _⟩ := det_init_above (base := 0) (v := 1) (x₀ := x1) (Nat.zero_le _)
    (by decide) (hx₀.set (by decide)) hfr (by simp [x1])
  have h12 := ExecRCodeDist.of_demonicExec (h1.seq_eq he.toRDemonicExec)
  exact ⟨h12.congr_dist rfl (by norm_num), hinv⟩

private theorem rand_step_exec0 {x : RData 6} (hxb : x.Bounded 6) (hfr : x.frontier = 1)
    (h5 : x.regs 5 = 0) (hm : x.mem 0 = 1) :
    ExecRCodeDist 6 sixRegResRandSub.code x (randStepPMF x) 4 2 := by
  have h1 := ExecRCodeDist.of_demonicExec (det_step_above (base := 0) (v := 1) (Nat.zero_le _)
    hxb hfr h5 hm).toRDemonicExec
  let x1 : RData 6 := (x.set 0 1).set 4 1
  have hr4 : x1.regs 4 = 1 := by simp [x1]
  have h2 := ExecRCodeDist.rand (B := .standard) (w := 6) (L_peak := 2) (dst := 4) (src := 4)
    (x := x1) (by simp [x1, hfr]) (by rw [hr4]; decide)
  refine (h1.seq_pure h2).congr_dist ?_ (by norm_num)
  rw [hr4]
  simp only [randStepPMF, x1, RData.set, Function.update_idem]

/-- Randomized resizable `StateTransitionImpl` certificate at `base = 0, w = 6`. -/
noncomputable def sixRegResRandCert :
    Randomized.StateTransitionImpl sixRegResRandSub rCoinSpec 6 0 Fin.elim0 .unit where
  Seed := Unit
  seedLaw _ := PMF.pure ()
  spaceBound _ := 1
  peakSpaceBound _ _ := 2
  initTime := 4
  charge _ _ := 4
  rep _ _ x := x.Bounded 6 ∧ x.frontier = 1 ∧ x.regs 3 = 0 ∧ x.regs 5 = 0 ∧ x.mem 0 = 1
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 4)
  bounded hr := hr.1
  frontier_le hr := ⟨Nat.zero_le _, by omega, hr.2.2.1⟩
  rep_supported hreg hfr hmem hb' hr :=
    ⟨hb', hfr.trans hr.2.1, (hreg 3 rfl).trans hr.2.2.1, (hreg 5 rfl).trans hr.2.2.2.1,
      (hmem 0 le_rfl (by omega)).trans hr.2.2.2.2⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit _ _ _ h := by cases h
  encode_matches _ _ := trivial
  init_exec hx₀ hfr _ _ := by
    obtain ⟨he, hinv⟩ := rand_init_exec0 hx₀ hfr
    refine ⟨PMF.pure ((), _), by simpa using he, fun θ => by cases θ; simp, fun p hp => ?_⟩
    rw [PMF.mem_support_pure_iff] at hp; subst hp
    exact ⟨hinv, le_rfl, fun _ h => by omega⟩
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState Unit PUnit (RData 6)) : PMF (CoupledState Unit PUnit (RData 6)) :=
      (randStepPMF t.data).map fun y => ⟨(), .unit, y⟩
    refine ⟨μ, fun _ => 4, fun t ht => ?_, fun _ _ θ => by
      cases θ
      exact ((PMF.map CoupledState.seed (ν.bind μ)).coe_le_one ()).trans (by simp),
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨_, ⟨hxb, hfr, h3, h5, hm⟩, _, _⟩ := hsupp t ht
    refine ⟨by simpa [μ, PMF.map_comp, Function.comp_def,
      show (fun x : RData 6 => x) = id from rfl, PMF.map_id] using rand_step_exec0 hxb hfr h5 hm,
      fun q hq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨k.val, Nat.le_of_lt_succ k.isLt, by simp [RData.set],
      ⟨(hxb.set (by decide)).set (by simp only [Fits]; omega), by simp [RData.set, hfr],
        by simp [RData.set, h3], by simp [RData.set, h5], hm⟩, fun _ h => by omega⟩

/-- Zero-overhead `base = 0` reduction of `sixRegResRandCert` from `6` to `3` registers. -/
noncomputable def sixRegResRandReducedBaseZero :
    Randomized.StateTransitionImpl (reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResRandSub [] [4]) rCoinSpec 6 0 Fin.elim0 .unit :=
  reduceResizableRandStateTransitionBaseZero exactAdditiveSimStandard arity_le_two_standard
    sixRegResRandCert [] [4] (by simp) (fun _ _ _ => trivial) (fun _ h => by cases h)
    (fun _ _ _ h => congrArg some (h 4 List.mem_cons_self))

/-- Zero-overhead `base = 0` reduction of the derived `ObliviousSequenceImpl` from `6` to `3`
registers (`1` persistent register), preserving `Contract` verbatim. -/
noncomputable def sixRegResOblivReducedBaseZero :
    Randomized.ObliviousSequenceImpl (reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResRandSub [] [4])
      (rCoinSpec.toObliviousSequenceSpec .unit) 6 0 Fin.elim0 :=
  reduceResizableObliviousSequenceBaseZero exactAdditiveSimStandard arity_le_two_standard
    (sixRegResRandCert.toObliviousSequenceImpl (fun _ => 1) (fun _ _ => 2)
      (hspace := fun _ _ _ => le_rfl) (hpeak := fun _ _ _ _ _ => le_rfl))
    [] [4] (by simp)
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ h => congrArg some (h 4 List.mem_cons_self))

/-- Flat compiled `RProgram` corollary at `base = 0`. -/
theorem sixRegRes_flatProg {x : RData 6} (hxb : x.Bounded 6) (hfr : x.frontier = 1)
    (h5 : x.regs 5 = 0) (hm : x.mem 0 = 1) :
    ExecRProgramDist 6 ((compileRCode exactAdditiveSimStandard 0 6
      sixRegResRandSub.code).program 0) 0 (embR 0 0 6 0 x)
      ((randStepPMF x).map (embR 0 0 6 0)) ((dilation : ℝ≥0∞) * 4 + 1) (2 + 6) :=
  compileRCode_toExecRProgramDist_base_zero exactAdditiveSimStandard arity_le_two_standard
    (by decide) (by decide) 0 (rand_step_exec0 hxb hfr h5 hm)

end CslibFrontierTests.WordRAMResizableRegisterReduce
