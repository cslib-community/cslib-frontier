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
* `sixRegRes_randCodeBaseZero`: exercises `compileRCode_execRCodeDist_base_zero`.
-/

public section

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

/-- Shared physical representation invariant for the `6`-register single-cell witness subroutines:
`x` is `6`-bounded with frontier `base + 1`, persistent registers `3` and `5` holding `base`,
and `mem[base] = v`. -/
private structure CellRep (base v : ℕ) (x : RData 6) : Prop where
  bounded : x.Bounded 6
  frontier_eq : x.frontier = base + 1
  reg3_eq : x.regs 3 = base
  reg5_eq : x.regs 5 = base
  mem_eq : x.mem base = v

private theorem CellRep.of_agree {base v : ℕ} {x x' : RData 6} (hr : CellRep base v x)
    (h3 : x'.regs 3 = x.regs 3) (h5 : x'.regs 5 = x.regs 5) (hfr : x'.frontier = x.frontier)
    (hmem : ∀ a, base ≤ a → a < x.frontier → x'.mem a = x.mem a) (hb' : x'.Bounded 6) :
    CellRep base v x' :=
  ⟨hb', hfr.trans hr.frontier_eq, h3.trans hr.reg3_eq, h5.trans hr.reg5_eq,
    (hmem base le_rfl (hr.frontier_eq ▸ Nat.lt_succ_self base)).trans hr.mem_eq⟩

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

private def detInitResult (base v : ℕ) (x₀ : RData 6) : RData 6 :=
  ⟨Function.update (Function.update x₀.regs 3 base) 5 base, Function.update x₀.mem base v, base + 1⟩

private theorem det_init_above {base v : ℕ} {x₀ : RData 6} (hb : base ≤ 1) (hv : v < 16)
    (hx₀ : x₀.Bounded 6) (hfr : x₀.frontier = base) (hpar : x₀.regs 4 = v) :
    RDemonicExecAbove 6 base (base + 1) sixRegResDetSub.initCode x₀ 3
        (· = detInitResult base v x₀) ∧
      CellRep base v (detInitResult base v x₀) ∧
      ∀ addr < base, (detInitResult base v x₀).mem addr = x₀.mem addr := by
  have hf1 : Fits 6 (base + 1) := by
    simp only [Fits]
    omega
  have hfv : Fits 6 v := by
    simp only [Fits]
    omega
  have hfb : Fits 6 base := by
    simp only [Fits]
    omega
  have hex : RDemonicExecAbove 6 base (base + 1) sixRegResDetSub.initCode x₀ 3
      (· = detInitResult base v x₀) := by
    have h1 : RDemonicExecAbove (B := .standard) 6 base (base + 1) (.grow 3) x₀ 1
        (fun x₁ => ∃ m₁, x₁ = ⟨Function.update x₀.regs 3 x₀.frontier, m₁, x₀.frontier + 1⟩ ∧
          DemonicGrow 6 x₀.frontier 1 x₀.mem m₁) :=
      .grow (by omega) (by
        rw [hfr]
        exact hf1) fun m₁ hm₁ => ⟨m₁, rfl, hm₁⟩
    change RDemonicExecAbove 6 base (base + 1) sixRegResDetSub.initCode x₀ (1 + (1 + 1)) _
    refine h1.seq fun x₁ ⟨m₁, hx₁, hm₁⟩ => ?_
    subst hx₁
    obtain ⟨hm₁_lt, _, hm₁_zero⟩ := hm₁
    let x₂ : RData 6 :=
      (RData.mk (Function.update x₀.regs 3 x₀.frontier) m₁ (x₀.frontier + 1)).write base v
    have h2 : RDemonicExecAbove (B := .standard) 6 base (base + 1) (.op (.store 3 4))
        ⟨Function.update x₀.regs 3 x₀.frontier, m₁, x₀.frontier + 1⟩ 1 (· = x₂) :=
      .op (by
        dsimp only
        omega) (by simp [evalResizable, hfr, hpar, x₂]) rfl
    have hmem : x₂.mem = Function.update x₀.mem base v := by
      funext a
      by_cases ha : a = base
      · subst ha
        simp [x₂, RData.write]
      · simp only [x₂, RData.write_mem, Function.update_of_ne ha]
        by_cases hlt : a < base
        · exact hm₁_lt a (by omega)
        · rw [hm₁_zero a (by omega), hx₀.zero_above (by omega)]
    have h3 : RDemonicExecAbove (B := .standard) 6 base (base + 1) (.op (.copy 5 3)) x₂ 1
        (· = detInitResult base v x₀) :=
      .op (by
        simp only [x₂, RData.write_frontier]
        omega)
        (by simpa [evalResizable, x₂, RData.set, hfr, detInitResult] using hmem) rfl
    exact h2.seq fun _ hz => hz ▸ h3
  refine ⟨hex, ⟨⟨⟨fun i => ?_, fun a => ?_⟩, hf1, fun a ha => ?_⟩, rfl,
    by simp [detInitResult], by simp [detInitResult], by simp [detInitResult]⟩,
    fun addr hlt => by simp [detInitResult, show addr ≠ base by omega]⟩
  · by_cases h5 : i = 5
    · subst h5
      simpa [detInitResult] using hfb
    · by_cases h3 : i = 3
      · subst h3
        simpa [detInitResult, h5] using hfb
      · simpa [detInitResult, h5, h3] using hx₀.regs_fits i
  · by_cases ha : a = base
    · subst ha
      simpa [detInitResult] using hfv
    · simpa [detInitResult, ha] using hx₀.mem_fits a
  · dsimp only [detInitResult] at ha ⊢
    rw [Function.update_of_ne (by omega : a ≠ base)]
    exact hx₀.zero_above (by omega)

private theorem det_step_above {base v : ℕ} {x : RData 6} (hb : base ≤ 1)
    (hxb : x.Bounded 6) (hfr : x.frontier = base + 1) (h5 : x.regs 5 = base)
    (hm : x.mem base = v) :
    RDemonicExecAbove 6 base (base + 2) sixRegResDetSub.code x 3
      (· = (x.set 0 (base + 1)).set 4 v) := by
  have hf2 : Fits 6 (x.frontier + 1) := by
    simp only [Fits]
    omega
  have h1 : RDemonicExecAbove (B := .standard) 6 base (base + 2) (.grow 0) x 1
      (fun x₁ => ∃ m₁, x₁ = ⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ ∧
        DemonicGrow 6 x.frontier 1 x.mem m₁) :=
    .grow (by omega) hf2 fun m₁ hm₁ => ⟨m₁, rfl, hm₁⟩
  change RDemonicExecAbove 6 base (base + 2) sixRegResDetSub.code x (1 + (1 + 1)) _
  refine h1.seq fun x₁ ⟨m₁, hx₁, hm₁⟩ => ?_
  subst hx₁
  let x₂ : RData 6 := ⟨Function.update x.regs 0 x.frontier, x.mem, x.frontier⟩
  have hcl : clear m₁ x.frontier 1 = x.mem := clear_demonicGrow_eq hxb hm₁
  have h2 : RDemonicExecAbove (B := .standard) 6 base (base + 2) .shrink
      ⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ 1 (· = x₂) :=
    .shrink
      (by
        dsimp only
        omega)
      (by
        dsimp only
        omega)
      (by simp only [x₂, Nat.add_sub_cancel, hcl])
  have h3 : RDemonicExecAbove (B := .standard) 6 base (base + 2) (.op (.load 4 5)) x₂ 1
      (· = (x.set 0 (base + 1)).set 4 v) :=
    .op (by
      simp only [x₂]
      omega) (by simp [evalResizable, x₂, h5, hfr, hm, RData.set]) rfl
  exact h2.seq fun _ hz => hz ▸ h3

/-- Certificate for `sixRegResDetSub` parameterized by `base ≤ 1`. -/
def sixRegResDetCert (base : ℕ) (hb : base ≤ 1) :
    StateTransitionImpl sixRegResDetSub cellSpec 6 base (fun _ => 7) 7 where
  spaceBound _ := 1
  peakSpaceBound _ _ := 2
  initTime := 3
  charge _ _ := 3
  rep s x := s = 7 ∧ CellRep base 7 x
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 4)
  bounded hr := hr.2.bounded
  frontier_le hr := ⟨by
    have := hr.2.frontier_eq
    omega, by
    have := hr.2.frontier_eq
    omega, hr.2.reg3_eq⟩
  rep_supported hreg hfr hmem hb' := fun ⟨hs, hcell⟩ =>
    ⟨hs, hcell.of_agree (hreg 3 (by decide)) (hreg 5 (by decide)) hfr hmem hb'⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit _ _ _ _ := by decide
  encode_matches _ _ := trivial
  init_exec hx₀ hfr hpar _ := by
    obtain ⟨he, hcell, hc⟩ := det_init_above hb (by decide) hx₀ hfr (hpar 0)
    exact ⟨_, he.toRDemonicExec, ⟨rfl, hcell⟩, le_rfl, hc⟩
  step_exec {s x} _ := fun ⟨hs, hcell⟩ _ _ _ => by
    subst hs
    have he := det_step_above hb hcell.bounded hcell.frontier_eq hcell.reg5_eq hcell.mem_eq
    have hfit1 : Fits 6 (base + 1) := by
      simp only [Fits]
      omega
    refine ⟨_, 7, 7, 3, he.toRDemonicExec, ⟨rfl, rfl⟩, by simp [RData.set],
      ⟨rfl, ⟨(hcell.bounded.set hfit1).set (by decide), by simp [RData.set, hcell.frontier_eq],
        by simp [RData.set, hcell.reg3_eq], by simp [RData.set, hcell.reg5_eq], hcell.mem_eq⟩⟩,
      fun _ _ => rfl, le_rfl⟩

/-- Relocatable (`base = 1`, `w = 6`) reduction of `sixRegResDetCert` from `6` registers (`2`
persistent) down to `3` physical registers (`1` persistent register `resBase = 2`). -/
def sixRegResDetReducedReloc :
    StateTransitionImpl (reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResDetSub [4] [4]) cellSpec 6 1 (fun _ => 7) 7 :=
  reduceResizableStateTransition exactAdditiveSimStandard arity_le_two_standard
    (sixRegResDetCert 1 le_rfl) [4] [4] (by simp) (fun _ _ _ => trivial)
    (fun v hv => by
      rw [List.mem_singleton] at hv
      subst hv
      decide)
    (fun _ _ _ h => congrArg some (h 4 List.mem_cons_self))
    (fun hx₀ hfr hpar _ => by
      obtain ⟨he, hcell, hc⟩ := det_init_above le_rfl (by decide) hx₀ hfr (hpar 0)
      exact ⟨_, he, ⟨rfl, hcell⟩, le_rfl, hc⟩)
    (fun _ hr _ _ _ => by
      obtain ⟨rfl, hcell⟩ := hr
      have he := det_step_above le_rfl hcell.bounded hcell.frontier_eq hcell.reg5_eq hcell.mem_eq
      exact ⟨_, 7, 7, 3, he, ⟨rfl, rfl⟩, by simp [sixRegResDetCert, RData.set],
        ⟨rfl, ⟨(hcell.bounded.set (by decide)).set (by decide),
          by simp [RData.set, hcell.frontier_eq], by simp [RData.set, hcell.reg3_eq],
          by simp [RData.set, hcell.reg5_eq], hcell.mem_eq⟩⟩,
        fun _ _ => rfl, le_rfl⟩)

/-- Zero-overhead `base = 0` reduction requiring no `RDemonicExecAbove` witnesses. -/
def sixRegResDetReducedBaseZero :
    StateTransitionImpl (reduceResizableSubroutineCode exactAdditiveSimStandard
      sixRegResDetSub [4] [4]) cellSpec 6 0 (fun _ => 7) 7 :=
  reduceResizableStateTransitionBaseZero exactAdditiveSimStandard arity_le_two_standard
    (sixRegResDetCert 0 (Nat.zero_le _)) [4] [4] (by simp) (fun _ _ _ => trivial)
    (fun v hv => by
      rw [List.mem_singleton] at hv
      subst hv
      decide)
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
    ExecRCodeDist 6 sixRegResRandSub.initCode x₀
        (PMF.pure (detInitResult 0 1 (x₀.set 4 1))) 4 1 ∧
      CellRep 0 1 (detInitResult 0 1 (x₀.set 4 1)) := by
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
    (x := x1) (by simp [x1, hfr]) (by
      rw [hr4]
      decide)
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
  rep _ _ x := CellRep 0 1 x
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 4)
  bounded hr := hr.bounded
  frontier_le hr := ⟨Nat.zero_le _, by
    have := hr.frontier_eq
    omega, hr.reg3_eq⟩
  rep_supported hreg hfr hmem hb' hr :=
    hr.of_agree (hreg 3 rfl) (hreg 5 rfl) hfr hmem hb'
  potential_supported _ _ _ _ := rfl
  arguments_fit _ _ _ h := by cases h
  encode_matches _ _ := trivial
  init_exec hx₀ hfr _ _ := by
    obtain ⟨he, hinv⟩ := rand_init_exec0 hx₀ hfr
    refine ⟨PMF.pure ((), _), by simpa using he, fun θ => by
      cases θ
      simp, fun p hp => ?_⟩
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨hinv, le_rfl, fun _ h => by omega⟩
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState Unit PUnit (RData 6)) : PMF (CoupledState Unit PUnit (RData 6)) :=
      (randStepPMF t.data).map fun y => ⟨(), .unit, y⟩
    refine ⟨μ, fun _ => 4, fun t ht => ?_, fun _ _ θ => by
      cases θ
      exact ((PMF.map CoupledState.seed (ν.bind μ)).coe_le_one ()).trans (by simp),
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨_, hcell, _, _⟩ := hsupp t ht
    refine ⟨by simpa [μ, PMF.map_comp, Function.comp_def,
      show (fun x : RData 6 => x) = id from rfl, PMF.map_id] using
      rand_step_exec0 hcell.bounded hcell.frontier_eq hcell.reg5_eq hcell.mem_eq, fun q hq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have hfk : Fits 6 k.val := by
      simp only [Fits]
      omega
    exact ⟨k.val, Nat.le_of_lt_succ k.isLt, by simp [RData.set],
      ⟨(hcell.bounded.set (by decide)).set hfk, by simp [RData.set, hcell.frontier_eq],
        by simp [RData.set, hcell.reg3_eq], by simp [RData.set, hcell.reg5_eq], hcell.mem_eq⟩,
      fun _ h => by omega⟩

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
    [] [4]
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ h => congrArg some (h 4 List.mem_cons_self))

/-- Direct standalone `ExecRCodeDist` corollary at `base = 0`. -/
theorem sixRegRes_randCodeBaseZero {x : RData 6} (hxb : x.Bounded 6) (hfr : x.frontier = 1)
    (h5 : x.regs 5 = 0) (hm : x.mem 0 = 1) :
    ExecRCodeDist 6 (compileRCode exactAdditiveSimStandard 0 6 sixRegResRandSub.code)
      (embR 0 0 6 0 x) ((randStepPMF x).map (embR 0 0 6 0)) ((dilation : ℝ≥0∞) * 4) (2 + 6) :=
  compileRCode_execRCodeDist_base_zero exactAdditiveSimStandard arity_le_two_standard
    (by decide) (by decide) (rand_step_exec0 hxb hfr h5 hm)

end CslibFrontierTests.WordRAMResizableRegisterReduce
