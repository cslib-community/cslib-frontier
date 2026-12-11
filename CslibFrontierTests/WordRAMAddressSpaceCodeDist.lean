/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist

/-! Boundary witnesses for `Cslib.WordRAM.AddressSpace.ClockedDist` and
`Cslib.WordRAM.AddressSpace.CodeDist`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceCodeDist

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Probability.PMF (LoopStateInv loopExit)
open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Basis Cond Fits fits_one
  fits_zero)
open Cslib.WordRAM.AddressSpace

private def rwSig (ι : Type*) : AddressSpaceSig ι := fun _ => .readWrite .fixed

/-- Sample a fair bit in register `0` until it becomes `1`, then write that bit to cell `0` of
address space `slot`. -/
private def setOneThenSample {ι : Type*} (slot : ι) : Code (rwSig ι) .exact 2 :=
  .seq (.op (.const 1 1)) <|
  .seq (.loop (.lt 0 1) (.rand 0 1)) <|
  .seq (.op (.const 1 0)) <|
  .op (.store slot rfl 1 0)

private noncomputable def flipBitPMF {ι : Type*} (x : Data ι 2) : PMF (Data ι 2) :=
  (ProbComp.unifFin 1).eval.map fun k => x.set 0 k.val

private theorem flipBitPMF_eq_one_ge_half {ι : Type*} {x : Data ι 2} (hx : x.regs 1 = 1) :
    (1 / 2 : ℝ≥0∞) ≤
      (flipBitPMF x).toOuterMeasure {y : Data ι 2 | ¬(Cond.lt 0 1).Holds ⟨y.regs, fun _ => 0⟩} := by
  classical
  have hx1 : x.set 0 1 ∈ {y : Data ι 2 | ¬(Cond.lt 0 1).Holds ⟨y.regs, fun _ => 0⟩} := by
    simp [Cond.Holds, Data.set, hx]
  have h1 : (1 / 2 : ℝ≥0∞) ≤ flipBitPMF x (x.set 0 1) := by
    rw [flipBitPMF, PMF.map_apply]
    refine le_trans ?_ (le_tsum (f := fun k : Fin 2 =>
      if x.set 0 1 = x.set 0 k.val then (ProbComp.unifFin 1).eval k else 0) 1)
    simp [ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply, one_div]
  rw [PMF.toOuterMeasure_apply]
  exact h1.trans <| (Set.indicator_of_mem hx1 _).symm.trans_le <|
    le_tsum (f := Set.indicator _ (flipBitPMF x)) (x.set 0 1)

private theorem setOneThenSample_codeExecDist {ι : Type*} [DecidableEq ι] (slot : ι) {w : ℕ}
    (hw : 1 ≤ w) (initStores : AddressSpaceStore ι) (hfront : 1 ≤ (initStores slot).frontier)
    (hwidth : 1 ≤ (initStores slot).width) :
    let peakBound := fun t => (initStores t).frontier
    ∃ μ, CodeExecDist (σ := rwSig ι) (B := .exact) w (setOneThenSample slot)
        (.init initStores) peakBound 11 μ ∧
      ∀ z ∈ μ.support, (z.addressSpaces slot).read? 0 = some 1 := by
  intro peakBound
  have hfit1 : Fits w 1 := fits_one (by omega)
  let x₁ : Data ι 2 := (Data.init initStores).set 1 1
  let g : Data ι 2 → Prop := fun u => (Cond.lt 0 1).Holds ⟨u.regs, fun _ => 0⟩
  let I : Data ι 2 → Prop := fun u => u.regs 0 = 0 ∧ u.regs 1 = 1 ∧ u.addressSpaces = initStores
  let Q : Data ι 2 → Prop := fun u => u.regs 0 = 1 ∧ u.regs 1 = 1 ∧ u.addressSpaces = initStores
  have hx₁ : LoopStateInv g I Q x₁ :=
    Or.inl ⟨by simp [g, Cond.Holds, x₁, Data.set, Data.init], by simp [I, x₁, Data.set, Data.init]⟩
  have hinv : ∀ z, I z → g z → ∀ y ∈ (flipBitPMF z).support, LoopStateInv g I Q y := by
    rintro z ⟨_, hz1, hzs⟩ _ y hy
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    fin_cases k
    · exact Or.inl ⟨by simp [g, Cond.Holds, Data.set, hz1], by simp [I, Data.set, hz1, hzs]⟩
    · exact Or.inr ⟨by simp [g, Cond.Holds, Data.set, hz1], by simp [Q, Data.set, hz1, hzs]⟩
  have hstep1 : CodeExecDist (σ := rwSig ι) (B := .exact) w (.op (.const 1 1))
      (.init initStores) peakBound (1 : ℕ) (PMF.pure x₁) :=
    .of_codeExecPeak (.op (by simp [Op.eval, Data.put, hfit1, x₁]) ⟨rfl, fun _ => le_rfl⟩)
  have hloop : CodeExecDist (σ := rwSig ι) (B := .exact) w (.loop (.lt 0 1) (.rand 0 1))
      x₁ peakBound ((1 + 2) / (1 / 2 : ℝ≥0∞) + 2) (loopExit g flipBitPMF x₁) :=
    .loop_geometric I (by simp)
      (fun z ⟨_, hz1, hzs⟩ _ => by
        have hmap (n : ℕ) (hn : n = 1) :
            ((ProbComp.unifFin n).eval.map fun k => z.set 0 k.val) = flipBitPMF z := by
          subst hn
          rfl
        exact (CodeExecDist.rand (w := w) (dst := 0) (src := 1) (x := z) (peakBound := peakBound)
          (fun t => by simp [hzs, peakBound])
          (show Fits w (z.regs 1) from hz1.symm ▸ hfit1)).congr_dist (hmap _ hz1) le_rfl)
      (fun _ _ _ => le_rfl) (fun z hI hc y hy => (hinv z hI hc y hy).imp_right fun ⟨h, _⟩ =>
        ⟨h, trivial⟩) (fun _ ⟨_, hz1, _⟩ _ => flipBitPMF_eq_one_ge_half hz1)
      (fun _ t => by simp [x₁, Data.set, Data.init, peakBound])
      (hx₁.imp_right fun ⟨h, _⟩ => ⟨h, trivial⟩)
  let bank' : AddressSpace :=
    ⟨(initStores slot).width, (initStores slot).frontier, Function.update (initStores slot).mem 0 1⟩
  have hw0 : (initStores slot).write? 0 1 = some bank' :=
    AddressSpace.write?_eq_some.mpr ⟨by omega, fits_one (by omega), rfl⟩
  have htail (z : Data ι 2) (hz : z ∈ (loopExit g flipBitPMF x₁).support) :
      CodeExecDist (σ := rwSig ι) (B := .exact) w
        (.seq (.op (.const 1 0)) (.op (.store slot rfl 1 0))) z peakBound ((1 : ℕ) + (1 : ℕ))
        (PMF.pure ((z.set 1 0).setAddressSpace slot bank')) := by
    obtain ⟨⟨_, hz0, _, hzs⟩, _⟩ := Cslib.Probability.PMF.mem_support_loopExit
      (by simp) hinv (fun _ ⟨_, hu1, _⟩ _ => flipBitPMF_eq_one_ge_half hu1) hx₁ hz
    exact CodeExecDist.seq_pure (y := z.set 1 0)
      (CodeExecDist.of_codeExecPeak (n := 1)
        (.op (by simp [Op.eval, Data.put, fits_zero w]) ⟨rfl, fun t => by simp [hzs, peakBound]⟩))
      (CodeExecDist.of_codeExecPeak (n := 1)
        (.op (by simp [Op.eval, Data.set, hz0, hzs, hw0])
          ⟨rfl, fun t => by simp [Data.set, hzs, peakBound]⟩))
  have htime : ((1 : ℕ) : ℝ≥0∞) + (((1 + 2) / (1 / 2 : ℝ≥0∞) + 2) + ((1 : ℕ) + (1 : ℕ))) ≤ 11 := by
    rw [div_eq_mul_inv, one_div, inv_inv]
    norm_num
  refine ⟨_, (hstep1.seq_pure (hloop.seq_const htail fun _ _ => le_rfl)).mono htime, fun z hz => ?_⟩
  obtain ⟨_, _, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  cases (PMF.mem_support_pure_iff _ _).mp hzu
  simpa [Data.setAddressSpace] using AddressSpace.read?_write?_self hw0

private def writeOneSpec (ι : Type*) (slot : ι) : ProblemSpec (rwSig ι) where
  pre s := 1 ≤ (s slot).frontier ∧ 1 ≤ (s slot).width
  post _ fin := (fin slot).read? 0 = some 1

/-- Exercises `toSolvesRandAt` and `mapSimulates` along `Basis.Simulates.exactStandard`. -/
theorem unit_solvesRandAt {w : ℕ} (hw : 1 ≤ w) :
    ((setOneThenSample ()).mapSimulates Basis.Simulates.exactStandard).program.SolvesRandAt w
      (writeOneSpec Unit ()) (fun _ => 11 + 1) :=
  CodeExecDist.toSolvesRandAt fun s _ ⟨hf, hw'⟩ =>
    let ⟨μ, hμ, hpost⟩ := setOneThenSample_codeExecDist () hw s hf hw'
    ⟨fun t => (s t).frontier, μ, hμ.mapSimulates Basis.Simulates.exactStandard, hpost⟩

/-- Exercises `toExecProgramDist` directly in a higher universe (`ULift.{1} Unit`). -/
theorem ulift_execProgramDist {w : ℕ} (hw : 1 ≤ w) :
    let initStores : AddressSpaceStore (ULift.{1} Unit) := fun _ => AddressSpace.ofList 1 [0]
    ∃ μ, ExecProgramDist (σ := rwSig (ULift.{1} Unit)) (B := .exact) w
        (setOneThenSample (ULift.up ())).program (.init initStores) (fun _ => 1) 12 μ := by
  intro initStores
  obtain ⟨μ, hμ, _⟩ := setOneThenSample_codeExecDist (ULift.up ()) hw initStores
    (by simp [initStores, AddressSpace.ofList]) (by simp [initStores, AddressSpace.ofList])
  exact ⟨μ.map Data.addressSpaces,
    (hμ.toExecProgramDist.mono_peak (fun _ => by simp [initStores, AddressSpace.ofList])).mono
      (by norm_num)⟩

/-- Soundness witness: `[.halt]` cannot realize a distribution supported on a different store. -/
theorem halt_rejects_modified_store :
    let s₀ : AddressSpaceStore (ULift.{1} Unit) := fun _ => AddressSpace.ofList 1 [0]
    let s₁ : AddressSpaceStore (ULift.{1} Unit) := fun _ => AddressSpace.ofList 1 [1]
    ¬ExecProgramDist (σ := rwSig (ULift.{1} Unit)) (B := .exact) (r := 1) 1 [.halt]
      (.init s₀) (fun _ => 1) 1 (PMF.pure s₁) := by
  intro s₀ s₁
  refine not_execProgramDist_halt (store := s₁) (by simp) fun heq => ?_
  have hcell := congrArg (fun st : AddressSpaceStore (ULift.{1} Unit) => (st (ULift.up ())).read? 0)
    heq
  simp [s₀, s₁, AddressSpace.read?, AddressSpace.ofList, Data.init, State.init] at hcell

end CslibFrontierTests.WordRAMAddressSpaceCodeDist
