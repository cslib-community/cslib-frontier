/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.ExpectedCalls
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Dist
public import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable.RSim
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases

/-!
# Flat-program expected-time lifting for fixed-memory `Code`

Connects fixed-memory `compileCodeRand_execRCodeDist` to flat-program execution on
`(compileCodeRand isExact C a c).program out`, establishing fault-freedom, almost-sure halting,
expected time and `expectedRandCalls` bounds, and exact zero-bias halting probabilities on every
`bidirHaltedFiber`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_program`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open scoped ENNReal

private theorem ofCode_size {B : Basis} {n : ℕ} (c : Code B n) : (RCode.ofCode c).size = c.size :=
    by
  induction c <;> simp_all [RCode.ofCode, RCode.size, Code.size]

private def instrToRInstr {B : Basis} {n : ℕ} : Instr B n → RInstr B n
  | .op o => .op o
  | .jump t => .jump t
  | .branch c t => .branch c t
  | .halt i => .halt i
  | .rand d s => .rand d s

private theorem ofCode_assemble {B : Basis} {n : ℕ} (c : Code B n) (pc : ℕ) :
    (RCode.ofCode c).assemble pc = (c.assemble pc).map instrToRInstr := by
  induction c generalizing pc with
  | skip | op _ | rand _ _ => rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    simp [RCode.ofCode, RCode.assemble, Code.assemble, Cslib.Program.Code.assemble, ofCode_size,
      ih₁, ih₂]
  | branch cond pos neg ihp ihn =>
    simp [RCode.ofCode, RCode.assemble, Code.assemble, Cslib.Program.Code.assemble, flatMachine,
      instrToRInstr, ofCode_size, ihp, ihn]
  | loop cd body ih | loopUntil cd body ih =>
    simp [RCode.ofCode, RCode.assemble, Code.assemble, Cslib.Program.Code.assemble, flatMachine,
      instrToRInstr, ofCode_size, ih, Nat.add_assoc]

private def liftRCfg {n : ℕ} (L : ℕ) : RandCfg n → RCfg n
  | .running s => .running ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩
  | .halted v d => .halted v ⟨d.regs, d.mem, L⟩
  | .faulted => .faulted

private theorem runRandResizable_ofCode {B : Basis} {n w L : ℕ} (c : Code B n) (out : Fin n)
    (adv : RAdv n) :
    ∀ t s, DemonicSafeWithin w L t ((RCode.ofCode c).program out)
      ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩ →
      runRandResizable w adv ((RCode.ofCode c).program out) t
          (.running ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) =
        liftRCfg L <$> runRand w (c.program out) t (.running s) := by
  have hprog : (RCode.ofCode c).program out = (c.program out).map instrToRInstr := by
    simp [RCode.program, Code.program, ofCode_assemble, instrToRInstr]
  intro t
  induction t generalizing adv with
  | zero =>
    intro s _
    simp [liftRCfg]
  | succ t ih =>
    intro s hsafe
    have hpc : ((RCode.ofCode c).program out)[s.pc]? = (c.program out)[s.pc]?.map instrToRInstr :=
        by
      rw [hprog, List.getElem?_map]
    rw [runRandResizable_succ, runRand_succ]
    cases hpi : (c.program out)[s.pc]? with
    | none =>
      exfalso
      refine (hsafe adv 1 (Nat.succ_le_succ (Nat.zero_le _)) .faulted ?_).ne_faulted rfl
      simp [evalRandDemonic, runRandResizable_succ, stepRandResizable, hpc, hpi]
    | some ins =>
      have hpi' : ((RCode.ofCode c).program out)[s.pc]? = some (instrToRInstr ins) := by
        simp [hpc, hpi]
      cases ins with
      | op o =>
        cases ho : evalResizable w o ⟨s.data.regs, s.data.mem, L⟩ with
        | none =>
          exfalso
          refine (hsafe adv 1 (Nat.succ_le_succ (Nat.zero_le _)) .faulted ?_).ne_faulted rfl
          simp [evalRandDemonic, runRandResizable_succ, stepRandResizable, instrToRInstr, hpi', ho]
        | some y =>
          obtain ⟨_, heval, hfr⟩ := evalResizable_eq_some ho
          rw [stepRandResizable_op (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' ho,
            stepRand_op (s := s) hpi heval, pure_bind, pure_bind]
          have hy_eq : (⟨y.regs, y.mem, L⟩ : RData n) = y := RData.ext rfl rfl hfr.symm
          rw [← hy_eq]
          exact ih (adv.shift 1) ⟨s.pc + 1, y.toData⟩ fun adv' k hk cfg hcfg =>
            hsafe (adv'.prepend (adv 0)) (k + 1) (Nat.succ_le_succ hk) cfg (by
              rw [evalRandDemonic, runRandResizable_succ, RAdv.prepend_zero,
                stepRandResizable_op (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' ho,
                pure_bind, RAdv.shift_one_prepend, ← hy_eq]
              exact hcfg)
      | jump dst | branch _ dst =>
        have ⟨pc', h1, h2⟩ : ∃ pc',
            stepRandResizable w (adv 0) ((RCode.ofCode c).program out)
              (.running ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) =
              pure (.running ⟨pc', ⟨s.data.regs, s.data.mem, L⟩⟩) ∧
            stepRand w (c.program out) (.running s) = pure (.running ⟨pc', s.data⟩) := by
          dsimp only [instrToRInstr] at hpi'
          first
            | exact ⟨_, stepRandResizable_jump (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi',
                stepRand_jump (s := s) hpi⟩
            | exact ⟨_, stepRandResizable_branch (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi',
                stepRand_branch (s := s) hpi⟩
        rw [h1, h2, pure_bind, pure_bind]
        refine ih (adv.shift 1) ⟨pc', s.data⟩ fun adv' k hk cfg hcfg =>
          hsafe (adv'.prepend (adv 0)) (k + 1) (Nat.succ_le_succ hk) cfg ?_
        rw [evalRandDemonic, runRandResizable_succ, RAdv.prepend_zero, h1, pure_bind,
          RAdv.shift_one_prepend]
        exact hcfg
      | halt i =>
        rw [stepRandResizable_halt (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi',
          stepRand_halt (s := s) hpi, pure_bind, pure_bind,
          runRandResizable_halted, runRand_halted, map_pure]
        rfl
      | rand d rsrc =>
        by_cases hfit : Fits w (s.data.regs rsrc)
        · rw [stepRandResizable_rand_of_fits (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' hfit,
            stepRand_rand_of_fits (s := s) hpi hfit, bind_assoc,
            bind_assoc, ← bind_pure_comp, bind_assoc]
          congr 1
          funext j
          simp only [pure_bind, RData.set, Data.set, bind_pure_comp]
          exact ih (adv.shift 1) ⟨s.pc + 1, s.data.set d j.val⟩ fun adv' k hk cfg hcfg =>
            hsafe (adv'.prepend (adv 0)) (k + 1) (Nat.succ_le_succ hk) cfg (by
              simp only [evalRandDemonic, runRandResizable_succ,
                stepRandResizable_rand_of_fits
                  (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' hfit,
                bind_assoc, pure_bind, ProbComp.eval_bind,
                PMF.mem_support_bind_iff]
              exact ⟨j, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ j, hcfg⟩)
        · exfalso
          refine (hsafe adv 1 (Nat.succ_le_succ (Nat.zero_le _)) .faulted ?_).ne_faulted rfl
          simp [evalRandDemonic, runRandResizable_succ, stepRandResizable, instrToRInstr, hpi',
            hfit]

private theorem evalRand_fiber_le_of_lifted {C a r base S w₁ w₂ : ℕ}
    {src : Data r} {tgt : Data (randBidirRegs r C a)} {out : Fin (randBidirRegs r C a)}
    {p : Program .exact (randBidirRegs r C a)} {pR : RProgram .exact (randBidirRegs r C a)}
    {adv0 : RAdv (randBidirRegs r C a)} {μ : PMF (RData (randBidirRegs r C a))}
    {μ_src : PMF (Data r)}
    (hsup : ∀ z ∈ μ.support, z.frontier = base + packedWords S w₁ w₂ ∧ z.toData.Bounded w₂ ∧
      (∀ addr < base, z.mem addr = tgt.mem addr) ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem
          (z.toData.comap (Fin.castAdd r)))
        (z.toData.comap (Fin.castAdd r)))
    (hmap : μ.map (fun z => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem
      (z.toData.comap (Fin.castAdd r))) = μ_src)
    (hhalted : ∀ z, μ z ≤ ⨆ t,
      evalRandDemonic w₂ adv0 pR t ⟨0, ⟨tgt.regs, tgt.mem, base + packedWords S w₁ w₂⟩⟩
        (.halted (z.regs out) z))
    (heval : ∀ t, evalRandDemonic w₂ adv0 pR t
        ⟨0, ⟨tgt.regs, tgt.mem, base + packedWords S w₁ w₂⟩⟩ =
      (evalRand w₂ p t ⟨0, tgt⟩).map (liftRCfg (base + packedWords S w₁ w₂)))
    (y : Data r) :
    μ_src y ≤ ⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y) := by
  classical
  set L := base + packedWords S w₁ w₂
  let tgtR : RData (randBidirRegs r C a) := ⟨tgt.regs, tgt.mem, L⟩
  set dec : RData (randBidirRegs r C a) → Data r := fun z =>
    decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (z.toData.comap (Fin.castAdd r))
  rw [← hmap, PMF.map_apply]
  have hpt (z : RData (randBidirRegs r C a)) : (if y = dec z then μ z else 0) ≤
      ⨆ t, if z ∈ μ.support ∧ y = dec z then
        evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩ (.halted (z.regs out) z) else 0 := by
    split_ifs with h1 h2
    · exact hhalted z
    · simp [(PMF.apply_eq_zero_iff _ _).mpr fun hm => h2 ⟨hm, h1⟩]
    · exact zero_le
    · exact zero_le
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_iSup_of_monotone fun z _ _ hab => by
    split_ifs
    · exact evalRandDemonic_halted_mono w₂ adv0 pR ⟨0, tgtR⟩ (z.regs out) z hab
    · exact le_rfl]
  refine iSup_le fun t => le_iSup_of_le t ?_
  have hset : (∑' z : RData (randBidirRegs r C a),
      if z ∈ μ.support ∧ y = dec z then evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩
        (.halted (z.regs out) z) else 0) ≤
      (evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩).toOuterMeasure
        (liftRCfg L '' bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y) := by
    rw [PMF.toOuterMeasure_apply]
    let emb (z : RData (randBidirRegs r C a)) : RCfg (randBidirRegs r C a) :=
      .halted (z.regs out) z
    refine (tsum_comp_le_tsum_of_injective (f := emb) (fun _ _ h => by injection h) _).trans'
      (tsum_le_tsum fun z => ?_)
    split_ifs with hz
    · obtain ⟨hzf, -, hzm, hzr⟩ := hsup z hz.1
      rw [Set.indicator_of_mem (show emb z ∈ liftRCfg L ''
        bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y from
        ⟨.halted (z.regs out) z.toData, ⟨z.regs out, z.toData, rfl, hz.2 ▸ hzr,
          hz.2 ▸ fun addr ha => by simp [dec, decodeMultiData, Nat.not_lt.mpr ha], hzm⟩, by
            rcases z with ⟨zr, zm, zf⟩
            dsimp only at hzf
            subst hzf
            rfl⟩)]
    · exact zero_le
  rw [heval t, PMF.toOuterMeasure_map_apply] at hset
  rw [heval t]
  refine hset.trans ((evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure.mono fun cfg ⟨cfg', hc', heq⟩ => ?_)
  have : cfg' = cfg := by
    rcases cfg with ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | _ <;>
      rcases cfg' with ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | _ <;> simp_all [liftRCfg]
  exact this ▸ hc'

/-- Flat-program expected-time, `expectedRandCalls` (bounded by `T_tgt` via
`expectedRandCalls_le_expectedTime`), strict packed-memory safety, almost-sure halting, and exact
zero-bias halting-distribution theorem for full `Code` (including `Code.loopUntil`), valid for every
`a : ℕ`. -/
theorem compileCodeRand_program {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let L := base + packedWords S w₁ w₂
    let p := (compileCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 2)
      + 1
    RandFaultFree w₂ p ⟨0, tgt⟩ ∧
    AlmostSurelyHalts w₂ p ⟨0, tgt⟩ ∧
    RDemonicFaultFree w₂ ((RCode.ofCode (compileCodeRand isExact C a c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    PeakFrontierLe w₂ L ((RCode.ofCode (compileCodeRand isExact C a c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    expectedTime w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    expectedRandCalls w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ y : Data r,
      (⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y)) =
        (Prod.fst <$> m).eval y := by
  set D := 3 * oversampleCap C a
  set L := base + packedWords S w₁ w₂
  let c' := compileCodeRand isExact C a c
  let p := c'.program out
  let pR := (RCode.ofCode c').program out
  let tgtR : RData (randBidirRegs r C a) := ⟨tgt.regs, tgt.mem, L⟩
  obtain ⟨μ, hμ, hsup, hmap⟩ := compileCodeRand_execRCodeDist hw₂ hC hfit htb hrel h
  have hprog := hμ.toExecRProgramDist out
  let adv0 : RAdv (randBidirRegs r C a) := fun _ _ _ => 0
  have hsafe (t : ℕ) : DemonicSafeWithin w₂ L t pR ⟨0, tgtR⟩ := fun adv k _ cfg hcfg => by
    cases cfg with
    | faulted => exact (PMF.mem_support_iff _ _).mp hcfg (hprog.faultFree adv k)
    | running u | halted _ u => exact hprog.peakFrontierLe adv k _ hcfg
  have heval (t : ℕ) : evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩ =
      (evalRand w₂ p t ⟨0, tgt⟩).map (liftRCfg L) := by
    simp only [evalRandDemonic, evalRand]
    rw [runRandResizable_ofCode c' out adv0 t ⟨0, tgt⟩ (hsafe t), ProbComp.eval_map]
  have hff : RandFaultFree w₂ p ⟨0, tgt⟩ := fun t hmem => by
    rw [← support_evalRand] at hmem
    have hf : liftRCfg L .faulted ∈ (evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩).support := by
      rw [heval t, PMF.support_map, Set.mem_image]
      exact ⟨.faulted, hmem, rfl⟩
    exact (PMF.mem_support_iff _ _).mp hf (hprog.faultFree adv0 t)
  have hexp : expectedTime w₂ p ⟨0, tgt⟩ ≤
      (if w₁ ≤ w₂ then singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          randBidirOverhead r C a
        else randMultiStepFactor C a (maxConstBits c) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          2) + 1 := by
    refine le_trans (le_of_eq ?_) ((le_iSup (fun adv => expectedStepsFromAdv w₂ adv pR
      (.running ⟨0, tgtR⟩)) adv0).trans hprog.expectedTime_le)
    refine tsum_congr fun t => ?_
    change (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure {cfg | ∃ u, cfg = .running u} =
      (evalRandDemonic w₂ adv0 pR t ⟨0, tgtR⟩).toOuterMeasure (RCfg.runningSet _)
    rw [heval t, PMF.toOuterMeasure_map_apply]
    congr 1
    ext cfg
    cases cfg <;> simp [liftRCfg, RCfg.runningSet]
  have hfib_le := evalRand_fiber_le_of_lifted hsup hmap (hprog.halted_le adv0) heval
  have hdisj : Pairwise fun y₁ y₂ => Disjoint
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y₁)
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y₂) := fun y₁ y₂ hne =>
    Set.disjoint_left.mpr <| by
      rintro cfg ⟨v₁, d₁, hc₁, hr₁, ht₁, _⟩ ⟨v₂, d₂, hc₂, hr₂, ht₂, _⟩
      subst hc₁
      injection hc₂ with _ hd
      subst hd
      exact hne ((decodeMulti_eq hr₁ ht₁).symm.trans (decodeMulti_eq hr₂ ht₂))
  obtain ⟨hash, heq_fib⟩ := Cslib.Probability.PMF.iSup_disjoint_fiber_eq (Prod.fst <$> m).eval
    (fun t => evalRand w₂ p t ⟨0, tgt⟩) (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem)
    (RandCfg.haltedSet _)
    (fun y => evalRand_toOuterMeasure_mono w₂ p _ fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
    (fun y _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) hdisj hfib_le
  exact ⟨hff, ⟨hff, hash⟩, hprog.faultFree, hprog.peakFrontierLe, hexp,
    (expectedRandCalls_le_expectedTime w₂ p ⟨0, tgt⟩).trans hexp, heq_fib⟩


end Cslib.WordRAM.WordSize
