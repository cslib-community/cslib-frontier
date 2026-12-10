/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Computability.WordRAM.Resizable.Rename
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat-program and adaptive-adversary resizable randomized word-size lifting

This original module builds on `CslibFrontier.Computability.WordRAM.WordSize.Randomized` to export
flat-program expected-time lifting for fixed-memory `Code` (via `RCode.ofCode` to support
`Code.loopUntil`) and the bidirectional randomized compiler
`Cslib.WordRAM.WordSize.compileRCodeRand`
for resizable `RCode` programs against adaptive adversaries.

* **Flat fixed-memory lifting (`compileCodeRand_program`):** extracts fault-freedom, almost-sure
  halting, constant packed frontier `base + packedWords S w₁ w₂`, width-uniform expected running
  time `T_tgt`, `expectedRandCalls ≤ T_tgt` (via `expectedRandCalls_le_expectedTime`), and exact
  zero-bias halting probabilities on each decoded `bidirHaltedFiber`, valid for every `a : ℕ`.
* **Resizable lifting (`compileRCodeRand_program`):** lifts full `ExecRCodeDist` derivations
  (including `of_demonicExec` with `.grow`, `.shrink`, and `.rand`, `.loopUntil`, and unbounded
  `.loop_geometric`) on flat `(compileRCodeRand isExact C a c).program out` against every adaptive
  adversary for every `a : ℕ`, matching the exact peak frontier `base + packedWords S_peak w₁ w₂`,
  exact live frontier `base + packedWords y.frontier w₁ w₂`, preserved prefix memory `< base`,
  width-uniform expected demonic step dilation, and exact limiting halting probability `μ y` on
  each decoded `rBidirHaltedFiber`. (On the growing path `w₁ ≤ w₂`, each source `RCode.rand` is
  forwarded to a single native `RCode.rand` inside this expected-time lift; no separate worst-case
  or `rand`-call bound is stated for `compileRCodeRand`. Raw target `ExecRCodeDist` cannot hold
  when `.grow` runs because dead scratch registers retain adversary-dependent residue from newly
  grown words.)

## Main definitions

* `Cslib.WordRAM.WordSize.rRandBidirRegs`: physical register count of `compileRCodeRand`.
* `Cslib.WordRAM.WordSize.rBidirHaltedFiber`: disjoint halted resizable target fibers decoding to a
  given logical `RData r`.
* `Cslib.WordRAM.WordSize.compileRCodeRand`: parameterized bidirectional randomized compiler for
  `RCode`.
* `Cslib.WordRAM.WordSize.compileRCodeRandExpected`: transparent `abbrev` front door fixing `a = 1`
  on opaque `compileRCodeRand`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_program`: flat-program expected-time, `expectedRandCalls`,
  packed-frontier safety, almost-sure halting, and halting-fiber theorem for full `Code`.
* `Cslib.WordRAM.WordSize.compileRCodeRand_program`: adaptive-adversary resizable lifting
  preserving exact live and peak packed frontiers.

## References

* [KuszmaulLiangZhou2026] William Kuszmaul, Jingxun Liang, and Renfei Zhou, *Succinct Dynamic
  Rank/Select: Bypassing the Tree-Structure Bottleneck*, SODA 2026 (`arXiv:2510.19175v1`,
  Section 5.1, PDF p. 16 / printed p. 15: memory accesses restricted to the active word prefix).
* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], Sections 2.1,
  2.3, and 2.4 (discrete expectation and geometric waiting times).
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-- Physical register count of `compileRCodeRand isExact C a`. -/
abbrev rRandBidirRegs (r C a : ℕ) : ℕ := rBidirRegs r (oversampleCap C a)

/-- Disjoint set of halted resizable target configurations decoding to logical state `y` under
`RMultiRel` (hence with live frontier `base + packedWords y.frontier w₁ w₂`) and preserving
`tgtMem` strictly below `base`. -/
@[expose] def rBidirHaltedFiber (r C a base w₁ w₂ : ℕ) (tgtMem : ℕ → ℕ) (y : RData r) :
    Set (RCfg (rRandBidirRegs r C a)) :=
  {cfg | ∃ v d, cfg = .halted v d ∧
    RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
      (d.comap (rBidirMultiMap r (oversampleCap C a))) ∧
    ∀ addr < base, d.mem addr = tgtMem addr}

private def rSingleRandCode (r : ℕ) (d s : Fin r) : RCode .exact (rSingleRegs r) :=
  .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s))

/-- Runtime-dispatched bidirectional randomized compiler for resizable structured programs
`RCode (wordBasis isExact) r` with width ratio bound `C` and oversampling exponent `a`. -/
def compileRCodeRand (isExact : Bool) (C a : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C a) :=
  compileRCodeWithRand isExact (oversampleCap C a) (rSingleRandCode r)
    (fun d s => (RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)) c

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `RCode` (`a = 1`). -/
abbrev compileRCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rRandBidirRegs r C 1) :=
  compileRCodeRand isExact C 1 c

/-! ## Flat-program lifting for fixed-memory `Code` -/

private theorem rMultiRel_unique {r d base w₁ w₂ : ℕ} {y₁ y₂ : RData r}
    {t : RData (rMultiRegs r d)}
    (h₁ : RMultiRel r d base w₁ w₂ y₁ t) (h₂ : RMultiRel r d base w₁ w₂ y₂ t) : y₁ = y₂ := by
  have hfr : y₁.frontier = y₂.frontier := h₁.size_eq.symm.trans h₂.size_eq
  ext i
  · exact (h₁.data_rel.reg_eq i).symm.trans (h₂.data_rel.reg_eq i)
  · by_cases hi : i < y₁.frontier
    · exact (h₁.data_rel.packed.read_eq i hi).symm.trans (h₂.data_rel.packed.read_eq i (hfr ▸ hi))
    · exact (h₁.src_bounded.2.2 i (Nat.not_lt.mp hi)).trans
        (h₂.src_bounded.2.2 i (hfr ▸ Nat.not_lt.mp hi)).symm
  · exact hfr

private theorem iSup_disjoint_fiber_eq {α β : Type*} (μ : PMF α) (ν : ℕ → PMF β)
    (fib : α → Set β) (all : Set β)
    (hmono : ∀ a, Monotone fun t => (ν t).toOuterMeasure (fib a))
    (hsub : ∀ a, fib a ⊆ all) (hdisj : Pairwise fun a₁ a₂ => Disjoint (fib a₁) (fib a₂))
    (hle : ∀ a, μ a ≤ ⨆ t, (ν t).toOuterMeasure (fib a)) :
    (⨆ t, (ν t).toOuterMeasure all) = 1 ∧
      ∀ a, (⨆ t, (ν t).toOuterMeasure (fib a)) = μ a := by
  have hsum_t (t : ℕ) :
      (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure all := by
    have hunion : (⋃ a, fib a) ⊆ all := Set.iUnion_subset hsub
    refine le_trans ?_ ((ν t).toOuterMeasure.mono hunion)
    have hmem_ind : ∀ s : Set β, (ν t).toOuterMeasure s = ∑' b, s.indicator (ν t) b := fun s =>
      PMF.toOuterMeasure_apply (ν t) s
    change (∑' a, (ν t).toOuterMeasure (fib a)) ≤ (ν t).toOuterMeasure (⋃ a, fib a)
    simp_rw [hmem_ind]
    rw [tsum_comm]
    refine tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ ⋃ a, fib a
    · obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp hb
      rw [Set.indicator_of_mem hb, tsum_eq_single a₀]
      · rw [Set.indicator_of_mem ha₀]
      · intro a hne
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) ha₀) _
    · rw [Set.indicator_of_notMem hb]
      exact le_of_eq (tsum_eq_zero_iff.mpr fun a =>
        Set.indicator_of_notMem (fun ha => hb (Set.mem_iUnion.mpr ⟨a, ha⟩)) _)
  have hsum_le : (∑' a, ⨆ t, (ν t).toOuterMeasure (fib a)) ≤ ⨆ t, (ν t).toOuterMeasure all := by
    rw [ENNReal.tsum_iSup_of_monotone hmono]
    exact iSup_le fun t => (hsum_t t).trans (le_iSup (fun k => (ν k).toOuterMeasure all) t)
  have hall_eq : (⨆ t, (ν t).toOuterMeasure all) = 1 :=
    le_antisymm (iSup_le fun t => Cslib.Probability.PMF.toOuterMeasure_le_one (ν t) all)
      ((μ.tsum_coe ▸ tsum_le_tsum hle).trans hsum_le)
  have hzero : (∑' a, ((⨆ t, (ν t).toOuterMeasure (fib a)) - μ a)) = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp ?_)
    rw [← μ.tsum_coe, ← tsum_add, μ.tsum_coe, add_zero,
      tsum_congr fun a => add_tsub_cancel_of_le (hle a)]
    exact hsum_le.trans_eq hall_eq
  exact ⟨hall_eq, fun a => le_antisymm (tsub_eq_zero_iff_le.mp (tsum_eq_zero_iff.mp hzero a))
      (hle a)⟩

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
  | zero => intro s _; simp [liftRCfg]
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
          have hfr : y.frontier = L ∧ o.eval w s.data = some y.toData := by
            cases o with
            | const _ _ | copy _ _ | load _ _ | store _ _ =>
              simp only [evalResizable, Op.eval, RData.put, Data.put] at ho ⊢
              try split_ifs at ho
              cases ho
              exact ⟨rfl, by simp [RData.toData, RData.set, Data.set, Data.write, *]⟩
            | alu g d args =>
              simp only [evalResizable, Op.eval, RData.put, Data.put, Option.bind_eq_bind] at ho ⊢
              cases hi : B.interp w g (s.data.regs ∘ args) with
              | none => simp [hi] at ho
              | some v =>
                simp only [hi, Option.bind_some] at ho ⊢
                split_ifs at ho
                cases ho
                exact ⟨rfl, by simp [RData.toData, RData.set, Data.set, *]⟩
          rw [stepRandResizable_op (s := ⟨s.pc, ⟨s.data.regs, s.data.mem, L⟩⟩) hpi' ho,
            stepRand_op (s := s) hpi hfr.2, pure_bind, pure_bind]
          have hy_eq : (⟨y.regs, y.mem, L⟩ : RData n) = y := RData.ext rfl rfl hfr.1.symm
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
  obtain ⟨hash, heq_fib⟩ := iSup_disjoint_fiber_eq (Prod.fst <$> m).eval
    (fun t => evalRand w₂ p t ⟨0, tgt⟩) (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem)
    (RandCfg.haltedSet _)
    (fun y => evalRand_toOuterMeasure_mono w₂ p _ fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
    (fun y _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) hdisj hfib_le
  exact ⟨hff, ⟨hff, hash⟩, hprog.faultFree, hprog.peakFrontierLe, hexp,
    (expectedRandCalls_le_expectedTime w₂ p ⟨0, tgt⟩).trans hexp, heq_fib⟩

/-! ## Section 6: Adaptive-adversary resizable lifting (`compileRCodeRand`) -/

private noncomputable def haltedReachSet {B : Basis} {n : ℕ} (w : ℕ) (p : RProgram B n)
    (E : Set (RCfg n)) (pc : ℕ) (y : RData n) : ℝ≥0∞ :=
  ⨅ adv : RAdv n, ⨆ t : ℕ, (evalRandDemonic w adv p t ⟨pc, y⟩).toOuterMeasure E

private theorem evalRandDemonic_toOuterMeasure_mono {B : Basis} {n : ℕ} (w : ℕ) (adv : RAdv n)
    (p : RProgram B n) (s : RState n) {E : Set (RCfg n)} (hE : E ⊆ RCfg.haltedSet n) :
    Monotone fun t => (evalRandDemonic w adv p t s).toOuterMeasure E := by
  intro a b hab
  simp_rw [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE hc
    simpa [Set.indicator_of_mem hc] using evalRandDemonic_halted_mono w adv p s v d hab
  · simp [Set.indicator_of_notMem hc]

private theorem haltedReachSet_le_of_pure {B : Basis} {n w : ℕ} {p : RProgram B n}
    {E : Set (RCfg n)} {s : RState n} {s' : (RState n → ℕ → ℕ) → RState n}
    (hstep : ∀ f, stepRandResizable w f p (.running s) = pure (.running (s' f))) :
    (⨅ f, haltedReachSet w p E (s' f).pc (s' f).data) ≤ haltedReachSet w p E s.pc s.data :=
  le_iInf fun adv => (iInf_le _ (adv 0)).trans ((iInf_le _ (adv.shift 1)).trans
    (iSup_le fun t => le_iSup_of_le (t + 1) (by
      simp [evalRandDemonic, runRandResizable_succ, hstep (adv 0)])))

private theorem haltedReachSet_le_of_const {B : Basis} {n w : ℕ} {p : RProgram B n}
    {E : Set (RCfg n)} {s s₁ : RState n}
    (hstep : ∀ f, stepRandResizable w f p (.running s) = pure (.running s₁)) :
    haltedReachSet w p E s₁.pc s₁.data ≤ haltedReachSet w p E s.pc s.data :=
  (le_iInf fun _ => le_rfl).trans (haltedReachSet_le_of_pure hstep)

private theorem haltedReachSet_le_of_rand {B : Basis} {n w pc : ℕ} {p : RProgram B n}
    {E : Set (RCfg n)} (hE : E ⊆ RCfg.haltedSet n) {x : RData n} {dst src : Fin n}
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src)) :
    (∑' k : Fin (x.regs src + 1), (ProbComp.unifFin (x.regs src)).eval k *
        haltedReachSet w p E (pc + 1) (x.set dst k.val)) ≤
      haltedReachSet w p E pc x := by
  refine le_iInf fun adv => ?_
  calc _ ≤ ∑' k, (ProbComp.unifFin (x.regs src)).eval k *
        ⨆ t, (evalRandDemonic w (adv.shift 1) p t ⟨pc + 1, x.set dst k.val⟩).toOuterMeasure E :=
        tsum_le_tsum fun k => mul_le_mul_right (iInf_le _ (adv.shift 1)) _
    _ = ⨆ t, ∑' k, (ProbComp.unifFin (x.regs src)).eval k *
        (evalRandDemonic w (adv.shift 1) p t ⟨pc + 1, x.set dst k.val⟩).toOuterMeasure E := by
        simp_rw [ENNReal.mul_iSup]
        exact ENNReal.tsum_iSup_of_monotone fun k _ _ hab =>
          mul_le_mul_right (evalRandDemonic_toOuterMeasure_mono w _ _ _ hE hab) _
    _ = ⨆ t, (evalRandDemonic w adv p (t + 1) ⟨pc, x⟩).toOuterMeasure E :=
        iSup_congr fun t => by
          simp [evalRandDemonic, runRandResizable_succ,
            stepRandResizable_rand_of_fits (s := ⟨pc, x⟩) hp hfit,
            ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
    _ ≤ _ := iSup_le fun t => le_iSup (fun k =>
      (evalRandDemonic w adv p k ⟨pc, x⟩).toOuterMeasure E)
        (t + 1)

private theorem rDemonicExec_le_haltedReachSet {B : Basis} {n w L_peak k pc : ℕ} {c : RCode B n}
    {x : RData n} {P : RData n → Prop} (h : RDemonicExec w L_peak c x k P) {p : RProgram B n}
    (hp : p.Contains pc (c.assemble pc)) {E : Set (RCfg n)} (hE : E ⊆ RCfg.haltedSet n) :
    (⨅ (y : RData n) (_ : P y), haltedReachSet w p E (pc + c.size) y) ≤
      haltedReachSet w p E pc x := by
  induction h generalizing pc with
  | skip _ hx => exact iInf₂_le _ hx
  | @op o x₀ y₀ _ _ he hp_y =>
    exact (iInf₂_le _ hp_y).trans
      (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + 1, y₀⟩) fun _ =>
        stepRandResizable_op (s := ⟨pc, x₀⟩) hp.head he)
  | @grow d x₀ P _ hfit hp_y =>
    let nextS := fun (f : RState n → ℕ → ℕ) =>
      RState.mk (pc + 1) ⟨Function.update x₀.regs d x₀.frontier,
        advGrowMem w (f ⟨pc, x₀⟩) x₀.frontier 1 x₀.mem, x₀.frontier + 1⟩
    have hst : ∀ f, stepRandResizable w f p (.running ⟨pc, x₀⟩) = pure (.running (nextS f)) :=
      fun f => stepRandResizable_grow_of_fits (w := w) (advStep := f) (s := ⟨pc, x₀⟩) hp.head hfit
    exact le_trans (le_iInf fun f => iInf₂_le (α := ℝ≥0∞) (nextS f).data
        (hp_y _ (demonicGrow_advGrowMem w (f ⟨pc, x₀⟩) _ _ _)))
      (haltedReachSet_le_of_pure (s := ⟨pc, x₀⟩) (s' := nextS) hst)
  | @shrink x₀ P _ hk hp_y =>
    let nextS : RState n := ⟨pc + 1, ⟨x₀.regs, clear x₀.mem (x₀.frontier - 1) 1, x₀.frontier - 1⟩⟩
    exact le_trans (iInf₂_le _ hp_y) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := nextS)
      fun _ => stepRandResizable_shrink_of_pos (s := ⟨pc, x₀⟩) hp.head hk)
  | rand _ hfit hp_y =>
    exact ((ProbComp.expect_const (ProbComp.unifFin _) _).symm.trans_le
      (tsum_le_tsum fun j => mul_le_mul_right (iInf₂_le _ (hp_y j.val j.is_le)) _)).trans
      (haltedReachSet_le_of_rand hE hp.head hfit)
  | seq _ _ ih₁ ih₂ =>
    exact (le_iInf₂ fun y hy => by
      simpa [RCode.size, Nat.add_assoc] using ih₂ y hy hp.seq_right).trans (ih₁ hp.append_left)
  | @branch_pos cond pos neg x₀ _ _ hc _ ih =>
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    rw [RCode.size, hpc]
    exact le_trans (ih hp.branch_pos)
      (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + neg.size + 2, x₀⟩) fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, x₀⟩) hp.branch_head hc)
  | @branch_neg cond pos neg x₀ _ _ hc _ ih =>
    have hsz : pc + (RCode.branch cond pos neg).size = pc + neg.size + pos.size + 2 := by
      rw [RCode.size]; omega
    refine (le_iInf₂ fun y hy => le_trans (iInf₂_le y hy) (by
      rw [hsz]
      exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, y⟩)
        (s₁ := ⟨pc + neg.size + pos.size + 2, y⟩) fun _ =>
          stepRandResizable_jump (s := ⟨pc + 1 + neg.size, y⟩) hp.branch_jump)).trans
      (le_trans (ih hp.branch_neg) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + 1, x₀⟩)
        fun _ => stepRandResizable_branch_neg (s := ⟨pc, x₀⟩) hp.branch_head hc))
  | @loop_exit cond body x₀ P₀ _ hc hp_y =>
    have hsz : pc + (RCode.loop cond body).size = pc + body.size + 3 := by rw [RCode.size]; omega
    exact le_trans (iInf₂_le _ hp_y) (le_trans (by
      rw [hsz]
      exact haltedReachSet_le_of_const (s := ⟨pc + 1, x₀⟩) (s₁ := ⟨pc + body.size + 3, x₀⟩)
        fun _ => stepRandResizable_jump (s := ⟨pc + 1, x₀⟩) hp.loop_exit)
      (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨pc + 1, x₀⟩) fun _ =>
        stepRandResizable_branch_neg (s := ⟨pc, x₀⟩) hp.head hc))
  | @loopUntil_exit cond body x₀ P₀ _ hc hp_y =>
    exact le_trans (iInf₂_le _ hp_y) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩)
      (s₁ := ⟨pc + body.size + 2, x₀⟩) fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, x₀⟩) hp.head hc)
  | @loop_iter cond body x₀ T₁ T₂ Q₀ P₀ hc _ _ ihb ihl
  | @loopUntil_iter cond body x₀ T₁ T₂ Q₀ P₀ hc _ _ ihb ihl =>
    obtain ⟨j, hstep, hbody, hback⟩ := hp.loop_iteration (w := w) (by constructor; exact hc)
    exact (le_iInf₂ fun y hy => le_trans (ihl y hy hp)
      (haltedReachSet_le_of_const (s := ⟨j + body.size, y⟩) (s₁ := ⟨pc, y⟩) fun _ =>
        stepRandResizable_jump (s := ⟨j + body.size, y⟩) hback)).trans
      (le_trans (ihb hbody) (haltedReachSet_le_of_const (s := ⟨pc, x₀⟩) (s₁ := ⟨j, x₀⟩) hstep))
  | mono _ _ hPQ ih =>
    exact (le_iInf₂ fun y hy => iInf₂_le y (hPQ y hy)).trans (ih hp)

private def RSim {r n : ℕ} (w₂ L' : ℕ) (Rel : RData r → RData n → Prop) (c' : RCode .exact n)
    (x : RData n) (μ : PMF (RData r)) (T' : ℝ≥0∞) : Prop :=
  ∀ {p : RProgram .exact n} {pc : ℕ}, p.Contains pc (c'.assemble pc) →
    (∀ T_hor, (∀ y ∈ μ.support, ∀ u, Rel y u → DemonicSafeWithin w₂ L' T_hor p ⟨pc + c'.size, u⟩) →
      DemonicSafeWithin w₂ L' T_hor p ⟨pc, x⟩) ∧
    (∀ N, supExpectedStepsWithin w₂ p N (.running ⟨pc, x⟩) ≤
      T' + ∑' y, μ y * ⨆ (u : RData n) (_ : Rel y u),
        supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩)) ∧
    (∀ E : Set (RCfg n), E ⊆ RCfg.haltedSet n →
      (∑' y, μ y * ⨅ (u : RData n) (_ : Rel y u), haltedReachSet w₂ p E (pc + c'.size) u) ≤
        haltedReachSet w₂ p E pc x)

private def RSimPred {r n : ℕ} (w₂ L' : ℕ) (Rel : RData r → RData n → Prop) (c' : RCode .exact n)
    (x : RData n) (P : RData r → Prop) (T' : ℝ≥0∞) : Prop :=
  ∀ {p : RProgram .exact n} {pc : ℕ}, p.Contains pc (c'.assemble pc) →
    (∀ T_hor, (∀ y, P y → ∀ u, Rel y u → DemonicSafeWithin w₂ L' T_hor p ⟨pc + c'.size, u⟩) →
      DemonicSafeWithin w₂ L' T_hor p ⟨pc, x⟩) ∧
    (∀ N, supExpectedStepsWithin w₂ p N (.running ⟨pc, x⟩) ≤
      T' + ⨆ (y : RData r) (_ : P y) (u : RData n) (_ : Rel y u),
        supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩)) ∧
    (∀ E : Set (RCfg n), E ⊆ RCfg.haltedSet n →
      (⨅ (y : RData r) (_ : P y) (u : RData n) (_ : Rel y u),
          haltedReachSet w₂ p E (pc + c'.size) u) ≤
        haltedReachSet w₂ p E pc x)

private theorem rSim_mono {r n w₂ L' : ℕ} {Rel₁ Rel₂ : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {T₁ T₂ : ℝ≥0∞}
    (h : RSim w₂ L' Rel₁ c' x μ T₁) (hT : T₁ ≤ T₂)
      (hR : ∀ y ∈ μ.support, ∀ u, Rel₁ y u → Rel₂ y u) :
    RSim w₂ L' Rel₂ c' x μ T₂ := fun hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  refine ⟨fun T_hor hc => hs T_hor fun y hy u hu => hc y hy u (hR y hy u hu),
    fun N => (he N).trans (add_le_add hT (Cslib.Probability.PMF.tsum_mul_mono_support μ fun y hy =>
      iSup₂_le fun u hu => le_iSup₂_of_le u (hR y hy u hu) le_rfl)),
    fun E hE => (Cslib.Probability.PMF.tsum_mul_mono_support μ fun y hy =>
      le_iInf₂ fun u hu => iInf₂_le u (hR y hy u hu)).trans (hh E hE)⟩

private theorem rSim_of_demonic {r n w₂ L' k : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {y : RData r}
    (h : RDemonicExec w₂ L' c' x k fun u => Rel y u) :
    RSim w₂ L' Rel c' x (PMF.pure y) k := fun hp =>
  ⟨fun T_hor hc => h.demonicSafeWithin_assemble hp (hc y (by simp)),
   fun N => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using
     h.supExpectedStepsWithin_assemble hp,
   fun E hE => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using
     rDemonicExec_le_haltedReachSet h hp hE⟩

private theorem rSimPred_of_demonic {r n w₂ L' k : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {P : RData r → Prop}
    (h : RDemonicExec w₂ L' c' x k fun u => ∃ y, P y ∧ Rel y u) :
    RSimPred w₂ L' Rel c' x P k := fun hp =>
  ⟨fun _ hc => h.demonicSafeWithin_assemble hp fun u ⟨y, hy, hru⟩ => hc y hy u hru,
   fun _ => (h.supExpectedStepsWithin_assemble hp).trans (add_le_add le_rfl
     (iSup₂_le fun u ⟨y, hy, hru⟩ => le_iSup₂_of_le y hy (le_iSup₂_of_le u hru le_rfl))),
   fun _ hE => (le_iInf₂ fun u ⟨y, hy, hru⟩ => iInf₂_le_of_le y hy (iInf₂_le u hru)).trans
     (rDemonicExec_le_haltedReachSet h hp hE)⟩

private theorem rSimPred_to_rSim_pure {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {y : RData r} {T' : ℝ≥0∞}
    (h : RSimPred w₂ L' Rel c' x (· = y) T') : RSim w₂ L' Rel c' x (PMF.pure y) T' :=
      fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  exact ⟨fun T_hor hc => hs T_hor fun z hz => by subst hz; exact hc z (by simp),
    fun N => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using he N,
    fun E hE => by simpa [Cslib.Probability.PMF.tsum_pure_mul] using hh E hE⟩

private theorem rSim_to_rSimPred {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {c' : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {P : RData r → Prop} {T' : ℝ≥0∞}
    (h : RSim w₂ L' Rel c' x μ T') (hP : ∀ y ∈ μ.support, P y) :
    RSimPred w₂ L' Rel c' x P T' := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp
  refine ⟨fun T_hor hc => hs T_hor fun y hy => hc y (hP y hy),
    fun N => (he N).trans (add_le_add le_rfl <|
      (Cslib.Probability.PMF.tsum_mul_mono_support μ
        (g := fun _ => ⨆ y, ⨆ (_ : P y), ⨆ u, ⨆ (_ : Rel y u),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + c'.size, u⟩))
        fun y hy => le_iSup₂_of_le y (hP y hy) le_rfl).trans_eq
        (by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])),
    fun E hE =>
      have hconst : (⨅ y, ⨅ (_ : P y), ⨅ u, ⨅ (_ : Rel y u),
          haltedReachSet w₂ p E (pc + c'.size) u) =
        ∑' (_ : RData r), μ _ * (⨅ y, ⨅ (_ : P y), ⨅ u, ⨅ (_ : Rel y u),
          haltedReachSet w₂ p E (pc + c'.size) u) := by
        rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      hconst.le.trans <| (Cslib.Probability.PMF.tsum_mul_mono_support μ
        fun y hy => iInf₂_le_of_le y (hP y hy) le_rfl).trans (hh E hE)⟩

private theorem rSim_seq {r n w₂ L' : ℕ} {Rel₁ Rel₂ : RData r → RData n → Prop}
    {c₁ c₂ : RCode .exact n} {x : RData n} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
    {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (h₁ : RSim w₂ L' Rel₁ c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → RSim w₂ L' Rel₂ c₂ u (μ₂ y) (T₂ y)) :
    RSim w₂ L' Rel₂ (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) := fun {p pc} hp => by
  obtain ⟨hs₁, he₁, hh₁⟩ := h₁ hp.append_left
  refine ⟨fun T_hor hc => hs₁ T_hor fun y hy u hu =>
      (h₂ y hy u hu hp.seq_right).1 T_hor fun z hz v hv => by
      simpa [RCode.size, Nat.add_assoc] using
        hc z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩) v hv,
    fun N => (he₁ N).trans <| (add_le_add le_rfl <|
      (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => iSup₂_le fun u hu =>
        (h₂ y hy u hu hp.seq_right).2.1 N).trans_eq <| by
          simp_rw [mul_add, tsum_add, RCode.size, Nat.add_assoc,
            ← Cslib.Probability.PMF.tsum_bind_mul]).trans_eq
      (add_assoc _ _ _).symm,
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => le_iInf₂ fun u hu => by
        simpa [RCode.size, Nat.add_assoc] using (h₂ y hy u hu hp.seq_right).2.2 E hE).trans
        (hh₁ E hE)⟩

private theorem rSim_branch_pos {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {cond : Cond n} {pos neg : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {T' : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hc : cond.Holds x.toData) (h : RSim w₂ L' Rel pos x μ T') :
    RSim w₂ L' Rel (.branch cond pos neg) x μ (T' + 1) := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp.branch_pos
  have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
  have hst := fun advStep =>
    stepRandResizable_branch_pos (w := w₂) (advStep := advStep) (s := ⟨pc, x⟩) hp.branch_head hc
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
      hs _ fun y hy u hu => by rw [← hpc, ← RCode.size]; exact (hct y hy u hu).anti (by omega),
    fun N => by
      rw [RCode.size, hpc]
      exact ((supExpectedStepsWithin_le_of_const hst).trans (add_le_add le_rfl (he N))).trans_eq
        (by ac_rfl),
    fun E hE => by
      rw [RCode.size, hpc]
      exact le_trans (hh E hE)
        (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨pc + neg.size + 2, x⟩) hst)⟩

private theorem rBranchNeg_setup {n w₂ pc : ℕ} {p : RProgram .exact n}
    {cond : Cond n} {pos neg : RCode .exact n} {u : RData n}
    (hp : p.Contains pc ((RCode.branch cond pos neg).assemble pc)) (hc : ¬cond.Holds u.toData) :
    (∀ advStep, stepRandResizable w₂ advStep p (.running ⟨pc, u⟩) = pure (.running ⟨pc + 1, u⟩)) ∧
    (∀ v advStep, stepRandResizable w₂ advStep p (.running ⟨pc + 1 + neg.size, v⟩) =
      pure (.running ⟨pc + neg.size + pos.size + 2, v⟩)) ∧
    pc + (RCode.branch cond pos neg).size = pc + neg.size + pos.size + 2 :=
  ⟨fun _ => stepRandResizable_branch_neg (s := ⟨pc, u⟩) hp.branch_head hc,
   fun v _ => stepRandResizable_jump (s := ⟨pc + 1 + neg.size, v⟩) hp.branch_jump,
   by rw [RCode.size]; omega⟩

private theorem rBranchNeg_safe {α : Type*} {n w₂ L' pc T_hor : ℕ} {p : RProgram .exact n}
    {cond : Cond n} {pos neg : RCode .exact n} {u : RData n}
    {P : α → Prop} {Q : α → RData n → Prop}
    (hp : p.Contains pc ((RCode.branch cond pos neg).assemble pc))
    (hfr : u.frontier ≤ L') (hc : ¬cond.Holds u.toData)
    (hs : ∀ T', (∀ y, P y → ∀ v, Q y v → DemonicSafeWithin w₂ L' T' p ⟨pc + 1 + neg.size, v⟩) →
      DemonicSafeWithin w₂ L' T' p ⟨pc + 1, u⟩)
    (hct : ∀ y, P y → ∀ v, Q y v →
      DemonicSafeWithin w₂ L' T_hor p ⟨pc + (RCode.branch cond pos neg).size, v⟩) :
    DemonicSafeWithin w₂ L' T_hor p ⟨pc, u⟩ := by
  obtain ⟨hst, hjp, hsz⟩ := rBranchNeg_setup hp hc
  exact demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
    hs _ fun y hy v hv => demonicSafeWithin_of_pure (hct y hy v hv).frontier_le (hjp v)
      fun _ _ _ => by rw [← hsz]; exact (hct y hy v hv).anti (by omega)

private theorem rSim_branch_neg {r n w₂ L' : ℕ} {Rel : RData r → RData n → Prop}
    {cond : Cond n} {pos neg : RCode .exact n} {x : RData n} {μ : PMF (RData r)} {T' : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hc : ¬cond.Holds x.toData) (h : RSim w₂ L' Rel neg x μ T') :
    RSim w₂ L' Rel (.branch cond pos neg) x μ (T' + 2) := fun {p pc} hp => by
  obtain ⟨hs, he, hh⟩ := h hp.branch_neg
  obtain ⟨hst, hjp_step, hsz⟩ := rBranchNeg_setup hp hc
  refine ⟨fun T_hor hct => rBranchNeg_safe hp hfr hc hs hct,
    fun N => by
      have hjp : (∑' y, μ y * ⨆ u, ⨆ (_ : Rel y u), supExpectedStepsWithin w₂ p N
          (.running ⟨pc + 1 + neg.size, u⟩)) ≤ 1 + ∑' y, μ y * ⨆ u, ⨆ (_ : Rel y u),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.branch cond pos neg).size, u⟩) :=
        (tsum_le_tsum fun y => mul_le_mul_right (iSup₂_le fun u hu =>
          (supExpectedStepsWithin_le_of_const (hjp_step u)).trans
            (add_le_add le_rfl (by
              rw [← hsz]
              exact le_iSup₂_of_le (α := ℝ≥0∞) u hu le_rfl))) _).trans_eq
          (by simp_rw [mul_add, tsum_add, mul_one, μ.tsum_coe])
      exact ((supExpectedStepsWithin_le_of_const hst).trans (add_le_add le_rfl ((he N).trans
        (add_le_add le_rfl hjp)))).trans_eq (by rw [← one_add_one_eq_two]; ac_rfl),
    fun E hE => (tsum_le_tsum fun y => mul_le_mul_right (le_iInf₂ fun u hu =>
      le_trans (iInf₂_le u hu) (by
        rw [hsz]
        exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, u⟩)
          (s₁ := ⟨pc + neg.size + pos.size + 2, u⟩) (hjp_step u))) _).trans
      (le_trans (hh E hE) (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨pc + 1, x⟩) hst))⟩

private theorem rSim_loop_enter {r n w₂ L' : ℕ} {Rel₁ Rel₂ : RData r → RData n → Prop}
    {loop body : RCode .exact n} {x : RData n} {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)}
    {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞} (hfr : x.frontier ≤ L') (hent : loop.Enters x body)
    (hfr₁ : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → u.frontier ≤ L')
    (hb : RSim w₂ L' Rel₁ body x μ₁ T₁)
    (hl : ∀ y ∈ μ₁.support, ∀ u, Rel₁ y u → RSim w₂ L' Rel₂ loop u (μ₂ y) (T₂ y)) :
    RSim w₂ L' Rel₂ loop x (μ₁.bind μ₂) (T₁ + 2 + ∑' y, μ₁ y * T₂ y) := fun {p pc} hp => by
  obtain ⟨k, hstep, hbody, hback⟩ := hp.loop_iteration (w := w₂) hent
  obtain ⟨hsb, heb, hhb⟩ := hb hbody
  have hbk := fun u advStep =>
    stepRandResizable_jump (w := w₂) (advStep := advStep) (s := ⟨k + body.size, u⟩) hback
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hstep fun _ _ _ =>
      hsb _ fun y hy u hu => demonicSafeWithin_of_pure (hfr₁ y hy u hu)
        (hbk u) fun _ _ _ =>
          (hl y hy u hu hp).1 _ fun z hz v hv =>
            (hct z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩) v hv).anti (by omega),
    fun N => by
      have htail : (∑' y, μ₁ y * ⨆ u, ⨆ (_ : Rel₁ y u), supExpectedStepsWithin w₂ p N
          (.running ⟨k + body.size, u⟩)) ≤ 1 + (∑' y, μ₁ y * T₂ y) +
          ∑' y, (μ₁.bind μ₂) y * ⨆ u, ⨆ (_ : Rel₂ y u),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + loop.size, u⟩) :=
        (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => iSup₂_le fun u hu =>
          (supExpectedStepsWithin_le_of_const (hbk u)).trans
            (add_le_add le_rfl ((hl y hy u hu hp).2.1 N))).trans_eq (by
              simp_rw [mul_add, tsum_add, mul_one, μ₁.tsum_coe,
                ← Cslib.Probability.PMF.tsum_bind_mul, add_assoc])
      exact ((supExpectedStepsWithin_le_of_const hstep).trans (add_le_add le_rfl
        ((heb N).trans (add_le_add le_rfl htail)))).trans_eq (by rw [← one_add_one_eq_two]; ac_rfl),
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_bind_mul]
      exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy => le_iInf₂ fun u hu =>
        le_trans ((hl y hy u hu hp).2.2 E hE)
          (haltedReachSet_le_of_const (s := ⟨k + body.size, u⟩) (s₁ := ⟨pc, u⟩) (hbk u))).trans
        (le_trans (hhb E hE) (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨k, x⟩) hstep))⟩

private theorem rSim_loop_geometric_expect {r n w₂ L' pc : ℕ} {p : RProgram .exact n}
    {Rel RelS : RData r → RData n → Prop} {cond : Cond r} {cond' : Cond n} {body' : RCode .exact n}
    {I Q : RData r → Prop} {μ_body : RData r → PMF (RData r)} {B_tgt p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ u.frontier ≤ L' ∧
      (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hbody : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      RSim w₂ L' RelS body' u (μ_body z) B_tgt)
    (hp : p.Contains pc ((RCode.loop cond' body').assemble pc)) (N : ℕ) :
    ∀ k ≤ N, ∀ z u, RLoopStateInv cond I Q z → RelS z u →
      supExpectedStepsWithin w₂ p k (.running ⟨pc, u⟩) ≤
        (if cond.Holds z.toData then (B_tgt + 2) / p_exit else 0) + 2 +
          ∑' y, loopExitRPMF cond μ_body z y * ⨆ (v : RData n) (_ : Rel y v),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.loop cond' body').size, v⟩) := by
  have hsucc_const {m : ℕ} {s t : RState n}
      (hs : ∀ f, stepRandResizable w₂ f p (.running s) = pure (.running t)) :
      supExpectedStepsWithin w₂ p (m + 1) (.running s) ≤
        1 + supExpectedStepsWithin w₂ p m (.running t) :=
    iSup_le fun adv => by
      rw [expectedStepsWithinAdv_running_succ, hs, ProbComp.expect_pure]
      exact add_le_add le_rfl (le_iSup (fun a => expectedStepsWithinAdv w₂ a p m (.running t))
        (adv.shift 1))
  set M := (B_tgt + 2) / p_exit
  set K := fun y => ⨆ (v : RData n) (_ : Rel y v),
    supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.loop cond' body').size, v⟩)
  intro k
  induction k with
  | zero => simp
  | succ k ihk =>
    intro hk z u hzi hzu
    obtain ⟨hrel, _, hiff⟩ := hsub z u hzu
    rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
    · simp only [hc, ↓reduceIte]
      have h1 := hsucc_const (m := k) (s := ⟨pc, u⟩) fun _ =>
        stepRandResizable_branch_pos (s := ⟨pc, u⟩) hp.head (hiff.mpr hc)
      have hb := (hbody z hi hc u hzu hp.loop_body).2.1 k
      have hrest : (∑' y, μ_body z y * ⨆ v, ⨆ (_ : RelS y v), supExpectedStepsWithin w₂ p k
          (.running ⟨pc + 2 + body'.size, v⟩)) ≤ 1 +
          ((∑' y, μ_body z y * if cond.Holds y.toData then M else 0) + 2 +
            ∑' y, loopExitRPMF cond μ_body z y * K y) :=
        (Cslib.Probability.PMF.tsum_mul_mono_support (μ_body z) fun y hy =>
          iSup₂_le fun v hv => (supExpectedStepsWithin_le_of_const fun _ =>
            stepRandResizable_jump (s := ⟨pc + 2 + body'.size, v⟩) hp.loop_back).trans
              (add_le_add le_rfl
              (ihk (Nat.le_of_succ_le hk) y v (hinv z hi hc y hy) hv))).trans_eq (by
            rw [loopExitRPMF_of_holds hp_pos hp_top hinv hp_exit hi hc,
              Cslib.Probability.PMF.tsum_bind_mul]
            simp_rw [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
              mul_one,
              ENNReal.tsum_mul_right, (μ_body z).tsum_coe, one_mul]
            rfl)
      have hdrift := pmf_rdata_step_drift_bound (μ_body z) cond (C := B_tgt + 2)
        hp_pos hp_top (hp_exit z hi hc)
      calc supExpectedStepsWithin w₂ p (k + 1) (.running ⟨pc, u⟩)
          ≤ 1 + (B_tgt + (1 + ((∑' y, μ_body z y * if cond.Holds y.toData then M else 0) + 2 +
              ∑' y, loopExitRPMF cond μ_body z y * K y))) :=
            h1.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl hrest)))
        _ = (B_tgt + 2 + ∑' y, μ_body z y * if cond.Holds y.toData then M else 0) + 2 +
              ∑' y, loopExitRPMF cond μ_body z y * K y := by rw [← one_add_one_eq_two]; ac_rfl
        _ ≤ M + 2 + ∑' y, loopExitRPMF cond μ_body z y * K y :=
            add_le_add (add_le_add hdrift le_rfl) le_rfl
    · simp only [hc, ↓reduceIte, zero_add, loopExitRPMF_of_not_holds hc,
        Cslib.Probability.PMF.tsum_pure_mul]
      refine ((hsucc_const (m := k) (s := ⟨pc, u⟩) fun _ =>
          stepRandResizable_branch_neg (s := ⟨pc, u⟩)
        hp.head (mt hiff.mp hc)).trans (add_le_add le_rfl
          (supExpectedStepsWithin_le_of_const fun _ =>
          stepRandResizable_jump (s := ⟨pc + 1, u⟩) hp.loop_exit))).trans ?_
      rw [← add_assoc, one_add_one_eq_two]
      exact add_le_add le_rfl (le_iSup₂_of_le u hrel (by
        simpa [RCode.size, Nat.add_assoc] using
          supExpectedStepsWithin_mono w₂ p _ (Nat.le_of_succ_le hk)))

private theorem rSim_loop_geometric {r n w₂ L' : ℕ} {Rel RelS : RData r → RData n → Prop}
    {cond : Cond r} {cond' : Cond n} {body' : RCode .exact n} {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {B_tgt p_exit : ℝ≥0∞} {src : RData r} {x : RData n}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hsub : ∀ z u, RelS z u → Rel z u ∧ u.frontier ≤ L' ∧
      (cond'.Holds u.toData ↔ cond.Holds z.toData))
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hbody : ∀ z, I z → cond.Holds z.toData → ∀ u, RelS z u →
      RSim w₂ L' RelS body' u (μ_body z) B_tgt)
    (hsrc : RLoopStateInv cond I Q src) (hx : RelS src x) :
    RSim w₂ L' Rel (.loop cond' body') x (loopExitRPMF cond μ_body src)
      ((B_tgt + 2) / p_exit + 2) := fun {p pc} hp => by
  refine ⟨fun T_hor hct => ?_,
    fun N => (rSim_loop_geometric_expect hp_pos hp_top hsub hinv hp_exit hbody hp N N le_rfl
      src x hsrc hx).trans (add_le_add (add_le_add (by split_ifs <;> simp) le_rfl) le_rfl),
    fun E hE => ?_⟩
  · have hmain : ∀ k ≤ T_hor, ∀ z u, RLoopStateInv cond I Q z → RelS z u →
        (∀ y ∈ (loopExitRPMF cond μ_body z).support, ∀ v, Rel y v →
          DemonicSafeWithin w₂ L' T_hor p ⟨pc + (RCode.loop cond' body').size, v⟩) →
        DemonicSafeWithin w₂ L' k p ⟨pc, u⟩ := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro hk z u hzi hzu hcz
        obtain ⟨hrel, hfr, hiff⟩ := hsub z u hzu
        rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
        · refine demonicSafeWithin_of_pure hfr
            (fun _ => stepRandResizable_branch_pos hp.head (hiff.mpr hc)) fun _ k₁ hk₁ =>
            (hbody z hi hc u hzu hp.loop_body).1 k₁ fun y hy v hv =>
              demonicSafeWithin_of_pure (hsub y v hv).2.1
                (fun _ => stepRandResizable_jump hp.loop_back) fun _ k₂ hk₂ =>
                ihk k₂ (by omega) (by omega) y v (hinv z hi hc y hy) hv fun w hw =>
                  hcz w (by rw [loopExitRPMF_of_holds hp_pos hp_top hinv hp_exit hi hc]
                            exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hw⟩)
        · refine demonicSafeWithin_of_pure hfr
            (fun _ => stepRandResizable_branch_neg hp.head (mt hiff.mp hc)) fun _ _ _ =>
            demonicSafeWithin_of_pure hfr
              (fun _ => stepRandResizable_jump hp.loop_exit) fun _ _ _ => by
              simpa [RCode.size, Nat.add_assoc] using
                (hcz z (by simp [loopExitRPMF_of_not_holds hc]) u hrel).anti (by omega)
    exact hmain T_hor le_rfl src x hsrc hx hct
  · set H_e := fun y => ⨅ (v : RData n) (_ : Rel y v),
      haltedReachSet w₂ p E (pc + (RCode.loop cond' body').size) v
    set H_l := fun y => ⨅ (v : RData n) (_ : RelS y v), haltedReachSet w₂ p E pc v
    have hiter : ∀ K z, RLoopStateInv cond I Q z → (∑' y, loopIterRPMF cond μ_body K z y * H_l y) ≤
        H_l z := by
      intro K
      induction K with
      | zero => simp [loopIterRPMF]
      | succ K ihK =>
        intro z hzi
        rcases hzi with ⟨hc, hi⟩ | ⟨hc, _⟩
        · rw [loopIterRPMF_succ, loopStepRPMF_of_holds hc, Cslib.Probability.PMF.tsum_bind_mul]
          exact (Cslib.Probability.PMF.tsum_mul_mono_support (μ_body z) fun y hy =>
            ihK y (hinv z hi hc y hy)).trans (le_iInf₂ fun u hzu =>
              (tsum_le_tsum fun y => mul_le_mul_right (le_iInf₂ fun v hv =>
                le_trans (iInf₂_le v hv)
                  (haltedReachSet_le_of_const (s := ⟨pc + 2 + body'.size, v⟩) (s₁ := ⟨pc, v⟩)
                    fun _ => stepRandResizable_jump
                      (s := ⟨pc + 2 + body'.size, v⟩) hp.loop_back)) _).trans
                (le_trans ((hbody z hi hc u hzu hp.loop_body).2.2 E hE)
                  (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + 2, u⟩) fun _ =>
                    stepRandResizable_branch_pos (s := ⟨pc, u⟩) hp.head
                      ((hsub z u hzu).2.2.mpr hc))))
        · rw [loopIterRPMF_of_not_holds hc, Cslib.Probability.PMF.tsum_pure_mul]
    simp_rw [loopExitRPMF_apply_of_hasSum (hasSum_loopExitRDensity hp_pos hp_top hinv hp_exit hsrc),
      ENNReal.iSup_mul]
    have hswap : (∑' y, ⨆ K, (Set.indicator {z | ¬cond.Holds z.toData}
          (loopIterRPMF cond μ_body K src) y) * H_e y) =
        ⨆ K, ∑' y, (Set.indicator {z | ¬cond.Holds z.toData}
          (loopIterRPMF cond μ_body K src) y) * H_e y :=
      ENNReal.tsum_iSup_of_monotone fun y _ _ hK =>
        mul_le_mul_of_nonneg_right (loopIterRPMF_indicator_mono cond μ_body src y hK) zero_le
    refine (hswap.trans_le (iSup_le fun K => (tsum_le_tsum fun y => ?_).trans
      (hiter K src hsrc))).trans (iInf₂_le x hx)
    by_cases hcy : ¬cond.Holds y.toData
    · rw [Set.indicator_of_mem hcy]
      have hexit_sz : pc + (RCode.loop cond' body').size = pc + body'.size + 3 := by
        rw [RCode.size]; omega
      have hstep1 (u : RData n) : haltedReachSet w₂ p E (pc + (RCode.loop cond' body').size) u ≤
          haltedReachSet w₂ p E (pc + 1) u := by
        rw [hexit_sz]
        exact haltedReachSet_le_of_const (s := ⟨pc + 1, u⟩) (s₁ := ⟨pc + body'.size + 3, u⟩)
          fun _ => stepRandResizable_jump (s := ⟨pc + 1, u⟩) hp.loop_exit
      exact mul_le_mul_right (le_iInf₂ fun u hzu =>
        (iInf₂_le u (hsub y u hzu).1).trans ((hstep1 u).trans
          (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + 1, u⟩) fun _ =>
            stepRandResizable_branch_neg (s := ⟨pc, u⟩) hp.head (mt (hsub y u hzu).2.2.mp hcy)))) _
    · rw [Set.indicator_of_notMem (show y ∉ {z : RData r | ¬cond.Holds z.toData} from hcy),
        zero_mul]
      exact zero_le

private theorem rSim_rand_step {m n w₂ L' : ℕ} {Rel : RData m → RData n → Prop}
    {d s : Fin m} {d' s' : Fin n} {u : RData m} {x : RData n} {T : ℝ≥0∞}
    (hfr : x.frontier ≤ L') (hreg : x.regs s' = u.regs s) (hfit : Fits w₂ (x.regs s'))
    (hT : 1 ≤ T) (hset : ∀ k : Fin (u.regs s + 1), Rel (u.set d k.val) (x.set d' k.val)) :
    RSim w₂ L' Rel (.rand d' s') x
      ((ProbComp.unifFin (u.regs s)).eval.map fun t => u.set d t.val) T := fun {p pc} hp => by
  have huc : ∀ {a b : ℕ} (hab : a = b) (j : Fin (a + 1)),
      (ProbComp.unifFin b).eval (finCongr (congrArg Nat.succ hab) j) =
        (ProbComp.unifFin a).eval j := by
    rintro a _ rfl j; rfl
  refine ⟨fun T_hor hct => demonicSafeWithin_of_rand hfr hp.head hfit fun j _ _ => by
      let k : Fin (u.regs s + 1) := ⟨j.val, hreg ▸ j.isLt⟩
      have hmem : u.set d k.val ∈
          ((ProbComp.unifFin (u.regs s)).eval.map fun t => u.set d t.val).support := by
        rw [PMF.support_map, Set.mem_image]
        exact ⟨k, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ k, rfl⟩
      exact (hct (u.set d k.val) hmem _ (hset k)).anti (by omega),
    fun N => iSup_le fun adv => (expectedStepsWithinAdv_running_le w₂ adv p N ⟨pc, x⟩).trans (by
      rw [stepRandResizable_rand_of_fits hp.head hfit, ProbComp.expect_bind,
        Cslib.Probability.PMF.tsum_map_mul, ← Equiv.tsum_eq (finCongr (congrArg Nat.succ hreg))]
      refine add_le_add hT (tsum_le_tsum fun j => ?_)
      dsimp only
      rw [huc hreg j, ProbComp.expect_pure]
      exact mul_le_mul_right (le_iSup₂ (f := fun v (_ : Rel (u.set d j.val) v) =>
        supExpectedStepsWithin w₂ p N (.running ⟨pc + 1, v⟩))
        (x.set d' j.val) (hset ⟨j.val, hreg ▸ j.isLt⟩)) _),
    fun E hE => by
      rw [Cslib.Probability.PMF.tsum_map_mul, ← Equiv.tsum_eq (finCongr (congrArg Nat.succ hreg))]
      refine (tsum_le_tsum fun j => ?_).trans (haltedReachSet_le_of_rand hE hp.head hfit)
      rw [huc hreg j]
      exact mul_le_mul_right (iInf₂_le (x.set d' j.val) (hset ⟨j.val, hreg ▸ j.isLt⟩)) _⟩

private theorem rSim_of_execRCodeDist_rename {m n w₂ L_peak L_outer : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : RCode .exact m} {x₀ : RData n} {u : RData m} {μ : PMF (RData m)}
      {T' : ℝ≥0∞}
    (hL : L_peak ≤ L_outer) (h : ExecRCodeDist w₂ c u μ T' L_peak) :
    RSim w₂ L_outer (fun y v => v = y.extend f x₀) (c.rename f) (u.extend f x₀) μ T' := by
  have hcond_ext (cd : Cond m) (y : RData m) :
      (cd.rename f).Holds (y.extend f x₀).toData ↔ cd.Holds y.toData := by
    have hr (i : Fin m) : (y.extend f x₀).toData.regs (f i) = y.toData.regs i :=
      RData.extend_regs_apply hf y x₀ i
    cases cd <;> simp only [Cond.rename, Cond.Holds, hr]
  revert hL
  induction h with
  | @of_demonicExec L_pk k c₁ u₁ y₁ hd =>
    intro hL
    have hd' : RDemonicExec w₂ L_outer c₁ ((u₁.extend f x₀).comap f) k (· = y₁) := by
      rw [RData.comap_extend hf]
      exact hd.mono_peak hL
    exact fun {p pc} hp => rSim_of_demonic (Rel := fun y v => v = y.extend f x₀) (y := y₁)
      ((hd'.rename hf).mono le_rfl <| by
        rintro v ⟨z, hz, hv⟩
        subst hz
        simpa [RData.extend_extend hf] using hv) hp
  | @rand _ d s u₁ hfr hfit =>
    intro hL
    have hreg : (u₁.extend f x₀).regs (f s) = u₁.regs s := RData.extend_regs_apply hf u₁ x₀ s
    rw [RCode.rename]
    exact fun {p pc} hp => rSim_rand_step (d := d) (s := s) (d' := f d) (s' := f s)
      (Rel := fun y v => v = y.extend f x₀) (hfr.trans hL) hreg (hreg ▸ hfit)
      le_rfl (fun k => (RData.extend_set hf u₁ x₀ d k.val).symm) hp
  | mono _ hT ih =>
    intro hL p pc hp
    exact rSim_mono (ih hL) hT (fun _ _ _ h => h) hp
  | mono_peak h12 _ ih =>
    intro hL p pc hp
    exact ih (h12.trans hL) hp
  | seq _ _ ih₁ ih₂ =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_seq (ih₁ hL) (fun y hy v hv => by subst hv; exact ih₂ y hy hL) hp
  | @branch_pos _ cond pos neg _ _ _ hc hb ih =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_branch_pos (cond := cond.rename f) (neg := neg.rename f)
      (hb.frontier_le.trans hL) ((hcond_ext _ _).mpr hc) (ih hL) hp
  | @branch_neg _ cond pos neg _ _ _ hc hb ih =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_branch_neg (cond := cond.rename f) (pos := pos.rename f)
      (hb.frontier_le.trans hL) (mt (hcond_ext _ _).mp hc) (ih hL) hp
  | loop_iter hc hb hl ihb ihl =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_loop_enter (Rel₁ := fun y v => v = y.extend f x₀)
      (hb.frontier_le.trans hL) (.loop ((hcond_ext _ _).mpr hc))
      (fun y hy v hv => by subst hv; exact (hl y hy).frontier_le.trans hL) (ihb hL)
      (fun y hy v hv => by subst hv; exact ihl y hy hL) hp
  | loopUntil_iter hc hb hl ihb ihl =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    exact rSim_loop_enter (Rel₁ := fun y v => v = y.extend f x₀)
      (hb.frontier_le.trans hL) (.loopUntil (mt (hcond_ext _ _).mp hc))
      (fun y hy v hv => by subst hv; exact (hl y hy).frontier_le.trans hL) (ihb hL)
      (fun y hy v hv => by subst hv; exact ihl y hy hL) hp
  | @loop_geometric L_pk cond body I Q μ_body T_body B_body p_exit x₁ hp_pos hp_top hb hB hinv
      hp_exit hfr hx ihb =>
    intro hL p pc hp
    rw [RCode.rename] at hp ⊢
    refine rSim_loop_geometric hp_pos hp_top
      (RelS := fun y v => v = y.extend f x₀ ∧ y.frontier ≤ L_pk)
      (fun z v ⟨hv, hzf⟩ => ⟨hv, by rw [hv]; exact hzf.trans hL, by rw [hv]; exact hcond_ext _ _⟩)
      hinv hp_exit
      (fun z hi hc v ⟨hv, _⟩ => by
        subst hv
        exact rSim_mono (ihb z hi hc hL) (hB z hi hc) fun y hy w hw =>
          ⟨hw, (hb z hi hc).post_frontier_le y hy⟩)
      hx ⟨rfl, hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le) (fun ⟨hc, hq⟩ => hfr _ hc hq)⟩ hp

private theorem rSim_of_execRCodeDist_rename_exact {m n w₂ L_peak : ℕ} {f : Fin m → Fin n}
    (hf : f.Injective) {c : RCode .exact m} {x : RData n} {μ : PMF (RData m)} {T' : ℝ≥0∞}
    (h : ExecRCodeDist w₂ c (x.comap f) μ T' L_peak) :
    RSim w₂ L_peak (fun y v => v = y.extend f x) (c.rename f) x μ T' := by
  have h1 : RSim w₂ L_peak (fun y v => v = y.extend f x) (c.rename f)
      ((x.comap f).extend f x) μ T' :=
    rSim_of_execRCodeDist_rename hf (x₀ := x) le_rfl h
  rwa [RData.extend_comap hf] at h1

private def RMultiLoopSynced (r d : ℕ) (cond : Cond r) (src : RData r)
    (u : RData (rMultiRegs r d)) :
    Prop :=
  MultiLoopSynced r d cond src.toData (u.toData.comap (Fin.castAdd 1))

private theorem rMulti_cond_rSim {r d base w₁ w₂ Lp n : ℕ} {f : Fin (rMultiRegs r d) → Fin n}
    (hf : f.Injective) (hw₂ : 2 ≤ w₂) (cond : Cond r) {src : RData r} {x : RData n}
    (htb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (hrel : RMultiRel r d base w₁ w₂ src (x.comap f)) :
    RSim w₂ Lp (fun y v => y = src ∧ v.Bounded w₂ ∧ RMultiRel r d base w₁ w₂ src (v.comap f) ∧
        RMultiLoopSynced r d cond src (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r d cond)).rename (Fin.castAdd 1)).rename f) x
      (PMF.pure src) (6 * d + 5 : ℕ) := by
  obtain ⟨yc, hyc, hryc, hmyc, hone, hcond⟩ :=
    compileCondMulti_execBounded (L := base + packedWords src.frontier w₁ w₂) (by omega) cond
      hrel.data_rel
  let u0 : RData (multiRegs r d) := ⟨yc.regs, yc.mem, x.frontier⟩
  let u1 : RData (rMultiRegs r d) := u0.extend (Fin.castAdd 1) (x.comap f)
  have hd0 : RDemonicExec w₂ Lp (RCode.ofCode (compileCondMulti r d cond))
      ((x.comap f).comap (Fin.castAdd 1)) (6 * d + 5) (· = u0) :=
    .of_execBounded hfr hrel.frontier_eq.ge hyc
  have hrm1 : RMultiRel r d base w₁ w₂ src u1 := by
    have hb1 : u1.Bounded w₂ := ⟨⟨fun j => by
      by_cases hj : j.val < multiRegs r d
      · have : j = Fin.castAdd 1 ⟨j.val, hj⟩ := Fin.ext rfl
        change Fits w₂ (u1.regs j)
        rw [this, RData.extend_regs_apply (Fin.castAdd_injective _ _)]
        exact hryc.tgt_bounded.1 _
      · change Fits w₂ (u1.regs j)
        rw [RData.extend_regs_of_forall_ne _ _ _ fun k he => by
          have := congrArg Fin.val he; simp at this; omega]
        exact htb.1.1 _, fun a => by change Fits w₂ (yc.mem a); rw [hmyc]; exact htb.1.2 a⟩,
      htb.2.1, fun a ha => by change yc.mem a = 0; rw [hmyc]; exact htb.2.2 a ha⟩
    refine ⟨hrel.src_bounded, hb1, ?_, hrel.frontier_eq, ?_⟩
    · have hcm : u1.toData.comap (Fin.castAdd 1) = yc :=
        Data.comap_extend (Fin.castAdd_injective _ _) _ _
      rwa [hcm]
    · rw [RData.extend_regs_of_forall_ne _ _ _ fun k he => by
        have := congrArg Fin.val he; simp [rMultiSizeReg] at this; omega]
      exact hrel.size_eq
  have hstep : RSim w₂ Lp (fun y v => y = src ∧ v.Bounded w₂ ∧
      RMultiRel r d base w₁ w₂ src (v.comap f) ∧ RMultiLoopSynced r d cond src (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r d cond)).rename (Fin.castAdd 1)).rename f) x
      (PMF.pure src) ((6 * d + 5 : ℕ) : ℝ≥0∞) :=
    rSim_of_demonic (((hd0.rename_eq (Fin.castAdd_injective _ _)).rename_eq hf).mono le_rfl <| by
      rintro v hv
      subst hv
      refine ⟨rfl, hrm1.tgt_bounded.extend hf htb, by rwa [RData.comap_extend hf], ?_,
        fun j _ => congrFun hmyc j⟩
      have hcm : (u1.extend f x).comap f = u1 := RData.comap_extend hf u1 x
      rw [RMultiLoopSynced, MultiLoopSynced, hcm]
      have hcm1 : u1.toData.comap (Fin.castAdd 1) = yc :=
        Data.comap_extend (Fin.castAdd_injective _ _) u0.toData (x.comap f).toData
      rw [hcm1]
      exact ⟨hone, hcond⟩)
  exact fun {p pc} hp => by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hstep hp

private theorem rMulti_rand_rSim {r C a base w₁ w₂ Lp n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : RData r} {x : RData n}
    (htb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src (x.comap f)) :
    let D := 3 * oversampleCap C a
    RSim w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      (((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)).rename f) x
      ((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val)
      (multiRandExpectedSteps C a) := by
  let D := 3 * oversampleCap C a
  have hf1 : (f ∘ Fin.castAdd 1).Injective := hf.comp (Fin.castAdd_injective _ _)
  obtain ⟨μm, hμm, hsm, hmm⟩ := multiRandCode_execRCodeDist (L_peak := Lp)
    (x := (x.comap f).comap (Fin.castAdd 1)) hw₂ hC d s hfr hrel.data_rel
  have heq_x : (x.comap f).comap (Fin.castAdd 1) = x.comap (f ∘ Fin.castAdd 1) := rfl
  have hsim : RSim w₂ Lp (fun y v => v = y.extend (f ∘ Fin.castAdd 1) x)
      ((RCode.ofCode (multiRandCode C a d s)).rename (f ∘ Fin.castAdd 1)) x μm
      (multiRandExpectedSteps C a) :=
    rSim_of_execRCodeDist_rename_exact hf1 (heq_x ▸ hμm)
  have hcode : ((RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)).rename f =
      (RCode.ofCode (multiRandCode C a d s)).rename (f ∘ Fin.castAdd 1) := by
    have hop (o : Op .exact (multiRegs r D)) : (o.rename (Fin.castAdd 1)).rename f =
        o.rename (f ∘ Fin.castAdd 1) := by cases o <;> rfl
    have hcd (cd : Cond (multiRegs r D)) : (cd.rename (Fin.castAdd 1)).rename f =
        cd.rename (f ∘ Fin.castAdd 1) := by cases cd <;> rfl
    induction (RCode.ofCode (multiRandCode C a d s)) <;> simp_all [RCode.rename]
  rw [hcode]
  dsimp only
  intro p pc hp
  obtain ⟨hs, he, hh⟩ := hsim hp
  have hrel_u (u : RData (multiRegs r D)) (hu : u ∈ μm.support) :
      let v := u.extend (f ∘ Fin.castAdd 1) x
      let k := (hsm u hu).2.2.choose
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ (src.set d k.val) (v.comap f) ∧
        (∀ j < base, v.mem j = x.mem j) ∧
        decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData = (src.set d k.val).toData :=
          by
    obtain ⟨huf, hum, hex⟩ := hsm u hu
    have hk := hex.choose_spec
    have hsb : (src.set d hex.choose.val).Bounded w₁ :=
      hrel.src_bounded.set ((hrel.src_bounded.1.1 s).of_le (Nat.le_of_lt_succ hex.choose.isLt))
    have hub : u.Bounded w₂ := ⟨hk.tgt_bounded, huf ▸ htb.2.1, fun a ha =>
        hum ▸ htb.2.2 a (huf ▸ ha)⟩
    have hvb : (u.extend (f ∘ Fin.castAdd 1) x).Bounded w₂ := hub.extend hf1 htb
    have hdm : ((u.extend (f ∘ Fin.castAdd 1) x).comap f).toData.comap (Fin.castAdd 1) = u.toData :=
      Data.ext (funext fun i => RData.extend_regs_apply hf1 u x i) rfl
    have hsz : (u.extend (f ∘ Fin.castAdd 1) x).regs (f (rMultiSizeReg r D)) = src.frontier := by
      rw [RData.extend_regs_of_forall_ne _ _ _ fun j heq => by
        have h := congrArg Fin.val (hf heq)
        simp only [rMultiSizeReg, Fin.val_castAdd, Fin.val_last] at h
        exact absurd h (Nat.ne_of_lt j.isLt)]
      exact hrel.size_eq
    have hk' : MultiRel r D base src.frontier w₁ w₂ (src.set d hex.choose.val).toData
        (((u.extend (f ∘ Fin.castAdd 1) x).comap f).toData.comap (Fin.castAdd 1)) := by rwa [hdm]
    exact ⟨hvb, ⟨hsb, hvb.comap f, hk', huf.trans hrel.frontier_eq, hsz⟩,
      fun j _ => congrFun hum j, decodeMulti_eq hk fun _ _ => rfl⟩
  let toR (d' : Data r) : RData r := ⟨d'.regs, d'.mem, src.frontier⟩
  have hmapR : μm.map (fun u => toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData))
      =
      (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val := by
    have hcomp : μm.map (fun u => toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem
        u.toData)) =
        (μm.map (fun u => decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData)).map toR :=
          by
      simp only [PMF.map_comp, Function.comp_def]
    rw [hcomp]
    change (μm.map (fun z => decodeMultiData r (3 * oversampleCap C a) base src.frontier w₁ w₂
      src.toData.mem z.toData)).map toR = _
    rw [hmm, PMF.map_comp]
    rfl
  refine ⟨fun T_hor hct => hs T_hor fun u hu _ hxeq => by
      subst hxeq
      obtain ⟨hvb, hvr, hvm, -⟩ := hrel_u u hu
      have hmem : src.set d (hsm u hu).2.2.choose.val ∈
          ((ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val).support := by
        rw [PMF.support_map, Set.mem_image]
        exact ⟨_, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ _, rfl⟩
      exact hct _ hmem _ ⟨hvb, hvr, hvm⟩,
    fun N => (he N).trans (add_le_add le_rfl <| by
      rw [← hmapR, Cslib.Probability.PMF.tsum_map_mul]
      exact Cslib.Probability.PMF.tsum_mul_mono_support μm fun u hu => iSup₂_le fun _ hxeq => by
        subst hxeq
        obtain ⟨hvb, hvr, hvm, hdeq⟩ := hrel_u u hu
        have hteq : toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData) =
            src.set d (hsm u hu).2.2.choose.val :=
          RData.ext (congrArg Data.regs hdeq) (congrArg Data.mem hdeq) rfl
        rw [hteq]
        exact le_iSup₂_of_le (u.extend (f ∘ Fin.castAdd 1) x) ⟨hvb, hvr, hvm⟩ le_rfl),
    fun E hE => (le_trans (le_of_eq (by rw [← hmapR, Cslib.Probability.PMF.tsum_map_mul])) <|
      Cslib.Probability.PMF.tsum_mul_mono_support μm fun u hu => le_iInf₂ fun _ hxeq => by
        subst hxeq
        obtain ⟨hvb, hvr, hvm, hdeq⟩ := hrel_u u hu
        have hteq : toR (decodeMultiData r D base src.frontier w₁ w₂ src.mem u.toData) =
            src.set d (hsm u hu).2.2.choose.val :=
          RData.ext (congrArg Data.regs hdeq) (congrArg Data.mem hdeq) rfl
        rw [hteq]
        exact iInf₂_le_of_le (u.extend (f ∘ Fin.castAdd 1) x) ⟨hvb, hvr, hvm⟩ le_rfl).trans
            (hh E hE)⟩

private def rMultiRand {r : ℕ} (C a : ℕ) (d s : Fin r) : RCode .exact
    (rMultiRegs r (3 * oversampleCap C a)) :=
  (RCode.ofCode (multiRandCode C a d s)).rename (Fin.castAdd 1)

private def rMultiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) : RCode .exact (rMultiRegs r (3 * oversampleCap C a)) :=
  let cap := oversampleCap C a
  let D := 3 * cap
  let guard : Cond (rMultiRegs r D) := .eq (Fin.castAdd 1 (multiCondReg r D))
      (Fin.castAdd 1 (multiOneReg r D))
  let step := RCode.seq (compileRCodeMultiWithRand isExact cap (rMultiRand C a) body)
    ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
  if isUntil then .loopUntil guard step else .loop guard step

private theorem rSimPred_branch_helper {r n w₂ L' base : ℕ} {Rel : RData r → RData n → Prop}
    {mem₀ : ℕ → ℕ} {cond : Cond n} {pos neg : RCode .exact n} {u : RData n} {P : RData r → Prop}
    {T' : ℝ≥0∞} (isPos : Bool) (hfr : u.frontier ≤ L')
    (hc : if isPos then cond.Holds u.toData else ¬cond.Holds u.toData)
    (h : RSimPred w₂ L' (fun y v => Rel y v ∧ ∀ j < base, v.mem j = u.mem j)
      (if isPos then pos else neg) u P T')
    (hum : ∀ j < base, u.mem j = mem₀ j) :
    RSimPred w₂ L' (fun y v => Rel y v ∧ ∀ j < base, v.mem j = mem₀ j)
      (.branch cond pos neg) u P (T' + if isPos then 1 else 2) := fun {p pc} hp => by
  let hrel_trans (y : RData r) (v : RData n) (hvr : Rel y v) (hvm : ∀ j < base, v.mem j = u.mem j) :
      Rel y v ∧ ∀ j < base, v.mem j = mem₀ j :=
    ⟨hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
  cases isPos with
  | true =>
    simp only [↓reduceIte] at hc h ⊢
    obtain ⟨hs, he, hh⟩ := h hp.branch_pos
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    have hst := fun advStep =>
      stepRandResizable_branch_pos (w := w₂) (advStep := advStep) (s := ⟨pc, u⟩) hp.branch_head hc
    refine ⟨fun T_hor hct => demonicSafeWithin_of_pure hfr hst fun _ _ _ =>
        hs _ fun y hy v ⟨hvr, hvm⟩ => by
          rw [← hpc, ← RCode.size]
          exact (hct y hy v (hrel_trans y v hvr hvm)).anti (by omega),
      fun N => by
        rw [RCode.size, hpc]
        have hlift : (⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + neg.size + 2 + pos.size, v⟩)) ≤
          ⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + neg.size + 2 + pos.size, v⟩) :=
          iSup₂_le fun y hy => iSup₂_le fun v ⟨hvr, hvm⟩ =>
            le_iSup₂_of_le y hy (le_iSup₂_of_le v (hrel_trans y v hvr hvm) le_rfl)
        exact ((supExpectedStepsWithin_le_of_const hst).trans
          (add_le_add le_rfl ((he N).trans (add_le_add le_rfl hlift)))).trans_eq (by ac_rfl),
      fun E hE => by
        rw [RCode.size, hpc]
        have hlift : (⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            haltedReachSet w₂ p E (pc + neg.size + 2 + pos.size) v) ≤
          ⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            haltedReachSet w₂ p E (pc + neg.size + 2 + pos.size) v :=
          le_iInf₂ fun y hy => le_iInf₂ fun v ⟨hvr, hvm⟩ =>
            iInf₂_le_of_le y hy (iInf₂_le v (hrel_trans y v hvr hvm))
        exact le_trans (hlift.trans (hh E hE))
          (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + neg.size + 2, u⟩) hst)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc h ⊢
    obtain ⟨hs, he, hh⟩ := h hp.branch_neg
    obtain ⟨hst, hjp, hsz⟩ := rBranchNeg_setup hp hc
    refine ⟨fun T_hor hct => rBranchNeg_safe hp hfr hc hs
        fun y hy v ⟨hvr, hvm⟩ => hct y hy v (hrel_trans y v hvr hvm),
      fun N => by
        have hlift : (⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + 1 + neg.size, v⟩)) ≤
          1 + ⨆ y, ⨆ (_ : P y), ⨆ v, ⨆ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.branch cond pos neg).size, v⟩) :=
          iSup₂_le fun y hy => iSup₂_le fun v ⟨hvr, hvm⟩ =>
            (supExpectedStepsWithin_le_of_const (hjp v)).trans (add_le_add le_rfl (by
              rw [hsz]
              exact le_iSup₂_of_le y hy (le_iSup₂_of_le v (hrel_trans y v hvr hvm) le_rfl)))
        exact ((supExpectedStepsWithin_le_of_const hst).trans
          (add_le_add le_rfl ((he N).trans (add_le_add le_rfl hlift)))).trans_eq
          (by rw [← one_add_one_eq_two]; ac_rfl),
      fun E hE => by
        have hlift : (⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = mem₀ j),
            haltedReachSet w₂ p E (pc + (RCode.branch cond pos neg).size) v) ≤
          ⨅ y, ⨅ (_ : P y), ⨅ v, ⨅ (_ : Rel y v ∧ ∀ j < base, v.mem j = u.mem j),
            haltedReachSet w₂ p E (pc + 1 + neg.size) v :=
          le_iInf₂ fun y hy => le_iInf₂ fun v ⟨hvr, hvm⟩ =>
            le_trans (iInf₂_le_of_le y hy (iInf₂_le v (hrel_trans y v hvr hvm))) (by
              rw [hsz]
              exact haltedReachSet_le_of_const (s := ⟨pc + 1 + neg.size, v⟩)
                (s₁ := ⟨pc + neg.size + pos.size + 2, v⟩) (hjp v))
        exact le_trans (hlift.trans (hh E hE))
          (haltedReachSet_le_of_const (s := ⟨pc, u⟩) (s₁ := ⟨pc + 1, u⟩) hst)⟩

private theorem rMultiPred_branch {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₀ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : RCode (wordBasis isExact) r) {x₀ : RData r}
    {P₀ : RData r → Prop} (hx₀ : x₀.frontier ≤ S_peak)
    (hc : if takePos then cond.Holds x₀.toData else ¬cond.Holds x₀.toData)
    (ih : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
          (if takePos then pos else neg)).rename f) u P₀
            ((randMultiStepFactor C a maxBits * T₀ : ℕ) : ℝ≥0∞))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    let step := if takePos then 1 else 2
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.branch cond pos neg)).rename f) x P₀
      ((randMultiStepFactor C a maxBits * (T₀ + step) : ℕ) : ℝ≥0∞) := fun {p pc} hpc => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hfr_of {u : RData n} (hru : RMultiRel r D base w₁ w₂ x₀ (u.comap f)) :
      u.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  rw [compileRCodeMultiWithRand_branch, RCode.rename] at hpc ⊢
  obtain ⟨hsc, hec, hhc⟩ := rMulti_cond_rSim hf hw₂ cond hxb (hfr_of hr) hr hpc.append_left
  let step : ℕ := if takePos then 1 else 2
  have reassoc {m₀ : ℕ → ℕ} {c₀ : RCode .exact n} {u : RData n} {T' : ℝ≥0∞}
      (h : RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base,
          v.mem j = m₀ j)
        c₀ u P₀ T') :
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => (v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f)) ∧ ∀ j < base,
          v.mem j = m₀ j)
        c₀ u P₀ T' := fun hp =>
    let ⟨a, b, c⟩ := h hp
    ⟨fun T_h hc => a T_h fun y hy v ⟨h1, h2, h3⟩ => hc y hy v ⟨⟨h1, h2⟩, h3⟩,
     fun N => (b N).trans (add_le_add le_rfl (iSup₂_le fun y hy => iSup₂_le fun v ⟨h1, h2, h3⟩ =>
       le_iSup₂_of_le y hy (le_iSup₂_of_le v ⟨⟨h1, h2⟩, h3⟩ le_rfl))),
     fun E hE => (le_iInf₂ fun y hy => le_iInf₂ fun v ⟨h1, h2, h3⟩ =>
       iInf₂_le_of_le y hy (iInf₂_le v ⟨⟨h1, h2⟩, h3⟩)).trans (c E hE)⟩
  have hbr (u : RData n) (hu : u.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ x₀ (u.comap f) ∧
      RMultiLoopSynced r D cond x₀ (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j) :
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => (v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f)) ∧ ∀ j < base,
          v.mem j = x.mem j)
        (.branch ((Cond.eq (Fin.castAdd 1 (multiCondReg r D))
          (Fin.castAdd 1 (multiOneReg r D))).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) pos).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) neg).rename f))
        u P₀ ((F * T₀ : ℕ) + if takePos then 1 else 2) := fun hpbr => by
    cases takePos with
    | true =>
      exact rSimPred_branch_helper true (pos :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) pos).rename f) (neg :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) neg).rename f) (hfr_of hu.2.1)
        (by
          change u.regs _ = u.regs _
          exact (hu.2.2.1.2.mpr (by simpa using hc)).trans hu.2.2.1.1.symm)
        (reassoc (ih u hu.1 hu.2.1)) hu.2.2.2 hpbr
    | false =>
      exact rSimPred_branch_helper false (pos :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) pos).rename f) (neg :=
          (compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) neg).rename f) (hfr_of hu.2.1)
        (by
          change u.regs _ ≠ u.regs _
          exact fun he => mt hu.2.2.1.2.mp (by simpa using hc) (he.trans hu.2.2.1.1))
        (reassoc (ih u hu.1 hu.2.1)) hu.2.2.2 hpbr
  refine ⟨fun T_hor hct => hsc T_hor fun _ _ u ⟨_, hu⟩ => by
      simpa [RCode.size, Nat.add_assoc] using
        (hbr u hu hpc.seq_right).1 T_hor fun z hz v ⟨⟨h1, h2⟩, h3⟩ => by
        simpa [RCode.size, Nat.add_assoc] using hct z hz v ⟨h1, h2, h3⟩,
    fun N => (hec N).trans <| by
      rw [Cslib.Probability.PMF.tsum_pure_mul]
      have hst_b : 1 ≤ step ∧ step ≤ 2 := by cases takePos <;> decide
      refine le_trans ?_ (add_le_add (show (sC : ℝ≥0∞) + ((F * T₀ : ℕ) + step) ≤
          (F * (T₀ + step) : ℕ) by
        exact_mod_cast (show sC + (F * T₀ + step) ≤ F * (T₀ + step) by nlinarith)) le_rfl)
      rw [add_assoc (sC : ℝ≥0∞)]
      refine add_le_add le_rfl (iSup₂_le fun u ⟨_, hu⟩ => ((hbr u hu hpc.seq_right).2.1 N).trans
        (add_le_add (by cases takePos <;> simp [step])
          (iSup₂_le fun z hz => iSup₂_le fun v ⟨⟨h1, h2⟩, h3⟩ =>
          le_iSup₂_of_le z hz (le_iSup₂_of_le v ⟨h1, h2, h3⟩
            (by rw [Nat.add_assoc]; exact le_rfl))))),
    fun E hE => by
      have hhc' := hhc E hE
      rw [Cslib.Probability.PMF.tsum_pure_mul] at hhc'
      exact (le_iInf₂ fun u ⟨_, hu⟩ => le_trans
          (le_iInf₂ fun z hz => le_iInf₂ fun v ⟨⟨h1, h2⟩, h3⟩ =>
        iInf₂_le_of_le z hz (iInf₂_le_of_le v ⟨h1, h2, h3⟩ (by rw [Nat.add_assoc]; exact le_rfl)))
        ((hbr u hu hpc.seq_right).2.2 E hE)).trans hhc'⟩

private theorem rMultiPred_loopPre {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₀ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {P₀ : RData r → Prop} (hx₀ : x₀.frontier ≤ S_peak) (hT : 1 ≤ T₀)
    (hin : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (u.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j) ((rMultiLoopCode C a isU cond body).rename f)
        u P₀ ((randMultiStepFactor C a maxBits *
          T₀ - (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (if isU then .loopUntil cond body else .loop cond body)).rename f)
      x P₀ ((randMultiStepFactor C a maxBits * T₀ : ℕ) : ℝ≥0∞) := fun {p pc} hpc => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hcode : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      .seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body) := by
    cases isU <;> simp [compileRCodeMultiWithRand_loop, compileRCodeMultiWithRand_loopUntil,
      rMultiLoopCode, D]
  rw [hcode, RCode.rename] at hpc ⊢
  have hfr0 : x.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  obtain ⟨hsc, hec, hhc⟩ := rMulti_cond_rSim hf hw₂ cond hxb hfr0 hr hpc.append_left
  refine ⟨fun T_hor hct => hsc T_hor fun _ _ u ⟨hu_eq, hub, hur, hsy, hum⟩ => by
      subst hu_eq
      exact (hin u hub hur hsy hpc.seq_right).1 T_hor fun z hz v ⟨hvb, hvr, hvm⟩ => by
        simpa only [RCode.size, Nat.add_assoc] using
          hct z hz v ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩,
    fun N => (hec N).trans <| by
      rw [Cslib.Probability.PMF.tsum_pure_mul]
      have hfg := randMultiStepFactor_ge_cond C a maxBits
      have hle : F ≤ F * T₀ := Nat.le_mul_of_pos_right F hT
      refine le_trans ?_ (add_le_add (show (sC : ℝ≥0∞) + ((F * T₀ - sC : ℕ) : ℝ≥0∞) ≤
        ((F * T₀ : ℕ) : ℝ≥0∞) by exact_mod_cast (show sC + (F * T₀ - sC) ≤ F * T₀ by omega)) le_rfl)
      rw [add_assoc (sC : ℝ≥0∞)]
      exact add_le_add le_rfl (iSup₂_le fun u ⟨_, hub, hur, hsy, hum⟩ =>
        ((hin u hub hur hsy hpc.seq_right).2.1 N).trans (add_le_add le_rfl
          (iSup₂_le fun z hz => iSup₂_le fun v ⟨hvb, hvr, hvm⟩ => le_iSup₂_of_le z hz
            (le_iSup₂_of_le v ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
              (by simp only [RCode.size, Nat.add_assoc, le_rfl]))))),
    fun E hE => by
      have hhc' := hhc E hE
      rw [Cslib.Probability.PMF.tsum_pure_mul] at hhc'
      exact (le_iInf₂ fun u ⟨_, hub, hur, hsy, hum⟩ => le_trans (le_iInf₂ fun z hz =>
        le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ => iInf₂_le_of_le z hz (iInf₂_le_of_le v
          ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
            (by simp only [RCode.size, Nat.add_assoc, le_rfl])))
        ((hin u hub hur hsy hpc.seq_right).2.2 E hE)).trans hhc'⟩

private theorem rMultiPred_loopIter {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₁ T₂ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {Q P₀ : RData r → Prop} (hx₀ : x₀.frontier ≤ S_peak) (hQfr : ∀ y, Q y → y.frontier ≤ S_peak)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    (ihb : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        x Q ((randMultiStepFactor C a maxBits * T₁ : ℕ) : ℝ≥0∞))
    (ihl : ∀ y, Q y → ∀ v, v.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
      (v.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond y (v.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun z w => w.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (w.comap f) ∧
          ∀ j < base, w.mem j = v.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) v P₀
        ((randMultiStepFactor C a maxBits * T₂ - (6 * (3 * oversampleCap C a) + 5) : ℕ) : ℝ≥0∞))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a isU cond body).rename f) x P₀
      ((randMultiStepFactor C a maxBits * (T₁ + 2 + T₂) - (6 * (3 * oversampleCap C a) + 5) : ℕ) :
        ℝ≥0∞) :=
    fun {p pc} hpc => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hfr_of {y : RData r} {u : RData n} (hy : y.frontier ≤ S_peak)
      (hru : RMultiRel r D base w₁ w₂ y (u.comap f)) : u.frontier ≤ base +
        packedWords S_peak w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  have hent : ((rMultiLoopCode C a isU cond body).rename f).Enters x
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).seq
        ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))).rename f) := by
    cases isU with
    | false => exact .loop ((hsy.2.mpr hc).trans hsy.1.symm)
    | true => exact .loopUntil (fun he => mt hsy.2.mp hc (he.trans hsy.1))
  obtain ⟨k, hstep, hbody, hback⟩ := hpc.loop_iteration (w := w₂) hent
  obtain ⟨hsb, heb, hhb⟩ := ihb x hxb hr hbody.append_left
  refine ⟨fun T_hor hct => demonicSafeWithin_of_pure (hfr_of hx₀ hr) hstep fun _ _ _ =>
      hsb _ fun y hy u ⟨hub, hur, hum⟩ =>
        (rMulti_cond_rSim hf hw₂ cond hub (hfr_of (hQfr y hy) hur) hur hbody.seq_right).1 _
          fun _ _ v ⟨_, hvb, hvr, hsy', hvm⟩ => by
            rw [Nat.add_assoc]
            exact demonicSafeWithin_of_pure (hfr_of (hQfr y hy) hvr)
              (fun _ => stepRandResizable_jump hback) fun _ _ _ =>
              (ihl y hy v hvb hvr hsy' hpc).1 _ fun z hz w ⟨hwb, hwr, hwm⟩ =>
                (hct z hz w ⟨hwb, hwr, fun j hj =>
                  (hwm j hj).trans ((hvm j hj).trans (hum j hj))⟩).anti (by omega),
    fun N => by
      have hfg := randMultiStepFactor_ge_cond C a maxBits
      have hmul : F * (T₁ + 2 + T₂) = F * T₁ + F * 2 + F * T₂ := by ring
      refine le_trans ?_ (add_le_add (show (1 : ℝ≥0∞) + (F * T₁ : ℕ) + sC + 1 +
          ((F * T₂ - sC : ℕ) : ℝ≥0∞) ≤
        ((F * (T₁ + 2 + T₂) - sC : ℕ) : ℝ≥0∞) by exact_mod_cast (by omega :
          1 + F * T₁ + sC + 1 + (F * T₂ - sC) ≤ F * (T₁ + 2 + T₂) - sC)) le_rfl)
      refine (supExpectedStepsWithin_le_of_const hstep).trans ?_
      rw [add_assoc (1 : ℝ≥0∞), add_assoc (1 : ℝ≥0∞), add_assoc (1 : ℝ≥0∞), add_assoc (1 : ℝ≥0∞)]
      refine add_le_add le_rfl ((heb N).trans ?_)
      rw [add_assoc ((F * T₁ : ℕ) : ℝ≥0∞), add_assoc ((F * T₁ : ℕ) : ℝ≥0∞),
        add_assoc ((F * T₁ : ℕ) : ℝ≥0∞)]
      refine add_le_add le_rfl (iSup₂_le fun y hy =>
        iSup₂_le fun u ⟨hub, hur, hum⟩ =>
          ((rMulti_cond_rSim hf hw₂ cond hub (hfr_of (hQfr y hy) hur) hur hbody.seq_right).2.1
            N).trans ?_)
      rw [Cslib.Probability.PMF.tsum_pure_mul, add_assoc (sC : ℝ≥0∞), add_assoc (sC : ℝ≥0∞)]
      refine add_le_add le_rfl (iSup₂_le fun v ⟨_, hvb, hvr, hsy', hvm⟩ => ?_)
      rw [Nat.add_assoc, add_assoc (1 : ℝ≥0∞)]
      exact (supExpectedStepsWithin_le_of_const fun _ => stepRandResizable_jump hback).trans
        (add_le_add le_rfl ((ihl y hy v hvb hvr hsy' hpc).2.1 N |>.trans (add_le_add le_rfl
          (iSup₂_le fun z hz => iSup₂_le fun w ⟨hwb, hwr, hwm⟩ => le_iSup₂_of_le z hz
            (le_iSup₂_of_le w ⟨hwb, hwr, fun j hj =>
              (hwm j hj).trans ((hvm j hj).trans (hum j hj))⟩ le_rfl))))),
    fun E hE => (le_iInf₂ fun y hy => le_iInf₂ fun u ⟨hub, hur, hum⟩ => by
      have hhc := (rMulti_cond_rSim hf hw₂ cond hub
          (hfr_of (hQfr y hy) hur) hur hbody.seq_right).2.2 E hE
      rw [Cslib.Probability.PMF.tsum_pure_mul] at hhc
      exact (le_iInf₂ fun v ⟨_, hvb, hvr, hsy', hvm⟩ => by
        rw [Nat.add_assoc]
        exact ((le_iInf₂ fun z hz => le_iInf₂ fun w ⟨hwb, hwr, hwm⟩ =>
            iInf₂_le_of_le z hz (iInf₂_le w
          ⟨hwb, hwr, fun j hj => (hwm j hj).trans ((hvm j hj).trans (hum j hj))⟩)).trans
          ((ihl y hy v hvb hvr hsy' hpc).2.2 E hE)).trans
          (haltedReachSet_le_of_const (s := ⟨k + _, v⟩) (s₁ := ⟨pc, v⟩)
            fun _ => stepRandResizable_jump (s := ⟨k + _, v⟩) hback)).trans hhc).trans
      ((hhb E hE).trans (haltedReachSet_le_of_const (s := ⟨pc, x⟩) (s₁ := ⟨k, x⟩) hstep))⟩

private theorem rMultiPred_atom {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₀ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c₀ : RCode (wordBasis isExact) r} {x₀ : RData r} {P₀ : RData r → Prop}
    (hrf : c₀.IsRandFree) (hmb : rMaxConstBits c₀ ≤ maxBits)
    (heq : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₀ =
      compileRCodeMulti isExact (oversampleCap C a) c₀)
    (hd : RDemonicExec w₁ S_peak c₀ x₀ T₀ P₀) (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₀).rename f)
      x P₀ ((randMultiStepFactor C a maxBits * T₀ : ℕ) : ℝ≥0∞) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  have hFop : multiStepFactor cap maxBits ≤ F := le_max_left _ _
  rw [heq]
  have hmul : multiStepFactor cap (rMaxConstBits c₀) * T₀ ≤ F * T₀ :=
    Nat.mul_le_mul_right T₀
      ((show multiStepFactor cap (rMaxConstBits c₀) ≤ multiStepFactor cap maxBits by
        dsimp [multiStepFactor]
        nlinarith).trans hFop)
  have hren : RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      ((compileRCodeMulti isExact cap c₀).rename f) x (F * T₀)
      (fun v => ∃ y, P₀ y ∧ v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j) :=
    ((compileRCodeMulti_exec hw₂ (cap_mul_le hC) hfitEnd hrf hr hd).rename hf).mono hmul <| by
      rintro v ⟨u, ⟨y, hpy, hry, hmu⟩, hv⟩
      subst hv
      exact ⟨y, hpy, hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩
  exact fun {p pc} hp => rSimPred_of_demonic (Rel := fun y v => v.Bounded w₂ ∧
    RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j) (P := P₀) hren hp

private theorem rMultiPred_seq {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n T₁ T₂ : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n}
    (c₁ c₂ : RCode (wordBasis isExact) r) {Q₀ P₀ : RData r → Prop} {x : RData n}
    (h₁ : RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₁).rename f)
      x Q₀ ((randMultiStepFactor C a maxBits * T₁ : ℕ) : ℝ≥0∞))
    (h₂ : ∀ y, Q₀ y → ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (u.comap f) →
      RSimPred w₂ (base + packedWords S_peak w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) c₂).rename f)
        u P₀ ((randMultiStepFactor C a maxBits * T₂ : ℕ) : ℝ≥0∞)) :
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.seq c₁ c₂)).rename f)
      x P₀ ((randMultiStepFactor C a maxBits * (T₁ + T₂) : ℕ) : ℝ≥0∞) := by
  intro p pc hpc
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  rw [compileRCodeMultiWithRand_seq, RCode.rename] at hpc ⊢
  obtain ⟨hs₁, he₁, hh₁⟩ := h₁ hpc.append_left
  let tr (u v : RData n) (z : RData r) (hum : ∀ j < base, u.mem j = x.mem j)
      (hvb : v.Bounded w₂) (hvr : RMultiRel r D base w₁ w₂ z (v.comap f))
      (hvm : ∀ j < base, v.mem j = u.mem j) :
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ z (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j :=
    ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
  refine ⟨fun T_hor hct => hs₁ T_hor fun y hy u ⟨hub, hur, hum⟩ =>
      (h₂ y hy u hub hur hpc.seq_right).1 T_hor fun z hz v ⟨hvb, hvr, hvm⟩ => by
        simpa [RCode.size, Nat.add_assoc] using hct z hz v (tr u v z hum hvb hvr hvm),
    fun N => (he₁ N).trans <| by
      have hlift : (⨆ y, ⨆ (_ : Q₀ y), ⨆ u, ⨆ (_ : u.Bounded w₂ ∧
          RMultiRel r D base w₁ w₂ y (u.comap f) ∧ ∀ j < base, u.mem j = x.mem j),
          supExpectedStepsWithin w₂ p N (.running ⟨pc + ((compileRCodeMultiWithRand isExact cap
            (rMultiRand C a) c₁).rename f).size, u⟩)) ≤ ((F * T₂ : ℕ) : ℝ≥0∞) +
          ⨆ z, ⨆ (_ : P₀ z), ⨆ v, ⨆ (_ : v.Bounded w₂ ∧
            RMultiRel r D base w₁ w₂ z (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j),
            supExpectedStepsWithin w₂ p N (.running ⟨pc + (RCode.seq
              ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c₁).rename f)
              ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c₂).rename f)).size, v⟩) :=
        iSup₂_le fun y hy => iSup₂_le fun u ⟨hub, hur, hum⟩ =>
          (h₂ y hy u hub hur hpc.seq_right).2.1 N |>.trans
            (add_le_add le_rfl (iSup₂_le fun z hz => iSup₂_le fun v ⟨hvb, hvr, hvm⟩ =>
              le_iSup₂_of_le (α := ℝ≥0∞) z hz (le_iSup₂_of_le (α := ℝ≥0∞) v
                (tr u v z hum hvb hvr hvm) (by rw [RCode.size, Nat.add_assoc]))))
      exact (add_le_add le_rfl hlift).trans_eq (by push_cast; ring),
    fun E hE => (le_iInf₂ fun y hy => le_iInf₂ fun u ⟨hub, hur, hum⟩ =>
      le_trans (le_iInf₂ fun z hz => le_iInf₂ fun v ⟨hvb, hvr, hvm⟩ =>
        iInf₂_le_of_le z hz (iInf₂_le_of_le v (tr u v z hum hvb hvr hvm)
          (by simp only [RCode.size, Nat.add_assoc, le_rfl])))
        ((h₂ y hy u hub hur hpc.seq_right).2.2 E hE)).trans (hh₁ E hE)⟩

private theorem rMultiPred_loopExit {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n}
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r)
    {x₀ : RData r} {P₀ : RData r → Prop} (hL : x₀.frontier ≤ S_peak)
    (hc : if isU then cond.Holds x₀.toData else ¬cond.Holds x₀.toData) (hp_y : P₀ x₀)
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    let D := 3 * oversampleCap C a
    let k := if isU then 1 else 2
    RSimPred w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a isU cond body).rename f) x P₀
      ((randMultiStepFactor C a maxBits * k - (6 * D + 5) : ℕ) : ℝ≥0∞) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hfr : x.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  let P_out (v : RData n) : Prop :=
    ∃ y, P₀ y ∧ v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact fun {p pc} hp => rSimPred_of_demonic ((RDemonicExec.loop_exit
      (c := (Cond.eq (Fin.castAdd 1 (multiCondReg r D)) (Fin.castAdd 1 (multiOneReg r D))).rename f)
      (P := P_out) hfr (by
        change x.regs _ ≠ x.regs _
        exact fun he => mt hsy.2.mp hc (he.trans hsy.1))
      ⟨x₀, hp_y, hxb, hr, fun _ _ => rfl⟩).mono (show 2 ≤ F * 2 - sC by omega) fun _ h => h) hp
  | true =>
    simp only [↓reduceIte] at hc ⊢
    exact fun {p pc} hp => rSimPred_of_demonic ((RDemonicExec.loopUntil_exit
      (c := (Cond.eq (Fin.castAdd 1 (multiCondReg r D)) (Fin.castAdd 1 (multiOneReg r D))).rename f)
      (P := P_out) hfr (by
        change x.regs _ = x.regs _
        exact (hsy.2.mpr hc).trans hsy.1.symm)
      ⟨x₀, hp_y, hxb, hr, fun _ _ => rfl⟩).mono (show 1 ≤ F * 1 - sC by omega) fun _ h => h) hp

private theorem rMulti_rSimPred {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} (hbits : rMaxConstBits c ≤ maxBits)
    {src : RData r} {T : ℕ} {P : RData r → Prop} (h : RDemonicExec w₁ S_peak c src T P) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let Lp := base + packedWords S_peak w₁ w₂
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
      RSimPred w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename
        f)
        x P ((F * T : ℕ) : ℝ≥0∞)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RMultiLoopSynced r D cond src (x.comap f) →
        RSimPred w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
          x P ((F * T - sC : ℕ) : ℝ≥0∞)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set Lp := base + packedWords S_peak w₁ w₂
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : sC + 2 ≤ F := randMultiStepFactor_ge_cond C a maxBits
  have hFrand : multiRandExpectedSteps C a ≤ F := le_max_right _ _
  have hfr_of {y : RData r} {u : RData n} (hy : y.frontier ≤ S_peak)
      (hru : RMultiRel r D base w₁ w₂ y (u.comap f)) : u.frontier ≤ Lp :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  induction h with
  | skip hL hp =>
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_skip, RCode.rename]
      exact rSimPred_of_demonic (.skip (hfr_of hL hr) ⟨_, hp, hxb, hr, fun _ _ => rfl⟩),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @op o x₀ y₀ P₀ hL he hp =>
    exact ⟨rMultiPred_atom hf hw₂ hC hfitEnd trivial hbits
      (compileRCodeMultiWithRand_op _ _ _ _) (.op hL he hp),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @grow dst x₀ P₀ hL hfit hp =>
    exact ⟨rMultiPred_atom hf hw₂ hC hfitEnd trivial (Nat.zero_le _)
      (compileRCodeMultiWithRand_grow _ _ _ _) (.grow hL hfit hp),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @shrink x₀ P₀ hL hk hp =>
    exact ⟨rMultiPred_atom hf hw₂ hC hfitEnd trivial (Nat.zero_le _)
      (compileRCodeMultiWithRand_shrink _ _ _) (.shrink hL hk hp),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @rand d s x₀ P₀ hL hfit hp =>
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_rand, Nat.mul_one]
      exact rSim_to_rSimPred (rSim_mono
        (rMulti_rand_rSim hf hw₂ hC d s hxb (hfr_of hL hr) hr) (by exact_mod_cast hFrand)
        fun _ _ _ h => h) fun y hy => by
          supp_cases hy with ⟨k, _, rfl⟩
          exact hp k.val (Nat.le_of_lt_succ k.isLt),
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @seq c₁ c₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun x hxb hr => rMultiPred_seq c₁ c₂
      ((ih₁ (le_trans (le_max_left _ _) hbits)).1 x hxb hr)
      fun y hy => (ih₂ y hy (le_trans (le_max_right _ _) hbits)).1,
      fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos cond pos neg _ _ _ hc hb ih =>
    exact ⟨rMultiPred_branch hf hw₂ true cond pos neg hb.frontier_le hc
      (ih (le_trans (le_max_left _ _) hbits)).1, fun u _ _ heq => by cases u <;> cases heq⟩
  | @branch_neg cond pos neg _ _ _ hc hb ih =>
    exact ⟨rMultiPred_branch hf hw₂ false cond pos neg hb.frontier_le hc
      (ih (le_trans (le_max_right _ _) hbits)).1, fun u _ _ heq => by cases u <;> cases heq⟩
  | @loop_exit cond body x₀ P₀ hL hc hp_y =>
    have hin := rMultiPred_loopExit (C := C) (a := a) (base := base) (w₁ := w₁) (w₂ := w₂)
      (maxBits := maxBits) (f := f) false cond body hL hc hp_y
    exact ⟨rMultiPred_loopPre hf hw₂ false cond body hL (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin
      · cases heq⟩
  | @loopUntil_exit cond body x₀ P₀ hL hc hp_y =>
    have hin := rMultiPred_loopExit (C := C) (a := a) (base := base) (w₁ := w₁) (w₂ := w₂)
      (maxBits := maxBits) (f := f) true cond body hL hc hp_y
    exact ⟨rMultiPred_loopPre hf hw₂ true cond body hL (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin⟩
  | @loop_iter cond body _ _ _ _ _ hc hb hl ihb ihl =>
    have hin := rMultiPred_loopIter hf hw₂ false cond body hb.frontier_le
      (fun y hy => (hl y hy).frontier_le) hc (ihb hbits).1 fun y hy =>
        (ihl y hy hbits).2 false cond body rfl
    exact ⟨rMultiPred_loopPre hf hw₂ false cond body hb.frontier_le (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin
      · cases heq⟩
  | @loopUntil_iter cond body _ _ _ _ _ hc hb hl ihb ihl =>
    have hin := rMultiPred_loopIter hf hw₂ true cond body hb.frontier_le
      (fun y hy => (hl y hy).frontier_le) hc (ihb hbits).1 fun y hy =>
        (ihl y hy hbits).2 true cond body rfl
    exact ⟨rMultiPred_loopPre hf hw₂ true cond body hb.frontier_le (by omega) hin, by
      rintro ⟨⟩ _ _ heq
      · cases heq
      · obtain ⟨rfl, rfl⟩ := heq
        exact hin⟩
  | @mono c₀ x₀ T₁' T₂' Q' P' _ hT hPQ ih =>
    have hmp {s : ℕ} {c' : RCode .exact n} {x : RData n}
        (hm : RSimPred w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j) c' x Q' ((F * T₁' - s : ℕ) : ℝ≥0∞)) :
        RSimPred w₂ Lp (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j) c' x P' ((F * T₂' - s : ℕ) : ℝ≥0∞) := fun hp => by
      obtain ⟨hs, he, hh⟩ := hm hp
      exact ⟨fun T_hor hct => hs T_hor fun y hy => hct y (hPQ y hy),
        fun N => (he N).trans (add_le_add (by
          exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left F hT) s)
          (iSup₂_le fun y hy => le_iSup₂_of_le y (hPQ y hy) le_rfl)),
        fun E hE => (le_iInf₂ fun y hy => iInf₂_le_of_le y (hPQ y hy) le_rfl).trans (hh E hE)⟩
    exact ⟨fun x hxb hr => hmp (s := 0) ((ih hbits).1 x hxb hr),
      fun isU cond body heq x hxb hr hsy =>
        hmp (s := sC) ((ih hbits).2 isU cond body heq x hxb hr hsy)⟩

private theorem rSingleRel_set {r base w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {d s : Fin r}
    {x₀ : RData r} {t : RData (rSingleRegs r)} (hr : RSingleRel r base w₁ w₂ x₀ t)
    (hfit : Fits w₁ (x₀.regs s)) (v : ℕ) (hv : v ≤ x₀.regs s) :
    RSingleRel r base w₁ w₂ (x₀.set d v) (t.set (Fin.castAdd 3 (singleReg r d)) v) := by
  have hv1 : Fits w₁ v := hfit.of_le hv
  refine ⟨hr.src_bounded.set hv1, hr.tgt_bounded.set (hv1.mono hle), ?_, hr.frontier_eq, ?_⟩
  · have hcm : (t.set (Fin.castAdd 3 (singleReg r d)) v).toData.comap (Fin.castAdd 3) =
        (t.toData.comap (Fin.castAdd 3)).set (singleReg r d) v := by
      ext i
      · change Function.update t.regs (Fin.castAdd 3 (singleReg r d)) v (Fin.castAdd 3 i) =
          Function.update (fun j => t.regs (Fin.castAdd 3 j)) (singleReg r d) v i
        rcases eq_or_ne i (singleReg r d) with rfl | hne
        · simp
        · rw [Function.update_of_ne hne, Function.update_of_ne fun he =>
            hne (Fin.castAdd_injective _ _ he)]
      · rfl
    rw [hcm]
    exact singleRel_set hle hr.data_rel d hv1
  · change Function.update t.regs _ v (rSingleSizeReg r) = x₀.frontier
    rw [Function.update_of_ne fun he => by
      have := congrArg Fin.val he
      simp [singleReg, singleRegs] at this
      omega]
    exact hr.size_eq

private theorem rSingle_cond_iff {r base w₁ w₂ n : ℕ} {f : Fin (rSingleRegs r) → Fin n}
    (cond : Cond r) {y : RData r} {u : RData n} (hru : RSingleRel r base w₁ w₂ y (u.comap f)) :
    ((cond.rename (Fin.castAdd 3 ∘ singleReg r)).rename f).Holds u.toData ↔ cond.Holds y.toData :=
      by
  have hre (i : Fin r) : u.toData.regs (f (Fin.castAdd 3 (singleReg r i))) = y.toData.regs i :=
    hru.data_rel.reg_eq i
  cases cond <;> simp only [Cond.rename, Cond.Holds, Function.comp_apply, hre]

private theorem rSingle_of_demonic {isExact : Bool} {r base L_pk S_out k w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (hf : f.Injective) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hSo : L_pk ≤ S_out) (hfitO : Fits w₂ (base + packedWords S_out w₁ w₂))
    {c₀ : RCode (wordBasis isExact) r} {x₀ y₀ : RData r}
    (hd : RDemonicExec w₁ L_pk c₀ x₀ k (· = y₀)) {x : RData n} (hxb : x.Bounded w₂)
    (hr : RSingleRel r base w₁ w₂ x₀ (x.comap f)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c₀).rename f) x (PMF.pure y₀)
      (rSingleStepFactor * (k : ℝ≥0∞)) := by
  have hSo' : base + packedWords L_pk w₁ w₂ ≤ base + packedWords S_out w₁ w₂ :=
    Nat.add_le_add_left (packedWords_mono hSo le_rfl) base
  have hex := compileRCodeSingleWithRand_exec (rSingleRandCode r) hw₂ hle (hfitO.of_le hSo')
    (fun _ d s x₁ t₁ Q hrt hx₁ hfit₁ hQ => by
      dsimp only [rSingleRandCode]
      have hfr1 : t₁.frontier ≤ base + packedWords L_pk w₁ w₂ :=
        hrt.frontier_eq.trans_le (Nat.add_le_add_left (packedWords_mono hx₁ le_rfl) base)
      have hreg1 : t₁.regs (Fin.castAdd 3 (singleReg r s)) = x₁.regs s := hrt.data_rel.reg_eq s
      exact (RDemonicExec.rand hfr1 (hreg1 ▸ hfit₁.mono hle) fun v hv =>
        ⟨x₁.set d v, hQ v (hreg1 ▸ hv), rSingleRel_set hle hrt hfit₁ v (hreg1 ▸ hv),
          fun _ _ => rfl⟩).mono (by norm_num [rSingleStepFactor]) fun _ h => h) hr hd
  have hs : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c₀).rename f) x (PMF.pure y₀)
      ((rSingleStepFactor * k : ℕ) : ℝ≥0∞) :=
    rSim_of_demonic (((hex.mono_peak hSo').rename hf).mono le_rfl <| by
      rintro v ⟨u, ⟨_, rfl, hry, hmu⟩, hv⟩
      subst hv
      exact ⟨hry.tgt_bounded.extend hf hxb, by rwa [RData.comap_extend hf], hmu⟩)
  exact fun {p pc} hp => by simpa only [Nat.cast_mul] using hs hp

private theorem rSingle_loopIter {isExact : Bool} {r base S_out w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (isU : Bool) (cond : Cond r)
    (body : RCode (wordBasis isExact) r) {x₀ : RData r} {μ₁ : PMF (RData r)}
    {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hx₀ : x₀.frontier ≤ S_out) (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    {x : RData n} (hr : RSingleRel r base w₁ w₂ x₀ (x.comap f))
    (hb : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) body).rename f) x μ₁
      (rSingleStepFactor * T₁))
    (hl : ∀ y ∈ μ₁.support, ∀ u, u.Bounded w₂ → RSingleRel r base w₁ w₂ y (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
          (if isU then .loopUntil cond body else .loop cond body)).rename f) u (μ₂ y)
        (rSingleStepFactor * T₂ y)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
        (if isU then .loopUntil cond body else .loop cond body)).rename f) x (μ₁.bind μ₂)
      (rSingleStepFactor * (T₁ + 2 + ∑' y, μ₁ y * T₂ y)) := by
  have hent : ((compileRCodeSingleWithRand isExact (rSingleRandCode r)
      (if isU then .loopUntil cond body else .loop cond body)).rename f).Enters x
      ((compileRCodeSingleWithRand isExact (rSingleRandCode r) body).rename f) := by
    cases isU with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, compileRCodeSingleWithRand_loop,
        RCode.rename] at hc ⊢
      exact .loop ((rSingle_cond_iff cond hr).mpr hc)
    | true =>
      simp only [↓reduceIte, compileRCodeSingleWithRand_loopUntil, RCode.rename] at hc ⊢
      exact .loopUntil (mt (rSingle_cond_iff cond hr).mp hc)
  exact fun {p pc} hp => rSim_mono (rSim_loop_enter
    (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hent
    (fun y hy u ⟨_, hur, _⟩ =>
      hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base)
    hb fun y hy u ⟨hub, hur, hum⟩ =>
      rSim_mono (hl y hy u hub hur) le_rfl fun _ _ _ ⟨hvb, hvr, hvm⟩ =>
        ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
    (by
      rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
      exact add_le_add (add_le_add le_rfl (by norm_num [rSingleStepFactor]))
        (tsum_le_tsum fun _ => by rw [mul_left_comm]))
    (fun _ _ _ h => h) hp

private theorem rSingle_rSim {isExact : Bool} {r base S_peak w₁ w₂ n : ℕ}
    {f : Fin (rSingleRegs r) → Fin n} (hf : f.Injective) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞} (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    ∀ x, x.Bounded w₂ → RSingleRel r base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename f)
        x μ (rSingleStepFactor * T) := by
  have hfr_of {S' : ℕ} {y : RData r} {u : RData n} (hy : y.frontier ≤ S')
      (hru : RSingleRel r base w₁ w₂ y (u.comap f)) : u.frontier ≤ base + packedWords S' w₁ w₂ :=
    hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hy le_rfl) base
  suffices hgen : ∀ (S_out : ℕ), S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      ∀ x, x.Bounded w₂ → RSingleRel r base w₁ w₂ src (x.comap f) →
        RSim w₂ (base + packedWords S_out w₁ w₂)
          (fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
            ∀ j < base, v.mem j = x.mem j)
          ((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename f) x μ
          (rSingleStepFactor * T) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    exact fun _ hSo hfitO _ hxb hr => rSingle_of_demonic hf hw₂ hle hSo hfitO hd hxb hr
  | @rand _ d s x₀ hL hfit =>
    intro S_out hSo _ x hxb hr
    rw [compileRCodeSingleWithRand_rand, rSingleRandCode, RCode.rename]
    have hreg : x.regs (f (Fin.castAdd 3 (singleReg r s))) = x₀.regs s := hr.data_rel.reg_eq s
    intro p pc hp
    refine rSim_rand_step (d := d) (s := s) (d' := f (Fin.castAdd 3 (singleReg r d)))
      (s' := f (Fin.castAdd 3 (singleReg r s))) (T := (rSingleStepFactor : ℝ≥0∞) * 1)
      (Rel := fun y v => v.Bounded w₂ ∧
        RSingleRel r base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (hfr_of (hL.trans hSo) hr) hreg (hreg ▸ hfit.mono hle)
      (by norm_num [rSingleStepFactor]) (fun k => ?_) hp
    refine ⟨hxb.set ((hfit.of_le (Nat.le_of_lt_succ k.isLt)).mono hle), ?_, fun _ _ => rfl⟩
    have hcm : (x.set (f (Fin.castAdd 3 (singleReg r d))) k.val).comap f =
        (x.comap f).set (Fin.castAdd 3 (singleReg r d)) k.val := by
      ext i
      · simp [RData.comap, RData.set, Function.update, hf.eq_iff]
      · rfl
      · rfl
    rw [hcm]
    exact rSingleRel_set hle hr hfit k.val (Nat.le_of_lt_succ k.isLt)
  | mono _ hT ih =>
    intro S_out hSo hfitO x hxb hr
    exact rSim_mono (ih S_out hSo hfitO x hxb hr) (mul_le_mul_right hT _) fun _ _ _ h => h
  | mono_peak hL _ ih =>
    intro S_out hSo hfitO
    exact ih S_out (hL.trans hSo) hfitO
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_seq, RCode.rename]
    refine rSim_mono (rSim_seq (ih₁ S_out hSo hfitO x hxb hr) fun y hy u ⟨hub, hur, hum⟩ =>
      rSim_mono (ih₂ y hy S_out hSo hfitO u hub hur) le_rfl
        fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
      (le_of_eq (by
        rw [mul_add, ← ENNReal.tsum_mul_left]
        exact congrArg _ (tsum_congr fun y => mul_left_comm _ _ _)))
      fun _ _ _ h => h
  | branch_pos hc hb ih =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_branch, RCode.rename]
    exact rSim_mono (rSim_branch_pos (hfr_of (hb.frontier_le.trans hSo) hr)
        ((rSingle_cond_iff _ hr).mpr hc) (ih S_out hSo hfitO x hxb hr))
      (by rw [mul_add, mul_one]; exact add_le_add le_rfl (by norm_num [rSingleStepFactor]))
      fun _ _ _ h => h
  | branch_neg hc hb ih =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_branch, RCode.rename]
    exact rSim_mono (rSim_branch_neg (hfr_of (hb.frontier_le.trans hSo) hr)
        (mt (rSingle_cond_iff _ hr).mp hc) (ih S_out hSo hfitO x hxb hr))
      (by rw [mul_add]; exact add_le_add le_rfl (by norm_num [rSingleStepFactor])) fun _ _ _ h => h
  | @loop_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO x hxb hr => rSingle_loopIter false cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc hr
      (ihb S_out hSo hfitO x hxb hr) fun y hy => ihl y hy S_out hSo hfitO
  | @loopUntil_iter _ cond body _ _ _ _ _ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO x hxb hr => rSingle_loopIter true cond body
      (hb.frontier_le.trans hSo) (fun y hy => (hl y hy).frontier_le.trans hSo) hc hr
      (ihb S_out hSo hfitO x hxb hr) fun y hy => ihl y hy S_out hSo hfitO
  | @loop_geometric L_pk cond body I Q μ_body T_body B_body p_exit x₁ hp_pos hp_top hb hB hinv
      hp_exit hfr hx ihb =>
    intro S_out hSo hfitO x hxb hr
    rw [compileRCodeSingleWithRand_loop, RCode.rename]
    refine rSim_mono (rSim_loop_geometric hp_pos hp_top
      (RelS := fun y v => v.Bounded w₂ ∧ RSingleRel r base w₁ w₂ y (v.comap f) ∧
        (∀ j < base, v.mem j = x.mem j) ∧ y.frontier ≤ L_pk)
      (fun z u ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, hfr_of (h4.trans hSo) h2, rSingle_cond_iff _ h2⟩)
      hinv hp_exit
      (fun z hi hc u ⟨hub, hur, hum, _⟩ => rSim_mono (ihb z hi hc S_out hSo hfitO u hub hur)
        (mul_le_mul_right (hB z hi hc) _) fun y hy v ⟨hvb, hvr, hvm⟩ =>
          ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj), (hb z hi hc).post_frontier_le y hy⟩)
      hx ⟨hxb, hr, fun _ _ => rfl, hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le)
        (fun ⟨hc, hq⟩ => hfr _ hc hq)⟩) ?_ fun _ _ _ h => h
    simp_rw [ENNReal.div_eq_inv_mul, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ac_rfl)) ?_) (by norm_num [rSingleStepFactor])
    rw [mul_left_comm]
    exact mul_le_mul_right (by norm_num [rSingleStepFactor]) _

private theorem rMulti_bodyCond {isExact : Bool} {C a r base S_out w₁ w₂ n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (cond : Cond r) (body : RCode (wordBasis isExact) r) {x : RData n} {μ₁ : PMF (RData r)}
    {T₁ : ℝ≥0∞} {mem₀ : ℕ → ℕ} (hmem : ∀ j < base, x.mem j = mem₀ j)
    (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hb : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f) x μ₁
        T₁) :
    let D := 3 * oversampleCap C a
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x μ₁ (T₁ + (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  have hst : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x (μ₁.bind PMF.pure) (T₁ + ∑' y, μ₁ y * (6 * D + 5 : ℕ)) :=
    rSim_seq hb fun y hy v ⟨hvb, hvr, hvm⟩ =>
      rSim_mono (rMulti_cond_rSim hf hw₂ cond hvb
        (hvr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base) hvr)
        le_rfl fun _ _ w ⟨hw_eq, hwb, hwr, hws, hwm⟩ =>
          hw_eq ▸ ⟨hwb, hwr, hws, fun j hj => (hwm j hj).trans ((hvm j hj).trans (hmem j hj))⟩
  rw [PMF.bind_pure, ENNReal.tsum_mul_right, μ₁.tsum_coe, one_mul] at hst
  exact fun {p pc} hp => hst hp

private theorem rMulti_branch {isExact : Bool} {C a r base S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (takePos : Bool) (cond : Cond r) (pos neg : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μb : PMF (RData r)} {Tb : ℝ≥0∞} (hx₀ : x₀.frontier ≤ S_out)
    (hc : if takePos then cond.Holds x₀.toData else ¬cond.Holds x₀.toData)
    (ih : ∀ u, u.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
          (if takePos then pos else neg)).rename f) u μb
            ((randMultiStepFactor C a maxBits : ℝ≥0∞) * Tb))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f)) :
    let step : ℝ≥0∞ := if takePos then 1 else 2
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
        (.branch cond pos neg)).rename f) x μb
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (Tb + step)) :=
    fun {p pc} hp => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ F := by exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  rw [compileRCodeMultiWithRand_branch, RCode.rename, RCode.rename] at hp ⊢
  dsimp only [Cond.rename] at hp ⊢
  let step : ℝ≥0∞ := if takePos then 1 else 2
  have hseq : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base,
        v.mem j = x.mem j)
      (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f |>.seq
        (.branch (.eq (f (Fin.castAdd 1 (multiCondReg r D))) (f (Fin.castAdd 1 (multiOneReg r D))))
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) pos).rename f)
          ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) neg).rename f)))
      x ((PMF.pure x₀).bind fun _ => μb) ((sC : ℝ≥0∞) + ∑' _,
        (PMF.pure x₀) _ * ((F : ℝ≥0∞) * Tb + step)) :=
    rSim_seq (rMulti_cond_rSim hf hw₂ cond hxb
      (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hr)
      fun _ _ u ⟨hu_eq, hub, hur, ⟨hone, hcond⟩, hum⟩ {p' pc'} hp' => by
        subst hu_eq
        have hfr_u := hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
        cases takePos with
        | true =>
          dsimp only [↓reduceIte, step] at hc ⊢
          exact rSim_mono (rSim_branch_pos
              (neg := (compileRCodeMultiWithRand isExact (oversampleCap C a)
            (rMultiRand C a) neg).rename f) hfr_u
            (by change u.regs _ = u.regs _; exact (hcond.mpr hc).trans hone.symm) (ih u hub hur))
            le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) hp'
        | false =>
          dsimp only [Bool.false_eq_true, ↓reduceIte, step] at hc ⊢
          exact rSim_mono (rSim_branch_neg
              (pos := (compileRCodeMultiWithRand isExact (oversampleCap C a)
            (rMultiRand C a) pos).rename f) hfr_u
            (by change u.regs _ ≠ u.regs _; exact fun he => mt hcond.mp hc (he.trans hone))
              (ih u hub hur))
            le_rfl (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) hp'
  rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul] at hseq
  refine rSim_mono hseq ?_ (fun _ _ _ h => h) hp
  rw [mul_add, ← add_assoc, add_comm (sC : ℝ≥0∞), add_assoc]
  refine add_le_add le_rfl ?_
  cases takePos with
  | true =>
    simp only [↓reduceIte, mul_one]
    exact (add_le_add le_rfl one_le_two).trans hFcond
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hFcond.trans (by rw [← one_add_one_eq_two, mul_add, mul_one]; exact le_self_add)

private theorem rMulti_loopIter {isExact : Bool} {C a r base S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μ₁ : PMF (RData r)} {μ₂ : RData r → PMF (RData r)} {T₁ : ℝ≥0∞} {T₂ : RData r → ℝ≥0∞}
    (hx₀ : x₀.frontier ≤ S_out) (hpost : ∀ y ∈ μ₁.support, y.frontier ≤ S_out)
    (hc : if isU then ¬cond.Holds x₀.toData else cond.Holds x₀.toData)
    (ihb : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        x μ₁ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₁))
    (ihl : ∀ y ∈ μ₁.support, ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (u.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond y (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun z v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) u (μ₂ y)
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₂ y - (6 * (3 * oversampleCap C a) + 5 : ℕ)))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a isU cond body).rename f) x (μ₁.bind μ₂)
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * (T₁ + 2 + ∑' y, μ₁ y * T₂ y) -
        (6 * (3 * oversampleCap C a) + 5 : ℕ)) := fun {p pc} hp => by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hstep : RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        RMultiLoopSynced r D cond y (v.comap f) ∧ ∀ j < base, v.mem j = x.mem j)
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f))
      x μ₁ ((F : ℝ≥0∞) * T₁ + (6 * D + 5 : ℕ)) :=
    rMulti_bodyCond hf hw₂ cond body (fun _ _ => rfl) hpost (ihb x hxb hr)
  have hent : ((rMultiLoopCode C a isU cond body).rename f).Enters x
      (((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f).seq
        (((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1)).rename f)) := by
    cases isU with
    | false => exact .loop ((hsy.2.mpr hc).trans hsy.1.symm)
    | true => exact .loopUntil (fun he => mt hsy.2.mp hc (he.trans hsy.1))
  refine rSim_mono (rSim_loop_enter
    (hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base) hent
    (fun y hy u ⟨_, hur, _, _⟩ => hur.frontier_eq ▸ Nat.add_le_add_left
      (packedWords_mono (hpost y hy) le_rfl) base)
    hstep fun y hy u ⟨hub, hur, hsy', hum⟩ => rSim_mono (ihl y hy u hub hur hsy') le_rfl
      fun _ _ v ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => (h3 j hj).trans (hum j hj)⟩) ?_
    (fun _ _ _ h => h) hp
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  simp only [mul_add, ← ENNReal.tsum_mul_left]
  have hsum : (∑' y, μ₁ y * ((F : ℝ≥0∞) * T₂ y - sC)) ≤ ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) :=
    tsum_le_tsum fun y => (mul_le_mul_right tsub_le_self _).trans_eq (mul_left_comm _ _ _)
  calc (F : ℝ≥0∞) * T₁ + sC + 2 + (∑' y, μ₁ y * ((F : ℝ≥0∞) * T₂ y - sC)) + sC
      ≤ (F : ℝ≥0∞) * T₁ + ((sC + 2) + sC) + ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) := by
        rw [add_right_comm _ _ (sC : ℝ≥0∞)]
        refine add_le_add ?_ hsum
        rw [add_assoc ((F : ℝ≥0∞) * T₁), add_assoc ((F : ℝ≥0∞) * T₁)]
    _ ≤ (F : ℝ≥0∞) * T₁ + (F : ℝ≥0∞) * 2 + ∑' y, (F : ℝ≥0∞) * (μ₁ y * T₂ y) :=
        add_le_add (add_le_add le_rfl (by exact_mod_cast (show sC + 2 + sC ≤ F * 2 by
          have := randMultiStepFactor_ge_cond C a maxBits; omega))) le_rfl

private theorem rMulti_loopPre {isExact : Bool} {C a r base S' w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (isU : Bool) (cond : Cond r) (body : RCode (wordBasis isExact) r) {x₀ : RData r}
    {μ₀ : PMF (RData r)} {T₀ : ℝ≥0∞} (hx₀ : x₀.frontier ≤ S')
    (hge : ((6 * (3 * oversampleCap C a) + 5 : ℕ) : ℝ≥0∞) ≤
      (randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)
    (hin : ∀ x, x.Bounded w₂ → RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f) →
      RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f) →
      RSim w₂ (base + packedWords S' w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = x.mem j)
        ((rMultiLoopCode C a isU cond body).rename f) x μ₀
        ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ -
          (6 * (3 * oversampleCap C a) + 5 : ℕ))) :
    let D := 3 * oversampleCap C a
    let Lp := base + packedWords S' w₁ w₂
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact (oversampleCap C a)
        (rMultiRand C a) (if isU then .loopUntil cond body else .loop cond body)).rename f)
        x μ₀ ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀)) ∧
    (∀ isU' cond' body',
      (if isU then RCode.loopUntil cond body else .loop cond body) =
        (if isU' then .loopUntil cond' body' else .loop cond' body') →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ x₀ (x.comap f) →
        RMultiLoopSynced r D cond' x₀ (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU' cond' body').rename f) x μ₀
          ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T₀ - (6 * D + 5 : ℕ))) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  refine ⟨fun x hxb hr {p pc} hp => ?_, fun isU' cond' body' heq => by
    cases isU <;> cases isU' <;> cases heq
    · exact hin
    · exact hin⟩
  have hceq : compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a)
      (if isU then .loopUntil cond body else .loop cond body) =
      RCode.seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body) := by
    cases isU
    · exact compileRCodeMultiWithRand_loop ..
    · exact compileRCodeMultiWithRand_loopUntil ..
  rw [hceq] at hp ⊢
  have hfr : x.frontier ≤ base + packedWords S' w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx₀ le_rfl) base
  have hs : RSim w₂ (base + packedWords S' w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((RCode.seq ((RCode.ofCode (compileCondMulti r D cond)).rename (Fin.castAdd 1))
        (rMultiLoopCode C a isU cond body)).rename f) x ((PMF.pure x₀).bind fun _ => μ₀)
      ((sC : ℕ) + ∑' y, (PMF.pure x₀) y * ((F : ℝ≥0∞) * T₀ - sC)) :=
    rSim_seq (rMulti_cond_rSim hf hw₂ cond hxb hfr hr)
      fun _ _ u ⟨hu_eq, hub, hur, hsy, hum⟩ => by
        subst hu_eq
        exact rSim_mono (hin u hub hur hsy) le_rfl
          fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩
  rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, add_tsub_cancel_of_le hge] at hs
  exact hs hp

private theorem rMulti_loopGeometric {isExact : Bool} {C a r base L_pk S_out w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective) (hw₂ : 2 ≤ w₂)
    (cond : Cond r) (body : RCode (wordBasis isExact) r) {I Q : RData r → Prop}
    {μ_body : RData r → PMF (RData r)} {T_body : RData r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    {x₀ : RData r} (hSo : L_pk ≤ S_out) (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hpost : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, y.frontier ≤ L_pk)
    (hB : ∀ z, I z → cond.Holds z.toData → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z.toData → ∀ y ∈ (μ_body z).support, RLoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z.toData →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y.toData})
    (hx : RLoopStateInv cond I Q x₀) (hfr0 : x₀.frontier ≤ L_pk)
    (ihb : ∀ z, I z → cond.Holds z.toData → ∀ u, u.Bounded w₂ →
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z (u.comap f) →
      RSim w₂ (base + packedWords S_out w₁ w₂)
        (fun y v => v.Bounded w₂ ∧ RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y (v.comap f) ∧
          ∀ j < base, v.mem j = u.mem j)
        ((compileRCodeMultiWithRand isExact (oversampleCap C a) (rMultiRand C a) body).rename f)
        u (μ_body z) ((randMultiStepFactor C a maxBits : ℝ≥0∞) * T_body z))
    (x : RData n) (hxb : x.Bounded w₂)
    (hr : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ x₀ (x.comap f))
    (hsy : RMultiLoopSynced r (3 * oversampleCap C a) cond x₀ (x.comap f)) :
    let D := 3 * oversampleCap C a
    RSim w₂ (base + packedWords S_out w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
        ∀ j < base, v.mem j = x.mem j)
      ((rMultiLoopCode C a false cond body).rename f) x (loopExitRPMF cond μ_body x₀)
      ((randMultiStepFactor C a maxBits : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) -
        (6 * D + 5 : ℕ)) := by
  let D := 3 * oversampleCap C a
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) := by
    exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (by rw [← one_add_one_eq_two, mul_add, mul_one]; exact le_self_add)
  refine fun {p pc} hp => rSim_mono (rSim_loop_geometric hp_pos hp_top
    (cond' := (Cond.eq (Fin.castAdd 1 (multiCondReg r D))
      (Fin.castAdd 1 (multiOneReg r D))).rename f)
    (Rel := fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      ∀ j < base, v.mem j = x.mem j)
    (RelS := fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧
      RMultiLoopSynced r D cond y (v.comap f) ∧ (∀ j < base, v.mem j = x.mem j) ∧
      y.frontier ≤ L_pk)
    (fun z u ⟨h1, h2, ⟨ho, hc⟩, h4, h5⟩ => ⟨⟨h1, h2, h4⟩,
      h2.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (h5.trans hSo) le_rfl) base, by
        change u.regs _ = u.regs _ ↔ _
        exact ⟨fun he => hc.mp (he.trans ho), fun h => (hc.mpr h).trans ho.symm⟩⟩)
    hinv hp_exit
    (fun z hi hc u ⟨hub, hur, _, hum, _⟩ => rSim_mono
      (rMulti_bodyCond hf hw₂ cond body hum (fun y hy => (hpost z hi hc y hy).trans hSo)
        (ihb z hi hc u hub hur))
      (add_le_add (mul_le_mul_right (hB z hi hc) _) le_rfl)
      fun y hy v ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, hpost z hi hc y hy⟩)
    hx ⟨hxb, hr, hsy, fun _ _ => rfl, hfr0⟩) ?_ (fun _ _ _ h => h) hp
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
  calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
      = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
    _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
        add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2

private theorem rMulti_rSim_core {isExact : Bool} {C a r base S_peak w₁ w₂ maxBits n : ℕ}
    {f : Fin (rMultiRegs r (3 * oversampleCap C a)) → Fin n} (hf : f.Injective)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    (hbits : rMaxConstBits c ≤ maxBits) {src : RData r} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let D := 3 * cap
    let Lp := base + packedWords S_peak w₁ w₂
    let F := randMultiStepFactor C a maxBits
    let sC := 6 * D + 5
    let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
      v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
    (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
      RSim w₂ Lp (Rel x.mem) ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
        x μ ((F : ℝ≥0∞) * T)) ∧
    (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
      ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RMultiLoopSynced r D cond src (x.comap f) →
        RSim w₂ Lp (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
          x μ ((F : ℝ≥0∞) * T - sC)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set F := randMultiStepFactor C a maxBits
  set sC := 6 * D + 5
  let Rel (mem₀ : ℕ → ℕ) (y : RData r) (v : RData n) : Prop :=
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap f) ∧ ∀ j < base, v.mem j = mem₀ j
  have hFcond : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) := by
    exact_mod_cast randMultiStepFactor_ge_cond C a maxBits
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 :=
    hFcond.trans (le_mul_of_one_le_right zero_le one_le_two)
  have hge_loop (a b : ℝ≥0∞) : (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (a + 2 + b) := by
    rw [mul_add, mul_add]
    exact (le_self_add.trans hF2).trans (le_add_self.trans le_self_add)
  suffices hgen : ∀ (S_out : ℕ), S_peak ≤ S_out → Fits w₂ (base + packedWords S_out w₁ w₂) →
      let Lp' := base + packedWords S_out w₁ w₂
      (∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
        RSim w₂ Lp' (Rel x.mem)
          ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename f)
          x μ ((F : ℝ≥0∞) * T)) ∧
      (∀ isU cond body, c = (if isU then .loopUntil cond body else .loop cond body) →
        ∀ x, x.Bounded w₂ → RMultiRel r D base w₁ w₂ src (x.comap f) →
          RMultiLoopSynced r D cond src (x.comap f) →
          RSim w₂ Lp' (Rel x.mem) ((rMultiLoopCode C a isU cond body).rename f)
            x μ ((F : ℝ≥0∞) * T - sC)) from
    hgen S_peak le_rfl hfitEnd
  clear hfitEnd
  induction h with
  | of_demonicExec hd =>
    intro S_out hSo hfitO
    have hpred := rMulti_rSimPred hf hw₂ hC hfitO hbits (hd.mono_peak hSo)
    exact ⟨fun x hxb hr {p pc} hp => by
        simpa only [Nat.cast_mul] using rSimPred_to_rSim_pure (hpred.1 x hxb hr) hp,
      fun isU cond body heq x hxb hr hsy {p pc} hp => by
        simpa only [ENNReal.natCast_sub, Nat.cast_mul] using
          rSimPred_to_rSim_pure (hpred.2 isU cond body heq x hxb hr hsy) hp⟩
  | rand hL _ =>
    intro S_out hSo _
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_rand, mul_one]
      have hfr' := hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hL.trans hSo) le_rfl) _
      have hFr : (multiRandExpectedSteps C a : ℝ≥0∞) ≤ (F : ℝ≥0∞) := by
        exact_mod_cast le_max_right _ _
      exact fun {p pc} hp => rSim_mono (rMulti_rand_rSim hf hw₂ hC _ _ hxb hfr' hr)
        hFr (fun _ _ _ h => h) hp, fun u _ _ hc => by cases u <;> cases hc⟩
  | mono _ hT ih =>
    intro S_out hSo hfitO
    have hih := ih hbits S_out hSo hfitO
    exact ⟨fun x hxb hr => rSim_mono (hih.1 x hxb hr) (mul_le_mul_right hT _) fun _ _ _ h => h,
      fun isU cond body heq x hxb hr hsy => rSim_mono (hih.2 isU cond body heq x hxb hr hsy)
        (tsub_le_tsub_right (mul_le_mul_right hT _) _) fun _ _ _ h => h⟩
  | mono_peak hL _ ih => exact fun S_out hSo => ih hbits S_out (hL.trans hSo)
  | @seq _ _ _ _ μ₁ _ _ T₂ _ _ ih₁ ih₂ =>
    intro S_out hSo hfitO
    refine ⟨fun x hxb hr => by
      rw [compileRCodeMultiWithRand_seq, RCode.rename]
      exact fun {p pc} hp => rSim_mono (rSim_seq
        ((ih₁ (le_trans (le_max_left _ _) hbits) S_out hSo hfitO).1 x hxb hr)
        fun y hy u ⟨hub, hur, hum⟩ =>
          rSim_mono ((ih₂ y hy (le_trans (le_max_right _ _) hbits) S_out hSo hfitO).1 u hub hur)
            le_rfl fun _ _ _ ⟨hvb, hvr, hvm⟩ => ⟨hvb, hvr, fun j hj => (hvm j hj).trans (hum j hj)⟩)
        (le_of_eq (by
          rw [mul_add, ← ENNReal.tsum_mul_left]
          exact congrArg _ (tsum_congr fun y => mul_left_comm _ _ _)))
        (fun _ _ _ h => h) hp, fun u _ _ hc => by cases u <;> cases hc⟩
  | @branch_pos _ cond pos neg _ _ _ hc hb ih =>
    exact fun S_out hSo hfitO => ⟨rMulti_branch hf hw₂ true cond pos neg (hb.frontier_le.trans hSo)
      hc (ih (le_trans (le_max_left _ _) hbits) S_out hSo hfitO).1,
      fun u _ _ h => by cases u <;> cases h⟩
  | @branch_neg _ cond pos neg _ _ _ hc hb ih =>
    exact fun S_out hSo hfitO => ⟨rMulti_branch hf hw₂ false cond pos neg (hb.frontier_le.trans hSo)
      hc (ih (le_trans (le_max_right _ _) hbits) S_out hSo hfitO).1,
      fun u _ _ h => by cases u <;> cases h⟩
  | @loop_iter _ cond body _ μ₁ _ T₁ T₂ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO => rMulti_loopPre hf hw₂ false cond body (hb.frontier_le.trans hSo)
      (hge_loop T₁ _)
      (rMulti_loopIter hf hw₂ false cond body (hb.frontier_le.trans hSo)
        (fun y hy => (hl y hy).frontier_le.trans hSo) hc (ihb hbits S_out hSo hfitO).1
        fun y hy => (ihl y hy hbits S_out hSo hfitO).2 false cond body rfl)
  | @loopUntil_iter _ cond body _ μ₁ _ T₁ T₂ hc hb hl ihb ihl =>
    exact fun S_out hSo hfitO => rMulti_loopPre hf hw₂ true cond body (hb.frontier_le.trans hSo)
      (hge_loop T₁ _)
      (rMulti_loopIter hf hw₂ true cond body (hb.frontier_le.trans hSo)
        (fun y hy => (hl y hy).frontier_le.trans hSo) hc (ihb hbits S_out hSo hfitO).1
        fun y hy => (ihl y hy hbits S_out hSo hfitO).2 true cond body rfl)
  | @loop_geometric _ cond body _ _ _ _ B_body p_exit _ hp_pos hp_top hb hB hinv hp_exit hfr
      hx ihb =>
    intro S_out hSo hfitO
    have hfr0 := hx.elim (fun ⟨hc, hi⟩ => (hb _ hi hc).frontier_le) (fun ⟨hc, hq⟩ => hfr _ hc hq)
    have hinner := rMulti_loopGeometric hf hw₂ cond body hSo hp_pos hp_top
      (fun z hi hc => (hb z hi hc).post_frontier_le) hB hinv hp_exit hx hfr0
      (fun z hi hc => (ihb z hi hc hbits S_out hSo hfitO).1)
    exact rMulti_loopPre hf hw₂ false cond body (hfr0.trans hSo)
      (by
        change (sC : ℝ≥0∞) ≤ (F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2)
        rw [mul_add]
        exact (le_self_add.trans hF2).trans le_add_self) hinner

private theorem rBidir_lift_pack {r C w₂ Lp T : ℕ} {code : Code .exact (bidirRegs r C)}
    (hreg : IsRegOnlyCode code) {x : RData (rBidirRegs r C)} {y : Data (bidirRegs r C)}
    (hxb : x.Bounded w₂) (hfr : x.frontier ≤ Lp)
    (he : ExecWithin w₂ code (x.toData.comap (Fin.castAdd 3)) y T)
    (hyb : y.Bounded w₂) (hym : y.mem = x.mem) :
    let u : RData (rBidirRegs r C) := RData.extend (Fin.castAdd 3) ⟨y.regs, y.mem, x.frontier⟩ x
    RDemonicExec w₂ Lp ((RCode.ofCode code).rename (Fin.castAdd 3)) x T (· = u) ∧
      u.Bounded w₂ ∧ u.regs ⟨bidirRegs r C, by dsimp [rBidirRegs]; omega⟩ =
        x.regs ⟨bidirRegs r C, by dsimp [rBidirRegs]; omega⟩ := by
  have hinj := Fin.castAdd_injective (bidirRegs r C) 3
  have hd : RDemonicExec w₂ Lp (RCode.ofCode code) (x.comap (Fin.castAdd 3)) T
      (· = ⟨y.regs, y.mem, x.frontier⟩) :=
    .of_execBounded hfr (Nat.zero_le _) (.of_execWithin_regOnly hreg he)
  have hyr : (RData.mk y.regs y.mem x.frontier).Bounded w₂ :=
    ⟨hyb, hxb.2.1, fun a ha => hym ▸ hxb.2.2 a ha⟩
  refine ⟨hd.rename_eq hinj, hyr.extend hinj hxb,
    RData.extend_regs_of_forall_ne _ _ _ fun j hj => by
      have := congrArg Fin.val hj
      simp only [Fin.val_castAdd] at this
      exact absurd this (Nat.ne_of_lt j.isLt)⟩

private theorem compileRCodeRand_sim_grow {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) {c : RCode (wordBasis isExact) r}
    {src : RData r} {tgt t₁ : RData (rRandBidirRegs r C a)} {μ : PMF (RData r)} {T : ℝ≥0∞}
    (hfr0 : t₁.frontier ≤ base + packedWords S_peak w₁ w₂) (ht₁m : t₁.mem = tgt.mem)
    (ht₁b : t₁.Bounded w₂)
    (hrel₁ : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (t₁.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let cap := oversampleCap C a
    let D := 3 * cap
    RSim w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap (rBidirMultiMap r cap)) ∧
        ∀ addr < base, v.mem addr = tgt.mem addr)
      (((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
        (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
          (rBidirSingleMap r cap)).seq ((RCode.ofCode (packAllRegsCode r D)).rename
            (Fin.castAdd 3))))
      t₁ μ (rSingleStepFactor * T + (r * (13 * D + 25) : ℕ)) := by
  let cap := oversampleCap C a
  let D := 3 * cap
  have hszIdxS : rBidirSingleMap r cap (rSingleSizeReg r) =
      ⟨bidirRegs r cap, by dsimp [rBidirRegs]; omega⟩ :=
    Fin.ext (by dsimp [rBidirSingleMap, rSingleSizeReg]; simp)
  have hszIdxM : rBidirMultiMap r cap (rMultiSizeReg r D) =
      ⟨bidirRegs r cap, by dsimp [rBidirRegs]; omega⟩ :=
    Fin.ext (by simp [rBidirMultiMap, rMultiSizeReg, D])
  have hdm1 : (t₁.comap (rBidirMultiMap r cap)).toData.comap (Fin.castAdd 1) =
      (t₁.comap (Fin.castAdd 3)).toData.comap (Fin.castAdd r) :=
    Data.ext (funext fun k => congrArg t₁.regs (Fin.ext (by simp [rBidirMultiMap, k.isLt]))) rfl
  obtain ⟨up, hup, hupb, hupm, huprel⟩ :=
    unpackAllRegsCode_exec hw₂ hle (ht₁b.1.comap (Fin.castAdd 3)) (hdm1 ▸ hrel₁.data_rel)
  obtain ⟨hrup, hub, husz⟩ := rBidir_lift_pack
      (unpackAllRegsCode_isRegOnlyCode r D) ht₁b hfr0 hup hupb hupm
  set u := RData.extend (Fin.castAdd 3) ⟨up.regs, up.mem, t₁.frontier⟩ t₁
  have hsu : RSingleRel r base w₁ w₂ src (u.comap (rBidirSingleMap r cap)) :=
    ⟨hrel₁.src_bounded, hub.comap _, by
      have hcm : (u.comap (rBidirSingleMap r cap)).toData.comap (Fin.castAdd 3) =
          up.comap (bidirSingleMap r cap) := Data.ext (funext fun k => by
            have hk_eq : rBidirSingleMap r cap (Fin.castAdd 3 k) =
                Fin.castAdd 3 (bidirSingleMap r cap k) :=
              Fin.ext (by dsimp [rBidirSingleMap]; simp [k.isLt])
            change u.regs _ = _
            rw [hk_eq]
            exact RData.extend_regs_apply (Fin.castAdd_injective (bidirRegs r cap) 3) _ _ _) rfl
      rwa [hcm], hrel₁.frontier_eq, by
      change u.regs (rBidirSingleMap r cap (rSingleSizeReg r)) = src.frontier
      rw [hszIdxS]
      exact husz.trans (hszIdxM ▸ hrel₁.size_eq)⟩
  let RelOut (y : RData r) (w : RData (rBidirRegs r cap)) : Prop :=
    w.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (w.comap (rBidirMultiMap r cap)) ∧
      ∀ addr < base, w.mem addr = tgt.mem addr
  have hmid : RSim w₂ (base + packedWords S_peak w₁ w₂) RelOut
      (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
        (rBidirSingleMap r cap)).seq
        ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3)))
      u (μ.bind PMF.pure) ((rSingleStepFactor : ℝ≥0∞) * T + ∑' y, μ y * (r * (3 * D + 8) : ℕ)) :=
    rSim_seq (rSingle_rSim (rBidirSingleMap_injective r cap) (by omega) hle hfitEnd h u hub hsu)
      (μ₂ := fun y => PMF.pure y) (T₂ := fun _ => (r * (3 * D + 8) : ℕ)) fun y hy v
        ⟨hvb, hvr, hvm⟩ => by
      have hcm : (v.comap (rBidirSingleMap r cap)).toData.comap (Fin.castAdd 3) =
          (v.comap (Fin.castAdd 3)).toData.comap (bidirSingleMap r cap) :=
        Data.ext (funext fun k => by simp [rBidirSingleMap, k.isLt]) rfl
      obtain ⟨pk, hpk, hpkb, hpkm, hpkrel⟩ :=
        packAllRegsCode_exec hw₂ (cap_mul_le hC) (hvb.1.comap (Fin.castAdd 3)) (hcm ▸ hvr.data_rel)
      obtain ⟨hrpk, hwb, hwsz⟩ := rBidir_lift_pack (packAllRegsCode_isRegOnlyCode r D) hvb
        (hvr.frontier_eq ▸ Nat.add_le_add_left
          (packedWords_mono (h.post_frontier_le y hy) le_rfl) base)
        hpk hpkb hpkm
      refine rSim_of_demonic (Rel := RelOut) (hrpk.mono le_rfl fun w hw => ?_)
      subst hw
      have hcm2 : ((RData.extend (Fin.castAdd 3) ⟨pk.regs, pk.mem, v.frontier⟩ v).comap
          (rBidirMultiMap r cap)).toData.comap (Fin.castAdd 1) = pk.comap (Fin.castAdd r) :=
        Data.ext (funext fun k => by
          have hkeq : rBidirMultiMap r cap (Fin.castAdd 1 k) = Fin.castAdd 3 (Fin.castAdd r k) :=
            Fin.ext (by simp [rBidirMultiMap, k.isLt])
          change (RData.extend (Fin.castAdd 3) _ v).regs _ = _
          rw [hkeq]
          exact RData.extend_regs_apply (Fin.castAdd_injective (bidirRegs r cap) 3) _ _ _) rfl
      exact ⟨hwb, ⟨hvr.src_bounded, hwb.comap _, hcm2 ▸ hpkrel, hvr.frontier_eq, by
        change (RData.extend (Fin.castAdd 3) _ v).regs (rBidirMultiMap r cap (rMultiSizeReg r D)) =
          y.frontier
        rw [hszIdxM]
        exact hwsz.trans (hszIdxS ▸ hvr.size_eq)⟩,
        fun addr ha => (congrFun hpkm addr).trans
          ((hvm addr ha).trans ((congrFun hupm addr).trans (congrFun ht₁m addr)))⟩
  have hseq : RSim w₂ (base + packedWords S_peak w₁ w₂) RelOut _ t₁
      ((PMF.pure src).bind fun _ => μ.bind PMF.pure) _ :=
    rSim_seq (rSim_of_demonic (Rel := fun _ v => v = u) (y := src) hrup) fun _ _ v hv => by
      subst hv; exact hmid
  rw [PMF.pure_bind, PMF.bind_pure] at hseq
  refine fun {p pc} hp => rSim_mono hseq ?_ (fun _ _ _ h => h) hp
  simp only [Cslib.Probability.PMF.tsum_pure_mul, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact le_of_eq (by
    rw [← add_assoc, add_comm ((r * (10 * D + 17) : ℕ) : ℝ≥0∞), add_assoc]
    congr 1
    exact_mod_cast (by ring : r * (10 * D + 17) + r * (3 * D + 8) = r * (13 * D + 25)))

private theorem rSim_to_program_props {C a r base S_peak w₁ w₂ : ℕ}
    {c' : RCode .exact (rRandBidirRegs r C a)} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T_body : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a))
    (hpost : ∀ y ∈ μ.support, y.frontier ≤ S_peak)
    (hsim : RSim w₂ (base + packedWords S_peak w₁ w₂)
      (fun y v => v.Bounded w₂ ∧
        RMultiRel r (3 * oversampleCap C a) base w₁ w₂ y
          (v.comap (rBidirMultiMap r (oversampleCap C a))) ∧
        ∀ addr < base, v.mem addr = tgt.mem addr) c' tgt μ T_body) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := c'.program out
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧ PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
      AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧ expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_body + 1 ∧
      ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
        (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
          (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  set Lp := base + packedWords S_peak w₁ w₂
  set p := c'.program out
  have hhalt : p[0 + c'.size]? = some (.halt out) := by simp [p, RCode.program]
  obtain ⟨hs, he, hh⟩ := hsim (RProgram.Contains.self p).append_left
  have hsafe (T_hor : ℕ) : DemonicSafeWithin w₂ Lp T_hor p ⟨0, tgt⟩ :=
    hs T_hor fun y hy u ⟨_, hur, _⟩ _ k _ cfg hcfg => by
      have hfr_u : u.frontier ≤ Lp :=
        hur.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hpost y hy) le_rfl) base
      cases k with
      | zero =>
        simp only [evalRandDemonic, runRandResizable_zero, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hcfg
        subst hcfg
        exact hfr_u
      | succ k =>
        simp only [evalRandDemonic, runRandResizable_succ,
          stepRandResizable_halt (s := ⟨0 + c'.size, u⟩) hhalt, pure_bind, runRandResizable_halted,
          ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hcfg
        subst hcfg
        exact hfr_u
  have hff : RDemonicFaultFree w₂ p ⟨0, tgt⟩ := fun adv t =>
    (PMF.apply_eq_zero_iff _ _).mpr fun hm => (hsafe t adv t le_rfl .faulted hm).ne_faulted rfl
  have hexp : expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_body + 1 := by
    rw [expectedTimeDemonic, ← iSup_supExpectedStepsWithin]
    refine iSup_le fun N => (he N).trans (add_le_add le_rfl
      ((Cslib.Probability.PMF.tsum_mul_le_of_support μ (c := 1) fun _ _ => iSup₂_le fun u _ =>
        iSup_le fun _ => by
          cases N with
          | zero => simp
          | succ _ =>
            rw [expectedStepsWithinAdv_running_succ, stepRandResizable_halt hhalt,
              ProbComp.expect_pure]
            simp [expectedStepsWithinAdv, RCfg.runningSet, PMF.toOuterMeasure_pure_apply]).trans_eq
              (by simp)))
  have hdisj : Pairwise fun y₁ y₂ => Disjoint (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₁)
      (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y₂) := fun _ _ hne => Set.disjoint_left.mpr <| by
    rintro _ ⟨_, _, rfl, hr₁, _⟩ ⟨_, _, h2, hr₂, _⟩
    injection h2 with _ hd
    subst hd
    exact hne (rMultiRel_unique hr₁ hr₂)
  have hfib adv := iSup_disjoint_fiber_eq μ (fun t => evalRandDemonic w₂ adv p t ⟨0, tgt⟩)
    (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem) (RCfg.haltedSet _)
    (fun _ => evalRandDemonic_toOuterMeasure_mono w₂ adv p _ fun _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩)
    (fun _ _ ⟨v, d, hc, _⟩ => ⟨v, d, hc⟩) hdisj fun y =>
      (le_mul_of_one_le_right' (le_iInf₂ fun u ⟨_, hur, hum⟩ => le_iInf fun _ =>
        le_iSup_of_le 1 (le_of_eq (by
          rw [evalRandDemonic, runRandResizable_succ,
            stepRandResizable_halt (s := ⟨0 + c'.size, u⟩) hhalt]
          simp [PMF.toOuterMeasure_pure_apply, show RCfg.halted (u.regs out) u ∈
            rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y from
              ⟨u.regs out, u, rfl, hur, hum⟩])))).trans
        ((le_tsum (f := fun z => μ z * ⨅ u, ⨅ (_ : u.Bounded w₂ ∧
            RMultiRel r (3 * oversampleCap C a) base w₁ w₂ z
              (u.comap (rBidirMultiMap r (oversampleCap C a))) ∧
            ∀ j < base, u.mem j = tgt.mem j),
            haltedReachSet w₂ p (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)
              (0 + c'.size) u) y).trans
          ((hh (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y) fun _ ⟨v, d, hc, _⟩ =>
            ⟨v, d, hc⟩).trans
            (iInf_le _ adv)))
  exact ⟨hff, fun adv t cfg hc => (hsafe t adv t le_rfl cfg hc).frontierLe,
    ⟨hff, fun adv => (hfib adv).1⟩, hexp, fun adv => (hfib adv).2⟩

/-- Adaptive-adversary resizable bidirectional randomized lifting on flat
`(compileRCodeRand isExact C a c).program out` for full `ExecRCodeDist` derivations (including
`of_demonicExec` with `.grow`, `.shrink`, and `.rand`, `.loopUntil`, and unbounded
`.loop_geometric`). Matches exact peak frontier `base + packedWords S_peak w₁ w₂`, exact live
frontier `base + packedWords y.frontier w₁ w₂`, preserved prefix memory `< base`, width-uniform
expected step dilation, and exact limiting halting probability `μ y` on each decoded
`rBidirHaltedFiber`. (Raw target `ExecRCodeDist` cannot hold in general because `.grow` leaves
adversary-dependent residue in dead scratch registers.) -/
theorem compileRCodeRand_program {isExact : Bool} {C a r base S_peak w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rRandBidirRegs r C a)}
    {μ : PMF (RData r)} {T : ℝ≥0∞} (out : Fin (rRandBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src
      (tgt.comap (rBidirMultiMap r (oversampleCap C a))))
    (h : ExecRCodeDist w₁ c src μ T S_peak) :
    let Lp := base + packedWords S_peak w₁ w₂
    let p := (compileRCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        rSingleStepFactor * T + randBidirOverhead r C a
      else randMultiStepFactor C a (rMaxConstBits c) * T + 2) + 1
    RDemonicFaultFree w₂ p ⟨0, tgt⟩ ∧
    PeakFrontierLe w₂ Lp p ⟨0, tgt⟩ ∧
    AlmostSurelyHaltsDemonic w₂ p ⟨0, tgt⟩ ∧
    expectedTimeDemonic w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ (adv : RAdv (rRandBidirRegs r C a)) (y : RData r),
      (⨆ t : ℕ, (evalRandDemonic w₂ adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber r C a base w₁ w₂ tgt.mem y)) = μ y := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set Lp := base + packedWords S_peak w₁ w₂
  set c' := compileRCodeRand isExact C a c
  set p := c'.program out
  set wSlot := Fin.castAdd 3 (Fin.castAdd r
    (multiScratch r D ⟨0, by dsimp [multiScratchCount]; omega⟩))
  set t₁ := tgt.set wSlot w₂
  have hfr0 : tgt.frontier ≤ Lp :=
    hrel.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono h.frontier_le le_rfl) base
  have h1 : RDemonicExec (B := .exact) w₂ Lp (.op (.exactWidth wSlot)) tgt 1 (· = t₁) :=
    .op hfr0 (RData.put_of_fits (fits_self w₂)) rfl
  have ht₁b : t₁.Bounded w₂ := htb.set (fits_self w₂)
  have hrel₁ : RMultiRel r D base w₁ w₂ src (t₁.comap (rBidirMultiMap r cap)) :=
    ⟨hrel.src_bounded, ht₁b.comap _, multiRel_frame_ge hrel.data_rel (ht₁b.1.comap _)
      (fun k hk => Function.update_of_ne (by fin_index [rBidirMultiMap, wSlot, multiScratch, D]) _
        _)
      rfl, hrel.frontier_eq, (Function.update_of_ne (by
        fin_index [rBidirMultiMap, rMultiSizeReg, wSlot, multiScratch, multiRegs,
          multiScratchCount, bidirRegs, D]) _ _).trans hrel.size_eq⟩
  have hwSlot : t₁.regs wSlot = w₂ := by simp [t₁]
  have hw₁eq : t₁.regs (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))) = w₁ := by
    have hlt := (multiWidthReg r D).isLt
    exact (congrArg t₁.regs (Fin.ext (by simp [rBidirMultiMap, hlt, D]))).symm.trans
      hrel₁.data_rel.width_eq
  have hsz_eq : c' = .seq (.op (.exactWidth wSlot))
      (.branch (.lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
        ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename (rBidirMultiMap r cap))
        (((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
          (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
            (rBidirSingleMap r cap)).seq
            ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3))))) := by
    unfold c' compileRCodeRand; exact compileRCodeWithRand_def ..
  set Rel := fun (y : RData r) (v : RData (rRandBidirRegs r C a)) =>
    v.Bounded w₂ ∧ RMultiRel r D base w₁ w₂ y (v.comap (rBidirMultiMap r cap)) ∧
      ∀ addr < base, v.mem addr = tgt.mem addr
  refine rSim_to_program_props out h.post_frontier_le ?_
  by_cases hle : w₁ ≤ w₂
  · simp only [hle, ↓reduceIte]
    have hfull : RSim w₂ Lp Rel _ tgt ((PMF.pure src).bind fun _ => μ) _ :=
      rSim_seq (rSim_of_demonic (Rel := fun _ v => v = t₁) (y := src) h1)
      fun _ _ v₁ hv₁ => by
        subst hv₁
        exact rSim_branch_neg (x := t₁)
          (cond := .lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
          (pos := (compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename
            (rBidirMultiMap r cap))
          hfr0 (by change ¬(t₁.regs wSlot < t₁.regs _); rw [hwSlot, hw₁eq]; omega)
          (compileRCodeRand_sim_grow (tgt := tgt)
            (t₁ := t₁) hw₂ hle hC hfitEnd hfr0 rfl ht₁b hrel₁ h)
    rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, ← hsz_eq] at hfull
    refine rSim_mono hfull (le_of_eq ?_) fun _ _ _ h => h
    have hov : (1 : ℝ≥0∞) + ((r * (13 * D + 25) : ℕ) + 2) = randBidirOverhead r C a := by
      exact_mod_cast (by dsimp only [randBidirOverhead, D, cap]; ring :
        1 + (r * (13 * D + 25) + 2) = randBidirOverhead r C a)
    rw [← hov]
    dsimp only [D, cap]
    push_cast
    ac_rfl
  · simp only [hle, ↓reduceIte]
    have hm_sim : RSim w₂ Lp Rel
        ((compileRCodeMultiWithRand isExact cap (rMultiRand C a) c).rename (rBidirMultiMap r cap))
        t₁ μ ((randMultiStepFactor C a (rMaxConstBits c) : ℝ≥0∞) * T) :=
      (rMulti_rSim_core (rBidirMultiMap_injective r cap) hw₂ hC hfitEnd le_rfl h).1 t₁ ht₁b hrel₁
    have hfull : RSim w₂ Lp Rel _ tgt ((PMF.pure src).bind fun _ => μ) _ :=
      rSim_seq (rSim_of_demonic (Rel := fun _ v => v = t₁) (y := src) h1)
      fun _ _ v₁ hv₁ => by
        subst hv₁
        exact rSim_branch_pos (x := t₁)
          (cond := .lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r D))))
          (neg := ((RCode.ofCode (unpackAllRegsCode r D)).rename (Fin.castAdd 3)).seq
            (((compileRCodeSingleWithRand isExact (rSingleRandCode r) c).rename
              (rBidirSingleMap r cap)).seq
              ((RCode.ofCode (packAllRegsCode r D)).rename (Fin.castAdd 3))))
          hfr0 (by change t₁.regs wSlot < t₁.regs _; rw [hwSlot, hw₁eq]; omega) hm_sim
    rw [PMF.pure_bind, Cslib.Probability.PMF.tsum_pure_mul, ← hsz_eq] at hfull
    exact rSim_mono hfull (le_of_eq (by rw [← one_add_one_eq_two]; push_cast; ac_rfl))
        fun _ _ _ h => h

end Cslib.WordRAM.WordSize

end
