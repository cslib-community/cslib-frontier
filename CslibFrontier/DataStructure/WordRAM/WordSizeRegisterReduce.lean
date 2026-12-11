/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.WordSize
public import CslibFrontier.DataStructure.WordRAM.RegisterReduce

import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits

/-!
# Register-Count Reduction Composition for Word-Size-Adjusted Data Structures

Thin companion module composing `CslibFrontier.DataStructure.WordRAM.WordSize` with
`CslibFrontier.DataStructure.WordRAM.RegisterReduce` without pulling `RegisterReduce`'s transitive
public imports into deterministic callers of `WordSize`.

As in `WordSize`, the subroutine wrapper `adjustAndReduceStateTransition` is a **fixed-parameter
`(w₁, w₂, srcBase, cert.space)` wrapper**: its operation `code` is uniform (independent of
`(w₁, w₂, srcBase, base, cert.space)`), whereas `allocSpan` and `initSetup` take
`(w₁, w₂, srcBase, cert.space)` at compile time, ignore `P.allocSpan`, and materialize
`packedWords (cert.space + srcBase) w₁ w₂`, `w₁`, `srcBase`, and `srcBase + cert.space` via
`loadWordConstCode` (so `allocSpan` and `initSetup` AST sizes and `spanTime`/`setupTime` scale as
`Θ(log(cert.space + srcBase) + log w₁)`). Uniform runtime `allocSpan`/`initSetup` lifting is
tracked on `#13297`.

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.fixedAllocSpanPhys`, `liftSubroutineLayout`: shared
  `SubroutineLayout` helpers reused by randomized register-reduction composition in
  `CslibFrontier.DataStructure.WordRAM.WordSizeRand`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceDynamicCertificate`: bidirectional word-size
  adjustment chained with `RegisterReduce.reduceDynamicCertificate`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustAndReduceStateTransition`: fixed-parameter
  bidirectional word-size adjustment chained with `RegisterReduce.reduceStateTransitionBlock`.
-/

public section

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.RegisterReduce (InitParamsCompat SubroutineLayout
  reduceDynamicCertificate reduceStateTransitionBlock)

universe u v z

/-- Transport parameter-aliasing consistency onto the upper caller-facing single-word lanes,
where every lane register is disjoint from `subBaseReg r d` and `subFrontierReg r d`. -/
theorem subInitParamsCompat {B B' : Basis} {r d k_init base packedSpace : ℕ}
    {P : SubroutineCode B r k_init} {params : Fin k_init → ℕ}
    (hpar : ∀ j₁ j₂, P.initParams j₁ = P.initParams j₂ → params j₁ = params j₂)
    {P' : SubroutineCode B' (multiRegs r d + r) k_init}
    (hb : P'.baseReg = subBaseReg r d) (hf : P'.frontierReg = subFrontierReg r d)
    (hp : P'.initParams = fun j => lane r d (P.initParams j)) :
    InitParamsCompat P' base packedSpace params := by
  refine ⟨fun j₁ j₂ h => hpar j₁ j₂ ?_, fun j h => ?_, fun j h => ?_⟩
  · rw [hp] at h
    exact Fin.natAdd_injective r (multiRegs r d) h
  · rw [hp, hb] at h
    fin_index [lane, subBaseReg, multiBaseReg, multiRegs, multiScratchCount]
  · rw [hp, hf] at h
    fin_index [lane, subFrontierReg, multiScratch, multiRegs, multiScratchCount]

/-- Write-free fixed-parameter `allocSpan` for a `SubroutineLayout`, materializing the compile-time
constant `packedSpace` via `loadWordConstCode` (AST size and `spanSteps packedSpace` scale as
`Θ(log packedSpace)`). -/
def fixedAllocSpanPhys {r_virt k_init r_phys : ℕ} (L : SubroutineLayout r_virt k_init r_phys)
    (packedSpace : ℕ) : Code .exact r_phys :=
  allocSpanCore L.pBase L.pFrontier L.p0 L.p1 packedSpace

/-- Execute `fixedAllocSpanPhys` on any `SubroutineLayout` whose `initPhys` agrees with `base` if it
aliases `L.pBase`. -/
theorem fixedAllocSpanPhys_exec {r_virt k_init r_phys w₂ base packedSpace : ℕ}
    (L : SubroutineLayout r_virt k_init r_phys) {params : Fin k_init → ℕ}
    (hfit : Fits w₂ (base + packedSpace))
    (hpar_base : ∀ j, L.initPhys j = L.pBase → params j = base)
    {x : Data r_phys} (hfr : x.regs L.pFrontier = base)
    (hpar : ∀ j, x.regs (L.initPhys j) = params j) :
    ∃ x₁, ExecWithin w₂ (fixedAllocSpanPhys L packedSpace) x x₁ (spanSteps packedSpace) ∧
      x₁.mem = x.mem ∧ x₁.regs L.pBase = base ∧ x₁.regs L.pFrontier = base + packedSpace ∧
      ∀ j, x₁.regs (L.initPhys j) = params j := by
  have hcl := L.clear_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl
  have hnd : [L.pBase, L.pFrontier, L.p0, L.p1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hcl.2.2.2.1, Ne.symm hcl.2.1.2.1, Ne.symm hcl.2.2.1.1⟩,
      ⟨Ne.symm hcl.2.1.2.2, Ne.symm hcl.2.2.1.2⟩, hcl.2.1.1⟩
  obtain ⟨y, hy, hm, hb, hf, hrest⟩ := allocSpanCore_exec hnd hfit hfr
  refine ⟨y, hy, hm, hb, hf, fun j => ?_⟩
  by_cases hjb : L.initPhys j = L.pBase
  · rw [hjb, hb, hpar_base j hjb]
  · refine (hrest _ ?_).trans (hpar j)
    have hnc := L.params_not_clear j
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnc ⊢
    exact ⟨hjb, L.params_not_frontier j, hnc.2.1, hnc.2.2⟩

/-- Lift a source-indexed `SubroutineLayout r_ds k_init r_phys` to the upper single-word lanes of
`multiRegs r_ds d + r_ds`. -/
@[expose] def liftSubroutineLayout {r_ds k_init r_phys : ℕ} (d : ℕ)
    (L : SubroutineLayout r_ds k_init r_phys) :
    SubroutineLayout (multiRegs r_ds d + r_ds) k_init r_phys where
  p0 := L.p0
  p1 := L.p1
  pBase := L.pBase
  pFrontier := L.pFrontier
  pCur := L.pCur
  initPhys := L.initPhys
  inPairs := L.inPairs.map fun p => (p.1, lane r_ds d p.2)
  outPairs := L.outPairs.map fun p => (lane r_ds d p.1, p.2)
  output := L.output
  clear_nodup := L.clear_nodup
  params_not_clear := L.params_not_clear
  params_not_frontier := L.params_not_frontier
  in_src_nodup := by simpa only [List.map_map, Function.comp_def] using L.in_src_nodup
  in_dst_nodup := by
    simpa only [List.map_map, Function.comp_def] using
      L.in_dst_nodup.map (Fin.natAdd_injective r_ds (multiRegs r_ds d))
  in_ne_base p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact L.in_ne_base q hq
  out_nodup := by simpa only [List.map_map, Function.comp_def] using L.out_nodup
  out_ne_base p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact L.out_ne_base q hq

/-- Every active source input covered by `inPairs` lies in `inPairs.map Prod.snd`. -/
theorem laneInput_cov_map {r_ds r_phys : ℕ} {input : Fin r_ds → Bool}
    {inPairs : List (Fin r_phys × Fin r_ds)}
    (hin_cov : ∀ i, input i = true → ∃ p ∈ inPairs, p.2 = i) :
    ∀ i, input i = true → i ∈ inPairs.map Prod.snd := fun i hi =>
  let ⟨_, hp, hpe⟩ := hin_cov i hi; hpe ▸ List.mem_map_of_mem hp

/-- Every source register appearing in `inPairs.map Prod.snd` is flagged as an input. -/
theorem laneInput_only_map {r_ds r_phys : ℕ} {input : Fin r_ds → Bool}
    {inPairs : List (Fin r_phys × Fin r_ds)} (hin_only : ∀ p ∈ inPairs, input p.2 = true) :
    ∀ i ∈ inPairs.map Prod.snd, input i = true := fun _ hi =>
  let ⟨p, hp, hpe⟩ := List.mem_map.mp hi; hpe ▸ hin_only p hp

/-- Recover `laneArgMatch` when the lifted input pairs of a `SubroutineLayout` carry `laneEncode`.
-/
theorem laneArgMatch_of_inPairs {O : Type*} {r_ds d r_phys w₁ : ℕ} {input : Fin r_ds → Bool}
    {encode : O → Fin r_ds → ℕ} {argMatch : O → (Fin r_ds → ℕ) → Prop}
    (henc : ∀ o (regs : Fin r_ds → ℕ), argMatch o (fun i => if input i then encode o i else regs i))
    {inPairs : List (Fin r_phys × Fin r_ds)}
    (hin_cov : ∀ i, input i = true → ∃ p ∈ inPairs, p.2 = i)
    (o : O) (rv : Fin (multiRegs r_ds d + r_ds) → ℕ)
    (hrv : ∀ p ∈ inPairs.map (fun p => (p.1, lane r_ds d p.2)),
      rv p.2 = laneEncode r_ds d encode o p.2) :
    laneArgMatch r_ds d w₁ input encode argMatch o rv :=
  laneArgMatch_of_inRegs henc (laneInput_cov_map hin_cov) o rv fun _ hi =>
    let ⟨p, hp, hpe⟩ := List.mem_map.mp hi
    hpe ▸ hrv (p.1, lane r_ds d p.2) (List.mem_map_of_mem hp)

/-- Lifted input pairs of a `SubroutineLayout` target only `laneInput`-enabled registers. -/
theorem laneInput_lift_only {r_ds d r_phys : ℕ} {input : Fin r_ds → Bool}
    {inPairs : List (Fin r_phys × Fin r_ds)} (hin_only : ∀ p ∈ inPairs, input p.2 = true) :
    ∀ p ∈ inPairs.map (fun p => (p.1, lane r_ds d p.2)), laneInput r_ds d input p.2 = true := by
  intro _ hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa only [laneInput_lane] using hin_only q hq

/-- `laneDecode` indexed by `outPairs.map Prod.fst` depends only on the lifted output lanes. -/
theorem laneDecode_congr_outPairs {O : Type*} {Result : O → Type*} {r_ds d r_phys : ℕ}
    {outPairs : List (Fin r_ds × Fin r_phys)}
    (decode : (o : O) → (Fin r_ds → ℕ) → Option (Result o)) (o : O)
    {r₁ r₂ : Fin (multiRegs r_ds d + r_ds) → ℕ}
    (h : ∀ p ∈ outPairs.map (fun p => (lane r_ds d p.1, p.2)), r₁ p.1 = r₂ p.1) :
    laneDecode r_ds d (outPairs.map Prod.fst) decode o r₁ =
      laneDecode r_ds d (outPairs.map Prod.fst) decode o r₂ := by
  refine congrArg (decode o) (funext fun i => ?_)
  split_ifs with hi
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact h (lane r_ds d p.1, p.2) (List.mem_map_of_mem hp)
  · rfl

/-- Compose bidirectional word-size adjustment with `RegisterReduce.reduceDynamicCertificate`,
requiring the same `ExecBoundedExact w₁ S` access bound `haccess` and `Fits w₂` lane bounds
(`2 ≤ w₂`, `w₁ ≤ C * w₂`, with `Fits w₂ w₁` needed to initialize `bidirDynamicRep`), yielding
`physRegs inRegs.length outRegs.length = max 3 (1 + max k_in k_out)` physical registers with a
single persistent register `physBase`. -/
abbrev adjustAndReduceDynamicCertificate {D : StateTransitionSpec.{u, 0, 0}}
    {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r}
    (cert : DynamicCertificate P w₁) (inRegs outRegs : List (Fin r))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
    (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)
    (subWidth : Bool)
    (hlay : FitsLayout (bidirRegs r C) (targetWidth subWidth w₂) base 1 (bidirRegs r C + 1)
      (base + packedWords S w₁ w₂)) :=
  reduceDynamicCertificate
    (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
      hout_cov hout_fit_w₂ haccess)
    subWidth (inRegs.map (lane r (3 * C))) (outRegs.map (lane r (3 * C)))
    (fun q hq => by
      dsimp only [adjustDynamicCertificate, dynamicProgramToStandard, adjustDynamicProgram,
        laneInput] at hq
      split_ifs at hq with h
      · exact List.mem_map.mpr ⟨⟨q.val - multiRegs r (3 * C), by omega⟩, hin_cov _ hq,
          Fin.ext (by dsimp [lane]; omega)⟩)
    (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [dynamicProgramToStandard, adjustDynamicProgram] using hin_only i hi)
    (fun o t ht => List.mem_map.mpr ⟨P.resultBank t, hout_cov o t ht, rfl⟩)
    hlay
    (fun {s z} o {z' n'} hr hv hex' => by
      obtain ⟨hzb, x, hx, hrel⟩ := hr
      obtain ⟨y, _, _, n, hex, _, hdec, _⟩ := cert.execute o hx hv
      obtain ⟨z₀, n₀, _, hrun, _, _, _⟩ := adjustDynamicCertificate_step_execBounded cert inRegs
        outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel
        hv hex hdec
      obtain ⟨rfl, rfl⟩ := hex'.unique hrun.toExec
      exact hrun)

/-- Fixed-parameter `(w₁, w₂, srcBase, cert.space)` wrapper composing `adjustStateTransition` with
`RegisterReduce.reduceStateTransitionBlock` on a source-indexed `SubroutineLayout`, collapsing
persistent register state to `L.pBase` at target capacity
`packedWords (cert.space + srcBase) w₁ w₂ + (bidirRegs r_ds C + 1)`. Its operation `code` is uniform
(independent of `(w₁, w₂, srcBase, base, cert.space)`), whereas `allocSpan` and `initSetup` take
`(w₁, w₂, srcBase, cert.space)` at compile time, ignore `P.allocSpan`, and materialize
`packedWords (cert.space + srcBase) w₁ w₂`, `w₁`, `srcBase`, and `srcBase + cert.space` via
`loadWordConstCode` (so their AST sizes and `spanTime`/`setupTime` scale as
`Θ(log(cert.space + srcBase) + log w₁)`). Uniform runtime `allocSpan`/`initSetup` lifting is
tracked on `#13297`. -/
abbrev adjustAndReduceStateTransition {isExact : Bool}
    {C r_ds k_init r_phys base srcBase w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ srcBase params s₀)
    (L : SubroutineLayout r_ds k_init r_phys) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁_fit : Fits w₂ w₁) (hS_fit_w₁ : Fits w₁ (cert.space + srcBase))
    (hfit_total : Fits w₂ (base + (packedWords (cert.space + srcBase) w₁ w₂ +
      (bidirRegs r_ds C + 1))))
    (hparams_w₁ : ∀ j, Fits w₁ (params j))
    (hpar_base : ∀ j, L.initPhys j = L.pBase → params j = base)
    (hcompat : InitParamsCompat P srcBase cert.space params)
    (hin_cov : ∀ i, P.input i = true → ∃ p ∈ L.inPairs, p.2 = i)
    (hin_only : ∀ p ∈ L.inPairs, P.input p.2 = true)
    (hin_fit_w₂ : ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ p ∈ L.outPairs, r₁ p.1 = r₂ p.1) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ∀ p ∈ L.outPairs, Fits w₂ (y.regs p.1))
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = srcBase →
      x₁.regs P.frontierReg = srcBase + cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk srcBase cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ (cert.space + srcBase) P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ (cert.space + srcBase) P.code x y n) :=
  let inRegs := L.inPairs.map Prod.snd
  let outRegs := L.outPairs.map Prod.fst
  let packed := packedWords (cert.space + srcBase) w₁ w₂
  let hfit_end : Fits w₂ (base + packed) := by fits
  let hin_cov' := laneInput_cov_map hin_cov
  let hin_only' := laneInput_only_map hin_only
  let hout_cov' : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂ := fun o _ _ h =>
    hout_cov o _ _ fun p hp => h p.1 (List.mem_map_of_mem hp)
  let hout_fit' : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i) :=
    fun {_ _} o {_ _} hr hv ha he _ hi =>
      let ⟨p, hp, hpe⟩ := List.mem_map.mp hi
      hpe ▸ hout_fit_w₂ o hr hv ha he p hp
  reduceStateTransitionBlock exactAdditiveSimExact arity_le_two_exact
    (adjustStateTransition cert inRegs outRegs hw₂ hC hw₁_fit hS_fit_w₁ hfit_end hparams_w₁
      hcompat.2.1 hcompat.2.2 hin_cov' hin_only' hin_fit_w₂ hout_cov' hout_fit' hsetup_acc
      hstep_acc)
    (liftSubroutineLayout (3 * C) L) (fixedAllocSpanPhys (liftSubroutineLayout (3 * C) L) packed)
    (laneArgMatch_of_inPairs cert.encode_matches hin_cov)
    (laneInput_lift_only hin_only)
    (fun o _ _ h => laneDecode_congr_outPairs cert.decode o h)
    (subInitParamsCompat hcompat.1 rfl rfl rfl)
    hfit_total
    (fun _ hfr hpar => fixedAllocSpanPhys_exec (liftSubroutineLayout (3 * C) L) hfit_end hpar_base
      hfr hpar)
    (fun hx₂ hb₂ _ hpar₂ hz₂ hex => by
      obtain ⟨_, ⟨_, _, hrun⟩, _, _, _, _⟩ := adjustStateTransition_setup_execBounded cert inRegs
        outRegs hw₂ hC hw₁_fit hS_fit_w₁ hfit_end hparams_w₁ hcompat.2.1 hcompat.2.2 hsetup_acc
        hx₂ hb₂ hpar₂ hz₂
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)
    (fun {_ _} o {_ _} hr hv harg hex => by
      obtain ⟨_, _, _, _, hrun, _, _, _, _, _⟩ := adjustStateTransition_step_execBounded cert inRegs
        outRegs hw₂ hC hfit_end.le hin_cov' hin_only' hout_cov' hout_fit' hstep_acc o hr hv harg
      obtain ⟨rfl, rfl⟩ := hex.unique hrun.toExec
      exact hrun)

end Cslib.DataStructure.WordRAM.WordSize

end
