/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Simulation
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Register-Count Reductions for Resizable State-Transition Certificates

Lifts the core `reduceResizableSubroutineCode` compilation from
`CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Simulation` to both deterministic
(`Resizable.StateTransitionImpl`) and randomized (`Resizable.Randomized.StateTransitionImpl`)
state-transition data-structure certificates, together with zero-overhead `base = 0`
specializations.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableStateTransition`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableStateTransitionBaseZero`:
  deterministic `Resizable.StateTransitionImpl` register-count reductions.
* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableRandStateTransition`,
  `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableRandStateTransitionBaseZero`:
  randomized `Resizable.Randomized.StateTransitionImpl` register-count reductions preserving
  `Seed`, `seedLaw`, `seedSlack`, and `singleState` verbatim.

## Implementation notes

Both reductions represent physical states by the conjunction
`ResRep base r_ds resBase w z ∧ C.rep ... (decodeRPhys base r_ds z)`, shifting `spaceBound` and
`peakSpaceBound` by `+ (r_ds + 1)`, scaling `potential` and `initPotential` by `dilation`, and
delegating all low-level `parkPairs`/`unparkPairs` and demonic-growth reasoning to the four
`reduceResizableSubroutineCode_*` simulation theorems in `Simulation`.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable Cslib.WordRAM.Resizable.RegisterReduce
open Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.SeedCoupled (CoupledState)

universe u v z

/-! ## Deterministic `Resizable.StateTransitionImpl` reduction -/

section Deterministic

variable {B : Basis} {r_ds k_init w base : ℕ}
variable {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
variable {params : Fin k_init → ℕ} {s₀ : D.State}

private theorem det_init_exec (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (C : StateTransitionImpl P D w base params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound s₀) →
      ∃ y : RData r_ds,
        RDemonicExecAbove w base (base + C.spaceBound s₀) P.initCode x₀ C.initTime (· = y) ∧
        C.rep s₀ y ∧ C.potential y ≤ C.initPotential ∧
        (∀ addr < base, y.mem addr = x₀.mem addr))
    {x₀ : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hfit : Fits w (base + (C.spaceBound s₀ + (r_ds + 1)))) :
    ∃ y' : RData (resPhysRegs k_init inRegs.length outRegs.length),
      RDemonicExec w (base + (C.spaceBound s₀ + (r_ds + 1)))
        (reduceResizableSubroutineCode φ P inRegs outRegs).initCode x₀
        (resInitOverhead r_ds + dilation * C.initTime) (· = y') ∧
      (ResRep base r_ds resBase w y' ∧ C.rep s₀ (decodeRPhys base r_ds y')) ∧
      dilation * C.potential (decodeRPhys base r_ds y') ≤ dilation * C.initPotential ∧
      (∀ addr < base, y'.mem addr = x₀.mem addr) := by
  have hzero : ∀ a, base ≤ a → x₀.mem a = 0 := fun a ha => hx₀.zero_above (hfr₀ ▸ ha)
  obtain ⟨y, hy_exec, hy_rep, hy_pot, hy_caller⟩ :=
    hinit_above (initVirtRData_bounded P (fun j => hpar j ▸ hx₀.regs_fits _)
      (fun a _ => hx₀.mem_fits a) (hfr₀ ▸ hx₀.frontier_fits) hzero) rfl
      (initVirtRData_params P base params x₀.mem) (by fits)
  obtain ⟨hex, hylo, hyhi⟩ := reduceResizableSubroutineCode_initCode_demonic φ hArity inRegs outRegs
    hfr₀ hzero hpar hfit hy_exec
  refine ⟨liftInitRData base x₀.regs y, hex,
    ⟨liftInitRData_resRep hx₀.regs_fits (C.bounded hy_rep) hylo (by fits),
      by simpa only [decodeRPhys_liftInitRData] using hy_rep⟩,
    by simpa only [decodeRPhys_liftInitRData] using Nat.mul_le_mul_left dilation hy_pot,
    fun addr hlt => (liftInitRData_mem_lt base x₀.regs y hlt).trans (hy_caller addr hlt)⟩

private theorem det_step_exec (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (C : StateTransitionImpl P D w base params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup) (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hstep_above : ∀ {s : D.State} {x : RData r_ds} (o : D.Op),
      C.rep s x → D.valid s o → C.argMatch o x.regs → Fits w (base + C.peakSpaceBound s o) →
      ∃ (y : RData r_ds) (s' : D.State) (a : D.Result o) (n : ℕ),
        RDemonicExecAbove w base (base + C.peakSpaceBound s o) P.code x n (· = y) ∧
        D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
        (∀ addr < base, y.mem addr = x.mem addr) ∧
        n + C.potential y ≤ C.charge s o + C.potential x)
    {s : D.State} {z : RData (resPhysRegs k_init inRegs.length outRegs.length)} (o : D.Op)
    (hres : ResRep base r_ds resBase w z) (hrep : C.rep s (decodeRPhys base r_ds z))
    (hv : D.valid s o)
    (harg : argMatchPhys (resIndexedIn k_init outRegs.length inRegs) C.argMatch o z.regs)
    (hfit : Fits w (base + (C.peakSpaceBound s o + (r_ds + 1)))) :
    ∃ (y' : RData (resPhysRegs k_init inRegs.length outRegs.length)) (s' : D.State)
      (a : D.Result o) (n : ℕ),
      RDemonicExec w (base + (C.peakSpaceBound s o + (r_ds + 1)))
        (reduceResizableSubroutineCode φ P inRegs outRegs).code z n (· = y') ∧
      D.step s o s' a ∧
      decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) C.decode o y'.regs = some a ∧
      (ResRep base r_ds resBase w y' ∧ C.rep s' (decodeRPhys base r_ds y')) ∧
      (∀ addr < base, y'.mem addr = z.mem addr) ∧
      n + dilation * C.potential (decodeRPhys base r_ds y') ≤
        (dilation * C.charge s o + callOverhead inRegs.length outRegs.length) +
          dilation * C.potential (decodeRPhys base r_ds z) := by
  let ip := resIndexedIn k_init outRegs.length inRegs
  let x := decodeRPhys base r_ds z
  obtain ⟨hlo, _, _⟩ := C.frontier_le hrep
  have hge : base + (r_ds + 1) ≤ z.frontier := hres.base_add_slots_le hlo
  -- Phase 1: transfer invariant, potential, and argument match to the virtual entry state `xV`.
  let xV := entryVirtRData base ip z
  have hpers := entryVirtRData_persistent P base inRegs hin_only z
  have hxV_bdd := entryVirtRData_bounded base ip hres.bounded.regs_fits (C.bounded hrep)
  have hxV_rep : C.rep s xV := C.rep_supported hpers rfl (fun _ _ _ => rfl) hxV_bdd hrep
  have hpot_eq : C.potential xV = C.potential x :=
    C.potential_supported hpers rfl (fun _ _ _ => rfl) hrep
  have hxV_arg : C.argMatch o xV.regs := entryVirtRData_argMatch base inRegs hin_nd harg
  -- Phase 2: execute the source step above `base` and lift through `reduceResizableSubroutineCode`.
  obtain ⟨y, s', a, n, hy_ex, hstep, hdec, hy_rep, hy_cal, hpot⟩ :=
    hstep_above o hxV_rep hv hxV_arg (by fits)
  have hfit' : Fits w (base + C.peakSpaceBound s o + (r_ds + 1)) := by
    simpa only [Nat.add_assoc] using hfit
  obtain ⟨hw, hylo, hyhi⟩ := reduceResizableSubroutineCode_code_demonic φ hArity inRegs outRegs
    hres.base_eq hge hfit' (resIndexedIn_agree inRegs hin_nd z.regs) hy_ex
  -- Phase 3: assemble the exit physical state, decoded output, representation, and potential bound.
  let y' := resExitRData k_init inRegs.length base outRegs z.regs y
  refine ⟨y', s', a, dilation * n + callOverhead inRegs.length outRegs.length,
    by rwa [← Nat.add_assoc], hstep,
    (decodeOutPhys_resExitRData base outRegs hout_cov z.regs o y).trans hdec,
    ⟨resExitRData_resRep outRegs hres.bounded.regs_fits hres.base_eq
      (C.bounded hy_rep) hylo (by fits),
      by simpa only [y', decodeRPhys_resExitRData] using hy_rep⟩,
    fun addr hlt => (resExitRData_mem_lt k_init inRegs.length base outRegs z.regs y hlt).trans
      ((hy_cal addr hlt).trans (entryVirtRData_mem_lt base ip z hlt)), ?_⟩
  rw [decodeRPhys_resExitRData, ← hpot_eq]
  calc dilation * n + callOverhead inRegs.length outRegs.length + dilation * C.potential y
      = dilation * (n + C.potential y) + callOverhead inRegs.length outRegs.length := by ring
    _ ≤ dilation * (C.charge s o + C.potential xV) + callOverhead inRegs.length outRegs.length :=
        Nat.add_le_add_right (Nat.mul_le_mul_left dilation hpot) _
    _ = dilation * C.charge s o + callOverhead inRegs.length outRegs.length +
          dilation * C.potential xV := by ring

/-- Reduce any deterministic `Resizable.StateTransitionImpl` certificate down to
`resPhysRegs k_init inRegs.length outRegs.length` registers (`1` persistent register `resBase`),
shifting `spaceBound` and `peakSpaceBound` by `+ (r_ds + 1)`. -/
@[expose] def reduceResizableStateTransition (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (C : StateTransitionImpl P D w base params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = C.encode o v) → C.argMatch o rv)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound s₀) →
      ∃ y : RData r_ds,
        RDemonicExecAbove w base (base + C.spaceBound s₀) P.initCode x₀ C.initTime (· = y) ∧
        C.rep s₀ y ∧ C.potential y ≤ C.initPotential ∧
        (∀ addr < base, y.mem addr = x₀.mem addr))
    (hstep_above : ∀ {s : D.State} {x : RData r_ds} (o : D.Op),
      C.rep s x → D.valid s o → C.argMatch o x.regs → Fits w (base + C.peakSpaceBound s o) →
      ∃ (y : RData r_ds) (s' : D.State) (a : D.Result o) (n : ℕ),
        RDemonicExecAbove w base (base + C.peakSpaceBound s o) P.code x n (· = y) ∧
        D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
        (∀ addr < base, y.mem addr = x.mem addr) ∧
        n + C.potential y ≤ C.charge s o + C.potential x) :
    StateTransitionImpl (reduceResizableSubroutineCode φ P inRegs outRegs)
      D w base params s₀ where
  spaceBound s := C.spaceBound s + (r_ds + 1)
  peakSpaceBound s o := C.peakSpaceBound s o + (r_ds + 1)
  initTime := resInitOverhead r_ds + dilation * C.initTime
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + callOverhead inRegs.length outRegs.length
  rep s z := ResRep base r_ds resBase w z ∧ C.rep s (decodeRPhys base r_ds z)
  potential z := dilation * C.potential (decodeRPhys base r_ds z)
  encode := encodePhys (resIndexedIn k_init outRegs.length inRegs) C.encode
  argMatch := argMatchPhys (resIndexedIn k_init outRegs.length inRegs) C.argMatch
  decode := decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) C.decode
  bounded := fun ⟨hres, _⟩ => hres.bounded
  frontier_le := fun ⟨hres, hrep⟩ => by
    obtain ⟨hlo, hhi, _⟩ := C.frontier_le hrep
    simpa only [reduceResizableSubroutineCode_baseReg] using hres.frontier_le hlo hhi
  rep_supported {s z z'} hreg hfr hmem hb' := fun ⟨hres, hrep⟩ => by
    have hlo := (C.frontier_le hrep).1
    have hge := hres.base_add_slots_le hlo
    refine ⟨hres.of_agree (hreg resBase (by simp [reduceResizableSubroutineCode_input]))
        hfr (hmem base le_rfl) hb',
      C.rep_supported (fun i _ => decodeRPhys_regs_eq hge hmem i)
        (congrArg (· - (r_ds + 1)) hfr) (fun _ ha1 ha2 => decodeRPhys_mem_eq hmem ha1 ha2)
        (decodeRPhys_bounded hb' (by simpa only [decodeRPhys, hfr] using hlo)) hrep⟩
  potential_supported {s z z'} _ hfr hmem := fun ⟨hres, hrep⟩ => by
    have hge := hres.base_add_slots_le (C.frontier_le hrep).1
    exact congrArg (dilation * ·)
      (C.potential_supported (fun i _ => decodeRPhys_regs_eq hge hmem i)
        (congrArg (· - (r_ds + 1)) hfr) (fun _ ha1 ha2 => decodeRPhys_mem_eq hmem ha1 ha2)
        hrep)
  arguments_fit o hv q _ := by
    exact encodePhys_fit (C.arguments_fit o hv) (resIndexedIn_only P inRegs hin_only) q
  encode_matches o regs := by
    simp only [reduceResizableSubroutineCode_input]
    exact encodePhys_matches (resIndexedIn_ne_base inRegs) (resIndexedIn_fst_nodup inRegs)
      (resIndexedIn_cov inRegs (hin_cov o)) regs
  init_exec hx₀ hfr hpar hfit := by
    rw [reduceResizableSubroutineCode_initParams] at hpar
    exact det_init_exec φ hArity C inRegs outRegs hinit_above hx₀ hfr hpar hfit
  step_exec o := fun ⟨hres, hrep⟩ hv harg hfit => by
    exact det_step_exec φ hArity C inRegs outRegs hin_nd hin_only hout_cov hstep_above o hres hrep
      hv harg hfit

/-- Zero-overhead `base = 0` specialization of `reduceResizableStateTransition` requiring no
`RDemonicExecAbove` proofs. -/
abbrev reduceResizableStateTransitionBaseZero (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (C : StateTransitionImpl P D w 0 params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = C.encode o v) → C.argMatch o rv)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂) :=
  reduceResizableStateTransition φ hArity C inRegs outRegs hin_nd hin_cov hin_only hout_cov
    (fun hx₀ hfr hpar hfit =>
      let ⟨y, he, hr, hp, hc⟩ := C.init_exec hx₀ hfr hpar hfit
      ⟨y, .of_base_zero he, hr, hp, hc⟩)
    (fun o hr hv ha hfit =>
      let ⟨y, s', a, n, he, hs, hd, hr', hc, hp⟩ := C.step_exec o hr hv ha hfit
      ⟨y, s', a, n, .of_base_zero he, hs, hd, hr', hc, hp⟩)

end Deterministic

/-! ## Randomized `Resizable.Randomized.StateTransitionImpl` reduction -/

section Randomized

variable {B : Basis} {r_ds k_init w base : ℕ}
variable {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
variable {params : Fin k_init → ℕ} {s₀ : D.State}

private theorem rand_init_exec (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (C : Randomized.StateTransitionImpl P D w base params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound s₀) →
      ∃ ν₀ : PMF (C.Seed × RData r_ds),
        ExecRCodeDistAbove w base P.initCode x₀ (ν₀.map Prod.snd) C.initTime
          (base + C.spaceBound s₀) ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
        ∀ p ∈ ν₀.support, C.rep p.1 s₀ p.2 ∧ C.potential p.1 p.2 ≤ C.initPotential ∧
          (∀ addr < base, p.2.mem addr = x₀.mem addr))
    {x₀ : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hfit : Fits w (base + (C.spaceBound s₀ + (r_ds + 1)))) :
    ∃ ν₀' : PMF (C.Seed × RData (resPhysRegs k_init inRegs.length outRegs.length)),
      ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).initCode x₀
        (ν₀'.map Prod.snd) ((resInitOverhead r_ds : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime)
        (base + (C.spaceBound s₀ + (r_ds + 1))) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀'.support,
        (ResRep base r_ds resBase w p.2 ∧ C.rep p.1 s₀ (decodeRPhys base r_ds p.2)) ∧
        dilation * C.potential p.1 (decodeRPhys base r_ds p.2) ≤ dilation * C.initPotential ∧
        (∀ addr < base, p.2.mem addr = x₀.mem addr) := by
  have hzero : ∀ a, base ≤ a → x₀.mem a = 0 := fun a ha => hx₀.zero_above (hfr₀ ▸ ha)
  obtain ⟨ν₀, hnu_ex, hseed, hsupp⟩ := hinit_above
    (initVirtRData_bounded P (fun j => hpar j ▸ hx₀.regs_fits _) (fun a _ => hx₀.mem_fits a)
      (hfr₀ ▸ hx₀.frontier_fits) hzero) rfl (initVirtRData_params P base params x₀.mem) (by fits)
  obtain ⟨hex, hfr_supp⟩ := reduceResizableSubroutineCode_initCode_dist φ hArity inRegs outRegs
    hfr₀ hzero hpar hfit hnu_ex
  refine ⟨ν₀.map fun p => (p.1, liftInitRData base x₀.regs p.2),
    by simpa only [PMF.map_comp, Function.comp_def] using hex,
    by simpa only [PMF.map_comp, Function.comp_def] using hseed, fun q hq => ?_⟩
  supp_cases hq with ⟨⟨θ, y⟩, hpy, rfl⟩
  obtain ⟨hrep, hpot, hcal⟩ := hsupp (θ, y) hpy
  obtain ⟨hylo, hyhi⟩ := hfr_supp y ((PMF.mem_support_map_iff ..).mpr ⟨(θ, y), hpy, rfl⟩)
  exact ⟨⟨liftInitRData_resRep (y := y) hx₀.regs_fits (C.bounded hrep) hylo (by fits),
      by simpa only [decodeRPhys_liftInitRData] using hrep⟩,
    by simpa only [decodeRPhys_liftInitRData] using Nat.mul_le_mul_left dilation hpot,
    fun addr hlt => (liftInitRData_mem_lt base x₀.regs y hlt).trans (hcal addr hlt)⟩

private theorem rand_step_exec (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (C : Randomized.StateTransitionImpl P D w base params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup) (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hstep_above : ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (RData r_ds))),
      (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ s, (∀ t ∈ ν.support, t.state = s) →
        ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ) →
      (∀ t ∈ ν.support,
        D.valid t.state o ∧ C.rep t.seed t.state t.data ∧ C.argMatch o t.data.regs ∧
        Fits w (base + C.peakSpaceBound t.state o)) →
      ∃ (μ_step :
          CoupledState C.Seed D.State (RData r_ds) → PMF (CoupledState C.Seed D.State (RData r_ds)))
        (T_step : CoupledState C.Seed D.State (RData r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          ExecRCodeDistAbove w base P.code t.data ((μ_step t).map CoupledState.data) (T_step t)
            (base + C.peakSpaceBound t.state o) ∧
          ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
            D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
            C.rep q.seed q.state q.data ∧ (∀ addr < base, q.data.mem addr = t.data.mem addr)) ∧
        (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
          ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
        (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞)))
    (o : D.Op)
    (ν' : PMF (CoupledState C.Seed D.State
      (RData (resPhysRegs k_init inRegs.length outRegs.length))))
    (hsingle : C.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed : ∀ s, (∀ t ∈ ν'.support, t.state = s) →
      ∀ θ, (ν'.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ)
    (hsupp : ∀ t ∈ ν'.support,
      D.valid t.state o ∧
      (ResRep base r_ds resBase w t.data ∧ C.rep t.seed t.state (decodeRPhys base r_ds t.data)) ∧
      argMatchPhys (resIndexedIn k_init outRegs.length inRegs) C.argMatch o t.data.regs ∧
      Fits w (base + (C.peakSpaceBound t.state o + (r_ds + 1)))) :
    ∃ (μ' : CoupledState C.Seed D.State (RData (resPhysRegs k_init inRegs.length outRegs.length)) →
          PMF (CoupledState C.Seed D.State
            (RData (resPhysRegs k_init inRegs.length outRegs.length))))
      (T' : CoupledState C.Seed D.State (RData (resPhysRegs k_init inRegs.length outRegs.length)) →
          ℝ≥0∞),
      (∀ t ∈ ν'.support,
        ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).code t.data
          ((μ' t).map CoupledState.data) (T' t)
          (base + (C.peakSpaceBound t.state o + (r_ds + 1))) ∧
        ∀ q ∈ (μ' t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧
          decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) C.decode o q.data.regs =
            some a ∧
          (ResRep base r_ds resBase w q.data ∧
            C.rep q.seed q.state (decodeRPhys base r_ds q.data)) ∧
          (∀ addr < base, q.data.mem addr = t.data.mem addr)) ∧
      (∀ s', (∀ q ∈ (ν'.bind μ').support, q.state = s') →
        ∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν'.bind μ').support, q.state = s') ∧
      (∑' t, ν' t * (T' t + ∑' q, μ' t q * ((dilation * C.potential q.seed
          (decodeRPhys base r_ds q.data) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν' t * (((dilation * C.charge t.state o + callOverhead inRegs.length outRegs.length :
          ℕ) : ℝ≥0∞) + ((dilation * C.potential t.seed (decodeRPhys base r_ds t.data) : ℕ) :
            ℝ≥0∞)) := by
  let rp := resPhysRegs k_init inRegs.length outRegs.length
  let ip := resIndexedIn k_init outRegs.length inRegs
  -- Phase 1: push `ν'` forward into the virtual entry distribution `ν` and apply `hstep_above`.
  let toV (t' : CoupledState C.Seed D.State (RData rp)) :
      CoupledState C.Seed D.State (RData r_ds) :=
    ⟨t'.seed, t'.state, entryVirtRData base ip t'.data⟩
  let ν := ν'.map toV
  have hpers (t' : CoupledState C.Seed D.State (RData rp)) :=
    entryVirtRData_persistent P base inRegs hin_only t'.data
  have hν_supp : ∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧
      C.argMatch o t.data.regs ∧ Fits w (base + C.peakSpaceBound t.state o) := by
    intro t ht
    supp_cases ht [ν] with ⟨t', ht', rfl⟩
    obtain ⟨hv, ⟨hres, hrep⟩, harg, hfit⟩ := hsupp t' ht'
    refine ⟨hv, C.rep_supported (hpers t') rfl (fun _ _ _ => rfl)
      (entryVirtRData_bounded base ip hres.bounded.regs_fits (C.bounded hrep)) hrep,
      entryVirtRData_argMatch base inRegs hin_nd harg, ?_⟩
    dsimp only [toV]
    fits
  have hν_single : C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s := fun hs => by
    obtain ⟨s, hs'⟩ := hsingle hs
    exact ⟨s, fun t ht => by
      supp_cases ht [ν] with ⟨t', ht', rfl⟩
      exact hs' t' ht'⟩
  have hν_seed : ∀ s, (∀ t ∈ ν.support, t.state = s) →
      ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ := fun s hs θ => by
    simpa only [ν, PMF.map_comp, Function.comp_def] using
      hseed s (fun t' ht' => hs (toV t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)) θ
  obtain ⟨μ, T, hstep, hseed', hsingle', hamort⟩ := hstep_above o ν hν_single hν_seed hν_supp
  -- Phase 2: define the lifted transition kernel `μ'` and time bound `T'`, checking seed/state.
  let ov : ℝ≥0∞ := (callOverhead inRegs.length outRegs.length : ℝ≥0∞)
  let μ' (t' : CoupledState C.Seed D.State (RData rp)) :=
    (μ (toV t')).map fun q =>
      (⟨q.seed, q.state, resExitRData k_init inRegs.length base outRegs t'.data.regs q.data⟩ :
        CoupledState C.Seed D.State (RData rp))
  let T' (t' : CoupledState C.Seed D.State (RData rp)) : ℝ≥0∞ := (dilation : ℝ≥0∞) * T (toV t') + ov
  have hbind_seed : (ν'.bind μ').map CoupledState.seed = (ν.bind μ).map CoupledState.seed := by
    simp only [ν, μ', PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  refine ⟨μ', T', fun t' ht' => ?_, fun s' hs' θ' => hbind_seed ▸ hseed' s' (fun q hq => by
      supp_cases hq [ν] with ⟨_, ⟨t', ht', rfl⟩, htq⟩
      exact hs' _ ((PMF.mem_support_bind_iff ..).mpr
        ⟨t', ht', (PMF.mem_support_map_iff ..).mpr ⟨q, htq, rfl⟩⟩)) θ',
    fun hs => by
      obtain ⟨s', hs'⟩ := hsingle' hs
      exact ⟨s', fun q' hq' => by
        supp_cases hq' [μ'] with ⟨t', ht', q, hq, rfl⟩
        exact hs' q ((PMF.mem_support_bind_iff ..).mpr
          ⟨toV t', (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩, hq⟩)⟩, ?_⟩
  · -- Phase 3: lift execution and postcondition invariants pointwise on `ν'.support`.
    obtain ⟨_, ⟨hres, hrep⟩, _, hfit⟩ := hsupp t' ht'
    obtain ⟨hlo, _, _⟩ := C.frontier_le hrep
    have hge : base + (r_ds + 1) ≤ t'.data.frontier := hres.base_add_slots_le hlo
    obtain ⟨hex, hqsupp⟩ := hstep (toV t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have hfit' : Fits w (base + C.peakSpaceBound t'.state o + (r_ds + 1)) := by
      simpa only [Nat.add_assoc] using hfit
    obtain ⟨hw, hfr_supp⟩ := reduceResizableSubroutineCode_code_dist φ hArity inRegs outRegs
      hres.base_eq hge hfit' (resIndexedIn_agree inRegs hin_nd t'.data.regs) hex
    refine ⟨by
      rw [← Nat.add_assoc]
      simpa only [μ', T', ov, PMF.map_comp, Function.comp_def] using hw, fun q' hq' => ?_⟩
    supp_cases hq' [μ'] with ⟨q, hq, rfl⟩
    obtain ⟨a, hst, hdec, hqrep, hqcal⟩ := hqsupp q hq
    obtain ⟨hylo, hyhi⟩ := hfr_supp q.data ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
    exact ⟨a, hst, (decodeOutPhys_resExitRData base outRegs hout_cov t'.data.regs o q.data).trans
      hdec,
      ⟨resExitRData_resRep outRegs hres.bounded.regs_fits hres.base_eq
        (C.bounded hqrep) hylo (by fits),
        by simpa only [decodeRPhys_resExitRData] using hqrep⟩,
      fun addr hlt =>
        (resExitRData_mem_lt k_init inRegs.length base outRegs t'.data.regs q.data hlt).trans
          ((hqcal addr hlt).trans (entryVirtRData_mem_lt base ip t'.data hlt))⟩
  · -- Phase 4: rescale the amortized expectation inequality by `dilation` plus `callOverhead`.
    have hlhs : (∑' t', ν' t' * (T' t' + ∑' q', μ' t' q' * ((dilation * C.potential q'.seed
        (decodeRPhys base r_ds q'.data) : ℕ) : ℝ≥0∞))) =
        (dilation : ℝ≥0∞) * (∑' t, ν t * (T t + ∑' q, μ t q *
          (C.potential q.seed q.data : ℝ≥0∞))) + ov := by
      rw [Cslib.Probability.PMF.tsum_map_mul, ← Cslib.Probability.PMF.tsum_mul_affine ν']
      refine Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' _ => ?_
      have hin := Cslib.Probability.PMF.tsum_mul_affine (μ (toV t'))
        (fun q => (C.potential q.seed q.data : ℝ≥0∞)) (dilation : ℝ≥0∞) 0
      simp only [add_zero] at hin
      dsimp only [μ', T']
      rw [Cslib.Probability.PMF.tsum_map_mul]
      simp_rw [decodeRPhys_resExitRData, Nat.cast_mul, hin]
      ring
    rw [hlhs]
    refine (add_le_add (mul_le_mul_right hamort _) le_rfl).trans_eq ?_
    rw [Cslib.Probability.PMF.tsum_map_mul, ← Cslib.Probability.PMF.tsum_mul_affine ν']
    refine Cslib.Probability.PMF.tsum_mul_congr_support ν' fun t' ht' => ?_
    obtain ⟨_, ⟨_, hrep⟩, _, _⟩ := hsupp t' ht'
    have hpot := C.potential_supported (hpers t') rfl (fun _ _ _ => rfl) hrep
    dsimp only [toV]
    rw [hpot]
    simp only [Nat.cast_add, Nat.cast_mul, ov]
    ring

/-- Reduce any randomized `Resizable.Randomized.StateTransitionImpl` certificate down to
`resPhysRegs k_init inRegs.length outRegs.length` registers (`1` persistent register `resBase`),
preserving `Seed`, `seedLaw`, `seedSlack`, and `singleState` verbatim and shifting `spaceBound` and
`peakSpaceBound` by `+ (r_ds + 1)`. -/
@[expose] noncomputable def reduceResizableRandStateTransition (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = C.encode o v) → C.argMatch o rv)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound s₀) →
      ∃ ν₀ : PMF (C.Seed × RData r_ds),
        ExecRCodeDistAbove w base P.initCode x₀ (ν₀.map Prod.snd) C.initTime
          (base + C.spaceBound s₀) ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
        ∀ p ∈ ν₀.support, C.rep p.1 s₀ p.2 ∧ C.potential p.1 p.2 ≤ C.initPotential ∧
          (∀ addr < base, p.2.mem addr = x₀.mem addr))
    (hstep_above : ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (RData r_ds))),
      (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ s, (∀ t ∈ ν.support, t.state = s) →
        ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ) →
      (∀ t ∈ ν.support,
        D.valid t.state o ∧ C.rep t.seed t.state t.data ∧ C.argMatch o t.data.regs ∧
        Fits w (base + C.peakSpaceBound t.state o)) →
      ∃ (μ_step :
          CoupledState C.Seed D.State (RData r_ds) → PMF (CoupledState C.Seed D.State (RData r_ds)))
        (T_step : CoupledState C.Seed D.State (RData r_ds) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          ExecRCodeDistAbove w base P.code t.data ((μ_step t).map CoupledState.data) (T_step t)
            (base + C.peakSpaceBound t.state o) ∧
          ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
            D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
            C.rep q.seed q.state q.data ∧ (∀ addr < base, q.data.mem addr = t.data.mem addr)) ∧
        (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
          ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
        (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞))) :
    Randomized.StateTransitionImpl (reduceResizableSubroutineCode φ P inRegs outRegs)
      D w base params s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  spaceBound s := C.spaceBound s + (r_ds + 1)
  peakSpaceBound s o := C.peakSpaceBound s o + (r_ds + 1)
  initTime := (resInitOverhead r_ds : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + callOverhead inRegs.length outRegs.length
  rep θ s z := ResRep base r_ds resBase w z ∧ C.rep θ s (decodeRPhys base r_ds z)
  potential θ z := dilation * C.potential θ (decodeRPhys base r_ds z)
  encode := encodePhys (resIndexedIn k_init outRegs.length inRegs) C.encode
  argMatch := argMatchPhys (resIndexedIn k_init outRegs.length inRegs) C.argMatch
  decode := decodeOutPhys (resIndexedOut k_init inRegs.length outRegs) C.decode
  singleState := C.singleState
  bounded := fun ⟨hres, _⟩ => hres.bounded
  frontier_le := fun ⟨hres, hrep⟩ => by
    obtain ⟨hlo, hhi, _⟩ := C.frontier_le hrep
    simpa only [reduceResizableSubroutineCode_baseReg] using hres.frontier_le hlo hhi
  rep_supported {θ s z z'} hreg hfr hmem hb' := fun ⟨hres, hrep⟩ => by
    have hlo := (C.frontier_le hrep).1
    have hge := hres.base_add_slots_le hlo
    refine ⟨hres.of_agree (hreg resBase (by simp [reduceResizableSubroutineCode_input]))
        hfr (hmem base le_rfl) hb',
      C.rep_supported (x := decodeRPhys base r_ds z) (x' := decodeRPhys base r_ds z')
        (fun i _ => decodeRPhys_regs_eq hge hmem i) (congrArg (· - (r_ds + 1)) hfr)
        (fun _ ha1 ha2 => decodeRPhys_mem_eq hmem ha1 ha2)
        (decodeRPhys_bounded hb' (by simpa only [decodeRPhys, hfr] using hlo)) hrep⟩
  potential_supported {θ s z z'} _ hfr hmem := fun ⟨hres, hrep⟩ => by
    have hge := hres.base_add_slots_le (C.frontier_le hrep).1
    exact congrArg (dilation * ·)
      (C.potential_supported (x := decodeRPhys base r_ds z) (x' := decodeRPhys base r_ds z')
        (fun i _ => decodeRPhys_regs_eq hge hmem i) (congrArg (· - (r_ds + 1)) hfr)
        (fun _ ha1 ha2 => decodeRPhys_mem_eq hmem ha1 ha2) hrep)
  arguments_fit o hv q _ := by
    exact encodePhys_fit (C.arguments_fit o hv) (resIndexedIn_only P inRegs hin_only) q
  encode_matches o regs := by
    simp only [reduceResizableSubroutineCode_input]
    exact encodePhys_matches (resIndexedIn_ne_base inRegs) (resIndexedIn_fst_nodup inRegs)
      (resIndexedIn_cov inRegs (hin_cov o)) regs
  init_exec hx₀ hfr hpar hfit := by
    rw [reduceResizableSubroutineCode_initParams] at hpar
    exact rand_init_exec φ hArity C inRegs outRegs hinit_above hx₀ hfr hpar hfit
  step_exec o ν hsingle hseed hsupp := by
    exact rand_step_exec φ hArity C inRegs outRegs hin_nd hin_only hout_cov hstep_above o ν hsingle
      hseed hsupp

/-- Zero-overhead `base = 0` specialization of `reduceResizableRandStateTransition` requiring no
`ExecRCodeDistAbove` proofs. -/
noncomputable abbrev reduceResizableRandStateTransitionBaseZero (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w 0 params s₀)
    (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = C.encode o v) → C.argMatch o rv)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂) :=
  reduceResizableRandStateTransition φ hArity C inRegs outRegs hin_nd hin_cov hin_only hout_cov
    (fun hx₀ hfr hpar hfit =>
      let ⟨ν₀, he, hs, hsp⟩ := C.init_exec hx₀ hfr hpar hfit
      ⟨ν₀, .of_base_zero he, hs, hsp⟩)
    (fun o ν hsi hse hsp =>
      let ⟨μ, T, hst, hse', hsi', ham⟩ := C.step_exec o ν hsi hse hsp
      ⟨μ, T, fun t ht =>
        let ⟨he, hq⟩ := hst t ht
        ⟨.of_base_zero he, hq⟩, hse', hsi', ham⟩)

end Randomized

end Cslib.DataStructure.WordRAM.Resizable.RegisterReduce
