/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.DataStructure
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftRand
import CslibFrontier.Computability.WordRAM.AddressSpace.RandomizedRename
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-! Integration witnesses for bounded deterministic and randomized lifting into `AddressSpace`
(`of_execBounded`, `of_realizesBounded`, `of_execCodeDistBounded`) and `CodeExecDist.rename`,
including untouched non-target ports and `w ≤ width` on `ThreeAddressSpacePort`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceLift

open scoped ENNReal Cslib.WordRAM
open Cslib.DataStructure
open Cslib.WordRAM (Basis Fits AddressSpaceSig AddressSpace ExecBounded ExecCodeDistBounded
  ExecRandBounded)
open Cslib.WordRAM.AddressSpace

private abbrev sig3 : AddressSpaceSig ThreeAddressSpacePort :=
  ThreeAddressSpaceSig (.readWrite .full) .fixed

example {w : ℕ} {x : Data ThreeAddressSpacePort 2}
    (hw : w ≤ (x.addressSpaces .state).width)
    (h1 : 1 ≤ (x.addressSpaces .state).frontier)
    (hregs : ∀ i, Fits w (x.regs i))
    (hm0 : Fits w ((x.addressSpaces .state).mem 0))
    (ha : x.regs 0 = 0) :
    CodeExecPeak (σ := sig3) (B := .exact) w
      (Code.ofCode ThreeAddressSpacePort.state rfl (.op (.store 0 1))) x
      (fun z peak =>
        (z.addressSpaces .state).mem 0 = x.regs 1 ∧
        z.addressSpaces .input = x.addressSpaces .input ∧
        z.addressSpaces .output = x.addressSpaces .output ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) 1 := by
  have hb := ExecBounded.store (B := .exact) (w := w) (L := 1) (a := 0) (s := 1)
    (x := x.toWordRAMData .state) (by simp [Data.toWordRAMData, ha])
  refine (CodeExecPeak.of_execBounded (σ := sig3) (t := ThreeAddressSpacePort.state) rfl hw h1
    hregs (fun a ha1 => Nat.lt_one_iff.mp ha1 ▸ hm0) hb).mono ?_ le_rfl
  rintro _ peak ⟨rfl, hpk⟩
  refine ⟨by simp [Data.toWordRAMData, ha], ?_, ?_, hpk⟩
  · exact Data.embedWordRAM_addressSpaces_ne (by simp) _ _
  · exact Data.embedWordRAM_addressSpaces_ne (by simp) _ _

private theorem realizesBounded_read :
    Cslib.WordRAM.Realization.RealizesBounded .exact
      (fun a : ℕ => Memory.read a)
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example :
    ∃ (n C : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin 1 → Fin r) → (Fin (1 + n + 1) → Fin r) →
        Cslib.WordRAM.Code .exact r),
      Cslib.WordRAM.Realization.Realizes.SpecBounded .exact (fun a : ℕ => Memory.read a)
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
        (fun _ _ _ => True) (fun _ _ => 0) n C emit ∧
      let r := 1 + n + 1 + 2
      let tmp : Fin (1 + n + 1) → Fin r := Fin.castAdd 2
      let src : Fin 1 → Fin r := fun _ => ⟨1 + n + 1, by omega⟩
      let fReg : Fin r := ⟨1 + n + 2, by omega⟩
      ∀ {w : ℕ} (store : Cslib.WordRAM.AddressSpaceStore ThreeAddressSpacePort),
        store.Bounded → (store .state).width = w → 1 ≤ (store .state).frontier → Fits w 1 →
        ∃ bound, CodeExecPeak (σ := sig3) w
          (Code.ofCode ThreeAddressSpacePort.state rfl (emit fReg src tmp))
          ⟨fun i => if i = fReg then 1 else 0, store⟩
          (fun z peak =>
            z.regs (tmp (Fin.castAdd (n + 1) 0)) = (store .state).mem 0 ∧
            z.regs (src 0) = 0 ∧ z.regs fReg = 1 ∧
            z.addressSpaces = store ∧ ∀ i, peak i = (store i).frontier) bound := by
  obtain ⟨n, C, emit, hspec₀⟩ := realizesBounded_read
  refine ⟨n, C, emit, hspec₀, ?_⟩
  intro r tmp src fReg w store hs hw hfr h1w
  let x : Data ThreeAddressSpacePort r := ⟨fun i => if i = fReg then 1 else 0, store⟩
  have hxb : x.Bounded w := ⟨fun i => by by_cases hi : i = fReg <;> simp [x, hi, h1w], hs⟩
  have hd (i : Fin 1) (j : Fin (1 + n + 1)) : src i ≠ tmp j := fun hij => by
    have := congrArg Fin.val hij
    dsimp [src, tmp] at this
    omega
  have hf (j : Fin (1 + n + 1)) : tmp j ≠ fReg := fun hj => by
    have := congrArg Fin.val hj
    dsimp [fReg, tmp] at this
    omega
  have hsf (i : Fin 1) : src i ≠ fReg := fun h => by
    have := congrArg Fin.val h
    dsimp [src, fReg] at this
    omega
  have hxF : x.regs fReg = 1 := ite_eq_left rfl
  have hin : x.regs ∘ src = (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding 0 :=
    funext fun i => ite_eq_right (hsf i)
  have hv : (Memory.spec w).ValidHistory
      (Cslib.WordRAM.Realization.memoryState fReg (x.toWordRAMData .state))
      ((Memory.spec w).clientHistory
        (Cslib.WordRAM.Realization.memoryState fReg (x.toWordRAMData .state))
        (Memory.read 0)) :=
    ⟨show 0 < x.regs fReg from hxF ▸ Nat.one_pos, trivial⟩
  have hnoalloc : ((Memory.spec w).clientState
      (Cslib.WordRAM.Realization.memoryState fReg (x.toWordRAMData .state))
      (Memory.read 0)).frontier ≤ (x.addressSpaces .state).frontier :=
    show x.regs fReg ≤ (store .state).frontier from hxF ▸ hfr
  have hspec : Cslib.WordRAM.Realization.Realizes.SpecBounded .exact
      (fun a : ℕ => Memory.read a) _ _ (fun _ _ _ => True) (fun _ _ => 0) n C emit := hspec₀
  obtain ⟨y, hexec, hm, hout, hframe⟩ :=
    CodeExecPeak.of_realizesBounded (σ := sig3) (t := ThreeAddressSpacePort.state) rfl @hspec
      fReg src tmp (Fin.castAdd_injective _ _) hd hf hsf
      0 hw.ge (hxb.toWordRAMData hw.le) hin trivial hv hnoalloc
  have hymem : y.mem = (store .state).mem := congrArg Memory.State.mem hm
  have hyfr : y.regs fReg = 1 := (congrArg Memory.State.frontier hm).trans hxF
  have hysrc : y.regs (src 0) = 0 :=
    (hframe _ (hsf 0) fun j => (hd 0 j).symm).trans (ite_eq_right (hsf 0))
  refine ⟨_, hexec.mono ?_ le_rfl⟩
  rintro _ peak ⟨rfl, hpk⟩
  refine ⟨hout 0, hysrc, hyfr, funext fun i => ?_, hpk⟩
  rcases eq_or_ne i ThreeAddressSpacePort.state with rfl | hne
  · cases hst : store .state
    simp [x, hymem, hst]
  · exact Data.embedWordRAM_addressSpaces_ne hne x y

example {w : ℕ} {x : Data ThreeAddressSpacePort 3} (hx : x.Bounded w)
    (hw : (x.addressSpaces .state).width = w)
    (h1 : 1 ≤ (x.addressSpaces .state).frontier)
    (ha : x.regs 0 = 0) :
    let emb : Fin 2 → Fin 3 := Fin.castSucc
    let c : Cslib.WordRAM.Code .exact 2 := .seq (.rand 1 1) (.op (.store 0 1))
    ∃ μ, CodeExecDist (σ := sig3) w
      ((Code.ofCode ThreeAddressSpacePort.state rfl c).rename emb) x
      (fun i => (x.addressSpaces i).frontier) 2 μ ∧
      ∀ z ∈ μ.support, z.regs 2 = x.regs 2 ∧
        z.addressSpaces .input = x.addressSpaces .input := by
  intro emb c
  let u := (x.comap emb).toWordRAMData .state
  have hrb : ExecRandBounded (B := .exact) w 1 c u (do
      let k ← Cslib.ProbComp.unifFin (u.regs 1)
      pure ((u.set 1 k.val).write 0 k.val, 1 + 1)) := by
    refine ExecRandBounded.rand_seq_det rfl (hx.1 (emb 1)) fun k => ?_
    have hk0 : (u.set 1 k.val).regs 0 = 0 := ha
    have hk1 : (u.set 1 k.val).regs 1 = k.val := by simp
    simpa [hk0, hk1] using Cslib.WordRAM.ExecBoundedExact.op (B := .exact) (w := w) (L := 1)
      (o := .store 0 1) (x := u.set 1 k.val)
      (show (u.set 1 k.val).regs 0 < 1 by simp [hk0]) rfl
  have hd : ExecCodeDistBounded w 1 c u _ 2 :=
    (ExecCodeDistBounded.of_execRandBounded hrb).mono <| by
      rw [Cslib.ProbComp.expect_bind]
      simp [Cslib.ProbComp.expect_pure, Cslib.ProbComp.expect_const]
  have hlift := CodeExecDist.of_execCodeDistBounded (σ := sig3)
    (t := ThreeAddressSpacePort.state) (x := x.comap emb)
    (peakBound := fun i => (x.addressSpaces i).frontier) rfl
    (fun _ => le_rfl) hw.ge h1 (fun i => hx.1 (emb i))
    (fun a _ => (hx.toWordRAMData hw.le).2 a) hd
  refine ⟨_, hlift.rename (Fin.castSucc_injective 2), fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  refine ⟨Data.extend_regs_of_notMem _ _ (by decide), ?_⟩
  exact Data.embedWordRAM_addressSpaces_ne (by simp) _ _

end CslibFrontierTests.WordRAMAddressSpaceLift
