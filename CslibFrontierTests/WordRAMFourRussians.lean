/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.Compile
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildPrefix
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Four-Russians Compilation and Word-Aligned Backend Regression Tests

Covers `extendBitOps` per-op caps, `prefixIndex`, `StorageBackend.wordAligned` equations +
`Tabulatable.ofStep` initialization triples, `LookupEmitter.wordAligned`, and non-vacuous execution
checks for `compileCode`, `compileCodeReloc`, `compileRCodeReloc`, and `buildPrefixTableCode`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussians

open Cslib
open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.WordRAM.Realization
open Cslib.WordRAM.FourRussians Cslib.Probability
open Cslib.DataStructure Cslib.DataStructure.Memory

/-! ## Concrete `extendBitOps` and `prefixIndex` -/

private def oneOps : Fin 1 → BitOp := ![popcountBitOp]
private def oneCaps? : Fin 1 → Option ℕ := fun _ => some 1

example : prefixIndex 0 0 = 1 := rfl
example : prefixIndex 2 3 = 7 := rfl
example : prefixIndex 2 3 ≠ prefixIndex 3 3 := by decide
example : ¬(extendBitOps .standard oneOps oneCaps?).ReadsWidth (.inr (0 : Fin 1)) := by
  simp [extendBitOps]

/-! ## `StorageBackend.wordAligned` equations and `Tabulatable.ofStep` -/

private abbrev concreteLayout : TableLayout := ⟨0, 2, 2, 16⟩
private abbrev concreteMem : Memory.State := ⟨fun _ => 0, 10⟩

private theorem concreteMem_wf : Memory.WellFormed 16 concreteMem :=
  ⟨by decide, fun _ => by simp⟩

example : StorageBackend.wordAligned.words 4 2 16 = 4 := by simp
example : StorageBackend.wordAligned.lookupCost = 1 ∧ StorageBackend.wordAligned.writeCost = 1 := by
  simp
example : StorageBackend.wordAligned.read concreteLayout
    (StorageBackend.wordAligned.write concreteLayout concreteMem.mem 1 3) 1 = 3 := by
  simp [concreteLayout]

private def trivialConstTable (S : StorageBackend)
    (hone : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s) :
    Tabulatable S (WordEncoding.encode (α := Unit)) (fun _ => 2) (fun _ => 2)
      (fun _ => 2 * (0 + S.writeCost)) (fun _ _ => 1)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 2 ∧ L.entryBits = 2) :=
  Tabulatable.ofStep S (WordEncoding.encode (α := Unit)) (fun _ => 2) (fun _ => 2)
    (fun _ => 0) (fun _ _ => 1)
    (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 2 ∧ L.entryBits = 2)
    (fun h => h) (fun _ _ => by decide) (fun _ => pure 1) hone
    (by
      realize
      obtain ⟨hw, hv, _, _⟩ := h
      rw [← hw]
      exact (by decide : 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by
        have h1 := hv.1.2.1
        have h2 := hv.2.2
        omega)))
    (fun hwf _ _ hprev => Memory.FramedTriple.pure ⟨rfl, hwf, rfl, hprev⟩)

example : Memory.FramedTriple 16 concreteMem
    (do
      (trivialConstTable StorageBackend.wordAligned
        StorageBackend.wordAligned_one_le_writeMem).initProg ((), concreteLayout)
      StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
    3 (StorageBackend.wordAligned.region concreteLayout)
    fun r t => r = 1 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps concreteMem.frontier := by
    simp [concreteLayout]
  have htriple : Memory.FramedTriple 16 concreteMem
      (do
        (trivialConstTable StorageBackend.wordAligned
          StorageBackend.wordAligned_one_le_writeMem).initProg ((), concreteLayout)
        StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
      (2 * (0 + StorageBackend.wordAligned.writeCost) + StorageBackend.wordAligned.lookupCost)
      (StorageBackend.wordAligned.region concreteLayout)
      fun r t => r = 1 ∧ t.frontier = 10 := by
    refine Memory.FramedTriple.bind_same
      (((trivialConstTable StorageBackend.wordAligned
        StorageBackend.wordAligned_one_le_writeMem).triple_init concreteMem_wf
          ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
    intro _ t ⟨hfr, _, hrep⟩
    have hok' : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps t.frontier := hfr ▸ hok
    have hlk : Memory.FramedTriple 16 t (StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
        StorageBackend.wordAligned.lookupCost ∅ fun r u => r = 1 ∧ u = t :=
      (StorageBackend.wordAligned.triple_lookup hok' (by decide)).mono le_rfl
        fun _ _ ⟨hr, ht⟩ => ⟨hr.trans (hrep 1 (by decide)), ht⟩
    exact (hlk.frame_mono (Set.empty_subset _)).mono le_rfl
      fun r _ ⟨hr, hu⟩ => ⟨hr, hu ▸ hfr⟩
  simpa using htriple

/-! ## Non-vacuous `LookupEmitter.wordAligned`, `compileCode`, and relocated checks -/

private abbrev oneLayout : TableLayout := ⟨0, 4, 1, 8⟩

private abbrev oneBank : TableBank StorageBackend.wordAligned 1 :=
  ⟨![oneLayout], ![1], oneOps, 4⟩

private def oneTabMem : ℕ → ℕ
  | 3 => 1
  | _ => 0

private theorem oneBank_ok : oneBank.Ok 8 := by
  refine ⟨by decide, fun i => ?_⟩
  fin_cases i
  exact ⟨rfl, ⟨by decide, by decide, by simp⟩, by decide, by decide⟩

private theorem oneTabMem_bounded (a : ℕ) : Fits 8 (oneTabMem a) := by
  unfold oneTabMem
  split <;> decide

private theorem oneBank_rep (mem : ℕ → ℕ) (h : ∀ a < 4, mem a = oneTabMem a) :
    oneBank.Rep mem := by
  intro i k x hk
  fin_cases i
  have hk01 : k = 0 ∨ k = 1 := by
    have : k ≤ 1 := hk
    omega
  rcases hk01 with rfl | rfl <;> fin_cases x <;>
    · rw [StorageBackend.wordAligned_read]
      dsimp only [oneLayout, prefixIndex]
      norm_num only
      rw [h _ (by decide)]
      decide

private theorem oneBank_region_lt (a : ℕ) (ha : a ∈ oneBank.region) : 0 ≤ a ∧ a < 4 := by
  simp only [TableBank.region, Set.mem_iUnion, StorageOps.region, Set.mem_Ico,
    StorageBackend.wordAligned_words] at ha
  obtain ⟨w, ha0, ha4⟩ := ha
  fin_cases w
  exact ⟨ha0, ha4⟩

private theorem oneBank_hcaps (i : Fin 1) :
    ∃ cap, oneCaps? i = some cap ∧ cap ≤ oneBank.caps i := by
  fin_cases i
  exact ⟨1, rfl, le_rfl⟩

example :
    let c : Code (extendBitOps .standard oneOps oneCaps?) 3 :=
      .op (.alu (.inr (0 : Fin 1)) 0 ![1, 2])
    let x : Data 3 := ⟨![0, 1, 1], oneTabMem⟩
    let y := x.set 0 1
    let x' := embedData (Fin.append oneBank.env (fun _ => 0)) x
    let y' := embedData (Fin.append oneBank.env (fun _ => 0)) y
    LookupEmitter.wordAligned.nScr = 1 ∧ LookupEmitter.wordAligned.cost = 5 ∧
      ¬(compileCode LookupEmitter.wordAligned 1 c).ReadsWidth ∧
      ExecWithin 8 (compileCode LookupEmitter.wordAligned 1 c) x' y'
        (max 1 (LookupEmitter.wordAligned.cost + LookupEmitter.wordAligned.nScr) * 1) ∧
      y'.regs (Fin.castAdd _ 0) = 1 ∧ y'.regs (Fin.castAdd _ 0) ≠ x.regs 0 := by
  intro c x y x' y'
  have hp : popcountBitOp 1 1 = 1 := by decide
  have hf : Fits 8 1 := by decide
  have hev : Op.eval 8 (.alu (.inr (0 : Fin 1)) 0 ![1, 2] :
      Op (extendBitOps .standard oneOps oneCaps?) 3) x = some y := by
    simp only [Op.eval, extendBitOps, oneOps, oneCaps?, Data.put, x]
    norm_num [Option.bind]
    exact ⟨by simpa [hp] using hf, by simp [hp, y, x]⟩
  have ht : TraceExec 8 c x y 1 [] := by
    simpa [c, Op.probes] using TraceExec.op hev
  have hrep : oneBank.Rep x.mem := oneBank_rep _ fun _ _ => rfl
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, oneTabMem_bounded⟩
  have he := compileCode_traceExec LookupEmitter.wordAligned oneBank rfl oneBank_hcaps
    oneBank_ok hrep hx ht (fun _ h => absurd h (by simp [Probe.writes]))
  refine ⟨LookupEmitter.wordAligned_nScr, LookupEmitter.wordAligned_cost,
    compileCode_not_readsWidth _ _ _ id, he, ?_, ?_⟩ <;>
    simp [y', y, Data.set, x]

example :
    let E := LookupEmitter.wordAligned
    let c : Code (extendBitOps .standard oneOps oneCaps?) 2 := .op (.load 0 1)
    let x : Data 2 := ⟨![0, 0], fun a => if a = 0 then 42 else 0⟩
    let y := x.set 0 42
    ExecBounded 8 10 (compileCodeReloc E 1 c) (relocEmb E oneBank 0 4 oneTabMem x)
      (relocEmb E oneBank 0 4 oneTabMem y) (max 5 (E.cost + max 1 E.nScr) * 1) ∧
      (relocEmb E oneBank 0 4 oneTabMem y).regs (Fin.castAdd _ 0) = 42 ∧
      (relocEmb E oneBank 0 4 oneTabMem y).mem 4 = 42 := by
  intro E c x y
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide,
    fun a => by
      dsimp only [x]
      split_ifs <;> decide⟩
  have he : ExecBounded 8 1 c x y 1 := by
    simpa [y, x] using ExecBounded.load (B := extendBitOps .standard oneOps oneCaps?)
      (w := 8) (L := 1) (d := 0) (a := 1) (x := x) (by decide)
  have hr := compileCodeReloc_execBounded (L' := 10) (base := 0) (len := 4) E oneBank rfl
    oneBank_hcaps oneBank_ok oneTabMem (oneBank_rep _ fun _ _ => rfl)
    (fun a _ _ => oneTabMem_bounded a) (by decide)
    oneBank_region_lt (by decide) (by decide) (by decide) hx he
  refine ⟨hr, ?_, ?_⟩
  · simp [y, Data.set]
  · simp [memInsert, y, Data.set, x]

example :
    let E := LookupEmitter.wordAligned
    let c : RCode (extendBitOps .standard oneOps oneCaps?) 1 := .grow 0
    let z : RData 1 := ⟨![0], fun _ => 0, 1⟩
    ¬(compileRCodeReloc E 1 c).ReadsWidth ∧
      RDemonicExec 8 6 (compileRCodeReloc E 1 c) (relocEmbR E oneBank 4 oneTabMem z)
        (max 5 (E.cost + max 1 E.nScr) * 1)
        (fun y' => ∃ y : RData 1, y' = relocEmbR E oneBank 4 oneTabMem y ∧
          (y.frontier = 2 ∧ y.regs 0 = 1) ∧ y.Bounded 8) ∧
      (relocEmbR E oneBank 4 oneTabMem ⟨![1], fun _ => 0, 2⟩).frontier = 6 := by
  intro E c z
  have hz : z.Bounded 8 := ⟨⟨fun i => by
      fin_cases i
      simp [z],
    fun _ => by simp [z]⟩, by decide, fun _ _ => rfl⟩
  have hd : RDemonicExec 8 2 c z 1 (fun y => y.frontier = 2 ∧ y.regs 0 = 1) :=
    RDemonicExec.grow (by decide) (by decide) fun _ _ =>
      ⟨rfl, by simp [z, Function.update_self]⟩
  have hr := compileRCodeReloc_demonicExec (len := 4) E oneBank rfl oneBank_hcaps
    oneBank_ok oneTabMem (oneBank_rep _ fun _ _ => rfl)
    (fun a _ => oneTabMem_bounded a) (by decide) (by decide) hz hd
  refine ⟨compileRCodeReloc_not_readsWidth _ _ _ id, hr, ?_⟩
  simp

example {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ} (bank : TableBank S q)
    (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (v : Fin (4 * q + 1))
    (j : Fin (max 1 E.nScr)) :
    let d : Data (r + (4 * q + 3 + max 1 E.nScr)) :=
      ⟨Fin.append x.regs
          (Fin.append (Fin.append (m := 4 * q + 1) (n := 2) bank.env ![base, len]) (fun _ => 0)),
        memInsert base len tabMem x.mem⟩
    d = relocEmb E bank base len tabMem x ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 2 v))) = bank.env v ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))) =
        base ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))) =
        len ∧
      (relocEmb E bank base len tabMem x).regs (Fin.natAdd r (Fin.natAdd (4 * q + 3) j)) = 0 := by
  intro d
  refine ⟨Data.ext (funext (Fin.addCases (fun i => by simp [d]) (fun u => by simp [d])))
      (by simp [d]),
    by simp, by simp, by simp, by simp⟩

example {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ} (bank : TableBank S q)
    (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) (v : Fin (4 * q + 1))
    (j : Fin (max 1 E.nScr)) :
    let d : RData (r + (4 * q + 3 + max 1 E.nScr)) :=
      ⟨Fin.append z.regs
          (Fin.append (Fin.append (m := 4 * q + 1) (n := 2) bank.env ![0, len]) (fun _ => 0)),
        memInsert 0 len tabMem z.mem, z.frontier + len⟩
    d = relocEmbR E bank len tabMem z ∧
      (relocEmbR E bank len tabMem z).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 2 v))) = bank.env v ∧
      (relocEmbR E bank len tabMem z).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))) =
        0 ∧
      (relocEmbR E bank len tabMem z).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))) =
        len ∧
      (relocEmbR E bank len tabMem z).regs (Fin.natAdd r (Fin.natAdd (4 * q + 3) j)) = 0 := by
  intro d
  refine ⟨RData.ext (funext (Fin.addCases (fun i => by simp [d]) (fun u => by simp [d])))
      (by simp [d]) (by simp [d]),
    by simp, by simp, by simp, by simp⟩

/-! ## `buildPrefixTableCode` -/

private def doubleMemProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.bin .add 1 1 1), .halt 1]

private theorem doubleMemProg_eval (k : ℕ) (x : Fin (2 ^ k)) (hk : k ≤ 1) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) doubleMemProg (.init [k, x.val]) (2 * x.val) t := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> fin_cases x <;>
    exact ⟨4, by decide, Executes.of_run (fuel := 4) (by
      simp [run, WordRAM.step, WordRAM.State.init, Data.init, doubleMemProg, Op.eval, Op.bin,
        StandardOp.eval, BinOp.eval, Data.put, Data.set, Fits])⟩

example :
    let x : Data 18 :=
      { regs := fun i =>
          if i.val = 5 then 32
          else if i.val = 6 then 7
          else if i.val = 7 then 60
          else if i.val = 8 then 1
          else 0
        mem := fun a => if 32 ≤ a ∧ a < 48 then 0 else if a = 60 then 99 else a + 1 }
    (∃ y, ExecBounded 6 64 (buildPrefixTableCode doubleMemProg 2) x y 3948 ∧
        y.mem 60 = 0 ∧ y.mem 61 = 0 ∧ y.mem 62 = 0 ∧ y.mem 63 = 2 ∧
        y.mem 32 = 0 ∧ y.mem 33 = 0 ∧ y.mem 34 = 0 ∧ y.mem 35 = 0 ∧
        y.mem 10 = 11 ∧ y.mem 59 = 60 ∧ y.mem 64 = 65 ∧
        y.mem ≠ x.mem ∧ y.regs 5 = 32 ∧ y.regs 6 = 0 ∧ y.regs 7 = 60 ∧ y.regs 8 = 1) ∧
      ¬(buildPrefixTableCode doubleMemProg 2).ReadsWidth := by
  intro x
  have hnw : ¬doubleMemProg.ReadsWidth := by decide
  obtain ⟨y, hy, htab, hy60, hscr, hout, hr5, hr6, hr7, hr8⟩ :=
    buildPrefixTableCode_execBounded (r_p := 2) (w := 6) (L := 64)
      (tabBase := 60) (scrBase := 32) (kMax := 1) (cMax := 2)
      (f := fun _ x₀ => 2 * x₀.val) hnw (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide))
      doubleMemProg_eval (x := x) rfl rfl rfl fun a ha1 ha2 => by
        simp [x, ha1, show a < 48 by omega]
  have hy61 : y.mem 61 = 0 := htab 0 ⟨0, by decide⟩ (by decide)
  have hy62 : y.mem 62 = 0 := htab 1 ⟨0, by decide⟩ (by decide)
  have hy63 : y.mem 63 = 2 := htab 1 ⟨1, by decide⟩ (by decide)
  refine ⟨⟨y, hy, hy60, hy61, hy62, hy63, hscr 32 le_rfl (by decide),
      hscr 33 (by decide) (by decide), hscr 34 (by decide) (by decide),
      hscr 35 (by decide) (by decide), hout 10 (by decide) (by decide),
      hout 59 (by decide) (by decide), hout 64 (by decide) (by decide), ?_,
      hr5, hr6, hr7, hr8⟩,
    buildPrefixTableCode_not_readsWidth 2 hnw⟩
  intro hmem
  have h60 := congrFun hmem 60
  rw [hy60] at h60
  exact absurd h60 (by decide)

end CslibFrontierTests.WordRAMFourRussians
