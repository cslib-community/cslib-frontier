/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.Resizable.RegisterReduce.Layout
import CslibFrontier.Computability.WordRAM.Resizable.RandomizedRename
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Tactic.Fits

/-!
# Compiled Resizable Subroutine and Doorstep Execution Simulation

Defines the register-reduced `SubroutineCode` (`reduceResizableSubroutineCode`) using the doorstep
prologue and `parkPairs`/`unparkPairs` operation wrapper, proves width-read absence
(`reduceResizableSubroutineCode_not_readsWidth`), and establishes deterministic and distributional
execution simulation theorems for both `initCode` and `code`.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.RegisterReduce.reduceResizableSubroutineCode`: compiled
  resizable `SubroutineCode` over `resPhysRegs` physical registers with `resBase` as the unique
  persistent register.

## Main results

* `Resizable.RegisterReduce.reduceResizableSubroutineCode_not_readsWidth`: the register-count
  reduction introduces no width-reading instructions.
* `Resizable.RegisterReduce.reduceResizableSubroutineCode_initCode_demonic`,
  `Resizable.RegisterReduce.reduceResizableSubroutineCode_initCode_dist`: deterministic and
  distributional simulation theorems for the compiled initialization routine.
* `Resizable.RegisterReduce.reduceResizableSubroutineCode_code_demonic`,
  `Resizable.RegisterReduce.reduceResizableSubroutineCode_code_dist`: deterministic and
  distributional simulation theorems for the compiled operation body.

## Implementation notes

The demonic-growth prologue `initPrologueRCode` executes in exactly `resInitOverhead r_ds =
4 * r_ds + 13` steps regardless of the demonic words written by `.grow`: it allocates the doorstep
at `base`, stashes `res0` there while growing `r_ds` register slots via `growOnly`, restores
`res0`, parks all `k_init` initialization parameters, and overwrites all remaining virtual slots
with `0`. Internal wrapper code (`growOnly`, `initPrologueRCode`, `wrapRBody`) stays private to
this module so downstream certificate reductions depend only on the four public
`reduceResizableSubroutineCode_*` simulation theorems.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable Cslib.WordRAM.Resizable.RegisterReduce
open Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.WordRAM.Resizable

universe v

/-! ## Doorstep `RCode` wrappers and `reduceResizableSubroutineCode` -/

private def resInitPairs {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init)
    (k_in k_out : ℕ) : List (Fin (resPhysRegs k_init k_in k_out) × Fin r_ds) :=
  (List.finRange k_init).map fun j => (resInitParam j, P.initParams j)

private def resUninitSlots {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init) :
    List (Fin r_ds) :=
  (List.finRange r_ds).filter fun v => decide (∀ j : Fin k_init, P.initParams j ≠ v)

private def growOnly {B : Basis} {r_phys : ℕ} (dst : Fin r_phys) : ℕ → RCode B r_phys
  | 0 => .skip
  | n + 1 => .seq (growOnly dst n) (.grow dst)

private def initPrologueRCode {B : Basis} {r_ds k_init : ℕ} (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (k_in k_out : ℕ) :
    RCode B (resPhysRegs k_init k_in k_out) :=
  let zeroPairs := (resUninitSlots P).map fun v => (res1 (k_init := k_init) (k_in := k_in)
    (k_out := k_out), v)
  .seq (.grow resBase)
    (.seq (.op (.store resBase res0))
      (.seq (growOnly res0 r_ds)
        (.seq (.op (.load res0 resBase))
          (.seq (RCode.ofCode (parkPairs φ res0 res1 resBase (resInitPairs P k_in k_out)))
            (RCode.ofCode (parkPairs φ res0 res1 resBase zeroPairs))))))

private theorem resInitOverhead_sum {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) :
    3 + r_ds + parkSteps k_init + parkSteps (resUninitSlots P).length = resInitOverhead r_ds := by
  let inImg : Fin r_ds → Bool := fun v => decide (∃ j : Fin k_init, P.initParams j = v)
  have hlen : ((List.finRange r_ds).filter inImg).length +
      ((List.finRange r_ds).filter (fun v => !inImg v)).length = r_ds := by
    have hsum := List.length_eq_length_filter_add (l := List.finRange r_ds) inImg
    simpa [List.length_finRange] using hsum.symm
  have hun : (resUninitSlots P).length =
      ((List.finRange r_ds).filter (fun v => !inImg v)).length := by
    congr 1
    refine List.filter_congr fun v _ => by
      by_cases h : ∃ j, P.initParams j = v <;> simp_all [inImg]
  have himg : ((List.finRange r_ds).filter inImg).length = k_init := by
    have h1 : List.Perm ((List.finRange r_ds).filter inImg)
        ((List.finRange k_init).map P.initParams) := by
      refine List.perm_ext_iff_of_nodup ((List.nodup_finRange r_ds).filter _)
        ((List.nodup_finRange k_init).map P.initParams.injective) |>.mpr fun v => ?_
      simp [inImg]
    simpa [List.length_map, List.length_finRange] using h1.length_eq
  rw [resInitOverhead, parkSteps, parkSteps, hun]
  omega

private def wrapRBody {B : Basis} {r_ds r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (p0 p1 pBase : Fin r_phys)
    (inPairs : List (Fin r_phys × Fin r_ds)) (outPairs : List (Fin r_ds × Fin r_phys))
    (body : RCode B r_ds) : RCode B r_phys :=
  .seq (RCode.ofCode (parkPairs φ p0 p1 pBase inPairs))
    (.seq ((compileRCode φ 1 (r_ds + 1) body).rename (coreMap p0 p1 pBase))
      (RCode.ofCode (unparkPairs φ p0 pBase outPairs)))

section Subroutine

variable {B : Basis} {r_ds k_init : ℕ}

/-- Reduced resizable `SubroutineCode` using `resPhysRegs k_init inRegs.length outRegs.length`
registers with the single persistent register `resBase`. -/
def reduceResizableSubroutineCode (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode B (resPhysRegs k_init inRegs.length outRegs.length) k_init where
  baseReg := resBase
  initParams := resInitParam
  input q := decide (q ≠ resBase)
  input_baseReg_false := by simp
  initCode := .seq (initPrologueRCode φ P inRegs.length outRegs.length)
    ((compileRCode φ 1 (r_ds + 1) P.initCode).rename (coreMap res0 res1 resBase))
  code := wrapRBody φ res0 res1 resBase
    (resIndexedIn k_init outRegs.length inRegs) (resIndexedOut k_init inRegs.length outRegs) P.code

/-- The persistent base register of `reduceResizableSubroutineCode` is `resBase`. -/
@[simp] theorem reduceResizableSubroutineCode_baseReg (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    (reduceResizableSubroutineCode φ P inRegs outRegs).baseReg = resBase := by rfl

/-- The initialization parameter embedding of `reduceResizableSubroutineCode` is `resInitParam`. -/
@[simp] theorem reduceResizableSubroutineCode_initParams (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    (reduceResizableSubroutineCode φ P inRegs outRegs).initParams = resInitParam := by rfl

/-- Every register other than `resBase` is marked as an input of `reduceResizableSubroutineCode`. -/
@[simp] theorem reduceResizableSubroutineCode_input (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds))
    (q : Fin (resPhysRegs k_init inRegs.length outRegs.length)) :
    (reduceResizableSubroutineCode φ P inRegs outRegs).input q = decide (q ≠ resBase) := by rfl

private theorem growOnly_not_readsWidth {r_phys : ℕ} (dst : Fin r_phys) :
    ∀ n, ¬(growOnly (B := B) dst n).ReadsWidth
  | 0 => id
  | n + 1 => fun hg => hg.elim (growOnly_not_readsWidth dst n) id

/-- `reduceResizableSubroutineCode` introduces no width-reading instructions. -/
theorem reduceResizableSubroutineCode_not_readsWidth (φ : exactAdditive.Simulates B)
    {P : SubroutineCode B r_ds k_init} (inRegs outRegs : List (Fin r_ds)) (h : ¬P.ReadsWidth) :
    ¬(reduceResizableSubroutineCode φ P inRegs outRegs).ReadsWidth := by
  have hpp : ∀ l : List (Fin (resPhysRegs k_init inRegs.length outRegs.length) × Fin r_ds),
      ¬(RCode.ofCode (parkPairs φ res0 res1 resBase l)).ReadsWidth := fun l => by
    rw [RCode.readsWidth_ofCode]
    exact parkPairs_not_readsWidth φ res0 res1 resBase l
  have hup : ∀ l : List (Fin r_ds × Fin (resPhysRegs k_init inRegs.length outRegs.length)),
      ¬(RCode.ofCode (unparkPairs φ res0 resBase l)).ReadsWidth := fun l => by
    rw [RCode.readsWidth_ofCode]
    exact unparkPairs_not_readsWidth φ res0 resBase l
  rintro (hi | hc)
  · rcases hi with hp | hc0
    · simp only [initPrologueRCode, RCode.ReadsWidth, Op.ReadsWidth] at hp
      rcases hp with h0 | h1 | h2 | h3 | h4 | h5
      exacts [h0, h1, growOnly_not_readsWidth res0 _ h2, h3, hpp _ h4, hpp _ h5]
    · rw [RCode.readsWidth_rename] at hc0
      exact compileRCode_not_readsWidth φ 1 (r_ds + 1) (fun hr => h (Or.inl hr)) hc0
  · rcases hc with h1 | (h2 | h3)
    · exact hpp _ h1
    · rw [RCode.readsWidth_rename] at h2
      exact compileRCode_not_readsWidth φ 1 (r_ds + 1) (fun hr => h (Or.inr hr)) h2
    · exact hup _ h3

/-- Preparing operation inputs on `reduceResizableSubroutineCode` preserves `ResRep`. -/
theorem ResRep.prepare {w base : ℕ} {Op : Type v}
    (φ : exactAdditive.Simulates B) (P : SubroutineCode B r_ds k_init)
    (inRegs outRegs : List (Fin r_ds))
    (encode : Op → Fin (resPhysRegs k_init inRegs.length outRegs.length) → ℕ) (o : Op)
    {z : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    (hr : ResRep base r_ds resBase w z)
    (hfits : ∀ i, (reduceResizableSubroutineCode φ P inRegs outRegs).input i = true →
      Fits w (encode o i)) :
    ResRep base r_ds resBase w
      ((reduceResizableSubroutineCode φ P inRegs outRegs).prepare encode o z) := by
  let P' := reduceResizableSubroutineCode φ P inRegs outRegs
  refine ⟨P'.prepare_bounded hr.bounded hfits, ?_, hr.door_eq, hr.frontier_ge⟩
  exact (P'.prepare_regs_baseReg encode o z).trans hr.base_eq

private def resInReg {k_out : ℕ} {inRegs : List (Fin r_ds)} (i : Fin inRegs.length) :
    Fin (resPhysRegs k_init inRegs.length k_out) :=
  ⟨i.val, by
    dsimp only [resPhysRegs]
    omega⟩

private theorem resPrepare_in_get {k_out : ℕ} {Op : Type v} (inRegs : List (Fin r_ds))
    (encode : Op → Fin r_ds → ℕ) (o : Op)
    (regs : Fin (resPhysRegs k_init inRegs.length k_out) → ℕ) (i : Fin inRegs.length) :
    (if decide (resInReg (k_init := k_init) (k_out := k_out) i ≠ resBase) = true then
      encodePhys (resIndexedIn k_init k_out inRegs) encode o (resInReg i)
    else regs (resInReg i)) = encode o (inRegs.get i) := by
  have hm : (resInReg (k_init := k_init) (k_out := k_out) i, inRegs.get i) ∈
      resIndexedIn k_init k_out inRegs :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hne : resInReg (k_init := k_init) (k_out := k_out) i ≠ resBase :=
    resIndexedIn_ne_base inRegs _ hm
  have hfind := List.find?_eq_some_of_nodup_map (resIndexedIn_fst_nodup inRegs) hm
  simp only [decide_eq_true hne, ↓reduceIte, encodePhys, hfind]

/-- Preparing operation inputs on `reduceResizableSubroutineCode` makes `entryVirtRData` coincide
with `P.prepare encode o (decodeRPhys base r_ds z)`. -/
theorem entryVirtRData_prepare {Op : Type v} (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds))
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (encode : Op → Fin r_ds → ℕ) (base : ℕ) (o : Op)
    (z : RData (resPhysRegs k_init inRegs.length outRegs.length)) :
    entryVirtRData base (resIndexedIn k_init outRegs.length inRegs)
      ((reduceResizableSubroutineCode φ P inRegs outRegs).prepare
        (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode) o z) =
      P.prepare encode o (decodeRPhys base r_ds z) := by
  refine RData.ext (funext fun i => ?_) rfl rfl
  simp only [entryVirtRData, SubroutineCode.prepare, decodeRPhys]
  cases hi : P.input i with
  | true =>
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (hin_cov i hi)
    have hmem_k : (resInReg (k_init := k_init) (k_out := outRegs.length) k, inRegs.get k) ∈
        resIndexedIn k_init outRegs.length inRegs :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := resIndexedIn k_init outRegs.length inRegs)
        (p := fun u => decide (u.2 = inRegs.get k))).mpr
        ⟨_, hmem_k, decide_eq_true rfl⟩)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
    dsimp only [updateVirtRegs]
    rw [hq]
    simp only [SubroutineCode.prepareRegs, reduceResizableSubroutineCode_input, hi, ↓reduceIte]
    exact (resPrepare_in_get inRegs encode o z.regs j).trans
      (congrArg (encode o) (of_decide_eq_true
        (List.find?_some (p := fun u : _ × Fin r_ds => decide (u.2 = inRegs.get k)) hq)))
  | false =>
    rw [updateVirtRegs_of_not_input (resIndexedIn_only P inRegs hin_only) _ _ hi]
    simp only [SubroutineCode.prepareRegs, hi, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Prepared physical registers automatically satisfy the input-agreement precondition on
`resIndexedIn`, even without `inRegs.Nodup`. -/
theorem resPrepare_in_agree {Op : Type v} (φ : exactAdditive.Simulates B)
    (P : SubroutineCode B r_ds k_init) (inRegs outRegs : List (Fin r_ds))
    (encode : Op → Fin r_ds → ℕ) (o : Op)
    (z : RData (resPhysRegs k_init inRegs.length outRegs.length))
    {q₁ q₂ : Fin (resPhysRegs k_init inRegs.length outRegs.length) × Fin r_ds}
    (h₁ : q₁ ∈ resIndexedIn k_init outRegs.length inRegs)
    (h₂ : q₂ ∈ resIndexedIn k_init outRegs.length inRegs) (heq : q₁.2 = q₂.2) :
    ((reduceResizableSubroutineCode φ P inRegs outRegs).prepare
        (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode) o z).regs q₁.1 =
      ((reduceResizableSubroutineCode φ P inRegs outRegs).prepare
        (encodePhys (resIndexedIn k_init outRegs.length inRegs) encode) o z).regs q₂.1 := by
  obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp h₂
  change (if decide (resInReg (k_init := k_init) (k_out := outRegs.length) i₁ ≠ resBase) = true
      then encodePhys (resIndexedIn k_init outRegs.length inRegs) encode o (resInReg i₁)
      else z.regs (resInReg i₁)) =
    (if decide (resInReg (k_init := k_init) (k_out := outRegs.length) i₂ ≠ resBase) = true
      then encodePhys (resIndexedIn k_init outRegs.length inRegs) encode o (resInReg i₂)
      else z.regs (resInReg i₂))
  exact (resPrepare_in_get inRegs encode o z.regs i₁).trans
    ((congrArg (encode o) heq).trans (resPrepare_in_get inRegs encode o z.regs i₂).symm)

end Subroutine

/-! ## Execution simulation for doorstep `RCode` wrappers -/

private theorem coreMap_rcomap_clear {r_ds r_phys base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base) (x : RData r_ds) :
    RData.comap (coreMap p0 p1 pBase)
      ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r_ds + 1) 0 x.toData, x.frontier + (r_ds + 1)⟩ =
      embR base 1 (r_ds + 1) 0 x :=
  RData.ext (congrArg Data.regs (coreMap_comap_clear h01 h0b h1b hb x.toData)) rfl rfl

private theorem coreMap_rextend_clear {r_ds r_phys base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base) (m : ℕ → ℕ) (fr : ℕ)
    (y : RData r_ds) :
    (embR base 1 (r_ds + 1) 0 y).extend (coreMap p0 p1 pBase)
      ⟨clearCoreRegs p0 p1 initRegs, m, fr⟩ =
      ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r_ds + 1) 0 y.toData,
        y.frontier + (r_ds + 1)⟩ :=
  RData.ext (congrArg Data.regs (coreMap_extend_clear h01 h0b h1b hb m y.toData)) rfl rfl

private theorem growOnly_exec {B : Basis} {r_phys w L_peak : ℕ} (dst : Fin r_phys) :
    ∀ (n : ℕ) (x : RData r_phys), x.frontier + n ≤ L_peak → Fits w (x.frontier + n) →
      (∀ a, x.frontier ≤ a → x.mem a = 0) →
      RDemonicExec (B := B) w L_peak (growOnly dst n) x n fun y =>
        (∀ q ≠ dst, y.regs q = x.regs q) ∧
        DemonicGrow w x.frontier n x.mem y.mem ∧
        y.frontier = x.frontier + n
  | 0, x, hL, _, hz => .skip hL ⟨fun _ _ => rfl, .zero w x.frontier hz, rfl⟩
  | n + 1, x, hL, hf, hz => by
    have ih := growOnly_exec (B := B) (w := w) (L_peak := L_peak) dst n x (by omega)
      (by fits) hz
    refine ih.seq fun y ⟨hreg, hdem, hfr⟩ =>
      .grow (by omega) (by
        rw [hfr]
        exact hf) fun mem' hdem' => ?_
    refine ⟨fun q hq => ?_, ?_, by
      dsimp only
      omega⟩
    · dsimp only
      rw [Function.update_of_ne hq, hreg q hq]
    · rw [hfr] at hdem'
      exact hdem.trans_one hdem'

private theorem initPrologue_exec {B : Basis} {r_ds k_init k_in k_out w L_peak base : ℕ}
    (φ : exactAdditive.Simulates B) (P : SubroutineCode B r_ds k_init)
    (params : Fin k_init → ℕ) {x₀ : RData (resPhysRegs k_init k_in k_out)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hL : base + (r_ds + 1) ≤ L_peak) (hfit : Fits w (base + (r_ds + 1))) :
    RDemonicExec w L_peak (initPrologueRCode φ P k_in k_out) x₀ (resInitOverhead r_ds)
      (· = liftInitRData base x₀.regs (initVirtRData P base params x₀.mem)) := by
  let rp := resPhysRegs k_init k_in k_out
  let p0 : Fin rp := res0
  let p1 : Fin rp := res1
  let pb : Fin rp := resBase
  -- Phase 1: allocate the doorstep cell at `base` and stash `res0` there.
  have h1 : RDemonicExec (B := B) w L_peak (.grow pb) x₀ 1 fun x₁ =>
      x₁.regs = Function.update x₀.regs pb base ∧ DemonicGrow w base 1 x₀.mem x₁.mem ∧
        x₁.frontier = base + 1 :=
    .grow (by omega) (hfr₀ ▸ by fits) fun _ hm₁ =>
      ⟨by simp [hfr₀], by simpa [hfr₀] using hm₁, by simp [hfr₀]⟩
  have hstep_sum :
      1 + (1 + (r_ds + (1 + (parkSteps k_init + parkSteps (resUninitSlots P).length)))) ≤
        resInitOverhead r_ds := by
    have hsum := resInitOverhead_sum P
    omega
  refine (h1.seq fun x₁ ⟨hr₁, hm₁, hf₁⟩ => ?_).mono hstep_sum fun _ h => h
  obtain ⟨hm₁_lt, _, hm₁_zero⟩ := hm₁
  let x₂ := x₁.write base (x₀.regs p0)
  have hf₂ : x₂.frontier = base + 1 := hf₁
  have h2 : RDemonicExec (B := B) w L_peak (.op (.store pb p0)) x₁ 1 (· = x₂) :=
    .op (by omega) (by simp [evalResizable, hr₁, p0, pb, res0_ne_resBase, hf₁, x₂]) rfl
  have hz₂ : ∀ a, x₂.frontier ≤ a → x₂.mem a = 0 := fun a ha =>
    (Function.update_of_ne (by omega : a ≠ base) _ _).trans (hm₁_zero a (by omega))
  -- Phase 2: grow `r_ds` parked register slots and restore `res0` from the doorstep.
  have h3 := growOnly_exec (B := B) (w := w) (L_peak := L_peak) p0 r_ds x₂
    (by omega) (by simpa [hf₂, Nat.add_assoc, Nat.add_comm 1] using hfit) hz₂
  refine h2.seq_eq (h3.seq fun x₃ ⟨hr₃, hm₃, hf₃⟩ => ?_)
  obtain ⟨hm₃_lt, _, hm₃_zero⟩ := hm₃
  have hf3_eq : x₃.frontier = base + (r_ds + 1) := hf₃.trans (hf₂ ▸ by ac_rfl)
  let x₄ := x₃.set p0 (x₀.regs p0)
  have hr4_eq : x₄.regs = Function.update x₀.regs pb base := funext fun q => by
    by_cases hq : q = p0
    · simp [x₄, hq, p0, pb, res0_ne_resBase]
    · exact (Function.update_of_ne hq _ _).trans ((hr₃ q hq).trans (congrFun hr₁ q))
  have h4 : RDemonicExec (B := B) w L_peak (.op (.load p0 pb)) x₃ 1 (· = x₄) :=
    .op (by omega) (by
      have hrb : x₃.regs pb = base := (hr₃ pb res0_ne_resBase.symm).trans (by
        rw [RData.write_regs, hr₁, Function.update_self])
      simp [evalResizable, hrb, hf3_eq, hm₃_lt base (by omega), x₂, x₄]) rfl
  -- Phase 3: park all `k_init` initialization parameters, then zero all remaining slots.
  let ip := resInitPairs P k_in k_out
  have hip_nd : (ip.map Prod.snd).Nodup := by
    simpa [ip, resInitPairs, List.map_map, Function.comp_def] using
      (List.nodup_finRange k_init).map P.initParams.injective
  have h5 := RDemonicExec.of_execBoundedExact (x := x₄) (L_peak := L_peak)
    (by simp [x₄, hf3_eq, hL]) (by simp [x₄, hf3_eq])
    (parkPairs_execBoundedExact φ res0_ne_res1 res0_ne_resBase res1_ne_resBase hfit le_rfl ip
      x₄.toData (by simp [hr4_eq, pb]) fun q₁ hq₁ q₂ hq₂ heq =>
        congrArg (fun p : Fin rp × Fin r_ds => x₄.regs p.1)
          (List.inj_on_of_nodup_map hip_nd hq₁ hq₂ heq))
  let x₅ : RData rp := ⟨clearCoreRegs p0 p1 x₄.regs,
    embMem base 1 (r_ds + 1) 0 (updateVirtRegs ip x₄.regs (decodePhys base r_ds x₄.toData)),
    base + (r_ds + 1)⟩
  let zp := (resUninitSlots P).map fun v => (p1, v)
  have hzp_nd : (zp.map Prod.snd).Nodup := by
    simpa [zp, resUninitSlots, Function.comp_def] using (List.nodup_finRange r_ds).filter _
  have h6 := RDemonicExec.of_execBoundedExact (x := x₅) (L_peak := L_peak) (by simp [x₅, hL])
    (by simp [x₅])
    (parkPairs_execBoundedExact φ res0_ne_res1 res0_ne_resBase res1_ne_resBase hfit le_rfl zp
      x₅.toData (by simp [x₅, clearCoreRegs, p0, p1, pb, res1_ne_resBase.symm,
        res0_ne_resBase.symm, hr4_eq])
      fun _ hq₁ _ hq₂ _ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq₁
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq₂
        rfl)
  have h5' : RDemonicExec w L_peak (RCode.ofCode (parkPairs φ p0 p1 pb ip)) x₄
      (parkSteps k_init) (· = x₅) := by
    simpa [ip, resInitPairs, x₅, x₄, hf3_eq] using h5
  refine h4.seq_eq (h5'.seq_eq (h6.mono (by simp [zp]) fun _ hz => ?_))
  -- Phase 4: match the resulting physical state against `liftInitRData` of `initVirtRData`.
  subst hz
  refine RData.ext (funext fun q => ?_) ?_ rfl
  · by_cases h1q : q = res1 <;> by_cases h0q : q = res0 <;>
      simp [liftInitRData, x₅, clearCoreRegs, p0, p1, pb, h1q, h0q, hr4_eq, res0_ne_res1]
  · refine congrArg (embMem base 1 (r_ds + 1) 0) ?_
    have hdec5 : decodePhys base r_ds x₅.toData =
        updateVirtRegs ip x₄.regs (decodePhys base r_ds x₄.toData) :=
      decodePhys_embMem base 0 (clearCoreRegs p0 p1 x₄.regs) _
    rw [hdec5]
    ext v
    · simp only [updateVirtRegs, initVirtRData, RData.toData]
      by_cases hex : ∃ j : Fin k_init, P.initParams j = v
      · obtain ⟨j, rfl⟩ := hex
        have hnone : zp.find? (fun p => decide (p.2 = P.initParams j)) = none :=
          List.find?_eq_none.mpr fun p hp h => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
            exact of_decide_eq_true (List.mem_filter.mp hu).2 j (of_decide_eq_true h).symm
        have hfind2 := List.find?_eq_some_of_nodup_map hip_nd
          (x := (resInitParam j, P.initParams j)) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        rw [hnone, find?_initParams, hfind2]
        simp [hr4_eq, pb, resInitParam_ne_resBase, hpar]
      · have hfind := List.find?_eq_some_of_nodup_map hzp_nd (List.mem_map.mpr ⟨v,
          List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true fun j h => hex ⟨j, h⟩⟩, rfl⟩)
        have hnone : (List.finRange k_init).find? (fun i => decide (P.initParams i = v)) = none :=
          List.find?_eq_none.mpr fun j _ h => hex ⟨j, of_decide_eq_true h⟩
        rw [hfind, hnone]
        simp [x₅, clearCoreRegs, p1]
    · simp only [updateVirtRegs, decodePhys, RData.toData_mem, x₄, RData.set_mem, initVirtRData]
      by_cases hlt : v < base
      · rw [shiftAddr_lt hlt, hm₃_lt v (by omega)]
        exact (Function.update_of_ne (by omega : v ≠ base) _ _).trans (hm₁_lt v hlt)
      · rw [shiftAddr_ge (by omega), hm₃_zero _ (by omega), hx₀.zero_above (by omega)]

private theorem parkArgs_exec {B : Basis} {r_ds k_init w base L_peak : ℕ}
    (φ : exactAdditive.Simulates B) (inRegs outRegs : List (Fin r_ds))
    {z : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    (hb : z.regs resBase = base) (hge : base + (r_ds + 1) ≤ z.frontier)
    (hfr_le : (entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z).frontier ≤ L_peak)
    (hfit : Fits w (L_peak + (r_ds + 1)))
    (hagree : ∀ q₁ ∈ resIndexedIn k_init outRegs.length inRegs,
      ∀ q₂ ∈ resIndexedIn k_init outRegs.length inRegs,
        q₁.2 = q₂.2 → z.regs q₁.1 = z.regs q₂.1) :
    RDemonicExec (B := B) w (L_peak + (r_ds + 1))
      (RCode.ofCode (parkPairs φ res0 res1 resBase (resIndexedIn k_init outRegs.length inRegs)))
      z (parkSteps inRegs.length)
      (· = ⟨clearCoreRegs res0 res1 z.regs,
        embMem base 1 (r_ds + 1) 0
          (entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z).toData,
        (entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z).frontier +
          (r_ds + 1)⟩) := by
  have hfr_le' : z.frontier - (r_ds + 1) ≤ L_peak := hfr_le
  have hfit_slot : Fits w (base + (r_ds + 1)) := by fits
  have h1 := RDemonicExec.of_execBoundedExact (B := B) (L := base + (r_ds + 1)) (x := z)
    (L_peak := L_peak + (r_ds + 1)) (by omega) hge
    (parkPairs_execBoundedExact φ res0_ne_res1 res0_ne_resBase res1_ne_resBase hfit_slot le_rfl
      (resIndexedIn k_init outRegs.length inRegs) z.toData hb hagree)
  have hlen : (resIndexedIn k_init outRegs.length inRegs).length = inRegs.length := by
    simp [resIndexedIn]
  rw [hlen] at h1
  refine h1.mono le_rfl fun _ hu => hu.trans (RData.ext rfl rfl (by
    simp only [entryVirtRData, decodeRPhys]
    omega))

private theorem unparkOutputs_exec {B : Basis} {r_ds k_init w base L_peak : ℕ}
    (φ : exactAdditive.Simulates B) (inRegs outRegs : List (Fin r_ds))
    {initRegs : Fin (resPhysRegs k_init inRegs.length outRegs.length) → ℕ}
    (hb : initRegs resBase = base) (hfit : Fits w (L_peak + (r_ds + 1)))
    {y : RData r_ds} (hby : base ≤ y.frontier) (hLy : y.frontier ≤ L_peak) :
    RDemonicExec (B := B) w (L_peak + (r_ds + 1))
      (RCode.ofCode (unparkPairs φ res0 resBase (resIndexedOut k_init inRegs.length outRegs)))
      ⟨clearCoreRegs res0 res1 initRegs, embMem base 1 (r_ds + 1) 0 y.toData,
        y.frontier + (r_ds + 1)⟩
      (unparkSteps outRegs.length)
      (· = resExitRData k_init inRegs.length base outRegs initRegs y) := by
  have hfit_slot : Fits w (base + (r_ds + 1)) := by fits
  have h3 := RDemonicExec.of_execBoundedExact (B := B) (L := base + (r_ds + 1))
    (x := (⟨clearCoreRegs res0 res1 initRegs, embMem base 1 (r_ds + 1) 0 y.toData,
      y.frontier + (r_ds + 1)⟩ : RData (resPhysRegs k_init inRegs.length outRegs.length)))
    (L_peak := L_peak + (r_ds + 1)) (Nat.add_le_add_right hLy _) (Nat.add_le_add_right hby _)
    (unparkPairs_execBoundedExact φ res0_ne_resBase hfit_slot le_rfl
      (resIndexedOut k_init inRegs.length outRegs) (resIndexedOut_ne_base outRegs) _
      (by simp [clearCoreRegs, res1_ne_resBase.symm, res0_ne_resBase.symm, hb]))
  have hlen : (resIndexedOut k_init inRegs.length outRegs).length = outRegs.length := by
    simp [resIndexedOut]
  rw [hlen] at h3
  exact h3

/-! ## Public simulation theorems for `reduceResizableSubroutineCode` -/

section Simulation

variable {B : Basis} {r_ds k_init w base : ℕ} {P : SubroutineCode B r_ds k_init}
variable (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
variable (inRegs outRegs : List (Fin r_ds))

include hArity

/-- Deterministic simulation theorem for
`(reduceResizableSubroutineCode φ P inRegs outRegs).initCode`: lifts any `RDemonicExecAbove`
execution of `P.initCode` on `initVirtRData` into an `RDemonicExec` producing `liftInitRData`
while establishing `ResRep`. -/
theorem reduceResizableSubroutineCode_initCode_demonic {bound initTime : ℕ}
    {params : Fin k_init → ℕ} {x₀ : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    {y : RData r_ds} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hfit : Fits w (base + (bound + (r_ds + 1))))
    (hy_exec : RDemonicExecAbove w base (base + bound) P.initCode
      (initVirtRData P base params x₀.mem) initTime (· = y))
    (hyb : y.Bounded w) :
    RDemonicExec w (base + (bound + (r_ds + 1)))
      (reduceResizableSubroutineCode φ P inRegs outRegs).initCode x₀
      (resInitOverhead r_ds + dilation * initTime) (· = liftInitRData base x₀.regs y) ∧
      ResRep base r_ds resBase w (liftInitRData base x₀.regs y) := by
  let xV := initVirtRData P base params x₀.mem
  let rInit := Function.update x₀.regs (resBase (k_init := k_init) (k_in := inRegs.length)
    (k_out := outRegs.length)) base
  have hpre := initPrologue_exec φ P params hx₀ hfr₀ hpar
    (L_peak := base + (bound + (r_ds + 1))) (by omega) (by fits)
  have hfit' : Fits w (base + bound + (r_ds + 1)) := by
    simpa only [Nat.add_assoc] using hfit
  have hmid0 := compileRCode_rDemonicExecAbove φ hArity (off := 1) (slots := r_ds + 1) (door := 0)
    (by omega) hfit' hy_exec le_rfl
  obtain ⟨_, ⟨_, hy0, hylo, hyhi, _⟩, _⟩ := hmid0.exists_post_frontier_le
  rw [hy0] at hylo hyhi
  rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
    (by simp [rInit] : rInit resBase = base) xV] at hmid0
  have hmid : RDemonicExec w (base + (bound + (r_ds + 1)))
      ((compileRCode φ 1 (r_ds + 1) P.initCode).rename (coreMap res0 res1 resBase))
      (liftInitRData base x₀.regs xV) (dilation * initTime) (· = liftInitRData base x₀.regs y) := by
    rw [← Nat.add_assoc]
    refine (hmid0.rename (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase)).mono
      le_rfl ?_
    rintro _ ⟨_, ⟨y0, hy0, _, _, rfl⟩, rfl⟩
    subst hy0
    exact coreMap_rextend_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
      (by simp [rInit]) _ _ y0
  exact ⟨hpre.seq_eq hmid, liftInitRData_resRep hx₀.regs_fits hyb hylo (by fits)⟩

/-- Distributional simulation theorem for
`(reduceResizableSubroutineCode φ P inRegs outRegs).initCode`: lifts any `ExecRCodeDistAbove`
execution of `P.initCode` on `initVirtRData` into an `ExecRCodeDist` over `liftInitRData` and
establishes `ResRep` across the output support. -/
theorem reduceResizableSubroutineCode_initCode_dist {bound : ℕ}
    {params : Fin k_init → ℕ} {α : Type*} {T_init : ℝ≥0∞}
    {x₀ : RData (resPhysRegs k_init inRegs.length outRegs.length)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hfit : Fits w (base + (bound + (r_ds + 1))))
    (ν₀ : PMF α) (getData : α → RData r_ds)
    (hnu_ex : ExecRCodeDistAbove w base P.initCode (initVirtRData P base params x₀.mem)
      (ν₀.map getData) T_init (base + bound))
    (hsupp : ∀ a ∈ ν₀.support, (getData a).Bounded w) :
    ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).initCode x₀
      (ν₀.map fun a => liftInitRData base x₀.regs (getData a))
      ((resInitOverhead r_ds : ℝ≥0∞) + (dilation : ℝ≥0∞) * T_init)
      (base + (bound + (r_ds + 1))) ∧
    ∀ a ∈ ν₀.support, ResRep base r_ds resBase w
      (liftInitRData base x₀.regs (getData a)) := by
  let rInit := Function.update x₀.regs (resBase (k_init := k_init) (k_in := inRegs.length)
    (k_out := outRegs.length)) base
  let xV := initVirtRData P base params x₀.mem
  have hpre : ExecRCodeDist w (initPrologueRCode φ P inRegs.length outRegs.length) x₀
      (PMF.pure (liftInitRData base x₀.regs xV)) (resInitOverhead r_ds : ℝ≥0∞)
      (base + (bound + (r_ds + 1))) :=
    ExecRCodeDist.of_demonicExec (initPrologue_exec φ P params hx₀ hfr₀ hpar
      (L_peak := base + (bound + (r_ds + 1))) (by omega) (by fits))
  have hfit' : Fits w (base + bound + (r_ds + 1)) := by
    simpa only [Nat.add_assoc] using hfit
  obtain ⟨hmid0, hsup⟩ := compileRCode_execRCodeDistAbove φ hArity (off := 1) (slots := r_ds + 1)
    (door := 0) (by omega) hfit' hnu_ex le_rfl
  rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
    (by simp [rInit] : rInit resBase = base) xV] at hmid0
  refine ⟨hpre.seq_pure ?_, fun a ha => ?_⟩
  · rw [← Nat.add_assoc]
    refine (ExecRCodeDist.rename (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase)
      hmid0).congr_dist ?_ le_rfl
    simp only [PMF.map_comp, Function.comp_def]
    exact congrArg (ν₀.map ·) (funext fun a => coreMap_rextend_clear res0_ne_res1 res0_ne_resBase
      res1_ne_resBase (by simp [rInit]) _ _ (getData a))
  · obtain ⟨hlo, hhi⟩ := hsup (getData a) ((PMF.mem_support_map_iff ..).mpr ⟨a, ha, rfl⟩)
    exact liftInitRData_resRep hx₀.regs_fits (hsupp a ha) hlo (by fits)

/-- Deterministic simulation theorem for `(reduceResizableSubroutineCode φ P inRegs outRegs).code`.
-/
theorem reduceResizableSubroutineCode_code_demonic {L_peak n : ℕ}
    {z : RData (resPhysRegs k_init inRegs.length outRegs.length)} {y : RData r_ds}
    (hb : z.regs resBase = base)
    (hge : base + (r_ds + 1) ≤ z.frontier)
    (hfit : Fits w (L_peak + (r_ds + 1)))
    (hagree : ∀ q₁ ∈ resIndexedIn k_init outRegs.length inRegs,
      ∀ q₂ ∈ resIndexedIn k_init outRegs.length inRegs,
        q₁.2 = q₂.2 → z.regs q₁.1 = z.regs q₂.1)
    (h : RDemonicExecAbove w base L_peak P.code
      (entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z) n (· = y)) :
    RDemonicExec w (L_peak + (r_ds + 1))
      (reduceResizableSubroutineCode φ P inRegs outRegs).code z
      (dilation * n + callOverhead inRegs.length outRegs.length)
      (· = resExitRData k_init inRegs.length base outRegs z.regs y) ∧
      base ≤ y.frontier ∧ y.frontier ≤ L_peak := by
  let xV := entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z
  have hxV_fr : base ≤ xV.frontier := by
    simp only [xV, entryVirtRData, decodeRPhys]
    omega
  have h1 := parkArgs_exec (B := B) φ inRegs outRegs hb hge h.toRDemonicExec.frontier_le hfit
    hagree
  have hmid0 := compileRCode_rDemonicExecAbove φ hArity (off := 1) (slots := r_ds + 1) (door := 0)
    (by omega) hfit h hxV_fr
  rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase hb xV] at hmid0
  have hmid : RDemonicExec w (L_peak + (r_ds + 1))
      ((compileRCode φ 1 (r_ds + 1) P.code).rename (coreMap res0 res1 resBase))
      ⟨clearCoreRegs res0 res1 z.regs, embMem base 1 (r_ds + 1) 0 xV.toData,
        xV.frontier + (r_ds + 1)⟩ (dilation * n)
      (fun u => u = ⟨clearCoreRegs res0 res1 z.regs, embMem base 1 (r_ds + 1) 0 y.toData,
        y.frontier + (r_ds + 1)⟩ ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak) := by
    refine (hmid0.rename (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase)).mono
      le_rfl ?_
    rintro _ ⟨_, ⟨y', rfl, hby, hLy, rfl⟩, rfl⟩
    exact ⟨coreMap_rextend_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase hb _ _ y',
      hby, hLy⟩
  obtain ⟨_, ⟨_, hby, hLy⟩, _⟩ := hmid.exists_post_frontier_le
  have h3 := unparkOutputs_exec (B := B) φ inRegs outRegs hb hfit hby hLy
  refine ⟨(h1.seq_eq ((hmid.mono le_rfl fun _ hu => hu.1).seq_eq h3)).mono ?_ fun _ h => h,
    hby, hLy⟩
  simp only [callOverhead]
  omega

/-- Distributional simulation theorem for `(reduceResizableSubroutineCode φ P inRegs outRegs).code`.
-/
theorem reduceResizableSubroutineCode_code_dist {L_peak : ℕ}
    {z : RData (resPhysRegs k_init inRegs.length outRegs.length)} {μ : PMF (RData r_ds)}
    {T : ℝ≥0∞} (hb : z.regs resBase = base)
    (hge : base + (r_ds + 1) ≤ z.frontier)
    (hfit : Fits w (L_peak + (r_ds + 1)))
    (hagree : ∀ q₁ ∈ resIndexedIn k_init outRegs.length inRegs,
      ∀ q₂ ∈ resIndexedIn k_init outRegs.length inRegs,
        q₁.2 = q₂.2 → z.regs q₁.1 = z.regs q₂.1)
    (h : ExecRCodeDistAbove w base P.code
      (entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z) μ T L_peak) :
    ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).code z
      (μ.map (resExitRData k_init inRegs.length base outRegs z.regs))
      ((dilation : ℝ≥0∞) * T + (callOverhead inRegs.length outRegs.length : ℝ≥0∞))
      (L_peak + (r_ds + 1)) ∧
      ∀ y ∈ μ.support, base ≤ y.frontier ∧ y.frontier ≤ L_peak := by
  classical
  let xV := entryVirtRData base (resIndexedIn k_init outRegs.length inRegs) z
  have hxV_fr : base ≤ xV.frontier := by
    simp only [xV, entryVirtRData, decodeRPhys]
    omega
  have h1 := ExecRCodeDist.of_demonicExec
    (parkArgs_exec (B := B) φ inRegs outRegs hb hge h.toExecRCodeDist.frontier_le hfit hagree)
  obtain ⟨hmid0, hsup⟩ := compileRCode_execRCodeDistAbove φ hArity (off := 1) (slots := r_ds + 1)
    (door := 0) (by omega) hfit h hxV_fr
  rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase hb xV] at hmid0
  let midOf (y : RData r_ds) : RData (resPhysRegs k_init inRegs.length outRegs.length) :=
    ⟨clearCoreRegs res0 res1 z.regs, embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩
  have hmid_inj : Function.Injective midOf := fun y₁ y₂ heq => by
    have hd : ∀ y : RData r_ds, decodeRPhys base r_ds (midOf y) = y := fun y =>
      RData.ext
        (congrArg Data.regs (decodePhys_embMem base 0 (clearCoreRegs res0 res1 z.regs) y.toData))
        (congrArg Data.mem (decodePhys_embMem base 0 (clearCoreRegs res0 res1 z.regs) y.toData))
        (Nat.add_sub_cancel _ _)
    simpa only [hd] using congrArg (decodeRPhys base r_ds) heq
  have hmid : ExecRCodeDist w
      ((compileRCode φ 1 (r_ds + 1) P.code).rename (coreMap res0 res1 resBase)) (midOf xV)
      (μ.map midOf) ((dilation : ℝ≥0∞) * T) (L_peak + (r_ds + 1)) := by
    refine (ExecRCodeDist.rename
      (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase) hmid0).congr_dist ?_ le_rfl
    rw [PMF.map_comp]
    exact congrArg (μ.map ·) (funext fun y =>
      coreMap_rextend_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase hb _ _ y)
  let μ3 := Function.extend midOf
    (fun y => PMF.pure (resExitRData k_init inRegs.length base outRegs z.regs y)) PMF.pure
  have h3 : ∀ u ∈ (μ.map midOf).support,
      ExecRCodeDist w
        (RCode.ofCode (unparkPairs φ res0 resBase (resIndexedOut k_init inRegs.length outRegs)))
        u (μ3 u) (unparkSteps outRegs.length : ℝ≥0∞) (L_peak + (r_ds + 1)) := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨hby, hLy⟩ := hsup y hy
    dsimp only [μ3]
    rw [hmid_inj.extend_apply ..]
    exact ExecRCodeDist.of_demonicExec
      (unparkOutputs_exec (B := B) φ inRegs outRegs hb hfit hby hLy)
  refine ⟨(h1.seq_pure (hmid.seq_const h3 (fun _ _ => le_rfl))).congr_dist ?_ ?_, hsup⟩
  · rw [PMF.bind_map, ← PMF.bind_pure_comp]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y _ => by
      dsimp only [Function.comp_def, μ3]
      exact hmid_inj.extend_apply ..
  · simp only [callOverhead, Nat.cast_add]
    exact le_of_eq (by ring)

end Simulation

end Cslib.DataStructure.WordRAM.Resizable.RegisterReduce
