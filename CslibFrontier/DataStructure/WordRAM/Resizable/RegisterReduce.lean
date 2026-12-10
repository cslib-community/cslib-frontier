/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.Resizable.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.StateTransition
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence
import CslibFrontier.Computability.WordRAM.Resizable.Rename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Register-Count Reductions for Resizable Word-RAM Data Structures

Compiles reusable Resizable Word RAM `SubroutineCode B r_ds k_init` implementations and their
certificates (`Resizable.StateTransitionImpl`, `Resizable.Randomized.StateTransitionImpl`, and
`Resizable.Randomized.ObliviousSequenceImpl`) over any basis `B : Basis` of maximum arity at most
`2` simulating `exactAdditive` down to

`resPhysRegs k_init k_in k_out = max 3 (1 + max k_init (max k_in k_out))`

physical registers with **a single persistent register** (`resBase`, i.e.,
`input q = (q ≠ resBase)`).

## Memory and initialization layout

Virtual registers `0 .. r_ds - 1` are parked at `[base + 1, base + 1 + r_ds)` behind a `1`-word
doorstep cell at `base` (restored to `0` at every operation boundary), caller memory `[0, base)` is
untouched, and active suffix words `a ≥ base` and the hardware frontier are shifted up by
`r_ds + 1`. Both resting (`spaceBound`) and intermediate peak (`peakSpaceBound`) footprints increase
by exactly `+ (r_ds + 1)` words.

`initPrologueRCode` runs deterministically in `4 * r_ds + 13` (`O(r_ds)`) instructions, independent
of all demonic words written by `.grow`: it captures `base` via `.grow resBase`, stashes `res0` in
the doorstep cell `mem[base]`, grows `r_ds` additional words via `growOnly res0 r_ds`, restores
`res0`, reuses `parkPairs` from `Cslib.DataStructure.WordRAM.RegisterReduce` to move all `k_init`
initialization parameters into their parked slots, and calls `parkPairs` again with the now-zeroed
`res1` to overwrite every remaining virtual slot with `0`.

## Main definitions

* `resPhysRegs`, `res0`, `res1`, `resBase`, `resInitParam`: compact register bank with `1`
  persistent register (`resBase`).
* `initPrologueRCode`, `wrapRBody`, `reduceResizableSubroutineCode`: compiled resizable subroutine
  code bundle.
* `ExecStepsAbove`: lower-bounded analogue of `Resizable.Randomized.ExecSteps` for arbitrary
  relocatable `base`.
* `reduceResizableStateTransition`, `reduceResizableStateTransitionBaseZero`: deterministic
  `Resizable.StateTransitionImpl` reductions.
* `reduceResizableRandStateTransition`, `reduceResizableRandStateTransitionBaseZero`: randomized
  `Resizable.Randomized.StateTransitionImpl` reductions (preserving `Seed`, `seedLaw`, `seedSlack`,
  and `singleState` verbatim).
* `reduceResizableObliviousSequence`, `reduceResizableObliviousSequenceBaseZero`: oblivious
  sequence `Resizable.Randomized.ObliviousSequenceImpl` reductions (preserving `Latent` and
  `S.Contract` verbatim).
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.Resizable.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable Cslib.WordRAM.Resizable.RegisterReduce
open Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open Cslib.DataStructure.WordRAM.Resizable.Randomized (ObliviousPeakFits)

universe u v z

/-! ## §1. Compact register bank and doorstep `RCode` wrappers -/

/-- Physical register count for a reduced resizable subroutine with `k_init` init parameters,
`k_in` operation input registers, and `k_out` operation output registers (`1` persistent register
`resBase` plus overlapping scratch/I/O registers `0 .. max k_init (max k_in k_out) - 1`). -/
abbrev resPhysRegs (k_init k_in k_out : ℕ) : ℕ :=
  max 3 (1 + max k_init (max k_in k_out))

/-- First core scratch register (`0`). -/
def res0 {k_init k_in k_out : ℕ} : Fin (resPhysRegs k_init k_in k_out) :=
  ⟨0, by simp [resPhysRegs]⟩

/-- Second core scratch register (`1`). -/
def res1 {k_init k_in k_out : ℕ} : Fin (resPhysRegs k_init k_in k_out) :=
  ⟨1, by simp [resPhysRegs]⟩

/-- Unique persistent physical register holding `base` (the last register index). -/
def resBase {k_init k_in k_out : ℕ} : Fin (resPhysRegs k_init k_in k_out) :=
  ⟨resPhysRegs k_init k_in k_out - 1, by dsimp only [resPhysRegs]; omega⟩

private theorem res0_ne_res1 {k_init k_in k_out : ℕ} :
    (res0 (k_init := k_init) (k_in := k_in) (k_out := k_out)) ≠ res1 := by
  simp [res0, res1, Fin.ext_iff]

private theorem res0_ne_resBase {k_init k_in k_out : ℕ} :
    (res0 (k_init := k_init) (k_in := k_in) (k_out := k_out)) ≠ resBase := by
  simp only [res0, resBase, ne_eq, Fin.ext_iff, resPhysRegs]; omega

private theorem res1_ne_resBase {k_init k_in k_out : ℕ} :
    (res1 (k_init := k_init) (k_in := k_in) (k_out := k_out)) ≠ resBase := by
  simp only [res1, resBase, ne_eq, Fin.ext_iff, resPhysRegs]; omega

/-- Physical register embedding for the `k_init` initialization parameters (`0 .. k_init - 1`). -/
def resInitParam {k_init k_in k_out : ℕ} : Fin k_init ↪ Fin (resPhysRegs k_init k_in k_out) where
  toFun j := ⟨j.val, by simp [resPhysRegs]; omega⟩
  inj' _ _ h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem resInitParam_ne_resBase {k_init k_in k_out : ℕ} (j : Fin k_init) :
    resInitParam (k_in := k_in) (k_out := k_out) j ≠ resBase := by
  intro h
  have hv : j.val = resPhysRegs k_init k_in k_out - 1 := congrArg Fin.val h
  dsimp only [resPhysRegs] at hv
  omega

/-- Pairs mapping physical init parameter registers `0 .. k_init - 1` to `P.initParams j`. -/
def resInitPairs {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init)
    (k_in k_out : ℕ) : List (Fin (resPhysRegs k_init k_in k_out) × Fin r_ds) :=
  (List.finRange k_init).map fun j => (resInitParam j, P.initParams j)

/-- Virtual register indices not populated by `P.initParams`. -/
def resUninitSlots {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init) :
    List (Fin r_ds) :=
  (List.finRange r_ds).filter fun v => decide (∀ j : Fin k_init, P.initParams j ≠ v)

/-- Pairs mapping physical registers `0 .. inRegs.length - 1` to the virtual inputs in `inRegs`. -/
def resIndexedIn {r_ds : ℕ} (k_init k_out : ℕ) (inRegs : List (Fin r_ds)) :
    List (Fin (resPhysRegs k_init inRegs.length k_out) × Fin r_ds) :=
  (List.finRange inRegs.length).map fun i =>
    (⟨i.val, by simp [resPhysRegs]; omega⟩, inRegs.get i)

/-- Pairs mapping virtual outputs in `outRegs` to physical registers `0 .. outRegs.length - 1`. -/
def resIndexedOut {r_ds : ℕ} (k_init k_in : ℕ) (outRegs : List (Fin r_ds)) :
    List (Fin r_ds × Fin (resPhysRegs k_init k_in outRegs.length)) :=
  (List.finRange outRegs.length).map fun i =>
    (outRegs.get i, ⟨i.val, by simp [resPhysRegs]; omega⟩)

/-- Grow the hardware frontier by `n` words, overwriting only register `dst`. -/
def growOnly {B : Basis} {r_phys : ℕ} (dst : Fin r_phys) : ℕ → RCode B r_phys
  | 0 => .skip
  | n + 1 => .seq (growOnly dst n) (.grow dst)

/-- Adversary-independent initialization prologue setting `resBase := base`, expanding the frontier
from `base` to `base + (r_ds + 1)`, parking `P.initParams`, clearing the doorstep cell `mem[base]`,
and zeroing every remaining parked virtual slot. -/
def initPrologueRCode {B : Basis} {r_ds k_init : ℕ} (φ : exactAdditive.Simulates B)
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

/-- Exact deterministic step count executed by `initPrologueRCode` (`4 * r_ds + 13`). -/
abbrev resInitOverhead {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init) : ℕ :=
  3 + r_ds + parkSteps k_init + parkSteps (resUninitSlots P).length

/-- Closed-form `O(r_ds)` formula `resInitOverhead P = 4 * r_ds + 13`. -/
theorem resInitOverhead_eq {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init) :
    resInitOverhead P = 4 * r_ds + 13 := by
  let inImg : Fin r_ds → Bool := fun v => decide (∃ j : Fin k_init, P.initParams j = v)
  have hlen : ((List.finRange r_ds).filter inImg).length +
      ((List.finRange r_ds).filter (fun v => !inImg v)).length = r_ds := by
    have hsum := List.length_eq_length_filter_add (l := List.finRange r_ds) inImg
    simpa [List.length_finRange] using hsum.symm
  have hun : (resUninitSlots P).length =
      ((List.finRange r_ds).filter (fun v => !inImg v)).length := by
    congr 1; refine List.filter_congr fun v _ => by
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

/-- Wrap a compiled `RCode B r_ds` body with doorstep parking of `inPairs` on entry and unparking
of `outPairs` on exit. -/
def wrapRBody {B : Basis} {r_ds r_phys : ℕ} (φ : exactAdditive.Simulates B)
    (p0 p1 pBase : Fin r_phys)
    (inPairs : List (Fin r_phys × Fin r_ds)) (outPairs : List (Fin r_ds × Fin r_phys))
    (body : RCode B r_ds) : RCode B r_phys :=
  .seq (RCode.ofCode (parkPairs φ p0 p1 pBase inPairs))
    (.seq ((compileRCode φ 1 (r_ds + 1) body).rename (coreMap p0 p1 pBase))
      (RCode.ofCode (unparkPairs φ p0 pBase outPairs)))

/-- Reduced resizable `SubroutineCode` using `resPhysRegs k_init inRegs.length outRegs.length`
registers with the single persistent register `resBase`. -/
def reduceResizableSubroutineCode {B : Basis} {r_ds k_init : ℕ}
    (φ : exactAdditive.Simulates B)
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

/-- `reduceResizableSubroutineCode` introduces no width-reading instructions. -/
theorem reduceResizableSubroutineCode_not_readsWidth {B : Basis} {r_ds k_init : ℕ}
    (φ : exactAdditive.Simulates B)
    {P : SubroutineCode B r_ds k_init} (inRegs outRegs : List (Fin r_ds)) (h : ¬P.ReadsWidth) :
    ¬(reduceResizableSubroutineCode φ P inRegs outRegs).ReadsWidth := by
  let rp := resPhysRegs k_init inRegs.length outRegs.length
  have hpp : ∀ l : List (Fin rp × Fin r_ds),
      ¬(RCode.ofCode (parkPairs φ res0 res1 resBase l)).ReadsWidth := fun l => by
    rw [RCode.readsWidth_ofCode]
    exact parkPairs_not_readsWidth φ res0 res1 resBase l
  have hgrow : ∀ n, ¬(growOnly (B := B) (r_phys := rp) res0 n).ReadsWidth := by
    intro n; induction n with
    | zero => exact id
    | succ _ ih => exact fun hg => hg.elim ih id
  have hup : ∀ l : List (Fin r_ds × Fin rp),
      ¬(RCode.ofCode (unparkPairs φ res0 resBase l)).ReadsWidth := fun l => by
    rw [RCode.readsWidth_ofCode]
    exact unparkPairs_not_readsWidth φ res0 resBase l
  rintro (hi | hc)
  · rcases hi with hp | hc0
    · simp only [initPrologueRCode, RCode.ReadsWidth, Op.ReadsWidth] at hp
      rcases hp with h0 | h1 | h2 | h3 | h4 | h5
      exacts [h0, h1, hgrow _ h2, h3, hpp _ h4, hpp _ h5]
    · rw [RCode.readsWidth_rename] at hc0
      exact compileRCode_not_readsWidth φ 1 (r_ds + 1) (fun hr => h (Or.inl hr)) hc0
  · rcases hc with h1 | (h2 | h3)
    · exact hpp _ h1
    · rw [RCode.readsWidth_rename] at h2
      exact compileRCode_not_readsWidth φ 1 (r_ds + 1) (fun hr => h (Or.inr hr)) h2
    · exact hup _ h3

/-! ## §2. Decoding, encoding, and `RCode` simulation helpers -/

/-- Decode a virtual `RData r_ds` from the doorstep layout (`off = 1, slots = r_ds + 1`). -/
def decodeRPhys {r_phys : ℕ} (base r_ds : ℕ) (z : RData r_phys) : RData r_ds where
  regs := (decodePhys base r_ds z.toData).regs
  mem := (decodePhys base r_ds z.toData).mem
  frontier := z.frontier - (r_ds + 1)

/-- Canonical physical exit state produced by `wrapRBody` for virtual post-state `y : RData r_ds`.
-/
def exitRData {r_ds r_phys : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (outPairs : List (Fin r_ds × Fin r_phys)) (initRegs : Fin r_phys → ℕ) (y : RData r_ds) :
    RData r_phys where
  regs := (exitData base p0 p1 outPairs initRegs y.toData).regs
  mem := (exitData base p0 p1 outPairs initRegs y.toData).mem
  frontier := y.frontier + (r_ds + 1)

/-- Canonical physical representation invariant on `RData r_phys`. -/
def resRep {r_ds r_phys : ℕ} (base : ℕ) (pBase : Fin r_phys) (w : ℕ) (z : RData r_phys) : Prop :=
  z.Bounded w ∧ z.regs pBase = base ∧ z.mem base = 0 ∧ r_ds + 1 ≤ z.frontier

/-- Standalone argument encoder mapping virtual argument values onto `inPairs`'s physical inputs.
-/
def resEncode {Op : Type v} {r_ds r_phys : ℕ} (inPairs : List (Fin r_phys × Fin r_ds))
    (encode : Op → Fin r_ds → ℕ) (o : Op) (q : Fin r_phys) : ℕ :=
  match inPairs.find? (fun p => decide (p.1 = q)) with
  | some p => encode o p.2
  | none => 0

/-- Physical entry predicate requiring every virtual register assignment agreeing with `inPairs` to
satisfy the source `argMatch`. -/
def resArgMatch {Op : Type v} {r_ds r_phys : ℕ} (inPairs : List (Fin r_phys × Fin r_ds))
    (argMatch : Op → (Fin r_ds → ℕ) → Prop) (o : Op) (regs : Fin r_phys → ℕ) : Prop :=
  ∀ rv : Fin r_ds → ℕ, (∀ p ∈ inPairs, rv p.2 = regs p.1) → argMatch o rv

/-- Physical output decoder reading each virtual register in `outPairs` from its target slot. -/
def resDecode {Op : Type v} {Result : Op → Type z} {r_ds r_phys : ℕ}
    (outPairs : List (Fin r_ds × Fin r_phys))
    (decode : (o : Op) → (Fin r_ds → ℕ) → Option (Result o))
    (o : Op) (regs : Fin r_phys → ℕ) : Option (Result o) :=
  decode o fun v =>
    match outPairs.find? (fun p => decide (p.1 = v)) with
    | some p => regs p.2
    | none => 0

private theorem pmf_bind_congr_s {α β : Type _} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff ..).mpr ha)]

private def initVirtRData {B : Basis} {r_ds k_init : ℕ} (P : SubroutineCode B r_ds k_init)
    (base : ℕ) (params : Fin k_init → ℕ) (mem : ℕ → ℕ) : RData r_ds where
  regs v := match (List.finRange k_init).find? (fun j => decide (P.initParams j = v)) with
    | some j => params j
    | none => 0
  mem := mem
  frontier := base

private theorem initVirtRData_bounded {B : Basis} {r_ds k_init k_in k_out w base : ℕ}
    (P : SubroutineCode B r_ds k_init) (params : Fin k_init → ℕ)
    {x₀ : RData (resPhysRegs k_init k_in k_out)} (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j) :
    (initVirtRData P base params x₀.mem).Bounded w := by
  refine ⟨⟨fun v => ?_, hx₀.1.2⟩, hfr₀ ▸ hx₀.2.1, hfr₀ ▸ hx₀.2.2⟩
  dsimp only [initVirtRData, RData.toData_regs]
  cases hf : (List.finRange k_init).find? (fun j => decide (P.initParams j = v)) with
  | none => exact fits_zero w
  | some j => dsimp only; rw [← hpar j]; exact hx₀.regs_fits _

private theorem find?_eq_some_decide {α : Type _} (p : α → Prop) [DecidablePred p] {l : List α}
    {a : α} (h : l.find? (fun x => decide (p x)) = some a) : p a :=
  of_decide_eq_true (List.find?_some (p := fun x => decide (p x)) h)

private theorem initVirtRData_params {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init) (base : ℕ) (params : Fin k_init → ℕ) (mem : ℕ → ℕ)
    (j : Fin k_init) : (initVirtRData P base params mem).regs (P.initParams j) = params j := by
  dsimp only [initVirtRData]
  have hsome := List.find?_isSome (p := fun i => decide (P.initParams i = P.initParams j)).mpr
    ⟨j, List.mem_finRange j, by simp⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  cases P.initParams.injective (find?_eq_some_decide (fun i => P.initParams i = P.initParams j) hi)
  rw [hi]

private theorem liftInit_bounded {r_ds k_init k_in k_out w base : ℕ}
    {x₀ : RData (resPhysRegs k_init k_in k_out)} (hx₀ : x₀.Bounded w) {y : RData r_ds}
    (hyb : y.Bounded w) (hylo : base ≤ y.frontier) (hfit : Fits w (y.frontier + (r_ds + 1))) :
    let rp := resPhysRegs k_init k_in k_out
    let rInit := Function.update x₀.regs (resBase : Fin rp) base
    RData.Bounded w ⟨clearCoreRegs res0 res1 rInit, embMem base 1 (r_ds + 1) 0 y.toData,
      y.frontier + (r_ds + 1)⟩ := by
  intro rp rInit
  refine ⟨⟨fun q => ?_, (emb_bounded (hfit.of_le (by omega)) (fits_zero w) hyb.1).2⟩, hfit,
    fun a ha => ?_⟩
  · by_cases h1 : q = res1
    · subst h1; simp [clearCoreRegs]
    · by_cases h0 : q = res0
      · subst h0; simp [clearCoreRegs, h1]
      · by_cases hb : q = resBase
        · subst hb
          have hrb : clearCoreRegs res0 res1 rInit resBase = base := by
            simp [clearCoreRegs, res1_ne_resBase.symm, res0_ne_resBase.symm, rInit]
          change Fits w (clearCoreRegs res0 res1 rInit resBase)
          rw [hrb]; exact hfit.of_le (by omega)
        · simp [clearCoreRegs, h1, h0, rInit, hb, hx₀.regs_fits q]
  · simp only [embMem, memInsert] at ha ⊢
    have h1 : ¬a < base := by omega
    have h2 : ¬a < base + (r_ds + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    exact hyb.zero_above (by omega)

private theorem decodeRPhys_bounded {r_phys r_ds w base : ℕ} {z : RData r_phys}
    (hz : z.Bounded w) (hge : base + (r_ds + 1) ≤ z.frontier) :
    (decodeRPhys base r_ds z).Bounded w := by
  refine ⟨decodePhys_bounded hz.1, hz.2.1.of_le (Nat.sub_le _ _), fun a ha => ?_⟩
  simp only [decodeRPhys, decodePhys] at ha ⊢
  rw [shiftAddr_ge (by omega)]
  exact hz.zero_above (by omega)

private theorem exitRData_resRep {r_ds r_phys w base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase) (hfit : Fits w (base + (r_ds + 1)))
    (outPairs : List (Fin r_ds × Fin r_phys)) (hout_ne : ∀ p ∈ outPairs, p.2 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hr : ∀ q, Fits w (initRegs q)) (hb : initRegs pBase = base)
    {y : RData r_ds} (hyb : y.Bounded w) (hylo : base ≤ y.frontier)
    (hyhi : Fits w (y.frontier + (r_ds + 1))) :
    resRep (r_ds := r_ds) base pBase w (exitRData base p0 p1 outPairs initRegs y) := by
  refine ⟨⟨exitData_bounded base p0 p1 hfit outPairs hr hyb.1, hyhi, fun a ha => ?_⟩,
    exitData_base h0b h1b outPairs hout_ne hb y.toData,
    exitData_door base p0 p1 outPairs initRegs y.toData, Nat.le_add_left _ _⟩
  simp only [exitRData, exitData, embMem, memInsert] at ha ⊢
  have h1 : ¬a < base := by omega
  have h2 : ¬a < base + (r_ds + 1) := by omega
  simp only [h1, h2, ↓reduceIte]
  exact hyb.zero_above (by omega)

private theorem decodeRPhys_exitRData {r_ds r_phys : ℕ} (base : ℕ) (p0 p1 : Fin r_phys)
    (outPairs : List (Fin r_ds × Fin r_phys)) (initRegs : Fin r_phys → ℕ) (y : RData r_ds) :
    decodeRPhys base r_ds (exitRData base p0 p1 outPairs initRegs y) = y := by
  have hd := decodePhys_exitData base p0 p1 outPairs initRegs y.toData
  exact RData.ext (congrArg Data.regs hd) (congrArg Data.mem hd) (Nat.add_sub_cancel _ _)

private theorem coreMap_rcomap_clear {r_ds r_phys base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base) (x : RData r_ds) :
    RData.comap (coreMap p0 p1 pBase)
      ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r_ds + 1) 0 x.toData, x.frontier + (r_ds + 1)⟩ =
      embR base 1 (r_ds + 1) 0 x := by
  refine RData.ext (funext fun i => ?_) rfl rfl
  fin_cases i <;>
    simp [RData.comap, coreMap, clearCoreRegs, embR, embRWith, embWith, h01, h0b.symm, h1b.symm, hb]

private theorem coreMap_rextend_clear {r_ds r_phys base : ℕ} {p0 p1 pBase : Fin r_phys}
    (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    {initRegs : Fin r_phys → ℕ} (hb : initRegs pBase = base) (m : ℕ → ℕ) (fr : ℕ)
    (y : RData r_ds) :
    (embR base 1 (r_ds + 1) 0 y).extend (coreMap p0 p1 pBase)
      ⟨clearCoreRegs p0 p1 initRegs, m, fr⟩ =
      ⟨clearCoreRegs p0 p1 initRegs, embMem base 1 (r_ds + 1) 0 y.toData,
        y.frontier + (r_ds + 1)⟩ := by
  have hinj := coreMap_injective h01 h0b h1b
  refine RData.ext (funext fun q => ?_) rfl rfl
  by_cases h0 : q = p0
  · subst q
    have he := Data.extend_regs_of_eq hinj (embR base 1 (r_ds + 1) 0 y).toData
      ⟨clearCoreRegs p0 p1 initRegs, m⟩ 0 p0 rfl
    change ((embR base 1 (r_ds + 1) 0 y).toData.extend (coreMap p0 p1 pBase)
      ⟨clearCoreRegs p0 p1 initRegs, m⟩).regs p0 = _
    rw [he]; simp [embR, embRWith, embWith, clearCoreRegs, h01]
  · by_cases h1 : q = p1
    · subst q
      have he := Data.extend_regs_of_eq hinj (embR base 1 (r_ds + 1) 0 y).toData
        ⟨clearCoreRegs p0 p1 initRegs, m⟩ 1 p1 rfl
      change ((embR base 1 (r_ds + 1) 0 y).toData.extend (coreMap p0 p1 pBase)
        ⟨clearCoreRegs p0 p1 initRegs, m⟩).regs p1 = _
      rw [he]; simp [embR, embRWith, embWith, clearCoreRegs]
    · by_cases hpb : q = pBase
      · subst q
        have he := Data.extend_regs_of_eq hinj (embR base 1 (r_ds + 1) 0 y).toData
          ⟨clearCoreRegs p0 p1 initRegs, m⟩ 2 pBase rfl
        change ((embR base 1 (r_ds + 1) 0 y).toData.extend (coreMap p0 p1 pBase)
          ⟨clearCoreRegs p0 p1 initRegs, m⟩).regs pBase = _
        rw [he]; simp [embR, embRWith, embWith, clearCoreRegs, h1b.symm, h0b.symm, hb]
      · exact Data.extend_regs_of_forall_ne (embR base 1 (r_ds + 1) 0 y).toData
          ⟨clearCoreRegs p0 p1 initRegs, m⟩ q fun i => by fin_cases i <;> tauto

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
      (hf.of_le (by omega)) hz
    refine ih.seq fun y ⟨hreg, hdem, hfr⟩ =>
      .grow (by omega) (by rw [hfr]; exact hf) fun mem' hdem' => ?_
    refine ⟨fun q hq => by dsimp only; rw [Function.update_of_ne hq, hreg q hq], ?_,
      by dsimp only; omega⟩
    rw [hfr] at hdem'
    exact hdem.trans_one hdem'

private theorem initPrologue_exec {B : Basis} {r_ds k_init k_in k_out w L_peak base : ℕ}
    (φ : exactAdditive.Simulates B) (P : SubroutineCode B r_ds k_init)
    (params : Fin k_init → ℕ) {x₀ : RData (resPhysRegs k_init k_in k_out)}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base)
    (hpar : ∀ j, x₀.regs (resInitParam j) = params j)
    (hL : base + (r_ds + 1) ≤ L_peak) (hfit : Fits w (base + (r_ds + 1))) :
    RDemonicExec w L_peak (initPrologueRCode φ P k_in k_out) x₀ (resInitOverhead P)
      (· = ⟨clearCoreRegs res0 res1 (Function.update x₀.regs resBase base),
        embMem base 1 (r_ds + 1) 0 (initVirtRData P base params x₀.mem).toData,
        base + (r_ds + 1)⟩) := by
  let rp := resPhysRegs k_init k_in k_out
  let p0 : Fin rp := res0
  let p1 : Fin rp := res1
  let pb : Fin rp := resBase
  have h1 : RDemonicExec (B := B) w L_peak (.grow pb) x₀ 1 fun x₁ =>
      x₁.regs = Function.update x₀.regs pb base ∧ DemonicGrow w base 1 x₀.mem x₁.mem ∧
        x₁.frontier = base + 1 :=
    .grow (by omega) (by rw [hfr₀]; exact hfit.of_le (by omega)) fun m₁ hm₁ =>
      ⟨by simp [hfr₀], by simpa [hfr₀] using hm₁, by simp [hfr₀]⟩
  refine (h1.seq fun x₁ ⟨hr₁, hm₁, hf₁⟩ => ?_).mono
    (show 1 + (1 + (r_ds + (1 + (parkSteps k_init + parkSteps (resUninitSlots P).length)))) ≤
      resInitOverhead P by simp only [resInitOverhead, parkSteps]; omega) fun _ h => h
  have hr1_0 : x₁.regs p0 = x₀.regs p0 := by rw [hr₁, Function.update_of_ne res0_ne_resBase]
  have hr1_b : x₁.regs pb = base := by rw [hr₁, Function.update_self]
  let x₂ := x₁.write base (x₀.regs p0)
  have h2 : RDemonicExec (B := B) w L_peak (.op (.store pb p0)) x₁ 1 (· = x₂) :=
    .op (by omega) (by simp [evalResizable, hr1_b, hr1_0, hf₁, x₂]) rfl
  have hz₂ : ∀ a, x₂.frontier ≤ a → x₂.mem a = 0 := fun a ha => by
    simp only [x₂, RData.write_frontier, hf₁] at ha
    simp only [x₂, RData.write_mem, Function.update_of_ne (by omega : a ≠ base)]
    exact hm₁.2.2 a (by omega)
  have h3 := growOnly_exec (B := B) (w := w) (L_peak := L_peak) p0 r_ds x₂
    (by simp [x₂, hf₁]; omega) (by simpa [x₂, hf₁, Nat.add_assoc, Nat.add_comm 1] using hfit) hz₂
  refine h2.seq_eq (h3.seq fun x₃ ⟨hr₃, hm₃, hf₃⟩ => ?_)
  have hf3_eq : x₃.frontier = base + (r_ds + 1) := by
    simp only [x₂, RData.write_frontier, hf₁] at hf₃; omega
  have hr3_b : x₃.regs pb = base := (hr₃ pb res0_ne_resBase.symm).trans hr1_b
  have hm3_door : x₃.mem base = x₀.regs p0 := by
    have hlt : base < x₂.frontier := by simp [x₂, hf₁]
    rw [hm₃.1 base hlt]; simp [x₂, RData.write]
  let x₄ := x₃.set p0 (x₀.regs p0)
  have hr4_eq : x₄.regs = Function.update x₀.regs pb base := by
    funext q
    by_cases hq : q = p0
    · subst hq; rw [RData.set_regs, Function.update_self, Function.update_of_ne res0_ne_resBase]
    · rw [RData.set_regs, Function.update_of_ne hq, hr₃ q hq]; exact congrFun hr₁ q
  have h4 : RDemonicExec (B := B) w L_peak (.op (.load p0 pb)) x₃ 1 (· = x₄) :=
    .op (by omega) (by simp [evalResizable, hr3_b, hf3_eq, hm3_door, x₄]) rfl
  let ip := resInitPairs P k_in k_out
  have hip_agree : ∀ q₁ ∈ ip, ∀ q₂ ∈ ip, q₁.2 = q₂.2 → x₄.regs q₁.1 = x₄.regs q₂.1 := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hq₁
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hq₂
    cases P.initParams.injective heq; rfl
  have h5 := RDemonicExec.of_execBoundedExact (x := x₄) (L_peak := L_peak)
    (by simp [x₄, hf3_eq]; omega) (by simp [x₄, hf3_eq])
    (parkPairs_execBoundedExact φ res0_ne_res1 res0_ne_resBase res1_ne_resBase hfit le_rfl ip
      x₄.toData (by rw [RData.toData_regs, hr4_eq, Function.update_self]) hip_agree)
  let x₅ : RData rp := ⟨clearCoreRegs p0 p1 x₄.regs,
    embMem base 1 (r_ds + 1) 0 (updateVirtRegs ip x₄.regs (decodePhys base r_ds x₄.toData)),
    base + (r_ds + 1)⟩
  have h5' : RDemonicExec w L_peak (RCode.ofCode (parkPairs φ p0 p1 pb ip)) x₄
      (parkSteps k_init) (· = x₅) := by
    simpa [ip, resInitPairs, List.length_map, List.length_finRange, x₅, x₄, hf3_eq] using h5
  let zp := (resUninitSlots P).map fun v => (p1, v)
  have h6 := RDemonicExec.of_execBoundedExact (x := x₅) (L_peak := L_peak) (by simp [x₅]; omega)
    (by simp [x₅]) (parkPairs_execBoundedExact φ res0_ne_res1 res0_ne_resBase res1_ne_resBase
      hfit le_rfl zp x₅.toData
      (by simp [x₅, clearCoreRegs, p0, p1, pb, res1_ne_resBase.symm, res0_ne_resBase.symm, hr4_eq])
      (fun q₁ hq₁ q₂ hq₂ _ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq₁
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq₂; rfl))
  refine h4.seq_eq (h5'.seq_eq (h6.mono (by simp [zp]) fun z hz => ?_))
  subst hz
  refine RData.ext ?_ ?_ rfl
  · funext q
    by_cases h1q : q = res1
    · subst h1q; simp [x₅, clearCoreRegs, p1]
    · by_cases h0q : q = res0
      · subst h0q; simp [x₅, clearCoreRegs, p0, p1, h1q]
      · simp [x₅, clearCoreRegs, p0, p1, pb, h1q, h0q, hr4_eq]
  · apply congrArg (embMem base 1 (r_ds + 1) 0)
    have hdec5 : decodePhys base r_ds x₅.toData =
        updateVirtRegs ip x₄.regs (decodePhys base r_ds x₄.toData) :=
      decodePhys_embMem base 0 (clearCoreRegs p0 p1 x₄.regs) _
    rw [hdec5]
    ext v
    · simp only [updateVirtRegs, initVirtRData]
      by_cases hex : ∃ j : Fin k_init, P.initParams j = v
      · obtain ⟨j, rfl⟩ := hex
        have hnone : zp.find? (fun p => decide (p.2 = P.initParams j)) = none :=
          List.find?_eq_none.mpr fun p hp => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
            have hne := of_decide_eq_true (List.mem_filter.mp hu).2 j
            exact fun h => hne (of_decide_eq_true h).symm
        have hfind1 : (List.finRange k_init).find? (fun i => decide (P.initParams i =
            P.initParams j)) = some j := by
          have hs := List.find?_isSome (p := fun i => decide (P.initParams i = P.initParams j)).mpr
            ⟨j, List.mem_finRange j, by simp⟩
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
          cases P.initParams.injective
            (find?_eq_some_decide (fun i => P.initParams i = P.initParams j) hi)
          exact hi
        have hfind2 : ip.find? (fun p => decide (p.2 = P.initParams j)) =
            some (resInitParam j, P.initParams j) := by
          have hs := List.find?_isSome (p := fun p : Fin rp × Fin r_ds =>
            decide (p.2 = P.initParams j)).mpr
            ⟨(resInitParam j, P.initParams j),
              (List.mem_map (f := fun j => (resInitParam (k_in := k_in) (k_out := k_out) j,
                P.initParams j))).mpr ⟨j, List.mem_finRange j, rfl⟩,
              by simp⟩
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
          cases P.initParams.injective
            (find?_eq_some_decide (fun p : Fin rp × Fin r_ds => p.2 = P.initParams j) hq)
          exact hq
        dsimp only [RData.toData]
        rw [hnone, hfind1, hfind2]
        dsimp only
        rw [hr4_eq, Function.update_of_ne (resInitParam_ne_resBase j), hpar j]
      · have hmem : (p1, v) ∈ zp := List.mem_map.mpr ⟨v, List.mem_filter.mpr
          ⟨List.mem_finRange v, decide_eq_true fun j h => hex ⟨j, h⟩⟩, rfl⟩
        have hsome := List.find?_isSome (p := fun p => decide (p.2 = v)).mpr
          ⟨(p1, v), hmem, by simp⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
        have hnone : (List.finRange k_init).find? (fun i => decide (P.initParams i = v)) = none :=
          List.find?_eq_none.mpr fun j _ => fun h => hex ⟨j, of_decide_eq_true h⟩
        dsimp only [RData.toData]
        rw [hq, hnone]
        simp [x₅, clearCoreRegs, p1]
    · simp only [updateVirtRegs, decodePhys, RData.toData_mem, x₄, RData.set_mem, initVirtRData]
      by_cases hlt : v < base
      · rw [shiftAddr_lt hlt, hm₃.1 v (by simp [x₂, hf₁]; omega)]
        simp only [x₂, RData.write_mem, Function.update_of_ne (by omega : v ≠ base)]
        exact hm₁.1 v hlt
      · rw [shiftAddr_ge (by omega), hm₃.2.2 _ (by simp [x₂, hf₁]; omega),
          hx₀.zero_above (by omega)]

private theorem wrapRBody_demonic {B : Basis} {r_ds r_phys w base L_peak n : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {p0 p1 pBase : Fin r_phys} (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    (inPairs : List (Fin r_phys × Fin r_ds)) (outPairs : List (Fin r_ds × Fin r_phys))
    (hout_ne : ∀ p ∈ outPairs, p.2 ≠ pBase)
    {c : RCode B r_ds} {z : RData r_phys} {y : RData r_ds}
    (hrep : resRep (r_ds := r_ds) base pBase w z)
    (hge : base + (r_ds + 1) ≤ z.frontier)
    (hfit : Fits w (L_peak + (r_ds + 1)))
    (hagree : ∀ q₁ ∈ inPairs, ∀ q₂ ∈ inPairs, q₁.2 = q₂.2 → z.regs q₁.1 = z.regs q₂.1)
    (h : RDemonicExecAbove w base L_peak c
      ⟨(updateVirtRegs inPairs z.regs (decodePhys base r_ds z.toData)).regs,
        (decodePhys base r_ds z.toData).mem, z.frontier - (r_ds + 1)⟩ n (· = y)) :
    RDemonicExec w (L_peak + (r_ds + 1))
      (wrapRBody φ p0 p1 pBase inPairs outPairs c) z
      (dilation * n + callOverhead inPairs.length outPairs.length)
      (· = exitRData base p0 p1 outPairs z.regs y) ∧
      base ≤ y.frontier ∧ y.frontier ≤ L_peak := by
  let xV : RData r_ds := ⟨(updateVirtRegs inPairs z.regs (decodePhys base r_ds z.toData)).regs,
    (decodePhys base r_ds z.toData).mem, z.frontier - (r_ds + 1)⟩
  have hxV_fr : base ≤ xV.frontier := by simp [xV]; omega
  have hL_ge : base ≤ L_peak := hxV_fr.trans h.toRDemonicExec.frontier_le
  have hfit_slot : Fits w (base + (r_ds + 1)) := hfit.of_le (by omega)
  have hfz : z.frontier ≤ L_peak + (r_ds + 1) := by
    have := h.toRDemonicExec.frontier_le; dsimp only [xV] at this; omega
  have h1 := RDemonicExec.of_execBoundedExact (L := base + (r_ds + 1)) (x := z)
    (L_peak := L_peak + (r_ds + 1)) hfz hge
    (parkPairs_execBoundedExact φ h01 h0b h1b hfit_slot le_rfl inPairs z.toData hrep.2.1 hagree)
  let zMid : RData r_phys := ⟨clearCoreRegs p0 p1 z.regs,
    embMem base 1 (r_ds + 1) 0 xV.toData, xV.frontier + (r_ds + 1)⟩
  have hmid0 := compileRCode_rDemonicExecAbove φ hArity (off := 1) (slots := r_ds + 1) (door := 0)
    (by omega) hfit h hxV_fr
  have hmid_eq : RDemonicExec w (L_peak + (r_ds + 1))
      ((compileRCode φ 1 (r_ds + 1) c).rename (coreMap p0 p1 pBase)) zMid (dilation * n)
      (fun u => u = ⟨clearCoreRegs p0 p1 z.regs, embMem base 1 (r_ds + 1) 0 y.toData,
        y.frontier + (r_ds + 1)⟩ ∧ base ≤ y.frontier ∧ y.frontier ≤ L_peak) := by
    rw [← coreMap_rcomap_clear h01 h0b h1b hrep.2.1 xV] at hmid0
    refine (hmid0.rename (coreMap_injective h01 h0b h1b)).mono le_rfl ?_
    rintro _ ⟨_, ⟨y', rfl, hby, hLy, rfl⟩, rfl⟩
    exact ⟨coreMap_rextend_clear h01 h0b h1b hrep.2.1 _ _ y', hby, hLy⟩
  obtain ⟨_, ⟨_, hby, hLy⟩, _⟩ := hmid_eq.exists_post_frontier_le
  let zPost : RData r_phys := ⟨clearCoreRegs p0 p1 z.regs,
    embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩
  have h3 := RDemonicExec.of_execBoundedExact (L := base + (r_ds + 1)) (x := zPost)
    (L_peak := L_peak + (r_ds + 1)) (by simp only [zPost]; omega) (by simp only [zPost]; omega)
    (unparkPairs_execBoundedExact φ h0b hfit_slot le_rfl outPairs hout_ne zPost.toData
      (by simp [zPost, clearCoreRegs, h1b.symm, h0b.symm, hrep.2.1]))
  have hzMid_eq : (⟨clearCoreRegs p0 p1 z.regs, embMem base 1 (r_ds + 1) 0
      (updateVirtRegs inPairs z.regs (decodePhys base r_ds z.toData)), z.frontier⟩ : RData r_phys) =
      zMid := RData.ext rfl rfl (by simp only [zMid, xV]; omega)
  exact ⟨((h1.mono le_rfl fun _ hu => hu.trans hzMid_eq).seq_eq
    ((hmid_eq.mono le_rfl fun _ hu => hu.1).seq_eq h3)).mono
    (by simp only [callOverhead]; omega) fun _ h => h, hby, hLy⟩

private theorem wrapRBody_dist {B : Basis} {r_ds r_phys w base L_peak : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {p0 p1 pBase : Fin r_phys} (h01 : p0 ≠ p1) (h0b : p0 ≠ pBase) (h1b : p1 ≠ pBase)
    (inPairs : List (Fin r_phys × Fin r_ds)) (outPairs : List (Fin r_ds × Fin r_phys))
    (hout_ne : ∀ p ∈ outPairs, p.2 ≠ pBase)
    {c : RCode B r_ds} {z : RData r_phys} {μ : PMF (RData r_ds)} {T : ℝ≥0∞}
    (hrep : resRep (r_ds := r_ds) base pBase w z)
    (hge : base + (r_ds + 1) ≤ z.frontier)
    (hfit : Fits w (L_peak + (r_ds + 1)))
    (hagree : ∀ q₁ ∈ inPairs, ∀ q₂ ∈ inPairs, q₁.2 = q₂.2 → z.regs q₁.1 = z.regs q₂.1)
    (h : ExecRCodeDistAbove w base c
      ⟨(updateVirtRegs inPairs z.regs (decodePhys base r_ds z.toData)).regs,
        (decodePhys base r_ds z.toData).mem, z.frontier - (r_ds + 1)⟩ μ T L_peak) :
    ExecRCodeDist w (wrapRBody φ p0 p1 pBase inPairs outPairs c) z
      (μ.map (exitRData base p0 p1 outPairs z.regs))
      ((dilation : ℝ≥0∞) * T + (callOverhead inPairs.length outPairs.length : ℝ≥0∞))
      (L_peak + (r_ds + 1)) ∧
      ∀ y ∈ μ.support, base ≤ y.frontier ∧ y.frontier ≤ L_peak := by
  classical
  let xV : RData r_ds := ⟨(updateVirtRegs inPairs z.regs (decodePhys base r_ds z.toData)).regs,
    (decodePhys base r_ds z.toData).mem, z.frontier - (r_ds + 1)⟩
  have hxV_fr : base ≤ xV.frontier := by simp [xV]; omega
  have hL_ge : base ≤ L_peak := hxV_fr.trans h.toExecRCodeDist.frontier_le
  have hfit_slot : Fits w (base + (r_ds + 1)) := hfit.of_le (by omega)
  have hfz : z.frontier ≤ L_peak + (r_ds + 1) := by
    have := h.toExecRCodeDist.frontier_le; dsimp only [xV] at this; omega
  let zMid : RData r_phys := ⟨clearCoreRegs p0 p1 z.regs,
    embMem base 1 (r_ds + 1) 0 xV.toData, xV.frontier + (r_ds + 1)⟩
  have h1 : ExecRCodeDist w (RCode.ofCode (parkPairs φ p0 p1 pBase inPairs)) z (PMF.pure zMid)
      (parkSteps inPairs.length : ℝ≥0∞) (L_peak + (r_ds + 1)) :=
    ExecRCodeDist.of_demonicExec
      ((RDemonicExec.of_execBoundedExact (L := base + (r_ds + 1)) (x := z)
        (L_peak := L_peak + (r_ds + 1)) hfz hge
        (parkPairs_execBoundedExact φ h01 h0b h1b hfit_slot le_rfl inPairs z.toData hrep.2.1
          hagree)).mono le_rfl fun _ hu =>
        hu.trans (RData.ext rfl rfl (by simp only [zMid, xV]; omega)))
  obtain ⟨hmid0, hsup⟩ := compileRCode_execRCodeDistAbove φ hArity (off := 1) (slots := r_ds + 1)
    (door := 0) (by omega) hfit h hxV_fr
  rw [← coreMap_rcomap_clear h01 h0b h1b hrep.2.1 xV] at hmid0
  let midOf (y : RData r_ds) : RData r_phys := ⟨clearCoreRegs p0 p1 z.regs,
    embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩
  have hmid_inj : Function.Injective midOf := fun y₁ y₂ heq => by
    have := congrArg (decodeRPhys base r_ds) heq
    have hd : ∀ y : RData r_ds, decodeRPhys base r_ds (midOf y) = y := fun y =>
      RData.ext
        (congrArg Data.regs (decodePhys_embMem base 0 (clearCoreRegs p0 p1 z.regs) y.toData))
        (congrArg Data.mem (decodePhys_embMem base 0 (clearCoreRegs p0 p1 z.regs) y.toData))
        (Nat.add_sub_cancel _ _)
    rwa [hd, hd] at this
  have hmid : ExecRCodeDist w
      ((compileRCode φ 1 (r_ds + 1) c).rename (coreMap p0 p1 pBase)) zMid (μ.map midOf)
      ((dilation : ℝ≥0∞) * T) (L_peak + (r_ds + 1)) := by
    refine (execRCodeDist_rename (coreMap_injective h01 h0b h1b) hmid0).congr_dist ?_ le_rfl
    rw [PMF.map_comp]
    exact congrArg (μ.map ·) (funext fun y => coreMap_rextend_clear h01 h0b h1b hrep.2.1 _ _ y)
  let μ3 := Function.extend midOf (fun y => PMF.pure (exitRData base p0 p1 outPairs z.regs y))
    PMF.pure
  have h3 : ∀ u ∈ (μ.map midOf).support,
      ExecRCodeDist w (RCode.ofCode (unparkPairs φ p0 pBase outPairs)) u (μ3 u)
        (unparkSteps outPairs.length : ℝ≥0∞) (L_peak + (r_ds + 1)) := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨hby, hLy⟩ := hsup y hy
    rw [show μ3 (midOf y) = PMF.pure (exitRData base p0 p1 outPairs z.regs y) from
      hmid_inj.extend_apply ..]
    exact ExecRCodeDist.of_demonicExec (RDemonicExec.of_execBoundedExact (L := base + (r_ds + 1))
      (x := midOf y) (L_peak := L_peak + (r_ds + 1)) (by simp only [midOf]; omega)
      (by simp only [midOf]; omega)
      (unparkPairs_execBoundedExact φ h0b hfit_slot le_rfl outPairs hout_ne (midOf y).toData
        (by simp [midOf, clearCoreRegs, h1b.symm, h0b.symm, hrep.2.1])))
  refine ⟨(h1.seq_pure (hmid.seq_const h3 (fun _ _ => le_rfl))).congr_dist ?_ ?_, hsup⟩
  · rw [PMF.bind_map, ← PMF.bind_pure_comp]
    exact pmf_bind_congr_s _ _ _ fun y _ => by
      dsimp only [Function.comp_def, μ3]; exact hmid_inj.extend_apply ..
  · simp only [callOverhead, Nat.cast_add]; exact le_of_eq (by ring)

private theorem resIndexedIn_agree {r_ds k_init k_out : ℕ} (inRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup) (regs : Fin (resPhysRegs k_init inRegs.length k_out) → ℕ) :
    ∀ q₁ ∈ resIndexedIn k_init k_out inRegs, ∀ q₂ ∈ resIndexedIn k_init k_out inRegs,
      q₁.2 = q₂.2 → regs q₁.1 = regs q₂.1 := by
  intro q₁ hq₁ q₂ hq₂ heq
  obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hq₁
  obtain ⟨i₂, _, rfl⟩ := List.mem_map.mp hq₂
  cases (List.nodup_iff_injective_get.mp hin_nd) heq
  rfl

private theorem resIndexedOut_snd_nodup {r_ds k_init k_in : ℕ} (outRegs : List (Fin r_ds)) :
    ((resIndexedOut k_init k_in outRegs).map Prod.snd).Nodup := by
  rw [resIndexedOut, List.map_map]
  exact (List.nodup_finRange _).map fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)

private theorem resIndexedOut_ne_base {r_ds k_init k_in : ℕ} (outRegs : List (Fin r_ds)) :
    ∀ p ∈ resIndexedOut k_init k_in outRegs,
      p.2 ≠ resBase (k_init := k_init) (k_in := k_in) (k_out := outRegs.length) := by
  intro p hp; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  simp [resBase, Fin.ext_iff, resPhysRegs]; omega

private theorem resEncode_matches {Op : Type v} {r_ds k_init k_out : ℕ}
    (inRegs : List (Fin r_ds)) (encode : Op → Fin r_ds → ℕ)
    (argMatch : Op → (Fin r_ds → ℕ) → Prop)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = encode o v) → argMatch o rv)
    (o : Op) (regs : Fin (resPhysRegs k_init inRegs.length k_out) → ℕ) :
    resArgMatch (resIndexedIn k_init k_out inRegs) argMatch o
      (fun q => if decide (q ≠ resBase) then resEncode (resIndexedIn k_init k_out inRegs)
        encode o q else regs q) := by
  let ip := resIndexedIn k_init k_out inRegs
  intro rv hrv
  apply hin_cov o rv
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  let p : Fin (resPhysRegs k_init inRegs.length k_out) × Fin r_ds :=
    (⟨i.val, by simp [resPhysRegs]; omega⟩, inRegs.get i)
  have hpm : p ∈ ip := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hne : p.1 ≠ resBase := by simp only [p, resBase, ne_eq, Fin.ext_iff, resPhysRegs]; omega
  rw [hrv p hpm]; dsimp only; rw [decide_eq_true hne]
  dsimp only [↓reduceIte, resEncode]
  have hsome := List.find?_isSome (p := fun q => decide (q.1 = p.1)).mpr ⟨p, hpm, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  have hqm := List.mem_of_find?_eq_some hq
  have hqp : q.1 = p.1 := find?_eq_some_decide (fun q : _ × _ => q.1 = p.1) hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hqm
  have hij : j = i := Fin.ext (by simpa [p] using congrArg Fin.val hqp)
  subst hij; rw [hq]; rfl

private theorem resEncode_fits {Op : Type v} {r_ds k_init k_out w : ℕ}
    (inRegs : List (Fin r_ds)) (encode : Op → Fin r_ds → ℕ) (o : Op)
    (hfit : ∀ v ∈ inRegs, Fits w (encode o v))
    (q : Fin (resPhysRegs k_init inRegs.length k_out)) :
    Fits w (resEncode (resIndexedIn k_init k_out inRegs) encode o q) := by
  unfold resEncode
  cases hf : (resIndexedIn k_init k_out inRegs).find? (fun p => decide (p.1 = q)) with
  | none => exact fits_zero w
  | some p =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    exact hfit _ (List.get_mem inRegs i)

private theorem updateVirtRegs_matches {Op : Type v} {r_ds r_phys : ℕ}
    (inPairs : List (Fin r_phys × Fin r_ds)) (argMatch : Op → (Fin r_ds → ℕ) → Prop)
    (o : Op) (phys : Fin r_phys → ℕ) (x : Data r_ds)
    (harg : resArgMatch inPairs argMatch o phys)
    (hagree : ∀ q₁ ∈ inPairs, ∀ q₂ ∈ inPairs, q₁.2 = q₂.2 → phys q₁.1 = phys q₂.1) :
    argMatch o (updateVirtRegs inPairs phys x).regs := by
  apply harg
  intro p hp
  simp only [updateVirtRegs]
  have hsome := List.find?_isSome (p := fun q => decide (q.2 = p.2)).mpr ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  rw [hq]
  exact hagree q (List.mem_of_find?_eq_some hq) p hp
    (find?_eq_some_decide (fun q : _ × _ => q.2 = p.2) hq)

private theorem resDecode_exit {Op : Type v} {Result : Op → Type z}
    {r_ds k_init k_in : ℕ} (outRegs : List (Fin r_ds))
    (decode : (o : Op) → (Fin r_ds → ℕ) → Option (Result o))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → decode o r₁ = decode o r₂)
    (base : ℕ) (initRegs : Fin (resPhysRegs k_init k_in outRegs.length) → ℕ)
    (o : Op) (y : RData r_ds) :
    resDecode (resIndexedOut k_init k_in outRegs) decode o
      (exitRData base res0 res1 (resIndexedOut k_init k_in outRegs) initRegs y).regs =
      decode o y.regs := by
  let op := resIndexedOut k_init k_in outRegs
  apply hout_cov
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  have hpm : (outRegs.get i, ⟨i.val, by simp [resPhysRegs]; omega⟩) ∈ op :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hsome := List.find?_isSome (p := fun q => decide (q.1 = outRegs.get i)).mpr ⟨_, hpm, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
  rw [hq]
  have hqm := List.mem_of_find?_eq_some hq
  have hqv : q.1 = outRegs.get i :=
    find?_eq_some_decide (fun q : _ × _ => q.1 = outRegs.get i) hq
  exact (exitData_out base res0 res1 op (resIndexedOut_snd_nodup outRegs)
    initRegs y.toData hqm).trans (by rw [hqv]; rfl)

/-! ## §3. Deterministic `Resizable.StateTransitionImpl` reduction -/

private theorem det_init_exec {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀) (inRegs outRegs : List (Fin r_ds))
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
    let zP := reduceResizableSubroutineCode φ P inRegs outRegs
    ∃ y' : RData (resPhysRegs k_init inRegs.length outRegs.length),
      RDemonicExec w (base + (C.spaceBound s₀ + (r_ds + 1))) zP.initCode x₀
        (resInitOverhead P + dilation * C.initTime) (· = y') ∧
      (resRep (r_ds := r_ds) base resBase w y' ∧ C.rep s₀ (decodeRPhys base r_ds y')) ∧
      dilation * C.potential (decodeRPhys base r_ds y') ≤ dilation * C.initPotential ∧
      (∀ addr < base, y'.mem addr = x₀.mem addr) := by
  let xV := initVirtRData P base params x₀.mem
  have hxV_bdd := initVirtRData_bounded P params hx₀ hfr₀ hpar
  have hxV_par := initVirtRData_params P base params x₀.mem
  have hfit_src : Fits w (base + C.spaceBound s₀) := hfit.of_le (by omega)
  obtain ⟨y, hy_exec, hy_rep, hy_pot, hy_caller⟩ := hinit_above hxV_bdd rfl hxV_par hfit_src
  have hpre := initPrologue_exec φ P params hx₀ hfr₀ hpar (L_peak := base + (C.spaceBound s₀ +
    (r_ds + 1))) (by omega) (hfit.of_le (by omega))
  let rInit := Function.update x₀.regs (resBase (k_init := k_init) (k_in := inRegs.length)
    (k_out := outRegs.length)) base
  let zMid : RData (resPhysRegs k_init inRegs.length outRegs.length) :=
    ⟨clearCoreRegs res0 res1 rInit, embMem base 1 (r_ds + 1) 0 xV.toData, base + (r_ds + 1)⟩
  have hfit' : Fits w (base + C.spaceBound s₀ + (r_ds + 1)) := by
    simpa only [Nat.add_assoc] using hfit
  have hmid0 := compileRCode_rDemonicExecAbove φ hArity (off := 1) (slots := r_ds + 1) (door := 0)
    (by omega) hfit' hy_exec le_rfl
  rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
    (by simp [rInit] : rInit resBase = base) xV] at hmid0
  let y' : RData (resPhysRegs k_init inRegs.length outRegs.length) :=
    ⟨clearCoreRegs res0 res1 rInit, embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩
  have hmid : RDemonicExec w (base + (C.spaceBound s₀ + (r_ds + 1)))
      ((compileRCode φ 1 (r_ds + 1) P.initCode).rename (coreMap res0 res1 resBase))
      zMid (dilation * C.initTime) (· = y') := by
    rw [← Nat.add_assoc]
    refine (hmid0.rename (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase)).mono
      le_rfl ?_
    rintro _ ⟨_, ⟨y0, hy0, _, _, rfl⟩, rfl⟩
    subst hy0
    exact coreMap_rextend_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
      (by simp [rInit]) _ _ y0
  have hdec : decodeRPhys base r_ds y' = y :=
    RData.ext
      (congrArg Data.regs (decodePhys_embMem base 0 (clearCoreRegs res0 res1 rInit) y.toData))
      (congrArg Data.mem (decodePhys_embMem base 0 (clearCoreRegs res0 res1 rInit) y.toData))
      (Nat.add_sub_cancel _ _)
  obtain ⟨hylo, hyhi, _⟩ := C.frontier_le hy_rep
  have hy'_bdd : y'.Bounded w := liftInit_bounded hx₀ (C.bounded hy_rep) hylo
    (hfit.of_le (by omega))
  refine ⟨y', hpre.seq_eq hmid, ⟨⟨hy'_bdd, by simp [y', clearCoreRegs, res1_ne_resBase.symm,
    res0_ne_resBase.symm, rInit], embMem_door (by omega) (by omega) _, Nat.le_add_left _ _⟩,
    hdec ▸ hy_rep⟩, by rw [hdec]; exact Nat.mul_le_mul_left _ hy_pot, fun addr hlt => ?_⟩
  rw [show y'.mem addr = y.mem addr from embMem_eq_of_lt _ _ _ _ _ hlt, hy_caller addr hlt]; rfl

private theorem det_step_exec {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀) (inRegs outRegs : List (Fin r_ds))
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
    (hr : resRep (r_ds := r_ds) base resBase w z ∧ C.rep s (decodeRPhys base r_ds z))
    (hv : D.valid s o) (harg : resArgMatch (resIndexedIn k_init outRegs.length inRegs) C.argMatch o
      z.regs)
    (hfit : Fits w (base + (C.peakSpaceBound s o + (r_ds + 1)))) :
    let ip := resIndexedIn k_init outRegs.length inRegs
    let op := resIndexedOut k_init inRegs.length outRegs
    ∃ (y' : RData (resPhysRegs k_init inRegs.length outRegs.length)) (s' : D.State)
      (a : D.Result o) (n : ℕ),
      RDemonicExec w (base + (C.peakSpaceBound s o + (r_ds + 1)))
        (wrapRBody φ res0 res1 resBase ip op P.code) z n (· = y') ∧
      D.step s o s' a ∧ resDecode op C.decode o y'.regs = some a ∧
      (resRep (r_ds := r_ds) base resBase w y' ∧ C.rep s' (decodeRPhys base r_ds y')) ∧
      (∀ addr < base, y'.mem addr = z.mem addr) ∧
      n + dilation * C.potential (decodeRPhys base r_ds y') ≤
        (dilation * C.charge s o + callOverhead inRegs.length outRegs.length) +
          dilation * C.potential (decodeRPhys base r_ds z) := by
  let ip := resIndexedIn k_init outRegs.length inRegs
  let op := resIndexedOut k_init inRegs.length outRegs
  let x := decodeRPhys base r_ds z
  obtain ⟨hlo, _, _⟩ := C.frontier_le hr.2
  have hge : base + (r_ds + 1) ≤ z.frontier := by
    have := hr.1.2.2.2; simp only [decodeRPhys] at hlo; omega
  let xV : RData r_ds := ⟨(updateVirtRegs ip z.regs x.toData).regs, x.mem, z.frontier - (r_ds + 1)⟩
  have hpers : ∀ i, P.input i = false → xV.regs i = x.regs i := fun i hi => by
    simp only [xV, updateVirtRegs]
    have hnone : ip.find? (fun p => decide (p.2 = i)) = none :=
      List.find?_eq_none.mpr fun p hp => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        have ht := hin_only _ (List.get_mem inRegs k)
        exact fun h => by
          have h' : inRegs.get k = i := of_decide_eq_true h
          rw [h'] at ht; simp [hi] at ht
    rw [hnone]; rfl
  have hxV_bdd : xV.Bounded w := by
    refine ⟨⟨fun i => ?_, (C.bounded hr.2).1.2⟩, (C.bounded hr.2).2.1, (C.bounded hr.2).2.2⟩
    dsimp only [xV, updateVirtRegs, RData.toData_regs]
    cases hf : ip.find? (fun p => decide (p.2 = i)) with
    | none => exact (C.bounded hr.2).regs_fits i
    | some p => exact hr.1.1.regs_fits p.1
  have hxV_rep : C.rep s xV := C.rep_supported hpers rfl (fun _ _ _ => rfl) hxV_bdd hr.2
  have hpot_eq : C.potential xV = C.potential x :=
    C.potential_supported hpers rfl (fun _ _ _ => rfl) hr.2
  have hag := resIndexedIn_agree inRegs hin_nd z.regs
  have hxV_arg : C.argMatch o xV.regs := updateVirtRegs_matches ip C.argMatch o z.regs x.toData
    harg hag
  obtain ⟨y, s', a, n, hy_ex, hstep, hdec, hy_rep, hy_cal, hpot⟩ :=
    hstep_above o hxV_rep hv hxV_arg (hfit.of_le (by omega))
  have hfit' : Fits w (base + C.peakSpaceBound s o + (r_ds + 1)) := by
    simpa only [Nat.add_assoc] using hfit
  obtain ⟨hw, hylo, hyhi⟩ := wrapRBody_demonic φ hArity res0_ne_res1 res0_ne_resBase
    res1_ne_resBase ip op (resIndexedOut_ne_base outRegs) hr.1 hge hfit' hag hy_ex
  let y' := exitRData base res0 res1 op z.regs y
  refine ⟨y', s', a, dilation * n + callOverhead inRegs.length outRegs.length, by
      rw [← Nat.add_assoc]
      simpa only [y', ip, op, resIndexedIn, resIndexedOut, List.length_map, List.length_finRange]
        using hw, hstep,
    (resDecode_exit outRegs C.decode hout_cov base z.regs o y).trans hdec,
    ⟨exitRData_resRep res0_ne_resBase res1_ne_resBase (hfit.of_le (by omega)) op
      (resIndexedOut_ne_base outRegs) hr.1.1.1.1 hr.1.2.1 (C.bounded hy_rep) hylo
      (hfit'.of_le (by omega)), by rwa [decodeRPhys_exitRData]⟩,
    fun addr hlt => (embMem_eq_of_lt _ _ _ _ _ hlt).trans (by
      simpa [xV, x, decodeRPhys, decodePhys, shiftAddr_lt hlt] using hy_cal addr hlt), by
      rw [decodeRPhys_exitRData, ← hpot_eq]
      have hmul := Nat.mul_le_mul_left dilation hpot
      simp only [Nat.mul_add] at hmul
      omega⟩

/-- Reduce any deterministic `Resizable.StateTransitionImpl` certificate down to
`resPhysRegs k_init inRegs.length outRegs.length` registers (`1` persistent register `resBase`),
shifting `spaceBound` and `peakSpaceBound` by `+ (r_ds + 1)`. -/
def reduceResizableStateTransition {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w base params s₀) (inRegs outRegs : List (Fin r_ds))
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
  initTime := resInitOverhead P + dilation * C.initTime
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + callOverhead inRegs.length outRegs.length
  rep s z := resRep (r_ds := r_ds) base resBase w z ∧ C.rep s (decodeRPhys base r_ds z)
  potential z := dilation * C.potential (decodeRPhys base r_ds z)
  encode := resEncode (resIndexedIn k_init outRegs.length inRegs) C.encode
  argMatch := resArgMatch (resIndexedIn k_init outRegs.length inRegs) C.argMatch
  decode := resDecode (resIndexedOut k_init inRegs.length outRegs) C.decode
  bounded := fun ⟨⟨hb, _⟩, _⟩ => hb
  frontier_le hr := by
    obtain ⟨hlo, hhi, _⟩ := C.frontier_le hr.2
    have hge := hr.1.2.2.2
    simp only [decodeRPhys] at hlo hhi
    exact ⟨by omega, by omega, hr.1.2.1⟩
  rep_supported {s z z'} hreg hfr hmem hb' hr := by
    have hpb := (hreg resBase (by simp [reduceResizableSubroutineCode])).trans hr.1.2.1
    obtain ⟨hlo, _, _⟩ := C.frontier_le hr.2
    have hge : base + (r_ds + 1) ≤ z.frontier := by
      have := hr.1.2.2.2; simp only [decodeRPhys] at hlo; omega
    have hdoor := (hmem base le_rfl (by omega)).trans hr.1.2.2.1
    refine ⟨⟨hb', hpb, hdoor, by omega⟩,
      C.rep_supported (fun i _ => ?_) (by simp [decodeRPhys, hfr])
      (fun a ha1 ha2 => ?_) (decodeRPhys_bounded hb' (by omega)) hr.2⟩
    · exact hmem (base + 1 + i.val) (by omega) (by omega)
    · simp only [decodeRPhys, decodePhys] at ha2 ⊢
      rw [shiftAddr_ge ha1]
      exact hmem (a + (r_ds + 1)) (by omega) (by omega)
  potential_supported {s z z'} _ hfr hmem hr := by
    obtain ⟨hlo, _, _⟩ := C.frontier_le hr.2
    have hge : base + (r_ds + 1) ≤ z.frontier := by
      have := hr.1.2.2.2; simp only [decodeRPhys] at hlo; omega
    exact congrArg (dilation * ·) (C.potential_supported
      (fun i _ => hmem (base + 1 + i.val) (by omega) (by omega))
      (by simp [decodeRPhys, hfr]) (fun a ha1 ha2 => by
        simp only [decodeRPhys, decodePhys] at ha2 ⊢
        rw [shiftAddr_ge ha1]
        exact hmem (a + (r_ds + 1)) (by omega) (by omega)) hr.2)
  arguments_fit o hv q _ := by
    exact resEncode_fits inRegs C.encode o (fun v hv' => C.arguments_fit o hv v (hin_only v hv')) q
  encode_matches o regs := by
    exact resEncode_matches inRegs C.encode C.argMatch hin_cov o regs
  init_exec hx₀ hfr hpar hfit := by
    exact det_init_exec φ hArity C inRegs outRegs hinit_above hx₀ hfr hpar hfit
  step_exec o hr hv harg hfit := by
    exact det_step_exec φ hArity C inRegs outRegs hin_nd hin_only hout_cov hstep_above o hr hv harg
      hfit

/-- Zero-overhead `base = 0` specialization of `reduceResizableStateTransition` requiring no
`RDemonicExecAbove` proofs. -/
abbrev reduceResizableStateTransitionBaseZero {B : Basis} {r_ds k_init w : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : StateTransitionImpl P D w 0 params s₀) (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = C.encode o v) → C.argMatch o rv)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂) :=
  reduceResizableStateTransition φ hArity C inRegs outRegs hin_nd hin_cov hin_only hout_cov
    (fun hx₀ hfr hpar hfit => let ⟨y, he, hr, hp, hc⟩ := C.init_exec hx₀ hfr hpar hfit
      ⟨y, .of_base_zero he, hr, hp, hc⟩)
    (fun o hr hv ha hfit =>
      let ⟨y, s', a, n, he, hs, hd, hr', hc, hp⟩ := C.step_exec o hr hv ha hfit
      ⟨y, s', a, n, .of_base_zero he, hs, hd, hr', hc, hp⟩)

/-! ## §4. Randomized `Resizable.Randomized.StateTransitionImpl` reduction -/

private theorem rand_init_exec {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀) (inRegs outRegs : List (Fin r_ds))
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
    let rp := resPhysRegs k_init inRegs.length outRegs.length
    ∃ ν₀' : PMF (C.Seed × RData rp),
      ExecRCodeDist w (reduceResizableSubroutineCode φ P inRegs outRegs).initCode x₀
        (ν₀'.map Prod.snd) ((resInitOverhead P : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime)
        (base + (C.spaceBound s₀ + (r_ds + 1))) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀'.support,
        (resRep (r_ds := r_ds) base resBase w p.2 ∧ C.rep p.1 s₀ (decodeRPhys base r_ds p.2)) ∧
        dilation * C.potential p.1 (decodeRPhys base r_ds p.2) ≤ dilation * C.initPotential ∧
        (∀ addr < base, p.2.mem addr = x₀.mem addr) := by
  let rp := resPhysRegs k_init inRegs.length outRegs.length
  let xV := initVirtRData P base params x₀.mem
  have hxV_bdd := initVirtRData_bounded P params hx₀ hfr₀ hpar
  have hxV_par := initVirtRData_params P base params x₀.mem
  obtain ⟨ν₀, hnu_ex, hseed, hsupp⟩ := hinit_above hxV_bdd rfl hxV_par (hfit.of_le (by omega))
  let rInit := Function.update x₀.regs (resBase (k_init := k_init) (k_in := inRegs.length)
    (k_out := outRegs.length)) base
  let liftY (y : RData r_ds) : RData rp :=
    ⟨clearCoreRegs res0 res1 rInit, embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩
  have hpre : ExecRCodeDist w (initPrologueRCode φ P inRegs.length outRegs.length) x₀
      (PMF.pure (liftY xV)) (resInitOverhead P : ℝ≥0∞) (base + (C.spaceBound s₀ + (r_ds + 1))) :=
    ExecRCodeDist.of_demonicExec (initPrologue_exec φ P params hx₀ hfr₀ hpar
      (L_peak := base + (C.spaceBound s₀ + (r_ds + 1))) (by omega) (hfit.of_le (by omega)))
  have hfit' : Fits w (base + C.spaceBound s₀ + (r_ds + 1)) := by
    simpa only [Nat.add_assoc] using hfit
  obtain ⟨hmid0, _⟩ := compileRCode_execRCodeDistAbove φ hArity (off := 1) (slots := r_ds + 1)
    (door := 0) (by omega) hfit' hnu_ex le_rfl
  rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
    (by simp [rInit] : rInit resBase = base) xV] at hmid0
  have hmid : ExecRCodeDist w
      ((compileRCode φ 1 (r_ds + 1) P.initCode).rename (coreMap res0 res1 resBase))
      (liftY xV) ((ν₀.map fun p => (p.1, liftY p.2)).map Prod.snd)
      ((dilation : ℝ≥0∞) * C.initTime) (base + (C.spaceBound s₀ + (r_ds + 1))) := by
    rw [← Nat.add_assoc]
    refine (execRCodeDist_rename (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase)
      hmid0).congr_dist ?_ le_rfl
    simp only [PMF.map_comp, Function.comp_def]
    exact congrArg (ν₀.map ·) (funext fun p => coreMap_rextend_clear res0_ne_res1 res0_ne_resBase
      res1_ne_resBase (by simp [rInit]) _ _ p.2)
  refine ⟨ν₀.map fun p => (p.1, liftY p.2), hpre.seq_pure hmid, by
    simpa only [PMF.map_comp, Function.comp_def] using hseed, fun q hq => ?_⟩
  obtain ⟨⟨θ, y⟩, hpy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
  obtain ⟨hrep, hpot, hcal⟩ := hsupp (θ, y) hpy
  dsimp only at hrep hpot hcal
  obtain ⟨hylo, hyhi, _⟩ := C.frontier_le hrep
  have hdec : decodeRPhys base r_ds (liftY y) = y :=
    RData.ext
      (congrArg Data.regs (decodePhys_embMem base 0 (clearCoreRegs res0 res1 rInit) y.toData))
      (congrArg Data.mem (decodePhys_embMem base 0 (clearCoreRegs res0 res1 rInit) y.toData))
      (Nat.add_sub_cancel _ _)
  have hyb : (liftY y).Bounded w := liftInit_bounded hx₀ (C.bounded hrep) hylo
    (hfit.of_le (by omega))
  exact ⟨⟨⟨hyb, by simp [liftY, clearCoreRegs, res1_ne_resBase.symm, res0_ne_resBase.symm, rInit],
    embMem_door (by omega) (by omega) _, Nat.le_add_left _ _⟩, by dsimp only; rwa [hdec]⟩,
    by rw [hdec]; exact Nat.mul_le_mul_left _ hpot,
    fun addr hlt => (embMem_eq_of_lt _ _ _ _ _ hlt).trans (hcal addr hlt)⟩

private theorem rand_step_exec {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀) (inRegs outRegs : List (Fin r_ds))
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
      (resRep (r_ds := r_ds) base resBase w t.data ∧ C.rep t.seed t.state
        (decodeRPhys base r_ds t.data)) ∧
      resArgMatch (resIndexedIn k_init outRegs.length inRegs) C.argMatch o t.data.regs ∧
      Fits w (base + (C.peakSpaceBound t.state o + (r_ds + 1)))) :
    let rp := resPhysRegs k_init inRegs.length outRegs.length
    let ip := resIndexedIn k_init outRegs.length inRegs
    let op := resIndexedOut k_init inRegs.length outRegs
    ∃ (μ' : CoupledState C.Seed D.State (RData rp) → PMF (CoupledState C.Seed D.State (RData rp)))
      (T' : CoupledState C.Seed D.State (RData rp) → ℝ≥0∞),
      (∀ t ∈ ν'.support,
        ExecRCodeDist w (wrapRBody φ res0 res1 resBase ip op P.code) t.data
          ((μ' t).map CoupledState.data) (T' t)
          (base + (C.peakSpaceBound t.state o + (r_ds + 1))) ∧
        ∀ q ∈ (μ' t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧ resDecode op C.decode o q.data.regs = some a ∧
          (resRep (r_ds := r_ds) base resBase w q.data ∧ C.rep q.seed q.state
            (decodeRPhys base r_ds q.data)) ∧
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
  let op := resIndexedOut k_init inRegs.length outRegs
  let toV (t' : CoupledState C.Seed D.State (RData rp)) :
      CoupledState C.Seed D.State (RData r_ds) :=
    let x := decodeRPhys base r_ds t'.data
    ⟨t'.seed, t'.state, ⟨(updateVirtRegs ip t'.data.regs x.toData).regs, x.mem, x.frontier⟩⟩
  let ν := ν'.map toV
  have hpers : ∀ (t' : CoupledState C.Seed D.State (RData rp)) i,
      P.input i = false → (toV t').data.regs i = (decodeRPhys base r_ds t'.data).regs i := by
    intro t' i hi
    simp only [toV, updateVirtRegs]
    have hnone : ip.find? (fun p => decide (p.2 = i)) = none :=
      List.find?_eq_none.mpr fun p hp => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        have ht := hin_only _ (List.get_mem inRegs k)
        exact fun h => by
          have h' : inRegs.get k = i := of_decide_eq_true h
          rw [h'] at ht; simp [hi] at ht
    rw [hnone]; rfl
  have hpot_toV : ∀ t' ∈ ν'.support,
      C.potential t'.seed (toV t').data = C.potential t'.seed (decodeRPhys base r_ds t'.data) :=
    fun t' ht' => C.potential_supported (hpers t') rfl (fun _ _ _ => rfl) (hsupp t' ht').2.1.2
  have hν_supp : ∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧
      C.argMatch o t.data.regs ∧ Fits w (base + C.peakSpaceBound t.state o) := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨hv, ⟨hr1, hr2⟩, harg, hfit⟩ := hsupp t' ht'
    have hxb : (toV t').data.Bounded w := by
      refine ⟨⟨fun i => ?_, (C.bounded hr2).1.2⟩, (C.bounded hr2).2.1, (C.bounded hr2).2.2⟩
      dsimp only [toV, updateVirtRegs, RData.toData_regs]
      cases hf : ip.find? (fun p => decide (p.2 = i)) with
      | none => exact (C.bounded hr2).regs_fits i
      | some p => exact hr1.1.regs_fits p.1
    exact ⟨hv, C.rep_supported (hpers t') rfl (fun _ _ _ => rfl) hxb hr2,
      updateVirtRegs_matches ip C.argMatch o t'.data.regs (decodeRPhys base r_ds t'.data).toData
        harg (resIndexedIn_agree inRegs hin_nd t'.data.regs),
      by dsimp only [toV]; exact hfit.of_le (by omega)⟩
  have hν_single : C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s := fun hs => by
    obtain ⟨s, hs'⟩ := hsingle hs
    exact ⟨s, fun t ht => let ⟨t', ht', he⟩ := (PMF.mem_support_map_iff ..).mp ht; he ▸ hs' t' ht'⟩
  have hν_seed : ∀ s, (∀ t ∈ ν.support, t.state = s) →
      ∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ := fun s hs θ => by
    have hs' : ∀ t' ∈ ν'.support, t'.state = s := fun t' ht' =>
      hs (toV t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    simpa only [ν, PMF.map_comp, Function.comp_def] using hseed s hs' θ
  obtain ⟨μ, T, hstep, hseed', hsingle', hamort⟩ := hstep_above o ν hν_single hν_seed hν_supp
  let μ' (t' : CoupledState C.Seed D.State (RData rp)) :=
    (μ (toV t')).map fun q =>
      (⟨q.seed, q.state, exitRData base res0 res1 op t'.data.regs q.data⟩ :
        CoupledState C.Seed D.State (RData rp))
  let T' (t' : CoupledState C.Seed D.State (RData rp)) : ℝ≥0∞ :=
    (dilation : ℝ≥0∞) * T (toV t') + (callOverhead inRegs.length outRegs.length : ℝ≥0∞)
  have hbind_seed : (ν'.bind μ').map CoupledState.seed = (ν.bind μ).map CoupledState.seed := by
    simp only [ν, μ', PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]; rfl
  have hstate_supp : ∀ {s'}, (∀ q' ∈ (ν'.bind μ').support, q'.state = s') →
      ∀ q ∈ (ν.bind μ).support, q.state = s' := by
    intro s' hs' q hq
    obtain ⟨t, ht, htq⟩ := (PMF.mem_support_bind_iff ..).mp hq
    obtain ⟨t', ht', rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact hs' ⟨q.seed, q.state, exitRData base res0 res1 op t'.data.regs q.data⟩
      ((PMF.mem_support_bind_iff ..).mpr ⟨t', ht', (PMF.mem_support_map_iff ..).mpr ⟨q, htq, rfl⟩⟩)
  refine ⟨μ', T', fun t' ht' => ?_, fun s' hs' θ' => hbind_seed ▸ hseed' s' (hstate_supp hs') θ',
    fun hs => let ⟨s', hs'⟩ := hsingle' hs; ⟨s', fun q' hq' => by
      obtain ⟨t', ht', htq⟩ := (PMF.mem_support_bind_iff ..).mp hq'
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp htq
      exact hs' q ((PMF.mem_support_bind_iff ..).mpr ⟨toV t',
        (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩, hq⟩)⟩, ?_⟩
  · obtain ⟨_, ⟨hr1, hr2⟩, _, hfit⟩ := hsupp t' ht'
    obtain ⟨hlo, _, _⟩ := C.frontier_le hr2
    have hge : base + (r_ds + 1) ≤ t'.data.frontier := by
      have := hr1.2.2.2; simp only [decodeRPhys] at hlo; omega
    obtain ⟨hex, hqsupp⟩ := hstep (toV t') ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have hfit' : Fits w (base + C.peakSpaceBound t'.state o + (r_ds + 1)) := by
      simpa only [Nat.add_assoc] using hfit
    obtain ⟨hw, hfr_supp⟩ := wrapRBody_dist φ hArity res0_ne_res1 res0_ne_resBase res1_ne_resBase
      ip op (resIndexedOut_ne_base outRegs) hr1 hge hfit'
      (resIndexedIn_agree inRegs hin_nd t'.data.regs) hex
    refine ⟨?_, fun q' hq' => ?_⟩
    · rw [← Nat.add_assoc]
      simpa only [μ', T', ip, op, resIndexedIn, resIndexedOut, List.length_map,
        List.length_finRange, PMF.map_comp, Function.comp_def] using hw
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq'
      obtain ⟨a, hst, hdec, hqrep, hqcal⟩ := hqsupp q hq
      obtain ⟨hylo, hyhi⟩ := hfr_supp q.data ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
      exact ⟨a, hst,
        (resDecode_exit outRegs C.decode hout_cov base t'.data.regs o q.data).trans hdec,
        ⟨exitRData_resRep res0_ne_resBase res1_ne_resBase (hfit.of_le (by omega)) op
          (resIndexedOut_ne_base outRegs) hr1.1.1.1 hr1.2.1 (C.bounded hqrep) hylo
          (hfit'.of_le (by omega)), by rwa [decodeRPhys_exitRData]⟩,
        fun addr hlt => (embMem_eq_of_lt _ _ _ _ _ hlt).trans (by
          simpa [toV, decodeRPhys, decodePhys, shiftAddr_lt hlt] using hqcal addr hlt)⟩
  · let ov : ℝ≥0∞ := (callOverhead inRegs.length outRegs.length : ℝ≥0∞)
    have h1 : (∑' t', ν' t' * (T' t' + ∑' q', μ' t' q' * ((dilation * C.potential q'.seed
        (decodeRPhys base r_ds q'.data) : ℕ) : ℝ≥0∞))) =
        ov + (dilation : ℝ≥0∞) * ∑' t, ν t * (T t + ∑' q, μ t q *
          (C.potential q.seed q.data : ℝ≥0∞)) := by
      dsimp only [ν]
      rw [Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
      have hterm : ∀ t', ν' t' * (T' t' + ∑' q', μ' t' q' * ((dilation * C.potential q'.seed
          (decodeRPhys base r_ds q'.data) : ℕ) : ℝ≥0∞)) =
          ν' t' * ov + (dilation : ℝ≥0∞) * (ν' t' * (T (toV t') + ∑' q, μ (toV t') q *
            (C.potential q.seed q.data : ℝ≥0∞))) := fun t' => by
        dsimp only [μ', T']
        rw [Cslib.Probability.PMF.tsum_map_mul]
        simp_rw [decodeRPhys_exitRData, Nat.cast_mul]
        have hpull : (∑' q, μ (toV t') q * ((dilation : ℝ≥0∞) *
            (C.potential q.seed q.data : ℝ≥0∞))) =
            (dilation : ℝ≥0∞) * ∑' q, μ (toV t') q * (C.potential q.seed q.data : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun q => by ring
        rw [hpull]; ring
      simp_rw [hterm, tsum_add, ENNReal.tsum_mul_right, ν'.tsum_coe, one_mul]
      rfl
    have h2 : ov + (dilation : ℝ≥0∞) * ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) +
        (C.potential t.seed t.data : ℝ≥0∞)) =
        ∑' t', ν' t' * (((dilation * C.charge t'.state o + callOverhead inRegs.length outRegs.length
          : ℕ) : ℝ≥0∞) + ((dilation * C.potential t'.seed (decodeRPhys base r_ds t'.data) : ℕ) :
            ℝ≥0∞)) := by
      dsimp only [ν]
      rw [Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left,
        ← one_mul ov, ← ν'.tsum_coe, ← ENNReal.tsum_mul_right, ← tsum_add]
      refine tsum_congr fun t' => ?_
      by_cases ht' : ν' t' = 0
      · simp [ht']
      · rw [hpot_toV t' ((PMF.mem_support_iff ..).mpr ht')]
        simp only [Nat.cast_add, Nat.cast_mul, ov]; ring
    rw [h1, ← h2]
    exact add_le_add le_rfl (mul_le_mul_right hamort _)

/-- Reduce any randomized `Resizable.Randomized.StateTransitionImpl` certificate down to
`resPhysRegs k_init inRegs.length outRegs.length` registers (`1` persistent register `resBase`),
preserving `Seed`, `seedLaw`, `seedSlack`, and `singleState` verbatim and shifting `spaceBound` and
`peakSpaceBound` by `+ (r_ds + 1)`. -/
noncomputable def reduceResizableRandStateTransition {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w base params s₀) (inRegs outRegs : List (Fin r_ds))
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
  initTime := (resInitOverhead P : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime
  initPotential := dilation * C.initPotential
  charge s o := dilation * C.charge s o + callOverhead inRegs.length outRegs.length
  rep θ s z := resRep (r_ds := r_ds) base resBase w z ∧ C.rep θ s (decodeRPhys base r_ds z)
  potential θ z := dilation * C.potential θ (decodeRPhys base r_ds z)
  encode := resEncode (resIndexedIn k_init outRegs.length inRegs) C.encode
  argMatch := resArgMatch (resIndexedIn k_init outRegs.length inRegs) C.argMatch
  decode := resDecode (resIndexedOut k_init inRegs.length outRegs) C.decode
  singleState := C.singleState
  bounded := fun ⟨⟨hb, _⟩, _⟩ => hb
  frontier_le hr := by
    obtain ⟨hlo, hhi, _⟩ := C.frontier_le hr.2
    have hge := hr.1.2.2.2
    simp only [decodeRPhys] at hlo hhi
    exact ⟨by omega, by omega, hr.1.2.1⟩
  rep_supported {θ s z z'} hreg hfr hmem hb' hr := by
    have hpb := (hreg resBase (by simp [reduceResizableSubroutineCode])).trans hr.1.2.1
    obtain ⟨hlo, _, _⟩ := C.frontier_le hr.2
    have hge : base + (r_ds + 1) ≤ z.frontier := by
      have := hr.1.2.2.2; simp only [decodeRPhys] at hlo; omega
    refine ⟨⟨hb', hpb, (hmem base le_rfl (by omega)).trans hr.1.2.2.1, by omega⟩,
      C.rep_supported (x := decodeRPhys base r_ds z) (x' := decodeRPhys base r_ds z')
        (fun i _ => hmem (base + 1 + i.val) (by omega) (by omega))
        (by simp [decodeRPhys, hfr]) (fun a ha1 ha2 => by
          simp only [decodeRPhys, decodePhys] at ha2 ⊢
          rw [shiftAddr_ge ha1]; exact hmem (a + (r_ds + 1)) (by omega) (by omega))
        (decodeRPhys_bounded hb' (by omega)) hr.2⟩
  potential_supported {θ s z z'} _ hfr hmem hr := by
    obtain ⟨hlo, _, _⟩ := C.frontier_le hr.2
    have hge : base + (r_ds + 1) ≤ z.frontier := by
      have := hr.1.2.2.2; simp only [decodeRPhys] at hlo; omega
    exact congrArg (dilation * ·) (C.potential_supported (x := decodeRPhys base r_ds z)
      (x' := decodeRPhys base r_ds z')
      (fun i _ => hmem (base + 1 + i.val) (by omega) (by omega))
      (by simp [decodeRPhys, hfr]) (fun a ha1 ha2 => by
        simp only [decodeRPhys, decodePhys] at ha2 ⊢
        rw [shiftAddr_ge ha1]; exact hmem (a + (r_ds + 1)) (by omega) (by omega)) hr.2)
  arguments_fit o hv q _ := by
    exact resEncode_fits inRegs C.encode o (fun v hv' => C.arguments_fit o hv v (hin_only v hv')) q
  encode_matches o regs := by
    exact resEncode_matches inRegs C.encode C.argMatch hin_cov o regs
  init_exec hx₀ hfr hpar hfit := by
    exact rand_init_exec φ hArity C inRegs outRegs hinit_above hx₀ hfr hpar hfit
  step_exec o ν hsingle hseed hsupp := by
    exact rand_step_exec φ hArity C inRegs outRegs hin_nd hin_only hout_cov hstep_above o ν
      hsingle hseed hsupp

/-- Zero-overhead `base = 0` specialization of `reduceResizableRandStateTransition` requiring no
`ExecRCodeDistAbove` proofs. -/
noncomputable abbrev reduceResizableRandStateTransitionBaseZero {B : Basis} {r_ds k_init w : ℕ}
    {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.StateTransitionImpl P D w 0 params s₀) (inRegs outRegs : List (Fin r_ds))
    (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ o (rv : Fin r_ds → ℕ), (∀ v ∈ inRegs, rv v = C.encode o v) → C.argMatch o rv)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂) :=
  reduceResizableRandStateTransition φ hArity C inRegs outRegs hin_nd hin_cov hin_only hout_cov
    (fun hx₀ hfr hpar hfit => let ⟨ν₀, he, hs, hsp⟩ := C.init_exec hx₀ hfr hpar hfit
      ⟨ν₀, .of_base_zero he, hs, hsp⟩)
    (fun o ν hsi hse hsp => let ⟨μ, T, hst, hse', hsi', ham⟩ := C.step_exec o ν hsi hse hsp
      ⟨μ, T, fun t ht => let ⟨he, hq⟩ := hst t ht; ⟨.of_base_zero he, hq⟩, hse', hsi', ham⟩)

/-! ## §5. Oblivious-sequence `Resizable.Randomized.ObliviousSequenceImpl` reduction -/

/-- Multi-operation execution mirroring `Resizable.Randomized.ExecSteps` with
`ExecRCodeDistAbove w base` in place of `ExecRCodeDist`. -/
inductive ExecStepsAbove {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base : ℕ)
    (spaceBound : List S.Op → ℕ)
    (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → List S.Op → PMF (SeqOutcome Latent S.Result (RData r_ds)) →
      PMF (SeqOutcome Latent S.Result (RData r_ds)) → ℝ≥0∞ → Prop where
  | nil (prefOps : List S.Op) (ν : PMF (SeqOutcome Latent S.Result (RData r_ds))) :
      ExecStepsAbove P S Latent w base spaceBound peakSpaceBound encode decode prefOps [] ν ν 0
  | cons {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
      {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
      {μ_step : SeqOutcome Latent S.Result (RData r_ds) →
        PMF (StepOutcome Latent (S.Result o) (RData r_ds))}
      {T_step : SeqOutcome Latent S.Result (RData r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        t.data.Bounded w ∧
        (∀ i, P.input i = true → Fits w (encode o i)) ∧
        (P.prepare encode o t.data).Bounded w ∧
        ExecRCodeDistAbove w base P.code (P.prepare encode o t.data)
          ((μ_step t).map StepOutcome.data) (T_step t) (base + peakSpaceBound prefOps o) ∧
        ∀ q ∈ (μ_step t).support,
          q.data.Bounded w ∧
          (base ≤ q.data.frontier ∧
            q.data.frontier ≤ base + spaceBound (prefOps ++ [o]) ∧
            q.data.regs P.baseReg = base) ∧
          decode o q.data.regs = some q.result ∧
          (∀ addr < base, q.data.mem addr = t.data.mem addr)) →
      ExecStepsAbove P S Latent w base spaceBound peakSpaceBound encode decode (prefOps ++ [o]) ops
        (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest →
      ExecStepsAbove P S Latent w base spaceBound peakSpaceBound encode decode prefOps (o :: ops)
        ν ν_final ((∑' t, ν t * T_step t) + T_rest)

/-- Every `Resizable.Randomized.ExecSteps` automatically satisfies `ExecStepsAbove` at `base = 0`.
-/
theorem ExecStepsAbove.of_base_zero {B : Basis} {r_ds k_init w : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {prefOps remOps : List S.Op} {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))}
    {T : ℝ≥0∞}
    (h : Randomized.ExecSteps P S Latent w 0 spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T) :
    ExecStepsAbove P S Latent w 0 spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T := by
  induction h with
  | nil p ν => exact .nil p ν
  | cons hs _ ih =>
    exact .cons (fun t ht => let ⟨a, b, c, d, e⟩ := hs t ht; ⟨a, b, c, .of_base_zero d, e⟩) ih

private theorem peakFits_down {Op : Type u} {w base extra : ℕ} {peak : List Op → Op → ℕ}
    {pref ops : List Op} (h : ObliviousPeakFits w base (fun p o => peak p o + extra) pref ops) :
    ObliviousPeakFits w base peak pref ops := by
  induction ops generalizing pref with
  | nil => trivial
  | cons o rest ih => exact ⟨h.1.of_le (by dsimp only; omega), ih h.2⟩

private theorem obliv_prepare_eq {B : Basis} {r_ds k_init : ℕ} {Op : Type v}
    (P : SubroutineCode B r_ds k_init) (inRegs : List (Fin r_ds)) (outRegs_len : ℕ)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (encode : Op → Fin r_ds → ℕ) (base : ℕ) (o : Op)
    (z : RData (resPhysRegs k_init inRegs.length outRegs_len)) :
    let ip := resIndexedIn k_init outRegs_len inRegs
    let prep := RData.mk (fun q => if decide (q ≠ resBase) then resEncode ip encode o q
      else z.regs q) z.mem z.frontier
    (⟨(updateVirtRegs ip prep.regs (decodePhys base r_ds prep.toData)).regs,
      (decodePhys base r_ds prep.toData).mem, prep.frontier - (r_ds + 1)⟩ : RData r_ds) =
      P.prepare encode o (decodeRPhys base r_ds z) := by
  let ip := resIndexedIn k_init outRegs_len inRegs
  refine RData.ext (funext fun i => ?_) rfl rfl
  simp only [SubroutineCode.prepare, updateVirtRegs, decodeRPhys, decodePhys]
  by_cases hi : P.input i = true
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (hin_cov i hi)
    let p : Fin (resPhysRegs k_init inRegs.length outRegs_len) × Fin r_ds :=
      (⟨k.val, by simp [resPhysRegs]; omega⟩, inRegs.get k)
    have hpm : p ∈ ip := List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hsome := List.find?_isSome (p := fun q => decide (q.2 = inRegs.get k)).mpr
      ⟨p, hpm, by dsimp only [p]; simp⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
    have hqeq : inRegs.get j = inRegs.get k :=
      find?_eq_some_decide (fun q : _ × _ => q.2 = inRegs.get k) hq
    have hne : (⟨j.val, by simp [resPhysRegs]; omega⟩ :
        Fin (resPhysRegs k_init inRegs.length outRegs_len)) ≠ resBase := by
      simp only [resBase, ne_eq, Fin.ext_iff, resPhysRegs]; omega
    dsimp only [SubroutineCode.prepareRegs]
    rw [hq, hi]; dsimp only; rw [decide_eq_true hne]
    dsimp only [↓reduceIte, resEncode]
    let pj : Fin (resPhysRegs k_init inRegs.length outRegs_len) :=
      ⟨j.val, by simp [resPhysRegs]; omega⟩
    have hsome2 := List.find?_isSome (xs := ip) (p := fun q => decide (q.1 = pj)).mpr
      ⟨(pj, inRegs.get j), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, by simp⟩
    obtain ⟨q₂, hq₂⟩ := Option.isSome_iff_exists.mp hsome2
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq₂)
    have hjj : j₂ = j := Fin.ext (by
      simpa [pj] using congrArg Fin.val (find?_eq_some_decide (fun q : _ × _ => q.1 = pj) hq₂))
    subst hjj; rw [show resIndexedIn k_init outRegs_len inRegs = ip from rfl, hq₂, hqeq]; rfl
  · have hnone : ip.find? (fun p => decide (p.2 = i)) = none :=
      List.find?_eq_none.mpr fun p hp h => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        have ht := hin_only _ (List.get_mem inRegs k)
        exact hi ((of_decide_eq_true h) ▸ ht)
    rw [show resIndexedIn k_init outRegs_len inRegs = ip from rfl, hnone]
    simp only [SubroutineCode.prepareRegs, Bool.eq_false_iff.mpr hi]; rfl

private theorem lift_rexecSteps {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encode : S.Op → Fin r_ds → ℕ} {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → decode o r₁ = decode o r₂)
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (RData r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecStepsAbove P S Latent w base spaceBound peakSpaceBound encode decode prefOps remOps
      ν ν_final T_ops) :
    ∀ (ν' : PMF (SeqOutcome Latent S.Result
      (RData (resPhysRegs k_init inRegs.length outRegs.length)))),
      (ν'.map fun t' => (⟨t'.latent, decodeRPhys base r_ds t'.data, t'.transcript⟩ :
        SeqOutcome Latent S.Result (RData r_ds))) = ν →
      (∀ t' ∈ ν'.support, resRep (r_ds := r_ds) base resBase w t'.data ∧
        base + (r_ds + 1) ≤ t'.data.frontier) →
      ObliviousPeakFits w base (fun p o => peakSpaceBound p o + (r_ds + 1)) prefOps remOps →
      ∃ ν'_final : PMF (SeqOutcome Latent S.Result
          (RData (resPhysRegs k_init inRegs.length outRegs.length))),
        Randomized.ExecSteps (reduceResizableSubroutineCode φ P inRegs outRegs) S Latent w
          base (fun p => spaceBound p + (r_ds + 1)) (fun p o => peakSpaceBound p o + (r_ds + 1))
          (resEncode (resIndexedIn k_init outRegs.length inRegs) encode)
          (resDecode (resIndexedOut k_init inRegs.length outRegs) decode)
          prefOps remOps ν' ν'_final
          ((dilation : ℝ≥0∞) * T_ops +
            ((remOps.length * callOverhead inRegs.length outRegs.length : ℕ) : ℝ≥0∞)) ∧
        ν'_final.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript := by
  let rp := resPhysRegs k_init inRegs.length outRegs.length
  let ip := resIndexedIn k_init outRegs.length inRegs
  let op := resIndexedOut k_init inRegs.length outRegs
  let decSeq (t' : SeqOutcome Latent S.Result (RData rp)) :
      SeqOutcome Latent S.Result (RData r_ds) :=
    ⟨t'.latent, decodeRPhys base r_ds t'.data, t'.transcript⟩
  induction h with
  | nil p ν =>
    intro ν' hmap _ _
    refine ⟨ν', by simpa using Randomized.ExecSteps.nil p ν', ?_⟩
    rw [← hmap, PMF.map_comp]; rfl
  | @cons p o rest ν ν_final μ_step T_step T_rest hstep _ ih =>
    intro ν' hmap hrep hpeak
    obtain ⟨hfit_o, hpeak_rest⟩ := hpeak
    let P' := reduceResizableSubroutineCode φ P inRegs outRegs
    let μ' (t' : SeqOutcome Latent S.Result (RData rp)) :=
      (μ_step (decSeq t')).map fun q =>
        (⟨q.latent, exitRData base res0 res1 op (P'.prepare (resEncode ip encode) o t'.data).regs
          q.data, q.result⟩ : StepOutcome Latent (S.Result o) (RData rp))
    let T' (t' : SeqOutcome Latent S.Result (RData rp)) : ℝ≥0∞ :=
      (dilation : ℝ≥0∞) * T_step (decSeq t') + (callOverhead inRegs.length outRegs.length : ℝ≥0∞)
    let ν'_next := ν'.bind fun t' => (μ' t').map (t'.appendStep o)
    have hmap_next : ν'_next.map decSeq = ν.bind fun t => (μ_step t).map (t.appendStep o) := by
      rw [← hmap]
      simp only [ν'_next, μ', PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      exact pmf_bind_congr_s _ _ _ fun t' _ => congrArg ((μ_step (decSeq t')).map ·)
        (funext fun q => by simp [decSeq, SeqOutcome.appendStep, decodeRPhys_exitRData])
    have hfit' : Fits w (base + peakSpaceBound p o + (r_ds + 1)) := by
      simpa only [Nat.add_assoc] using hfit_o
    have hcons : ∀ t' ∈ ν'.support,
        t'.data.Bounded w ∧
        (∀ i, P'.input i = true → Fits w (resEncode ip encode o i)) ∧
        (P'.prepare (resEncode ip encode) o t'.data).Bounded w ∧
        ExecRCodeDist w P'.code (P'.prepare (resEncode ip encode) o t'.data)
          ((μ' t').map StepOutcome.data) (T' t') (base + (peakSpaceBound p o + (r_ds + 1))) ∧
        ∀ q' ∈ (μ' t').support,
          q'.data.Bounded w ∧
          (base ≤ q'.data.frontier ∧
            q'.data.frontier ≤ base + (spaceBound (p ++ [o]) + (r_ds + 1)) ∧
            q'.data.regs P'.baseReg = base) ∧
          resDecode op decode o q'.data.regs = some q'.result ∧
          (∀ addr < base, q'.data.mem addr = t'.data.mem addr) := by
      intro t' ht'
      obtain ⟨hr1, hge⟩ := hrep t' ht'
      have ht : decSeq t' ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩
      obtain ⟨_, hfit_enc, _, hex, hqsupp⟩ := hstep (decSeq t') ht
      have harg_fits : ∀ i, P'.input i = true → Fits w (resEncode ip encode o i) := fun i _ =>
        resEncode_fits inRegs encode o (fun v hv => hfit_enc v (hin_only v hv)) i
      have hprep_rep : resRep (r_ds := r_ds) base resBase w
          (P'.prepare (resEncode ip encode) o t'.data) := by
        refine ⟨⟨⟨fun q => ?_, hr1.1.1.2⟩, hr1.1.2.1, hr1.1.2.2⟩, by
          simp [P', SubroutineCode.prepare, SubroutineCode.prepareRegs,
            reduceResizableSubroutineCode, hr1.2.1], hr1.2.2.1, hr1.2.2.2⟩
        dsimp only [P', SubroutineCode.prepare, SubroutineCode.prepareRegs,
          reduceResizableSubroutineCode, RData.toData]
        split_ifs with hq
        · exact harg_fits q (by simpa [P', reduceResizableSubroutineCode] using hq)
        · exact hr1.1.regs_fits q
      have hpeq := obliv_prepare_eq P inRegs (outRegs_len := outRegs.length) hin_cov hin_only
        encode base o t'.data
      rw [← hpeq] at hex
      obtain ⟨hw, _⟩ := wrapRBody_dist φ hArity res0_ne_res1 res0_ne_resBase res1_ne_resBase
        ip op (resIndexedOut_ne_base outRegs) hprep_rep hge hfit'
        (resIndexedIn_agree inRegs hin_nd _) hex
      refine ⟨hr1.1, harg_fits, hprep_rep.1, ?_, fun q' hq' => ?_⟩
      · rw [← Nat.add_assoc]
        simpa only [μ', T', P', reduceResizableSubroutineCode, ip, op, resIndexedIn, resIndexedOut,
          List.length_map, List.length_finRange, PMF.map_comp, Function.comp_def] using hw
      · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq'
        obtain ⟨hqb, ⟨hqlo, hqhi, _⟩, hqdec, hqcal⟩ := hqsupp q hq
        have hqrep := exitRData_resRep res0_ne_resBase res1_ne_resBase (hfit'.of_le (by omega))
          op (resIndexedOut_ne_base outRegs) hprep_rep.1.1.1 hprep_rep.2.1 hqb hqlo
          (hfit'.of_le (by
            have := (hex.toExecRCodeDist).post_frontier_le q.data
              ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
            omega))
        exact ⟨hqrep.1, ⟨by dsimp only [exitRData]; omega, by dsimp only [exitRData]; omega,
          hqrep.2.1⟩,
          (resDecode_exit outRegs decode hout_cov base _ o q.data).trans hqdec,
          fun addr hlt => (embMem_eq_of_lt _ _ _ _ _ hlt).trans (by
            simpa [decSeq, decodeRPhys, decodePhys, shiftAddr_lt hlt] using hqcal addr hlt)⟩
    have hrep_next : ∀ u ∈ ν'_next.support,
        resRep (r_ds := r_ds) base resBase w u.data ∧ base + (r_ds + 1) ≤ u.data.frontier := by
      intro u hu
      obtain ⟨t', ht', htu⟩ := (PMF.mem_support_bind_iff ..).mp hu
      obtain ⟨q', hq', rfl⟩ := (PMF.mem_support_map_iff ..).mp htu
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq'
      have ⟨_, _, hpb, _, hqs⟩ := hcons t' ht'
      obtain ⟨hqb, ⟨_, _, hqbase⟩, _, _⟩ := hqs _ ((PMF.mem_support_map_iff ..).mpr ⟨q, hq, rfl⟩)
      have ht : decSeq t' ∈ ν.support := hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩
      have hqlo := ((hstep (decSeq t') ht).2.2.2.2 q hq).2.1.1
      exact ⟨⟨hqb, hqbase,
          exitData_door base res0 res1 op (P'.prepare (resEncode ip encode) o t'.data).regs
            q.data.toData, Nat.le_add_left _ _⟩,
        by simp [SeqOutcome.appendStep, exitRData]; omega⟩
    obtain ⟨ν'_final, hrest, htr⟩ := ih ν'_next hmap_next hrep_next hpeak_rest
    have htime : (∑' t', ν' t' * T' t') +
        ((dilation : ℝ≥0∞) * T_rest +
          ((rest.length * callOverhead inRegs.length outRegs.length : ℕ) : ℝ≥0∞)) =
        (dilation : ℝ≥0∞) * ((∑' t, ν t * T_step t) + T_rest) +
          (((o :: rest).length * callOverhead inRegs.length outRegs.length : ℕ) : ℝ≥0∞) := by
      rw [← hmap, Cslib.Probability.PMF.tsum_map_mul]
      have hterm : ∀ t', ν' t' * T' t' =
          (dilation : ℝ≥0∞) * (ν' t' * T_step (decSeq t')) +
            ν' t' * (callOverhead inRegs.length outRegs.length : ℝ≥0∞) := fun t' => by
        dsimp only [T']; ring
      simp_rw [hterm, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ν'.tsum_coe,
        one_mul, List.length_cons, Nat.succ_mul, Nat.cast_add]
      ring
    exact ⟨ν'_final, htime ▸ Randomized.ExecSteps.cons hcons hrest, htr⟩

/-- Reduce any randomized `Resizable.Randomized.ObliviousSequenceImpl` certificate down to
`resPhysRegs k_init inRegs.length outRegs.length` registers (`1` persistent register `resBase`),
preserving `Latent` and `S.Contract` verbatim and shifting resting and peak bounds by
`+ (r_ds + 1)`. -/
noncomputable def reduceResizableObliviousSequence {B : Basis} {r_ds k_init w base : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w base params)
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂)
    (hinit_above : ∀ {x₀ : RData r_ds},
      x₀.Bounded w → x₀.frontier = base → (∀ j, x₀.regs (P.initParams j) = params j) →
      Fits w (base + C.spaceBound []) →
      ∃ ν₀ : PMF (LatentState C.Latent (RData r_ds)),
        ExecRCodeDistAbove w base P.initCode x₀ (ν₀.map LatentState.data) C.initTime
          (base + C.spaceBound []) ∧
        C.initInv ν₀ ∧ ∀ t ∈ ν₀.support, ∀ addr < base, t.data.mem addr = x₀.mem addr)
    (hsteps_above : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (RData r_ds))),
      S.ValidOpSeq ops → ObliviousPeakFits w base C.peakSpaceBound [] ops → C.initInv ν₀ →
      ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (RData r_ds))) (T_ops : ℝ≥0∞),
        ExecStepsAbove P S C.Latent w base C.spaceBound C.peakSpaceBound C.encode C.decode [] ops
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
        S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
        T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞)) :
    Randomized.ObliviousSequenceImpl.{u, v, z}
      (reduceResizableSubroutineCode φ P inRegs outRegs) S w base params where
  Latent := C.Latent
  spaceBound p := C.spaceBound p + (r_ds + 1)
  peakSpaceBound p o := C.peakSpaceBound p o + (r_ds + 1)
  initTime := (resInitOverhead P : ℝ≥0∞) + (dilation : ℝ≥0∞) * C.initTime
  initPotential := dilation * C.initPotential
  charge o := dilation * C.charge o + callOverhead inRegs.length outRegs.length
  initInv ν₀' :=
    (∀ t' ∈ ν₀'.support, resRep (r_ds := r_ds) base resBase w t'.data) ∧
      C.initInv (ν₀'.map fun t' => ⟨t'.latent, decodeRPhys base r_ds t'.data⟩)
  encode := resEncode (resIndexedIn k_init outRegs.length inRegs) C.encode
  decode := resDecode (resIndexedOut k_init inRegs.length outRegs) C.decode
  bounded hinv t' ht' := (hinv.1 t' ht').1
  frontier_le hinv t' ht' := by
    obtain ⟨hlo, hhi, _⟩ := C.frontier_le hinv.2 ⟨t'.latent, decodeRPhys base r_ds t'.data⟩
      ((PMF.mem_support_map_iff ..).mpr ⟨t', ht', rfl⟩)
    have hge := (hinv.1 t' ht').2.2.2
    simp only [decodeRPhys] at hlo hhi
    exact ⟨by omega, by omega, (hinv.1 t' ht').2.1⟩
  init_exec {x₀} hx₀ hfr₀ hpar hfit := by
    let rp := resPhysRegs k_init inRegs.length outRegs.length
    let xV := initVirtRData P base params x₀.mem
    have hxV_bdd := initVirtRData_bounded P params hx₀ hfr₀ hpar
    have hxV_par := initVirtRData_params P base params x₀.mem
    obtain ⟨ν₀, hnu_ex, hinv, hcal⟩ := hinit_above hxV_bdd rfl hxV_par (hfit.of_le (by omega))
    let rInit := Function.update x₀.regs (resBase (k_init := k_init) (k_in := inRegs.length)
      (k_out := outRegs.length)) base
    let liftY (y : RData r_ds) : RData rp :=
      ⟨clearCoreRegs res0 res1 rInit, embMem base 1 (r_ds + 1) 0 y.toData, y.frontier + (r_ds + 1)⟩
    have hpre := ExecRCodeDist.of_demonicExec (initPrologue_exec φ P params hx₀ hfr₀ hpar
      (L_peak := base + (C.spaceBound [] + (r_ds + 1))) (by omega) (hfit.of_le (by omega)))
    have hfit' : Fits w (base + C.spaceBound [] + (r_ds + 1)) := by
      simpa only [Nat.add_assoc] using hfit
    obtain ⟨hmid0, _⟩ := compileRCode_execRCodeDistAbove φ hArity (off := 1) (slots := r_ds + 1)
      (door := 0) (by omega) hfit' hnu_ex le_rfl
    rw [← coreMap_rcomap_clear res0_ne_res1 res0_ne_resBase res1_ne_resBase
      (by simp [rInit] : rInit resBase = base) xV] at hmid0
    let ν₀' := ν₀.map fun t => (⟨t.latent, liftY t.data⟩ : LatentState C.Latent (RData rp))
    have hmid : ExecRCodeDist w
        ((compileRCode φ 1 (r_ds + 1) P.initCode).rename (coreMap res0 res1 resBase))
        (liftY xV) (ν₀'.map LatentState.data)
        ((dilation : ℝ≥0∞) * C.initTime) (base + (C.spaceBound [] + (r_ds + 1))) := by
      rw [← Nat.add_assoc]
      refine (execRCodeDist_rename (coreMap_injective res0_ne_res1 res0_ne_resBase res1_ne_resBase)
        hmid0).congr_dist ?_ le_rfl
      simp only [ν₀', PMF.map_comp, Function.comp_def]
      exact congrArg (ν₀.map ·) (funext fun t => coreMap_rextend_clear res0_ne_res1 res0_ne_resBase
        res1_ne_resBase (by simp [rInit]) _ _ t.data)
    have hdec : ∀ y : RData r_ds, decodeRPhys base r_ds (liftY y) = y := fun y =>
      RData.ext (congrArg Data.regs (decodePhys_embMem base 0 (clearCoreRegs res0 res1 rInit)
        y.toData)) (congrArg Data.mem (decodePhys_embMem base 0 (clearCoreRegs res0 res1 rInit)
          y.toData)) (Nat.add_sub_cancel _ _)
    refine ⟨ν₀', hpre.seq_pure hmid, ⟨fun t' ht' => ?_, ?_⟩, fun t' ht' addr hlt => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht'
      obtain ⟨hlo, hhi, _⟩ := C.frontier_le hinv t ht
      exact ⟨liftInit_bounded hx₀ (C.bounded hinv t ht) hlo (hfit.of_le (by omega)),
        by simp [liftY, clearCoreRegs, res1_ne_resBase.symm, res0_ne_resBase.symm, rInit],
        embMem_door (by omega) (by omega) _, Nat.le_add_left _ _⟩
    · simpa only [ν₀', PMF.map_comp, Function.comp_def, hdec,
        show (fun t : LatentState C.Latent (RData r_ds) => t) = id from rfl, PMF.map_id] using hinv
    · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht'
      exact (embMem_eq_of_lt _ _ _ _ _ hlt).trans (hcal t ht addr hlt)
  steps_exec ops ν₀' hv hpeak hinv := by
    let ν₀ := ν₀'.map fun t' => (⟨t'.latent, decodeRPhys base r_ds t'.data⟩ :
      LatentState C.Latent (RData r_ds))
    obtain ⟨ν_final, T_ops, hex, hcon, hT⟩ := hsteps_above ops ν₀ hv (peakFits_down hpeak) hinv.2
    obtain ⟨ν'_final, hex', htr⟩ := lift_rexecSteps φ hArity inRegs outRegs hin_nd hin_cov hin_only
      hout_cov hex (ν₀'.map SeqOutcome.ofLatentState)
      (by simp [ν₀, PMF.map_comp, Function.comp_def, SeqOutcome.ofLatentState])
      (fun t' ht' => by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht'
        have hr1 := hinv.1 u hu
        have hlo := (C.frontier_le hinv.2 _ ((PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩)).1
        exact ⟨hr1, by
          have h1 := hr1.2.2.2
          dsimp only [SeqOutcome.ofLatentState, decodeRPhys] at hlo ⊢
          omega⟩)
      hpeak
    refine ⟨ν'_final, _, hex', htr ▸ hcon, ?_⟩
    have hsum : (ops.map fun o => dilation * C.charge o +
        callOverhead inRegs.length outRegs.length).sum =
        dilation * (ops.map C.charge).sum +
          ops.length * callOverhead inRegs.length outRegs.length := by
      induction ops with
      | nil => simp
      | cons o rest ih => simp [List.map_cons, List.sum_cons, Nat.mul_add, Nat.succ_mul]; omega
    rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← add_assoc]
    exact add_le_add ((mul_le_mul_right hT _).trans_eq (by rw [mul_add, Nat.cast_mul])) le_rfl

/-- Zero-overhead `base = 0` specialization of `reduceResizableObliviousSequence` requiring no
`ExecRCodeDistAbove` / `ExecStepsAbove` proofs. -/
noncomputable abbrev reduceResizableObliviousSequenceBaseZero {B : Basis} {r_ds k_init w : ℕ}
    {P : SubroutineCode B r_ds k_init} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {params : Fin k_init → ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w 0 params)
    (inRegs outRegs : List (Fin r_ds)) (hin_nd : inRegs.Nodup)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ v ∈ inRegs, P.input v = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ),
      (∀ v ∈ outRegs, r₁ v = r₂ v) → C.decode o r₁ = C.decode o r₂) :=
  reduceResizableObliviousSequence φ hArity C inRegs outRegs hin_nd hin_cov hin_only hout_cov
    (fun hx₀ hfr hpar hfit => let ⟨ν₀, he, hi, hc⟩ := C.init_exec hx₀ hfr hpar hfit
      ⟨ν₀, .of_base_zero he, hi, hc⟩)
    (fun ops ν₀ hv hp hi => let ⟨νf, T, he, hc, hT⟩ := C.steps_exec ops ν₀ hv hp hi
      ⟨νf, T, .of_base_zero he, hc, hT⟩)

end Cslib.DataStructure.WordRAM.Resizable.RegisterReduce
