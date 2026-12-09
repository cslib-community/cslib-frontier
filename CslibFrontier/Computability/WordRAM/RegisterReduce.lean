/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map

/-!
# Constant-factor register-count reduction for the word RAM

Compiles any `r`-register word-RAM program (`r ≥ 1`) over a basis `B` of maximum operation arity
at most `2` that simulates `exactAdditive` (covering `Basis.additive`, `Basis.arithmetic`,
`Basis.standard`, and `Basis.exact`) down to `3` physical registers (`r0`, `r1`, `rBase`).

Memory is transformed via `FourRussians.shiftAddr` and `FourRussians.memInsert` around a single
dividing address `base` cached in `rBase`:
* addresses `a < base` remain in place;
* virtual register `j : Fin r` is parked at `base + off + j.val` inside `[base, base + slots)`
  (with `off = 0, slots = r` for standalone programs, leaving room for a temporary slot at `base`
  when `off = 1, slots = r + 1` in data-structure wrappers);
* addresses `a ≥ base` are shifted to `a + slots`.

For standalone programs starting from `State.init input`, `initBase` sets `base = input.length + 1`
in `6` instructions without scanning the input, so sublinear-time bounds are preserved up to the
uniform constant factor `dilation = 14`. Clearing `r0` and `r1` after each compiled step makes the
state embedding `emb` a deterministic injection `Data r → Data 3`, yielding literal output-tree
equality (zero extra `Instr.rand` draws) on finite structured randomized runs, exact halting-event
probabilities and `expectedTime ≤ 14 * T + 6` on flat randomized programs, and dilated
`ExecCodeDist` bounds (including unbounded geometric loops).

Optional `subWidth = true` runs the compiled program at word width `w + 1`, emulating any
`ReadsWidth` operation returning `w` by subtracting `1`, which discharges all memory-address
headroom conditions on unrestricted runs whenever `r < 2 ^ w`. At the original width `w`,
`FitsLayout.of_bitSpace` also discharges headroom automatically for contiguous `M`-bit memory
(`S * w ≤ M ≤ 2 ^ w`) once `2 ≤ w` and `2 * slots < 2 ^ w`.

## Main definitions

* `Cslib.WordRAM.RegisterReduce.exactAdditive`: sub-basis of `Basis.exact` containing addition and
  non-underflowing subtraction, with simulations into `additive`, `arithmetic`, `standard`, and
  `exact`.
* `Cslib.WordRAM.RegisterReduce.dilation`: uniform per-step and code-size overhead factor (`14`).
* `Cslib.WordRAM.RegisterReduce.emb`, `Cslib.WordRAM.RegisterReduce.decode`: injective `3`-register
  memory-parked embedding and its left inverse.
* `Cslib.WordRAM.RegisterReduce.FitsLayout`: word-fit and headroom conditions for `[base, base +
  slots)` and shifted addresses below `L`, with `FitsLayout.of_bitSpace` and
  `FitsLayout.of_succWidth`.
* `Cslib.WordRAM.RegisterReduce.compileCode`, `Cslib.WordRAM.RegisterReduce.reduceCode`:
  structured `Code B r → Code B 3` compiler and standalone `State.init` wrapper.
* `Cslib.WordRAM.RegisterReduce.compileProgram`, `Cslib.WordRAM.RegisterReduce.reduceProgram`:
  direct per-instruction flat `Program B r → Program B 3` compiler (with dilation independent of
  program length) and standalone wrapper.

## Main results

* `Cslib.WordRAM.RegisterReduce.compileCode_size_le`,
  `Cslib.WordRAM.RegisterReduce.compileProgram_length_le`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_length_le`: linear code-size bounds.
* `Cslib.WordRAM.RegisterReduce.compileCode_execBoundedExact`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execWithin_succ_width`: deterministic structured
  simulation.
* `Cslib.WordRAM.RegisterReduce.compileCode_execRandBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDist`: structured randomized simulation
  preserving the exact underlying oracle computation on finite runs and lifting `ExecCodeDist`.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_executes_succ_width`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_succ_width`: deterministic standalone theorems
  and both no-headroom corollaries.
* `Cslib.WordRAM.RegisterReduce.reduceProgram_iSup_halted_eq`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_almostSurelyHalts`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_expectedTime_le_succ_width`: randomized standalone
  flat-program theorems and both no-headroom corollaries.

This reduction is original library engineering formalizing textbook register spilling into memory.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians
open Cslib.WordRAM.Resizable
open Cslib.Probability
open scoped ENNReal

/-! ## §1. Arithmetic sub-basis and basis witnesses -/

/-- Exact addition and non-underflowing subtraction sub-basis shared by `Basis.additive`,
`Basis.arithmetic`, `Basis.standard`, and `Basis.exact`. -/
abbrev exactAdditive : Basis :=
  Basis.exact.restrict (· ∈ [StandardOp.bin .add, .bin .sub])

/-- Symbol for addition inside `exactAdditive`. -/
@[expose] def exactAddSym : exactAdditive.Op := ⟨.bin .add, by simp⟩

/-- Symbol for non-underflowing subtraction inside `exactAdditive`. -/
@[expose] def exactSubSym : exactAdditive.Op := ⟨.bin .sub, by simp⟩

/-- `exactAdditive` is simulated by `Basis.exact`. -/
def exactAdditiveSimExact : exactAdditive.Simulates .exact :=
  .ofHom (Basis.restrictHom _ _)

/-- `exactAdditive` is simulated by `Basis.standard`. -/
def exactAdditiveSimStandard : exactAdditive.Simulates .standard :=
  Basis.Simulates.exactStandard.comp exactAdditiveSimExact

/-- `exactAdditive` is simulated by `Basis.additive`. -/
def exactAdditiveSimAdditive : exactAdditive.Simulates .additive where
  toHom :=
    { toFun := fun f => ⟨f.val, f.property⟩
      arity_eq := fun _ => rfl }
  eval_some w f args {v} h := by
    rcases f with ⟨f, hf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h
    · dsimp only [exactAdditive, Basis.additive, Basis.restrict, Basis.exact, Basis.standard,
        StandardOp.evalExact, StandardOp.eval, BinOp.evalExact, BinOp.eval] at h ⊢
      split_ifs at h
      exact h
  readsWidth_of_map _ h := h

/-- `exactAdditive` is simulated by `Basis.arithmetic`. -/
def exactAdditiveSimArithmetic : exactAdditive.Simulates .arithmetic :=
  (Basis.Simulates.ofHom Basis.additiveHomArithmetic).comp exactAdditiveSimAdditive

/-- Simulated addition instruction `d ← i + j` in any basis simulating `exactAdditive`. -/
@[expose] def addOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) : Op B r :=
  .alu (φ.map exactAddSym) d (fun a => ![i, j] (Fin.cast (φ.arity_map exactAddSym) a))

/-- Simulated non-underflowing subtraction instruction `d ← i - j`. -/
@[expose] def subOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) : Op B r :=
  .alu (φ.map exactSubSym) d (fun a => ![i, j] (Fin.cast (φ.arity_map exactSubSym) a))

theorem addOp_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) :
    ¬(addOp φ d i j).ReadsWidth := by
  intro h
  have := φ.readsWidth_of_map exactAddSym h
  cases this

theorem subOp_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) :
    ¬(subOp φ d i j).ReadsWidth := by
  intro h
  have := φ.readsWidth_of_map exactSubSym h
  cases this

theorem eval_addOp {B : Basis} {r w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r)
    (x : Data r) (hfit : Fits w (x.regs i + x.regs j)) :
    (addOp φ d i j).eval w x = some (x.set d (x.regs i + x.regs j)) := by
  have h := φ.eval_some w exactAddSym ![x.regs i, x.regs j] (v := x.regs i + x.regs j) rfl
  have harg : (x.regs ∘ fun a => ![i, j] (Fin.cast (φ.arity_map exactAddSym) a)) =
      fun a => ![x.regs i, x.regs j] (Fin.cast (φ.arity_map exactAddSym) a) := by
    have h2 : ∀ b : Fin 2, x.regs (![i, j] b) = ![x.regs i, x.regs j] b := by
      intro b; fin_cases b <;> rfl
    exact funext fun a => h2 _
  rw [addOp, Op.eval_alu, harg]
  erw [h]
  exact Data.put_of_fits hfit

theorem eval_subOp {B : Basis} {r w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r)
    (x : Data r) (hle : x.regs j ≤ x.regs i) (hfit : Fits w (x.regs i - x.regs j)) :
    (subOp φ d i j).eval w x = some (x.set d (x.regs i - x.regs j)) := by
  have hex : exactAdditive.interp w exactSubSym ![x.regs i, x.regs j] =
      some (x.regs i - x.regs j) := by
    simp [exactAdditive, exactSubSym, Basis.restrict, Basis.exact, StandardOp.evalExact,
      BinOp.evalExact, hle]
  have h := φ.eval_some w exactSubSym ![x.regs i, x.regs j] hex
  have harg : (x.regs ∘ fun a => ![i, j] (Fin.cast (φ.arity_map exactSubSym) a)) =
      fun a => ![x.regs i, x.regs j] (Fin.cast (φ.arity_map exactSubSym) a) := by
    have h2 : ∀ b : Fin 2, x.regs (![i, j] b) = ![x.regs i, x.regs j] b := by
      intro b; fin_cases b <;> rfl
    exact funext fun a => h2 _
  rw [subOp, Op.eval_alu, harg]
  erw [h]
  exact Data.put_of_fits hfit

theorem arity_le_two_additive (f : Basis.additive.Op) : Basis.additive.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩; cases f <;> simp [Basis.additive, Basis.restrict, Basis.standard,
    StandardOp.arity]

theorem arity_le_two_arithmetic (f : Basis.arithmetic.Op) : Basis.arithmetic.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩; cases f <;> simp [Basis.arithmetic, Basis.restrict, Basis.standard,
    StandardOp.arity]

theorem arity_le_two_standard (f : Basis.standard.Op) : Basis.standard.Arity f ≤ 2 := by
  cases f <;> simp [StandardOp.arity]

theorem arity_le_two_exact (f : Basis.exact.Op) : Basis.exact.Arity f ≤ 2 := by
  cases f <;> simp [StandardOp.arity]

/-- Contract on `ReadsWidth` operations enabling exact emulation of width `w` at physical width
`w + 1` by subtracting `1`. -/
@[expose] def WidthSuccSpec (B : Basis) (w : ℕ) : Prop :=
  ∀ (f : B.Op) (args : Fin (B.Arity f) → ℕ) (v : ℕ),
    B.ReadsWidth f → B.interp w f args = some v →
      v = w ∧ B.interp (w + 1) f args = some (w + 1)

theorem widthSuccSpec_additive (w : ℕ) : WidthSuccSpec .additive w := by
  rintro ⟨f, hf⟩ _ _ hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> cases hr

theorem widthSuccSpec_arithmetic (w : ℕ) : WidthSuccSpec .arithmetic w := by
  rintro ⟨f, hf⟩ _ _ hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> cases hr

theorem widthSuccSpec_standard (w : ℕ) : WidthSuccSpec .standard w := by
  rintro f _ _ hr h
  cases f with
  | bin _ => cases hr
  | width => exact ⟨(Option.some.inj h).symm, rfl⟩

theorem widthSuccSpec_exact (w : ℕ) : WidthSuccSpec .exact w := by
  rintro f _ _ hr h
  cases f with
  | bin _ => cases hr
  | width => exact ⟨(Option.some.inj h).symm, rfl⟩

/-! ## §2. Three-register layout, embedding, and headroom -/

/-- First scratch physical register. -/
abbrev r0 : Fin 3 := 0

/-- Second scratch physical register. -/
abbrev r1 : Fin 3 := 1

/-- Dedicated physical register caching the split-point address `base`. -/
abbrev rBase : Fin 3 := 2

/-- Uniform per-instruction step and static code-size dilation factor. -/
abbrev dilation : ℕ := 14

/-- Number of instructions in `initBase`, which caches `input.length + 1` in `rBase`. -/
abbrev initBaseSteps : ℕ := 6

/-- Physical word width used when `subWidth` toggles `w + 1` emulation. -/
@[expose] def targetWidth (subWidth : Bool) (w : ℕ) : ℕ :=
  if subWidth then w + 1 else w

/-- Upper address bound for the translated execution given source bound `L`. -/
@[expose] def targetBound (base slots L : ℕ) : ℕ :=
  max (base + slots) (shiftAddr base slots L)

/-- Contents of the reserved slice `[base, base + slots)`: virtual register `j` sits at
`base + off + j.val`, and all padding/doorstep addresses hold `door`. -/
@[expose] def slotMem {r : ℕ} (base off door : ℕ) (regs : Fin r → ℕ) (a : ℕ) : ℕ :=
  if h : off ≤ a - base ∧ a - base - off < r then regs ⟨a - base - off, h.2⟩ else door

/-- Translated memory inserting `slotMem base off door x.regs` into `[base, base + slots)` and
shifting virtual addresses `a ≥ base` upward by `slots`. -/
@[expose] def embMem {r : ℕ} (base off slots door : ℕ) (x : Data r) : ℕ → ℕ :=
  memInsert base slots (slotMem base off door x.regs) x.mem

/-- Three-register machine data carrying `v0`, `v1` in the scratch registers, `base` in `rBase`,
and `embMem base off slots door x` in memory. -/
@[expose] def embWith {r : ℕ} (base off slots door v0 v1 : ℕ) (x : Data r) : Data 3 :=
  ⟨![v0, v1, base], embMem base off slots door x⟩

/-- Canonical `3`-register embedding with both scratch registers cleared to `0`. -/
@[expose] def emb {r : ℕ} (base off slots door : ℕ) (x : Data r) : Data 3 :=
  embWith base off slots door 0 0 x

/-- Recover the virtual `r`-register data from a `3`-register machine state. -/
@[expose] def decode {r : ℕ} (base off slots : ℕ) (z : Data 3) : Data r :=
  ⟨fun j => z.mem (base + off + j.val), fun a => z.mem (shiftAddr base slots a)⟩

/-- Word-fit and headroom conditions ensuring the reserved slice `[base, base + slots)` and every
shifted source address below `L` fit in physical width `w'`. -/
structure FitsLayout (r w' base off slots L : ℕ) : Prop where
  /-- Virtual register indices `0, …, r - 1` shifted by `off` stay inside `slots`. -/
  off_add_le : off + r ≤ slots
  /-- The end of the reserved slice fits in a `w'`-bit word. -/
  base_add_fits : Fits w' (base + slots)
  /-- Every shifted source address `a < L` with `base ≤ a` fits in a `w'`-bit word. -/
  addr_fits : ∀ a < L, base ≤ a → Fits w' (a + slots)

namespace FitsLayout

theorem of_bound {r w' base off slots L : ℕ} (hoff : off + r ≤ slots)
    (hbase : Fits w' (base + slots)) (hL : L + slots ≤ 2 ^ w') :
    FitsLayout r w' base off slots L where
  off_add_le := hoff
  base_add_fits := hbase
  addr_fits _ ha _ := Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha slots) hL

/-- Discharge headroom automatically at the same word width `w` when contiguous `M`-bit memory
satisfies `S * w ≤ M ≤ 2 ^ w`, `2 ≤ w`, and `2 * slots < 2 ^ w`. -/
theorem of_bitSpace {r w base off slots S M : ℕ} (hoff : off + r ≤ slots)
    (hbase : base ≤ S) (hSM : S * w ≤ M) (hMw : M ≤ 2 ^ w)
    (hw2 : 2 ≤ w) (hslots : 2 * slots < 2 ^ w) :
    FitsLayout r w base off slots S := by
  have hwpos : 0 < w := by omega
  have hS : S ≤ 2 ^ w / w := (Nat.le_div_iff_mul_le hwpos).mpr (hSM.trans hMw)
  have hdiv : 2 ^ w / w ≤ 2 ^ w / 2 := Nat.div_le_div_left hw2 (by decide)
  have hfit : Fits w (S + slots) := by rw [fits_iff]; omega
  exact of_bound hoff (hfit.of_le (by omega)) hfit.le

/-- Discharge headroom unconditionally at word width `w + 1` whenever `base ≤ 2 ^ w` and
`slots < 2 ^ w`. -/
theorem of_succWidth {r w base off slots : ℕ} (hoff : off + r ≤ slots)
    (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w) :
    FitsLayout r (w + 1) base off slots (2 ^ w) := by
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
  exact of_bound hoff (by rw [fits_iff, hpow]; omega) (by omega)

theorem slot_off_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L)
    (j : Fin r) : Fits w' (off + j.val) :=
  h.base_add_fits.of_le (by have := h.off_add_le; omega)

theorem slot_addr_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L)
    (j : Fin r) : Fits w' (base + (off + j.val)) :=
  h.base_add_fits.of_le (by have := h.off_add_le; omega)

theorem slots_fits {r w' base off slots L : ℕ} (h : FitsLayout r w' base off slots L) :
    Fits w' slots :=
  h.base_add_fits.of_le (Nat.le_add_left slots base)

end FitsLayout

theorem shiftAddr_lt_targetBound {base slots L a : ℕ} (ha : a < L) :
    shiftAddr base slots a < targetBound base slots L := by
  unfold targetBound
  by_cases h : a < base
  · rw [shiftAddr_lt h]; omega
  · rw [shiftAddr_ge (by omega), shiftAddr_ge (by omega)]; omega

theorem slot_lt_targetBound {r base off slots L : ℕ} (hoff : off + r ≤ slots) (j : Fin r) :
    base + off + j.val < targetBound base slots L := by
  unfold targetBound; omega

@[simp]
theorem embMem_slot {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (x : Data r) (j : Fin r) :
    embMem base off slots door x (base + off + j.val) = x.regs j := by
  rw [embMem, memInsert_tab _ _ (by omega) (by omega)]
  have hcond : off ≤ base + off + j.val - base ∧ base + off + j.val - base - off < r := by omega
  simp only [slotMem, hcond]
  exact congrArg x.regs (Fin.ext (by dsimp only; omega))

@[simp]
theorem embMem_shiftAddr {r : ℕ} (base off slots door : ℕ) (x : Data r) (a : ℕ) :
    embMem base off slots door x (shiftAddr base slots a) = x.mem a :=
  memInsert_shiftAddr base slots _ x.mem a

theorem embMem_door {r : ℕ} {base off slots door : ℕ} (hoff : 0 < off) (hslots : 0 < slots)
    (x : Data r) : embMem base off slots door x base = door := by
  rw [embMem, memInsert_tab _ _ le_rfl (by omega)]
  simp [slotMem, show ¬off ≤ 0 by omega]

theorem embMem_eq_of_lt {r : ℕ} (base off slots door : ℕ) (x : Data r) {a : ℕ} (ha : a < base) :
    embMem base off slots door x a = x.mem a := by
  simpa [shiftAddr_lt ha] using embMem_shiftAddr base off slots door x a

theorem embMem_update_slot {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (x : Data r) (j : Fin r) (v : ℕ) :
    Function.update (embMem base off slots door x) (base + off + j.val) v =
      embMem base off slots door (x.set j v) := by
  ext a
  by_cases ha : a = base + off + j.val
  · subst ha
    rw [Function.update_self, embMem_slot hoff]
    simp [Data.set]
  · rw [Function.update_of_ne ha]
    simp only [embMem, memInsert, Data.set_mem]
    split_ifs with h1 h2
    · rfl
    · simp only [slotMem]
      split_ifs with hc
      · exact (Function.update_of_ne (by
          intro heq; apply ha; have := congrArg Fin.val heq; simp only at this; omega) _ _).symm
      · rfl
    · rfl

theorem embMem_update_shiftAddr {r : ℕ} (base off slots door : ℕ) (x : Data r) (a v : ℕ) :
    Function.update (embMem base off slots door x) (shiftAddr base slots a) v =
      embMem base off slots door (x.write a v) :=
  memInsert_update_shiftAddr base slots _ x.mem a v

theorem decode_embWith {r : ℕ} {base off slots door v0 v1 : ℕ} (hoff : off + r ≤ slots)
    (x : Data r) : decode base off slots (embWith base off slots door v0 v1 x) = x :=
  Data.ext (funext fun j => embMem_slot hoff x j) (funext fun a => embMem_shiftAddr _ _ _ _ x a)

theorem decode_emb {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) (x : Data r) :
    decode base off slots (emb base off slots door x) = x :=
  decode_embWith hoff x

theorem embWith_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots)
    (f0 f1 : Data r → ℕ) :
    Function.Injective fun x => embWith base off slots door (f0 x) (f1 x) x := fun x y h => by
  have hdec := congrArg (decode (r := r) base off slots) h
  simpa only [decode_embWith hoff] using hdec

theorem emb_injective {r : ℕ} {base off slots door : ℕ} (hoff : off + r ≤ slots) :
    Function.Injective (emb (r := r) base off slots door) :=
  embWith_injective (r := r) hoff (fun _ => 0) (fun _ => 0)

theorem embMem_init {r : ℕ} (input : List ℕ) :
    embMem (r := r) (input.length + 1) 0 r 0 (.init input) = (Data.init (r := r) input).mem := by
  ext a
  have hzero (k : ℕ) (hk : input.length + 1 ≤ k) : (Data.init (r := r) input).mem k = 0 := by
    simp [Data.init, show k ≠ 0 by omega, List.getD,
      List.getElem?_eq_none (show input.length ≤ k - 1 by omega)]
  by_cases h1 : a < input.length + 1
  · exact embMem_eq_of_lt _ _ _ _ _ h1
  · rw [hzero a (by omega)]
    by_cases h2 : a < input.length + 1 + r
    · rw [embMem, memInsert_tab _ _ (by omega) h2]
      simp [slotMem, Data.init]
    · simp only [embMem, memInsert, h1, h2, ↓reduceIte, hzero (a - r) (by omega)]

theorem emb_bounded {r w' base off slots door : ℕ} {x : Data r}
    (hbase : Fits w' base) (hdoor : Fits w' door) (hx : x.Bounded w') :
    (emb base off slots door x).Bounded w' := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · fin_cases i
    · exact fits_zero w'
    · exact fits_zero w'
    · exact hbase
  · simp only [emb, embWith, embMem, memInsert]
    split_ifs with h1 h2
    · exact hx.2 a
    · simp only [slotMem]
      split_ifs with hc
      · exact hx.1 _
      · exact hdoor
    · exact hx.2 (a - slots)

@[simp] private theorem set_embWith_r0 {r base off slots door v0 v1 v : ℕ} (x : Data r) :
    (embWith base off slots door v0 v1 x).set r0 v = embWith base off slots door v v1 x := by
  refine Data.ext (funext fun i => ?_) rfl; fin_cases i <;> rfl

@[simp] private theorem set_embWith_r1 {r base off slots door v0 v1 v : ℕ} (x : Data r) :
    (embWith base off slots door v0 v1 x).set r1 v = embWith base off slots door v0 v x := by
  refine Data.ext (funext fun i => ?_) rfl; fin_cases i <;> rfl

/-! ## §3. Three-register micro-operations and structured compiler -/

section Compile

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-- Clear both scratch registers `r0` and `r1` to `0` (`2` instructions). -/
@[expose] def clearScratch : Code B 3 :=
  .seq (.op (.const r0 0)) (.op (.const r1 0))

/-- Load virtual register `j` into physical scratch register `dst` (`3` instructions). -/
@[expose] def loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) : Code B 3 :=
  .seq (.op (.const dst (off + j.val)))
    (.seq (.op (addOp φ dst dst rBase)) (.op (.load dst dst)))

/-- Store physical register `val` into virtual register `j`, using `tmp` for address arithmetic
(`3` instructions). -/
@[expose] def storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) : Code B 3 :=
  .seq (.op (.const tmp (off + j.val)))
    (.seq (.op (addOp φ tmp tmp rBase)) (.op (.store tmp val)))

/-- Shift the virtual address in `r0` by `slots` when `rBase ≤ r0`, using `r1` as scratch
(`1` instruction if below `rBase`, `4` otherwise; static size `5`). -/
@[expose] def translateAddr (slots : ℕ) : Code B 3 :=
  .branch (.lt r0 rBase) .skip
    (.seq (.op (.const r1 slots)) (.op (addOp φ r0 r0 r1)))

/-- Extract the two source registers compared by a condition. -/
@[expose] def condRegs : Cond r → Fin r × Fin r
  | .eq i j | .lt i j => (i, j)

/-- Corresponding comparison on scratch registers `r0` and `r1`. -/
@[expose] def condOp : Cond r → Cond 3
  | .eq _ _ => .eq r0 r1
  | .lt _ _ => .lt r0 r1

/-- Load the two operands of condition `t` into `r0` and `r1` (`6` instructions). -/
@[expose] def loadCond (off : ℕ) (t : Cond r) : Code B 3 :=
  .seq (loadReg φ off (condRegs t).1 r0) (loadReg φ off (condRegs t).2 r1)

/-- Canonical `3`-register embedding with `r0` and `r1` loaded with the operands of `t`. -/
@[expose] def embCond (base off slots door : ℕ) (t : Cond r) (x : Data r) : Data 3 :=
  embWith base off slots door (x.regs (condRegs t).1) (x.regs (condRegs t).2) x

private theorem condOp_holds (base off slots door : ℕ) (t : Cond r) (x : Data r) :
    (condOp t).Holds (embCond base off slots door t x) ↔ t.Holds x := by
  cases t <;> rfl

/-- Load up to two ALU source registers into physical scratch registers `r0` and `r1`. -/
@[expose] def loadAluArgs (off : ℕ) : (k : ℕ) → (Fin k → Fin r) → Code B 3
  | 0, _ => .skip
  | 1, args => loadReg φ off (args 0) r0
  | 2, args => .seq (loadReg φ off (args 0) r0) (loadReg φ off (args 1) r1)
  | _ + 3, _ => .skip

/-- Compile an ALU instruction of arity at most `2` into `Code B 3`. When `subWidth` is `true`
and `B.ReadsWidth f`, subtract `1` from the result to emulate width `w` at width `w + 1`. -/
@[expose] def compileAlu (_hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off : ℕ)
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) : Code B 3 :=
  let evalOp : Code B 3 := .op (.alu f r0 fun i => if i.val = 0 then r0 else r1)
  let adj : Code B 3 :=
    if subWidth && decide (B.ReadsWidth f) then
      .seq evalOp (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
    else evalOp
  .seq (loadAluArgs φ off (B.Arity f) args)
    (.seq adj (.seq (storeReg φ off d r0 r1) clearScratch))

/-- Compile a single deterministic Word-RAM operation into `Code B 3`. -/
@[expose] def compileOp (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off slots : ℕ) :
    Op B r → Code B 3
  | .const d v => .seq (.op (.const r0 v)) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .copy d s => .seq (loadReg φ off s r0) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .alu f d args => compileAlu φ hArity subWidth off f d args
  | .load d a =>
    .seq (loadReg φ off a r0)
      (.seq (translateAddr φ slots)
        (.seq (.op (.load r0 r0)) (.seq (storeReg φ off d r0 r1) clearScratch)))
  | .store a s =>
    .seq (loadReg φ off a r0)
      (.seq (translateAddr φ slots)
        (.seq (loadReg φ off s r1) (.seq (.op (.store r0 r1)) clearScratch)))

/-- Compile a single `rand dst src` instruction into `Code B 3` (`9` instructions, `1` draw). -/
@[expose] def compileRand (off : ℕ) (dst src : Fin r) : Code B 3 :=
  .seq (loadReg φ off src r0)
    (.seq (.rand r0 r0) (.seq (storeReg φ off dst r0 r1) clearScratch))

/-- Compile structured `Code B r` into `Code B 3` storing virtual registers in `[base + off,
base + off + r)` and shifting addresses `a ≥ base` by `slots`. -/
@[expose] def compileCode (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off slots : ℕ) :
    Code B r → Code B 3
  | .skip => .skip
  | .op o => compileOp φ hArity subWidth off slots o
  | .rand dst src => compileRand φ off dst src
  | .seq c₁ c₂ => .seq (compileCode hArity subWidth off slots c₁)
      (compileCode hArity subWidth off slots c₂)
  | .branch t pos neg =>
    .seq (loadCond φ off t)
      (.branch (condOp t)
        (.seq clearScratch (compileCode hArity subWidth off slots pos))
        (.seq clearScratch (compileCode hArity subWidth off slots neg)))
  | .loop t body =>
    .seq (loadCond φ off t)
      (.seq (.loop (condOp t)
        (.seq clearScratch (.seq (compileCode hArity subWidth off slots body) (loadCond φ off t))))
        clearScratch)
  | .loopUntil t body =>
    .seq (loadCond φ off t)
      (.seq (.loopUntil (condOp t)
        (.seq clearScratch (.seq (compileCode hArity subWidth off slots body) (loadCond φ off t))))
        clearScratch)

/-- Standalone prologue caching `mem[0] + 1 = input.length + 1` in `rBase` and clearing `r0`, `r1`
(`6` instructions). -/
@[expose] def initBase : Code B 3 :=
  .seq (.op (.const r0 0))
    (.seq (.op (.load rBase r0))
      (.seq (.op (.const r1 1))
        (.seq (.op (addOp φ rBase rBase r1)) clearScratch)))

/-- Standalone `3`-register program compiled from structured `c : Code B r` returning `out`. -/
@[expose] def reduceCode (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (c : Code B r) (out : Fin r) : Program B 3 :=
  Code.program (.seq (initBase φ)
    (.seq (compileCode φ hArity subWidth 0 r c) (loadReg φ 0 out r0))) r0

/-! ### Static size, width-read, and randomness-freeness properties -/

@[simp] private theorem size_clearScratch : (clearScratch (B := B)).size = 2 := rfl
@[simp] private theorem size_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    (loadReg φ off j dst).size = 3 := rfl
@[simp] private theorem size_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    (storeReg φ off j val tmp).size = 3 := rfl
@[simp] private theorem size_translateAddr (slots : ℕ) : (translateAddr φ slots).size = 4 := rfl
@[simp] private theorem size_loadCond (off : ℕ) (t : Cond r) : (loadCond φ off t).size = 6 := rfl

private theorem size_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).size ≤ 6
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, Code.size, Cslib.Program.Code.size]

private theorem size_compileAlu (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off : ℕ)
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) :
    (compileAlu φ hArity subWidth off f d args).size ≤ dilation := by
  have hc := size_loadAluArgs φ off (B.Arity f) args
  unfold compileAlu; dsimp only
  split_ifs <;>
    simp only [Code.size, Cslib.Program.Code.size, size_storeReg, size_clearScratch,
      dilation] at hc ⊢ <;>
    omega

theorem size_compileOp (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off slots : ℕ)
    (o : Op B r) : (compileOp φ hArity subWidth off slots o).size ≤ dilation := by
  cases o with
  | alu f d args => exact size_compileAlu φ hArity subWidth off f d args
  | const | copy | load | store => simp [compileOp, dilation, Code.size, Cslib.Program.Code.size]

theorem compileCode_size_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off slots : ℕ)
    (c : Code B r) : (compileCode φ hArity subWidth off slots c).size ≤ dilation * c.size := by
  induction c with
  | skip => simp [compileCode, Code.size, Cslib.Program.Code.size]
  | op o => simpa [compileCode, Code.size, Cslib.Program.Code.size] using
      size_compileOp φ hArity subWidth off slots o
  | rand _ _ => simp [compileCode, compileRand, dilation, Code.size, Cslib.Program.Code.size]
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, dilation] at *; omega
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *; omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *; omega

private theorem not_readsWidth_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    ¬(loadReg φ off j dst).ReadsWidth := by
  rintro (h | h | h)
  · exact h
  · exact addOp_not_readsWidth φ _ _ _ h
  · exact h

private theorem not_readsWidth_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    ¬(storeReg φ off j val tmp).ReadsWidth := by
  rintro (h | h | h)
  · exact h
  · exact addOp_not_readsWidth φ _ _ _ h
  · exact h

private theorem not_readsWidth_clearScratch : ¬(clearScratch (B := B)).ReadsWidth := by
  rintro (h | h) <;> exact h

private theorem not_readsWidth_loadCond (off : ℕ) (t : Cond r) :
    ¬(loadCond φ off t).ReadsWidth := by
  rintro (h | h) <;> exact not_readsWidth_loadReg φ _ _ _ h

private theorem not_readsWidth_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), ¬(loadAluArgs φ off k args).ReadsWidth
  | 0, _ | _ + 3, _ => id
  | 1, _ => not_readsWidth_loadReg φ _ _ _
  | 2, _ => fun h => h.elim (not_readsWidth_loadReg φ _ _ _) (not_readsWidth_loadReg φ _ _ _)

private theorem not_readsWidth_compileOp (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (off slots : ℕ)
    {o : Op B r} (ho : ¬o.ReadsWidth) :
    ¬(compileOp φ hArity false off slots o).ReadsWidth := by
  cases o with
  | const =>
    rintro (h | h | h)
    · exact h
    · exact not_readsWidth_storeReg φ _ _ _ _ h
    · exact not_readsWidth_clearScratch h
  | copy =>
    rintro (h | h | h)
    · exact not_readsWidth_loadReg φ _ _ _ h
    · exact not_readsWidth_storeReg φ _ _ _ _ h
    · exact not_readsWidth_clearScratch h
  | load =>
    rintro (h | (h | h | h) | h | h | h)
    · exact not_readsWidth_loadReg φ _ _ _ h
    · exact h
    · exact h
    · exact addOp_not_readsWidth φ _ _ _ h
    · exact h
    · exact not_readsWidth_storeReg φ _ _ _ _ h
    · exact not_readsWidth_clearScratch h
  | store =>
    rintro (h | (h | h | h) | h | h | h)
    · exact not_readsWidth_loadReg φ _ _ _ h
    · exact h
    · exact h
    · exact addOp_not_readsWidth φ _ _ _ h
    · exact not_readsWidth_loadReg φ _ _ _ h
    · exact h
    · exact not_readsWidth_clearScratch h
  | alu f d args =>
    rintro (h | h | h | h)
    · exact not_readsWidth_loadAluArgs φ off (B.Arity f) args h
    · exact ho h
    · exact not_readsWidth_storeReg φ _ _ _ _ h
    · exact not_readsWidth_clearScratch h

theorem compileCode_not_readsWidth (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (off slots : ℕ)
    {c : Code B r} (hc : ¬c.ReadsWidth) :
    ¬(compileCode φ hArity false off slots c).ReadsWidth := by
  induction c with
  | skip => exact id
  | op o => exact not_readsWidth_compileOp φ hArity off slots hc
  | rand =>
    rintro (h | h | h | h)
    · exact not_readsWidth_loadReg φ _ _ _ h
    · exact h
    · exact not_readsWidth_storeReg φ _ _ _ _ h
    · exact not_readsWidth_clearScratch h
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨not_readsWidth_loadCond φ _ _, ⟨not_readsWidth_clearScratch, ih1 hc.1⟩,
      ⟨not_readsWidth_clearScratch, ih2 hc.2⟩⟩
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨not_readsWidth_loadCond φ _ _,
      ⟨not_readsWidth_clearScratch, ih hc, not_readsWidth_loadCond φ _ _⟩,
      not_readsWidth_clearScratch⟩

private theorem isRandFree_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).IsRandFree
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, loadReg, Code.IsRandFree]

theorem compileCode_isRandFree (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots : ℕ) {c : Code B r} (hc : c.IsRandFree) :
    (compileCode φ hArity subWidth off slots c).IsRandFree := by
  induction c with
  | skip => trivial
  | rand => exact hc.elim
  | op o =>
    cases o with
    | const | copy | load | store =>
      simp [compileCode, compileOp, loadReg, storeReg, translateAddr, clearScratch, Code.IsRandFree]
    | alu f d args =>
      unfold compileCode compileOp compileAlu; dsimp only
      split_ifs <;> simp [isRandFree_loadAluArgs, storeReg, clearScratch, Code.IsRandFree]
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Code.IsRandFree] at hc ⊢
    tauto
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Code.IsRandFree] at hc ⊢
    tauto

/-! ## §4. Micro-operation execution specifications -/

private theorem ebConst {w' L' : ℕ} (d : Fin 3) {v : ℕ} (x : Data 3) (h : Fits w' v) :
    ExecBoundedExact (B := B) w' L' (.op (.const d v)) x (x.set d v) 1 :=
  ExecBoundedExact.op (o := .const d v) trivial (Data.put_of_fits h)

theorem clearScratch_execBoundedExact {w' L' base off slots door v0 v1 : ℕ} (x : Data r) :
    ExecBoundedExact (B := B) w' L' clearScratch (embWith base off slots door v0 v1 x)
      (emb base off slots door x) 2 := by
  have h1 : ExecBoundedExact (B := B) w' L' (.op (.const r0 0))
      (embWith base off slots door v0 v1 x) (embWith base off slots door 0 v1 x) 1 := by
    simpa only [set_embWith_r0] using ebConst (B := B) (w' := w') (L' := L') r0
      (embWith base off slots door v0 v1 x) (fits_zero w')
  have h2 : ExecBoundedExact (B := B) w' L' (.op (.const r1 0))
      (embWith base off slots door 0 v1 x) (emb base off slots door x) 1 := by
    simpa only [emb, set_embWith_r1] using ebConst (B := B) (w' := w') (L' := L') r1
      (embWith base off slots door 0 v1 x) (fits_zero w')
  exact h1.seq h2

theorem loadReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r0)
      (embWith base off slots door v0 v1 x) (embWith base off slots door (x.regs j) v1 x) 3 := by
  let x1 := embWith base off slots door (off + j.val) v1 x
  let x2 := embWith base off slots door (base + off + j.val) v1 x
  have h1 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r0 (off + j.val)))
      (embWith base off slots door v0 v1 x) x1 1 := by
    simpa only [set_embWith_r0] using ebConst r0 (embWith base off slots door v0 v1 x)
      (hlay.slot_off_fits j)
  have hadd : (addOp φ r0 r0 rBase).eval w' x1 = some x2 := by
    have h := eval_addOp φ r0 r0 rBase x1 (by
      change Fits w' ((off + j.val) + base)
      rw [Nat.add_comm]; exact hlay.slot_addr_fits j)
    simpa only [x1, set_embWith_r0, x2,
      show (embWith base off slots door (off + j.val) v1 x).regs r0
      = off + j.val from rfl, show (embWith base off slots door (off + j.val) v1 x).regs rBase
      = base from rfl, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have h2 := ExecBoundedExact.op (w := w') (L := targetBound base slots L)
    (o := addOp φ r0 r0 rBase) trivial hadd
  have h3 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.load r0 r0))
      x2 (embWith base off slots door (x.regs j) v1 x) 1 := by
    have h := ExecBoundedExact.op (B := B) (w := w') (L := targetBound base slots L)
      (o := .load r0 r0) (x := x2) (slot_lt_targetBound hlay.off_add_le j) rfl
    have heq : x2.mem (x2.regs r0) = x.regs j := embMem_slot hlay.off_add_le x j
    simpa only [x2, heq, set_embWith_r0] using h
  exact h1.seq (h2.seq h3)

theorem loadReg_r1_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r1)
      (embWith base off slots door v0 v1 x) (embWith base off slots door v0 (x.regs j) x) 3 := by
  let x1 := embWith base off slots door v0 (off + j.val) x
  let x2 := embWith base off slots door v0 (base + off + j.val) x
  have h1 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r1 (off + j.val)))
      (embWith base off slots door v0 v1 x) x1 1 := by
    simpa only [set_embWith_r1] using ebConst r1 (embWith base off slots door v0 v1 x)
      (hlay.slot_off_fits j)
  have hadd : (addOp φ r1 r1 rBase).eval w' x1 = some x2 := by
    have h := eval_addOp φ r1 r1 rBase x1 (by
      change Fits w' ((off + j.val) + base)
      rw [Nat.add_comm]; exact hlay.slot_addr_fits j)
    simpa only [x1, set_embWith_r1, x2,
      show (embWith base off slots door v0 (off + j.val) x).regs r1
      = off + j.val from rfl, show (embWith base off slots door v0 (off + j.val) x).regs rBase
      = base from rfl, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have h2 := ExecBoundedExact.op (w := w') (L := targetBound base slots L)
    (o := addOp φ r1 r1 rBase) trivial hadd
  have h3 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.load r1 r1))
      x2 (embWith base off slots door v0 (x.regs j) x) 1 := by
    have h := ExecBoundedExact.op (B := B) (w := w') (L := targetBound base slots L)
      (o := .load r1 r1) (x := x2) (slot_lt_targetBound hlay.off_add_le j) rfl
    have heq : x2.mem (x2.regs r1) = x.regs j := embMem_slot hlay.off_add_le x j
    simpa only [x2, heq, set_embWith_r1] using h
  exact h1.seq (h2.seq h3)

theorem storeReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (storeReg φ off j r0 r1)
      (embWith base off slots door v0 v1 x)
      (embWith base off slots door v0 (base + off + j.val) (x.set j v0)) 3 := by
  let x1 := embWith base off slots door v0 (off + j.val) x
  let x2 := embWith base off slots door v0 (base + off + j.val) x
  have h1 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r1 (off + j.val)))
      (embWith base off slots door v0 v1 x) x1 1 := by
    simpa only [set_embWith_r1] using ebConst r1 (embWith base off slots door v0 v1 x)
      (hlay.slot_off_fits j)
  have hadd : (addOp φ r1 r1 rBase).eval w' x1 = some x2 := by
    have h := eval_addOp φ r1 r1 rBase x1 (by
      change Fits w' ((off + j.val) + base)
      rw [Nat.add_comm]; exact hlay.slot_addr_fits j)
    simpa only [x1, set_embWith_r1, x2,
      show (embWith base off slots door v0 (off + j.val) x).regs r1
      = off + j.val from rfl, show (embWith base off slots door v0 (off + j.val) x).regs rBase
      = base from rfl, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have h2 := ExecBoundedExact.op (w := w') (L := targetBound base slots L)
    (o := addOp φ r1 r1 rBase) trivial hadd
  have h3 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.store r1 r0))
      x2 (embWith base off slots door v0 (base + off + j.val) (x.set j v0)) 1 := by
    have h := ExecBoundedExact.op (B := B) (w := w') (L := targetBound base slots L)
      (o := .store r1 r0) (x := x2) (slot_lt_targetBound hlay.off_add_le j) rfl
    have heq : x2.write (x2.regs r1) (x2.regs r0) =
        embWith base off slots door v0 (base + off + j.val) (x.set j v0) :=
      Data.ext rfl (embMem_update_slot hlay.off_add_le x j v0)
    rwa [heq] at h
  exact h1.seq (h2.seq h3)

theorem translateAddr_execBoundedExact {w' base off slots door a v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (ha : a < L) :
    ∃ v1' n, n ≤ 4 ∧ ExecBoundedExact w' (targetBound base slots L) (translateAddr φ slots)
      (embWith base off slots door a v1 x)
      (embWith base off slots door (shiftAddr base slots a) v1' x) n := by
  by_cases hlt : a < base
  · refine ⟨v1, 1, by decide, ?_⟩
    rw [shiftAddr_lt hlt]
    exact ExecBoundedExact.branch_pos hlt .skip
  · have hge : base ≤ a := Nat.le_of_not_lt hlt
    refine ⟨slots, 4, le_rfl, ?_⟩
    rw [shiftAddr_ge hge]
    let x1 := embWith base off slots door a slots x
    have h1 : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r1 slots))
        (embWith base off slots door a v1 x) x1 1 := by
      simpa only [set_embWith_r1] using ebConst r1 (embWith base off slots door a v1 x)
        hlay.slots_fits
    have hadd : (addOp φ r0 r0 r1).eval w' x1 =
        some (embWith base off slots door (a + slots) slots x) := by
      have h := eval_addOp φ r0 r0 r1 x1 (hlay.addr_fits a ha hge)
      simpa only [x1, set_embWith_r0, show (embWith base off slots door a slots x).regs r0 = a
        from rfl, show (embWith base off slots door a slots x).regs r1 = slots from rfl] using h
    have h2 := ExecBoundedExact.op (w := w') (L := targetBound base slots L)
      (o := addOp φ r0 r0 r1) trivial hadd
    exact ExecBoundedExact.branch_neg hlt (h1.seq h2)

theorem loadCond_execBoundedExact {w' base off slots door L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (t : Cond r) (x : Data r) :
    ExecBoundedExact w' (targetBound base slots L) (loadCond φ off t)
      (emb base off slots door x) (embCond base off slots door t x) 6 :=
  (loadReg_r0_execBoundedExact φ hlay x (condRegs t).1).seq
    (loadReg_r1_execBoundedExact φ hlay x (condRegs t).2)

theorem initBase_execBoundedExact {w' L' : ℕ} (input : List ℕ) (r' : ℕ)
    (hfit : Fits w' (input.length + 1)) :
    ExecBoundedExact (B := B) w' (max 1 L') (initBase φ) (.init input)
      (emb (r := r') (input.length + 1) 0 r' 0 (.init input)) initBaseSteps := by
  have h1 : Fits w' 1 := hfit.of_le (by omega)
  let x0 : Data 3 := .init input
  have hx1 : ExecBoundedExact (B := B) w' (max 1 L') (.op (.const r0 0)) x0 (x0.set r0 0) 1 :=
    ebConst r0 x0 (fits_zero w')
  have hx2 : ExecBoundedExact (B := B) w' (max 1 L') (.op (.load rBase r0)) (x0.set r0 0)
      ((x0.set r0 0).set rBase input.length) 1 :=
    ExecBoundedExact.op (o := .load rBase r0) (by simp [Op.BoundedAccess]) (by simp [x0, Data.init])
  have hx3 : ExecBoundedExact (B := B) w' (max 1 L') (.op (.const r1 1))
      ((x0.set r0 0).set rBase input.length)
      (((x0.set r0 0).set rBase input.length).set r1 1) 1 :=
    ebConst r1 _ h1
  have hmid : ((x0.set r0 0).set rBase input.length).set r1 1 =
      ⟨![0, 1, input.length], x0.mem⟩ := by
    refine Data.ext (funext fun i => ?_) rfl; fin_cases i <;> rfl
  rw [hmid] at hx3
  have hx4 : ExecBoundedExact (B := B) w' (max 1 L') (.op (addOp φ rBase rBase r1))
      ⟨![0, 1, input.length], x0.mem⟩
      (embWith (r := r') (input.length + 1) 0 r' 0 0 1 (.init input)) 1 := by
    have hadd := eval_addOp φ rBase rBase r1 ⟨![0, 1, input.length], x0.mem⟩ hfit
    have heq : (Data.mk ![0, 1, input.length] x0.mem).set rBase (input.length + 1) =
        embWith (r := r') (input.length + 1) 0 r' 0 0 1 (.init input) := by
      refine Data.ext (funext fun i => ?_) (embMem_init input).symm
      fin_cases i <;> rfl
    exact ExecBoundedExact.op trivial (heq ▸ hadd)
  exact hx1.seq (hx2.seq (hx3.seq (hx4.seq (clearScratch_execBoundedExact (.init input)))))

private theorem compileOp_alu_exec {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) {x : Data r} {v : ℕ}
    (hf : B.interp w f (x.regs ∘ args) = some v) (hv : Fits w v) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileAlu φ hArity subWidth off f d args)
      (emb base off slots door x) (emb base off slots door (x.set d v)) n := by
  let w' := targetWidth subWidth w
  have hv' : Fits w' v := by
    cases subWidth
    · exact hv
    · exact hv.mono (Nat.le_succ w)
  have hstep : ∀ (u : Data 3), (∀ i, u.regs (if i.val = 0 then r0 else r1) = x.regs (args i)) →
      ∃ n1 v1', n1 ≤ 3 ∧
        ExecBoundedExact w' (targetBound base slots L)
          (if subWidth && decide (B.ReadsWidth f) then
            .seq (.op (.alu f r0 fun i => if i.val = 0 then r0 else r1))
              (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
          else .op (.alu f r0 fun i => if i.val = 0 then r0 else r1))
          (embWith base off slots door (u.regs r0) (u.regs r1) x)
          (embWith base off slots door v v1' x) n1 := by
    intro u hu
    have hcomp : ((embWith base off slots door (u.regs r0) (u.regs r1) x).regs ∘
        fun i => if i.val = 0 then r0 else r1) = x.regs ∘ args := by
      funext i
      specialize hu i
      simp only [Function.comp_apply]
      split_ifs at hu ⊢ <;> exact hu
    by_cases hsw : subWidth = true ∧ B.ReadsWidth f
    · rcases hsw with ⟨rfl, hr⟩
      obtain ⟨hv_eq, hf'⟩ := hw rfl f (x.regs ∘ args) v hr hf
      have hwfit : Fits (w + 1) w := by simpa [w', targetWidth, hv_eq] using hv'
      rw [hv_eq]
      refine ⟨3, 1, le_rfl, ?_⟩
      have ha : ExecBoundedExact (w + 1) (targetBound base slots L)
          (.op (.alu f r0 fun i => if i.val = 0 then r0 else r1))
          (embWith base off slots door (u.regs r0) (u.regs r1) x)
          (embWith base off slots door (w + 1) (u.regs r1) x) 1 :=
        ExecBoundedExact.op (w := w + 1) (L := targetBound base slots L)
          (o := .alu f r0 fun i => if i.val = 0 then r0 else r1) trivial
          (by
            rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_self (w + 1)),
              set_embWith_r0])
      have hb : ExecBoundedExact (B := B) (w + 1) (targetBound base slots L) (.op (.const r1 1))
          (embWith base off slots door (w + 1) (u.regs r1) x)
          (embWith base off slots door (w + 1) 1 x) 1 := by
        simpa only [set_embWith_r1] using ebConst r1
          (embWith base off slots door (w + 1) (u.regs r1) x) (fits_one (Nat.succ_ne_zero w))
      have hc : ExecBoundedExact (w + 1) (targetBound base slots L) (.op (subOp φ r0 r0 r1))
          (embWith base off slots door (w + 1) 1 x)
          (embWith base off slots door w 1 x) 1 :=
        ExecBoundedExact.op (w := w + 1) (L := targetBound base slots L)
          (o := subOp φ r0 r0 r1) trivial
          (by
            have hs := eval_subOp φ r0 r0 r1 (embWith base off slots door (w + 1) 1 x)
              (by simp [embWith]) (by simpa [embWith] using hwfit)
            rw [set_embWith_r0] at hs
            simpa only [embWith, Matrix.cons_val_zero, Matrix.cons_val_one,
              Nat.add_sub_cancel] using hs)
      simpa [w', targetWidth, hr] using ha.seq (hb.seq hc)
    · have hflag : (subWidth && decide (B.ReadsWidth f)) = false := by
        cases subWidth <;> simp_all
      have hf' : B.interp w' f (x.regs ∘ args) = some v := by
        cases subWidth with
        | false => exact hf
        | true =>
          have hnr : ¬B.ReadsWidth f := fun hr => hsw ⟨rfl, hr⟩
          exact B.interp_mono_of_not_readsWidth f hnr (Nat.le_succ w) hf hv
      refine ⟨1, u.regs r1, by decide, ?_⟩
      rw [hflag]
      exact ExecBoundedExact.op (w := w') (L := targetBound base slots L)
        (o := .alu f r0 fun i => if i.val = 0 then r0 else r1) trivial
        (by
          rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits hv', set_embWith_r0])
  have finish {v1' : ℕ} : ExecBoundedExact w' (targetBound base slots L)
      (.seq (storeReg φ off d r0 r1) clearScratch)
      (embWith base off slots door v v1' x) (emb base off slots door (x.set d v)) 5 :=
    (storeReg_r0_execBoundedExact φ hlay x d).seq (clearScratch_execBoundedExact _)
  have hload : ∀ (k : ℕ) (hk : k ≤ 2) (as : Fin k → Fin r),
      ∃ n0 u0 u1, n0 ≤ 6 ∧
        ExecBoundedExact w' (targetBound base slots L) (loadAluArgs φ off k as)
          (emb base off slots door x) (embWith base off slots door u0 u1 x) n0 ∧
        ∀ i : Fin k, (if i.val = 0 then u0 else u1) = x.regs (as i) := by
    intro k hk as
    match k with
    | 0 => exact ⟨0, 0, 0, by decide, .skip, fun i => nomatch i⟩
    | 1 => exact ⟨3, x.regs (as 0), 0, by decide,
        loadReg_r0_execBoundedExact φ hlay x (as 0), fun i => by fin_cases i; rfl⟩
    | 2 => exact ⟨6, x.regs (as 0), x.regs (as 1), le_rfl,
        (loadReg_r0_execBoundedExact φ hlay x (as 0)).seq
          (loadReg_r1_execBoundedExact φ hlay x (as 1)),
        fun i => by fin_cases i <;> rfl⟩
  obtain ⟨n0, u0, u1, hn0, hl, hu⟩ := hload (B.Arity f) (hArity f) args
  obtain ⟨n1, v1', hn1, he1⟩ := hstep (embWith base off slots door u0 u1 x) fun i => by
    have := hu i; split_ifs at this ⊢ <;> exact this
  exact ⟨n0 + (n1 + 5), by simp only [dilation]; omega, hl.seq (he1.seq finish)⟩

theorem compileOp_execBoundedExact {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {o : Op B r} {x y : Data r} (hb : o.BoundedAccess L x) (ho : o.eval w x = some y) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileOp φ hArity subWidth off slots o)
      (emb base off slots door x) (emb base off slots door y) n := by
  let w' := targetWidth subWidth w
  have finish {d v v1' : ℕ} {hd : Fin r} :
      ExecBoundedExact (B := B) w' (targetBound base slots L)
        (.seq (storeReg φ off hd r0 r1) clearScratch)
        (embWith base off slots door v v1' x) (emb base off slots door (x.set hd v)) 5 :=
    (storeReg_r0_execBoundedExact φ hlay x hd).seq (clearScratch_execBoundedExact _)
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    have hv' : Fits w' v := by
      cases subWidth
      · exact hv
      · exact hv.mono (Nat.le_succ w)
    have hc : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.const r0 v))
        (emb base off slots door x) (embWith base off slots door v 0 x) 1 := by
      simpa only [emb, set_embWith_r0] using ebConst r0 (emb base off slots door x) hv'
    exact ⟨6, by decide, hc.seq (finish (d := 0))⟩
  | copy d s =>
    cases ho
    exact ⟨8, by decide, (loadReg_r0_execBoundedExact φ hlay x s).seq (finish (d := 0))⟩
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact compileOp_alu_exec φ (hArity := hArity) hw hlay f d args hf hv
  | load d a =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0)
    have hld : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.load r0 r0))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) v1' x)
        (embWith base off slots door (x.mem (x.regs a)) v1' x) 1 := by
      exact ExecBoundedExact.op (B := B) (w := w') (L := targetBound base slots L)
        (o := .load r0 r0)
        (x := embWith base off slots door (shiftAddr base slots (x.regs a)) v1' x)
        (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb)
        (by
          rw [Op.eval_load]
          simp only [embWith, embMem_shiftAddr, Matrix.cons_val_zero]
          exact congrArg some (set_embWith_r0 x))
    exact ⟨3 + (nt + (1 + 5)), by simp only [dilation]; omega,
      (loadReg_r0_execBoundedExact φ hlay x a).seq (ht.seq (hld.seq (finish (d := 0))))⟩
  | store a s =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0)
    have hl1 := loadReg_r1_execBoundedExact φ hlay x s (door := door)
      (v0 := shiftAddr base slots (x.regs a)) (v1 := v1')
    have hst : ExecBoundedExact (B := B) w' (targetBound base slots L) (.op (.store r0 r1))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s)
          (x.write (x.regs a) (x.regs s))) 1 := by
      simpa [embWith, Data.write, embMem_update_shiftAddr] using
        ExecBoundedExact.op (B := B) (w := w') (L := targetBound base slots L) (o := .store r0 r1)
          (x := embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
          (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb) rfl
    exact ⟨3 + (nt + (3 + (1 + 2))), by simp only [dilation] at hnt ⊢; omega,
      (loadReg_r0_execBoundedExact φ hlay x a).seq
        (ht.seq (hl1.seq (hst.seq (clearScratch_execBoundedExact _))))⟩

/-! ## §5. Structured deterministic execution lifting -/

/-- Lift a bounded exact structured execution to `Code B 3` with step dilation at most `14`. -/
theorem compileCode_execBoundedExact {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ∃ n' ≤ dilation * n, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ hArity subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) n' := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  suffices H : ∀ {c : Code B r} {x y : Data r} {n : ℕ}, ExecBoundedExact w L c x y n →
      (∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ hArity subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n') ∧
      (∀ t body, c = .loop t body →
        ∃ m', m' + 8 ≤ dilation * n ∧
          ExecBoundedExact w' L' (.loop (condOp t)
            (.seq clearScratch
              (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
            (embCond base off slots door t x) (embCond base off slots door t y) m') ∧
      (∀ t body, c = .loopUntil t body →
        ∃ m', m' + 8 ≤ dilation * n ∧
          ExecBoundedExact w' L' (.loopUntil (condOp t)
            (.seq clearScratch
              (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
            (embCond base off slots door t x) (embCond base off slots door t y) m') from (H h).1
  intro c x y n h
  induction h with
  | skip =>
    exact ⟨⟨0, le_rfl, .skip⟩, (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
  | op hb ho =>
    obtain ⟨n', hn', he⟩ := compileOp_execBoundedExact φ hw hlay (door := door) hb ho
    exact ⟨⟨n', by simpa using hn', he⟩, (fun _ _ hc => by simp at hc),
      (fun _ _ hc => by simp at hc)⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨n1, hn1, h1⟩ := ih1.1
    obtain ⟨n2, hn2, h2⟩ := ih2.1
    exact ⟨⟨n1 + n2, by simp only [dilation] at hn1 hn2 ⊢; omega, h1.seq h2⟩,
      (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
  | @branch_pos t p q a b n ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    refine ⟨⟨6 + (2 + n' + 1), by simp only [dilation] at hn' ⊢; omega, ?_⟩,
      (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
    exact (loadCond_execBoundedExact φ hlay t a).seq
      (.branch_pos ((condOp_holds base off slots door t a).mpr ht)
        ((clearScratch_execBoundedExact a).seq h'))
  | @branch_neg t p q a b n ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    refine ⟨⟨6 + (2 + n' + 2), by simp only [dilation] at hn' ⊢; omega, ?_⟩,
      (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
    exact (loadCond_execBoundedExact φ hlay t a).seq
      (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)
        ((clearScratch_execBoundedExact a).seq h'))
  | @loop_exit t body a ht =>
    have hinner : ExecBoundedExact w' L' (.loop (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (embCond base off slots door t a) (embCond base off slots door t a) 2 :=
      .loop_exit (mt (condOp_holds base off slots door t a).mp ht)
    refine ⟨⟨6 + (2 + 2), by decide,
      (loadCond_execBoundedExact φ hlay t a).seq (hinner.seq (clearScratch_execBoundedExact a))⟩,
      fun t' b' hc => ?_, (fun _ _ hc => by simp at hc)⟩
    cases hc
    exact ⟨2, by decide, hinner⟩
  | @loop_iter t body a b z n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.1 t body rfl
    have hbody := (clearScratch_execBoundedExact (B := B) (w' := w') (L' := L') (base := base)
        (off := off) (slots := slots) (door := door) (v0 := a.regs (condRegs t).1)
        (v1 := a.regs (condRegs t).2) a).seq
      (hb.seq (loadCond_execBoundedExact φ hlay t b))
    have hinner := ExecBoundedExact.loop_iter ((condOp_holds base off slots door t a).mpr ht)
      hbody hl
    refine ⟨⟨6 + (2 + (nb + 6) + ml + 2 + 2), by simp only [dilation] at hnb hml ⊢; omega,
      (loadCond_execBoundedExact φ hlay t a).seq (hinner.seq (clearScratch_execBoundedExact z))⟩,
      fun t' b' hc => ?_, (fun _ _ hc => by simp at hc)⟩
    cases hc
    exact ⟨2 + (nb + 6) + ml + 2, by simp only [dilation] at hnb hml ⊢; omega, hinner⟩
  | @loopUntil_exit t body a ht =>
    have hinner : ExecBoundedExact w' L' (.loopUntil (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (embCond base off slots door t a) (embCond base off slots door t a) 1 :=
      .loopUntil_exit ((condOp_holds base off slots door t a).mpr ht)
    refine ⟨⟨6 + (1 + 2), by decide,
      (loadCond_execBoundedExact φ hlay t a).seq (hinner.seq (clearScratch_execBoundedExact a))⟩,
      (fun _ _ hc => by simp at hc), fun t' b' hc => ?_⟩
    cases hc
    exact ⟨1, by decide, hinner⟩
  | @loopUntil_iter t body a b z n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.2 t body rfl
    have hbody := (clearScratch_execBoundedExact (B := B) (w' := w') (L' := L') (base := base)
        (off := off) (slots := slots) (door := door) (v0 := a.regs (condRegs t).1)
        (v1 := a.regs (condRegs t).2) a).seq
      (hb.seq (loadCond_execBoundedExact φ hlay t b))
    have hinner := ExecBoundedExact.loopUntil_iter
      (mt (condOp_holds base off slots door t a).mp ht) hbody hl
    refine ⟨⟨6 + (2 + (nb + 6) + ml + 2 + 2), by simp only [dilation] at hnb hml ⊢; omega,
      (loadCond_execBoundedExact φ hlay t a).seq (hinner.seq (clearScratch_execBoundedExact z))⟩,
      (fun _ _ hc => by simp at hc), fun t' b' hc => ?_⟩
    cases hc
    exact ⟨2 + (nb + 6) + ml + 2, by simp only [dilation] at hnb hml ⊢; omega, hinner⟩

/-- Lift a bounded structured execution within budget `T` to `Code B 3` within `14 * T`. -/
theorem compileCode_execBounded {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L T : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} (h : ExecBounded w L c x y T) :
    ExecBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ hArity subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨n', hn', he'⟩ := compileCode_execBoundedExact φ hw hlay he
  exact ⟨n', hn'.trans (Nat.mul_le_mul_left _ hn), he'⟩

/-- Every deterministic execution from `w`-bounded data automatically accesses addresses `< 2 ^ w`.
-/
theorem execBoundedExact_of_exec_bounded {w : ℕ} {c : Code B r} {x y : Data r} {n : ℕ}
    (hx : x.Bounded w) (h : Exec w c x y n) : ExecBoundedExact w (2 ^ w) c x y n := by
  induction h with
  | skip => exact .skip
  | @op op a b ho =>
    have hb : op.BoundedAccess (2 ^ w) a := by
      cases op with
      | const | copy | alu => trivial
      | load _ addr | store addr _ => exact hx.1 addr
    exact .op hb ho
  | seq h1 _ ih1 ih2 => exact (ih1 hx).seq (ih2 (h1.bounded hx))
  | branch_pos ht _ ih => exact .branch_pos ht (ih hx)
  | branch_neg ht _ ih => exact .branch_neg ht (ih hx)
  | loop_exit ht => exact .loop_exit ht
  | loop_iter ht h1 _ ih1 ih2 => exact .loop_iter ht (ih1 hx) (ih2 (h1.bounded hx))
  | loopUntil_exit ht => exact .loopUntil_exit ht
  | loopUntil_iter ht h1 _ ih1 ih2 => exact .loopUntil_iter ht (ih1 hx) (ih2 (h1.bounded hx))

/-- Unconditional deterministic structured lifting at word width `w + 1` (requiring no address
bound on the source run). -/
theorem compileCode_execWithin_succ_width {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w base off slots door T : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x y : Data r} (hx : x.Bounded w) (h : ExecWithin w c x y T) :
    ExecWithin (w + 1) (compileCode φ hArity true off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  exact (compileCode_execBounded φ (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots)
    ⟨n, hn, execBoundedExact_of_exec_bounded hx he⟩).toExecWithin

/-! ### Standalone structured execution theorems -/

/-- Run compiled `reduceCode` from `State.init input` on an `L`-bounded source execution. -/
theorem reduceCode_executes {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w) (hr : 1 ≤ r)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (targetWidth subWidth w) (reduceCode φ hArity subWidth c out)
        (.init input) (y.regs out) n' := by
  have hinit := (initBase_execBoundedExact φ input r
    (hlay.base_add_fits.of_le (by omega)) (L' := targetBound (input.length + 1) r L)).toExec
  obtain ⟨n', hn', hbody⟩ := compileCode_execBoundedExact φ hw hlay (door := 0) h
  have hout := (loadReg_r0_execBoundedExact φ hlay y out (door := 0) (v0 := 0) (v1 := 0)).toExec
  refine ⟨initBaseSteps + (n' + 3) + 1, by omega, ?_⟩
  exact (hinit.seq (hbody.toExec.seq hout)).executes r0

/-- No-headroom standalone corollary for structured code under contiguous `M`-bit memory
(`S * w ≤ M ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w`. -/
theorem reduceCode_executes_of_bitSpace {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w S M n : ℕ} (hr : 1 ≤ r) {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSM : S * w ≤ M) (hMw : M ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w S c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes w (reduceCode φ hArity false c out) (.init input) (y.regs out) n' :=
  reduceCode_executes φ (subWidth := false) (fun hc => by cases hc) hr
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSM hMw hw2 hrw) out h

/-- No-headroom standalone corollary for structured code at word width `w + 1` (assuming only
`InputFits w input`, `1 ≤ r`, and `r < 2 ^ w`). -/
theorem reduceCode_executes_succ_width {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w n : ℕ} (hw : WidthSuccSpec B w) (hr : 1 ≤ r) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {c : Code B r} {y : Data r} (out : Fin r)
    (h : Exec w c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (w + 1) (reduceCode φ hArity true c out) (.init input) (y.regs out) n' :=
  reduceCode_executes φ (subWidth := true) (fun _ => hw) hr
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) out
    (execBoundedExact_of_exec_bounded (Data.Bounded.init hfit) h)

/-! ## §6. Structured randomized execution lifting -/

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecRandBounded`. -/
theorem execRandBounded_of_execBoundedExact {w L n : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecBoundedExact w L c x y n) : ExecRandBounded w L c x (pure (y, n)) := by
  induction h with
  | skip => exact Cslib.Program.ExecRand.skip
  | @op op a b hb ho =>
    exact Cslib.Program.ExecRand.op (I := boundedInstructionSet w L B r)
      (evalRand := evalBoundedRandOp w L) (o := .inl op) (x := a) (m := pure b)
      (by simp [evalBoundedRandOp, boundedInstructionSet, hb, ho])
  | @seq c₁ c₂ a b z n₁ n₂ _ _ ih1 ih2 =>
    simpa using Cslib.Program.ExecRand.seq (m₂ := fun _ => pure (z, n₂)) ih1 fun _ hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact ih2
  | branch_pos ht _ ih => simpa using Cslib.Program.ExecRand.branch_pos ht ih
  | branch_neg ht _ ih => simpa using Cslib.Program.ExecRand.branch_neg ht ih
  | loop_exit ht => exact Cslib.Program.ExecRand.loop_exit ht
  | @loop_iter t body a b z n₁ n₂ ht _ _ ih1 ih2 =>
    simpa using Cslib.Program.ExecRand.loop_iter (ml := fun _ => pure (z, n₂)) ht ih1 fun _ hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact ih2
  | loopUntil_exit ht => exact Cslib.Program.ExecRand.loopUntil_exit ht
  | @loopUntil_iter t body a b z n₁ n₂ ht _ _ ih1 ih2 =>
    simpa using Cslib.Program.ExecRand.loopUntil_iter (ml := fun _ => pure (z, n₂)) ht ih1
      fun _ hz => by cases OracleComp.eq_of_mem_supportWith_pure hz; exact ih2

private theorem compileRand_execRandBounded {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (x : Data r)
    (dst src : Fin r) (hfit : Fits w (x.regs src)) :
    ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileRand φ off dst src) (emb base off slots door x)
      ((fun k => (emb base off slots door (x.set dst k.val), 9)) <$>
        ProbComp.unifFin (x.regs src)) := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  have hfit' : Fits w' (x.regs src) := by
    cases subWidth
    · exact hfit
    · exact hfit.mono (Nat.le_succ w)
  have h1 := execRandBounded_of_execBoundedExact (loadReg_r0_execBoundedExact φ hlay x src
    (door := door) (v0 := 0) (v1 := 0))
  have h2 : ExecRandBounded (B := B) w' L' (.rand r0 r0)
      (embWith base off slots door (x.regs src) 0 x)
      ((fun k => (embWith base off slots door k.val 0 x, 1)) <$>
        ProbComp.unifFin (x.regs src)) := by
    simpa [embWith, ← bind_pure_comp] using
      Cslib.Program.ExecRand.op (I := boundedInstructionSet w' L' B 3)
        (evalRand := evalBoundedRandOp w' L')
        (o := .inr (r0, r0)) (x := embWith base off slots door (x.regs src) 0 x)
        (m := (fun k => embWith base off slots door k.val 0 x) <$> ProbComp.unifFin (x.regs src))
        (by
          simp only [evalBoundedRandOp, evalGenericOp, embWith, Matrix.cons_val_zero, hfit',
            ↓reduceIte, Option.some.injEq]
          congr 1; funext k; exact set_embWith_r0 x)
  have htail (k : ℕ) := execRandBounded_of_execBoundedExact
    ((storeReg_r0_execBoundedExact φ hlay x dst (door := door) (v0 := k) (v1 := 0)).seq
      (clearScratch_execBoundedExact (x.set dst k)))
  let m23 : ProbComp (Data 3 × ℕ) :=
    do let z₁ ← (fun k => (embWith base off slots door k.val 0 x, 1)) <$>
          ProbComp.unifFin (x.regs src)
       let z₂ ← pure (emb base off slots door (x.set dst (z₁.1.regs r0)), 3 + 2)
       pure (z₂.1, z₁.2 + z₂.2)
  have h23 : ExecRandBounded (B := B) w' L'
      (.seq (.rand r0 r0) (.seq (storeReg φ off dst r0 r1) clearScratch))
      (embWith base off slots door (x.regs src) 0 x) m23 :=
    Cslib.Program.ExecRand.seq
      (m₂ := fun (z : Data 3) => pure (emb base off slots door (x.set dst (z.regs r0)), 3 + 2))
      h2 fun z hz => by
        obtain ⟨k, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
        exact htail k.val
  have hall : ExecRandBounded (B := B) w' L' (compileRand φ off dst src)
      (emb base off slots door x)
      (do let z₁ ← pure (embWith base off slots door (x.regs src) 0 x, 3)
          let z₂ ← m23
          pure (z₂.1, z₁.2 + z₂.2)) :=
    Cslib.Program.ExecRand.seq (I := boundedInstructionSet w' L' B 3)
      (evalRand := evalBoundedRandOp w' L')
      (c₂ := Code.seq (Code.rand r0 r0) (Code.seq (storeReg φ off dst r0 r1) clearScratch))
      (m₂ := fun _ => m23) h1 fun z hz => by
        cases OracleComp.eq_of_mem_supportWith_pure hz
        exact h23
  convert hall using 1
  simp [m23, map_eq_bind_pure_comp, bind_assoc, embWith]

/-- Lift a finite structured randomized execution `ExecRandBounded` to `Code B 3`. The compiled
oracle computation preserves the exact output-state computation tree (`Prod.fst <$> m' =
(emb ∘ Prod.fst) <$> m`, issuing identical random draws with zero overhead in randomness) and
scales expected execution time by at most `dilation = 14`. -/
private theorem compileCode_execRandBounded_full {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {subWidth : Bool} {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    let w' := targetWidth subWidth w
    let L' := targetBound base slots L
    let E := emb (r := r) base off slots door
    let EC (t : Cond r) := embCond (r := r) base off slots door t
    (∃ m', ExecRandBounded w' L' (compileCode φ hArity subWidth off slots c) (E x) m' ∧
      Prod.fst <$> m' = (E ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t body, c = .loop t body →
      ∃ m', ExecRandBounded w' L' (.loop (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t body, c = .loopUntil t body →
      ∃ m', ExecRandBounded w' L' (.loopUntil (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) := by
  classical
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  suffices H : ∀ {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)},
      ExecRandBounded w L c x m →
      (∃ m', ExecRandBounded w' L' (compileCode φ hArity subWidth off slots c) (E x) m' ∧
        Prod.fst <$> m' = (E ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
      (∀ t body, c = .loop t body →
        ∃ m', ExecRandBounded w' L' (.loop (condOp t)
          (.seq clearScratch
            (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
          (EC t x) m' ∧
          Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
          ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
            (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
      (∀ t body, c = .loopUntil t body →
        ∃ m', ExecRandBounded w' L' (.loopUntil (condOp t)
          (.seq clearScratch
            (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
          (EC t x) m' ∧
          Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
          ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
            (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) from H h
  have wrapLoop {t : Cond r} {loopC : Code B 3} {x : Data r} {m : ProbComp (Data r × ℕ)}
      {m' : ProbComp (Data 3 × ℕ)}
      (he : ExecRandBounded w' L' loopC (EC t x) m')
      (hfst : Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m)
      (hexp : ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) :
      ∃ m'', ExecRandBounded w' L' (.seq (loadCond φ off t) (.seq loopC clearScratch)) (E x) m'' ∧
        Prod.fst <$> m'' = (E ∘ Prod.fst) <$> m ∧
        ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
    have hpre := execRandBounded_of_execBoundedExact (loadCond_execBoundedExact φ hlay t x
      (door := door))
    have hpost (y : Data r) := execRandBounded_of_execBoundedExact
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := L') (base := base) (off := off)
        (slots := slots) (door := door) (v0 := y.regs (condRegs t).1)
        (v1 := y.regs (condRegs t).2) y)
    have h23 := Cslib.Program.ExecRand.seq (m₂ := fun z => pure (E (decode base off slots z), 2))
      he fun z hz => by
        have hz' : z.1 ∈ (Prod.fst <$> m').support :=
          OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
        rw [hfst, OracleComp.mem_supportWith_map_iff] at hz'
        rcases hz' with ⟨u, _, hu⟩
        rw [← hu]
        simp only [Function.comp_apply]
        rw [show decode base off slots (EC t u.1) = u.1 from decode_embWith hlay.off_add_le u.1]
        exact hpost u.1
    have hall := Cslib.Program.ExecRand.seq (m₂ := fun _ => do
        let z₁ ← m'; let z₂ ← pure (E (decode base off slots z₁.1), 2)
        pure (z₂.1, z₁.2 + z₂.2)) hpre fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz
      exact h23
    refine ⟨_, hall, ?_, ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at hfst ⊢
      have hfst' : (m' >>= fun a => pure a.1) = (m >>= fun a => pure (EC t a.1)) := hfst
      calc (m' >>= fun a => pure (E (decode base off slots a.1)))
          = (m' >>= fun a => pure a.1) >>= fun z => pure (E (decode base off slots z)) := by
              simp
        _ = (m >>= fun a => pure (EC t a.1)) >>= fun z => pure (E (decode base off slots z)) := by
              rw [hfst']
        _ = m >>= fun a => pure (E a.1) := by
              simp only [bind_assoc, pure_bind]
              congr 1; funext a
              exact congrArg (fun d => pure (E d)) (decode_embWith hlay.off_add_le a.1)
    · simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add,
        Nat.cast_ofNat]
      simp only [ProbComp.expect_add, ProbComp.expect_const]
      simpa only [dilation, Nat.cast_ofNat,
        show (6 : ℝ≥0∞) + (ProbComp.expect m' (fun a => (a.2 : ℝ≥0∞)) + 2) =
          ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 by ring] using hexp
  have seqLift {A B' : Data r → Data 3} (hA : ∀ x, decode base off slots (A x) = x)
      {c₁ c₂ : Code B 3} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
      {m₁' : ProbComp (Data 3 × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
      (h₁ : ExecRandBounded w' L' c₁ (E x) m₁')
      (hf₁ : Prod.fst <$> m₁' = (A ∘ Prod.fst) <$> m₁)
      (he₁ : ProbComp.expect m₁' (fun z => (z.2 : ℝ≥0∞)) + 0 ≤
        ProbComp.expect m₁' (fun z => (z.2 : ℝ≥0∞)))
      (ih₂ : ∀ z ∈ m₁.support, ∃ m₂', ExecRandBounded w' L' c₂ (A z.1) m₂' ∧
        Prod.fst <$> m₂' = (B' ∘ Prod.fst) <$> m₂ z.1 ∧
        ProbComp.expect m₂' (fun p => (p.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect (m₂ z.1) (fun p => (p.2 : ℝ≥0∞))) :
      ∃ m', ExecRandBounded w' L' (.seq c₁ c₂) (E x) m' ∧
        Prod.fst <$> m' = (B' ∘ Prod.fst) <$>
          (do let a ← m₁; let b ← m₂ a.1; pure (b.1, a.2 + b.2)) ∧
        ProbComp.expect m' (fun p => (p.2 : ℝ≥0∞)) ≤
          ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * ProbComp.expect m₁
              (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
    let _ := he₁
    let f2 (z : Data 3) : ProbComp (Data 3 × ℕ) :=
      if hmem : ∃ n0, (decode base off slots z, n0) ∈ m₁.support then
        (ih₂ _ hmem.choose_spec).choose
      else pure (z, 0)
    have hf2_spec (u : Data r × ℕ) (hu : u ∈ m₁.support) :
        ExecRandBounded w' L' c₂ (A u.1) (f2 (A u.1)) ∧
        Prod.fst <$> f2 (A u.1) = (B' ∘ Prod.fst) <$> m₂ u.1 ∧
        ProbComp.expect (f2 (A u.1)) (fun p => (p.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect (m₂ u.1) (fun p => (p.2 : ℝ≥0∞)) := by
      have hmem : ∃ n0, (decode base off slots (A u.1), n0) ∈ m₁.support := ⟨u.2, by rwa [hA]⟩
      simp only [f2, hmem, ↓reduceDIte]
      simpa only [hA] using (ih₂ _ hmem.choose_spec).choose_spec
    have hseq := Cslib.Program.ExecRand.seq h₁ fun z hz => by
      have hz' : z.1 ∈ (Prod.fst <$> m₁').support :=
        OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
      rw [hf₁, OracleComp.mem_supportWith_map_iff] at hz'
      rcases hz' with ⟨u, hu, hu_eq⟩
      rw [← hu_eq]
      exact (hf2_spec u hu).1
    refine ⟨_, hseq, ?_, ?_⟩
    · have hl : Prod.fst <$> (do let a ← m₁'; let b ← f2 a.1; pure (b.1, a.2 + b.2)) =
          (Prod.fst <$> m₁') >>= fun z => Prod.fst <$> f2 z := by
        simp [map_eq_bind_pure_comp, bind_assoc]
      have hr : (B' ∘ Prod.fst) <$> (do let a ← m₁; let b ← m₂ a.1; pure (b.1, a.2 + b.2)) =
          m₁ >>= fun a => (B' ∘ Prod.fst) <$> m₂ a.1 := by
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rw [hl, hr, hf₁, map_eq_bind_pure_comp, bind_assoc]
      refine OracleComp.bind_congr_on_support fun u hu => ?_
      simp only [pure_bind, Function.comp_def]
      exact (hf2_spec u hu).2.1
    · rw [ProbComp.expect_bind]
      simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
        ProbComp.expect_const]
      rw [← ProbComp.expect_mul_left]
      gcongr
      have h1 : ProbComp.expect m₁' (fun a => ProbComp.expect (f2 a.1) (fun p => (p.2 : ℝ≥0∞))) =
          ProbComp.expect (Prod.fst <$> m₁')
            (fun z => ProbComp.expect (f2 z) (fun p => (p.2 : ℝ≥0∞))) :=
        (ProbComp.expect_map (m := m₁') Prod.fst
          (fun z => ProbComp.expect (f2 z) (fun p => (p.2 : ℝ≥0∞)))).symm
      rw [h1, hf₁, ProbComp.expect_map]
      exact ProbComp.expect_mono_on_support fun u hu => (hf2_spec u hu).2.2
  have loopIter {t : Cond r} {loopC bodyC : Code B 3} {x : Data r}
      {mb : ProbComp (Data r × ℕ)} {mb' : ProbComp (Data 3 × ℕ)}
      {ml : Data r → ProbComp (Data r × ℕ)}
      (hbody : ExecRandBounded w' L' bodyC (E x) mb')
      (hfb : Prod.fst <$> mb' = (E ∘ Prod.fst) <$> mb)
      (heb : ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)))
      (ihl : ∀ z ∈ mb.support, ∃ ml', ExecRandBounded w' L' loopC (EC t z.1) ml' ∧
        Prod.fst <$> ml' = (EC t ∘ Prod.fst) <$> ml z.1 ∧
        ProbComp.expect ml' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect (ml z.1) (fun p => (p.2 : ℝ≥0∞)))
      (hmk : ∀ (mB' : ProbComp (Data 3 × ℕ)) (mL' : Data 3 → ProbComp (Data 3 × ℕ)),
        ExecRandBounded w' L' (.seq clearScratch (.seq bodyC (loadCond φ off t))) (EC t x) mB' →
        (∀ z ∈ mB'.support, ExecRandBounded w' L' loopC z.1 (mL' z.1)) →
        ExecRandBounded w' L' loopC (EC t x)
          (do let z₁ ← mB'; let z₂ ← mL' z₁.1; pure (z₂.1, z₁.2 + z₂.2 + 2))) :
      ∃ m', ExecRandBounded w' L' loopC (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$>
          (do let z₁ ← mb; let z₂ ← ml z₁.1; pure (z₂.1, z₁.2 + z₂.2 + 2)) ∧
        ProbComp.expect m' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect
            (do let z₁ ← mb; let z₂ ← ml z₁.1; pure (z₂.1, z₁.2 + z₂.2 + 2))
            (fun p => (p.2 : ℝ≥0∞)) := by
    have hclr := execRandBounded_of_execBoundedExact
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := L') (base := base) (off := off)
        (slots := slots) (door := door) (v0 := x.regs (condRegs t).1)
        (v1 := x.regs (condRegs t).2) x)
    have hld := Cslib.Program.ExecRand.seq
      (m₂ := fun z => pure (EC t (decode base off slots z), 6)) hbody fun z hz => by
        have hz' : z.1 ∈ (Prod.fst <$> mb').support :=
          OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
        rw [hfb, OracleComp.mem_supportWith_map_iff] at hz'
        rcases hz' with ⟨u, _, hu_eq⟩
        rw [← hu_eq]
        simp only [Function.comp_apply, E, decode_emb hlay.off_add_le]
        exact execRandBounded_of_execBoundedExact (loadCond_execBoundedExact φ hlay t u.1)
    let mB' : ProbComp (Data 3 × ℕ) :=
      do let z₁ ← pure (E x, 2)
         let z₂ ← (do let a ← mb'; let b ← pure (EC t (decode base off slots a.1), 6)
                      pure (b.1, a.2 + b.2))
         pure (z₂.1, z₁.2 + z₂.2)
    have hfullB : ExecRandBounded w' L' (.seq clearScratch (.seq bodyC (loadCond φ off t)))
        (EC t x) mB' :=
      Cslib.Program.ExecRand.seq (c₂ := .seq bodyC (loadCond φ off t))
        (m₂ := fun _ => do
          let a ← mb'
          let b ← pure (EC t (decode base off slots a.1), 6)
          pure (b.1, a.2 + b.2))
        hclr fun z hz => by
          cases OracleComp.eq_of_mem_supportWith_pure hz; exact hld
    have hfmB : Prod.fst <$> mB' = (EC t ∘ Prod.fst) <$> mb := by
      simp only [mB', map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at hfb ⊢
      have hfb' : (mb' >>= fun a => pure a.1) = (mb >>= fun a => pure (E a.1)) := hfb
      calc (mb' >>= fun a => pure (EC t (decode base off slots a.1)))
          = (mb' >>= fun a => pure a.1) >>= fun z => pure (EC t (decode base off slots z)) := by
              simp
        _ = (mb >>= fun a => pure (E a.1)) >>= fun z => pure (EC t (decode base off slots z)) := by
              rw [hfb']
        _ = mb >>= fun a => pure (EC t a.1) := by
              simp only [bind_assoc, pure_bind]
              congr 1; funext a
              exact congrArg (fun d => pure (EC t d)) (decode_emb hlay.off_add_le a.1)
    let fL (z : Data 3) : ProbComp (Data 3 × ℕ) :=
      if hmem : ∃ n0, (decode base off slots z, n0) ∈ mb.support then
        (ihl _ hmem.choose_spec).choose
      else pure (z, 0)
    have hfL_spec (u : Data r × ℕ) (hu : u ∈ mb.support) :
        ExecRandBounded w' L' loopC (EC t u.1) (fL (EC t u.1)) ∧
        Prod.fst <$> fL (EC t u.1) = (EC t ∘ Prod.fst) <$> ml u.1 ∧
        ProbComp.expect (fL (EC t u.1)) (fun p => (p.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect (ml u.1) (fun p => (p.2 : ℝ≥0∞)) := by
      have hdec : decode base off slots (EC t u.1) = u.1 := decode_embWith hlay.off_add_le u.1
      have hmem : ∃ n0, (decode base off slots (EC t u.1), n0) ∈ mb.support :=
        ⟨u.2, by rwa [hdec]⟩
      simp only [fL, hmem, ↓reduceDIte]
      have hs := (ihl _ hmem.choose_spec).choose_spec
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hdec] using hs.1
      · simpa only [hdec] using hs.2.1
      · have hle : ProbComp.expect (ihl _ hmem.choose_spec).choose (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
            (dilation : ℝ≥0∞) * ProbComp.expect (ml u.1) (fun p => (p.2 : ℝ≥0∞)) := by
          simpa only [hdec] using hs.2.2
        exact le_trans le_self_add hle
    have hres := hmk mB' fL hfullB fun z hz => by
      have hz' : z.1 ∈ (Prod.fst <$> mB').support :=
        OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
      rw [hfmB, OracleComp.mem_supportWith_map_iff] at hz'
      rcases hz' with ⟨u, hu, hu_eq⟩
      rw [← hu_eq]
      exact (hfL_spec u hu).1
    refine ⟨_, hres, ?_, ?_⟩
    · have hl : Prod.fst <$> (do let a ← mB'; let b ← fL a.1; pure (b.1, a.2 + b.2 + 2)) =
          (Prod.fst <$> mB') >>= fun z => Prod.fst <$> fL z := by
        simp [map_eq_bind_pure_comp, bind_assoc]
      have hr : (EC t ∘ Prod.fst) <$>
          (do let a ← mb; let b ← ml a.1; pure (b.1, a.2 + b.2 + 2)) =
          mb >>= fun a => (EC t ∘ Prod.fst) <$> ml a.1 := by
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rw [hl, hr, hfmB, map_eq_bind_pure_comp, bind_assoc]
      refine OracleComp.bind_congr_on_support fun u hu => ?_
      simp only [pure_bind, Function.comp_def]
      exact (hfL_spec u hu).2.1
    · have hexB : ProbComp.expect mB' (fun p => (p.2 : ℝ≥0∞)) =
          ProbComp.expect mb' (fun p => (p.2 : ℝ≥0∞)) + 8 := by
        simp only [mB', pure_bind, ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add,
          Nat.cast_ofNat]
        rw [show (fun a : Data 3 × ℕ => (2 : ℝ≥0∞) + ((a.2 : ℝ≥0∞) + 6)) =
            (fun a : Data 3 × ℕ => (a.2 : ℝ≥0∞) + (8 : ℝ≥0∞)) from by funext a; ring,
          ProbComp.expect_add, ProbComp.expect_const]
      have hexL : ProbComp.expect mB'
          (fun a => ProbComp.expect (fL a.1) (fun p => (p.2 : ℝ≥0∞))) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect mb
            (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) := by
        rw [(ProbComp.expect_map (m := mB') Prod.fst
          (fun z => ProbComp.expect (fL z) (fun p => (p.2 : ℝ≥0∞)))).symm,
          hfmB, ProbComp.expect_map, ← ProbComp.expect_mul_left]
        exact ProbComp.expect_mono_on_support fun u hu => (hfL_spec u hu).2.2
      simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, Nat.cast_ofNat]
      simp only [ProbComp.expect_add, ProbComp.expect_const]
      rw [hexB]
      ring_nf
      calc 18 + ProbComp.expect mb' (fun p => (p.2 : ℝ≥0∞)) +
            ProbComp.expect mB' (fun a => ProbComp.expect (fL a.1) (fun p => (p.2 : ℝ≥0∞)))
          ≤ (dilation : ℝ≥0∞) * 2 +
            (dilation : ℝ≥0∞) * ProbComp.expect mb (fun p => (p.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * ProbComp.expect mb
              (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) := by
              gcongr; norm_num [dilation]
        _ = _ := by ring
  intro c x m h
  induction h with
  | skip =>
    exact ⟨⟨pure (E _, 0), Cslib.Program.ExecRand.skip, by simp, by simp⟩,
      (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
  | @op op a y hb he =>
    obtain ⟨n', hn', he'⟩ := compileOp_execBoundedExact φ hw hlay (door := door) hb he
    exact ⟨⟨pure (E y, n'), execRandBounded_of_execBoundedExact he', by simp, by
        simpa using Nat.cast_le (α := ℝ≥0∞).mpr hn'⟩,
      (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
  | @rand dst src a hfit =>
    refine ⟨⟨_, compileRand_execRandBounded φ hlay (door := door) a dst src hfit, ?_, ?_⟩,
      (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
    · simp [map_eq_bind_pure_comp, bind_assoc, E]
    · simp only [ProbComp.expect_map, ProbComp.expect_bind, ProbComp.expect_pure,
        Nat.cast_ofNat, Nat.cast_one, ProbComp.expect_const, mul_one]
      norm_num [dilation]
  | @seq c₁ c₂ a m₁ m₂ _ _ ih1 ih2 =>
    obtain ⟨m₁', hm₁', hf₁, he₁⟩ := ih1.1
    obtain ⟨m', hm', hf', he'⟩ := seqLift (decode_emb hlay.off_add_le) hm₁' hf₁ (by simp)
      (fun z hz => (ih2 z hz).1)
    refine ⟨⟨m', hm', hf', ?_⟩, (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
    rw [ProbComp.expect_bind]
    simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
      ProbComp.expect_const, mul_add]
    exact le_trans he' (add_le_add he₁ le_rfl)
  | @branch_pos t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    have hpre := execRandBounded_of_execBoundedExact (loadCond_execBoundedExact φ hlay t a
      (door := door))
    have hclr := execRandBounded_of_execBoundedExact
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := L') (base := base) (off := off)
        (slots := slots) (door := door) (v0 := a.regs (condRegs t).1)
        (v1 := a.regs (condRegs t).2) a)
    have hbr := Cslib.Program.ExecRand.branch_pos
      (neg := .seq clearScratch (compileCode φ hArity subWidth off slots q))
      ((condOp_holds base off slots door t a).mpr ht)
      (Cslib.Program.ExecRand.seq (c₂ := compileCode φ hArity subWidth off slots p)
        (m₂ := fun _ => m0') hclr fun z hz => by
        cases OracleComp.eq_of_mem_supportWith_pure hz; exact hm0')
    have hall := Cslib.Program.ExecRand.seq
      (c₂ := .branch (condOp t)
        (.seq clearScratch (compileCode φ hArity subWidth off slots p))
        (.seq clearScratch (compileCode φ hArity subWidth off slots q)))
      (m₂ := fun _ => _) hpre fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact hbr
    refine ⟨⟨_, hall, ?_, ?_⟩, (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
    · simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using hf0
    · simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_map, ProbComp.expect_pure,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ProbComp.expect_add, ProbComp.expect_const]
      calc (6 : ℝ≥0∞) + ((2 + ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞))) + 1)
          = ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) + 9 := by ring
        _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * 1 := by gcongr; norm_num [dilation]
        _ = (dilation : ℝ≥0∞) * (ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) + 1) := by ring
  | @branch_neg t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    have hpre := execRandBounded_of_execBoundedExact (loadCond_execBoundedExact φ hlay t a
      (door := door))
    have hclr := execRandBounded_of_execBoundedExact
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := L') (base := base) (off := off)
        (slots := slots) (door := door) (v0 := a.regs (condRegs t).1)
        (v1 := a.regs (condRegs t).2) a)
    have hbr := Cslib.Program.ExecRand.branch_neg
      (pos := .seq clearScratch (compileCode φ hArity subWidth off slots p))
      (mt (condOp_holds base off slots door t a).mp ht)
      (Cslib.Program.ExecRand.seq (c₂ := compileCode φ hArity subWidth off slots q)
        (m₂ := fun _ => m0') hclr fun z hz => by
        cases OracleComp.eq_of_mem_supportWith_pure hz; exact hm0')
    have hall := Cslib.Program.ExecRand.seq
      (c₂ := .branch (condOp t)
        (.seq clearScratch (compileCode φ hArity subWidth off slots p))
        (.seq clearScratch (compileCode φ hArity subWidth off slots q)))
      (m₂ := fun _ => _) hpre fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact hbr
    refine ⟨⟨_, hall, ?_, ?_⟩, (fun _ _ hc => by simp at hc), (fun _ _ hc => by simp at hc)⟩
    · simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using hf0
    · simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_map, ProbComp.expect_pure,
        Nat.cast_add, Nat.cast_ofNat, ProbComp.expect_add,
        ProbComp.expect_const]
      calc (6 : ℝ≥0∞) + ((2 + ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞))) + 2)
          = ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) + 10 := by ring
        _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * 2 := by gcongr; norm_num [dilation]
        _ = (dilation : ℝ≥0∞) * (ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) + 2) := by ring
  | @loop_exit t body a ht =>
    have hinner : ExecRandBounded w' L' (.loop (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (EC t a) (pure (EC t a, 2)) :=
      Cslib.Program.ExecRand.loop_exit (mt (condOp_holds base off slots door t a).mp ht)
    have hexp : ProbComp.expect (pure (EC t a, (2 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (pure (a, (2 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) := by
      simp [dilation]; norm_num
    exact ⟨wrapLoop hinner (by simp) hexp,
      fun t' b' hc => by cases hc; exact ⟨_, hinner, by simp, hexp⟩,
      (fun _ _ hc => by simp at hc)⟩
  | @loop_iter t body a mb ml ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := loopIter hmb' hfb heb (fun z hz => (ihl z hz).2.1 t body rfl)
      (fun _ _ hB hL => Cslib.Program.ExecRand.loop_iter
        ((condOp_holds base off slots door t a).mpr ht) hB hL)
    exact ⟨wrapLoop hm' hf' he',
      fun t' b' hc => by cases hc; exact ⟨m', hm', hf', he'⟩,
      (fun _ _ hc => by simp at hc)⟩
  | @loopUntil_exit t body a ht =>
    have hinner : ExecRandBounded w' L' (.loopUntil (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (EC t a) (pure (EC t a, 1)) :=
      Cslib.Program.ExecRand.loopUntil_exit ((condOp_holds base off slots door t a).mpr ht)
    have hexp : ProbComp.expect (pure (EC t a, (1 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (pure (a, (1 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) := by
      simp [dilation]; norm_num
    exact ⟨wrapLoop hinner (by simp) hexp,
      (fun _ _ hc => by simp at hc),
      fun t' b' hc => by cases hc; exact ⟨_, hinner, by simp, hexp⟩⟩
  | @loopUntil_iter t body a mb ml ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := loopIter hmb' hfb heb (fun z hz => (ihl z hz).2.2 t body rfl)
      (fun _ _ hB hL => Cslib.Program.ExecRand.loopUntil_iter
        (mt (condOp_holds base off slots door t a).mp ht) hB hL)
    exact ⟨wrapLoop hm' hf' he',
      (fun _ _ hc => by simp at hc),
      fun t' b' hc => by cases hc; exact ⟨m', hm', hf', he'⟩⟩

/-- Lift a finite structured randomized execution `ExecRandBounded` to `Code B 3`. The compiled
oracle computation preserves the exact output-state computation tree (`Prod.fst <$> m' =
(emb ∘ Prod.fst) <$> m`, issuing identical random draws with zero overhead in randomness) and
scales expected execution time by at most `dilation = 14`. -/
theorem compileCode_execRandBounded {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ hArity subWidth off slots c) (emb base off slots door x) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) :=
  (compileCode_execRandBounded_full φ hw hlay h).1

private theorem execRandBounded_toExecRand {w L : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) : ExecRand w c x m := by
  induction h with
  | skip => exact Cslib.Program.ExecRand.skip
  | @op op a y _ hy => exact ExecRand.op hy
  | @rand dst src a hfit => exact ExecRand.rand hfit
  | seq _ _ ih1 ih2 => exact ExecRand.seq ih1 ih2
  | branch_pos ht _ ih => exact ExecRand.branch_pos ht ih
  | branch_neg ht _ ih => exact ExecRand.branch_neg ht ih
  | loop_exit ht => exact Cslib.Program.ExecRand.loop_exit ht
  | loop_iter ht _ _ ih1 ih2 => exact Cslib.Program.ExecRand.loop_iter ht ih1 ih2
  | loopUntil_exit ht => exact Cslib.Program.ExecRand.loopUntil_exit ht
  | loopUntil_iter ht _ _ ih1 ih2 => exact Cslib.Program.ExecRand.loopUntil_iter ht ih1 ih2

private theorem execRandBounded_of_inv {w L : ℕ} (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (hx : Inv x) (h : ExecRand w c x m) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, Inv z.1 := by
  induction h with
  | skip =>
    exact ⟨Cslib.Program.ExecRand.skip, fun _ hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact hx⟩
  | @op op a y hy =>
    obtain ⟨hb, hyi⟩ := hOp op a y hx hy
    exact ⟨Cslib.Program.ExecRand.op (I := boundedInstructionSet w L B r)
        (evalRand := evalBoundedRandOp w L) (o := .inl op) (x := a) (m := pure y)
        (by simp [evalBoundedRandOp, boundedInstructionSet, hb, hy]),
      fun _ hz => by cases OracleComp.eq_of_mem_supportWith_pure hz; exact hyi⟩
  | @rand dst src a hfit =>
    refine ⟨Cslib.Program.ExecRand.op (I := boundedInstructionSet w L B r)
        (evalRand := evalBoundedRandOp w L) (o := .inr (dst, src)) (x := a)
        (m := (fun k : Fin (a.regs src + 1) => a.set dst k.val) <$> ProbComp.unifFin (a.regs src))
        (by simp [evalBoundedRandOp, evalGenericOp, hfit]), fun z hz => ?_⟩
    obtain ⟨k, _, hk⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    cases OracleComp.eq_of_mem_supportWith_pure hk
    exact hRand a dst src k.val hx (Nat.lt_succ_iff.mp k.isLt)
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.seq h1 fun z hz => (ih2 z hz (hi1 z hz)).1, fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb
  | branch_pos ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_pos ht h1, fun z hz => by
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz; exact hi1 u hu⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_neg ht h1, fun z hz => by
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz; exact hi1 u hu⟩
  | loop_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loop_exit ht, fun _ hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact hx⟩
  | loop_iter ht _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.loop_iter ht h1 fun z hz => (ih2 z hz (hi1 z hz)).1,
      fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb
  | loopUntil_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loopUntil_exit ht, fun _ hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact hx⟩
  | loopUntil_iter ht _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.loopUntil_iter ht h1 fun z hz => (ih2 z hz (hi1 z hz)).1,
      fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb

private theorem loopIterPMF_emb {t : Cond r} {E' : Data r → Data 3}
    (hcond : ∀ z, (condOp t).Holds (E' z) ↔ t.Holds z) (μ : Data r → PMF (Data r))
    (μ' : Data 3 → PMF (Data 3)) (hμ : ∀ z, μ' (E' z) = (μ z).map E') (k : ℕ) (x : Data r) :
    loopIterPMF (condOp t) μ' k (E' x) = (loopIterPMF t μ k x).map E' := by
  induction k generalizing x with
  | zero => simp [loopIterPMF_zero, PMF.pure_map]
  | succ k ih =>
    by_cases hc : t.Holds x
    · rw [loopIterPMF_succ, loopIterPMF_succ, loopStepPMF_of_holds ((hcond x).mpr hc),
        loopStepPMF_of_holds hc, hμ x, PMF.bind_map, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => ih y
    · rw [loopIterPMF_succ, loopIterPMF_succ, loopStepPMF_of_not_holds (mt (hcond x).mp hc),
        loopStepPMF_of_not_holds hc]
      simpa only [PMF.pure_bind] using ih x

private theorem tsum_pmfPure {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    ∑' z, PMF.pure a z * f z = f a := by
  simp [PMF.pure_apply]

/-- `ExecCodeDistBounded w L c x μ T`: access-bounded analogue of `ExecCodeDist` requiring every
load and store inside its base `ExecRandBounded w L` leaves to address memory strictly below `L`.
Unlike a global invariant over every `Op B r`, this stays non-vacuous at the same word width `w`
when `L < 2 ^ w` and registers hold arbitrary `w`-bit values. -/
inductive ExecCodeDistBounded {B : Basis} {r : ℕ} (w L : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop where
  | of_execRandBounded {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} :
      ExecRandBounded w L c x m →
      ExecCodeDistBounded w L c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞))
  | mono {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞} :
      ExecCodeDistBounded w L c x μ T → T ≤ T' → ExecCodeDistBounded w L c x μ T'
  | seq {c₁ c₂ : Code B r} {x : Data r} {μ₁ : PMF (Data r)}
      {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞} :
      ExecCodeDistBounded w L c₁ x μ₁ T₁ →
      (∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y)) →
      ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y)
  | branch_pos {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞} :
      cond.Holds x → ExecCodeDistBounded w L pos x μ T →
      ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 1)
  | branch_neg {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞} :
      ¬cond.Holds x → ExecCodeDistBounded w L neg x μ T →
      ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 2)
  | loop_iter {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞} :
      cond.Holds x →
      ExecCodeDistBounded w L body x μb Tb →
      (∀ y ∈ μb.support, ExecCodeDistBounded w L (.loop cond body) y (μl y) (Tl y)) →
      ExecCodeDistBounded w L (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y)
  | loop_geometric {cond : Cond r} {body : Code B r}
      (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : Data r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z)) →
      (∀ z, I z → cond.Holds z → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, LoopStateInv cond I Q y) →
      (∀ z, I z → cond.Holds z →
        p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y}) →
      LoopStateInv cond I Q x →
      ExecCodeDistBounded w L (.loop cond body) x (loopExitPMF cond μ_body x)
        ((B_body + 2) / p_exit + 2)

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem ExecCodeDistBounded.toExecCodeDist {B : Basis} {r w L : ℕ} {c : Code B r} {x : Data r}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDist w c x μ T := by
  induction h with
  | of_execRandBounded hm => exact .of_execRand (execRandBounded_toExecRand hm)
  | mono _ hle ih => exact .mono ih hle
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ih1 ih2 => exact .loop_iter hc ih1 ih2
  | loop_geometric I Q hp hpt _ hB hinv hpx hx ih =>
    exact .loop_geometric I Q hp hpt ih hB hinv hpx hx

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecCodeDistBounded`. -/
theorem ExecCodeDistBounded.of_execBoundedExact {B : Basis} {r w L : ℕ} {c : Code B r}
    {x y : Data r} {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ExecCodeDistBounded w L c x (PMF.pure y) (n : ℝ≥0∞) := by
  have hr := ExecCodeDistBounded.of_execRandBounded (execRandBounded_of_execBoundedExact h)
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using hr

/-- Lift an access-bounded compositional distributional execution `ExecCodeDistBounded` (including
unbounded geometric loops, non-vacuously at any `L ≤ 2 ^ w`) to `Code B 3` with expected-time
dilation at most `dilation = 14`. -/
theorem compileCode_execCodeDistBounded {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDist (targetWidth subWidth w) (compileCode φ hArity subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) := by
  classical
  let w' := targetWidth subWidth w
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  let Inv : Data r → Prop := fun _ => True
  have hE_inj : Function.Injective E := emb_injective hlay.off_add_le
  have hEC_inj (t : Cond r) : Function.Injective (EC t) := embWith_injective hlay.off_add_le _ _
  suffices H : ∀ {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞},
      ExecCodeDistBounded w L c x μ T → Inv x →
      (ExecCodeDist w' (compileCode φ hArity subWidth off slots c) (E x) (μ.map E)
          ((dilation : ℝ≥0∞) * T) ∧ ∀ y ∈ μ.support, Inv y) ∧
      (∀ t body, c = .loop t body →
        ∃ T', T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
          ExecCodeDist w' (.loop (condOp t)
            (.seq clearScratch
              (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
            (EC t x) (μ.map (EC t)) T') from (H h trivial).1.1
  have wrapLoopD {t : Cond r} {loopC : Code B 3} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞}
      (he : ExecCodeDist w' loopC (EC t x) (μ.map (EC t)) T')
      (hle : T' + 8 ≤ (dilation : ℝ≥0∞) * T) :
      ExecCodeDist w' (.seq (loadCond φ off t) (.seq loopC clearScratch)) (E x) (μ.map E)
        ((dilation : ℝ≥0∞) * T) := by
    have hpre := ExecCodeDist.of_exec (loadCond_execBoundedExact φ hlay t x (door := door)).toExec
    have h23 : ExecCodeDist w' (.seq loopC clearScratch) (EC t x)
        ((μ.map (EC t)).bind fun z => PMF.pure (E (decode base off slots z)))
        (T' + ∑' z, (μ.map (EC t)) z * (2 : ℝ≥0∞)) :=
      ExecCodeDist.seq he fun z hz => by
        rw [PMF.mem_support_map_iff] at hz
        rcases hz with ⟨y, _, rfl⟩
        rw [show decode base off slots (EC t y) = y from decode_embWith hlay.off_add_le y]
        exact ExecCodeDist.of_exec (clearScratch_execBoundedExact (B := B) (w' := w')
          (L' := targetBound base slots L) (base := base) (off := off) (slots := slots)
          (door := door) (v0 := y.regs (condRegs t).1) (v1 := y.regs (condRegs t).2) y).toExec
    have hseq := ExecCodeDist.seq (c₂ := .seq loopC clearScratch)
      (μ₂ := fun _ => (μ.map (EC t)).bind fun z => PMF.pure (E (decode base off slots z)))
      (T₂ := fun _ => T' + ∑' z, (μ.map (EC t)) z * (2 : ℝ≥0∞)) hpre fun z hz => by
      cases (PMF.mem_support_pure_iff _ _).mp hz; exact h23
    refine hseq.congr_dist ?_ ?_
    · rw [PMF.pure_bind, PMF.bind_map]
      congr 1; funext y; exact congrArg (fun d => PMF.pure (E d)) (decode_embWith hlay.off_add_le y)
    · simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_ofNat]
      rw [← add_assoc, add_comm (6 : ℝ≥0∞), add_assoc]
      exact (add_le_add_right (by norm_num) T').trans hle
  intro c x μ T h hx
  induction h with
  | @of_execRandBounded c0 a m hmb =>
    have hi : ∀ z ∈ m.support, Inv z.1 := fun _ _ => trivial
    obtain ⟨⟨m', hm', hfst, hexp⟩, hmloop, _⟩ :=
      compileCode_execRandBounded_full φ hw hlay (door := door) hmb
    have hd : ExecCodeDist w' (compileCode φ hArity subWidth off slots c0) (E a)
        (Prod.fst <$> m').eval (ProbComp.expect m' fun z => (z.2 : ℝ≥0∞)) :=
      .of_execRand (execRandBounded_toExecRand hm')
    have hμeq : (Prod.fst <$> m').eval = (Prod.fst <$> m).eval.map E := by
      rw [hfst, ← ProbComp.eval_map]; simp [E, map_eq_bind_pure_comp, bind_assoc]
    have hsupp : ∀ y ∈ (Prod.fst <$> m).eval.support, Inv y := fun y hy => by
      rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hy
      rcases hy with ⟨z, hz, rfl⟩; exact hi z hz
    refine ⟨⟨hd.congr_dist hμeq hexp, hsupp⟩, fun t body hc => ?_⟩
    obtain ⟨ml', hml', hfl, hel⟩ := hmloop t body hc
    refine ⟨ProbComp.expect ml' fun z => (z.2 : ℝ≥0∞), hel, ?_⟩
    have hμl : (Prod.fst <$> ml').eval = (Prod.fst <$> m).eval.map (EC t) := by
      rw [hfl, ← ProbComp.eval_map]; simp [EC, map_eq_bind_pure_comp, bind_assoc]
    exact hμl ▸ ExecCodeDist.of_execRand (execRandBounded_toExecRand hml')
  | mono _ hle ih =>
    obtain ⟨⟨hd, hi⟩, hl⟩ := ih hx
    exact ⟨⟨hd.mono (mul_le_mul_right hle _), hi⟩, fun t body hc =>
      let ⟨T', hT', hd'⟩ := hl t body hc
      ⟨T', hT'.trans (mul_le_mul_right hle _), hd'⟩⟩
  | @seq c₁ c₂ a μ₁ μ₂ T₁ T₂ _ _ ih1 ih2 =>
    obtain ⟨⟨hd1, hi1⟩, _⟩ := ih1 hx
    let μ₂' := Function.extend E (fun y => (μ₂ y).map E) PMF.pure
    let T₂' := Function.extend E (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    have hd := ExecCodeDist.seq (μ₂ := μ₂') (T₂ := T₂') hd1 fun z hz => by
      rw [PMF.mem_support_map_iff] at hz
      rcases hz with ⟨y, hy, rfl⟩
      simp only [μ₂', T₂', hE_inj.extend_apply]
      exact (ih2 y hy (hi1 y hy)).1.1
    refine ⟨⟨hd.congr_dist ?_ ?_, fun z hz => ?_⟩, (fun _ _ hc => by simp at hc)⟩
    · rw [PMF.map_bind, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => by
        simp only [Function.comp_apply, μ₂', hE_inj.extend_apply]
    · rw [mul_add, ← ENNReal.tsum_mul_left, PMF.tsum_map_mul]
      refine add_le_add_right (tsum_le_tsum fun y => ?_) _
      change μ₁ y * T₂' (E y) ≤ (dilation : ℝ≥0∞) * (μ₁ y * T₂ y)
      simp only [T₂', hE_inj.extend_apply, mul_left_comm]
      exact le_rfl
    · rw [PMF.mem_support_bind_iff] at hz
      rcases hz with ⟨y, hy, hzy⟩; exact (ih2 y hy (hi1 y hy)).1.2 z hzy
  | @branch_pos t p q a μ0 T0 ht _ ih =>
    obtain ⟨⟨hd, hi⟩, _⟩ := ih hx
    have hpre := ExecCodeDist.of_exec (loadCond_execBoundedExact φ hlay t a (door := door)).toExec
    have hclr := ExecCodeDist.of_exec (clearScratch_execBoundedExact (B := B) (w' := w')
      (L' := targetBound base slots L) (base := base) (off := off) (slots := slots) (door := door)
      (v0 := a.regs (condRegs t).1) (v1 := a.regs (condRegs t).2) a).toExec
    have hbody : ExecCodeDist w' (.seq clearScratch (compileCode φ hArity subWidth off slots p))
        (EC t a) (μ0.map E) (2 + (dilation : ℝ≥0∞) * T0) :=
      (ExecCodeDist.seq (c₂ := compileCode φ hArity subWidth off slots p)
        (μ₂ := fun _ => μ0.map E) (T₂ := fun _ => (dilation : ℝ≥0∞) * T0) hclr fun z hz => by
        cases (PMF.mem_support_pure_iff _ _).mp hz; exact hd).congr_dist (by simp)
        (by simp only [tsum_pmfPure, Nat.cast_ofNat, le_refl])
    have hbr := ExecCodeDist.branch_pos (neg := .seq clearScratch
      (compileCode φ hArity subWidth off slots q))
      ((condOp_holds base off slots door t a).mpr ht) hbody
    have hall := ExecCodeDist.seq (c₂ := .branch (condOp t)
        (.seq clearScratch (compileCode φ hArity subWidth off slots p))
        (.seq clearScratch (compileCode φ hArity subWidth off slots q)))
      (μ₂ := fun _ => μ0.map E)
      (T₂ := fun _ => 2 + (dilation : ℝ≥0∞) * T0 + 1) hpre fun z hz => by
      cases (PMF.mem_support_pure_iff _ _).mp hz; exact hbr
    exact ⟨⟨hall.congr_dist (by simp) (by
      simp only [tsum_pmfPure, Nat.cast_ofNat]
      calc (6 : ℝ≥0∞) + (2 + (dilation : ℝ≥0∞) * T0 + 1)
          = (dilation : ℝ≥0∞) * T0 + 9 := by ring
        _ ≤ (dilation : ℝ≥0∞) * T0 + (dilation : ℝ≥0∞) * 1 := by gcongr; norm_num [dilation]
        _ = (dilation : ℝ≥0∞) * (T0 + 1) := by ring), hi⟩, (fun _ _ hc => by simp at hc)⟩
  | @branch_neg t p q a μ0 T0 ht _ ih =>
    obtain ⟨⟨hd, hi⟩, _⟩ := ih hx
    have hpre := ExecCodeDist.of_exec (loadCond_execBoundedExact φ hlay t a (door := door)).toExec
    have hclr := ExecCodeDist.of_exec (clearScratch_execBoundedExact (B := B) (w' := w')
      (L' := targetBound base slots L) (base := base) (off := off) (slots := slots) (door := door)
      (v0 := a.regs (condRegs t).1) (v1 := a.regs (condRegs t).2) a).toExec
    have hbody : ExecCodeDist w' (.seq clearScratch (compileCode φ hArity subWidth off slots q))
        (EC t a) (μ0.map E) (2 + (dilation : ℝ≥0∞) * T0) :=
      (ExecCodeDist.seq (c₂ := compileCode φ hArity subWidth off slots q)
        (μ₂ := fun _ => μ0.map E) (T₂ := fun _ => (dilation : ℝ≥0∞) * T0) hclr fun z hz => by
        cases (PMF.mem_support_pure_iff _ _).mp hz; exact hd).congr_dist (by simp)
        (by simp only [tsum_pmfPure, Nat.cast_ofNat, le_refl])
    have hbr := ExecCodeDist.branch_neg (pos := .seq clearScratch
      (compileCode φ hArity subWidth off slots p))
      (mt (condOp_holds base off slots door t a).mp ht) hbody
    have hall := ExecCodeDist.seq (c₂ := .branch (condOp t)
        (.seq clearScratch (compileCode φ hArity subWidth off slots p))
        (.seq clearScratch (compileCode φ hArity subWidth off slots q)))
      (μ₂ := fun _ => μ0.map E)
      (T₂ := fun _ => 2 + (dilation : ℝ≥0∞) * T0 + 2) hpre fun z hz => by
      cases (PMF.mem_support_pure_iff _ _).mp hz; exact hbr
    exact ⟨⟨hall.congr_dist (by simp) (by
      simp only [tsum_pmfPure, Nat.cast_ofNat]
      calc (6 : ℝ≥0∞) + (2 + (dilation : ℝ≥0∞) * T0 + 2)
          = (dilation : ℝ≥0∞) * T0 + 10 := by ring
        _ ≤ (dilation : ℝ≥0∞) * T0 + (dilation : ℝ≥0∞) * 2 := by gcongr; norm_num [dilation]
        _ = (dilation : ℝ≥0∞) * (T0 + 2) := by ring), hi⟩, (fun _ _ hc => by simp at hc)⟩
  | @loop_iter t body a μb μl Tb Tl ht _ _ ihb ihl =>
    obtain ⟨⟨hdb, hib⟩, _⟩ := ihb hx
    have hclr := ExecCodeDist.of_exec (clearScratch_execBoundedExact (B := B) (w' := w')
      (L' := targetBound base slots L) (base := base) (off := off) (slots := slots) (door := door)
      (v0 := a.regs (condRegs t).1) (v1 := a.regs (condRegs t).2) a).toExec
    have hld0 : ExecCodeDist w'
        (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))
        (E a) ((μb.map E).bind fun z => PMF.pure (EC t (decode base off slots z)))
        ((dilation : ℝ≥0∞) * Tb + ∑' z, (μb.map E) z * (6 : ℝ≥0∞)) :=
      ExecCodeDist.seq hdb fun z hz => by
        rw [PMF.mem_support_map_iff] at hz
        rcases hz with ⟨y, _, rfl⟩
        rw [show decode base off slots (E y) = y from decode_emb hlay.off_add_le y]
        exact ExecCodeDist.of_exec (loadCond_execBoundedExact φ hlay t y (door := door)).toExec
    have hld : ExecCodeDist w'
        (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))
        (E a) (μb.map (EC t)) ((dilation : ℝ≥0∞) * Tb + 6) :=
      hld0.congr_dist
        (by rw [PMF.bind_map]; congr 1; funext y
            exact congrArg (fun d => PMF.pure (EC t d)) (decode_emb hlay.off_add_le y))
        (by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_ofNat, le_refl])
    have hbody : ExecCodeDist w' (.seq clearScratch
        (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t)))
        (EC t a) (μb.map (EC t)) (2 + ((dilation : ℝ≥0∞) * Tb + 6)) :=
      (ExecCodeDist.seq
        (c₂ := .seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))
        (μ₂ := fun _ => μb.map (EC t))
        (T₂ := fun _ => (dilation : ℝ≥0∞) * Tb + 6) hclr fun z hz => by
        cases (PMF.mem_support_pure_iff _ _).mp hz; exact hld).congr_dist (by simp)
        (by simp only [tsum_pmfPure, Nat.cast_ofNat, le_refl])
    let μl' := Function.extend (EC t) (fun y => (μl y).map (EC t)) PMF.pure
    let Tl' := Function.extend (EC t) (fun y => (dilation : ℝ≥0∞) * Tl y) (fun _ => 0)
    have hinner : ExecCodeDist w' (.loop (condOp t)
        (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))))
        (EC t a) ((μb.bind μl).map (EC t)) _ :=
      (ExecCodeDist.loop_iter (μl := μl') (Tl := Tl')
        ((condOp_holds base off slots door t a).mpr ht) hbody fun z hz => by
          rw [PMF.mem_support_map_iff] at hz
          rcases hz with ⟨y, hy, rfl⟩
          simp only [μl', Tl', (hEC_inj t).extend_apply]
          obtain ⟨Ty, hTy, hdy⟩ := (ihl y hy (hib y hy)).2 t body rfl
          exact hdy.mono (le_trans le_self_add hTy)).congr_dist
        (by rw [PMF.map_bind, PMF.bind_map]
            exact PMF.bind_congr_on_support _ _ _ fun y _ => by
              simp only [Function.comp_apply, μl', (hEC_inj t).extend_apply]) le_rfl
    have hbound : 2 + ((dilation : ℝ≥0∞) * Tb + 6) + 2 +
        ∑' z, (μb.map (EC t)) z * Tl' z + 8 ≤
        (dilation : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      have hsum : ∑' z, (μb.map (EC t)) z * Tl' z =
          (dilation : ℝ≥0∞) * ∑' y, μb y * Tl y := by
        rw [← ENNReal.tsum_mul_left, PMF.tsum_map_mul]
        congr 1; ext y; simp only [Tl', (hEC_inj t).extend_apply]; ring
      rw [hsum]
      calc 2 + ((dilation : ℝ≥0∞) * Tb + 6) + 2 + (dilation : ℝ≥0∞) * ∑' y, μb y * Tl y + 8
          = (dilation : ℝ≥0∞) * Tb + (dilation : ℝ≥0∞) * ∑' y, μb y * Tl y + 18 := by ring
        _ ≤ (dilation : ℝ≥0∞) * Tb + (dilation : ℝ≥0∞) * ∑' y, μb y * Tl y +
            (dilation : ℝ≥0∞) * 2 := by gcongr; norm_num [dilation]
        _ = (dilation : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by ring
    have hsupp : ∀ z ∈ (μb.bind μl).support, Inv z := fun z hz => by
      rw [PMF.mem_support_bind_iff] at hz
      rcases hz with ⟨y, hy, hzy⟩; exact (ihl y hy (hib y hy)).1.2 z hzy
    exact ⟨⟨wrapLoopD hinner hbound, hsupp⟩,
      fun t' b' hc => by cases hc; exact ⟨_, hbound, hinner⟩⟩
  | @loop_geometric t body I Q μ_body T_body B_body p_exit a hp hpt _ hB hinv hpx ha ihb =>
    let I' : Data 3 → Prop := fun z => ∃ y, EC t y = z ∧ I y ∧ Inv y
    let Q' : Data 3 → Prop := fun z => ∃ y, EC t y = z ∧ Q y ∧ Inv y
    let μ' := Function.extend (EC t) (fun y => (μ_body y).map (EC t)) PMF.pure
    let T' := Function.extend (EC t) (fun y => (dilation : ℝ≥0∞) * T_body y + 8) (fun _ => 0)
    have hbody' : ∀ z, I' z → (condOp t).Holds z →
        ExecCodeDist w' (.seq clearScratch
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t)))
          z (μ' z) (T' z) := by
      rintro _ ⟨y, rfl, hyI, hyInv⟩ hc
      have hcy : t.Holds y := (condOp_holds base off slots door t y).mp hc
      obtain ⟨hdb, _⟩ := ihb y hyI hcy hyInv
      have hclr := ExecCodeDist.of_exec (clearScratch_execBoundedExact (B := B) (w' := w')
        (L' := targetBound base slots L) (base := base) (off := off) (slots := slots) (door := door)
        (v0 := y.regs (condRegs t).1) (v1 := y.regs (condRegs t).2) y).toExec
      have hld0 : ExecCodeDist w'
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))
          (E y) ((μ_body y |>.map E).bind fun z => PMF.pure (EC t (decode base off slots z)))
          ((dilation : ℝ≥0∞) * T_body y + ∑' z, (μ_body y |>.map E) z * (6 : ℝ≥0∞)) :=
        ExecCodeDist.seq hdb.1 fun z hz => by
          rw [PMF.mem_support_map_iff] at hz
          rcases hz with ⟨u, _, rfl⟩
          rw [show decode base off slots (E u) = u from decode_emb hlay.off_add_le u]
          exact ExecCodeDist.of_exec (loadCond_execBoundedExact φ hlay t u (door := door)).toExec
      have hld : ExecCodeDist w'
          (.seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))
          (E y) ((μ_body y).map (EC t)) ((dilation : ℝ≥0∞) * T_body y + 6) :=
        hld0.congr_dist
          (by rw [PMF.bind_map]; congr 1; funext u
              exact congrArg (fun d => PMF.pure (EC t d)) (decode_emb hlay.off_add_le u))
          (by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_ofNat, le_refl])
      simp only [μ', T', (hEC_inj t).extend_apply]
      exact (ExecCodeDist.seq
        (c₂ := .seq (compileCode φ hArity subWidth off slots body) (loadCond φ off t))
        (μ₂ := fun _ => (μ_body y).map (EC t))
        (T₂ := fun _ => (dilation : ℝ≥0∞) * T_body y + 6) hclr fun z hz => by
        cases (PMF.mem_support_pure_iff _ _).mp hz; exact hld).congr_dist (by simp)
        (by simp only [tsum_pmfPure, Nat.cast_ofNat]; ring_nf; rfl)
    have hB' : ∀ z, I' z → (condOp t).Holds z → T' z ≤ (dilation : ℝ≥0∞) * B_body + 8 := by
      rintro _ ⟨y, rfl, hyI, _⟩ hc
      simp only [T', (hEC_inj t).extend_apply]
      gcongr
      exact hB y hyI ((condOp_holds _ _ _ _ t y).mp hc)
    have hinv' : ∀ z, I' z → (condOp t).Holds z →
        ∀ u ∈ (μ' z).support, LoopStateInv (condOp t) I' Q' u := by
      rintro _ ⟨y, rfl, hyI, hyInv⟩ hc u hu
      have hcy := (condOp_holds base off slots door t y).mp hc
      simp only [μ', (hEC_inj t).extend_apply, PMF.mem_support_map_iff] at hu
      rcases hu with ⟨v, hv, rfl⟩
      have hvInv := (ihb y hyI hcy hyInv).1.2 v hv
      rcases hinv y hyI hcy v hv with ⟨hcv, hvI⟩ | ⟨hcv, hvQ⟩
      · exact Or.inl ⟨(condOp_holds _ _ _ _ t v).mpr hcv, v, rfl, hvI, hvInv⟩
      · exact Or.inr ⟨mt (condOp_holds _ _ _ _ t v).mp hcv, v, rfl, hvQ, hvInv⟩
    have hpx' : ∀ z, I' z → (condOp t).Holds z →
        p_exit ≤ (μ' z).toOuterMeasure {u | ¬(condOp t).Holds u} := by
      rintro _ ⟨y, rfl, hyI, _⟩ hc
      have hcy := (condOp_holds base off slots door t y).mp hc
      simp only [μ', (hEC_inj t).extend_apply, PMF.toOuterMeasure_apply]
      refine (hpx y hyI hcy).trans_eq ?_
      rw [PMF.toOuterMeasure_apply]
      have hinj := hEC_inj t
      symm
      rw [← tsum_subtype {z | ¬(condOp t).Holds z}, ← tsum_subtype {u | ¬t.Holds u}]
      refine tsum_eq_tsum_of_ne_zero_bij
        (i := fun (a : Function.support fun u : {u | ¬t.Holds u} => μ_body y u.val) =>
          (⟨EC t a.val.val, mt (condOp_holds _ _ _ _ t a.val.val).mp a.val.property⟩ :
            {z | ¬(condOp t).Holds z}))
        (fun a b h => Subtype.ext (Subtype.ext (hinj (congrArg Subtype.val h))))
        (fun b hb => ?_) (fun a => ?_)
      · simp only [Function.mem_support, PMF.map_apply] at hb
        obtain ⟨u, hu⟩ : ∃ u, (if b.val = EC t u then μ_body y u else 0) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hb (tsum_eq_zero_iff.mpr hall)
        by_cases he : b.val = EC t u
        · have hu' : μ_body y u ≠ 0 := by simpa [he] using hu
          exact ⟨⟨⟨u, fun hc => b.property (he ▸ (condOp_holds _ _ _ _ t u).mpr hc)⟩, hu'⟩,
            Subtype.ext he.symm⟩
        · simp [he] at hu
      · simp only [PMF.map_apply]
        rw [tsum_eq_single a.val.val
            (fun u hu => ite_eq_right_iff.mpr fun h => absurd (hinj h.symm) hu),
          ite_eq_left_iff.mpr fun h => absurd rfl h]
    have ha' : LoopStateInv (condOp t) I' Q' (EC t a) := by
      rcases ha with ⟨hca, haI⟩ | ⟨hca, haQ⟩
      · exact Or.inl ⟨(condOp_holds _ _ _ _ t a).mpr hca, a, rfl, haI, hx⟩
      · exact Or.inr ⟨mt (condOp_holds _ _ _ _ t a).mp hca, a, rfl, haQ, hx⟩
    have heq_exit : loopExitPMF (condOp t) μ' (EC t a) =
        (loopExitPMF t μ_body a).map (EC t) := by
      have hs1 := hasSum_loopExitDensity hp hpt hinv hpx ha
      have hs2 := hasSum_loopExitDensity hp hpt hinv' hpx' ha'
      ext z
      rw [loopExitPMF_apply_of_hasSum hs2 z, PMF.map_apply]
      by_cases hz : ∃ y, EC t y = z
      · rcases hz with ⟨y, rfl⟩
        rw [tsum_eq_single y
            (fun u hu => ite_eq_right_iff.mpr fun h => absurd ((hEC_inj t) h.symm) hu),
          ite_eq_left_iff.mpr fun h => absurd rfl h,
          loopExitPMF_apply_of_hasSum hs1 y]
        refine iSup_congr fun k => ?_
        by_cases hcy : t.Holds y
        · rw [Set.indicator_of_notMem (show EC t y ∉ {z | ¬(condOp t).Holds z} from
              not_not.mpr ((condOp_holds _ _ _ _ t y).mpr hcy)),
            Set.indicator_of_notMem (show y ∉ {z | ¬t.Holds z} from not_not.mpr hcy)]
        · rw [Set.indicator_of_mem (show EC t y ∈ {z | ¬(condOp t).Holds z} from
              mt (condOp_holds _ _ _ _ t y).mp hcy),
            Set.indicator_of_mem hcy,
            loopIterPMF_emb (condOp_holds base off slots door t) μ_body μ'
              (fun u => (hEC_inj t).extend_apply _ _ u) k a, PMF.map_apply,
            tsum_eq_single y
              (fun u hu => ite_eq_right_iff.mpr fun h => absurd ((hEC_inj t) h.symm) hu),
            ite_eq_left_iff.mpr fun h => absurd rfl h]
      · rw [tsum_eq_zero_iff.mpr (fun u => by
          by_cases h : z = EC t u
          · exact absurd h.symm (fun he => hz ⟨u, he⟩)
          · simp [h])]
        simp only [ENNReal.iSup_eq_zero]
        intro k
        by_cases hcz : ¬(condOp t).Holds z
        · rw [Set.indicator_of_mem (show z ∈ {u | ¬(condOp t).Holds u} from hcz),
            loopIterPMF_emb (condOp_holds base off slots door t) μ_body μ'
              (fun u => (hEC_inj t).extend_apply _ _ u) k a, PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun u => by
            by_cases h : z = EC t u
            · exact absurd ⟨u, h.symm⟩ hz
            · exact ite_eq_right_iff.mpr fun hc => absurd hc h
        · rw [Set.indicator_of_notMem (show z ∉ {u | ¬(condOp t).Holds u} from hcz)]
    have hinner := (ExecCodeDist.loop_geometric I' Q' hp hpt hbody' hB' hinv' hpx' ha').congr_dist
      heq_exit le_rfl
    have hbound : ((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2 + 8 ≤
        (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
      have hdiv : (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit) =
          (dilation : ℝ≥0∞) * (B_body + 2) / p_exit := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      rw [mul_add, hdiv, mul_add, add_assoc _ 8 2, add_assoc _ 2 8]
      gcongr <;> norm_num [dilation]
    have hsupp : ∀ y ∈ (loopExitPMF t μ_body a).support, Inv y := fun y hy => by
      obtain ⟨k, hk⟩ := (mem_support_loopExitPMF hp hpt hinv hpx ha hy).2
      have hki : ∀ n z, LoopStateInv t I Q z → Inv z →
          ∀ u ∈ (loopIterPMF t μ_body n z).support, LoopStateInv t I Q u ∧ Inv u := by
        intro n
        induction n with
        | zero =>
          intro z hsz hiz u hu
          rw [loopIterPMF_zero, PMF.mem_support_pure_iff] at hu; exact hu ▸ ⟨hsz, hiz⟩
        | succ n ihn =>
          intro z hsz hiz u hu
          rw [loopIterPMF_succ] at hu
          rcases hsz with ⟨hcz, hzI⟩ | ⟨hcz, hzQ⟩
          · rw [loopStepPMF_of_holds hcz, PMF.mem_support_bind_iff] at hu
            rcases hu with ⟨v, hv, hvu⟩
            exact ihn v (hinv z hzI hcz v hv) ((ihb z hzI hcz hiz).1.2 v hv) u hvu
          · rw [loopStepPMF_of_not_holds hcz, PMF.pure_bind] at hu
            exact ihn z (Or.inr ⟨hcz, hzQ⟩) hiz u hu
      exact (hki k a ha hx y hk).2
    exact ⟨⟨wrapLoopD hinner hbound, hsupp⟩,
      fun t' b' hc => by cases hc; exact ⟨_, hbound, hinner⟩⟩

/-- Convert an `ExecCodeDist` derivation preserved by an invariant `Inv` enforcing `BoundedAccess L`
into `ExecCodeDistBounded w L` (useful unconditionally at `L = 2 ^ w` with `Inv := Data.Bounded w`).
-/
theorem execCodeDistBounded_of_inv {w L : ℕ} (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : Inv x)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDistBounded w L c x μ T ∧ ∀ y ∈ μ.support, Inv y := by
  induction h with
  | of_execRand hm =>
    obtain ⟨hmb, hi⟩ := execRandBounded_of_inv Inv hOp hRand hx hm
    exact ⟨.of_execRandBounded hmb, fun y hy => by
      rw [ProbComp.support_eval, OracleComp.mem_supportWith_map_iff] at hy
      rcases hy with ⟨z, hz, rfl⟩; exact hi z hz⟩
  | mono _ hle ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.mono hb hle, hi⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.seq h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    rw [PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩; exact (ih2 y hy (hi1 y hy)).2 z hzy
  | branch_pos hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_pos hc hb, hi⟩
  | branch_neg hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_neg hc hb, hi⟩
  | loop_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.loop_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    rw [PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩; exact (ih2 y hy (hi1 y hy)).2 z hzy
  | @loop_geometric t body I Q μ_body T_body B_body p_exit a hp hpt _ hB hinv hpx ha ihb =>
    refine ⟨.loop_geometric (fun z => I z ∧ Inv z) (fun z => Q z ∧ Inv z) hp hpt
      (fun z ⟨hzI, hzInv⟩ hc => (ihb z hzI hc hzInv).1)
      (fun z ⟨hzI, _⟩ hc => hB z hzI hc)
      (fun z ⟨hzI, hzInv⟩ hc y hy => by
        have hyInv := (ihb z hzI hc hzInv).2 y hy
        rcases hinv z hzI hc y hy with ⟨hcy, hyI⟩ | ⟨hcy, hyQ⟩
        · exact Or.inl ⟨hcy, hyI, hyInv⟩
        · exact Or.inr ⟨hcy, hyQ, hyInv⟩)
      (fun z ⟨hzI, _⟩ hc => hpx z hzI hc)
      (by rcases ha with ⟨hca, haI⟩ | ⟨hca, haQ⟩
          · exact Or.inl ⟨hca, haI, hx⟩
          · exact Or.inr ⟨hca, haQ, hx⟩), fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := (mem_support_loopExitPMF hp hpt hinv hpx ha hy).2
    have hki : ∀ n z, LoopStateInv t I Q z → Inv z →
        ∀ u ∈ (loopIterPMF t μ_body n z).support, LoopStateInv t I Q u ∧ Inv u := by
      intro n
      induction n with
      | zero =>
        intro z hsz hiz u hu
        rw [loopIterPMF_zero, PMF.mem_support_pure_iff] at hu; exact hu ▸ ⟨hsz, hiz⟩
      | succ n ihn =>
        intro z hsz hiz u hu
        rw [loopIterPMF_succ] at hu
        rcases hsz with ⟨hcz, hzI⟩ | ⟨hcz, hzQ⟩
        · rw [loopStepPMF_of_holds hcz, PMF.mem_support_bind_iff] at hu
          rcases hu with ⟨v, hv, hvu⟩
          exact ihn v (hinv z hzI hcz v hv) ((ihb z hzI hcz hiz).2 v hv) u hvu
        · rw [loopStepPMF_of_not_holds hcz, PMF.pure_bind] at hu
          exact ihn z (Or.inr ⟨hcz, hzQ⟩) hiz u hu
    exact (hki k a ha hx y hk).2

/-- Lift a compositional distributional execution `ExecCodeDist` preserved by `Inv` to `Code B 3`
with expected-time dilation at most `dilation = 14`. For same-width bounds with `L < 2 ^ w`, prefer
`compileCode_execCodeDistBounded`. -/
theorem compileCode_execCodeDist {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : Inv x)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (targetWidth subWidth w) (compileCode φ hArity subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) ∧
      ∀ y ∈ μ.support, Inv y :=
  let ⟨hb, hi⟩ := execCodeDistBounded_of_inv Inv hOp hRand hx h
  ⟨compileCode_execCodeDistBounded φ hw hlay hb, hi⟩

/-- Unconditional distributional structured lifting at word width `w + 1` (requiring only
`x.Bounded w`). -/
theorem compileCode_execCodeDist_succ_width {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w base off slots door : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : x.Bounded w)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (w + 1) (compileCode φ hArity true off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) :=
  (compileCode_execCodeDist φ (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots) (fun d => d.Bounded w)
    (fun o d y hd ho => ⟨by cases o with
      | const | copy | alu => trivial
      | load _ a | store a _ => exact hd.1 a,
      Next.bounded (w := w) (p := [.op o]) (s := ⟨0, d⟩) (t := ⟨1, y⟩)
        (by simp [Next, step, ho]) hd⟩)
    (fun d dst src v hd hv => hd.set ((hd.1 src).of_le hv)) hx h).1

/-! ## §7. Direct per-instruction flat `Program` compiler -/

/-- Emitted flat-instruction length for a single source `Instr B r` (independent of offsets). -/
@[expose] def instrLen (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool) (off slots : ℕ) :
    Instr B r → ℕ
  | .op o => (compileOp φ hArity subWidth off slots o).size
  | .jump _ => 1
  | .branch _ _ => 13
  | .halt _ => 4
  | .rand _ _ => 9

/-- Starting target program counter for source instruction index `k` (shifted by `basePC`). -/
@[expose] def programOffset (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots basePC : ℕ) (p : Program B r) (k : ℕ) : ℕ :=
  basePC + ((p.take k).map (instrLen φ hArity subWidth off slots)).sum

/-- Emit flat `3`-register instructions for one source instruction assembled at `pc`. -/
@[expose] def emitInstr (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots pc : ℕ) (offs : ℕ → ℕ) : Instr B r → Program B 3
  | .op o => (compileOp φ hArity subWidth off slots o).assemble pc
  | .jump t => [.jump (offs t)]
  | .branch t target =>
    (loadCond φ off t).assemble pc ++
      [.branch (condOp t) (pc + 10), .op (.const r0 0), .op (.const r1 0), .jump (pc + 13),
       .op (.const r0 0), .op (.const r1 0), .jump (offs target)]
  | .halt i => (loadReg φ off i r0).assemble pc ++ [.halt r0]
  | .rand dst src => (compileRand φ off dst src).assemble pc

/-- Recursively emit flat `3`-register instruction blocks starting at instruction index `k`. -/
@[expose] def compileProgramAux (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ) : Program B r → Program B 3
  | [] => []
  | instr :: rest =>
    emitInstr φ hArity subWidth off slots (offs k) offs instr ++
      compileProgramAux hArity subWidth off slots offs (k + 1) rest

/-- Compile a flat `Program B r` directly into `Program B 3` assembled starting at `basePC`. -/
@[expose] def compileProgramAt (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots basePC : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAux φ hArity subWidth off slots
    (programOffset φ hArity subWidth off slots basePC p) 0 p

/-- Compile a flat `Program B r` starting at instruction `0`. -/
abbrev compileProgram (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAt φ hArity subWidth off slots 0 p

/-- Standalone `3`-register flat program wrapping `compileProgramAt` with `initBase`. -/
@[expose] def reduceProgram (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (p : Program B r) : Program B 3 :=
  (initBase φ).assemble 0 ++ compileProgramAt φ hArity subWidth 0 r initBaseSteps p

private theorem length_emitInstr (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots pc : ℕ) (offs : ℕ → ℕ) (instr : Instr B r) :
    (emitInstr φ hArity subWidth off slots pc offs instr).length =
      instrLen φ hArity subWidth off slots instr := by
  cases instr <;> simp [emitInstr, instrLen, Code.length_assemble, loadCond, loadReg,
    compileRand, storeReg, clearScratch, Code.size, Cslib.Program.Code.size]

private theorem instrLen_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots : ℕ) (instr : Instr B r) :
    instrLen φ hArity subWidth off slots instr ≤ dilation := by
  cases instr with
  | op o => exact size_compileOp φ hArity subWidth off slots o
  | jump | branch | halt | rand => simp [instrLen, dilation]

private theorem length_compileProgramAux (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ) (q : Program B r) :
    (compileProgramAux φ hArity subWidth off slots offs k q).length =
      (q.map (instrLen φ hArity subWidth off slots)).sum := by
  induction q generalizing k with
  | nil => rfl
  | cons instr rest ih =>
    simp [compileProgramAux, length_emitInstr, ih]

theorem compileProgramAt_length_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots basePC : ℕ) (p : Program B r) :
    (compileProgramAt φ hArity subWidth off slots basePC p).length ≤ dilation * p.length := by
  rw [compileProgramAt, length_compileProgramAux]
  induction p with
  | nil => simp
  | cons instr rest ih =>
    have hle := instrLen_le φ hArity subWidth off slots instr
    simp only [List.map_cons, List.sum_cons, List.length_cons, dilation] at *; omega

theorem compileProgram_length_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots : ℕ) (p : Program B r) :
    (compileProgram φ hArity subWidth off slots p).length ≤ dilation * p.length :=
  compileProgramAt_length_le φ hArity subWidth off slots 0 p

theorem reduceProgram_length_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (p : Program B r) :
    (reduceProgram φ hArity subWidth p).length ≤ dilation * p.length + initBaseSteps := by
  have h1 : ((initBase φ).assemble 0).length = initBaseSteps := by
    simp [Code.length_assemble, initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have h2 := compileProgramAt_length_le φ hArity subWidth 0 r initBaseSteps p
  simp only [reduceProgram, List.length_append, h1]; omega

private theorem programOffset_succ (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots basePC : ℕ) (p : Program B r) {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    programOffset φ hArity subWidth off slots basePC p (k + 1) =
      programOffset φ hArity subWidth off slots basePC p k +
        instrLen φ hArity subWidth off slots instr := by
  simp only [programOffset, List.take_add_one, hk, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton, Nat.add_assoc]

private theorem contains_emitInstr (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (subWidth : Bool)
    (off slots basePC : ℕ) (p : Program B r) {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ hArity subWidth off slots basePC p))
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    prog.Contains (programOffset φ hArity subWidth off slots basePC p k)
      (emitInstr φ hArity subWidth off slots
        (programOffset φ hArity subWidth off slots basePC p k)
        (programOffset φ hArity subWidth off slots basePC p) instr) := by
  let offs := programOffset φ hArity subWidth off slots basePC p
  suffices ∀ (i : ℕ) (q : Program B r),
      p.drop i = q →
      prog.Contains (offs i) (compileProgramAux φ hArity subWidth off slots offs i q) →
      ∀ {j : ℕ}, i ≤ j → p[j]? = some instr →
        prog.Contains (offs j) (emitInstr φ hArity subWidth off slots (offs j) offs instr) from
    this 0 p rfl hprog (Nat.zero_le k) hk
  intro i q hdrop hcont
  induction q generalizing i with
  | nil =>
    intro j hij hj
    have : p.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  | cons hd tl ih =>
    intro j hij hj
    have hi : p[i]? = some hd := by
      have hlt : i < p.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
      rw [List.getElem?_eq_getElem hlt]
      have := congrArg List.head? hdrop
      rw [List.drop_eq_getElem_cons hlt] at this
      exact congrArg some (Option.some.inj (by simpa only [List.head?_cons] using this))
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [hi] at hj; cases hj
      exact hcont.append_left
    · have hright := hcont.append_right
      rw [length_emitInstr, ← programOffset_succ φ hArity subWidth off slots basePC p hi] at hright
      have hdrop' : p.drop (i + 1) = tl := by
        have := congrArg List.tail hdrop
        simpa [List.tail_drop] using this
      exact ih (i + 1) hdrop' hright hlt hj

/-- Every `op` executed during the first `n` steps of a flat `Program` run accesses addresses
strictly below `L`. -/
@[expose] def RunsAccessBounded (w L : ℕ) (p : Program B r) (s : State r) (n : ℕ) : Prop :=
  ∀ u m o, m < n → Runs w p s u m → p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

private theorem next_step_sim {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ hArity subWidth off slots basePC p))
    {s t : State r} (hst : Next w p s t)
    (hb : ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data) :
    let offs := programOffset φ hArity subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ d := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ hArity subWidth off slots basePC p
  rcases hpc : p[s.pc]? with _ | instr
  · simp [Next, step, hpc] at hst
  have hc := contains_emitInstr φ hArity subWidth off slots basePC p hprog hpc
  have hsucc := programOffset_succ φ hArity subWidth off slots basePC p hpc
  cases instr with
  | op o =>
    simp only [Next, step, hpc] at hst
    rcases ho : o.eval w s.data with _ | y
    · simp [ho] at hst
    simp only [ho, Outcome.next.injEq] at hst
    subst hst
    obtain ⟨d, hd, he⟩ := compileOp_execBoundedExact φ hw hlay (door := door) (hb o hpc) ho
    have hrun := he.toExec.runs hc
    have hpos : 0 < (compileOp φ hArity subWidth off slots o).size := by
      cases o with
      | const | copy | load | store => simp [compileOp, Code.size, Cslib.Program.Code.size]
      | alu =>
        unfold compileOp compileAlu; dsimp only
        split_ifs <;> simp [storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
    have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hrun0 : Runs w' prog ⟨offs s.pc, emb base off slots door s.data⟩
          ⟨offs s.pc + (compileOp φ hArity subWidth off slots o).size,
            emb base off slots door y⟩ 0 := hrun
      have heq : offs s.pc = offs s.pc + (compileOp φ hArity subWidth off slots o).size :=
        congrArg State.pc (Relation.RelatesInSteps.zero_iff.mp hrun0)
      omega
    exact ⟨d, hd1, hd, by simpa only [offs, hsucc, instrLen] using hrun⟩
  | jump target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    exact ⟨1, le_rfl, by decide,
      Relation.RelatesInSteps.single (by simp [Next, step, hc.head])⟩
  | branch cond target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    have hlc := (loadCond_execBoundedExact φ hlay cond s.data (door := door)).toExec.runs
      hc.append_left
    have htail := hc.append_right
    have hlen : (loadCond φ off cond).size = 6 := by
      simp [loadCond, loadReg, Code.size, Cslib.Program.Code.size]
    rw [hlen] at hlc
    rw [Code.length_assemble, hlen] at htail
    have hget (k : ℕ) (hk : k < 7) := htail.getElem? (k := k) hk
    by_cases hcond : cond.Holds s.data
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 10, embCond base off slots door cond s.data⟩ := by
        have hg : prog[offs s.pc + 6]? = some (.branch (condOp cond) (offs s.pc + 10)) :=
          hget 0 (by decide)
        simp [Next, step, hg, (condOp_holds _ _ _ _ cond s.data).mpr hcond]
      have s2 : Next w' prog ⟨offs s.pc + 10, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 11,
            embWith base off slots door 0 (s.data.regs (condRegs cond).2) s.data⟩ := by
        have hg : prog[offs s.pc + 10]? = some (.op (.const r0 0)) := hget 4 (by decide)
        simp [Next, step, hg, Data.put_of_fits (fits_zero w'), embCond]
      have s3 : Next w' prog
          ⟨offs s.pc + 11, embWith base off slots door 0 (s.data.regs (condRegs cond).2) s.data⟩
          ⟨offs s.pc + 12, emb base off slots door s.data⟩ := by
        have hg : prog[offs s.pc + 11]? = some (.op (.const r1 0)) := hget 5 (by decide)
        simp [Next, step, hg, Data.put_of_fits (fits_zero w'), emb]
      have s4 : Next w' prog ⟨offs s.pc + 12, emb base off slots door s.data⟩
          ⟨offs target, emb base off slots door s.data⟩ := by
        have hg : prog[offs s.pc + 12]? = some (.jump (offs target)) := hget 6 (by decide)
        simp [Next, step, hg]
      exact ⟨10, by decide, by decide, hlc.trans ((Relation.RelatesInSteps.single s1).trans
        ((Relation.RelatesInSteps.single s2).trans ((Relation.RelatesInSteps.single s3).trans
          (Relation.RelatesInSteps.single s4))))⟩
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 7, embCond base off slots door cond s.data⟩ := by
        have hg : prog[offs s.pc + 6]? = some (.branch (condOp cond) (offs s.pc + 10)) :=
          hget 0 (by decide)
        simp [Next, step, hg, mt (condOp_holds _ _ _ _ cond s.data).mp hcond]
      have s2 : Next w' prog ⟨offs s.pc + 7, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 8,
            embWith base off slots door 0 (s.data.regs (condRegs cond).2) s.data⟩ := by
        have hg : prog[offs s.pc + 7]? = some (.op (.const r0 0)) := hget 1 (by decide)
        simp [Next, step, hg, Data.put_of_fits (fits_zero w'), embCond]
      have s3 : Next w' prog
          ⟨offs s.pc + 8, embWith base off slots door 0 (s.data.regs (condRegs cond).2) s.data⟩
          ⟨offs s.pc + 9, emb base off slots door s.data⟩ := by
        have hg : prog[offs s.pc + 8]? = some (.op (.const r1 0)) := hget 2 (by decide)
        simp [Next, step, hg, Data.put_of_fits (fits_zero w'), emb]
      have s4 : Next w' prog ⟨offs s.pc + 9, emb base off slots door s.data⟩
          ⟨offs (s.pc + 1), emb base off slots door s.data⟩ := by
        have hg : prog[offs s.pc + 9]? = some (.jump (offs s.pc + 13)) := hget 3 (by decide)
        dsimp only [offs]; rw [hsucc]
        simp [Next, step, hg, offs, instrLen]
      exact ⟨10, by decide, by decide, hlc.trans ((Relation.RelatesInSteps.single s1).trans
        ((Relation.RelatesInSteps.single s2).trans ((Relation.RelatesInSteps.single s3).trans
          (Relation.RelatesInSteps.single s4))))⟩
  | halt _ => simp [Next, step, hpc] at hst
  | rand _ _ => simp [Next, step, hpc] at hst

/-- Lift an `L`-bounded flat multi-step run to `compileProgramAt`. -/
theorem compileProgramAt_runs {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L basePC n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ hArity subWidth off slots basePC p))
    {s t : State r} (hr : Runs w p s t n) (hb : RunsAccessBounded w L p s n) :
    let offs := programOffset φ hArity subWidth off slots basePC p
    ∃ n' ≤ dilation * n,
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ n' := by
  induction hr with
  | refl => exact ⟨0, le_rfl, .refl _⟩
  | @tail u z m hpre hst ih =>
    obtain ⟨n1, hn1, hr1⟩ := ih fun a k o hk ha hop => hb a k o (Nat.lt_succ_of_lt hk) ha hop
    obtain ⟨d, _, hd, hr2⟩ := next_step_sim φ hw hlay (door := door) hprog hst
      fun o hop => hb u m o (Nat.lt_succ_self m) hpre hop
    exact ⟨n1 + d, by simp only [dilation] at hn1 hd ⊢; omega, hr1.trans hr2⟩

/-- Standalone flat-program reduction from `State.init input` on an `L`-bounded execution. -/
theorem reduceProgram_executes {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w L v n : ℕ} (hw : subWidth = true → WidthSuccSpec B w) (hr : 1 ≤ r)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w L p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (targetWidth subWidth w) (reduceProgram φ hArity subWidth p) (.init input) v n' := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := he
  simp only [Nat.add_sub_cancel] at hb
  have hself := Program.Contains.self (reduceProgram φ hArity subWidth p)
  have hinitLen : ((initBase φ).assemble 0).length = initBaseSteps := by
    simp [Code.length_assemble, initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have hprog : (reduceProgram φ hArity subWidth p).Contains initBaseSteps
      (compileProgramAt φ hArity subWidth 0 r initBaseSteps p) := by
    simpa [hinitLen] using hself.append_right
  have hinit := (initBase_execBoundedExact φ input r (hlay.base_add_fits.of_le (by omega))
    (L' := targetBound (input.length + 1) r L)).toExec.runs hself.append_left
  simp only [Nat.zero_add] at hinit
  obtain ⟨n1, hn1, hbody⟩ := compileProgramAt_runs φ hw hlay (door := 0) hprog hrun hb
  rcases hpc : p[t.pc]? with _ | instr
  · simp [step, hpc] at hhalt
  cases instr with
  | op o => simp only [step, hpc] at hhalt; cases ho : o.eval w t.data <;> simp [ho] at hhalt
  | jump | branch | rand => simp [step, hpc] at hhalt
  | halt i =>
    simp only [step, hpc, Outcome.halt.injEq] at hhalt
    subst hhalt
    have hc := contains_emitInstr φ hArity subWidth 0 r initBaseSteps p hprog hpc
    have hld := (loadReg_r0_execBoundedExact φ hlay t.data i
      (door := 0) (v0 := 0) (v1 := 0)).toExec.runs hc.append_left
    have htail := hc.append_right
    have hldLen : (loadReg φ 0 i r0).size = 3 := by
      simp [loadReg, Code.size, Cslib.Program.Code.size]
    have hldLenA : ((loadReg φ 0 i r0).assemble
        (programOffset φ hArity subWidth 0 r initBaseSteps p t.pc)).length = 3 := by
      rw [Code.length_assemble, hldLen]
    rw [hldLen] at hld
    rw [hldLenA] at htail
    have hoffs0 : programOffset φ hArity subWidth 0 r initBaseSteps p 0 = initBaseSteps := by
      simp [programOffset]
    have hbody' : Runs (targetWidth subWidth w) (reduceProgram φ hArity subWidth p)
        ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (Data.init input)⟩
        ⟨programOffset φ hArity subWidth 0 r initBaseSteps p t.pc,
          emb (input.length + 1) 0 r 0 t.data⟩ n1 := by
      simpa only [State.init, hoffs0] using hbody
    refine ⟨initBaseSteps + n1 + 3 + 1, by simp only [dilation, initBaseSteps] at hn1 ⊢; omega,
      ⟨_, initBaseSteps + n1 + 3, (hinit.trans hbody').trans hld, ?_, rfl⟩⟩
    simp [step, htail.head, embWith]

/-- No-headroom standalone flat-program corollary under contiguous `M`-bit memory
(`S * w ≤ M ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w`. -/
theorem reduceProgram_executes_of_bitSpace {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w S M v n : ℕ} (hr : 1 ≤ r) {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSM : S * w ≤ M) (hMw : M ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w S p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes w (reduceProgram φ hArity false p) (.init input) v n' :=
  reduceProgram_executes φ (subWidth := false) (fun hc => by cases hc) hr
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSM hMw hw2 hrw) he hb

/-- No-headroom standalone flat-program corollary at word width `w + 1` (assuming only
`InputFits w input`, `1 ≤ r`, and `r < 2 ^ w`). -/
theorem reduceProgram_executes_succ_width {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w v n : ℕ} (hw : WidthSuccSpec B w) (hr : 1 ≤ r) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (he : Executes w p (.init input) v n) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (w + 1) (reduceProgram φ hArity true p) (.init input) v n' := by
  refine reduceProgram_executes φ (subWidth := true) (fun _ => hw) hr
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) he fun u m o _ hru hop => ?_
  have hub := Runs.bounded hru (Data.Bounded.init hfit)
  cases o with
  | const | copy | alu => trivial
  | load _ addr | store addr _ => exact hub.1 addr

/-! ### Randomized flat-program lifting -/

/-- Every reachable running configuration from `s` never faults under `stepRand` and keeps all
`op` memory accesses strictly below `L`. -/
@[expose] def RandAccessBounded (w L : ℕ) (p : Program B r) (s : State r) : Prop :=
  ∀ t u, RandCfg.running u ∈ (evalRand w p t s).support →
    RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support ∧
      ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

/-- Predicate lifting a halting event `A : ℕ × Data r → Prop` across `decode base off slots`. -/
@[expose] def liftHaltedEvent (base off slots : ℕ) (A : ℕ × Data r → Prop) : Set (RandCfg 3) :=
  {cfg | ∃ v d, cfg = .halted v d ∧ A (v, decode base off slots d)}

/-- Source halting event corresponding to `A : ℕ × Data r → Prop`. -/
@[expose] def haltedEvent (A : ℕ × Data r → Prop) : Set (RandCfg r) :=
  {cfg | ∃ v d, cfg = .halted v d ∧ A (v, d)}

private theorem runs_split_le {α : Type*} {R : α → α → Prop} {a b : α} {k d : ℕ}
    (h : Relation.RelatesInSteps R a b d) (hk : k ≤ d) :
    ∃ mid, Relation.RelatesInSteps R a mid k ∧ Relation.RelatesInSteps R mid b (d - k) := by
  induction d generalizing b with
  | zero => cases h; cases Nat.eq_zero_of_le_zero hk; exact ⟨_, .refl _, .refl _⟩
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨b, h, by simp⟩
    · cases h with
      | @tail _ m _ hpre hst =>
        obtain ⟨mid, h1, h2⟩ := ih hpre (Nat.lt_succ_iff.mp hlt)
        refine ⟨mid, h1, ?_⟩
        rw [Nat.succ_sub (Nat.lt_succ_iff.mp hlt)]
        exact h2.trans (Relation.RelatesInSteps.single hst)

private theorem runRand_of_runs {w' k : ℕ} {prog : Program B 3} {a b : State 3}
    (h : Runs w' prog a b k) : runRand w' prog k (.running a) = pure (.running b) := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact runRand_zero w' prog (.running _)
  | @hhead u z m hst _ ih =>
    have hnr : ∀ dst src, prog[u.pc]? ≠ some (.rand dst src) := by
      intro dst src hpc; simp [Next, step, hpc] at hst
    rw [runRand_succ, stepRand_eq_ofOutcome_of_ne_rand hnr, hst]
    simpa [RandCfg.ofOutcome] using ih

private theorem runRand_add {k : ℕ} (w' : ℕ) (prog : Program B k) (a b : ℕ) (cfg : RandCfg k) :
    runRand w' prog (a + b) cfg = (runRand w' prog a cfg >>= runRand w' prog b) := by
  induction a generalizing cfg with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, runRand_succ, ih, bind_assoc]

private theorem rand_step_sim {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ hArity subWidth off slots basePC p))
    {u : State r} (hnf : RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support)
    (hb : ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ hArity subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      (∀ T < d, RandCfg.faulted ∉
        (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support ∧
        ∀ v d3, RandCfg.halted v d3 ∉
          (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support) ∧
      (runRand w' prog d (.running ⟨offs u.pc, emb base off slots door u.data⟩)).eval =
        (stepRand w p (.running u)).eval.map fun
          | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
          | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
          | .faulted => .faulted := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ hArity subWidth off slots basePC p
  rcases hpc : p[u.pc]? with _ | instr
  · exact absurd (by simp [stepRand_none hpc]) hnf
  have hrun_mid {d : ℕ} {z : State 3} (hr : Runs w' prog
      ⟨offs u.pc, emb base off slots door u.data⟩ z d) :
      ∀ T < d, RandCfg.faulted ∉
        (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support ∧
        ∀ v d3, RandCfg.halted v d3 ∉
          (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support := by
    intro T hT
    obtain ⟨mid, h1, _⟩ := runs_split_le hr hT.le
    rw [evalRand, runRand_of_runs h1, ProbComp.eval_pure]
    simp
  cases instr with
  | halt i =>
    have hc := contains_emitInstr φ hArity subWidth off slots basePC p hprog hpc
    have hld := (loadReg_r0_execBoundedExact φ hlay u.data i (door := door) (v0 := 0)
      (v1 := 0)).toExec.runs hc.append_left
    have htail := hc.append_right
    have hldLen : (loadReg φ off i r0).size = 3 := by
      simp [loadReg, Code.size, Cslib.Program.Code.size]
    rw [hldLen] at hld
    rw [Code.length_assemble, hldLen] at htail
    refine ⟨4, by decide, by decide, fun T hT => ?_, ?_⟩
    · by_cases hT3 : T = 3
      · subst hT3
        rw [evalRand, show emb base off slots door u.data =
          embWith base off slots door 0 0 u.data from rfl, runRand_of_runs hld, ProbComp.eval_pure]
        simp
      · exact hrun_mid hld T (by omega)
    rw [show (4 : ℕ) = 3 + 1 from rfl, runRand_add, show emb base off slots door u.data =
      embWith base off slots door 0 0 u.data from rfl, runRand_of_runs hld, pure_bind, runRand_succ,
      stepRand_halt htail.head, pure_bind, runRand_zero, stepRand_halt hpc]
    simp [embWith]
  | rand dst src =>
    by_cases hfit : Fits w (u.data.regs src)
    · have hfit' : Fits w' (u.data.regs src) := by
        cases subWidth
        · exact hfit
        · exact hfit.mono (Nat.le_succ w)
      have hc := contains_emitInstr φ hArity subWidth off slots basePC p hprog hpc
      have hsucc := programOffset_succ φ hArity subWidth off slots basePC p hpc
      have h1 := (loadReg_r0_execBoundedExact φ hlay u.data src (door := door) (v0 := 0)
        (v1 := 0)).toExec.runs hc.append_left
      have hrest := hc.append_right
      have hl1 : (loadReg φ off src r0).size = 3 := by
        simp [loadReg, Code.size, Cslib.Program.Code.size]
      rw [hl1] at h1
      rw [Cslib.Program.Code.length_assemble,
        show Cslib.Program.Code.size (loadReg φ off src r0) = 3 from hl1] at hrest
      have hmid_eq (k : ℕ) := ((storeReg_r0_execBoundedExact φ hlay u.data dst (door := door)
        (v0 := k) (v1 := 0)).seq (clearScratch_execBoundedExact (u.data.set dst k))).toExec.runs
        (by simpa [Code.assemble, emitInstr, compileRand] using hrest.cons_tail)
      have hpc_rand : prog[offs u.pc + 3]? = some (.rand r0 r0) := hrest.head
      refine ⟨9, by decide, by decide, fun T hT => ?_, ?_⟩
      · by_cases hT3 : T ≤ 3
        · obtain ⟨mid, hm, _⟩ := runs_split_le h1 hT3
          rw [evalRand, show emb base off slots door u.data =
            embWith base off slots door 0 0 u.data from rfl, runRand_of_runs hm, ProbComp.eval_pure]
          simp
        · rw [show T = 3 + 1 + (T - 4) by omega, evalRand, runRand_add, runRand_add,
            show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
            runRand_of_runs h1, pure_bind, runRand_succ, stepRand_rand_of_fits hpc_rand
              (by simpa [embWith] using hfit'), ProbComp.eval_bind]
          have hsub (k : Fin (u.data.regs src + 1)) :
              ∃ z, runRand w' prog (T - 4)
                (.running ⟨offs u.pc + 3 + 1, embWith base off slots door k.val 0 u.data⟩) =
                pure (.running z) := by
            obtain ⟨z, hz, _⟩ := runs_split_le (hmid_eq k.val) (show T - 4 ≤ 5 by omega)
            exact ⟨z, runRand_of_runs hz⟩
          constructor
          · intro hmem
            simp only [PMF.mem_support_bind_iff] at hmem
            rcases hmem with ⟨c, hc0, hcf⟩
            simp only [runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hc0
            rcases hc0 with ⟨_, ⟨k, _, rfl⟩, rfl⟩
            rw [set_embWith_r0] at hcf
            obtain ⟨z, hz⟩ := hsub k
            rw [hz, ProbComp.eval_pure] at hcf; simp at hcf
          · intro v d3 hmem
            simp only [PMF.mem_support_bind_iff] at hmem
            rcases hmem with ⟨c, hc0, hcf⟩
            simp only [runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hc0
            rcases hc0 with ⟨_, ⟨k, _, rfl⟩, rfl⟩
            rw [set_embWith_r0] at hcf
            obtain ⟨z, hz⟩ := hsub k
            rw [hz, ProbComp.eval_pure] at hcf; simp at hcf
      · rw [show (9 : ℕ) = 3 + 1 + 5 from rfl, runRand_add, runRand_add,
          show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
          runRand_of_runs h1, pure_bind, runRand_succ, stepRand_rand_of_fits hpc_rand
            (by simpa [embWith] using hfit'), stepRand_rand_of_fits hpc hfit]
        simp only [bind_assoc, pure_bind, runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        have hk := hmid_eq k.val
        have hlen5 : ((storeReg φ off dst r0 r1).seq clearScratch).size = 5 := by
          simp [storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
        have hpc9 : offs u.pc + 3 + 1 + 5 = offs (u.pc + 1) := by
          dsimp only [offs]; rw [hsucc]; simp [instrLen]
        rw [hlen5, hpc9] at hk
        rw [set_embWith_r0, runRand_of_runs hk, ProbComp.eval_pure]
    · exact absurd (by simp [stepRand_rand_of_not_fits hpc hfit]) hnf
  | op o =>
    rcases ho : o.eval w u.data with _ | y
    · exact absurd (by simp [stepRand_op_fault hpc ho]) hnf
    have hst : Next w p u ⟨u.pc + 1, y⟩ := by simp [Next, step, hpc, ho]
    obtain ⟨d, hd1, hd2, hr⟩ := next_step_sim φ hw hlay (door := door) hprog hst hb
    refine ⟨d, hd1, hd2, hrun_mid hr, ?_⟩
    rw [runRand_of_runs hr, stepRand_op hpc ho, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_map]
  | jump target =>
    have hst : Next w p u ⟨target, u.data⟩ := by simp [Next, step, hpc]
    obtain ⟨d, hd1, hd2, hr⟩ := next_step_sim φ hw hlay (door := door) hprog hst hb
    refine ⟨d, hd1, hd2, hrun_mid hr, ?_⟩
    rw [runRand_of_runs hr, stepRand_jump hpc, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
  | branch cond target =>
    have hst : Next w p u ⟨if cond.Holds u.data then target else u.pc + 1, u.data⟩ := by
      simp [Next, step, hpc]
    obtain ⟨d, hd1, hd2, hr⟩ := next_step_sim φ hw hlay (door := door) hprog hst hb
    refine ⟨d, hd1, hd2, hrun_mid hr, ?_⟩
    rw [runRand_of_runs hr, stepRand_branch hpc, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_map]

private theorem evalRand_haltedEvent_mono {k : ℕ} (w' : ℕ) (prog : Program B k) (s : State k)
    (E : Set (RandCfg k)) (hE : ∀ cfg ∈ E, ∃ v d, cfg = .halted v d) :
    Monotone fun T => (evalRand w' prog T s).toOuterMeasure E := by
  intro a b hab
  rw [show b = a + (b - a) by omega]
  simp only [PMF.toOuterMeasure_apply, evalRand, runRand_add, ProbComp.eval_bind]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE cfg hc
    simp only [Set.indicator_of_mem hc, PMF.bind_apply]
    refine le_trans ?_
      (le_tsum (f := fun a_1 => (runRand w' prog a (.running s)).eval a_1 *
        (runRand w' prog (b - a) a_1).eval (.halted v d)) (.halted v d))
    simp [runRand_halted]
  · simp [Set.indicator_of_notMem hc]

private theorem randAccessBounded_step {w L : ℕ} {p : Program B r} {s u : State r}
    (hb : RandAccessBounded w L p s)
    (hu : RandCfg.running u ∈ (stepRand w p (.running s)).eval.support) :
    RandAccessBounded w L p u := by
  intro t z hz
  apply hb (t + 1) z
  simp only [evalRand, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨.running u, hu, hz⟩

private theorem compileProgramAt_rand_bounds {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {subWidth : Bool} {w base off slots door L basePC : ℕ}
    (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ hArity subWidth off slots basePC p)) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ hArity subWidth off slots basePC p
    (∀ t s, RandAccessBounded w L p s →
      (RandCfg.faulted ∉ (evalRand w' prog t ⟨offs s.pc, emb base off slots door s.data⟩).support) ∧
      (∀ A, (evalRand w' prog t ⟨offs s.pc, emb base off slots door s.data⟩).toOuterMeasure
        (liftHaltedEvent base off slots A) ≤
        (evalRand w p t s).toOuterMeasure (haltedEvent A))) ∧
    (∀ t s A, RandAccessBounded w L p s →
      (evalRand w p t s).toOuterMeasure (haltedEvent A) ≤
      (evalRand w' prog (dilation * t) ⟨offs s.pc, emb base off slots door s.data⟩).toOuterMeasure
        (liftHaltedEvent base off slots A)) := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ hArity subWidth off slots basePC p
  have hE_lift (A : ℕ × Data r → Prop) : ∀ cfg ∈ liftHaltedEvent base off slots A,
      ∃ v d, cfg = .halted v d := fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩
  have hE_src (A : ℕ × Data r → Prop) : ∀ cfg ∈ haltedEvent A,
      ∃ v d, cfg = .halted v d := fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩
  have hpart1 : ∀ t, ∀ s, RandAccessBounded w L p s →
      RandCfg.faulted ∉ (evalRand w' prog t ⟨offs s.pc, emb base off slots door s.data⟩).support ∧
      ∀ A, (evalRand w' prog t ⟨offs s.pc, emb base off slots door s.data⟩).toOuterMeasure
        (liftHaltedEvent base off slots A) ≤
        (evalRand w p t s).toOuterMeasure (haltedEvent A) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro s hs
      have hs0 := hs 0 s (by simp [evalRand])
      obtain ⟨d, hd1, hd2, hmid, hstep⟩ := rand_step_sim φ hw hlay (door := door) hprog hs0.1 hs0.2
      by_cases hlt : t < d
      · refine ⟨(hmid t hlt).1, fun A => ?_⟩
        rw [PMF.toOuterMeasure_apply]
        have hzero : ∀ cfg, (liftHaltedEvent base off slots A).indicator
            (⇑(evalRand w' prog t ⟨offs s.pc, emb base off slots door s.data⟩)) cfg = 0 := by
          intro cfg
          by_cases hc : cfg ∈ liftHaltedEvent base off slots A
          · obtain ⟨v, d3, rfl, hA⟩ := hc
            rw [Set.indicator_of_mem
              (show RandCfg.halted v d3 ∈ liftHaltedEvent base off slots A from ⟨v, d3, rfl, hA⟩)]
            simpa [PMF.mem_support_iff] using (hmid t hlt).2 v d3
          · simp [Set.indicator_of_notMem hc]
        rw [tsum_eq_zero_iff.mpr hzero]
        exact bot_le
      · have hge : d ≤ t := Nat.le_of_not_lt hlt
        have hlt_sub : t - d < t := by omega
        have heval : evalRand w' prog t ⟨offs s.pc, emb base off slots door s.data⟩ =
            (stepRand w p (.running s)).eval.bind fun cfg =>
              match cfg with
              | .running z => evalRand w' prog (t - d) ⟨offs z.pc, emb base off slots door z.data⟩
              | .halted v d0 => PMF.pure (.halted v (embWith base off slots door v 0 d0))
              | .faulted => PMF.pure .faulted := by
          rw [evalRand, show t = d + (t - d) from (Nat.add_sub_cancel' hge).symm, runRand_add,
            ProbComp.eval_bind, hstep, PMF.bind_map]
          refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
          cases cfg with
          | running z => simp only [evalRand, Function.comp_apply, Nat.add_sub_cancel_left]; rfl
          | halted v d0 => simp [runRand_halted]
          | faulted => simp [runRand_faulted]
        have hsrc : evalRand w p t s =
            (stepRand w p (.running s)).eval.bind fun cfg =>
              match cfg with
              | .running z => evalRand w p (t - 1) z
              | .halted v d0 => PMF.pure (.halted v d0)
              | .faulted => PMF.pure .faulted := by
          rw [evalRand, show t = (t - 1) + 1 by omega, runRand_succ, ProbComp.eval_bind]
          refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
          cases cfg <;> simp only [evalRand, runRand_halted, runRand_faulted, ProbComp.eval_pure,
            Nat.add_sub_cancel]
        constructor
        · rw [heval, PMF.mem_support_bind_iff]
          rintro ⟨cfg, hcfg, hf⟩
          cases cfg with
          | running z => exact (ih (t - d) hlt_sub z (randAccessBounded_step hs hcfg)).1 hf
          | halted v d0 => simp at hf
          | faulted => exact hs0.1 hcfg
        · intro A
          rw [heval, hsrc, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
          refine tsum_le_tsum fun cfg => ?_
          by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
          · cases cfg with
            | running z =>
              gcongr
              exact (ih (t - d) hlt_sub z (randAccessBounded_step hs hcfg)).2 A |>.trans
                (evalRand_haltedEvent_mono w p z (haltedEvent A) (hE_src A) (by omega))
            | halted v d0 =>
              gcongr
              simp only [PMF.toOuterMeasure_apply, PMF.pure_apply, Set.indicator]
              rw [tsum_eq_single (.halted v (embWith base off slots door v 0 d0)) (fun c hc => by
                    split_ifs <;> simp),
                tsum_eq_single (.halted v d0) (fun c hc => by split_ifs <;> simp)]
              by_cases hA : A (v, d0)
              · simp [hA, liftHaltedEvent, haltedEvent, decode_embWith hlay.off_add_le]
              · simp [hA, liftHaltedEvent, haltedEvent, decode_embWith hlay.off_add_le]
            | faulted => exact absurd hcfg hs0.1
          · rw [show (stepRand w p (.running s)).eval cfg = 0 from by
              simpa [PMF.mem_support_iff] using hcfg]; simp
  have hpart2 : ∀ t s A, RandAccessBounded w L p s →
      (evalRand w p t s).toOuterMeasure (haltedEvent A) ≤
      (evalRand w' prog (dilation * t) ⟨offs s.pc, emb base off slots door s.data⟩).toOuterMeasure
        (liftHaltedEvent base off slots A) := by
    intro t
    induction t with
    | zero =>
      intro s A _
      simp [evalRand, PMF.toOuterMeasure_pure_apply, haltedEvent]
    | succ t ih =>
      intro s A hs
      have hs0 := hs 0 s (by simp [evalRand])
      obtain ⟨d, _, hd2, _, hstep⟩ := rand_step_sim φ hw hlay (door := door) hprog hs0.1 hs0.2
      have hsrc : evalRand w p (t + 1) s =
          (stepRand w p (.running s)).eval.bind fun cfg =>
            match cfg with
            | .running z => evalRand w p t z
            | .halted v d0 => PMF.pure (.halted v d0)
            | .faulted => PMF.pure .faulted := by
        rw [evalRand, runRand_succ, ProbComp.eval_bind]
        refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
        cases cfg <;> simp [evalRand, runRand_halted, runRand_faulted]
      have hmid_step : evalRand w' prog (d + dilation * t)
          ⟨offs s.pc, emb base off slots door s.data⟩ =
          (stepRand w p (.running s)).eval.bind fun cfg =>
            match cfg with
            | .running z => evalRand w' prog (dilation * t)
                ⟨offs z.pc, emb base off slots door z.data⟩
            | .halted v d0 => PMF.pure (.halted v (embWith base off slots door v 0 d0))
            | .faulted => PMF.pure .faulted := by
        rw [evalRand, runRand_add, ProbComp.eval_bind, hstep, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
        cases cfg with
        | running z => rfl
        | halted v d0 => simp only [Function.comp_apply, runRand_halted, ProbComp.eval_pure]
        | faulted => simp only [Function.comp_apply, runRand_faulted, ProbComp.eval_pure]
      refine le_trans ?_ (evalRand_haltedEvent_mono w' prog _ _ (hE_lift A)
        (show d + dilation * t ≤ dilation * (t + 1) by simp only [dilation] at hd2 ⊢; omega))
      dsimp only
      rw [hsrc, hmid_step, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun cfg => ?_
      by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
      · cases cfg with
        | running z => gcongr; exact ih z A (randAccessBounded_step hs hcfg)
        | halted v d0 =>
          gcongr
          simp only [PMF.toOuterMeasure_apply, PMF.pure_apply, Set.indicator]
          rw [tsum_eq_single (.halted v d0) (fun c hc => by split_ifs <;> simp),
            tsum_eq_single (.halted v (embWith base off slots door v 0 d0)) (fun c hc => by
              split_ifs <;> simp)]
          by_cases hA : A (v, d0)
          · simp [hA, liftHaltedEvent, haltedEvent, decode_embWith hlay.off_add_le]
          · simp [hA, liftHaltedEvent, haltedEvent, decode_embWith hlay.off_add_le]
        | faulted => exact absurd hcfg hs0.1
      · rw [show (stepRand w p (.running s)).eval cfg = 0 from by
          simpa [PMF.mem_support_iff] using hcfg]; simp
  exact ⟨hpart1, hpart2⟩

private theorem evalRand_reduceProgram_shift {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {subWidth : Bool} {w L : ℕ} (hr : 1 ≤ r) {input : List ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    (p : Program B r) (t : ℕ) :
    evalRand (targetWidth subWidth w) (reduceProgram φ hArity subWidth p) (initBaseSteps + t)
      (.init input) =
    evalRand (targetWidth subWidth w) (reduceProgram φ hArity subWidth p) t
      ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ := by
  have hself := Program.Contains.self (reduceProgram φ hArity subWidth p)
  have hinitLen : ((initBase φ).assemble 0).length = initBaseSteps := by
    simp [Code.length_assemble, initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have hinitSize : (initBase φ).size = initBaseSteps := by
    simp [initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have hinit := (initBase_execBoundedExact φ input r (hlay.base_add_fits.of_le (by omega))
    (L' := targetBound (input.length + 1) r L)).toExec.runs hself.append_left
  simp only [Nat.zero_add, hinitSize] at hinit
  have hinit_r := runRand_of_runs hinit
  simp only [evalRand, runRand_add, ProbComp.eval_bind]
  rw [show (RandCfg.running (State.init input) : RandCfg 3) =
    RandCfg.running ⟨0, Data.init input⟩ from rfl, hinit_r, ProbComp.eval_pure, PMF.pure_bind]

/-- Exact halting-event probability preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_iSup_halted_eq {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w) (hr : 1 ≤ r)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) (A : ℕ × Data r → Prop) :
    (⨆ T : ℕ, (evalRand (targetWidth subWidth w) (reduceProgram φ hArity subWidth p) T
        (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A)) =
      (⨆ T : ℕ, (evalRand w p T (.init input)).toOuterMeasure (haltedEvent A)) := by
  have hinitLen : ((initBase φ).assemble 0).length = initBaseSteps := by
    simp [Code.length_assemble, initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have hself := Program.Contains.self (reduceProgram φ hArity subWidth p)
  have hprog : (reduceProgram φ hArity subWidth p).Contains initBaseSteps
      (compileProgramAt φ hArity subWidth 0 r initBaseSteps p) := by
    simpa [hinitLen] using hself.append_right
  have ⟨h1, h2⟩ := compileProgramAt_rand_bounds φ hw hlay (door := 0) hprog
  have hoffs0 : programOffset φ hArity subWidth 0 r initBaseSteps p 0 = initBaseSteps := by
    simp [programOffset]
  have hmono := evalRand_haltedEvent_mono (targetWidth subWidth w)
    (reduceProgram φ hArity subWidth p) (.init input) (liftHaltedEvent (input.length + 1) 0 r A)
    (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
  apply le_antisymm
  · refine iSup_le fun T => le_trans (hmono (Nat.le_add_left T initBaseSteps)) ?_
    dsimp only
    rw [evalRand_reduceProgram_shift φ hr hlay p T]
    have h1i := h1 T (.init input) hb
    rw [State.init, hoffs0] at h1i
    exact le_trans (h1i.2 A) (le_iSup (fun n => (evalRand w p n (.init input)).toOuterMeasure
      (haltedEvent A)) T)
  · refine iSup_le fun T => ?_
    have h2i := h2 T (.init input) A hb
    rw [State.init, hoffs0] at h2i
    refine le_trans h2i ?_
    rw [← evalRand_reduceProgram_shift φ hr hlay p (dilation * T)]
    exact le_iSup (fun n => (evalRand (targetWidth subWidth w) (reduceProgram φ hArity subWidth p) n
      (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A))
      (initBaseSteps + dilation * T)

/-- Fault-freeness and almost-sure halting preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_almostSurelyHalts {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w) (hr : 1 ≤ r)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input))
    (hash : AlmostSurelyHalts w p (.init input)) :
    AlmostSurelyHalts (targetWidth subWidth w) (reduceProgram φ hArity subWidth p)
      (.init input) := by
  have hinitLen : ((initBase φ).assemble 0).length = initBaseSteps := by
    simp [Code.length_assemble, initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have hself := Program.Contains.self (reduceProgram φ hArity subWidth p)
  have hprog : (reduceProgram φ hArity subWidth p).Contains initBaseSteps
      (compileProgramAt φ hArity subWidth 0 r initBaseSteps p) := by
    simpa [hinitLen] using hself.append_right
  have hinit := (initBase_execBoundedExact φ input r (hlay.base_add_fits.of_le (by omega))
    (L' := targetBound (input.length + 1) r L)).toExec.runs hself.append_left
  simp only [Nat.zero_add] at hinit
  have h1 := (compileProgramAt_rand_bounds φ hw hlay (door := 0) hprog).1
  have hoffs0 : programOffset φ hArity subWidth 0 r initBaseSteps p 0 = initBaseSteps := by
    simp [programOffset]
  refine ⟨fun T => ?_, ?_⟩
  · rw [← ProbComp.support_eval]
    change RandCfg.faulted ∉ (evalRand (targetWidth subWidth w)
      (reduceProgram φ hArity subWidth p) T (.init input)).support
    by_cases hT : T < initBaseSteps
    · obtain ⟨mid, hm, _⟩ := runs_split_le hinit hT.le
      rw [evalRand, show (RandCfg.running (State.init input) : RandCfg 3) =
        RandCfg.running ⟨0, Data.init input⟩ from rfl, runRand_of_runs hm, ProbComp.eval_pure]
      simp
    · rw [show T = initBaseSteps + (T - initBaseSteps) by omega,
        evalRand_reduceProgram_shift φ hr hlay p]
      have h1i := h1 (T - initBaseSteps) (.init input) hb
      rw [State.init, hoffs0] at h1i
      exact h1i.1
  · have hset1 : RandCfg.haltedSet 3 =
        liftHaltedEvent (r := r) (input.length + 1) 0 r (fun _ => True) := by
      ext cfg; simp [RandCfg.haltedSet, liftHaltedEvent]
    have hset2 : RandCfg.haltedSet r = haltedEvent (fun _ => True) := by
      ext cfg; simp [RandCfg.haltedSet, haltedEvent]
    rw [hset1, reduceProgram_iSup_halted_eq φ hw hr hlay hb, ← hset2]
    exact hash.2

private theorem runningSet_add_haltedSet {k : ℕ} (μ : PMF (RandCfg k))
    (hnf : RandCfg.faulted ∉ μ.support) :
    μ.toOuterMeasure (RandCfg.runningSet k) + μ.toOuterMeasure (RandCfg.haltedSet k) = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  convert μ.tsum_coe using 1
  congr 1; ext cfg
  cases cfg with
  | running u => simp [RandCfg.runningSet, RandCfg.haltedSet]
  | halted v d => simp [RandCfg.runningSet, RandCfg.haltedSet]
  | faulted =>
    simp [RandCfg.runningSet, RandCfg.haltedSet,
      show μ .faulted = 0 from by simpa [PMF.mem_support_iff] using hnf]

private theorem randFaultFree_of_accessBounded {w L : ℕ} {p : Program B r} {s : State r}
    (hb : RandAccessBounded w L p s) (t : ℕ) :
    RandCfg.faulted ∉ (evalRand w p t s).support := by
  induction t generalizing s with
  | zero => simp [evalRand]
  | succ t ih =>
    simp only [evalRand, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    rintro ⟨cfg, hcfg, hf⟩
    cases cfg with
    | running u => exact ih (randAccessBounded_step hb hcfg) hf
    | halted => simp [runRand_halted] at hf
    | faulted => exact (hb 0 s (by simp [evalRand])).1 hcfg

private theorem tsum_nat_le_mul_add {f g : ℕ → ℝ≥0∞} {d c : ℕ} (hd : 0 < d)
    (hf1 : ∀ i < c, f i ≤ 1) (hfg : ∀ t (j : Fin d), f (c + (d * t + j.val)) ≤ g t) :
    ∑' t, f t ≤ (d : ℝ≥0∞) * ∑' t, g t + c := by
  have hhts : ∀ k, ∑ i ∈ Finset.range k, f i + ∑' t, f (k + t) = ∑' t, f t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, ← ih]
      congr 1
      rw [tsum_eq_add_tsum_ite (f := fun t => f (k + t)) 0, Nat.add_zero]
      congr 1
      have hs : ∑' t : ℕ, (if t.succ = 0 then 0 else f (k + t.succ)) =
          ∑' x : ℕ, if x = 0 then 0 else f (k + x) :=
        Nat.succ_injective.tsum_eq
          (f := fun x : ℕ => if x = 0 then 0 else f (k + x)) fun y hy => by
            cases y with
            | zero => simp at hy
            | succ n => exact ⟨n, rfl⟩
      refine (tsum_congr fun t => by
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero t))]
        exact congrArg f (by omega)).trans
        (hs.trans (tsum_congr fun x => by by_cases hx : x = 0 <;> simp [hx]))
  rw [← hhts c, add_comm]
  refine add_le_add ?_ ?_
  · let e : ℕ × Fin d ≃ ℕ :=
      { toFun := fun p => d * p.1 + p.2.val
        invFun := fun n => (n / d, ⟨n % d, Nat.mod_lt _ hd⟩)
        left_inv := fun ⟨q, r⟩ => Prod.ext (by
          dsimp only; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, Nat.add_zero])
          (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun n => Nat.div_add_mod n d }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t => ?_
    rw [tsum_fintype]
    calc ∑ j : Fin d, f (c + (d * t + j.val))
        ≤ ∑ _j : Fin d, g t := Finset.sum_le_sum fun j _ => hfg t j
      _ = (d : ℝ≥0∞) * g t := by simp [Finset.card_univ]
  · calc ∑ i ∈ Finset.range c, f i
        ≤ ∑ _i ∈ Finset.range c, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i hi => hf1 i (Finset.mem_range.mp hi)
      _ = c := by simp

/-- Expected-time dilation `expectedTime ≤ 14 * T + 6` for randomized flat `reduceProgram`. -/
theorem reduceProgram_expectedTime_le {hArity : ∀ f : B.Op, B.Arity f ≤ 2} {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w) (hr : 1 ≤ r)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    expectedTime (targetWidth subWidth w) (reduceProgram φ hArity subWidth p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps := by
  let w' := targetWidth subWidth w
  let p' := reduceProgram φ hArity subWidth p
  have hinitLen : ((initBase φ).assemble 0).length = initBaseSteps := by
    simp [Code.length_assemble, initBase, clearScratch, Code.size, Cslib.Program.Code.size]
  have hself := Program.Contains.self p'
  have hprog : p'.Contains initBaseSteps
      (compileProgramAt φ hArity subWidth 0 r initBaseSteps p) := by
    simpa [p', reduceProgram, hinitLen] using hself.append_right
  have ⟨h1, h2⟩ := compileProgramAt_rand_bounds φ hw hlay (door := 0) hprog
  have hoffs0 : programOffset φ hArity subWidth 0 r initBaseSteps p 0 = initBaseSteps := by
    simp [programOffset]
  have h1' := fun t => by simpa [State.init, hoffs0] using h1 t (.init input) hb
  have h2' := fun t A => by simpa [State.init, hoffs0] using h2 t (.init input) A hb
  have hrun_le (t : ℕ) (j : Fin dilation) :
      (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
        (RandCfg.runningSet 3) ≤
      (evalRand w p t (.init input)).toOuterMeasure (RandCfg.runningSet r) := by
    rw [evalRand_reduceProgram_shift φ hr hlay p]
    have h1i := (h1 (dilation * t + j.val) (.init input) hb)
    rw [State.init, hoffs0] at h1i
    have hnf' := h1i.1
    have hnf : RandCfg.faulted ∉ (evalRand w p t (.init input)).support :=
      randFaultFree_of_accessBounded hb t
    have hsum1 := runningSet_add_haltedSet _ hnf'
    have hsum2 := runningSet_add_haltedSet _ hnf
    have hhal : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≤
        (evalRand w' p' (dilation * t + j.val)
          ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩).toOuterMeasure
          (RandCfg.haltedSet 3) := by
      have hset1 : RandCfg.haltedSet 3 =
          liftHaltedEvent (r := r) (input.length + 1) 0 r (fun _ => True) := by
        ext cfg; simp [RandCfg.haltedSet, liftHaltedEvent]
      have hset2 : RandCfg.haltedSet r = haltedEvent (fun _ => True) := by
        ext cfg; simp [RandCfg.haltedSet, haltedEvent]
      rw [hset1, hset2]
      exact (h2' t (fun _ => True)).trans
        (evalRand_haltedEvent_mono w' p'
          ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩
          (liftHaltedEvent (r := r) (input.length + 1) 0 r fun _ => True)
          (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (Nat.le_add_right _ _))
    have hle1 : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (by rw [← hsum2]; exact le_add_self) ENNReal.one_lt_top)
    have hle2 : (evalRand w' p' (dilation * t + j.val)
        ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩).toOuterMeasure
        (RandCfg.haltedSet 3) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (by rw [← hsum1]; exact le_add_self) ENNReal.one_lt_top)
    exact ENNReal.le_of_add_le_add_right hle1 (by
      calc (evalRand w' p' (dilation * t + j.val)
              ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩).toOuterMeasure
              (RandCfg.runningSet 3) +
            (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r)
          ≤ (evalRand w' p' (dilation * t + j.val)
              ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩).toOuterMeasure
              (RandCfg.runningSet 3) +
            (evalRand w' p' (dilation * t + j.val)
              ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩).toOuterMeasure
              (RandCfg.haltedSet 3) := add_le_add_right hhal _
        _ = 1 := hsum1
        _ = _ := hsum2.symm)
  exact tsum_nat_le_mul_add (d := dilation) (c := initBaseSteps) (by decide)
    (fun i _ => by
      rw [PMF.toOuterMeasure_apply, ← (evalRand w' p' i (.init input)).tsum_coe]
      exact tsum_le_tsum fun cfg => Set.indicator_le_self _ _ cfg)
    hrun_le

private theorem randAccessBounded_of_faultFree {w : ℕ} {p : Program B r} {input : List ℕ}
    (hfit : InputFits w input) (hff : RandFaultFree w p (.init input)) :
    RandAccessBounded w (2 ^ w) p (.init input) := by
  have hbnd : ∀ t u,
      RandCfg.running u ∈ (evalRand w p t (.init input)).support → u.data.Bounded w := by
    intro t
    induction t with
    | zero =>
      intro u hu
      have heq : u = .init input := by simpa [evalRand] using hu
      subst heq
      exact Data.Bounded.init hfit
    | succ t ih =>
      intro u hu
      rw [evalRand, show t + 1 = t + 1 from rfl, runRand_add, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hu
      rcases hu with ⟨cfg, hcfg, hstep⟩
      cases cfg with
      | running z =>
        have hz := ih z hcfg
        rcases hpc : p[z.pc]? with _ | instr
        · simp [runRand_succ, stepRand_none hpc] at hstep
        cases instr with
        | op o =>
          rcases ho : o.eval w z.data with _ | y
          · simp [runRand_succ, stepRand_op_fault hpc ho] at hstep
          have heq : u = ⟨z.pc + 1, y⟩ := by simpa [runRand_succ, stepRand_op hpc ho] using hstep
          subst heq
          exact Next.bounded (p := p) (by simp [Next, step, hpc, ho]) hz
        | jump target =>
          have heq : u = ⟨target, z.data⟩ := by simpa [runRand_succ, stepRand_jump hpc] using hstep
          subst heq
          exact hz
        | branch c target =>
          have heq : u = ⟨if c.Holds z.data then target else z.pc + 1, z.data⟩ := by
            simpa [runRand_succ, stepRand_branch hpc] using hstep
          subst heq
          exact hz
        | halt i => simp [runRand_succ, stepRand_halt hpc] at hstep
        | rand dst src =>
          by_cases hf : Fits w (z.data.regs src)
          · have hk : ∃ k : Fin (z.data.regs src + 1), ⟨z.pc + 1, z.data.set dst k.val⟩ = u := by
              simpa [runRand_succ, stepRand_rand_of_fits hpc hf] using hstep
            rcases hk with ⟨k, rfl⟩
            exact hz.set (hf.of_le (Nat.lt_succ_iff.mp k.isLt))
          · simp [runRand_succ, stepRand_rand_of_not_fits hpc hf] at hstep
      | halted => simp [runRand_halted] at hstep
      | faulted => simp [runRand_faulted] at hstep
  intro t u hu
  refine ⟨fun hf => hff (t + 1) ?_, fun o hop => ?_⟩
  · rw [← ProbComp.support_eval]
    rw [runRand_add, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨.running u, hu, by simpa [runRand_succ] using hf⟩
  · have hub := hbnd t u hu
    cases o with
    | const | copy | alu => trivial
    | load _ addr | store addr _ => exact hub.1 addr

/-- No-headroom randomized flat-program expected-time corollary under contiguous `M`-bit memory
(`S * w ≤ M ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w`. -/
theorem reduceProgram_expectedTime_le_of_bitSpace {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w S M : ℕ} (hr : 1 ≤ r) {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSM : S * w ≤ M) (hMw : M ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (hb : RandAccessBounded w S p (.init input)) :
    expectedTime w (reduceProgram φ hArity false p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ (subWidth := false) (fun hc => by cases hc) hr
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSM hMw hw2 hrw) hb

/-- No-headroom randomized flat-program expected-time corollary at word width `w + 1` (assuming
only `InputFits w input`, `RandFaultFree w p (.init input)`, `1 ≤ r`, and `r < 2 ^ w`). -/
theorem reduceProgram_expectedTime_le_succ_width {hArity : ∀ f : B.Op, B.Arity f ≤ 2}
    {w : ℕ} (hw : WidthSuccSpec B w) (hr : 1 ≤ r) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (hff : RandFaultFree w p (.init input)) :
    expectedTime (w + 1) (reduceProgram φ hArity true p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ (subWidth := true) (fun _ => hw) hr
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw)
    (randAccessBounded_of_faultFree hfit hff)

end Compile

end Cslib.WordRAM.RegisterReduce

end

