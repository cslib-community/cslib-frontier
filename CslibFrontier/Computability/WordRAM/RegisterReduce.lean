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
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases

/-!
# Constant-factor register-count reduction for the word RAM

Compiles any `r`-register word-RAM program over a basis `B` of maximum operation arity at most `2`
that simulates `exactAdditive` (covering `Basis.additive`, `Basis.arithmetic`, `Basis.standard`,
and `Basis.exact`) down to `3` physical registers (`r0`, `r1`, `rBase`).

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
`ExecCodeDistBounded` bounds preserving the target frontier `targetBound base slots L` (including
unbounded geometric loops).

Structured bounds (`compileCode_execBoundedExact`, `compileCode_execBounded`,
`reduceCode_execBounded`, `compileCode_execRandBounded`, and `compileCode_execCodeDistBounded`)
carry the explicit target access bound `targetBound base slots L` (which equals `L + slots` when
`base ≤ L`, via `targetBound_eq_add_of_le`). Flat `reduceProgram_*` corollaries and
`reduceCode_executes*`
wrap the repository's unbounded `Executes` / `expectedTime` predicates and therefore certify
source-headroom discharge, time dilation, fault-freeness, and output or halting-event preservation.

Optional `subWidth = true` runs the compiled program at word width `w + 1`, emulating any
`ReadsWidth` operation returning `w` by subtracting `1` (assuming `WidthSuccSpec B w` for abstract
bases), which discharges all memory-address headroom conditions on unrestricted runs whenever
`r < 2 ^ w`. At the original width `w`, `FitsLayout.of_bitSpace` discharges headroom for contiguous
`S`-word memory (`S * w ≤ 2 ^ w`) once `2 ≤ w` and `2 * slots < 2 ^ w`.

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
  `Cslib.WordRAM.RegisterReduce.compileProgramAt_length_le`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_length_le`: linear code-size bounds.
* `Cslib.WordRAM.RegisterReduce.compileCode_execBoundedExact`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execWithin_succ_width`: deterministic structured
  simulation (with explicit `targetBound` certificate).
* `Cslib.WordRAM.RegisterReduce.compileCode_execRandBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDistBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDist`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execCodeDist_succ_width`: structured randomized
  simulation preserving the exact output oracle tree on finite runs and lifting access-bounded
  `ExecCodeDistBounded` with explicit target frontier `targetBound base slots L`.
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
  let sym : exactAdditive.Op := ⟨.bin .add, List.mem_cons_self⟩
  .alu (φ.map sym) d (fun a => ![i, j] (Fin.cast (φ.arity_map sym) a))

/-- Simulated non-underflowing subtraction instruction `d ← i - j`. -/
@[expose] def subOp {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) : Op B r :=
  let sym : exactAdditive.Op := ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩
  .alu (φ.map sym) d (fun a => ![i, j] (Fin.cast (φ.arity_map sym) a))

theorem addOp_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) :
    ¬(addOp φ d i j).ReadsWidth := fun h => by
  cases φ.readsWidth_of_map ⟨.bin .add, List.mem_cons_self⟩ h

theorem subOp_not_readsWidth {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r) :
    ¬(subOp φ d i j).ReadsWidth := fun h => by
  cases φ.readsWidth_of_map ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩ h

private theorem eval_exactBinOp {B : Basis} {r w v : ℕ} (φ : exactAdditive.Simulates B)
    (sym : exactAdditive.Op) (har : exactAdditive.Arity sym = 2) (d i j : Fin r) (x : Data r)
    (hex : exactAdditive.interp w sym (fun a => ![x.regs i, x.regs j] (Fin.cast har a)) = some v)
    (hfit : Fits w v) :
    (Op.alu (φ.map sym) d (fun a => ![i, j] (Fin.cast ((φ.arity_map sym).trans har) a))).eval w x =
      some (x.set d v) := by
  have h := φ.eval_some w sym _ hex
  have harg : (x.regs ∘ fun a => ![i, j] (Fin.cast ((φ.arity_map sym).trans har) a)) =
      fun a => ![x.regs i, x.regs j] (Fin.cast har (Fin.cast (φ.arity_map sym) a)) := by
    have h2 : ∀ b : Fin 2, x.regs (![i, j] b) = ![x.regs i, x.regs j] b := by
      intro b
      fin_cases b <;> rfl
    exact funext fun a => h2 _
  rw [Op.eval_alu, harg, h]
  exact Data.put_of_fits hfit

theorem eval_addOp {B : Basis} {r w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r)
    (x : Data r) (hfit : Fits w (x.regs i + x.regs j)) :
    (addOp φ d i j).eval w x = some (x.set d (x.regs i + x.regs j)) :=
  eval_exactBinOp φ ⟨.bin .add, List.mem_cons_self⟩ rfl d i j x rfl hfit

theorem eval_subOp {B : Basis} {r w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin r)
    (x : Data r) (hle : x.regs j ≤ x.regs i) (hfit : Fits w (x.regs i - x.regs j)) :
    (subOp φ d i j).eval w x = some (x.set d (x.regs i - x.regs j)) :=
  eval_exactBinOp φ ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩ rfl d i j x
    (by simp [exactAdditive, Basis.restrict, Basis.exact, StandardOp.evalExact, BinOp.evalExact,
      hle]) hfit

theorem arity_le_two_additive (f : Basis.additive.Op) : Basis.additive.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩
  cases f <;> simp [Basis.additive, Basis.restrict, Basis.standard, StandardOp.arity]

theorem arity_le_two_arithmetic (f : Basis.arithmetic.Op) : Basis.arithmetic.Arity f ≤ 2 := by
  rcases f with ⟨f, _⟩
  cases f <;> simp [Basis.arithmetic, Basis.restrict, Basis.standard, StandardOp.arity]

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

private theorem fits_targetWidth {subWidth : Bool} {w v : ℕ} (h : Fits w v) :
    Fits (targetWidth subWidth w) v := by
  cases subWidth
  · exact h
  · exact h.mono (Nat.le_succ w)

/-- Upper address bound for the translated execution given source bound `L`. -/
@[expose] def targetBound (base slots L : ℕ) : ℕ :=
  max (base + slots) (shiftAddr base slots L)

/-- When `base ≤ L`, the target address frontier simplifies to `L + slots`. -/
theorem targetBound_eq_add_of_le {base slots L : ℕ} (h : base ≤ L) :
    targetBound base slots L = L + slots := by
  simp only [targetBound, shiftAddr_ge h]
  omega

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

/-- Discharge headroom automatically at the same word width `w` when contiguous `S`-word memory
satisfies `S * w ≤ 2 ^ w`, `2 ≤ w`, and `2 * slots < 2 ^ w`. -/
theorem of_bitSpace {r w base off slots S : ℕ} (hoff : off + r ≤ slots)
    (hbase : base ≤ S) (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hslots : 2 * slots < 2 ^ w) :
    FitsLayout r w base off slots S := by
  have hS : S ≤ 2 ^ w / w := (Nat.le_div_iff_mul_le (by omega)).mpr hSw
  have hdiv : 2 ^ w / w ≤ 2 ^ w / 2 := Nat.div_le_div_left hw2 (by decide)
  have hfit : Fits w (S + slots) := by
    rw [fits_iff]
    omega
  exact of_bound hoff (hfit.of_le (by omega)) hfit.le

/-- Discharge headroom unconditionally at word width `w + 1` whenever `base ≤ 2 ^ w` and
`slots < 2 ^ w`. -/
theorem of_succWidth {r w base off slots : ℕ} (hoff : off + r ≤ slots)
    (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w) :
    FitsLayout r (w + 1) base off slots (2 ^ w) := by
  have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by
    rw [Nat.pow_succ]
    omega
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
  · rw [shiftAddr_lt h]
    omega
  · rw [shiftAddr_ge (by omega), shiftAddr_ge (by omega)]
    omega

theorem slot_lt_targetBound {r base off slots L : ℕ} (hoff : off + r ≤ slots) (j : Fin r) :
    base + off + j.val < targetBound base slots L := by
  unfold targetBound
  omega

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
      · refine (Function.update_of_ne (fun heq => ha ?_) _ _).symm
        have := congrArg Fin.val heq
        simp only at this
        omega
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
    Function.Injective fun x => embWith base off slots door (f0 x) (f1 x) x := fun _ _ h => by
  simpa only [decode_embWith hoff] using congrArg (decode (r := r) base off slots) h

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
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

@[simp] private theorem set_embWith_r1 {r base off slots door v0 v1 v : ℕ} (x : Data r) :
    (embWith base off slots door v0 v1 x).set r1 v = embWith base off slots door v0 v x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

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
(`1` instruction if below `rBase`, `4` otherwise; static size `4`). -/
@[expose] def translateAddr (slots : ℕ) : Code B 3 :=
  .branch (.lt r0 rBase) .skip
    (.seq (.op (.const r1 slots)) (.op (addOp φ r0 r0 r1)))

/-- Extract the two source registers compared by a condition (also consumed by the resizable
reduction in `Cslib.WordRAM.Resizable.RegisterReduce`). -/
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

/-- Load up to two ALU source registers into physical scratch registers `r0` and `r1` (exposed for
unfolding in `Cslib.WordRAM.Resizable.RegisterReduce`). -/
@[expose] def loadAluArgs (off : ℕ) : (k : ℕ) → (Fin k → Fin r) → Code B 3
  | 0, _ => .skip
  | 1, args => loadReg φ off (args 0) r0
  | 2, args => .seq (loadReg φ off (args 0) r0) (loadReg φ off (args 1) r1)
  | _ + 3, _ => .skip

/-- Compile an ALU instruction of arity at most `2` into `Code B 3`. When `subWidth` is `true`
and `B.ReadsWidth f`, subtract `1` from the result to emulate width `w` at width `w + 1` (exposed
for unfolding in `Cslib.WordRAM.Resizable.RegisterReduce`). -/
@[expose] def compileAlu (subWidth : Bool) (off : ℕ) (f : B.Op) (d : Fin r)
    (args : Fin (B.Arity f) → Fin r) : Code B 3 :=
  let evalOp : Code B 3 := .op (.alu f r0 fun i => if i.val = 0 then r0 else r1)
  let adj : Code B 3 :=
    if subWidth && decide (B.ReadsWidth f) then
      .seq evalOp (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
    else evalOp
  .seq (loadAluArgs φ off (B.Arity f) args)
    (.seq adj (.seq (storeReg φ off d r0 r1) clearScratch))

/-- Compile a single deterministic Word-RAM operation into `Code B 3`. -/
@[expose] def compileOp (subWidth : Bool) (off slots : ℕ) : Op B r → Code B 3
  | .const d v => .seq (.op (.const r0 v)) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .copy d s => .seq (loadReg φ off s r0) (.seq (storeReg φ off d r0 r1) clearScratch)
  | .alu f d args => compileAlu φ subWidth off f d args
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

private abbrev compiledLoopBody (subWidth : Bool) (off slots : ℕ) (t : Cond r)
    (body' : Code B 3) : Code B 3 :=
  let _ := subWidth
  let _ := slots
  .seq clearScratch (.seq body' (loadCond φ off t))

/-- Compile structured `Code B r` into `Code B 3` storing virtual registers in `[base + off,
base + off + r)` and shifting addresses `a ≥ base` by `slots`. -/
@[expose] def compileCode (subWidth : Bool) (off slots : ℕ) : Code B r → Code B 3
  | .skip => .skip
  | .op o => compileOp φ subWidth off slots o
  | .rand dst src => compileRand φ off dst src
  | .seq c₁ c₂ => .seq (compileCode subWidth off slots c₁) (compileCode subWidth off slots c₂)
  | .branch t pos neg =>
    .seq (loadCond φ off t)
      (.branch (condOp t)
        (.seq clearScratch (compileCode subWidth off slots pos))
        (.seq clearScratch (compileCode subWidth off slots neg)))
  | .loop t body =>
    .seq (loadCond φ off t)
      (.seq (.loop (condOp t)
        (.seq clearScratch (.seq (compileCode subWidth off slots body) (loadCond φ off t))))
        clearScratch)
  | .loopUntil t body =>
    .seq (loadCond φ off t)
      (.seq (.loopUntil (condOp t)
        (.seq clearScratch (.seq (compileCode subWidth off slots body) (loadCond φ off t))))
        clearScratch)

/-- Standalone prologue caching `mem[0] + 1 = input.length + 1` in `rBase` and clearing `r0`, `r1`
(`6` instructions). -/
@[expose] def initBase : Code B 3 :=
  .seq (.op (.const r0 0))
    (.seq (.op (.load rBase r0))
      (.seq (.op (.const r1 1))
        (.seq (.op (addOp φ rBase rBase r1)) clearScratch)))

/-- Standalone `3`-register program compiled from structured `c : Code B r` returning `out`. -/
@[expose] def reduceCode (subWidth : Bool) (c : Code B r) (out : Fin r) : Program B 3 :=
  Code.program (.seq (initBase φ) (.seq (compileCode φ subWidth 0 r c) (loadReg φ 0 out r0))) r0

/-! ### Static size, width-read, and randomness-freeness properties -/

@[simp] private theorem size_clearScratch : (clearScratch (B := B)).size = 2 := rfl
@[simp] private theorem size_loadReg (off : ℕ) (j : Fin r) (dst : Fin 3) :
    (loadReg φ off j dst).size = 3 := rfl
@[simp] private theorem size_storeReg (off : ℕ) (j : Fin r) (val tmp : Fin 3) :
    (storeReg φ off j val tmp).size = 3 := rfl
@[simp] private theorem size_translateAddr (slots : ℕ) : (translateAddr φ slots).size = 4 := rfl
@[simp] private theorem size_loadCond (off : ℕ) (t : Cond r) : (loadCond φ off t).size = 6 := rfl
@[simp] private theorem size_initBase : (initBase φ).size = initBaseSteps := rfl

private theorem size_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).size ≤ 6
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, Code.size, Cslib.Program.Code.size]

private theorem size_compileOp (subWidth : Bool) (off slots : ℕ) (o : Op B r) :
    (compileOp φ subWidth off slots o).size ≤ dilation := by
  cases o with
  | alu f d args =>
    have hc := size_loadAluArgs φ off (B.Arity f) args
    unfold compileOp compileAlu
    dsimp only
    split_ifs <;>
      simp only [Code.size, Cslib.Program.Code.size, size_storeReg, size_clearScratch,
        dilation] at hc ⊢ <;>
      omega
  | const | copy | load | store => simp [compileOp, dilation, Code.size, Cslib.Program.Code.size]

theorem compileCode_size_le (subWidth : Bool) (off slots : ℕ) (c : Code B r) :
    (compileCode φ subWidth off slots c).size ≤ dilation * c.size := by
  induction c with
  | skip => simp [compileCode, Code.size, Cslib.Program.Code.size]
  | op o => simpa [compileCode, Code.size, Cslib.Program.Code.size] using
      size_compileOp φ subWidth off slots o
  | rand => simp [compileCode, compileRand, dilation, Code.size, Cslib.Program.Code.size]
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, dilation] at *
    omega
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, Code.size, Cslib.Program.Code.size, size_loadCond,
      size_clearScratch, dilation] at *
    omega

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

private theorem not_readsWidth_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), ¬(loadAluArgs φ off k args).ReadsWidth
  | 0, _ | _ + 3, _ => id
  | 1, _ => not_readsWidth_loadReg φ _ _ _
  | 2, _ => fun h => h.elim (not_readsWidth_loadReg φ _ _ _) (not_readsWidth_loadReg φ _ _ _)

private theorem not_readsWidth_compileOp (off slots : ℕ) {o : Op B r} (ho : ¬o.ReadsWidth) :
    ¬(compileOp φ false off slots o).ReadsWidth := by
  cases o with
  | const => rintro (h | h | h | h) <;> first | exact h | exact not_readsWidth_storeReg φ _ _ _ _ h
  | copy => rintro (h | h | h | h) <;> first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
  | load =>
    rintro (h | (h | h | h) | h | h | h | h) <;>
      first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
            | exact addOp_not_readsWidth φ _ _ _ h
  | store =>
    rintro (h | (h | h | h) | h | h | h | h) <;>
      first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
            | exact addOp_not_readsWidth φ _ _ _ h
  | alu =>
    rintro (h | h | h | h | h) <;>
      first | exact h | exact ho h | exact not_readsWidth_loadAluArgs φ _ _ _ h
            | exact not_readsWidth_storeReg φ _ _ _ _ h

theorem compileCode_not_readsWidth (off slots : ℕ) {c : Code B r} (hc : ¬c.ReadsWidth) :
    ¬(compileCode φ false off slots c).ReadsWidth := by
  induction c with
  | skip => exact id
  | op => exact not_readsWidth_compileOp φ off slots hc
  | rand => rintro (h | h | h | h | h) <;> first | exact h | exact not_readsWidth_loadReg φ _ _ _ h
  | seq _ _ ih1 ih2 =>
    simp only [compileCode, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | branch _ _ _ ih1 ih2 =>
    simp only [compileCode, loadCond, clearScratch, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨⟨not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩,
      ⟨⟨id, id⟩, ih1 hc.1⟩, ⟨⟨id, id⟩, ih2 hc.2⟩⟩
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, loadCond, clearScratch, Code.ReadsWidth, not_or] at hc ⊢
    exact ⟨⟨not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩,
      ⟨⟨id, id⟩, ih hc, not_readsWidth_loadReg φ _ _ _, not_readsWidth_loadReg φ _ _ _⟩, id, id⟩

private theorem isRandFree_loadAluArgs (off : ℕ) :
    ∀ (k : ℕ) (args : Fin k → Fin r), (loadAluArgs φ off k args).IsRandFree
  | 0, _ | 1, _ | 2, _ | _ + 3, _ => by simp [loadAluArgs, loadReg, Code.IsRandFree]

theorem compileCode_isRandFree (subWidth : Bool) (off slots : ℕ) {c : Code B r}
    (hc : c.IsRandFree) : (compileCode φ subWidth off slots c).IsRandFree := by
  induction c with
  | skip => trivial
  | rand => exact hc.elim
  | op o =>
    cases o with
    | const | copy | load | store =>
      simp [compileCode, compileOp, loadReg, storeReg, translateAddr, clearScratch, Code.IsRandFree]
    | alu =>
      unfold compileCode compileOp compileAlu
      dsimp only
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

private theorem slotAddr_seq {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) (dst : Fin 3)
    (hd : dst ≠ rBase) (op3 : Op B 3) (t : Data 3)
    (hb3 : op3.BoundedAccess (targetBound base slots L)
      ((embWith base off slots door v0 v1 x).set dst (base + off + j.val)))
    (he3 : op3.eval w'
      ((embWith base off slots door v0 v1 x).set dst (base + off + j.val)) = some t) :
    ExecBoundedExact w' (targetBound base slots L)
      (.seq (.op (.const dst (off + j.val))) (.seq (.op (addOp φ dst dst rBase)) (.op op3)))
      (embWith base off slots door v0 v1 x) t 3 := by
  let s := embWith base off slots door v0 v1 x
  have h1 := ebConst (B := B) (L' := targetBound base slots L) dst s (hlay.slot_off_fits j)
  have hadd : (addOp φ dst dst rBase).eval w' (s.set dst (off + j.val)) =
      some (s.set dst (base + off + j.val)) := by
    have h := eval_addOp φ dst dst rBase (s.set dst (off + j.val)) (by
      simp only [Data.set_regs, Function.update_self, Function.update_of_ne hd.symm]
      rw [Nat.add_comm]
      exact hlay.slot_addr_fits j)
    rw [show (s.set dst (off + j.val)).regs dst + (s.set dst (off + j.val)).regs rBase =
      base + off + j.val by
      simp only [Data.set_regs, Function.update_self, Function.update_of_ne hd.symm,
        show s.regs rBase = base from rfl]
      omega] at h
    simpa only [Data.set, Function.update_idem] using h
  exact h1.seq ((ExecBoundedExact.op (o := addOp φ dst dst rBase) trivial hadd).seq
    (ExecBoundedExact.op hb3 he3))

theorem clearScratch_execBoundedExact {w' L' base off slots door v0 v1 : ℕ} (x : Data r) :
    ExecBoundedExact (B := B) w' L' clearScratch (embWith base off slots door v0 v1 x)
      (emb base off slots door x) 2 := by
  have h1 := ebConst (B := B) (w' := w') (L' := L') r0
    (embWith base off slots door v0 v1 x) (fits_zero w')
  have h2 := ebConst (B := B) (w' := w') (L' := L') r1
    (embWith base off slots door 0 v1 x) (fits_zero w')
  rw [set_embWith_r0] at h1
  rw [set_embWith_r1] at h2
  exact h1.seq h2

theorem loadReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r0)
      (embWith base off slots door v0 v1 x) (embWith base off slots door (x.regs j) v1 x) 3 :=
  slotAddr_seq φ hlay x j r0 (by decide) (.load r0 r0) _
    (by rw [set_embWith_r0]; exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r0, Op.eval_load]
      simp only [embWith, Matrix.cons_val_zero, embMem_slot hlay.off_add_le]
      exact congrArg some (set_embWith_r0 x))

theorem loadReg_r1_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (loadReg φ off j r1)
      (embWith base off slots door v0 v1 x) (embWith base off slots door v0 (x.regs j) x) 3 :=
  slotAddr_seq φ hlay x j r1 (by decide) (.load r1 r1) _
    (by rw [set_embWith_r1]; exact slot_lt_targetBound hlay.off_add_le j)
    (by
      rw [set_embWith_r1, Op.eval_load]
      simp only [embWith, Matrix.cons_val_one, Matrix.cons_val_zero, embMem_slot hlay.off_add_le]
      exact congrArg some (set_embWith_r1 x))

theorem storeReg_r0_execBoundedExact {w' base off slots door v0 v1 L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (j : Fin r) :
    ExecBoundedExact w' (targetBound base slots L) (storeReg φ off j r0 r1)
      (embWith base off slots door v0 v1 x)
      (embWith base off slots door v0 (base + off + j.val) (x.set j v0)) 3 :=
  slotAddr_seq φ hlay x j r1 (by decide) (.store r1 r0) _
    (by rw [set_embWith_r1]; exact slot_lt_targetBound hlay.off_add_le j)
    (by rw [set_embWith_r1]; exact congrArg some (Data.ext rfl
      (embMem_update_slot hlay.off_add_le x j v0)))

private theorem storeAndClear_exec {w' base off slots door v v1' L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) (d : Fin r) :
    ExecBoundedExact w' (targetBound base slots L)
      (.seq (storeReg φ off d r0 r1) clearScratch)
      (embWith base off slots door v v1' x) (emb base off slots door (x.set d v)) 5 :=
  (storeReg_r0_execBoundedExact φ hlay x d).seq (clearScratch_execBoundedExact _)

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
      simpa only [x1, set_embWith_r0, show x1.regs r0 = a from rfl,
        show x1.regs r1 = slots from rfl] using eval_addOp φ r0 r0 r1 x1 (hlay.addr_fits a ha hge)
    exact ExecBoundedExact.branch_neg hlt
      (h1.seq (ExecBoundedExact.op (o := addOp φ r0 r0 r1) trivial hadd))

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
  let x0 : Data 3 := .init input
  have hx1 := ebConst (B := B) (L' := max 1 L') r0 x0 (fits_zero w')
  have hx2 : ExecBoundedExact (B := B) w' (max 1 L') (.op (.load rBase r0)) (x0.set r0 0)
      ((x0.set r0 0).set rBase input.length) 1 :=
    ExecBoundedExact.op (o := .load rBase r0) (by simp [Op.BoundedAccess]) (by simp [x0, Data.init])
  have hx3 := ebConst (B := B) (L' := max 1 L') r1 ((x0.set r0 0).set rBase input.length)
    (hfit.of_le (Nat.succ_le_succ (Nat.zero_le _)))
  rw [show ((x0.set r0 0).set rBase input.length).set r1 1 = ⟨![0, 1, input.length], x0.mem⟩ from
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl] at hx3
  have hadd : (addOp φ rBase rBase r1).eval w' ⟨![0, 1, input.length], x0.mem⟩ =
      some (embWith (r := r') (input.length + 1) 0 r' 0 0 1 (.init input)) := by
    have h := eval_addOp φ rBase rBase r1 ⟨![0, 1, input.length], x0.mem⟩ hfit
    exact h.trans (congrArg some (Data.ext (funext fun i => by fin_cases i <;> rfl)
      (embMem_init input).symm))
  exact hx1.seq (hx2.seq (hx3.seq ((ExecBoundedExact.op (o := addOp φ rBase rBase r1) trivial
    hadd).seq (clearScratch_execBoundedExact (.init input)))))

private theorem loadAluArgs_exec {w' base off slots door L : ℕ}
    (hlay : FitsLayout r w' base off slots L) (x : Data r) :
    ∀ (k : ℕ), k ≤ 2 → ∀ (as : Fin k → Fin r),
      ∃ n0 u0 u1, n0 ≤ 6 ∧
        ExecBoundedExact w' (targetBound base slots L) (loadAluArgs φ off k as)
          (emb base off slots door x) (embWith base off slots door u0 u1 x) n0 ∧
        ∀ i : Fin k, (if i.val = 0 then u0 else u1) = x.regs (as i)
  | 0, _, _ => ⟨0, 0, 0, by decide, .skip, fun i => nomatch i⟩
  | 1, _, as => ⟨3, x.regs (as 0), 0, by decide,
      loadReg_r0_execBoundedExact φ hlay x (as 0), fun i => by fin_cases i; rfl⟩
  | 2, _, as => ⟨6, x.regs (as 0), x.regs (as 1), le_rfl,
      (loadReg_r0_execBoundedExact φ hlay x (as 0)).seq
        (loadReg_r1_execBoundedExact φ hlay x (as 1)),
      fun i => by fin_cases i <;> rfl⟩

private theorem compileOp_alu_exec (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    (f : B.Op) (d : Fin r) (args : Fin (B.Arity f) → Fin r) {x : Data r} {v : ℕ}
    (hf : B.interp w f (x.regs ∘ args) = some v) (hv : Fits w v) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileAlu φ subWidth off f d args)
      (emb base off slots door x) (emb base off slots door (x.set d v)) n := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let argReg : Fin (B.Arity f) → Fin 3 := fun i => if i.val = 0 then r0 else r1
  obtain ⟨n0, u0, u1, hn0, hl, hu⟩ := loadAluArgs_exec φ hlay x (B.Arity f) (hArity f) args
    (door := door)
  have hcomp : ((embWith base off slots door u0 u1 x).regs ∘ argReg) = x.regs ∘ args := by
    funext i
    have hi := hu i
    dsimp only [argReg, Function.comp_apply]
    split_ifs at hi ⊢ <;> exact hi
  have hstep : ∃ n1 v1', n1 ≤ 3 ∧
      ExecBoundedExact w' L'
        (if subWidth && decide (B.ReadsWidth f) then
          .seq (.op (.alu f r0 argReg)) (.seq (.op (.const r1 1)) (.op (subOp φ r0 r0 r1)))
        else .op (.alu f r0 argReg))
        (embWith base off slots door u0 u1 x) (embWith base off slots door v v1' x) n1 := by
    by_cases hsw : subWidth = true ∧ B.ReadsWidth f
    · rcases hsw with ⟨rfl, hr⟩
      obtain ⟨hv_eq, hf'⟩ := hw rfl f (x.regs ∘ args) v hr hf
      subst v
      have ha : ExecBoundedExact (w + 1) L' (.op (.alu f r0 argReg))
          (embWith base off slots door u0 u1 x) (embWith base off slots door (w + 1) u1 x) 1 :=
        ExecBoundedExact.op (o := .alu f r0 argReg) trivial (by
          rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_self _),
            set_embWith_r0])
      have hb := ebConst (B := B) (L' := L') r1 (embWith base off slots door (w + 1) u1 x)
        (fits_one (Nat.succ_ne_zero w))
      rw [set_embWith_r1] at hb
      have hs := eval_subOp φ r0 r0 r1 (embWith base off slots door (w + 1) 1 x)
        (by simp [embWith]) (by simpa [embWith] using hv.mono (Nat.le_succ w))
      rw [set_embWith_r0] at hs
      refine ⟨3, 1, le_rfl, ?_⟩
      simpa [w', targetWidth, hr] using ha.seq (hb.seq (ExecBoundedExact.op
        (o := subOp φ r0 r0 r1) trivial (by
          simpa only [embWith, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
            using hs)))
    · have hflag : (subWidth && decide (B.ReadsWidth f)) = false := by cases subWidth <;> simp_all
      have hf' : B.interp w' f (x.regs ∘ args) = some v := by
        cases subWidth
        · exact hf
        · exact B.interp_mono_of_not_readsWidth f (fun hr => hsw ⟨rfl, hr⟩) (Nat.le_succ w) hf hv
      refine ⟨1, u1, by decide, ?_⟩
      rw [hflag]
      exact ExecBoundedExact.op (o := .alu f r0 argReg) trivial (by
        rw [Op.eval_alu, hcomp, hf', Option.bind_some, Data.put_of_fits (fits_targetWidth hv),
          set_embWith_r0])
  obtain ⟨n1, v1', hn1, he1⟩ := hstep
  exact ⟨n0 + (n1 + 5), by simp only [dilation]; omega,
    hl.seq (he1.seq (storeAndClear_exec φ hlay x d))⟩

theorem compileOp_execBoundedExact (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {o : Op B r} {x y : Data r} (hb : o.BoundedAccess L x) (ho : o.eval w x = some y) :
    ∃ n ≤ dilation, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileOp φ subWidth off slots o)
      (emb base off slots door x) (emb base off slots door y) n := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    have hc := ebConst (B := B) (w' := w') (L' := L') r0 (emb base off slots door x)
      (fits_targetWidth (subWidth := subWidth) hv)
    rw [emb, set_embWith_r0] at hc
    exact ⟨6, by decide, hc.seq (storeAndClear_exec φ hlay x d)⟩
  | copy d s =>
    cases ho
    exact ⟨8, by decide, (loadReg_r0_execBoundedExact φ hlay x s).seq
      (storeAndClear_exec φ hlay x d)⟩
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact compileOp_alu_exec φ hArity hw hlay f d args hf hv
  | load d a =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0) (door := door)
    have hld : ExecBoundedExact (B := B) w' L' (.op (.load r0 r0))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) v1' x)
        (embWith base off slots door (x.mem (x.regs a)) v1' x) 1 :=
      ExecBoundedExact.op (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb)
        (by
          rw [Op.eval_load]
          simp only [embWith, embMem_shiftAddr, Matrix.cons_val_zero]
          exact congrArg some (set_embWith_r0 x))
    exact ⟨3 + (nt + (1 + 5)), by simp only [dilation]; omega,
      (loadReg_r0_execBoundedExact φ hlay x a).seq (ht.seq (hld.seq
        (storeAndClear_exec φ hlay x d)))⟩
  | store a s =>
    cases ho
    obtain ⟨v1', nt, hnt, ht⟩ := translateAddr_execBoundedExact φ hlay x hb (v1 := 0) (door := door)
    have hst : ExecBoundedExact (B := B) w' L' (.op (.store r0 r1))
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
        (embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s)
          (x.write (x.regs a) (x.regs s))) 1 := by
      simpa [embWith, Data.write, embMem_update_shiftAddr] using
        ExecBoundedExact.op (B := B) (w := w') (L := L') (o := .store r0 r1)
          (x := embWith base off slots door (shiftAddr base slots (x.regs a)) (x.regs s) x)
          (by simpa [Op.BoundedAccess, embWith] using shiftAddr_lt_targetBound hb) rfl
    exact ⟨3 + (nt + (3 + (1 + 2))), by simp only [dilation] at hnt ⊢; omega,
      (loadReg_r0_execBoundedExact φ hlay x a).seq
        (ht.seq ((loadReg_r1_execBoundedExact φ hlay x s).seq
          (hst.seq (clearScratch_execBoundedExact _))))⟩

/-! ## §5. Structured deterministic execution lifting -/

/-- Lift a bounded exact structured execution to `Code B 3` with step dilation at most `14` and
explicit target address bound `targetBound base slots L`. -/
theorem compileCode_execBoundedExact (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ∃ n' ≤ dilation * n, ExecBoundedExact (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) n' := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let lb (t : Cond r) (b : Code B r) :=
    compiledLoopBody φ subWidth off slots t (compileCode φ subWidth off slots b)
  let mkNonLoop {c : Code B r} {x y : Data r} {n : ℕ}
      (h1 : ∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n')
      (hnl : ∀ t b, c ≠ .loop t b) (hnu : ∀ t b, c ≠ .loopUntil t b) :
      (∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n') ∧
      (∀ t b, c = .loop t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') ∧
      (∀ t b, c = .loopUntil t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') :=
    ⟨h1, fun t b hc => absurd hc (hnl t b), fun t b hc => absurd hc (hnu t b)⟩
  let wrapL {t : Cond r} {lc : Code B 3} {x y : Data r} {n m' : ℕ}
      (hm : m' + 8 ≤ dilation * n)
      (he : ExecBoundedExact w' L' lc
        (embCond base off slots door t x) (embCond base off slots door t y) m') :
      ∃ n' ≤ dilation * n, ExecBoundedExact w' L' (.seq (loadCond φ off t) (.seq lc clearScratch))
        (emb base off slots door x) (emb base off slots door y) n' :=
    ⟨6 + (m' + 2), by omega,
      (loadCond_execBoundedExact φ hlay t x).seq (he.seq (clearScratch_execBoundedExact y))⟩
  let wrapBody {t : Cond r} {b : Code B r} {x y : Data r} {nb : ℕ}
      (hb : ExecBoundedExact w' L' (compileCode φ subWidth off slots b)
        (emb base off slots door x) (emb base off slots door y) nb) :
      ExecBoundedExact w' L' (lb t b)
        (embCond base off slots door t x) (embCond base off slots door t y) (2 + (nb + 6)) :=
    (clearScratch_execBoundedExact x).seq (hb.seq (loadCond_execBoundedExact φ hlay t y))
  suffices H : ∀ {c : Code B r} {x y : Data r} {n : ℕ}, ExecBoundedExact w L c x y n →
      (∃ n' ≤ dilation * n, ExecBoundedExact w' L' (compileCode φ subWidth off slots c)
        (emb base off slots door x) (emb base off slots door y) n') ∧
      (∀ t b, c = .loop t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') ∧
      (∀ t b, c = .loopUntil t b → ∃ m', m' + 8 ≤ dilation * n ∧
        ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
          (embCond base off slots door t x) (embCond base off slots door t y) m') from (H h).1
  intro c x y n h
  induction h with
  | skip => exact mkNonLoop ⟨0, le_rfl, .skip⟩ (by simp) (by simp)
  | op hb ho =>
    obtain ⟨n', hn', he⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) hb ho
    exact mkNonLoop ⟨n', by simpa using hn', he⟩ (by simp) (by simp)
  | seq _ _ ih1 ih2 =>
    obtain ⟨n1, hn1, h1⟩ := ih1.1
    obtain ⟨n2, hn2, h2⟩ := ih2.1
    exact mkNonLoop ⟨n1 + n2, by simp only [dilation] at *; omega, h1.seq h2⟩ (by simp) (by simp)
  | @branch_pos t _ _ a _ _ ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    exact mkNonLoop ⟨6 + (2 + n' + 1), by simp only [dilation] at *; omega,
      (loadCond_execBoundedExact φ hlay t a).seq
        (.branch_pos ((condOp_holds base off slots door t a).mpr ht)
          ((clearScratch_execBoundedExact a).seq h'))⟩ (by simp) (by simp)
  | @branch_neg t _ _ a _ _ ht _ ih =>
    obtain ⟨n', hn', h'⟩ := ih.1
    exact mkNonLoop ⟨6 + (2 + n' + 2), by simp only [dilation] at *; omega,
      (loadCond_execBoundedExact φ hlay t a).seq
        (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)
          ((clearScratch_execBoundedExact a).seq h'))⟩ (by simp) (by simp)
  | @loop_exit t b a ht =>
    have hi : ExecBoundedExact w' L' (.loop (condOp t) (lb t b))
        (embCond base off slots door t a) (embCond base off slots door t a) 2 :=
      .loop_exit (mt (condOp_holds base off slots door t a).mp ht)
    exact ⟨wrapL (by decide) hi, fun _ _ hc => by cases hc; exact ⟨2, by decide, hi⟩, by simp⟩
  | @loop_iter t b a _ _ n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.1 t b rfl
    have hi := ExecBoundedExact.loop_iter ((condOp_holds base off slots door t a).mpr ht)
      (wrapBody hb) hl
    have hm : 2 + (nb + 6) + ml + 2 + 8 ≤ dilation * (n + m + 2) := by
      simp only [dilation] at *
      omega
    exact ⟨wrapL hm hi, fun _ _ hc => by cases hc; exact ⟨_, hm, hi⟩, by simp⟩
  | @loopUntil_exit t b a ht =>
    have hi : ExecBoundedExact w' L' (.loopUntil (condOp t) (lb t b))
        (embCond base off slots door t a) (embCond base off slots door t a) 1 :=
      .loopUntil_exit ((condOp_holds base off slots door t a).mpr ht)
    exact ⟨wrapL (by decide) hi, by simp, fun _ _ hc => by cases hc; exact ⟨1, by decide, hi⟩⟩
  | @loopUntil_iter t b a _ _ n m ht _ _ ihb ihl =>
    obtain ⟨nb, hnb, hb⟩ := ihb.1
    obtain ⟨ml, hml, hl⟩ := ihl.2.2 t b rfl
    have hi := ExecBoundedExact.loopUntil_iter (mt (condOp_holds base off slots door t a).mp ht)
      (wrapBody hb) hl
    have hm : 2 + (nb + 6) + ml + 2 + 8 ≤ dilation * (n + m + 2) := by
      simp only [dilation] at *
      omega
    exact ⟨wrapL hm hi, by simp, fun _ _ hc => by cases hc; exact ⟨_, hm, hi⟩⟩

/-- Lift a bounded structured execution within budget `T` to `Code B 3` within `14 * T` and target
address frontier `targetBound base slots L`. -/
theorem compileCode_execBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L T : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x y : Data r} (h : ExecBounded w L c x y T) :
    ExecBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨n', hn', he'⟩ := compileCode_execBoundedExact φ hArity hw hlay he
  exact ⟨n', hn'.trans (Nat.mul_le_mul_left _ hn), he'⟩

/-- Unconditional deterministic structured lifting at word width `w + 1`, assuming
`WidthSuccSpec B w` and `x.Bounded w` (requiring no address bound on the source run). -/
theorem compileCode_execWithin_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w base off slots door T : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x y : Data r} (hx : x.Bounded w) (h : ExecWithin w c x y T) :
    ExecWithin (w + 1) (compileCode φ true off slots c)
      (emb base off slots door x) (emb base off slots door y) (dilation * T) := by
  obtain ⟨n, hn, he⟩ := h
  exact (compileCode_execBounded φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots)
    ⟨n, hn, ExecBoundedExact.of_exec_bounded hx he⟩).toExecWithin

/-! ### Standalone structured execution theorems -/

/-- End-to-end target-frontier-bounded structured execution of the body wrapped by `reduceCode`
(startup `initBase`, compiled `c`, and output reload into `r0`). All accesses stay strictly below
`targetBound (input.length + 1) r L` (which equals `L + r` when `input.length + 1 ≤ L`). -/
theorem reduceCode_execBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ExecBounded (targetWidth subWidth w) (targetBound (input.length + 1) r L)
      (.seq (initBase φ) (.seq (compileCode φ subWidth 0 r c) (loadReg φ 0 out r0)))
      (.init input) (embWith (input.length + 1) 0 r 0 (y.regs out) 0 y)
      (dilation * n + initBaseSteps + 3) := by
  let L' := targetBound (input.length + 1) r L
  have hmax : max 1 L' = L' := max_eq_right (by dsimp only [L', targetBound]; omega)
  have hinit := hmax ▸ initBase_execBoundedExact φ input r (L' := L')
    (hlay.base_add_fits.of_le (Nat.le_add_right _ _))
  obtain ⟨n', hn', hbody⟩ := compileCode_execBoundedExact φ hArity hw hlay (door := 0) h
  have hout := loadReg_r0_execBoundedExact φ hlay y out (door := 0) (v0 := 0) (v1 := 0)
  exact ⟨initBaseSteps + (n' + 3), by omega, hinit.seq (hbody.seq hout)⟩

/-- Run compiled `reduceCode` from `State.init input` on an `L`-bounded source execution (see
`reduceCode_execBounded` for the accompanying `targetBound (input.length + 1) r L` access bound).
-/
theorem reduceCode_executes (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w L c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (targetWidth subWidth w) (reduceCode φ subWidth c out)
        (.init input) (y.regs out) n' := by
  obtain ⟨n', hn', he⟩ := reduceCode_execBounded φ hArity hw hlay out h
  exact ⟨n' + 1, by omega, he.toExec.executes r0⟩

/-- No-headroom standalone corollary for structured code under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w` (certifies source headroom, time, and output;
pair `FitsLayout.of_bitSpace` with `reduceCode_execBounded` for target frontier `S + r`). -/
theorem reduceCode_executes_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S n : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {c : Code B r} {y : Data r} (out : Fin r) (h : ExecBoundedExact w S c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes w (reduceCode φ false c out) (.init input) (y.regs out) n' :=
  reduceCode_executes φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) out h

/-- No-headroom standalone corollary for structured code at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, and `r < 2 ^ w`. -/
theorem reduceCode_executes_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w n : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {c : Code B r} {y : Data r} (out : Fin r)
    (h : Exec w c (.init input) y n) :
    ∃ n' ≤ dilation * n + initBaseSteps + 4,
      Executes (w + 1) (reduceCode φ true c out) (.init input) (y.regs out) n' :=
  reduceCode_executes φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) out
    (ExecBoundedExact.of_exec_bounded (Data.Bounded.init hfit) h)

/-! ## §6. Structured randomized execution lifting -/

private theorem execRand_seq_pure {w' L' n₁ : ℕ} {c₁ c₂ : Code B 3} {x y : Data 3}
    {m₂ : ProbComp (Data 3 × ℕ)} (h₁ : ExecBoundedExact w' L' c₁ x y n₁)
    (h₂ : ExecRandBounded w' L' c₂ y m₂) :
    ExecRandBounded w' L' (.seq c₁ c₂) x ((fun p => (p.1, n₁ + p.2)) <$> m₂) := by
  have h := Cslib.Program.ExecRand.seq (m₂ := fun _ => m₂)
    (ExecRandBounded.of_execBoundedExact h₁) fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz
      exact h₂
  simpa [map_eq_bind_pure_comp, bind_assoc] using h

private theorem execRand_support_fst {α β : Type} {m : ProbComp (α × ℕ)} {m' : ProbComp (β × ℕ)}
    {f : α → β} (hf : Prod.fst <$> m' = (f ∘ Prod.fst) <$> m) {z : β × ℕ} (hz : z ∈ m'.support) :
    ∃ u ∈ m.support, z.1 = f u.1 := by
  have hz' : z.1 ∈ (Prod.fst <$> m').support :=
    OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩
  rw [hf, OracleComp.mem_supportWith_map_iff] at hz'
  obtain ⟨u, hu, heq⟩ := hz'
  exact ⟨u, hu, heq.symm⟩

private theorem execRand_post_det {w' L' base off slots k : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₁ c₂ : Code B 3} {x' : Data 3}
    {m : ProbComp (Data r × ℕ)} {m' : ProbComp (Data 3 × ℕ)}
    (h₁ : ExecRandBounded w' L' c₁ x' m') (hf : Prod.fst <$> m' = (A ∘ Prod.fst) <$> m)
    (h₂ : ∀ y, ExecBoundedExact w' L' c₂ (A y) (B' y) k) :
    ∃ m'', ExecRandBounded w' L' (.seq c₁ c₂) x' m'' ∧
      Prod.fst <$> m'' = (B' ∘ Prod.fst) <$> m ∧
      ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) =
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + k := by
  have hseq := Cslib.Program.ExecRand.seq (m₂ := fun z => pure (B' (decode base off slots z), k))
    h₁ fun z hz => by
      obtain ⟨u, _, hu⟩ := execRand_support_fst hf hz
      rw [hu, hA]
      exact ExecRandBounded.of_execBoundedExact (h₂ u.1)
  refine ⟨_, hseq, ?_, ?_⟩
  · have h1 : Prod.fst <$> (do
        let a ← m'
        let b ← pure (B' (decode base off slots a.1), k)
        pure (b.1, a.2 + b.2)) = (B' ∘ decode base off slots) <$> (Prod.fst <$> m') := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rw [h1, hf]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, hA]
  · simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add,
      ProbComp.expect_add, ProbComp.expect_const]

private theorem execRand_bind_lift {w' L' base off slots extra : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₂ : Code B 3}
    {m₁ : ProbComp (Data r × ℕ)} {m₁' : ProbComp (Data 3 × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)}
    (hf₁ : Prod.fst <$> m₁' = (A ∘ Prod.fst) <$> m₁)
    (ih₂ : ∀ z ∈ m₁.support, ∃ m₂', ExecRandBounded w' L' c₂ (A z.1) m₂' ∧
      Prod.fst <$> m₂' = (B' ∘ Prod.fst) <$> m₂ z.1 ∧
      ProbComp.expect m₂' (fun p => (p.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (m₂ z.1) (fun p => (p.2 : ℝ≥0∞))) :
    ∃ f₂ : Data 3 → ProbComp (Data 3 × ℕ),
      (∀ z ∈ m₁'.support, ExecRandBounded w' L' c₂ z.1 (f₂ z.1)) ∧
      Prod.fst <$> (do let a ← m₁'; let b ← f₂ a.1; pure (b.1, a.2 + b.2 + extra)) =
        (B' ∘ Prod.fst) <$> (do let a ← m₁; let b ← m₂ a.1; pure (b.1, a.2 + b.2 + extra)) ∧
      ProbComp.expect (do let a ← m₁'; let b ← f₂ a.1; pure (b.1, a.2 + b.2 + extra))
          (fun p => (p.2 : ℝ≥0∞)) ≤
        ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) + extra +
          (dilation : ℝ≥0∞) * ProbComp.expect m₁
            (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
  classical
  let f₂ (z : Data 3) : ProbComp (Data 3 × ℕ) :=
    if hm : ∃ n0, (decode base off slots z, n0) ∈ m₁.support then
      (ih₂ _ hm.choose_spec).choose
    else pure (z, 0)
  have hspec (u : Data r × ℕ) (hu : u ∈ m₁.support) :
      ExecRandBounded w' L' c₂ (A u.1) (f₂ (A u.1)) ∧
      Prod.fst <$> f₂ (A u.1) = (B' ∘ Prod.fst) <$> m₂ u.1 ∧
      ProbComp.expect (f₂ (A u.1)) (fun p => (p.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (m₂ u.1) (fun p => (p.2 : ℝ≥0∞)) := by
    have hm : ∃ n0, (decode base off slots (A u.1), n0) ∈ m₁.support := ⟨u.2, by rwa [hA]⟩
    simp only [f₂, hm, ↓reduceDIte]
    simpa only [hA] using (ih₂ _ hm.choose_spec).choose_spec
  refine ⟨f₂, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, heq⟩ := execRand_support_fst hf₁ hz
    exact heq ▸ (hspec u hu).1
  · have hl : Prod.fst <$> (do let a ← m₁'; let b ← f₂ a.1; pure (b.1, a.2 + b.2 + extra)) =
        (Prod.fst <$> m₁') >>= fun z => Prod.fst <$> f₂ z := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    rw [hl, hf₁]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact OracleComp.bind_congr_on_support fun u hu => by
      have h := (hspec u hu).2.1
      simp only [map_eq_bind_pure_comp, Function.comp_def] at h ⊢
      exact h
  · simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
      ProbComp.expect_const]
    have hex : ProbComp.expect m₁' (fun a => ProbComp.expect (f₂ a.1) (fun p => (p.2 : ℝ≥0∞))) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m₁
          (fun a => ProbComp.expect (m₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
      rw [(ProbComp.expect_map (m := m₁') Prod.fst
        (fun z => ProbComp.expect (f₂ z) (fun p => (p.2 : ℝ≥0∞)))).symm,
        hf₁, ProbComp.expect_map, ← ProbComp.expect_mul_left]
      exact ProbComp.expect_mono_on_support fun u hu => (hspec u hu).2.2
    calc _ = ProbComp.expect m₁' (fun p => (p.2 : ℝ≥0∞)) + extra +
              ProbComp.expect m₁' (fun a => ProbComp.expect (f₂ a.1) (fun p => (p.2 : ℝ≥0∞))) := by
            ring
      _ ≤ _ := add_le_add_right hex _

private theorem execRand_branch_lift {subWidth : Bool} {w base off slots door L cost : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r)
    (p' q' arm' : Code B 3) (a : Data r) (m0 : ProbComp (Data r × ℕ))
    (m0' : ProbComp (Data 3 × ℕ)) (hcost : cost = 1 ∨ cost = 2)
    (hm0' : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) arm'
      (emb base off slots door a) m0')
    (hf0 : Prod.fst <$> m0' = (emb base off slots door ∘ Prod.fst) <$> m0)
    (he0 : ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) ≤
      (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)))
    (hbr : ∀ {m : ProbComp (Data 3 × ℕ)},
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq clearScratch arm') (embCond base off slots door t a) m →
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q'))
        (embCond base off slots door t a) ((fun p => (p.1, p.2 + cost)) <$> m)) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q')))
      (emb base off slots door a) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$>
        ((fun p => (p.1, p.2 + cost)) <$> m0) ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect ((fun p => (p.1, p.2 + cost)) <$> m0)
          (fun z => (z.2 : ℝ≥0∞)) := by
  refine ⟨_, execRand_seq_pure (loadCond_execBoundedExact φ hlay t a)
    (hbr (execRand_seq_pure (clearScratch_execBoundedExact a) hm0')), ?_, ?_⟩
  · simp only [map_eq_bind_pure_comp, bind_assoc] at hf0 ⊢
    exact hf0
  · simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const]
    have hc : (6 : ℝ≥0∞) + 2 + cost ≤ (dilation : ℝ≥0∞) * cost := by
      rcases hcost with rfl | rfl <;> norm_num [dilation]
    calc _ = ProbComp.expect m0' (fun z => (z.2 : ℝ≥0∞)) + (6 + 2 + cost) := by ring
      _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect m0 (fun z => (z.2 : ℝ≥0∞)) +
          (dilation : ℝ≥0∞) * cost := add_le_add he0 hc
      _ = _ := by ring

private theorem compileRand_execRandBounded {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (x : Data r)
    (dst src : Fin r) (hfit : Fits w (x.regs src)) :
    ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileRand φ off dst src) (emb base off slots door x)
      ((fun k => (emb base off slots door (x.set dst k.val), 9)) <$>
        ProbComp.unifFin (x.regs src)) := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  have h2 : ExecRandBounded (B := B) w' L' (.rand r0 r0)
      (embWith base off slots door (x.regs src) 0 x)
      ((fun k => (embWith base off slots door k.val 0 x, 1)) <$>
        ProbComp.unifFin (x.regs src)) := by
    simpa [embWith, ← bind_pure_comp] using
      Cslib.Program.ExecRand.op (I := boundedInstructionSet w' L' B 3)
        (evalRand := evalBoundedRandOp w' L') (o := .inr (r0, r0))
        (x := embWith base off slots door (x.regs src) 0 x)
        (m := (fun k => embWith base off slots door k.val 0 x) <$> ProbComp.unifFin (x.regs src))
        (by
          change (if Fits w' (x.regs src) then some ((fun k => (embWith base off slots door
            (x.regs src) 0 x).set r0 k.val) <$> ProbComp.unifFin (x.regs src)) else none) = _
          rw [ite_eq_left_iff.mpr fun h =>
            absurd (fits_targetWidth (subWidth := subWidth) hfit) h]
          simp only [set_embWith_r0])
  have h23 := Cslib.Program.ExecRand.seq (c₂ := .seq (storeReg φ off dst r0 r1) clearScratch)
    (m₂ := fun z : Data 3 => pure (emb base off slots door (x.set dst (z.regs r0)), 5))
    h2 fun z hz => by
      obtain ⟨k, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      exact ExecRandBounded.of_execBoundedExact (storeAndClear_exec φ hlay x dst)
  have h123 := execRand_seq_pure (loadReg_r0_execBoundedExact φ hlay x src (v0 := 0) (v1 := 0)) h23
  refine Eq.mp (congrArg _ ?_) h123
  simp [map_eq_bind_pure_comp, bind_assoc, embWith]

private theorem execRand_loopIter {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {t : Cond r}
    {lc bc : Code B 3} {x : Data r} {mb : ProbComp (Data r × ℕ)} {mb' : ProbComp (Data 3 × ℕ)}
    {ml : Data r → ProbComp (Data r × ℕ)}
    (hbd : ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) bc
      (emb base off slots door x) mb')
    (hfb : Prod.fst <$> mb' = (emb base off slots door ∘ Prod.fst) <$> mb)
    (heb : ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) ≤
      (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)))
    (ihl : ∀ z ∈ mb.support, ∃ ml',
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t z.1) ml' ∧
      Prod.fst <$> ml' = (embCond base off slots door t ∘ Prod.fst) <$> ml z.1 ∧
      ProbComp.expect ml' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (ml z.1) (fun p => (p.2 : ℝ≥0∞)))
    (hmk : ∀ (mB' : ProbComp (Data 3 × ℕ)) (fL : Data 3 → ProbComp (Data 3 × ℕ)),
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
        (compiledLoopBody φ subWidth off slots t bc) (embCond base off slots door t x) mB' →
      (∀ z ∈ mB'.support,
        ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc z.1 (fL z.1)) →
      ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
        (embCond base off slots door t x)
        (do let a ← mB'; let b ← fL a.1; pure (b.1, a.2 + b.2 + 2))) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L) lc
      (embCond base off slots door t x) m' ∧
      Prod.fst <$> m' = (embCond base off slots door t ∘ Prod.fst) <$>
        (do let a ← mb; let b ← ml a.1; pure (b.1, a.2 + b.2 + 2)) ∧
      ProbComp.expect m' (fun p => (p.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect
          (do let a ← mb; let b ← ml a.1; pure (b.1, a.2 + b.2 + 2))
          (fun p => (p.2 : ℝ≥0∞)) := by
  obtain ⟨m2, hm2, hf2, hx2⟩ := execRand_post_det (decode_emb hlay.off_add_le) hbd hfb
    (fun y => loadCond_execBoundedExact φ hlay t y)
  have hB := execRand_seq_pure (clearScratch_execBoundedExact (B := B)
    (w' := targetWidth subWidth w) (L' := targetBound base slots L) (base := base) (off := off)
    (slots := slots) (door := door) (v0 := x.regs (condRegs t).1) (v1 := x.regs (condRegs t).2) x)
    hm2
  have hfB : Prod.fst <$> ((fun p => (p.1, 2 + p.2)) <$> m2) =
      (embCond base off slots door t ∘ Prod.fst) <$> mb := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at hf2 ⊢
    exact hf2
  obtain ⟨fL, hfs, hff, hfx⟩ := execRand_bind_lift (extra := 2) (A := embCond base off slots door t)
    (fun y => decode_embWith hlay.off_add_le y) hfB
    (fun z hz => let ⟨ml', h1, h2, h3⟩ := ihl z hz; ⟨ml', h1, h2, le_trans le_self_add h3⟩)
  refine ⟨_, hmk _ fL hB hfs, hff, ?_⟩
  simp only [ProbComp.expect_map, Nat.cast_add, Nat.cast_ofNat,
    ProbComp.expect_bind, ProbComp.expect_pure, ProbComp.expect_add, ProbComp.expect_const,
    hx2] at hfx ⊢
  calc _ ≤ ProbComp.expect mb' (fun z => (z.2 : ℝ≥0∞)) +
            (dilation : ℝ≥0∞) * ProbComp.expect mb
              (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) + 18 := by
          have := add_le_add hfx (le_refl (8 : ℝ≥0∞))
          convert this using 1
          ring
    _ ≤ (dilation : ℝ≥0∞) * ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞)) +
        (dilation : ℝ≥0∞) * ProbComp.expect mb
          (fun a => ProbComp.expect (ml a.1) (fun p => (p.2 : ℝ≥0∞))) +
        (dilation : ℝ≥0∞) * 2 := by
          gcongr
          norm_num [dilation]
    _ = _ := by ring

private theorem compileCode_execRandBounded_full (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {subWidth : Bool} {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    let w' := targetWidth subWidth w
    let L' := targetBound base slots L
    let E := emb (r := r) base off slots door
    let EC (t : Cond r) := embCond (r := r) base off slots door t
    let lb (t : Cond r) (b : Code B r) :=
      compiledLoopBody φ subWidth off slots t (compileCode φ subWidth off slots b)
    (∃ m', ExecRandBounded w' L' (compileCode φ subWidth off slots c) (E x) m' ∧
      Prod.fst <$> m' = (E ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t b, c = .loop t b →
      ∃ m', ExecRandBounded w' L' (.loop (condOp t) (lb t b)) (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    (∀ t b, c = .loopUntil t b →
      ∃ m', ExecRandBounded w' L' (.loopUntil (condOp t) (lb t b)) (EC t x) m' ∧
        Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m ∧
        ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) := by
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  have wrapLoop {t : Cond r} {lc : Code B 3} {x : Data r} {m : ProbComp (Data r × ℕ)}
      {m' : ProbComp (Data 3 × ℕ)} (he : ExecRandBounded w' L' lc (EC t x) m')
      (hf : Prod.fst <$> m' = (EC t ∘ Prod.fst) <$> m)
      (hx : ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) :
      ∃ m'', ExecRandBounded w' L' (.seq (loadCond φ off t) (.seq lc clearScratch)) (E x) m'' ∧
        Prod.fst <$> m'' = (E ∘ Prod.fst) <$> m ∧
        ProbComp.expect m'' (fun z => (z.2 : ℝ≥0∞)) ≤
          (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
    obtain ⟨m2, hm2, hf2, hx2⟩ := execRand_post_det (A := EC t)
      (fun y => decode_embWith hlay.off_add_le y) he hf (fun y => clearScratch_execBoundedExact y)
    refine ⟨_, execRand_seq_pure (loadCond_execBoundedExact φ hlay t x) hm2,
      by simp only [map_eq_bind_pure_comp, bind_assoc] at hf2 ⊢; exact hf2, ?_⟩
    simp only [ProbComp.expect_map, Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const, hx2]
    exact le_trans (le_of_eq (by push_cast; ring)) hx
  induction h with
  | skip => exact ⟨⟨pure (E _, 0), .skip, by simp [E], by simp⟩, by simp, by simp⟩
  | op hb he =>
    obtain ⟨n', hn', he'⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) hb he
    exact ⟨⟨pure (E _, n'), .of_execBoundedExact he', by simp [E],
      by simpa using Nat.cast_le (α := ℝ≥0∞).mpr hn'⟩, by simp, by simp⟩
  | @rand dst src a hfit =>
    exact ⟨⟨_, compileRand_execRandBounded φ hlay a dst src hfit,
      by simp [map_eq_bind_pure_comp, bind_assoc],
      by simp [ProbComp.expect_map, ProbComp.expect_const]; norm_num [dilation]⟩, by simp, by simp⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨m1', hm1', hf1, he1⟩ := ih1.1
    obtain ⟨f2, hfs, hff, hfx⟩ := execRand_bind_lift (extra := 0) (decode_emb hlay.off_add_le) hf1
      (fun z hz => (ih2 z hz).1)
    refine ⟨⟨_, .seq hm1' hfs, by simpa using hff, ?_⟩, by simp, by simp⟩
    simp only [Nat.cast_zero, add_zero, ProbComp.expect_bind, ProbComp.expect_pure,
      Nat.cast_add, ProbComp.expect_add, ProbComp.expect_const, mul_add] at hfx ⊢
    exact hfx.trans (add_le_add he1 le_rfl)
  | @branch_pos t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    exact ⟨execRand_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a m0 m0' (Or.inl rfl) hm0' hf0 he0
      (Cslib.Program.ExecRand.branch_pos ((condOp_holds base off slots door t a).mpr ht)),
      by simp, by simp⟩
  | @branch_neg t p q a m0 ht _ ih =>
    obtain ⟨m0', hm0', hf0, he0⟩ := ih.1
    exact ⟨execRand_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a m0 m0' (Or.inr rfl) hm0' hf0 he0
      (Cslib.Program.ExecRand.branch_neg (mt (condOp_holds base off slots door t a).mp ht)),
      by simp, by simp⟩
  | @loop_exit t b a ht =>
    have hi : ExecRandBounded w' L'
        (.loop (condOp t) (compiledLoopBody φ subWidth off slots t
          (compileCode φ subWidth off slots b))) (EC t a) (pure (EC t a, 2)) :=
      .loop_exit (mt (condOp_holds base off slots door t a).mp ht)
    have hx : ProbComp.expect (pure (EC t a, (2 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (pure (a, (2 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) := by
      simp [dilation]
      norm_num
    exact ⟨wrapLoop hi (by simp) hx,
      fun _ _ hc => by cases hc; exact ⟨_, hi, by simp [EC], hx⟩, by simp⟩
  | @loop_iter t b a _ _ ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := execRand_loopIter φ hlay hmb' hfb heb
      (fun z hz => (ihl z hz).2.1 t b rfl)
      (fun _ _ => Cslib.Program.ExecRand.loop_iter ((condOp_holds base off slots door t a).mpr ht))
    exact ⟨wrapLoop hm' hf' he', fun _ _ hc => by cases hc; exact ⟨m', hm', hf', he'⟩, by simp⟩
  | @loopUntil_exit t b a ht =>
    have hi : ExecRandBounded w' L'
        (.loopUntil (condOp t) (compiledLoopBody φ subWidth off slots t
          (compileCode φ subWidth off slots b))) (EC t a) (pure (EC t a, 1)) :=
      .loopUntil_exit ((condOp_holds base off slots door t a).mpr ht)
    have hx : ProbComp.expect (pure (EC t a, (1 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) + 8 ≤
        (dilation : ℝ≥0∞) * ProbComp.expect (pure (a, (1 : ℕ))) (fun z => (z.2 : ℝ≥0∞)) := by
      simp [dilation]
      norm_num
    exact ⟨wrapLoop hi (by simp) hx, by simp,
      fun _ _ hc => by cases hc; exact ⟨_, hi, by simp [EC], hx⟩⟩
  | @loopUntil_iter t b a _ _ ht _ _ ihb ihl =>
    obtain ⟨mb', hmb', hfb, heb⟩ := ihb.1
    obtain ⟨m', hm', hf', he'⟩ := execRand_loopIter φ hlay hmb' hfb heb
      (fun z hz => (ihl z hz).2.2 t b rfl)
      (fun _ _ => Cslib.Program.ExecRand.loopUntil_iter
        (mt (condOp_holds base off slots door t a).mp ht))
    exact ⟨wrapLoop hm' hf' he', by simp, fun _ _ hc => by cases hc; exact ⟨m', hm', hf', he'⟩⟩

/-- Lift a finite structured randomized execution `ExecRandBounded` to `Code B 3`. The compiled
oracle computation preserves the exact output-state computation tree (`Prod.fst <$> m' =
(emb ∘ Prod.fst) <$> m`, issuing identical random draws with zero overhead in randomness), stays
within target address bound `targetBound base slots L`, and scales expected execution time by at
most `dilation = 14`. -/
theorem compileCode_execRandBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ∃ m', ExecRandBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c) (emb base off slots door x) m' ∧
      Prod.fst <$> m' = (emb base off slots door ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) :=
  (compileCode_execRandBounded_full φ hArity hw hlay h).1

private theorem execRandBounded_of_inv {w L : ℕ} (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (hx : Inv x) (h : ExecRand w c x m) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, Inv z.1 := by
  induction h with
  | skip => exact ⟨Cslib.Program.ExecRand.skip, fun _ hz => by supp_cases hz; exact hx⟩
  | @op op a y hy =>
    obtain ⟨hb, hyi⟩ := hOp op a y hx hy
    exact ⟨.op hb hy, fun _ hz => by supp_cases hz; exact hyi⟩
  | @rand dst src a hfit =>
    refine ⟨.rand hfit, fun z hz => ?_⟩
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
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      exact hi1 u hu⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨Cslib.Program.ExecRand.branch_neg ht h1, fun z hz => by
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      exact hi1 u hu⟩
  | loop_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loop_exit ht, fun _ hz => by supp_cases hz; exact hx⟩
  | loop_iter ht _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.loop_iter ht h1 fun z hz => (ih2 z hz (hi1 z hz)).1,
      fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb
  | loopUntil_exit ht =>
    exact ⟨Cslib.Program.ExecRand.loopUntil_exit ht, fun _ hz => by supp_cases hz; exact hx⟩
  | loopUntil_iter ht _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨Cslib.Program.ExecRand.loopUntil_iter ht h1 fun z hz => (ih2 z hz (hi1 z hz)).1,
      fun z hz => ?_⟩
    obtain ⟨a, ha, hz'⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz''⟩ := OracleComp.mem_supportWith_bind_iff.mp hz'
    cases OracleComp.eq_of_mem_supportWith_pure hz''
    exact (ih2 a ha (hi1 a ha)).2 b hb

/-- `ExecCodeDistBounded w L c x μ T`: access-bounded analogue of `ExecCodeDist` requiring every
load and store inside its base `ExecRandBounded w L` leaves to address memory strictly below `L`.
Kept here rather than in `Randomized.Expected` because `ExecRandBounded` is defined in
`Resizable.Randomized`, avoiding a new dependency edge from `Randomized.Expected` into `Resizable`.
-/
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

/-- Rewrite the output distribution and weaken the expected-time bound of `ExecCodeDistBounded`. -/
theorem ExecCodeDistBounded.congr_dist {B : Basis} {r w L : ℕ} {c : Code B r} {x : Data r}
    {μ μ' : PMF (Data r)} {T T' : ℝ≥0∞} (h : ExecCodeDistBounded w L c x μ T)
    (hμ : μ = μ') (hT : T ≤ T') : ExecCodeDistBounded w L c x μ' T' :=
  hμ ▸ h.mono hT

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem ExecCodeDistBounded.toExecCodeDist {B : Basis} {r w L : ℕ} {c : Code B r} {x : Data r}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDist w c x μ T := by
  induction h with
  | of_execRandBounded hm => exact .of_execRand hm.toExecRand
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
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    ExecCodeDistBounded.of_execRandBounded (ExecRandBounded.of_execBoundedExact h)

private theorem distBounded_seq_pure {w' L' : ℕ} {c₁ c₂ : Code B 3} {x y : Data 3}
    {μ₂ : PMF (Data 3)} {T₁ T₂ : ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w' L' c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBounded w' L' c₂ y μ₂ T₂) :
    ExecCodeDistBounded w' L' (.seq c₁ c₂) x μ₂ (T₁ + T₂) :=
  (h₁.seq fun _ hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ h₂).congr_dist
    (PMF.pure_bind _ _) (by rw [PMF.tsum_pure_mul])

private theorem distBounded_post_det {w' L' base off slots k : ℕ} {A B' : Data r → Data 3}
    (hA : ∀ x, decode base off slots (A x) = x) {c₁ c₂ : Code B 3} {x' : Data 3}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h₁ : ExecCodeDistBounded w' L' c₁ x' (μ.map A) T)
    (h₂ : ∀ y, ExecBoundedExact w' L' c₂ (A y) (B' y) k) :
    ExecCodeDistBounded w' L' (.seq c₁ c₂) x' (μ.map B') (T + k) :=
  (h₁.seq (μ₂ := fun z => PMF.pure (B' (decode base off slots z))) (T₂ := fun _ => k)
    fun z hz => by
      obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      rw [hA]
      exact .of_execBoundedExact (h₂ y)).congr_dist
    (by
      rw [PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun y _ => by simp [hA])
    (by simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl])

private theorem distBounded_loopBody {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r) (bc : Code B 3)
    {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (hb : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) bc
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T)) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compiledLoopBody φ subWidth off slots t bc)
      (embCond base off slots door t x) (μ.map (embCond base off slots door t))
      ((dilation : ℝ≥0∞) * T + 8) :=
  (distBounded_seq_pure (.of_execBoundedExact (clearScratch_execBoundedExact x))
    (distBounded_post_det (decode_emb hlay.off_add_le) hb
      (fun y => loadCond_execBoundedExact φ hlay t y))).congr_dist rfl (by ring_nf; rfl)

private theorem distBounded_extend {A : Data r → Data 3} (hA : Function.Injective A)
    (μ₁ : PMF (Data r)) (μ₂ : Data r → PMF (Data r)) (T₂ : Data r → ℝ≥0∞) :
    let μ₂' := Function.extend A (fun y => (μ₂ y).map A) PMF.pure
    let T₂' := Function.extend A (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    (μ₁.map A).bind μ₂' = (μ₁.bind μ₂).map A ∧
      ∑' z, (μ₁.map A) z * T₂' z = (dilation : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
  classical
  refine ⟨?_, ?_⟩
  · rw [PMF.map_bind, PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun y _ => by simp [hA.extend_apply]
  · rw [← ENNReal.tsum_mul_left, PMF.tsum_map_mul]
    exact tsum_congr fun y => by simp only [hA.extend_apply]; ring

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
        loopStepPMF_of_not_holds hc, PMF.pure_bind, PMF.pure_bind]
      exact ih x

private theorem loopExitPMF_emb {t : Cond r} {I Q : Data r → Prop} {I' Q' : Data 3 → Prop}
    {E' : Data r → Data 3} (hinj : Function.Injective E')
    (hcond : ∀ z, (condOp t).Holds (E' z) ↔ t.Holds z) {μ : Data r → PMF (Data r)}
    {μ' : Data 3 → PMF (Data 3)} (hμ : ∀ z, μ' (E' z) = (μ z).map E') {p_exit : ℝ≥0∞}
    (hp : 0 < p_exit) (hpt : p_exit ≠ ⊤) {a : Data r}
    (hinv : ∀ z, I z → t.Holds z → ∀ y ∈ (μ z).support, LoopStateInv t I Q y)
    (hpx : ∀ z, I z → t.Holds z → p_exit ≤ (μ z).toOuterMeasure {y | ¬t.Holds y})
    (ha : LoopStateInv t I Q a)
    (hinv' : ∀ z, I' z → (condOp t).Holds z →
      ∀ y ∈ (μ' z).support, LoopStateInv (condOp t) I' Q' y)
    (hpx' : ∀ z, I' z → (condOp t).Holds z →
      p_exit ≤ (μ' z).toOuterMeasure {y | ¬(condOp t).Holds y})
    (ha' : LoopStateInv (condOp t) I' Q' (E' a)) :
    loopExitPMF (condOp t) μ' (E' a) = (loopExitPMF t μ a).map E' := by
  ext z
  rw [loopExitPMF_apply_of_hasSum (hasSum_loopExitDensity hp hpt hinv' hpx' ha') z]
  by_cases hz : ∃ y, E' y = z
  · obtain ⟨y, rfl⟩ := hz
    rw [PMF.map_apply_of_injective _ hinj,
      loopExitPMF_apply_of_hasSum (hasSum_loopExitDensity hp hpt hinv hpx ha) y]
    refine iSup_congr fun k => ?_
    rw [loopIterPMF_emb hcond μ μ' hμ k a, Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, hcond y, PMF.map_apply_of_injective _ hinj]
  · have hzero (p : PMF (Data r)) : p.map E' z = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr fun h => by
        obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
        exact hz ⟨y, rfl⟩
    rw [hzero, ENNReal.iSup_eq_zero]
    intro k
    rw [loopIterPMF_emb hcond μ μ' hμ k a, Set.indicator_apply]
    split_ifs <;> simp [hzero]

private theorem distBounded_geom_lift {subWidth : Bool} {w base off slots door L : ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r) (bc : Code B 3)
    {I Q : Data r → Prop} {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {a : Data r} (hp : 0 < p_exit) (hpt : p_exit ≠ ⊤)
    (ihb : ∀ z, I z → t.Holds z →
      ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) bc
        (emb base off slots door z) ((μ_body z).map (emb base off slots door))
        ((dilation : ℝ≥0∞) * T_body z))
    (hB : ∀ z, I z → t.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → t.Holds z → ∀ y ∈ (μ_body z).support, LoopStateInv t I Q y)
    (hpx : ∀ z, I z → t.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬t.Holds y})
    (ha : LoopStateInv t I Q a) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (.loop (condOp t) (compiledLoopBody φ subWidth off slots t bc))
      (embCond base off slots door t a)
      ((loopExitPMF t μ_body a).map (embCond base off slots door t))
      (((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2) := by
  classical
  let EC := embCond (r := r) base off slots door t
  have hinj : Function.Injective EC := embWith_injective hlay.off_add_le _ _
  have hc_iff := condOp_holds base off slots door t
  let I' (z : Data 3) := ∃ y, EC y = z ∧ I y
  let Q' (z : Data 3) := ∃ y, EC y = z ∧ Q y
  let μ' := Function.extend EC (fun y => (μ_body y).map EC) PMF.pure
  let T' := Function.extend EC (fun y => (dilation : ℝ≥0∞) * T_body y + 8) (fun _ => 0)
  have liftInv {y : Data r} (hy : LoopStateInv t I Q y) : LoopStateInv (condOp t) I' Q' (EC y) :=
    hy.elim (fun ⟨h1, h2⟩ => Or.inl ⟨(hc_iff y).mpr h1, y, rfl, h2⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨mt (hc_iff y).mp h1, y, rfl, h2⟩)
  have hinv' : ∀ z, I' z → (condOp t).Holds z →
      ∀ u ∈ (μ' z).support, LoopStateInv (condOp t) I' Q' u := by
    rintro _ ⟨y, rfl, hyI⟩ hc u hu
    simp only [μ', hinj.extend_apply, PMF.mem_support_map_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact liftInv (hinv y hyI ((hc_iff y).mp hc) v hv)
  have hpx' : ∀ z, I' z → (condOp t).Holds z →
      p_exit ≤ (μ' z).toOuterMeasure {u | ¬(condOp t).Holds u} := by
    rintro _ ⟨y, rfl, hyI⟩ hc
    dsimp only [μ']
    rw [hinj.extend_apply, PMF.toOuterMeasure_map_apply]
    have hset : EC ⁻¹' {u | ¬(condOp t).Holds u} = {y | ¬t.Holds y} :=
      Set.ext fun x => not_congr (hc_iff x)
    exact hset ▸ hpx y hyI ((hc_iff y).mp hc)
  refine (ExecCodeDistBounded.loop_geometric I' Q' (T_body := T') hp hpt
    (fun _ ⟨y, hy, hyI⟩ hc => by
      subst hy
      dsimp only [μ', T']
      rw [hinj.extend_apply, hinj.extend_apply]
      exact distBounded_loopBody φ hlay t bc (ihb y hyI ((hc_iff y).mp hc)))
    (fun _ ⟨y, hy, hyI⟩ hc => by
      subst hy
      dsimp only [T']
      rw [hinj.extend_apply]
      gcongr
      exact hB y hyI ((hc_iff y).mp hc))
    hinv' hpx' (liftInv ha)).congr_dist ?_ le_rfl
  exact loopExitPMF_emb hinj hc_iff (fun z => hinj.extend_apply _ _ z) hp hpt hinv hpx ha
    hinv' hpx' (liftInv ha)

private theorem distBounded_branch_lift {subWidth : Bool} {w base off slots door L : ℕ}
    {cost : ℝ≥0∞} (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (t : Cond r)
    (p' q' arm' : Code B 3) (a : Data r) (μ0 : PMF (Data r)) (T0 : ℝ≥0∞)
    (hcost : 6 + 2 + cost ≤ (dilation : ℝ≥0∞) * cost)
    (hd : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L) arm'
      (emb base off slots door a) (μ0.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T0))
    (hbr : ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (.seq clearScratch arm') (embCond base off slots door t a)
        (μ0.map (emb base off slots door)) (2 + (dilation : ℝ≥0∞) * T0) →
      ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q'))
        (embCond base off slots door t a) (μ0.map (emb base off slots door))
        (2 + (dilation : ℝ≥0∞) * T0 + cost)) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (.seq (loadCond φ off t)
        (.branch (condOp t) (.seq clearScratch p') (.seq clearScratch q')))
      (emb base off slots door a) (μ0.map (emb base off slots door))
      ((dilation : ℝ≥0∞) * (T0 + cost)) :=
  (distBounded_seq_pure (.of_execBoundedExact (loadCond_execBoundedExact φ hlay t a))
    (hbr (distBounded_seq_pure (.of_execBoundedExact (clearScratch_execBoundedExact a))
      hd))).congr_dist rfl (by
    calc _ = (dilation : ℝ≥0∞) * T0 + (6 + 2 + cost) := by ring
      _ ≤ (dilation : ℝ≥0∞) * T0 + (dilation : ℝ≥0∞) * cost := add_le_add_right hcost _
      _ = _ := by ring)

/-- Lift an access-bounded compositional distributional execution `ExecCodeDistBounded` (including
unbounded geometric loops, non-vacuously at any `L ≤ 2 ^ w`) to `Code B 3`, preserving the target
address frontier `targetBound base slots L` with expected-time dilation at most `dilation = 14`. -/
theorem compileCode_execCodeDistBounded (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞}
    (h : ExecCodeDistBounded w L c x μ T) :
    ExecCodeDistBounded (targetWidth subWidth w) (targetBound base slots L)
      (compileCode φ subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) := by
  classical
  let w' := targetWidth subWidth w
  let L' := targetBound base slots L
  let E := emb (r := r) base off slots door
  let EC (t : Cond r) := embCond (r := r) base off slots door t
  let wrapLoopD {t : Cond r} {lc : Code B 3} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞}
      (he : ExecCodeDistBounded w' L' lc (EC t x) (μ.map (EC t)) T')
      (hle : T' + 8 ≤ (dilation : ℝ≥0∞) * T) :
      ExecCodeDistBounded w' L' (.seq (loadCond φ off t) (.seq lc clearScratch)) (E x) (μ.map E)
        ((dilation : ℝ≥0∞) * T) :=
    (distBounded_seq_pure (.of_execBoundedExact (loadCond_execBoundedExact φ hlay t x))
      (distBounded_post_det (A := EC t) (fun y => decode_embWith hlay.off_add_le y) he
        (fun y => clearScratch_execBoundedExact y))).congr_dist rfl
      (le_trans (le_of_eq (by push_cast; ring)) hle)
  suffices H : ∀ {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞},
      ExecCodeDistBounded w L c x μ T →
      ExecCodeDistBounded w' L' (compileCode φ subWidth off slots c) (E x) (μ.map E)
        ((dilation : ℝ≥0∞) * T) ∧
      ∀ t b, c = .loop t b → ∃ T', T' + 8 ≤ (dilation : ℝ≥0∞) * T ∧
        ExecCodeDistBounded w' L'
          (.loop (condOp t) (compiledLoopBody φ subWidth off slots t
            (compileCode φ subWidth off slots b))) (EC t x) (μ.map (EC t)) T' from (H h).1
  intro c x μ T h
  induction h with
  | @of_execRandBounded _ _ m hmb =>
    obtain ⟨⟨m', hm', hfst, hexp⟩, hmloop, _⟩ :=
      compileCode_execRandBounded_full φ hArity hw hlay (door := door) hmb
    have mapEq {A : Data r → Data 3} {q : ProbComp (Data 3 × ℕ)}
        (hf : Prod.fst <$> q = (A ∘ Prod.fst) <$> m) :
        (Prod.fst <$> q).eval = (Prod.fst <$> m).eval.map A := by
      rw [hf, ← ProbComp.eval_map]
      simp [map_eq_bind_pure_comp, bind_assoc]
    refine ⟨(ExecCodeDistBounded.of_execRandBounded hm').congr_dist (mapEq hfst) hexp,
      fun t b hc => let ⟨ml', hml', hfl, hel⟩ := hmloop t b hc
        ⟨_, hel, (mapEq hfl) ▸ .of_execRandBounded hml'⟩⟩
  | mono _ hle ih =>
    exact ⟨ih.1.mono (mul_le_mul_right hle _), fun t b hc =>
      let ⟨T', hT', hd'⟩ := ih.2 t b hc
      ⟨T', hT'.trans (mul_le_mul_right hle _), hd'⟩⟩
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih1 ih2 =>
    have hE := emb_injective (r := r) (base := base) (off := off) (slots := slots) (door := door)
      hlay.off_add_le
    let T₂' := Function.extend E (fun y => (dilation : ℝ≥0∞) * T₂ y) (fun _ => 0)
    obtain ⟨hm, ht⟩ := distBounded_extend hE μ₁ μ₂ T₂
    refine ⟨(ih1.1.seq (T₂ := T₂') fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      dsimp only [T₂', E]
      rw [hE.extend_apply, hE.extend_apply]
      exact (ih2 y hy).1).congr_dist hm
        (by rw [ht, mul_add]), by simp⟩
  | @branch_pos t p q a μ0 T0 ht _ ih =>
    exact ⟨distBounded_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a μ0 T0 (by norm_num [dilation]) ih.1
      (.branch_pos ((condOp_holds base off slots door t a).mpr ht)), by simp⟩
  | @branch_neg t p q a μ0 T0 ht _ ih =>
    exact ⟨distBounded_branch_lift φ hlay t (compileCode φ subWidth off slots p)
      (compileCode φ subWidth off slots q) _ a μ0 T0 (by norm_num [dilation]) ih.1
      (.branch_neg (mt (condOp_holds base off slots door t a).mp ht)), by simp⟩
  | @loop_iter t b a μb μl Tb Tl ht _ _ ihb ihl =>
    have hEC : Function.Injective (EC t) := embWith_injective hlay.off_add_le _ _
    let Tl' := Function.extend (EC t) (fun y => (dilation : ℝ≥0∞) * Tl y) (fun _ => 0)
    obtain ⟨hm, ht_sum⟩ := distBounded_extend hEC μb μl Tl
    have hinner := (ExecCodeDistBounded.loop_iter (Tl := Tl')
      ((condOp_holds base off slots door t a).mpr ht)
      (distBounded_loopBody φ hlay t _ ihb.1) fun z hz => by
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨Ty, hTy, hdy⟩ := (ihl y hy).2 t b rfl
        dsimp only [Tl', EC]
        rw [hEC.extend_apply, hEC.extend_apply]
        exact hdy.mono (le_trans le_self_add hTy)).congr_dist hm le_rfl
    have hbd : (dilation : ℝ≥0∞) * Tb + 8 + 2 +
        ∑' z, (PMF.map (EC t) μb) z * Tl' z + 8 ≤
        (dilation : ℝ≥0∞) * (Tb + 2 + ∑' y, μb y * Tl y) := by
      dsimp only [Tl']
      rw [ht_sum]
      calc _ = (dilation : ℝ≥0∞) * (Tb + ∑' y, μb y * Tl y) + 18 := by ring
        _ ≤ (dilation : ℝ≥0∞) * (Tb + ∑' y, μb y * Tl y) + (dilation : ℝ≥0∞) * 2 := by
            gcongr
            norm_num [dilation]
        _ = _ := by ring
    exact ⟨wrapLoopD hinner hbd, fun _ _ hc => by cases hc; exact ⟨_, hbd, hinner⟩⟩
  | @loop_geometric t b _ _ _ _ B_body p_exit _ hp hpt _ hB hinv hpx ha ihb =>
    have hinner := distBounded_geom_lift φ hlay t (compileCode φ subWidth off slots b) hp hpt
      (fun z hzI hc => (ihb z hzI hc).1) hB hinv hpx ha
    have hbd : ((dilation : ℝ≥0∞) * B_body + 8 + 2) / p_exit + 2 + 8 ≤
        (dilation : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) := by
      rw [mul_add, ← mul_div_assoc, mul_add, add_assoc _ 8 2, add_assoc _ 2 8]
      gcongr <;> norm_num [dilation]
    exact ⟨wrapLoopD hinner hbd, fun _ _ hc => by cases hc; exact ⟨_, hbd, hinner⟩⟩

private theorem loopIterPMF_support_inv {t : Cond r} {I Q Inv : Data r → Prop}
    {μ : Data r → PMF (Data r)}
    (hinv : ∀ z, I z → t.Holds z → ∀ y ∈ (μ z).support, LoopStateInv t I Q y)
    (hI : ∀ z, I z → t.Holds z → Inv z → ∀ y ∈ (μ z).support, Inv y) :
    ∀ n z, LoopStateInv t I Q z → Inv z → ∀ u ∈ (loopIterPMF t μ n z).support, Inv u
  | 0, _, _, hiz, _, hu => by
    rw [loopIterPMF_zero, PMF.mem_support_pure_iff] at hu
    exact hu ▸ hiz
  | n + 1, z, hsz, hiz, u, hu => by
    rw [loopIterPMF_succ] at hu
    rcases hsz with ⟨hcz, hzI⟩ | ⟨hcz, hzQ⟩
    · rw [loopStepPMF_of_holds hcz, PMF.mem_support_bind_iff] at hu
      obtain ⟨v, hv, hvu⟩ := hu
      exact loopIterPMF_support_inv hinv hI n v (hinv z hzI hcz v hv) (hI z hzI hcz hiz v hv) u hvu
    · rw [loopStepPMF_of_not_holds hcz, PMF.pure_bind] at hu
      exact loopIterPMF_support_inv hinv hI n z (Or.inr ⟨hcz, hzQ⟩) hiz u hu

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
      rw [ProbComp.support_eval] at hy
      supp_cases hy
      exact hi _ ‹_›⟩
  | mono _ hle ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.mono hb hle, hi⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.seq h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | branch_pos hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_pos hc hb, hi⟩
  | branch_neg hc _ ih => exact let ⟨hb, hi⟩ := ih hx; ⟨.branch_neg hc hb, hi⟩
  | loop_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    refine ⟨.loop_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (ih2 y hy (hi1 y hy)).2 z hzy
  | @loop_geometric t _ I Q _ _ _ _ a hp hpt _ hB hinv hpx ha ihb =>
    have liftS {z} (hs : LoopStateInv t I Q z) (hi : Inv z) :
        LoopStateInv t (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) z :=
      hs.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2, hi⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2, hi⟩)
    refine ⟨.loop_geometric (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) hp hpt
      (fun z ⟨hzI, hzInv⟩ hc => (ihb z hzI hc hzInv).1) (fun z ⟨hzI, _⟩ => hB z hzI)
      (fun z ⟨hzI, hzInv⟩ hc y hy => liftS (hinv z hzI hc y hy) ((ihb z hzI hc hzInv).2 y hy))
      (fun z ⟨hzI, _⟩ => hpx z hzI) (liftS ha hx), fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := (mem_support_loopExitPMF hp hpt hinv hpx ha hy).2
    exact loopIterPMF_support_inv hinv (fun z hzI hc hzInv => (ihb z hzI hc hzInv).2) k a ha hx y hk

/-- Lift a compositional distributional execution `ExecCodeDist` preserved by `Inv` to `Code B 3`
with expected-time dilation at most `dilation = 14`. For same-width bounds with `L < 2 ^ w` or to
retain the target frontier `targetBound base slots L`, use `compileCode_execCodeDistBounded`. -/
theorem compileCode_execCodeDist (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : Inv x)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (targetWidth subWidth w) (compileCode φ subWidth off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) ∧
      ∀ y ∈ μ.support, Inv y :=
  let ⟨hb, hi⟩ := execCodeDistBounded_of_inv Inv hOp hRand hx h
  ⟨(compileCode_execCodeDistBounded φ hArity hw hlay hb).toExecCodeDist, hi⟩

/-- Unconditional distributional structured lifting at word width `w + 1`, assuming
`WidthSuccSpec B w` and `x.Bounded w`. -/
theorem compileCode_execCodeDist_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w base off slots door : ℕ} (hw : WidthSuccSpec B w)
    (hoff : off + r ≤ slots) (hbase : base ≤ 2 ^ w) (hslots : slots < 2 ^ w)
    {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T : ℝ≥0∞} (hx : x.Bounded w)
    (h : ExecCodeDist w c x μ T) :
    ExecCodeDist (w + 1) (compileCode φ true off slots c)
      (emb base off slots door x) (μ.map (emb base off slots door)) ((dilation : ℝ≥0∞) * T) :=
  (compileCode_execCodeDist φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth hoff hbase hslots) (fun d => d.Bounded w)
    (fun o d y hd ho => ⟨by
      cases o with
      | const | copy | alu => trivial
      | load _ a | store a _ => exact hd.1 a,
      Next.bounded (w := w) (p := [.op o]) (s := ⟨0, d⟩) (t := ⟨1, y⟩)
        (by simp [Next, step, ho]) hd⟩)
    (fun d dst src v hd hv => hd.set ((hd.1 src).of_le hv)) hx h).1

/-! ## §7. Direct per-instruction flat `Program` compiler -/

private def instrLen (subWidth : Bool) (off slots : ℕ) : Instr B r → ℕ
  | .op o => (compileOp φ subWidth off slots o).size
  | .jump _ => 1
  | .branch _ _ => 13
  | .halt _ => 4
  | .rand _ _ => 9

/-- Starting target program counter for source instruction index `k` (shifted by `basePC`). -/
def programOffset (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) (k : ℕ) : ℕ :=
  basePC + ((p.take k).map (instrLen φ subWidth off slots)).sum

private def emitInstr (subWidth : Bool) (off slots pc : ℕ) (offs : ℕ → ℕ) :
    Instr B r → Program B 3
  | .op o => (compileOp φ subWidth off slots o).assemble pc
  | .jump t => [.jump (offs t)]
  | .branch t target =>
    (loadCond φ off t).assemble pc ++
      ([.branch (condOp t) (pc + 10)] ++
        ((clearScratch.assemble (pc + 7) ++ [.jump (pc + 13)]) ++
          (clearScratch.assemble (pc + 10) ++ [.jump (offs target)])))
  | .halt i => (loadReg φ off i r0).assemble pc ++ [.halt r0]
  | .rand dst src => (compileRand φ off dst src).assemble pc

private def compileProgramAux (subWidth : Bool) (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ) :
    Program B r → Program B 3
  | [] => []
  | instr :: rest =>
    emitInstr φ subWidth off slots (offs k) offs instr ++
      compileProgramAux subWidth off slots offs (k + 1) rest

/-- Compile a flat `Program B r` directly into `Program B 3` assembled starting at `basePC`. -/
def compileProgramAt (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAux φ subWidth off slots (programOffset φ subWidth off slots basePC p) 0 p

/-- Compile a flat `Program B r` starting at instruction `0`. -/
abbrev compileProgram (subWidth : Bool) (off slots : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAt φ subWidth off slots 0 p

/-- Standalone `3`-register flat program wrapping `compileProgramAt` with `initBase`. -/
def reduceProgram (subWidth : Bool) (p : Program B r) : Program B 3 :=
  (initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p

private theorem length_emitInstr (subWidth : Bool) (off slots pc : ℕ) (offs : ℕ → ℕ)
    (instr : Instr B r) :
    (emitInstr φ subWidth off slots pc offs instr).length =
      instrLen φ subWidth off slots instr := by
  cases instr <;> simp [emitInstr, instrLen, Code.length_assemble, loadCond, loadReg,
    compileRand, storeReg, clearScratch, Code.size, Cslib.Program.Code.size]

private theorem instrLen_le (subWidth : Bool) (off slots : ℕ) (instr : Instr B r) :
    instrLen φ subWidth off slots instr ≤ dilation := by
  cases instr with
  | op o => exact size_compileOp φ subWidth off slots o
  | jump | branch | halt | rand => simp [instrLen, dilation]

private theorem length_compileProgramAux (subWidth : Bool) (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ)
    (q : Program B r) :
    (compileProgramAux φ subWidth off slots offs k q).length =
      (q.map (instrLen φ subWidth off slots)).sum := by
  induction q generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [compileProgramAux, length_emitInstr, ih]

theorem compileProgramAt_length_le (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) :
    (compileProgramAt φ subWidth off slots basePC p).length ≤ dilation * p.length := by
  rw [compileProgramAt, length_compileProgramAux]
  induction p with
  | nil => simp
  | cons instr _ ih =>
    have hle := instrLen_le φ subWidth off slots instr
    simp only [List.map_cons, List.sum_cons, List.length_cons, dilation] at *
    omega

theorem reduceProgram_length_le (subWidth : Bool) (p : Program B r) :
    (reduceProgram φ subWidth p).length ≤ dilation * p.length + initBaseSteps := by
  have h1 : ((initBase φ).assemble 0).length = initBaseSteps := by
    rw [Code.length_assemble, size_initBase]
  have h2 := compileProgramAt_length_le φ subWidth 0 r initBaseSteps p
  simp only [reduceProgram, List.length_append, h1]
  omega

private theorem programOffset_succ (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    programOffset φ subWidth off slots basePC p (k + 1) =
      programOffset φ subWidth off slots basePC p k + instrLen φ subWidth off slots instr := by
  simp only [programOffset, List.take_add_one, hk, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton, Nat.add_assoc]

private theorem reduceProgram_contains (subWidth : Bool) (p : Program B r) :
    (reduceProgram φ subWidth p).Contains initBaseSteps
      (compileProgramAt φ subWidth 0 r initBaseSteps p) := by
  have hself : (reduceProgram φ subWidth p).Contains 0
      ((initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p) :=
    Program.Contains.self _
  simpa [Code.length_assemble, size_initBase] using hself.append_right

private theorem reduceProgram_init_runs {subWidth : Bool} {w L : ℕ} {input : List ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L) (p : Program B r) :
    Runs (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input)
      ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ initBaseSteps := by
  have hself : (reduceProgram φ subWidth p).Contains 0
      ((initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p) :=
    Program.Contains.self _
  simpa [State.init, size_initBase] using
    (initBase_execBoundedExact φ input r (hlay.base_add_fits.of_le (Nat.le_add_right _ _))
      (L' := targetBound (input.length + 1) r L)).toExec.runs hself.append_left

private theorem contains_emitInstr (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    prog.Contains (programOffset φ subWidth off slots basePC p k)
      (emitInstr φ subWidth off slots (programOffset φ subWidth off slots basePC p k)
        (programOffset φ subWidth off slots basePC p) instr) := by
  let offs := programOffset φ subWidth off slots basePC p
  suffices ∀ (i : ℕ) (q : Program B r), p.drop i = q →
      prog.Contains (offs i) (compileProgramAux φ subWidth off slots offs i q) →
      ∀ {j : ℕ}, i ≤ j → p[j]? = some instr →
        prog.Contains (offs j) (emitInstr φ subWidth off slots (offs j) offs instr) from
    this 0 p rfl hprog (Nat.zero_le k) hk
  intro i q hdrop hcont
  induction q generalizing i with
  | nil =>
    intro j hij hj
    have : p.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  | cons hd tl ih =>
    intro j hij hj
    have hlt : i < p.length := Nat.lt_of_not_ge fun hge => by
      rw [List.drop_eq_nil_of_le hge] at hdrop
      cases hdrop
    have hi : p[i]? = some hd := by
      have := congrArg List.head? hdrop
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.head?_cons] at this
      rw [List.getElem?_eq_getElem hlt]
      exact this
    rcases Nat.eq_or_lt_of_le hij with rfl | hltj
    · rw [hi] at hj
      cases hj
      exact hcont.append_left
    · have hright := hcont.append_right
      rw [length_emitInstr, ← programOffset_succ φ subWidth off slots basePC p hi] at hright
      exact ih (i + 1) (by simpa [List.tail_drop] using congrArg List.tail hdrop) hright hltj hj

/-- Every `op` executed during the first `n` steps of a flat `Program` run accesses addresses
strictly below `L`. -/
@[expose] def RunsAccessBounded (w L : ℕ) (p : Program B r) (s : State r) (n : ℕ) : Prop :=
  ∀ u m o, m < n → Runs w p s u m → p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

private theorem next_step_sim (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {s t : State r} (hst : Next w p s t)
    (hb : ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data) :
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ d := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ subWidth off slots basePC p
  rcases hpc : p[s.pc]? with _ | instr
  · simp [Next, step, hpc] at hst
  have hc := contains_emitInstr φ subWidth off slots basePC p hprog hpc
  have hsucc := programOffset_succ φ subWidth off slots basePC p hpc
  cases instr with
  | op o =>
    simp only [Next, step, hpc] at hst
    rcases ho : o.eval w s.data with _ | y
    · simp [ho] at hst
    simp only [ho, Outcome.next.injEq] at hst
    subst hst
    obtain ⟨d, hd, he⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) (hb o hpc) ho
    have hrun := he.toExec.runs hc
    have hpos : 0 < (compileOp φ subWidth off slots o).size := by
      cases o with
      | const | copy | load | store => simp [compileOp, Code.size, Cslib.Program.Code.size]
      | alu =>
        unfold compileOp compileAlu
        dsimp only
        split_ifs <;> simp [storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 => by
      subst hd0
      have := congrArg State.pc (Relation.RelatesInSteps.zero_iff.mp hrun)
      dsimp only at this
      omega
    exact ⟨d, hd1, hd, by simpa only [offs, hsucc, instrLen] using hrun⟩
  | jump target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    exact ⟨1, le_rfl, by decide, .single (by simp [Next, step, hc.head])⟩
  | branch cond target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    have hlc : Runs w' prog ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩ 6 := by
      simpa only [size_loadCond] using
        (loadCond_execBoundedExact φ hlay cond s.data (door := door)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [Code.length_assemble, size_loadCond] at htail
    have harms := htail.append_right
    simp only [List.length_singleton] at harms
    have hclearJump {pc dst : ℕ}
        (hblk : prog.Contains pc (clearScratch.assemble pc ++ [.jump dst])) :
        Runs w' prog ⟨pc, embCond base off slots door cond s.data⟩
          ⟨dst, emb base off slots door s.data⟩ 3 :=
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := 0) s.data).toExec.runs
        hblk.append_left |>.trans (.single (by
          have hj := hblk.append_right.head
          rw [Code.length_assemble, size_clearScratch] at hj
          simp [Next, step, hj]))
    by_cases hcond : cond.Holds s.data
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 10, embCond base off slots door cond s.data⟩ := by
        dsimp only [offs]
        simp [Next, step, htail.head, (condOp_holds _ _ _ _ cond s.data).mpr hcond]
      have hblk : prog.Contains (offs s.pc + 10)
          (clearScratch.assemble (offs s.pc + 10) ++ [.jump (offs target)]) := by
        simpa [offs, Code.length_assemble, size_clearScratch] using harms.append_right
      exact ⟨10, by decide, by decide,
        hlc.trans ((Relation.RelatesInSteps.single s1).trans (hclearJump hblk))⟩
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 7, embCond base off slots door cond s.data⟩ := by
        dsimp only [offs]
        simp [Next, step, htail.head, mt (condOp_holds _ _ _ _ cond s.data).mp hcond]
      exact ⟨10, by decide, by decide, by
        rw [hsucc]
        exact hlc.trans ((Relation.RelatesInSteps.single s1).trans
          (hclearJump harms.append_left))⟩
  | halt _ | rand _ _ => simp [Next, step, hpc] at hst

/-- Lift an `L`-bounded flat multi-step run to `compileProgramAt`. -/
theorem compileProgramAt_runs (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {s t : State r} (hr : Runs w p s t n) (hb : RunsAccessBounded w L p s n) :
    let offs := programOffset φ subWidth off slots basePC p
    ∃ n' ≤ dilation * n,
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ n' := by
  induction hr with
  | refl => exact ⟨0, le_rfl, .refl _⟩
  | @tail u _ m hpre hst ih =>
    obtain ⟨n1, hn1, hr1⟩ := ih fun a k o hk ha hop => hb a k o (Nat.lt_succ_of_lt hk) ha hop
    obtain ⟨d, _, hd, hr2⟩ := next_step_sim φ hArity hw hlay (door := door) hprog hst
      fun o hop => hb u m o (Nat.lt_succ_self m) hpre hop
    exact ⟨n1 + d, by simp only [dilation] at hn1 hd ⊢; omega, hr1.trans hr2⟩

/-- Standalone flat-program reduction from `State.init input` on an `L`-bounded execution
(certifies step bound and output preservation given source-headroom `hlay`). -/
theorem reduceProgram_executes (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L v n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w L p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) v n' := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := he
  simp only [Nat.add_sub_cancel] at hb
  have hprog := reduceProgram_contains φ subWidth p
  have hinit := reduceProgram_init_runs φ hlay p
  obtain ⟨n1, hn1, hbody⟩ := compileProgramAt_runs φ hArity hw hlay (door := 0) hprog hrun hb
  rcases hpc : p[t.pc]? with _ | instr
  · simp [step, hpc] at hhalt
  cases instr with
  | op o =>
    simp only [step, hpc] at hhalt
    cases ho : o.eval w t.data <;> simp [ho] at hhalt
  | jump | branch | rand => simp [step, hpc] at hhalt
  | halt i =>
    simp only [step, hpc, Outcome.halt.injEq] at hhalt
    subst hhalt
    have hc := contains_emitInstr φ subWidth 0 r initBaseSteps p hprog hpc
    have hld := (loadReg_r0_execBoundedExact φ hlay t.data i (door := 0) (v0 := 0)
      (v1 := 0)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [size_loadReg] at hld
    rw [Code.length_assemble, size_loadReg] at htail
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset]] at hbody
    refine ⟨initBaseSteps + n1 + 3 + 1, by simp only [dilation, initBaseSteps] at hn1 ⊢; omega,
      ⟨_, initBaseSteps + n1 + 3, (hinit.trans hbody).trans hld, ?_, rfl⟩⟩
    simp [step, htail.head, embWith]

/-- No-headroom standalone flat-program corollary under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w` (certifies source headroom, time, and output). -/
theorem reduceProgram_executes_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S v n : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w S p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes w (reduceProgram φ false p) (.init input) v n' :=
  reduceProgram_executes φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) he hb

/-- No-headroom standalone flat-program corollary at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, and `r < 2 ^ w` (certifies time and output). -/
theorem reduceProgram_executes_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w v n : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (he : Executes w p (.init input) v n) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (w + 1) (reduceProgram φ true p) (.init input) v n' := by
  refine reduceProgram_executes φ hArity (subWidth := true) (fun _ => hw)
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

private theorem runs_prefix_of_le {w' k d : ℕ} {prog : Program B 3} {a b : State 3}
    (h : Runs w' prog a b d) (hk : k ≤ d) : ∃ mid, Runs w' prog a mid k :=
  let ⟨mid, h1, _⟩ := Relation.RelatesInSteps.add_iff.mp (Nat.add_sub_cancel' hk ▸ h)
  ⟨mid, h1⟩

private theorem rand_step_sim (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {u : State r} (hnf : RandCfg.faulted ∉ (stepRand w p (.running u)).eval.support)
    (hb : ∀ o, p[u.pc]? = some (.op o) → o.BoundedAccess L u.data) :
    let w' := targetWidth subWidth w
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      (∀ T < d, ∀ cfg ∈ (evalRand w' prog T ⟨offs u.pc, emb base off slots door u.data⟩).support,
        ∃ z, cfg = .running z) ∧
      (runRand w' prog d (.running ⟨offs u.pc, emb base off slots door u.data⟩)).eval =
        (stepRand w p (.running u)).eval.map fun
          | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
          | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
          | .faulted => .faulted := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ subWidth off slots basePC p
  let s' : State 3 := ⟨offs u.pc, emb base off slots door u.data⟩
  have hmid_of_runs {d : ℕ} {z : State 3} (hr : Runs w' prog s' z d) {T : ℕ} (hT : T ≤ d) :
      ∀ cfg ∈ (evalRand w' prog T s').support, ∃ q, cfg = .running q := by
    obtain ⟨mid, hm⟩ := runs_prefix_of_le hr hT
    intro cfg hc
    rw [evalRand, runRand_eq_pure_running_of_runs hm, ProbComp.eval_pure] at hc
    exact ⟨mid, (PMF.mem_support_pure_iff _ _).mp hc⟩
  have hdet {t : State r} (hst : Next w p u t)
      (hsr : stepRand w p (.running u) = pure (.running t)) :
      ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
        (∀ T < d, ∀ cfg ∈ (evalRand w' prog T s').support, ∃ z, cfg = .running z) ∧
        (runRand w' prog d (.running s')).eval =
          (stepRand w p (.running u)).eval.map fun
            | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
            | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
            | .faulted => .faulted := by
    obtain ⟨d, hd1, hd2, hr⟩ := next_step_sim φ hArity hw hlay (door := door) hprog hst hb
    refine ⟨d, hd1, hd2, fun T hT => hmid_of_runs hr hT.le, ?_⟩
    rw [runRand_eq_pure_running_of_runs hr, hsr, ProbComp.eval_pure, ProbComp.eval_pure,
      PMF.pure_map]
  rcases hpc : p[u.pc]? with _ | instr
  · exact absurd (by simp [stepRand_none hpc]) hnf
  cases instr with
  | op o =>
    rcases ho : o.eval w u.data with _ | y
    · exact absurd (by simp [stepRand_op_fault hpc ho]) hnf
    exact hdet (by simp [Next, step, hpc, ho]) (stepRand_op hpc ho)
  | jump target => exact hdet (by simp [Next, step, hpc]) (stepRand_jump hpc)
  | branch cond target => exact hdet (by simp [Next, step, hpc]) (stepRand_branch hpc)
  | halt i =>
    have hc := contains_emitInstr φ subWidth off slots basePC p hprog hpc
    have hld := (loadReg_r0_execBoundedExact φ hlay u.data i (door := door) (v0 := 0)
      (v1 := 0)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [size_loadReg] at hld
    rw [Code.length_assemble, size_loadReg] at htail
    refine ⟨4, by decide, by decide, fun T hT => hmid_of_runs hld (by omega), ?_⟩
    rw [show (4 : ℕ) = 3 + 1 from rfl, runRand_add, show emb base off slots door u.data =
      embWith base off slots door 0 0 u.data from rfl, runRand_eq_pure_running_of_runs hld,
      pure_bind, runRand_succ, stepRand_halt htail.head, pure_bind, runRand_zero, stepRand_halt hpc]
    simp [embWith]
  | rand dst src =>
    by_cases hfit : Fits w (u.data.regs src)
    · have hc := contains_emitInstr φ subWidth off slots basePC p hprog hpc
      have hsucc := programOffset_succ φ subWidth off slots basePC p hpc
      have h1 := (loadReg_r0_execBoundedExact φ hlay u.data src (door := door) (v0 := 0)
        (v1 := 0)).toExec.runs hc.append_left
      have hrest := hc.append_right
      rw [size_loadReg] at h1
      rw [Cslib.Program.Code.length_assemble,
        show Cslib.Program.Code.size (loadReg φ off src r0) = 3 from rfl] at hrest
      have hmid_eq (k : ℕ) := ((storeAndClear_exec φ hlay u.data dst (door := door) (v := k)
        (v1' := 0)).toExec.runs
          (by simpa [Code.assemble, emitInstr, compileRand] using hrest.cons_tail))
      refine ⟨9, by decide, by decide, fun T hT cfg hcfg => ?_, ?_⟩
      · by_cases hT3 : T ≤ 3
        · exact hmid_of_runs h1 hT3 cfg hcfg
        · rw [show T = 3 + 1 + (T - 4) by omega, evalRand, runRand_add, runRand_add,
            show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
            runRand_eq_pure_running_of_runs h1, pure_bind, runRand_succ,
            stepRand_rand_of_fits hrest.head (by simpa [embWith] using fits_targetWidth hfit),
            ProbComp.eval_bind] at hcfg
          simp only [runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcfg
          rcases hcfg with ⟨_, ⟨_, ⟨k, _, rfl⟩, rfl⟩, hcf⟩
          rw [set_embWith_r0] at hcf
          obtain ⟨z, hz⟩ := runs_prefix_of_le (k := T - 4) (hmid_eq k.val) (by omega)
          rw [runRand_eq_pure_running_of_runs hz, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hcf
          exact ⟨z, hcf⟩
      · rw [show (9 : ℕ) = 3 + 1 + 5 from rfl, runRand_add, runRand_add,
          show emb base off slots door u.data = embWith base off slots door 0 0 u.data from rfl,
          runRand_eq_pure_running_of_runs h1, pure_bind, runRand_succ,
          stepRand_rand_of_fits hrest.head (by simpa [embWith] using fits_targetWidth hfit),
          stepRand_rand_of_fits hpc hfit]
        simp only [bind_assoc, pure_bind, runRand_zero, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        have hk := hmid_eq k.val
        have hpc9 : offs u.pc + 3 + 1 + ((storeReg φ off dst r0 r1).seq clearScratch).size =
            offs (u.pc + 1) := by
          dsimp only [offs]
          rw [hsucc]
          simp [instrLen, storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
        rw [hpc9] at hk
        rw [set_embWith_r0, runRand_eq_pure_running_of_runs hk, ProbComp.eval_pure]
    · exact absurd (by simp [stepRand_rand_of_not_fits hpc hfit]) hnf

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
    refine le_trans ?_ (le_tsum (f := fun c => (runRand w' prog a (.running s)).eval c *
      (runRand w' prog (b - a) c).eval (.halted v d)) (.halted v d))
    simp [runRand_halted]
  · simp [Set.indicator_of_notMem hc]

private theorem randAccessBounded_step {w L : ℕ} {p : Program B r} {s u : State r}
    (hb : RandAccessBounded w L p s)
    (hu : RandCfg.running u ∈ (stepRand w p (.running s)).eval.support) :
    RandAccessBounded w L p u := fun t z hz => hb (t + 1) z (by
  simp only [evalRand, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨.running u, hu, hz⟩)

private theorem evalRand_unfold_src {w : ℕ} (p : Program B r) (s : State r) (t : ℕ) :
    evalRand w p (t + 1) s = (stepRand w p (.running s)).eval.bind fun
      | .running z => evalRand w p t z
      | .halted v d0 => PMF.pure (.halted v d0)
      | .faulted => PMF.pure .faulted := by
  rw [evalRand, runRand_succ, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
  cases cfg <;> simp [evalRand, runRand_halted, runRand_faulted]

private theorem evalRand_unfold_tgt {w w' base off slots door d rem : ℕ} {p : Program B r}
    {prog : Program B 3} {offs : ℕ → ℕ} {s : State r}
    (hstep : (runRand w' prog d (.running ⟨offs s.pc, emb base off slots door s.data⟩)).eval =
      (stepRand w p (.running s)).eval.map fun
        | .running z => .running ⟨offs z.pc, emb base off slots door z.data⟩
        | .halted v d0 => .halted v (embWith base off slots door v 0 d0)
        | .faulted => .faulted) :
    evalRand w' prog (d + rem) ⟨offs s.pc, emb base off slots door s.data⟩ =
      (stepRand w p (.running s)).eval.bind fun
        | .running z => evalRand w' prog rem ⟨offs z.pc, emb base off slots door z.data⟩
        | .halted v d0 => PMF.pure (.halted v (embWith base off slots door v 0 d0))
        | .faulted => PMF.pure .faulted := by
  rw [evalRand, runRand_add, ProbComp.eval_bind, hstep, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun cfg _ => ?_
  cases cfg with
  | running => rfl
  | halted | faulted => simp [runRand_halted, runRand_faulted]

private theorem pure_halted_outerMeasure_eq {base off slots door v : ℕ} (hoff : off + r ≤ slots)
    (d0 : Data r) (A : ℕ × Data r → Prop) :
    (PMF.pure (RandCfg.halted v (embWith base off slots door v 0 d0))).toOuterMeasure
        (liftHaltedEvent base off slots A) =
      (PMF.pure (RandCfg.halted v d0)).toOuterMeasure (haltedEvent A) := by
  by_cases hA : A (v, d0) <;>
    simp [hA, PMF.toOuterMeasure_pure_apply, liftHaltedEvent, haltedEvent, decode_embWith hoff]

private theorem compileProgramAt_rand_upper (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p)) :
    ∀ t s, RandAccessBounded w L p s →
      let s' : State 3 := ⟨programOffset φ subWidth off slots basePC p s.pc,
        emb base off slots door s.data⟩
      RandCfg.faulted ∉ (evalRand (targetWidth subWidth w) prog t s').support ∧
        ∀ A, (evalRand (targetWidth subWidth w) prog t s').toOuterMeasure
            (liftHaltedEvent base off slots A) ≤
          (evalRand w p t s).toOuterMeasure (haltedEvent A) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s hs
    have hs0 := hs 0 s (by simp [evalRand])
    obtain ⟨d, hd1, _, hmid, hstep⟩ :=
      rand_step_sim φ hArity hw hlay (door := door) hprog hs0.1 hs0.2
    by_cases hlt : t < d
    · refine ⟨(fun hf => by obtain ⟨_, h⟩ := hmid t hlt _ hf; cases h), fun A => ?_⟩
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff.mpr]
      · exact bot_le
      · intro cfg
        by_cases hc : cfg ∈ (evalRand (targetWidth subWidth w) prog t
            ⟨programOffset φ subWidth off slots basePC p s.pc,
              emb base off slots door s.data⟩).support
        · obtain ⟨_, rfl⟩ := hmid t hlt cfg hc
          simp [liftHaltedEvent]
        · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hc)]
    · have hge : d ≤ t := Nat.le_of_not_lt hlt
      have heval := Nat.add_sub_cancel' hge ▸ evalRand_unfold_tgt (rem := t - d) hstep
      have hsrc := Nat.sub_add_cancel (by omega : 1 ≤ t) ▸ evalRand_unfold_src (w := w) p s (t - 1)
      refine ⟨?_, fun A => ?_⟩
      · rw [heval, PMF.mem_support_bind_iff]
        rintro ⟨cfg, hcfg, hf'⟩
        cases cfg with
        | running z => exact (ih (t - d) (by omega) z (randAccessBounded_step hs hcfg)).1 hf'
        | halted => simp at hf'
        | faulted => exact hs0.1 hcfg
      · rw [heval, hsrc, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        refine tsum_le_tsum fun cfg => ?_
        by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
        · cases cfg with
          | running z =>
            gcongr
            exact ((ih (t - d) (by omega) z (randAccessBounded_step hs hcfg)).2 A).trans
              (evalRand_haltedEvent_mono w p z (haltedEvent A)
                (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (by omega))
          | halted v d0 => rw [pure_halted_outerMeasure_eq hlay.off_add_le d0 A]
          | faulted => exact absurd hcfg hs0.1
        · rw [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcfg), zero_mul, zero_mul]

private theorem compileProgramAt_rand_lower (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p)) :
    ∀ t s A, RandAccessBounded w L p s →
      (evalRand w p t s).toOuterMeasure (haltedEvent A) ≤
        (evalRand (targetWidth subWidth w) prog (dilation * t)
          ⟨programOffset φ subWidth off slots basePC p s.pc,
            emb base off slots door s.data⟩).toOuterMeasure (liftHaltedEvent base off slots A) := by
  intro t
  induction t with
  | zero => intro s A _; simp [evalRand, PMF.toOuterMeasure_pure_apply, haltedEvent]
  | succ t ih =>
    intro s A hs
    have hs0 := hs 0 s (by simp [evalRand])
    obtain ⟨d, _, hd2, _, hstep⟩ := rand_step_sim φ hArity hw hlay (door := door) hprog hs0.1 hs0.2
    refine le_trans ?_ (evalRand_haltedEvent_mono (targetWidth subWidth w) prog _
      (liftHaltedEvent base off slots A) (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
      (a := d + dilation * t) (by simp only [dilation] at hd2 ⊢; omega))
    dsimp only
    rw [evalRand_unfold_src, evalRand_unfold_tgt (rem := dilation * t) hstep,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun cfg => ?_
    by_cases hcfg : cfg ∈ (stepRand w p (.running s)).eval.support
    · cases cfg with
      | running z => gcongr; exact ih z A (randAccessBounded_step hs hcfg)
      | halted v d0 => rw [pure_halted_outerMeasure_eq hlay.off_add_le d0 A]
      | faulted => exact absurd hcfg hs0.1
    · rw [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcfg), zero_mul, zero_mul]

private theorem evalRand_reduceProgram_shift {subWidth : Bool} {w L : ℕ} {input : List ℕ}
    (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    (p : Program B r) (t : ℕ) :
    evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) (initBaseSteps + t)
        (.init input) =
      evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) t
        ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ := by
  simp only [evalRand, runRand_add,
    runRand_eq_pure_running_of_runs (reduceProgram_init_runs φ hlay p), pure_bind]

private theorem reduceProgram_faultFree (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    RandFaultFree (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) := by
  intro T
  rw [← ProbComp.support_eval]
  by_cases hT : T < initBaseSteps
  · obtain ⟨_, hm⟩ := runs_prefix_of_le (reduceProgram_init_runs φ hlay p) hT.le
    rw [runRand_eq_pure_running_of_runs hm, ProbComp.eval_pure]
    simp
  · rw [show T = initBaseSteps + (T - initBaseSteps) by omega]
    change RandCfg.faulted ∉ (evalRand _ _ _ _).support
    rw [evalRand_reduceProgram_shift φ hlay p]
    have h1 := (compileProgramAt_rand_upper φ hArity hw hlay (door := 0)
      (reduceProgram_contains φ subWidth p) (T - initBaseSteps) (.init input) hb).1
    simpa [State.init, programOffset] using h1

/-- Exact halting-event probability preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_iSup_halted_eq (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) (A : ℕ × Data r → Prop) :
    (⨆ T : ℕ, (evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) T
        (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A)) =
      (⨆ T : ℕ, (evalRand w p T (.init input)).toOuterMeasure (haltedEvent A)) := by
  have hprog := reduceProgram_contains φ subWidth p
  have hmono := evalRand_haltedEvent_mono (targetWidth subWidth w) (reduceProgram φ subWidth p)
    (.init input) (liftHaltedEvent (input.length + 1) 0 r A) (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
  apply le_antisymm
  · refine iSup_le fun T => (hmono (Nat.le_add_left T initBaseSteps)).trans ?_
    dsimp only
    rw [evalRand_reduceProgram_shift φ hlay p T]
    have h1 := (compileProgramAt_rand_upper φ hArity hw hlay (door := 0) hprog T
      (.init input) hb).2 A
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset]] at h1
    exact h1.trans (le_iSup (fun n => (evalRand w p n (.init input)).toOuterMeasure
      (haltedEvent A)) T)
  · refine iSup_le fun T => ?_
    have h2 := compileProgramAt_rand_lower φ hArity hw hlay (door := 0) hprog T (.init input) A hb
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset]] at h2
    refine h2.trans ?_
    rw [← evalRand_reduceProgram_shift φ hlay p (dilation * T)]
    exact le_iSup (fun n => (evalRand (targetWidth subWidth w) (reduceProgram φ subWidth p) n
      (.init input)).toOuterMeasure (liftHaltedEvent (input.length + 1) 0 r A))
      (initBaseSteps + dilation * T)

/-- Fault-freeness and almost-sure halting preservation for randomized flat `reduceProgram`. -/
theorem reduceProgram_almostSurelyHalts (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input))
    (hash : AlmostSurelyHalts w p (.init input)) :
    AlmostSurelyHalts (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) := by
  refine ⟨reduceProgram_faultFree φ hArity hw hlay hb, ?_⟩
  have h1 : RandCfg.haltedSet 3 =
      liftHaltedEvent (r := r) (input.length + 1) 0 r (fun _ => True) := by
    ext cfg
    simp [RandCfg.haltedSet, liftHaltedEvent]
  have h2 : RandCfg.haltedSet r = haltedEvent (fun _ => True) := by
    ext cfg
    simp [RandCfg.haltedSet, haltedEvent]
  rw [h1, reduceProgram_iSup_halted_eq φ hArity hw hlay hb, ← h2]
  exact hash.2

private theorem randFaultFree_of_accessBounded {w L : ℕ} {p : Program B r} {s : State r}
    (hb : RandAccessBounded w L p s) : RandFaultFree w p s := by
  intro t
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [← ProbComp.support_eval, runRand_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    rintro ⟨cfg, hcfg, hf'⟩
    cases cfg with
    | running u => exact ih (randAccessBounded_step hb hcfg) (ProbComp.support_eval _ ▸ hf')
    | halted => simp [runRand_halted] at hf'
    | faulted => exact (hb 0 s (by simp [evalRand])).1 hcfg

private theorem tsum_nat_le_mul_add {f g : ℕ → ℝ≥0∞} {d c : ℕ} (hd : 0 < d)
    (hf1 : ∀ i < c, f i ≤ 1) (hfg : ∀ t (j : Fin d), f (c + (d * t + j.val)) ≤ g t) :
    ∑' t, f t ≤ (d : ℝ≥0∞) * ∑' t, g t + c := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := c) (f := f), add_comm]
  refine add_le_add ?_ ?_
  · let e : ℕ × Fin d ≃ ℕ :=
      { toFun := fun p => d * p.1 + p.2.val
        invFun := fun n => (n / d, ⟨n % d, Nat.mod_lt _ hd⟩)
        left_inv := fun ⟨q, r⟩ => Prod.ext (by simp [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt])
          (Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun n => Nat.div_add_mod n d }
    rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t => ?_
    rw [tsum_fintype]
    calc ∑ j : Fin d, f (d * t + j.val + c)
        ≤ ∑ _j : Fin d, g t := Finset.sum_le_sum fun j _ => by simpa [Nat.add_comm] using hfg t j
      _ = (d : ℝ≥0∞) * g t := by simp [Finset.card_univ]
  · calc ∑ i ∈ Finset.range c, f i
        ≤ ∑ _i ∈ Finset.range c, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i hi => hf1 i (Finset.mem_range.mp hi)
      _ = c := by simp

/-- Expected-time dilation `expectedTime ≤ 14 * T + 6` for randomized flat `reduceProgram`
(certifies expected time and fault-freeness given source access bound `hb` and layout `hlay`). -/
theorem reduceProgram_expectedTime_le (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (hb : RandAccessBounded w L p (.init input)) :
    expectedTime (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps := by
  let w' := targetWidth subWidth w
  let p' := reduceProgram φ subWidth p
  have hff' := reduceProgram_faultFree φ hArity hw hlay hb
  have hff := randFaultFree_of_accessBounded hb
  have hrun_le (t : ℕ) (j : Fin dilation) :
      (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
          (RandCfg.runningSet 3) ≤
        (evalRand w p t (.init input)).toOuterMeasure (RandCfg.runningSet r) := by
    have hsum1 := hff'.running_add_halted_eq_one (initBaseSteps + (dilation * t + j.val))
    have hsum2 := hff.running_add_halted_eq_one t
    have h2 := compileProgramAt_rand_lower φ hArity hw hlay (door := 0)
      (reduceProgram_contains φ subWidth p) t (.init input) (fun _ => True) hb
    rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
      simp [programOffset]] at h2
    have hhal : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≤
        (evalRand w' p' (initBaseSteps + (dilation * t + j.val)) (.init input)).toOuterMeasure
          (RandCfg.haltedSet 3) := by
      rw [show RandCfg.haltedSet r = haltedEvent (fun _ => True) by ext; simp [RandCfg.haltedSet,
        haltedEvent], show RandCfg.haltedSet 3 = liftHaltedEvent (r := r) (input.length + 1) 0 r
        (fun _ => True) by ext; simp [RandCfg.haltedSet, liftHaltedEvent],
        evalRand_reduceProgram_shift φ hlay p]
      exact h2.trans (evalRand_haltedEvent_mono w' p' _
        (liftHaltedEvent (r := r) (input.length + 1) 0 r fun _ => True)
        (fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) (Nat.le_add_right _ _))
    have hle1 : (evalRand w p t (.init input)).toOuterMeasure (RandCfg.haltedSet r) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hsum2 ▸ le_add_self) ENNReal.one_lt_top)
    exact ENNReal.le_of_add_le_add_right hle1
      ((add_le_add_right hhal _).trans_eq (hsum1.trans hsum2.symm))
  exact tsum_nat_le_mul_add (d := dilation) (c := initBaseSteps) (by decide)
    (fun i _ => (evalRand w' p' i (.init input)).toOuterMeasure_apply _ ▸
      (tsum_le_tsum fun cfg => Set.indicator_le_self _ _ cfg).trans_eq
        (evalRand w' p' i (.init input)).tsum_coe)
    hrun_le

private theorem randAccessBounded_of_faultFree {w : ℕ} {p : Program B r} {input : List ℕ}
    (hfit : InputFits w input) (hff : RandFaultFree w p (.init input)) :
    RandAccessBounded w (2 ^ w) p (.init input) := by
  intro t u hu
  refine ⟨fun hf => hff (t + 1) ?_, fun o hop => ?_⟩
  · rw [← ProbComp.support_eval, runRand_add, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨.running u, hu, by simpa [runRand_succ] using hf⟩
  · have hub : (RandCfg.running u).Bounded w :=
      runRand_bounded_init hfit (ProbComp.support_eval _ ▸ hu)
    cases o with
    | const | copy | alu => trivial
    | load _ addr | store addr _ => exact hub.1 addr

/-- No-headroom randomized flat-program expected-time corollary under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`), `2 ≤ w`, and `2 * r < 2 ^ w` (certifies source headroom and expected time). -/
theorem reduceProgram_expectedTime_le_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hw2 : 2 ≤ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (hb : RandAccessBounded w S p (.init input)) :
    expectedTime w (reduceProgram φ false p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) hb

/-- No-headroom randomized flat-program expected-time corollary at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, `RandFaultFree w p (.init input)`, and `r < 2 ^ w`. -/
theorem reduceProgram_expectedTime_le_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (hff : RandFaultFree w p (.init input)) :
    expectedTime (w + 1) (reduceProgram φ true p) (.init input) ≤
      (dilation : ℝ≥0∞) * expectedTime w p (.init input) + initBaseSteps :=
  reduceProgram_expectedTime_le φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw)
    (randAccessBounded_of_faultFree hfit hff)

end Compile

end Cslib.WordRAM.RegisterReduce

end
