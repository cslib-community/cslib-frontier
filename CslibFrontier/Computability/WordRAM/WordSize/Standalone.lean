/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.Resizable.Rename
public import CslibFrontier.Computability.WordRAM.MapOp
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Multiword.Exact

/-!
# High-watermark corollaries, flat and resizable compilers, and front-door wrappers

Layer-2 wrappers built on `Cslib.WordRAM.WordSize.Compile`, `Cslib.WordRAM.WordSize.BitStream`, and
`Cslib.WordRAM.Multiword.Exact`:

* **Contiguous `M`-bit high-watermark arithmetic** (`mul_lt_two_pow_of_two_mul_le`,
  `one_add_packedWords_lt_two_pow`, `one_add_packedWords_le_two_pow`): turns `S * w₁ ≤ M ≤ 2 ^ w₂`
  into the word-size fit and standalone `base = 1` frontier obligations (`2 ≤ w₂` already implies
  strict `1 + packedWords S w₁ w₂ < 2 ^ w₂`, with no dependence on the ratio cap `C`).
* **Uniform flat `Program` compilation** (`compileProgram`, `compileProgram_executesBounded`,
  `compileProgram_executesBounded_of_lt`): compiles arbitrary flat programs over `Basis.exact` or
  `Basis.standard` via a static jump-offset table so per-step dilation `multiStepFactor C maxBits`
  is independent of `p.length`, `S`, `w₁`, and `w₂`, preserves explicit memory-access bounds
  `< base + packedWords S w₁ w₂` (`NextBounded` / `RunsBounded` / `ExecutesBounded`), writes the
  full logical halting value across `flatOutLimbs r C`, and halts with `min v (2 ^ w₂ - 1)` in
  `flatOutReg r C` (collapsing to `v` whenever `v < 2 ^ w₂`).
* **Resizable `RCode` compilation** (`compileRCodeSingleWithRand`, `compileRCodeMultiWithRand`,
  `compileRCodeWithRand`, plus deterministic specializations `compileRCodeSingle`,
  `compileRCodeMulti`, `compileRCode`): lifts `RDemonicExec` with exact live frontier
  `base + packedWords src.frontier w₁ w₂` and peak frontier `base + packedWords S_peak w₁ w₂`,
  reusing `growWordCode` and `shrinkWordCode`.
* **Zero-extra-argument front doors**: fixed source width (`bakeWidthCode`,
  `compileBakeWidthCode`), custom width initializers (`compileWithWidthRule`), doubling
  (`compileDoubleCode`, `w₁ = 2 * w₂`), halving (`compileHalveCode`, `w₁ = w₂ / 2` on the
  single-register path), sublinear-time standalone packed entry starting at `base = 1`
  (`standalonePackedCode`, preserving `mem 0`), linear-time packing of disjoint word-by-word inputs
  (`packInputCode`), and single-word output extraction (`extractOutputCode`).

## Width sensitivity and literal step cost

Compiled routines invoke `Op.exactWidth` (`ReadsWidth`) so target code is uniform in the physical
word width `w₂`. On the multi-limb path, the per-step dilation factor
`multiStepFactor C maxBits` includes `(4 * (3 * C) + 1) * maxBits`, where `maxBits` is the maximum
bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in the source program.

## Main definitions

* `Cslib.WordRAM.WordSize.NextBounded`, `RunsBounded`, `ExecutesBounded`, `programExactToStandard`
* `Cslib.WordRAM.WordSize.compileProgram`, `flatOutLimbs`, `flatOutReg`, `programMaxConstBits`
* `Cslib.WordRAM.WordSize.IsRandFreeR`, `RSingleRel`, `RMultiRel`
* `Cslib.WordRAM.WordSize.compileRCodeSingleWithRand`, `compileRCodeMultiWithRand`,
  `compileRCodeWithRand`, `compileRCodeSingle`, `compileRCodeMulti`, `compileRCode`
* `Cslib.WordRAM.WordSize.bakeWidthCode`, `compileBakeWidthCode`, `compileWithWidthRule`,
  `compileDoubleCode`, `compileHalveCode`, `standalonePackedCode`, `packInputCode`,
  `extractOutputCode`

## Main results

* `Cslib.WordRAM.WordSize.mul_lt_two_pow_of_two_mul_le`,
  `Cslib.WordRAM.WordSize.one_add_packedWords_lt_two_pow`,
  `Cslib.WordRAM.WordSize.one_add_packedWords_le_two_pow`
* `Cslib.WordRAM.WordSize.compileProgram_executesBounded`,
  `Cslib.WordRAM.WordSize.compileProgram_executesBounded_of_lt`,
  `Cslib.WordRAM.WordSize.ExecutesBounded.exactToStandard`
* `Cslib.WordRAM.WordSize.compileRCodeSingleWithRand_exec`,
  `Cslib.WordRAM.WordSize.compileRCodeMultiWithRand_exec`,
  `Cslib.WordRAM.WordSize.compileRCodeWithRand_exec`, `Cslib.WordRAM.WordSize.compileRCode_exec`
* `Cslib.WordRAM.WordSize.compileWithWidthRule_execBounded`,
  `Cslib.WordRAM.WordSize.compileBakeWidthCode_execBounded`,
  `Cslib.WordRAM.WordSize.compileDoubleCode_execBounded`,
  `Cslib.WordRAM.WordSize.compileHalveCode_execBounded`,
  `Cslib.WordRAM.WordSize.standalonePackedCode_execBounded`,
  `Cslib.WordRAM.WordSize.packInputCode_execBounded`,
  `Cslib.WordRAM.WordSize.extractOutputCode_exec`
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.Multiword.Workspace (IsDigit)
open Cslib.WordRAM.Multiword.Schoolbook (registers)
open Cslib.WordRAM.Multiword.Exact
open Cslib.WordRAM.Resizable

private theorem sq_lt_two_mul_two_pow {w : ℕ} (hw : 2 ≤ w) : w * w < 2 * 2 ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hw) with rfl | hk
    · decide
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk2
      · decide
      · have hih := ih (by omega)
        have hstep : 2 * k + 1 ≤ k * k := by nlinarith
        rw [Nat.pow_succ]
        nlinarith

/-! ## Section 1: Contiguous `M`-bit high-watermark arithmetic -/

/-- Any ratio cap `C` satisfying `max 2 (2 * C) ≤ w₂` ensures `C * w₂ < 2 ^ w₂` (so every logical
width `w₁ ≤ C * w₂` fits inside a single target word). -/
theorem mul_lt_two_pow_of_two_mul_le {C w₂ : ℕ} (hw₂ : max 2 (2 * C) ≤ w₂) : C * w₂ < 2 ^ w₂ := by
  have h1 : 2 ≤ w₂ := le_trans (le_max_left _ _) hw₂
  have h2 : 2 * C ≤ w₂ := le_trans (le_max_right _ _) hw₂
  have hsq := sq_lt_two_mul_two_pow h1
  have hmul : 2 * (C * w₂) ≤ w₂ * w₂ := by nlinarith
  omega

/-- Under a contiguous `M`-bit budget `S * w₁ ≤ M ≤ 2 ^ w₂`, every target width `2 ≤ w₂` already
places the standalone `base = 1` frontier strictly below `2 ^ w₂` (`Fits w₂`). -/
theorem one_add_packedWords_lt_two_pow {S w₁ w₂ M : ℕ} (hM : S * w₁ ≤ M) (hwM : M ≤ 2 ^ w₂)
    (hw₂ : 2 ≤ w₂) : 1 + packedWords S w₁ w₂ < 2 ^ w₂ := by
  have hwpos : 0 < w₂ := by omega
  have hdiv : packedWords S w₁ w₂ < 2 ^ w₂ - 1 := by
    unfold packedWords
    rw [Nat.div_lt_iff_lt_mul hwpos]
    have hpow : 4 ≤ 2 ^ w₂ :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂)
    have hlin : 2 * w₂ ≤ 2 ^ w₂ := by
      clear hM hwM hpow hwpos
      induction w₂ with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hw₂) with rfl | hk
        · decide
        · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk2
          · decide
          · have := ih (by omega)
            rw [Nat.pow_succ]
            omega
    rcases eq_or_lt_of_le hw₂ with rfl | hgt
    · norm_num at hM hwM ⊢; omega
    · have : 2 ^ w₂ * 3 ≤ 2 ^ w₂ * w₂ := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_sub_right_distrib, Nat.one_mul]
      omega
  omega

/-- Non-strict form of `one_add_packedWords_lt_two_pow` matching fixed-memory `ExecBounded` frontier
hypotheses. -/
theorem one_add_packedWords_le_two_pow {S w₁ w₂ M : ℕ} (hM : S * w₁ ≤ M) (hwM : M ≤ 2 ^ w₂)
    (hw₂ : 2 ≤ w₂) : 1 + packedWords S w₁ w₂ ≤ 2 ^ w₂ :=
  (one_add_packedWords_lt_two_pow hM hwM hw₂).le

/-! ## Section 2: Flat programs with bounded target memory access -/

/-- One non-halting step of a flat program `p` whose data operation (if any) accesses only addresses
strictly below `L`. -/
@[expose] def NextBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r) (s t : State r) : Prop :=
  Next w p s t ∧ ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data

/-- Exact-step non-halting run of `p` with every memory access strictly below `L`. -/
abbrev RunsBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r) :
    State r → State r → ℕ → Prop :=
  Relation.RelatesInSteps (NextBounded w L p)

/-- Halting run of `p` returning `v` in exactly `n` instructions (including the final `halt`) with
every memory access strictly below `L`. -/
@[expose] def ExecutesBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r)
    (s : State r) (v n : ℕ) : Prop :=
  ∃ t m, RunsBounded w L p s t m ∧ step w p t = .halt v ∧ n = m + 1

/-- Forget the memory-access bound on `RunsBounded`. -/
theorem RunsBounded.toRuns {B : Basis} {r w L n : ℕ} {p : Program B r} {s t : State r}
    (h : RunsBounded w L p s t n) : Runs w p s t n :=
  h.map id fun _ _ hs => hs.1

/-- Forget the memory-access bound on `ExecutesBounded`. -/
theorem ExecutesBounded.toExecutes {B : Basis} {r w L v n : ℕ} {p : Program B r} {s : State r}
    (h : ExecutesBounded w L p s v n) : Executes w p s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.toRuns, hh, hn⟩

/-- Translate a flat program along `Basis.Simulates.exactStandard`. -/
@[expose] def programExactToStandard {r : ℕ} (p : Program .exact r) : Program .standard r :=
  p.map fun
    | .op o => .op (o.mapSimulates .exactStandard)
    | .jump t => .jump t
    | .branch c t => .branch c t
    | .halt i => .halt i
    | .rand d s => .rand d s

/-- Lift `RunsBounded` from `Basis.exact` to `Basis.standard`. -/
theorem RunsBounded.exactToStandard {r w L n : ℕ} {p : Program .exact r} {s t : State r}
    (h : RunsBounded w L p s t n) : RunsBounded w L (programExactToStandard p) s t n := by
  refine h.map id fun a b ⟨hn, hb⟩ => ?_
  unfold Next step at hn
  rcases hget : p[a.pc]? with _ | instr
  · simp [hget] at hn
  · cases instr with
    | op o =>
      have hget' : (programExactToStandard p)[a.pc]? = some (.op (o.mapSimulates .exactStandard)) :=
        by
        simp [programExactToStandard, hget]
      simp only [hget] at hn
      cases he : o.eval w a.data with
      | none => simp [he] at hn
      | some y =>
        simp only [he] at hn
        cases hn
        exact ⟨by simp [Next, step, hget', Op.eval_mapSimulates_of_some .exactStandard he],
          fun o' ho' => by
            cases Option.some.inj (hget'.symm.trans ho')
            exact (Op.boundedAccess_mapSimulates_iff .exactStandard L o a.data).mpr (hb o hget)⟩
    | jump k =>
      have hget' : (programExactToStandard p)[a.pc]? = some (.jump k) := by
        simp [programExactToStandard, hget]
      exact ⟨by simpa [Next, step, hget, hget'] using hn, fun _ ho => by simp [hget'] at ho⟩
    | branch c k =>
      have hget' : (programExactToStandard p)[a.pc]? = some (.branch c k) := by
        simp [programExactToStandard, hget]
      exact ⟨by simpa [Next, step, hget, hget'] using hn, fun _ ho => by simp [hget'] at ho⟩
    | halt i => simp [hget] at hn
    | rand d src => simp [hget] at hn

/-- Lift `ExecutesBounded` from `Basis.exact` to `Basis.standard`. -/
theorem ExecutesBounded.exactToStandard {r w L v n : ℕ} {p : Program .exact r} {s : State r}
    (h : ExecutesBounded w L p s v n) : ExecutesBounded w L (programExactToStandard p) s v n := by
  obtain ⟨t, m, hr, hh, hn⟩ := h
  rcases hget : p[t.pc]? with _ | instr
  · simp [step, hget] at hh
  · cases instr with
    | halt i =>
      exact ⟨t, m, hr.exactToStandard, by simpa [step, programExactToStandard, hget] using hh, hn⟩
    | op o =>
      simp only [step, hget] at hh
      cases he : o.eval w t.data <;> simp [he] at hh
    | jump _ | branch _ _ | rand _ _ => simp [step, hget] at hh

private abbrev boundedFlatMachine (w L : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.FlatMachine (boundedInstructionSet w L B r) where
  Instr := Instr B r
  op
    | .inl op => .op op
    | .inr (dst, src) => .rand dst src
  goto := .jump
  jumpIf := .branch
  Step p s t := NextBounded w L p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc op x y hp h
    cases op with
    | inl op =>
      obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp h
      exact ⟨step_op (s := ⟨pc, x⟩) hp he, fun o' ho' => by
        cases Option.some.inj (hp.symm.trans ho'); exact hb⟩
    | inr regs => cases h
  step_goto hp := ⟨step_jump hp, fun _ ho => by simp [hp] at ho⟩
  step_jumpIf_pos := by
    intro p pc target cond x hp h
    change cond.Holds x at h
    exact ⟨by simpa only [Next, h, ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp,
      fun _ ho => by simp [hp] at ho⟩
  step_jumpIf_neg := by
    intro p pc target cond x hp h
    change ¬cond.Holds x at h
    exact ⟨by simpa only [Next, h, ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp,
      fun _ ho => by simp [hp] at ho⟩

private theorem assemble_boundedFlatMachine {B : Basis} {r : ℕ} (w L : ℕ) (c : Code B r) (pc : ℕ) :
    Cslib.Program.Code.assemble (boundedFlatMachine w L B r) c pc = c.assemble pc := by
  induction c generalizing pc <;>
    simp_all [Code.assemble, Cslib.Program.Code.assemble, boundedFlatMachine, flatMachine]

/-- Every frontier-bounded structured execution assembles into a `RunsBounded` flat run with the
exact same instruction count. -/
theorem ExecBoundedExact.runsBounded {B : Basis} {r w L pc n : ℕ} {c : Code B r}
    {p : Program B r} {x y : Data r} (hp : p.Contains pc (c.assemble pc))
    (h : ExecBoundedExact w L c x y n) :
    RunsBounded w L p ⟨pc, x⟩ ⟨pc + c.size, y⟩ n := by
  obtain ⟨pre, post, rfl, rfl⟩ := hp
  have run := Cslib.Program.Exec.runs (boundedFlatMachine w L B r) h pre post
  rw [assemble_boundedFlatMachine] at run
  exact run.map (r' := NextBounded w L (pre ++ c.assemble pre.length ++ post))
    (fun s : ℕ × Data r => (⟨s.1, s.2⟩ : State r)) fun _ _ hs => hs

/-! ## Section 3: Uniform flat `Program` compiler via static jump-offset table -/

/-- Maximum bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in a flat program. -/
@[expose] def programMaxConstBits {B : Basis} {r : ℕ} : Program B r → ℕ
  | [] => 0
  | .op (.const _ v) :: rest => max (Nat.log 2 v + 1) (programMaxConstBits rest)
  | _ :: rest => programMaxConstBits rest

private theorem maxConstBits_le_programMaxConstBits {B : Basis} {r : ℕ} {p : Program B r}
    {pc : ℕ} {o : Op B r} (h : p[pc]? = some (.op o)) :
    maxConstBits (.op o) ≤ programMaxConstBits p := by
  induction p generalizing pc with
  | nil => simp at h
  | cons hd tl ih =>
    cases pc with
    | zero =>
      cases Option.some.inj h
      cases o <;> simp [maxConstBits, programMaxConstBits]
    | succ k =>
      have htl := ih h
      cases hd with
      | op o' => cases o' <;> simp only [programMaxConstBits] <;> omega
      | _ => exact htl

/-- Canonical output register holding `min v (2 ^ w₂ - 1)` when `compileProgram` halts. -/
abbrev flatOutReg (r C : ℕ) : Fin (multiRegs r (3 * C)) :=
  multiScratch r (3 * C) ⟨5, by dsimp [multiScratchCount]; omega⟩

/-- Canonical `3 * C`-limb output bank holding the full logical output `v` when `compileProgram`
halts. -/
abbrev flatOutLimbs (r C : ℕ) : List (Fin (multiRegs r (3 * C))) :=
  List.ofFn fun k : Fin (3 * C) =>
    multiScratch r (3 * C) ⟨9 + k.val, by dsimp [multiScratchCount]; omega⟩

private def flatScratchEmbed (r d m : ℕ) (hm : m ≤ 7 * d + 14) (k : Fin m) :
    Fin (multiRegs r d) :=
  multiScratch r d ⟨k.val, by dsimp [multiScratchCount]; omega⟩

private theorem flatScratchEmbed_injective (r d m : ℕ) (hm : m ≤ 7 * d + 14) :
    Function.Injective (flatScratchEmbed r d m hm) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [flatScratchEmbed, multiScratch] at this; omega)

private theorem contains_prepend {B : Basis} {r base : ℕ} {p q : Program B r} (pre : Program B r)
    (h : p.Contains base q) : (pre ++ p).Contains (pre.length + base) q := by
  obtain ⟨l, post, rfl, rfl⟩ := h
  exact ⟨pre ++ l, post, by simp [List.append_assoc], by simp⟩

/-- Copy logical register `src`'s `d` limbs into scratch slots `off .. off + d - 1`. -/
def copyLimbsTo (r d : ℕ) (src : Fin r) (off : ℕ) (h : off + d ≤ 7 * d + 14) :
    Code .exact (multiRegs r d) :=
  copyBank (multiLimb r d src)
    (fun k : Fin d => multiScratch r d ⟨off + k.val, by dsimp [multiScratchCount]; omega⟩)
    (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩)

private def copyLimbsFrom (r d : ℕ) (off : ℕ) (h : off + d ≤ 7 * d + 14) (dst : Fin r) :
    Code .exact (multiRegs r d) :=
  copyBank
    (fun k : Fin d => multiScratch r d ⟨off + k.val, by dsimp [multiScratchCount]; omega⟩)
    (multiLimb r d dst)
    (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩)

private theorem copyLimbsTo_exec {r d w L off : ℕ} (h : off + d ≤ 7 * d + 14) (i : Fin r)
    (x : Data (multiRegs r d)) :
    ∃ y, ExecBounded w L (copyLimbsTo r d i off h) x y (d + 1) ∧ y.mem = x.mem ∧
      (∀ k : Fin d, y.regs (multiScratch r d ⟨off + k.val, by dsimp [multiScratchCount]; omega⟩) =
        x.regs (multiLimb r d i k)) ∧
      ∀ j : Fin (multiRegs r d), j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val →
        y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, ho, hf⟩ := copyBank_execBounded (multiLimb r d i)
    (fun k : Fin d => multiScratch r d ⟨off + k.val, by dsimp [multiScratchCount]; omega⟩)
    (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩)
    (fun _ _ he => Fin.ext (by
      have := congrArg Fin.val he; dsimp only at this; omega))
    (fun k l he => by
      have : (i.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d i.isLt
      rw [Nat.add_one_mul] at this
      have hv : i.val * d + k.val = r * d + 4 + (off + l.val) := congrArg Fin.val he
      omega) w L x
  exact ⟨y, hy, hm, ho, fun j hj => hf j fun k hk => by
    have hv : r * d + 4 + (off + k.val) = j.val := congrArg Fin.val hk
    omega⟩

/-- Compiled target instruction count of one source flat instruction. -/
@[expose] def flatBlockLen (isExact : Bool) (C : ℕ) {r : ℕ} : Instr (wordBasis isExact) r → ℕ
  | .op o => (compileOpMulti isExact C o).size
  | .jump _ => 1
  | .branch c _ => (compileCondMulti r (3 * C) c).size + 1
  | .halt out => (copyLimbsTo r (3 * C) out 9 (by omega)).size + 1
  | .rand _ _ => 1

/-- Target instruction index where compiled source block `k` starts in `compileProgram`. -/
@[expose] def flatOffset (isExact : Bool) (C : ℕ) {r : ℕ} (p : Program (wordBasis isExact) r)
    (k : ℕ) : ℕ :=
  ((p.take k).map (flatBlockLen isExact C)).sum

private def flatBlock (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ) (haltPc pos : ℕ) :
    Instr (wordBasis isExact) r → Program .exact (multiRegs r (3 * C))
  | .op o => (compileOpMulti isExact C o).assemble pos
  | .jump t => [.jump (off t)]
  | .branch c t =>
    (compileCondMulti r (3 * C) c).assemble pos ++
      [.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C))) (off t)]
  | .halt out => (copyLimbsTo r (3 * C) out 9 (by omega)).assemble pos ++ [.jump haltPc]
  | .rand _ _ => [.rand ⟨0, by dsimp [multiRegs, multiScratchCount]; omega⟩
      ⟨0, by dsimp [multiRegs, multiScratchCount]; omega⟩]

private theorem flatBlock_length (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos : ℕ) (instr : Instr (wordBasis isExact) r) :
    (flatBlock isExact C off haltPc pos instr).length = flatBlockLen isExact C instr := by
  cases instr <;> simp [flatBlock, flatBlockLen]

private def assembleFlatBlocks (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ) (haltPc : ℕ) :
    ℕ → Program (wordBasis isExact) r → Program .exact (multiRegs r (3 * C))
  | _, [] => []
  | pos, i :: rest =>
    flatBlock isExact C off haltPc pos i ++
      assembleFlatBlocks isExact C off haltPc (pos + flatBlockLen isExact C i) rest

private theorem assembleFlatBlocks_length (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos : ℕ) (q : Program (wordBasis isExact) r) :
    (assembleFlatBlocks isExact C off haltPc pos q).length =
      (q.map (flatBlockLen isExact C)).sum := by
  induction q generalizing pos with
  | nil => rfl
  | cons i rest ih => simp [assembleFlatBlocks, flatBlock_length, ih]

private theorem assembleFlatBlocks_contains (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos k : ℕ) {q : Program (wordBasis isExact) r} {instr : Instr (wordBasis isExact) r}
    (hk : q[k]? = some instr) :
    (assembleFlatBlocks isExact C off haltPc pos q).Contains
      ((q.take k).map (flatBlockLen isExact C)).sum
      (flatBlock isExact C off haltPc (pos + ((q.take k).map (flatBlockLen isExact C)).sum)
        instr) := by
  induction q generalizing pos k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      cases Option.some.inj hk
      simpa [assembleFlatBlocks] using (Program.Contains.self _).append_left
    | succ k =>
      have hsub := ih (pos + flatBlockLen isExact C i) k (by simpa using hk)
      have hlen := flatBlock_length isExact C off haltPc pos i
      simpa [assembleFlatBlocks, hlen, Nat.add_assoc] using
        contains_prepend (flatBlock isExact C off haltPc pos i) hsub

private def flatHaltEpilogue (r d : ℕ) : Code .exact (multiRegs r d) :=
  (assembleLimbsCode d).rename (flatScratchEmbed r d (d + 9) (by omega))

/-- Compile a flat Word-RAM program over `wordBasis isExact` into a flat `Basis.exact` program
over `multiRegs r (3 * C)` via a static jump-offset table so per-step dilation is independent of
`p.length`. Runs uniformly for every `2 ≤ w₂` and `w₁ ≤ C * w₂` (reading `w₂` via
`Op.exactWidth`). -/
def compileProgram (isExact : Bool) (C : ℕ) {r : ℕ} (p : Program (wordBasis isExact) r) :
    Program .exact (multiRegs r (3 * C)) :=
  let haltPc := flatOffset isExact C p p.length
  assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p ++
    (flatHaltEpilogue r (3 * C)).assemble haltPc ++ [.halt (flatOutReg r C)]

private theorem flatOffset_succ (isExact : Bool) (C : ℕ) {r : ℕ}
    {p : Program (wordBasis isExact) r} {k : ℕ} {instr : Instr (wordBasis isExact) r}
    (hk : p[k]? = some instr) :
    flatOffset isExact C p (k + 1) = flatOffset isExact C p k + flatBlockLen isExact C instr := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  simp [flatOffset, List.take_succ_eq_append_getElem hlt, hget]

/-- Frontier-bounded simulation of `compileProgram`: every halting source run accessing addresses
`< S` in `n` instructions compiles to a halting target run accessing addresses
`< base + packedWords S w₁ w₂` in at most `multiStepFactor C (programMaxConstBits p) * n + 30 * C +
  18`
instructions (independent of `p.length`, `S`, `w₁`, and `w₂`). The halting state stores the full
logical output `v` across `flatOutLimbs r C` and emits scalar `min v (2 ^ w₂ - 1)`. -/
theorem compileProgram_executesBounded {isExact : Bool} {C r base S w₁ w₂ v n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {p : Program (wordBasis isExact) r} {s₀ : State r} {tgt₀ : Data (multiRegs r (3 * C))}
    (hrel₀ : MultiRel r (3 * C) base S w₁ w₂ s₀.data tgt₀)
    (h : ExecutesBounded w₁ S p s₀ v n) :
    let d := 3 * C
    let L := base + packedWords S w₁ w₂
    let cp := compileProgram isExact C p
    ∃ tFin m, m + 1 ≤ multiStepFactor C (programMaxConstBits p) * n + 10 * d + 18 ∧
      RunsBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ tFin m ∧
      step w₂ cp tFin = .halt (min v (2 ^ w₂ - 1)) ∧
      ExecutesBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ (min v (2 ^ w₂ - 1)) (m + 1) ∧
      Bounded (radix w₂) tFin.data (flatOutLimbs r C) ∧
      value (radix w₂) tFin.data (flatOutLimbs r C) = v ∧
      ∀ addr < base, tFin.data.mem addr = tgt₀.mem addr := by
  let d := 3 * C
  let L := base + packedWords S w₁ w₂
  let K := multiStepFactor C (programMaxConstBits p)
  let haltPc := flatOffset isExact C p p.length
  let cp := compileProgram isExact C p
  have hKc : 6 * d + 6 ≤ K := by
    dsimp only [K, multiStepFactor, divModSteps, d]; rw [Nat.add_mul, Nat.mul_add]; omega
  have hK1 : 1 ≤ K := by omega
  have hblk : ∀ {k instr}, p[k]? = some instr →
      cp.Contains (flatOffset isExact C p k)
        (flatBlock isExact C (flatOffset isExact C p) haltPc (flatOffset isExact C p k) instr) := by
    intro k instr hk
    have hc := assembleFlatBlocks_contains isExact C (flatOffset isExact C p) haltPc 0 k hk
    obtain ⟨l, post, hcat, hlen⟩ := hc
    exact ⟨l, post ++ (flatHaltEpilogue r d).assemble haltPc ++ [.halt (flatOutReg r C)],
      by change assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p ++
          (flatHaltEpilogue r d).assemble haltPc ++ [.halt (flatOutReg r C)] = _
         rw [hcat]; simp only [List.append_assoc, flatOffset, Nat.zero_add], hlen⟩
  have hstep : ∀ {a b : State r} {ta : Data (multiRegs r d)},
      MultiRel r d base S w₁ w₂ a.data ta → NextBounded w₁ S p a b →
      ∃ tb m, m ≤ K ∧ RunsBounded w₂ L cp ⟨flatOffset isExact C p a.pc, ta⟩
        ⟨flatOffset isExact C p b.pc, tb⟩ m ∧
        MultiRel r d base S w₁ w₂ b.data tb ∧ ∀ addr < base, tb.mem addr = ta.mem addr := by
    intro a b ta hra ⟨hn, hb⟩
    unfold Next step at hn
    rcases hk : p[a.pc]? with _ | instr
    · simp [hk] at hn
    · have hc := hblk hk
      simp only [hk] at hn
      cases instr with
      | op o =>
        cases he : o.eval w₁ a.data with
        | none => simp [he] at hn
        | some yd =>
          simp only [he] at hn
          cases hn
          obtain ⟨tb, ⟨m, hm, hex⟩, hrb, hmem⟩ := compileOpMulti_execBounded hw₂ hC hfit
            (maxConstBits_le_programMaxConstBits hk) hra (hb o hk) he
          exact ⟨tb, m, hm,
            (by simpa [flatOffset_succ isExact C hk, flatBlockLen] using
              ExecBoundedExact.runsBounded (by simpa [flatBlock] using hc) hex), hrb, hmem⟩
      | jump t =>
        cases hn
        have hj : cp[flatOffset isExact C p a.pc]? = some (.jump (flatOffset isExact C p t)) :=
          hc.head
        exact ⟨ta, 1, hK1, Relation.RelatesInSteps.single ⟨step_jump hj,
          fun _ ho => by simp [hj] at ho⟩, hra, fun _ _ => rfl⟩
      | branch cond t =>
        cases hn
        obtain ⟨tu, ⟨m, hm, hex⟩, hru, hmu, h1, hiff⟩ :=
          compileCondMulti_execBounded (L := L) hw₂ cond hra
        have hr1 := ExecBoundedExact.runsBounded hc.append_left hex
        have hbr : cp[flatOffset isExact C p a.pc + (compileCondMulti r d cond).size]? =
            some (.branch (.eq (multiCondReg r d) (multiOneReg r d)) (flatOffset isExact C p t)) :=
              by
          simpa [Code.length_assemble] using hc.append_right.head
        by_cases hcond : cond.Holds a.data
        · have hs : NextBounded w₂ L cp ⟨_, tu⟩ ⟨flatOffset isExact C p t, tu⟩ :=
            ⟨by simpa [Next, Cond.Holds, h1, hiff.mpr hcond] using
              step_branch (w := w₂) (s := ⟨_, tu⟩) hbr, fun _ ho => by simp [hbr] at ho⟩
          exact ⟨tu, m + 1, by omega, by simpa [hcond] using hr1.trans (.single hs), hru,
            fun addr _ => congrFun hmu addr⟩
        · have hnext : Next w₂ cp ⟨flatOffset isExact C p a.pc + (compileCondMulti r d cond).size,
            tu⟩
              ⟨flatOffset isExact C p (a.pc + 1), tu⟩ := by
            have hsb := step_branch (w := w₂)
              (s := ⟨flatOffset isExact C p a.pc + (compileCondMulti r d cond).size, tu⟩) hbr
            have hnc : ¬Cond.Holds (.eq (multiCondReg r d) (multiOneReg r d)) tu := by
              simp [Cond.Holds, h1, mt hiff.mp hcond]
            rw [ite_eq_right hnc] at hsb
            simpa [Next, flatOffset_succ isExact C hk, flatBlockLen, Nat.add_assoc] using hsb
          exact ⟨tu, m + 1, by omega,
            (by simpa [hcond] using hr1.trans (Relation.RelatesInSteps.single
              (⟨hnext, fun _ ho => by simp [hbr] at ho⟩ : NextBounded w₂ L cp _ _))),
            hru, fun addr _ => congrFun hmu addr⟩
      | halt _ | rand _ _ => simp at hn
  obtain ⟨sFin, steps, hruns, hhalt, rfl⟩ := h
  have hgo : ∀ {k : ℕ} {a b : State r} {ta : Data (multiRegs r d)},
      RunsBounded w₁ S p a b k → MultiRel r d base S w₁ w₂ a.data ta →
      ∃ tb m, m ≤ K * k ∧ RunsBounded w₂ L cp ⟨flatOffset isExact C p a.pc, ta⟩
        ⟨flatOffset isExact C p b.pc, tb⟩ m ∧
        MultiRel r d base S w₁ w₂ b.data tb ∧ ∀ addr < base, tb.mem addr = ta.mem addr := by
    intro k a b ta hr hra
    induction k generalizing a b ta with
    | zero =>
      cases hr
      exact ⟨ta, 0, by omega, Relation.RelatesInSteps.refl _, hra, fun _ _ => rfl⟩
    | succ k ih =>
      cases hr with
      | @tail _ _ _ hpre hlast =>
        obtain ⟨tm, m₁, hm₁, hr₁, hrm, hmem₁⟩ := ih hpre hra
        obtain ⟨tb, m₂, hm₂, hr₂, hrb, hmem₂⟩ := hstep hrm hlast
        exact ⟨tb, m₁ + m₂, by rw [Nat.mul_add, Nat.mul_one]; omega, hr₁.trans hr₂, hrb,
          fun addr ha => (hmem₂ addr ha).trans (hmem₁ addr ha)⟩
  obtain ⟨tMid, m₀, hm₀, hr₀, hrMid, hmem₀⟩ := hgo hruns hrel₀
  rcases hkh : p[sFin.pc]? with _ | instr
  · simp [step, hkh] at hhalt
  · cases instr with
    | op o =>
      simp only [step, hkh] at hhalt
      cases he : o.eval w₁ sFin.data <;> simp [he] at hhalt
    | jump _ | branch _ _ | rand _ _ => simp [step, hkh] at hhalt
    | halt out =>
      have hv_eq : sFin.data.regs out = v := by simpa [step, hkh] using hhalt
      have hcb := hblk hkh
      obtain ⟨t1, ⟨m₁, hm₁, hex₁⟩, hm₁mem, ht1out, _⟩ := copyLimbsTo_exec (w := w₂) (L := L)
        (by omega : 9 + d ≤ _) out tMid
      have hr₁ := ExecBoundedExact.runsBounded hcb.append_left hex₁
      have hjp : cp[flatOffset isExact C p sFin.pc + (copyLimbsTo r d out 9 (by omega)).size]? =
          some (.jump haltPc) := by simpa [Code.length_assemble] using hcb.append_right.head
      have hr₂ : NextBounded w₂ L cp ⟨_, t1⟩ ⟨haltPc, t1⟩ :=
        ⟨step_jump hjp, fun _ ho => by simp [hjp] at ho⟩
      let hmA : d + 9 ≤ 7 * d + 14 := by omega
      let emb := flatScratchEmbed r d (d + 9) hmA
      have hmap : (assembleIn d).map (t1.comap emb).regs = (multiLimbList r d out).map tMid.regs :=
        by
        apply List.ext_getElem
        · simp [assembleIn, multiLimbList, registers]
        · intro k hk _
          have hk' : k < d := by simpa [assembleIn, registers] using hk
          simpa [assembleIn, multiLimbList, registers, emb, flatScratchEmbed] using ht1out ⟨k, hk'⟩
      obtain ⟨z, hz, _, _, hzout, hzmem, hzpres⟩ := assembleLimbsCode_exec hw₂ (t1.comap emb)
        (bounded_of_map_eq hmap (hrMid.limbs_bounded out))
      obtain ⟨m₃, hm₃, hex₃⟩ := (ExecBounded.of_execWithin_regOnly (L := L)
        (assembleLimbsCode_isRegOnlyCode d) hz).rename (flatScratchEmbed_injective r d _ hmA)
      have hbodyLen : (assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p).length =
          haltPc := by simp [assembleFlatBlocks_length, haltPc, flatOffset]
      have hepi : cp.Contains haltPc ((flatHaltEpilogue r d).assemble haltPc) := by
        simpa [cp, compileProgram, hbodyLen, List.append_assoc] using
          contains_prepend (assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p)
            (Program.Contains.self _).append_left
      have hr₃ := ExecBoundedExact.runsBounded hepi hex₃
      have hhalt_get : cp[haltPc + (flatHaltEpilogue r d).size]? = some (.halt (flatOutReg r C)) :=
        by
        have hlen : (assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p ++
            (flatHaltEpilogue r d).assemble haltPc).length = haltPc + (flatHaltEpilogue r d).size :=
              by
          simp [hbodyLen, Code.length_assemble]
        rw [← hlen]; simp only [cp, compileProgram]
        exact List.getElem?_append_right le_rfl |>.trans (by simp)
      let tFin : State (multiRegs r d) := ⟨haltPc + (flatHaltEpilogue r d).size, z.extend emb t1⟩
      have hval_in : value (radix w₂) (t1.comap emb) (assembleIn d) = v :=
        ((value_of_map_eq hmap).trans (hrMid.reg_eq out)).trans hv_eq
      have hreg_out : tFin.data.regs (flatOutReg r C) = min v (2 ^ w₂ - 1) := by
        change Function.extend emb z.regs t1.regs (emb (assembleOut d)) = min v (2 ^ w₂ - 1)
        rw [(flatScratchEmbed_injective r d _ hmA).extend_apply, hzout, hval_in]
      have hmap_fin : (flatOutLimbs r C).map tFin.data.regs =
        (multiLimbList r d out).map tMid.regs := by
        rw [← hmap]; apply List.ext_getElem
        · simp only [List.length_map, flatOutLimbs, assembleIn, registers, List.length_ofFn,
            d]
        · intro k hk _
          have hk' : k < d := by simpa [flatOutLimbs] using hk
          simp only [flatOutLimbs, assembleIn, registers, List.getElem_map, List.getElem_ofFn,
            Data.comap_regs, tFin, Data.extend]
          have := (flatScratchEmbed_injective r d _ hmA).extend_apply z.regs t1.regs ⟨9 + k,
            by omega⟩
          exact this.trans (hzpres _ (List.mem_ofFn.mpr ⟨⟨k, hk'⟩, rfl⟩))
      have hrun : RunsBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ tFin
          (m₀ + (m₁ + (1 + m₃))) :=
        hr₀.trans (hr₁.trans ((Relation.RelatesInSteps.single hr₂).trans hr₃))
      have hstep_halt : step w₂ cp tFin = .halt (min v (2 ^ w₂ - 1)) := by
        simp only [step, tFin, hhalt_get]; rw [hreg_out]
      exact ⟨tFin, m₀ + (m₁ + (1 + m₃)),
        by dsimp only [K, d] at hm₀ ⊢; rw [Nat.mul_add, Nat.mul_one]; omega,
        hrun, hstep_halt, ⟨tFin, _, hrun, hstep_halt, rfl⟩,
        bounded_of_map_eq hmap_fin (hrMid.limbs_bounded out),
        ((value_of_map_eq hmap_fin).trans (hrMid.reg_eq out)).trans hv_eq,
        fun addr ha => (congrFun (hzmem.trans hm₁mem) addr).trans (hmem₀ addr ha)⟩

/-- Single-word scalar output corollary of `compileProgram_executesBounded`: whenever the source
halting value satisfies `v < 2 ^ w₂`, `compileProgram` halts with `v` verbatim while accessing only
addresses `< base + packedWords S w₁ w₂`. -/
theorem compileProgram_executesBounded_of_lt {isExact : Bool} {C r base S w₁ w₂ v n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hv : v < 2 ^ w₂) {p : Program (wordBasis isExact) r} {s₀ : State r}
    {tgt₀ : Data (multiRegs r (3 * C))} (hrel₀ : MultiRel r (3 * C) base S w₁ w₂ s₀.data tgt₀)
    (h : ExecutesBounded w₁ S p s₀ v n) :
    ∃ m ≤ multiStepFactor C (programMaxConstBits p) * n + 30 * C + 18,
      ExecutesBounded w₂ (base + packedWords S w₁ w₂) (compileProgram isExact C p)
        ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ v m := by
  obtain ⟨_, m, hm, _, _, hex, _⟩ := compileProgram_executesBounded hw₂ hC hfit hrel₀ h
  exact ⟨m + 1, by
    change m + 1 ≤ multiStepFactor C (programMaxConstBits p) * n + 10 * (3 * C) + 18 at hm
    omega,
    by rwa [Nat.min_eq_left (by omega)] at hex⟩

/-! ## Section 4: Resizable `RCode` compiler -/

/-- Predicate asserting that a structured resizable program has no `RCode.rand` instructions. -/
@[expose] def IsRandFreeR {B : Basis} {r : ℕ} : RCode B r → Prop
  | .skip | .op _ | .grow _ | .shrink => True
  | .rand _ _ => False
  | .seq c₁ c₂ | .branch _ c₁ c₂ => IsRandFreeR c₁ ∧ IsRandFreeR c₂
  | .loop _ body | .loopUntil _ body => IsRandFreeR body

/-- Structural decision procedure for `IsRandFreeR`. -/
@[expose] def decIsRandFreeR {B : Basis} {r : ℕ} : (c : RCode B r) → Decidable (IsRandFreeR c)
  | .skip | .op _ | .grow _ | .shrink => isTrue trivial
  | .rand _ _ => isFalse id
  | .seq c₁ c₂ | .branch _ c₁ c₂ =>
    letI := decIsRandFreeR c₁
    letI := decIsRandFreeR c₂
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => decIsRandFreeR body

instance {B : Basis} {r : ℕ} (c : RCode B r) : Decidable (IsRandFreeR c) := decIsRandFreeR c

/-- Maximum bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in an `RCode`. -/
@[expose] def rMaxConstBits {B : Basis} {r : ℕ} : RCode B r → ℕ
  | .op (.const _ v) => Nat.log 2 v + 1
  | .seq c₁ c₂ | .branch _ c₁ c₂ => max (rMaxConstBits c₁) (rMaxConstBits c₂)
  | .loop _ body | .loopUntil _ body => rMaxConstBits body
  | .skip | .op _ | .grow _ | .shrink | .rand _ _ => 0

private theorem evalResizable_to_op {B : Basis} {r w : ℕ} {o : Op B r} {x y : RData r}
    (he : evalResizable w o x = some y) :
    o.BoundedAccess x.frontier x.toData ∧ o.eval w x.toData = some y.toData ∧
      y.frontier = x.frontier := by
  cases o with
  | const d v =>
    simp only [evalResizable, RData.put, Op.eval, Data.put, Op.BoundedAccess] at he ⊢
    split_ifs at he with h; cases he; exact ⟨trivial, by simp [h], rfl⟩
  | copy d s =>
    simp only [evalResizable, Op.eval, Op.BoundedAccess] at he ⊢
    cases he; exact ⟨trivial, rfl, rfl⟩
  | alu f d args =>
    simp only [evalResizable, RData.put, Op.eval, Data.put, Op.BoundedAccess] at he ⊢
    cases hf : B.interp w f (x.regs ∘ args) with
    | none => simp [hf] at he
    | some v =>
      rw [hf] at he
      obtain ⟨_, he1, he2⟩ := Option.bind_eq_some_iff.mp he
      cases Option.some.inj he1
      split_ifs at he2 with h
      · cases Option.some.inj he2
        exact ⟨trivial, by simp [hf, h, Data.ext_iff, RData.set], rfl⟩
  | load d a =>
    simp only [evalResizable, Op.eval, Op.BoundedAccess] at he ⊢
    split_ifs at he with h; cases he; exact ⟨h, rfl, rfl⟩
  | store a s =>
    simp only [evalResizable, Op.eval, Op.BoundedAccess] at he ⊢
    split_ifs at he with h; cases he; exact ⟨h, rfl, rfl⟩

private theorem rdemonic_frontier_le {B : Basis} {r w L_peak T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) : x.frontier ≤ L_peak := by
  induction h with
  | skip hf _ | op hf _ _ | shrink hf _ _ | rand hf _ _ | loop_exit hf _ _ | loopUntil_exit hf _ _
    =>
    exact hf
  | grow hf _ _ => omega
  | seq _ _ ih _ | branch_pos _ _ ih | branch_neg _ _ ih | loop_iter _ _ _ ih _
  | loopUntil_iter _ _ _ ih _ | mono _ _ _ ih => exact ih

private theorem rdemonic_loop_pos {B : Basis} {r w L_peak T : ℕ} {t : Cond r} {body : RCode B r}
    {x : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak (.loop t body) x T P) :
    0 < T := by
  generalize hc : RCode.loop t body = c at h
  induction h with
  | loop_exit _ _ _ | loop_iter _ _ _ _ _ => omega
  | mono _ hle _ ih => exact lt_of_lt_of_le (ih hc) hle
  | _ => cases hc

private theorem rdemonic_loopUntil_pos {B : Basis} {r w L_peak T : ℕ} {t : Cond r}
    {body : RCode B r} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec w L_peak (.loopUntil t body) x T P) : 0 < T := by
  generalize hc : RCode.loopUntil t body = c at h
  induction h with
  | loopUntil_exit _ _ _ | loopUntil_iter _ _ _ _ _ => omega
  | mono _ hle _ ih => exact lt_of_lt_of_le (ih hc) hle
  | _ => cases hc

private theorem rdemonic_post_frontier_le {B : Basis} {r w L_peak T : ℕ} {c : RCode B r}
    {x : RData r} {P : RData r → Prop} (h : RDemonicExec w L_peak c x T P) :
    RDemonicExec w L_peak c x T fun y => P y ∧ y.frontier ≤ L_peak := by
  induction h with
  | skip hf hp => exact .skip hf ⟨hp, hf⟩
  | op hf he hp => exact .op hf he ⟨hp, (evalResizable_to_op he).2.2.le.trans hf⟩
  | grow hf hfit hp => exact .grow hf hfit fun m hm => ⟨hp m hm, hf⟩
  | shrink hf hk hp => exact .shrink hf hk ⟨hp, by dsimp; omega⟩
  | rand hf hfit hp => exact .rand hf hfit fun v hv => ⟨hp v hv, hf⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ fun y ⟨hq, _⟩ => ih₂ y hq
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hf hc hp => exact .loop_exit hf hc ⟨hp, hf⟩
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb fun y ⟨hq, _⟩ => ihl y hq
  | loopUntil_exit hf hc hp => exact .loopUntil_exit hf hc ⟨hp, hf⟩
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb fun y ⟨hq, _⟩ => ihl y hq
  | mono _ hT hPQ ih => exact ih.mono hT fun y ⟨hq, hf⟩ => ⟨hPQ y hq, hf⟩

private theorem rdemonic_mono_peak {B : Basis} {r w L₁ L₂ T : ℕ} {c : RCode B r} {x : RData r}
    {P : RData r → Prop} (hL : L₁ ≤ L₂) (h : RDemonicExec w L₁ c x T P) :
    RDemonicExec w L₂ c x T P := by
  induction h with
  | skip hf hp => exact .skip (le_trans hf hL) hp
  | op hf he hp => exact .op (le_trans hf hL) he hp
  | grow hf hfit hp => exact .grow (le_trans hf hL) hfit hp
  | shrink hf hk hp => exact .shrink (le_trans hf hL) hk hp
  | rand hf hfit hp => exact .rand (le_trans hf hL) hfit hp
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hf hc hp => exact .loop_exit (le_trans hf hL) hc hp
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl
  | loopUntil_exit hf hc hp => exact .loopUntil_exit (le_trans hf hL) hc hp
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb ihl
  | mono _ hT hPQ ih => exact .mono ih hT hPQ

private theorem demonicGrow_update {w S newVal : ℕ} {mem : ℕ → ℕ} (hz : ∀ a, S ≤ a → mem a = 0)
    (hv : newVal < 2 ^ w) : DemonicGrow w S 1 mem (Function.update mem S newVal) := by
  refine ⟨fun a ha => Function.update_of_ne (by omega) _ _, fun a ha1 ha2 => ?_, fun a ha => ?_⟩
  · have : a = S := by omega
    subst this; simpa [Fits] using hv
  · exact (Function.update_of_ne (by omega) _ _).trans (hz a (by omega))

private theorem packedMem_congr_src {base S w₁ w₂ : ℕ} {src₁ src₂ mem : ℕ → ℕ}
    (h : PackedMem base S w₁ w₂ src₁ mem) (heq : ∀ i < S, src₁ i = src₂ i) :
    PackedMem base S w₁ w₂ src₂ mem :=
  ⟨fun i hi => (h.read_eq i hi).trans (heq i hi), h.mem_lt, h.trailing⟩

private theorem rdata_bounded_of_data {r w : ℕ} {x : RData r} (hd : x.toData.Bounded w)
    (hf : Fits w x.frontier) (hz : ∀ a, x.frontier ≤ a → x.mem a = 0) : x.Bounded w :=
  ⟨hd, hf, hz⟩

private theorem rdemonic_copy_eq {B : Basis} {r w L_peak : ℕ} {d s : Fin r} {x : RData r} {v : ℕ}
    (hL : x.frontier ≤ L_peak) (hv : x.regs s = v) :
    RDemonicExec (B := B) w L_peak (.op (.copy d s)) x 1 (· = x.set d v) := by
  subst hv; exact RDemonicExec.copy hL

/-- Register count of the resizable single-register compiler: `singleRegs r` plus the logical
frontier slot and two scratch lanes reserved for `growWordCode` / `shrinkWordCode`. -/
abbrev rSingleRegs (r : ℕ) : ℕ := singleRegs r + 3

/-- Logical word-frontier register `S` in `rSingleRegs r`. -/
abbrev rSingleSizeReg (r : ℕ) : Fin (rSingleRegs r) :=
  ⟨singleRegs r, by dsimp [rSingleRegs]; omega⟩

private abbrev rSingleResizeMap (r : ℕ) (k : Fin 12) : Fin (rSingleRegs r) :=
  if hk : k.val < 10 then Fin.castAdd 3 (singleScratch r ⟨k.val, hk⟩)
  else if k.val = 10 then ⟨singleRegs r + 1, by dsimp [rSingleRegs]; omega⟩
  else ⟨singleRegs r + 2, by dsimp [rSingleRegs]; omega⟩

private theorem rSingleResizeMap_injective (r : ℕ) : Function.Injective (rSingleResizeMap r) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold rSingleResizeMap at hv
  split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch, singleRegs] at hv <;>
    exact Fin.ext (by omega)

/-- Per-step constant dilation factor of the resizable single-register compiler. -/
abbrev rSingleStepFactor : ℕ := 67

/-- Simulation invariant for the resizable single-register compiler (`w₁ ≤ w₂`), locking the target
hardware frontier to the exact tight ceiling `base + packedWords src.frontier w₁ w₂`. -/
structure RSingleRel (r base w₁ w₂ : ℕ) (src : RData r) (tgt : RData (rSingleRegs r)) : Prop where
  /-- Source resizable state is well-bounded at width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target resizable state is well-bounded at width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Core single-register data relation holds on the active prefix `[0, src.frontier)`. -/
  data_rel : SingleRel r base src.frontier w₁ w₂ src.toData (tgt.toData.comap (Fin.castAdd 3))
  /-- Target hardware frontier equals `base + packedWords src.frontier w₁ w₂`. -/
  frontier_eq : tgt.frontier = base + packedWords src.frontier w₁ w₂
  /-- Dedicated size register stores `src.frontier`. -/
  size_eq : tgt.regs (rSingleSizeReg r) = src.frontier

private def rSingleSetupResize (r : ℕ) : RCode .exact (rSingleRegs r) :=
  .seq (.op (.copy (rSingleResizeMap r 0) (Fin.castAdd 3 (singleBaseReg r)))) <|
  .seq (.op (.copy (rSingleResizeMap r 9) (Fin.castAdd 3 (singleWidthReg r)))) <|
  .op (.copy (rSingleResizeMap r 10) (rSingleSizeReg r))

/-- Compile a structured resizable program onto the growing single-register layout (`w₁ ≤ w₂`),
delegating `RCode.rand` to `compileRand`. -/
def compileRCodeSingleWithRand (isExact : Bool) {r : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rSingleRegs r)) :
    RCode (wordBasis isExact) r → RCode .exact (rSingleRegs r)
  | .skip => .skip
  | .op o => (RCode.ofCode (compileOpSingle isExact o)).rename (Fin.castAdd 3)
  | .grow dst =>
    .seq (rSingleSetupResize r) <|
    .seq (growWordCode.rename (rSingleResizeMap r)) <|
    .seq (.op (.copy (Fin.castAdd 3 (singleReg r dst)) (rSingleSizeReg r))) <|
    .seq (.op (.const (rSingleResizeMap r 0) 1)) <|
    .op (.exactBin .add (rSingleSizeReg r) (rSingleSizeReg r) (rSingleResizeMap r 0))
  | .shrink =>
    .seq (rSingleSetupResize r) <|
    .seq (shrinkWordCode.rename (rSingleResizeMap r)) <|
    .seq (.op (.const (rSingleResizeMap r 0) 1)) <|
    .op (.exactBin .sub (rSingleSizeReg r) (rSingleSizeReg r) (rSingleResizeMap r 0))
  | .rand d s => compileRand d s
  | .seq c₁ c₂ =>
    .seq (compileRCodeSingleWithRand isExact compileRand c₁)
      (compileRCodeSingleWithRand isExact compileRand c₂)
  | .branch t p q =>
    .branch (t.rename (Fin.castAdd 3 ∘ singleReg r))
      (compileRCodeSingleWithRand isExact compileRand p)
      (compileRCodeSingleWithRand isExact compileRand q)
  | .loop t body =>
    .loop (t.rename (Fin.castAdd 3 ∘ singleReg r))
      (compileRCodeSingleWithRand isExact compileRand body)
  | .loopUntil t body =>
    .loopUntil (t.rename (Fin.castAdd 3 ∘ singleReg r))
      (compileRCodeSingleWithRand isExact compileRand body)

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.skip`. -/
@[simp] theorem compileRCodeSingleWithRand_skip (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) :
    compileRCodeSingleWithRand isExact f .skip = .skip := by
  unfold compileRCodeSingleWithRand; rfl

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.rand`. -/
@[simp] theorem compileRCodeSingleWithRand_rand (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) (d s : Fin r) :
    compileRCodeSingleWithRand isExact f (.rand d s) = f d s := by
  unfold compileRCodeSingleWithRand; rfl

/-- Compile a structured resizable program onto the growing single-register layout (`w₁ ≤ w₂`),
forwarding `RCode.rand` directly to a single native hardware draw. -/
def compileRCodeSingle (isExact : Bool) {r : ℕ} :
    RCode (wordBasis isExact) r → RCode .exact (rSingleRegs r) :=
  compileRCodeSingleWithRand isExact fun d s =>
    .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s))

private theorem rSingleCond_holds {r base w₁ w₂ : ℕ} {src : RData r}
    {tgt : RData (rSingleRegs r)} (hrel : RSingleRel r base w₁ w₂ src tgt) (t : Cond r) :
    (t.rename (Fin.castAdd 3 ∘ singleReg r)).Holds tgt.toData ↔ t.Holds src.toData := by
  match t with
  | .eq a b =>
    change tgt.regs (Fin.castAdd 3 (singleReg r a)) = tgt.regs (Fin.castAdd 3 (singleReg r b)) ↔ _
    rw [show tgt.regs (Fin.castAdd 3 (singleReg r a)) = src.regs a from hrel.data_rel.reg_eq a,
      show tgt.regs (Fin.castAdd 3 (singleReg r b)) = src.regs b from hrel.data_rel.reg_eq b]; rfl
  | .lt a b =>
    change tgt.regs (Fin.castAdd 3 (singleReg r a)) < tgt.regs (Fin.castAdd 3 (singleReg r b)) ↔ _
    rw [show tgt.regs (Fin.castAdd 3 (singleReg r a)) = src.regs a from hrel.data_rel.reg_eq a,
      show tgt.regs (Fin.castAdd 3 (singleReg r b)) = src.regs b from hrel.data_rel.reg_eq b]; rfl

private theorem rSingleSetupResize_exec {r base w₁ w₂ L_peak : ℕ} {src : RData r}
    {tgt : RData (rSingleRegs r)} (hrel : RSingleRel r base w₁ w₂ src tgt)
    (hL : tgt.frontier ≤ L_peak) :
    let u1 := tgt.set (rSingleResizeMap r 0) base
    let u2 := u1.set (rSingleResizeMap r 9) w₁
    let u3 := u2.set (rSingleResizeMap r 10) src.frontier
    RDemonicExec w₂ L_peak (rSingleSetupResize r) tgt 3 (· = u3) ∧
      RSingleRel r base w₁ w₂ src u3 ∧
      u3.regs (rSingleResizeMap r 0) = base ∧ u3.regs (rSingleResizeMap r 9) = w₁ ∧
      u3.regs (rSingleResizeMap r 10) = src.frontier := by
  let u1 := tgt.set (rSingleResizeMap r 0) base
  let u2 := u1.set (rSingleResizeMap r 9) w₁
  let u3 := u2.set (rSingleResizeMap r 10) src.frontier
  have h1 : RDemonicExec (B := .exact) w₂ L_peak _ tgt 1 (· = u1) :=
    rdemonic_copy_eq hL hrel.data_rel.base_eq
  have h2 : RDemonicExec (B := .exact) w₂ L_peak _ u1 1 (· = u2) :=
    rdemonic_copy_eq hL ((Function.update_of_ne (fun h => by
      have : r + 1 = r + 2 := congrArg Fin.val h; omega) _ _).trans hrel.data_rel.width_eq)
  have h3 : RDemonicExec (B := .exact) w₂ L_peak _ u2 1 (· = u3) :=
    rdemonic_copy_eq hL ((Function.update_of_ne (fun h => by
      have : r + 12 = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
      ((Function.update_of_ne (fun h => by
        have : r + 12 = r + 2 := congrArg Fin.val h; omega) _ _).trans hrel.size_eq))
  have hb3 : u3.Bounded w₂ :=
    ((hrel.tgt_bounded.set (hrel.data_rel.base_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.size_eq ▸ hrel.tgt_bounded.regs_fits _)
  have hlo : ∀ j : Fin (rSingleRegs r), j.val ≤ r + 1 ∨ j.val = r + 12 → u3.regs j = tgt.regs j :=
    by
    intro j hj
    have ha : j ≠ rSingleResizeMap r 10 := fun h => by
      have : j.val = r + 13 := congrArg Fin.val h; omega
    have hb : j ≠ rSingleResizeMap r 9 := fun h => by
      have : j.val = r + 11 := congrArg Fin.val h; omega
    have hc : j ≠ rSingleResizeMap r 0 := fun h => by
      have : j.val = r + 2 := congrArg Fin.val h; omega
    simp only [u3, u2, u1, RData.set_regs, Function.update_of_ne ha, Function.update_of_ne hb,
      Function.update_of_ne hc]
  have hneS : ∀ a b : Fin 12, a ≠ b → rSingleResizeMap r a ≠ rSingleResizeMap r b :=
    fun _ _ h he => h (rSingleResizeMap_injective r he)
  exact ⟨h1.seq_eq (h2.seq_eq h3),
    ⟨hrel.src_bounded, hb3,
      ⟨⟨fun k => hb3.regs_fits _, hb3.mem_fits⟩, hrel.data_rel.src_regs_lt,
        (hlo _ (.inl (by simp [singleBaseReg]))).trans hrel.data_rel.base_eq,
        (hlo _ (.inl (by simp [singleWidthReg]))).trans hrel.data_rel.width_eq,
        fun i => (hlo _ (.inl (by simp [singleReg]; omega))).trans (hrel.data_rel.reg_eq i),
        hrel.data_rel.packed⟩,
      hrel.frontier_eq, (hlo _ (.inr (by simp [singleRegs]))).trans hrel.size_eq⟩,
    (Function.update_of_ne (hneS 0 10 (by decide)) _ _).trans
      ((Function.update_of_ne (hneS 0 9 (by decide)) _ _).trans (by simp)),
    (Function.update_of_ne (hneS 9 10 (by decide)) _ _).trans (by simp), by simp⟩

/-- Demonic frontier-bounded simulation of `compileRCodeSingleWithRand` for `w₁ ≤ w₂` and `0 < w₂`,
keeping live target frontier at `base + packedWords src'.frontier w₁ w₂` and peak frontier at
`base + packedWords S_peak w₁ w₂`. -/
theorem compileRCodeSingleWithRand_exec {isExact : Bool} {r base S_peak w₁ w₂ T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rSingleRegs r)}
    {P : RData r → Prop}
    (hrand : ∀ d s x t (Q : RData r → Prop), RSingleRel r base w₁ w₂ x t → x.frontier ≤ S_peak →
      Fits w₁ (x.regs s) → (∀ v ≤ x.regs s, Q (x.set d v)) →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRand d s) t rSingleStepFactor
        fun y => ∃ x', Q x' ∧ RSingleRel r base w₁ w₂ x' y ∧ ∀ a < base, y.mem a = t.mem a)
    (hrel : RSingleRel r base w₁ w₂ src tgt) (h : RDemonicExec w₁ S_peak c src T P) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (compileRCodeSingleWithRand isExact compileRand c) tgt (rSingleStepFactor * T)
      fun y => ∃ src', P src' ∧ RSingleRel r base w₁ w₂ src' y ∧
        ∀ addr < base, y.mem addr = tgt.mem addr := by
  let Lp := base + packedWords S_peak w₁ w₂
  have hleLp : ∀ S, S ≤ S_peak → base + packedWords S w₁ w₂ ≤ Lp := fun S hS =>
    Nat.add_le_add_left (packedWords_mono hS le_rfl) base
  induction h generalizing tgt with
  | skip hL hp =>
    exact .skip (hrel.frontier_eq ▸ hleLp _ hL) ⟨_, hp, hrel, fun _ _ => rfl⟩
  | @op o x x' Q hL he hp =>
    obtain ⟨hb, hop, hfr⟩ := evalResizable_to_op he
    have hfp := hleLp _ hL
    have hfitx : base + packedWords x.frontier w₁ w₂ ≤ 2 ^ w₂ := le_trans hfp hfitEnd.le
    obtain ⟨yd, hyd, hryd, hmem⟩ := compileOpSingle_execBounded hw₂ hle hfitx hrel.data_rel hb hop
    have hrx : RDemonicExec w₂ Lp _ tgt singleStepFactor
        (· = RData.extend (Fin.castAdd 3) ⟨yd.regs, yd.mem, tgt.frontier⟩ tgt) :=
      (RDemonicExec.of_execBounded (x := tgt.comap (Fin.castAdd 3)) (hrel.frontier_eq ▸ hfp)
        (le_of_eq hrel.frontier_eq.symm) hyd).rename_eq (Fin.castAdd_injective _ _)
    refine hrx.mono (by decide) fun y hy => ?_
    subst hy
    refine ⟨x', hp,
      ⟨hrel.src_bounded.evalResizable he, ?_, ?_, hrel.frontier_eq.trans (by rw [hfr]),
      (by
        change (RData.extend (Fin.castAdd 3) (⟨yd.regs, yd.mem,
          tgt.frontier⟩ : RData (singleRegs r)) tgt).regs
          (rSingleSizeReg r) = x'.frontier
        rw [RData.extend_regs_of_forall_ne _ _ _ fun j hj => by
          have hlt := j.isLt; have hv : j.val = r + 12 := congrArg Fin.val hj
          dsimp only [singleRegs] at hlt; omega, hrel.size_eq, hfr])⟩, fun a ha => hmem a ha⟩
    · refine rdata_bounded_of_data (hryd.tgt_bounded.extend (Fin.castAdd_injective _ _)
        hrel.tgt_bounded.1) hrel.tgt_bounded.frontier_fits fun a ha => ?_
      obtain ⟨_, _, hydx⟩ := hyd
      have ha' : base + packedWords x.frontier w₁ w₂ ≤ a := hrel.frontier_eq ▸ ha
      exact (hydx.mem_eq_of_ge ha').trans (hrel.tgt_bounded.zero_above ha)
    · rw [RData.toData_extend, Data.comap_extend (Fin.castAdd_injective _ _), hfr]; exact hryd
  | @grow dst x Q hL hfitS hp =>
    have hfp := hleLp _ hL
    have hfr0 : tgt.frontier ≤ Lp := hrel.frontier_eq ▸ hleLp _ (by omega)
    obtain ⟨hsu, hru, hu0, hu9, hu10⟩ := rSingleSetupResize_exec hrel hfr0
    have hgr := (rdemonic_mono_peak hfp (growWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9 hu10
      hru.frontier_eq hru.data_rel.packed (hfitS.mono hle) (hfitEnd.of_le hfp))).rename
      (rSingleResizeMap_injective r)
    have hd : packedWords (x.frontier + 1) w₁ w₂ ≤ packedWords x.frontier w₁ w₂ + 1 :=
      packedWords_succ_le (by simpa using hle)
    have hbnd : 3 + (4 * (packedWords (x.frontier + 1) w₁ w₂ - packedWords x.frontier w₁ w₂) + 55 +
        (1 + (1 + 1))) ≤ rSingleStepFactor * 1 := by dsimp [rSingleStepFactor]; omega
    refine (hsu.seq_eq (hgr.seq fun z ⟨gz, ⟨hgzb, hgzfr, _, _, _, ⟨nv, hnv, hpack⟩, hgzm⟩, hz⟩ =>
      ?_)).mono hbnd fun _ h => h
    subst hz
    let u3 := ((tgt.set (rSingleResizeMap r 0) base).set (rSingleResizeMap r 9) w₁).set
      (rSingleResizeMap r 10) x.frontier
    let z0 := gz.extend (rSingleResizeMap r) u3
    have hz0fr : z0.frontier = base + packedWords (x.frontier + 1) w₁ w₂ := hgzfr
    have hnot : ∀ j : Fin (rSingleRegs r), j.val ≤ r + 1 ∨ j.val = r + 12 →
        z0.regs j = tgt.regs j := fun j hj => by
      refine (RData.extend_regs_of_forall_ne _ _ _ fun k hk => ?_).trans ?_
      · have hv := congrArg Fin.val hk; unfold rSingleResizeMap at hv
        have hklt := k.isLt
        split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch, singleRegs] at hv <;> omega
      · rcases hj with h1 | h2
        · rcases (show j.val < r ∨ j.val = r ∨ j.val = r + 1 by omega) with hlt | heq | heq
          · exact (show j = Fin.castAdd 3 (singleReg r ⟨j.val, hlt⟩) from Fin.ext rfl) ▸
              (hru.data_rel.reg_eq ⟨j.val, hlt⟩).trans (hrel.data_rel.reg_eq _).symm
          · exact (show j = Fin.castAdd 3 (singleBaseReg r) from Fin.ext heq) ▸
              hru.data_rel.base_eq.trans hrel.data_rel.base_eq.symm
          · exact (show j = Fin.castAdd 3 (singleWidthReg r) from Fin.ext heq) ▸
              hru.data_rel.width_eq.trans hrel.data_rel.width_eq.symm
        · exact (show j = rSingleSizeReg r from Fin.ext h2) ▸ hru.size_eq.trans hrel.size_eq.symm
    have hsz : z0.regs (rSingleSizeReg r) = x.frontier :=
      (hnot _ (.inr (by simp [singleRegs]))).trans hrel.size_eq
    have hc1 :=
      rdemonic_copy_eq (B := .exact) (w := w₂) (d :=
      Fin.castAdd 3 (singleReg r dst)) (hz0fr ▸ hfp) hsz
    let z1 := z0.set (Fin.castAdd 3 (singleReg r dst)) x.frontier
    have hc2 := RDemonicExec.const (B := .exact) (w := w₂) (d := rSingleResizeMap r 0) (v := 1)
      (x := z1) (hz0fr ▸ hfp) (fits_one hw₂.ne')
    let z2 := z1.set (rSingleResizeMap r 0) 1
    have hc3 := RDemonicExec.exactBin (f := .add) (d := rSingleSizeReg r) (i := rSingleSizeReg r)
      (j := rSingleResizeMap r 0) (w := w₂) (x := z2) (hz0fr ▸ hfp) (v := x.frontier + 1)
      (by
        have h1 : rSingleSizeReg r ≠ rSingleResizeMap r 0 := fun h => by
          have : r + 12 = r + 2 := congrArg Fin.val h; omega
        have h2 : rSingleSizeReg r ≠ Fin.castAdd 3 (singleReg r dst) := fun h => by
          have := dst.isLt; have : r + 12 = dst.val := congrArg Fin.val h; omega
        change BinOp.evalExact .add
          ((z1.set (rSingleResizeMap r 0) 1).regs (rSingleSizeReg r))
          ((z1.set (rSingleResizeMap r 0) 1).regs (rSingleResizeMap r 0)) = some (x.frontier + 1)
        rw [RData.set_regs, RData.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_self, hsz]; rfl) (hfitS.mono hle)
    refine hc1.seq_eq (hc2.seq_eq (hc3.mono le_rfl fun y hy => ?_))
    subst hy
    have hyb : (z2.set (rSingleSizeReg r) (x.frontier + 1)).Bounded w₂ :=
      (((hgzb.extend (rSingleResizeMap_injective r) hru.tgt_bounded).set
        (i := Fin.castAdd 3 (singleReg r dst)) (v := x.frontier)
        ((hfitS.of_le (Nat.le_succ _)).mono hle)).set
        (i := rSingleResizeMap r 0) (v := 1) (fits_one hw₂.ne')).set
        (i := rSingleSizeReg r) (v := x.frontier + 1) (hfitS.mono hle)
    have hup : ∀ j : Fin (rSingleRegs r), j.val ≤ r + 1 → j.val ≠ dst.val →
        (z2.set (rSingleSizeReg r) (x.frontier + 1)).regs j = tgt.regs j := fun j hj hnd => by
      have ha : j ≠ rSingleSizeReg r := fun h => by
        have : j.val = r + 12 := congrArg Fin.val h; omega
      have hb : j ≠ rSingleResizeMap r 0 := fun h => by
        have : j.val = r + 2 := congrArg Fin.val h; omega
      have hc : j ≠ Fin.castAdd 3 (singleReg r dst) := fun h => hnd (congrArg Fin.val h)
      simp only [z2, z1, RData.set_regs, Function.update_of_ne ha, Function.update_of_ne hb,
        Function.update_of_ne hc]
      exact hnot j (.inl hj)
    have hdem := demonicGrow_update (fun a ha => hrel.src_bounded.zero_above ha) hnv
    refine ⟨_, hp _ hdem, ⟨hrel.src_bounded.grow hfitS hdem, hyb,
      ⟨hyb.1.comap _,
        fun i => by by_cases hi : i = dst <;> simp [hi, hfitS.of_le (Nat.le_succ _),
          hrel.src_bounded.regs_fits],
        (hup _ (by simp [singleBaseReg]) (by have := dst.isLt; simp [singleBaseReg]; omega)).trans
          hrel.data_rel.base_eq,
        (hup _ (by simp [singleWidthReg]) (by have := dst.isLt; simp [singleWidthReg]; omega)).trans
          hrel.data_rel.width_eq,
        fun i => by
          by_cases hi : i = dst
          · subst hi
            have ha : Fin.castAdd 3 (singleReg r i) ≠ rSingleSizeReg r := fun h => by
              have := i.isLt; have : i.val = r + 12 := congrArg Fin.val h; omega
            have hb : Fin.castAdd 3 (singleReg r i) ≠ rSingleResizeMap r 0 := fun h => by
              have := i.isLt; have : i.val = r + 2 := congrArg Fin.val h; omega
            change (z2.set (rSingleSizeReg r) (x.frontier + 1)).regs
              (Fin.castAdd 3 (singleReg r i)) = Function.update x.regs i x.frontier i
            simp only [z2, z1, RData.set_regs, Function.update_of_ne ha, Function.update_of_ne hb,
              Function.update_self]
          · simpa [hi] using (hup _ (Nat.le_succ_of_le (Nat.le_of_lt i.isLt))
              (Fin.val_ne_of_ne hi)).trans (hrel.data_rel.reg_eq i),
        hpack⟩, hz0fr, by simp⟩, fun a ha => hgzm a ha⟩
  | @shrink x Q hL hpos hp =>
    have hfp := hleLp _ hL
    obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (show x.frontier ≠ 0 by omega)
    obtain ⟨hsu, hru, hu0, hu9, hu10⟩ := rSingleSetupResize_exec hrel (hrel.frontier_eq ▸ hfp)
    have hsh :=
      (rdemonic_mono_peak (hS ▸ hfp) (shrinkWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9
      (hu10.trans hS) (hru.frontier_eq.trans (by rw [hS])) (hS ▸ hru.data_rel.packed))).rename
      (rSingleResizeMap_injective r)
    have hd : packedWords (S + 1) w₁ w₂ ≤ packedWords S w₁ w₂ + 1 :=
      packedWords_succ_le (by simpa using hle)
    have hbnd : 3 + (4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 55 + (1 + 1)) ≤
        rSingleStepFactor * 1 := by dsimp [rSingleStepFactor]; omega
    refine (hsu.seq_eq (hsh.seq fun z ⟨gz, ⟨hgzb, hgzfr, _, _, _, hpack, hgzm⟩, hz⟩ =>
      ?_)).mono hbnd fun _ h => h
    subst hz
    let u3 := ((tgt.set (rSingleResizeMap r 0) base).set (rSingleResizeMap r 9) w₁).set
      (rSingleResizeMap r 10) x.frontier
    let z0 := gz.extend (rSingleResizeMap r) u3
    have hsz : z0.regs (rSingleSizeReg r) = S + 1 :=
      ((RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
        have hv := congrArg Fin.val hk; unfold rSingleResizeMap at hv
        have hklt := k.isLt
        split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch,
          singleRegs] at hv <;> omega).trans
        hru.size_eq).trans hS
    have hzfp : z0.frontier ≤ Lp := hgzfr ▸ hleLp S (by omega)
    have hc1 := RDemonicExec.const (B := .exact) (w := w₂) (d := rSingleResizeMap r 0) (v := 1)
      (x := z0) hzfp (fits_one hw₂.ne')
    let z1 := z0.set (rSingleResizeMap r 0) 1
    have hc2 := RDemonicExec.exactBin (f := .sub) (d := rSingleSizeReg r) (i := rSingleSizeReg r)
      (j := rSingleResizeMap r 0) (w := w₂) (x := z1) hzfp (v := S)
      (by simp [BinOp.evalExact, z1, rSingleSizeReg, rSingleResizeMap, singleScratch, singleRegs,
        hsz])
      ((hrel.src_bounded.frontier_fits.of_le (by omega)).mono hle)
    refine hc1.seq_eq (hc2.mono le_rfl fun y hy => ?_)
    subst hy
    have hpack' : PackedMem base S w₁ w₂ (clear x.mem S 1) gz.mem :=
      packedMem_congr_src hpack fun a ha => by
        simp only [clear]; rw [ite_eq_right (by omega)]; rfl
    have hzb' := ((hgzb.extend (rSingleResizeMap_injective r) hru.tgt_bounded).set
      (i := rSingleResizeMap r 0) (v := 1) (fits_one hw₂.ne')).set
      (i := rSingleSizeReg r) (v := S) ((hrel.src_bounded.frontier_fits.of_le (by omega)).mono hle)
    have hlo : ∀ j : Fin (rSingleRegs r), j.val ≤ r + 1 →
        (z1.set (rSingleSizeReg r) S).regs j = tgt.regs j := fun j hj => by
      have h1 : j ≠ rSingleSizeReg r := fun h => by
        have : j.val = r + 12 := congrArg Fin.val h; omega
      have h2 : j ≠ rSingleResizeMap r 0 := fun h => by
        have : j.val = r + 2 := congrArg Fin.val h; omega
      rw [RData.set_regs, Function.update_of_ne h1, RData.set_regs, Function.update_of_ne h2,
        RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
          have hv := congrArg Fin.val hk; unfold rSingleResizeMap at hv
          split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch,
            singleRegs] at hv <;> omega]
      rcases (show j.val < r ∨ j.val = r ∨ j.val = r + 1 by omega) with hlt | heq | heq
      · exact (show j = Fin.castAdd 3 (singleReg r ⟨j.val, hlt⟩) from Fin.ext rfl) ▸
          (hru.data_rel.reg_eq ⟨j.val, hlt⟩).trans (hrel.data_rel.reg_eq _).symm
      · exact (show j = Fin.castAdd 3 (singleBaseReg r) from Fin.ext heq) ▸
          hru.data_rel.base_eq.trans hrel.data_rel.base_eq.symm
      · exact (show j = Fin.castAdd 3 (singleWidthReg r) from Fin.ext heq) ▸
          hru.data_rel.width_eq.trans hrel.data_rel.width_eq.symm
    refine ⟨_, hp, ⟨hrel.src_bounded.shrink hpos, hzb',
      ⟨⟨fun k => hzb'.regs_fits _, hzb'.mem_fits⟩, hrel.data_rel.src_regs_lt,
        (hlo _ (by simp [singleBaseReg])).trans hrel.data_rel.base_eq,
        (hlo _ (by simp [singleWidthReg])).trans hrel.data_rel.width_eq,
        fun i => (hlo _ (by simp [singleReg]; omega)).trans (hrel.data_rel.reg_eq i),
        by simpa [hS, z1, z0] using hpack'⟩, by simpa [hS, z1, z0] using hgzfr, by simp [hS]⟩,
      fun a ha => hgzm a ha⟩
  | rand hL hfit hp =>
    exact (hrand _ _ _ _ _ hrel hL hfit hp).mono (by omega) fun _ h => h
  | seq _ _ ih₁ ih₂ =>
    exact ((ih₁ hrel).seq fun u ⟨x₁, hq, hru, hm₁⟩ =>
      (ih₂ x₁ hq hru).mono le_rfl fun y ⟨x₂, hp, hry, hm₂⟩ =>
        ⟨x₂, hp, hry, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩).mono
      (by rw [Nat.mul_add]) fun _ h => h
  | branch_pos hc _ ih =>
    exact (RDemonicExec.branch_pos ((rSingleCond_holds hrel _).mpr hc) (ih hrel)).mono
      (by dsimp [rSingleStepFactor]; omega) fun _ h => h
  | branch_neg hc _ ih =>
    exact (RDemonicExec.branch_neg (mt (rSingleCond_holds hrel _).mp hc) (ih hrel)).mono
      (by dsimp [rSingleStepFactor]; omega) fun _ h => h
  | loop_exit hL hc hp =>
    exact (RDemonicExec.loop_exit (hrel.frontier_eq ▸ hleLp _ hL)
      (mt (rSingleCond_holds hrel _).mp hc) ⟨_, hp, hrel, fun _ _ => rfl⟩).mono
      (by decide) fun _ h => h
  | loop_iter hc _ _ ihb ihl =>
    exact (RDemonicExec.loop_iter ((rSingleCond_holds hrel _).mpr hc) (ihb hrel)
      fun u ⟨x₁, hq, hru, hm₁⟩ => (ihl x₁ hq hru).mono le_rfl fun y ⟨x₂, hp, hry, hm₂⟩ =>
        ⟨x₂, hp, hry, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩).mono
      (by dsimp [rSingleStepFactor]; omega) fun _ h => h
  | loopUntil_exit hL hc hp =>
    exact (RDemonicExec.loopUntil_exit (hrel.frontier_eq ▸ hleLp _ hL)
      ((rSingleCond_holds hrel _).mpr hc) ⟨_, hp, hrel, fun _ _ => rfl⟩).mono
      (by decide) fun _ h => h
  | loopUntil_iter hc _ _ ihb ihl =>
    exact (RDemonicExec.loopUntil_iter (mt (rSingleCond_holds hrel _).mp hc) (ihb hrel)
      fun u ⟨x₁, hq, hru, hm₁⟩ => (ihl x₁ hq hru).mono le_rfl fun y ⟨x₂, hp, hry, hm₂⟩ =>
        ⟨x₂, hp, hry, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩).mono
      (by dsimp [rSingleStepFactor]; omega) fun _ h => h
  | mono _ hT hPQ ih =>
    exact (ih hrel).mono (Nat.mul_le_mul_left _ hT) fun _ ⟨x', hq, hr, hm⟩ =>
      ⟨x', hPQ x' hq, hr, hm⟩

/-- Simulation of `compileRCodeSingle` (including native `RCode.rand` draws) for `w₁ ≤ w₂` and
`0 < w₂`. -/
theorem compileRCodeSingle_exec {isExact : Bool} {r base S_peak w₁ w₂ T : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rSingleRegs r)}
    {P : RData r → Prop} (hrel : RSingleRel r base w₁ w₂ src tgt)
    (h : RDemonicExec w₁ S_peak c src T P) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRCodeSingle isExact c) tgt
      (rSingleStepFactor * T)
      fun y => ∃ src', P src' ∧ RSingleRel r base w₁ w₂ src' y ∧
        ∀ addr < base, y.mem addr = tgt.mem addr := by
  refine compileRCodeSingleWithRand_exec _ hw₂ hle hfitEnd (fun d s x t Q hrx hL hfit hq =>
    ?_) hrel h
  refine (RDemonicExec.rand (hrx.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hL le_rfl)
    base)
    (by rw [show t.regs (Fin.castAdd 3 (singleReg r s)) = x.regs s from hrx.data_rel.reg_eq s]
        exact hfit.mono hle) fun v hv => ?_).mono
    (by decide) fun _ h => h
  rw [show t.regs (Fin.castAdd 3 (singleReg r s)) = x.regs s from hrx.data_rel.reg_eq s] at hv
  have hvf : Fits w₁ v := hfit.of_le hv
  refine ⟨x.set d v, hq v hv, ⟨hrx.src_bounded.set hvf, hrx.tgt_bounded.set (hvf.mono hle),
    ⟨⟨fun k => (hrx.tgt_bounded.set (hvf.mono hle)).regs_fits _, hrx.tgt_bounded.mem_fits⟩,
      fun i => by by_cases hi : i = d <;> simp [hi, hvf, hrx.src_bounded.regs_fits],
      (Function.update_of_ne (fun h => by
        have := d.isLt; have : r = d.val := congrArg Fin.val h; omega) _ _).trans
        hrx.data_rel.base_eq,
      (Function.update_of_ne (fun h => by
        have := d.isLt; have : r + 1 = d.val := congrArg Fin.val h; omega) _ _).trans
        hrx.data_rel.width_eq,
      fun i => by
        by_cases hi : i = d
        · subst hi; simp
        · change (t.set (Fin.castAdd 3 (singleReg r d)) v).regs (Fin.castAdd 3 (singleReg r i)) =
            (x.set d v).regs i
          have hne : Fin.castAdd 3 (singleReg r i) ≠ Fin.castAdd 3 (singleReg r d) := fun h =>
            hi (Fin.ext (show i.val = d.val from congrArg (fun x : Fin (rSingleRegs r) => x.val) h))
          change Function.update t.regs (Fin.castAdd 3 (singleReg r d)) v
            (Fin.castAdd 3 (singleReg r i)) = Function.update x.regs d v i
          rw [Function.update_of_ne hne, Function.update_of_ne hi]
          exact hrx.data_rel.reg_eq i,
      hrx.data_rel.packed⟩, hrx.frontier_eq,
    (Function.update_of_ne (fun h => by
      have := d.isLt; have : r + 12 = d.val := congrArg Fin.val h; omega) _ _).trans hrx.size_eq⟩,
    fun _ _ => rfl⟩

/-- Register count of the resizable multi-limb compiler (`multiRegs r d` plus the logical frontier
slot `S`). -/
abbrev rMultiRegs (r d : ℕ) : ℕ := multiRegs r d + 1

/-- Logical word-frontier register `S` in `rMultiRegs r d`. -/
abbrev rMultiSizeReg (r d : ℕ) : Fin (rMultiRegs r d) := Fin.last (multiRegs r d)

/-- Simulation invariant for the resizable multi-limb compiler (`2 ≤ w₂`, `w₁ ≤ C * w₂`), tracking
exact live target frontier `base + packedWords src.frontier w₁ w₂`. -/
structure RMultiRel (r d base w₁ w₂ : ℕ) (src : RData r) (tgt : RData (rMultiRegs r d)) : Prop where
  /-- Source resizable state is well-bounded at width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target resizable state is well-bounded at width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Multi-limb data invariant on the active prefix `[0, src.frontier)`. -/
  data_rel : MultiRel r d base src.frontier w₁ w₂ src.toData (tgt.toData.comap (Fin.castAdd 1))
  /-- Target hardware frontier equals `base + packedWords src.frontier w₁ w₂`. -/
  frontier_eq : tgt.frontier = base + packedWords src.frontier w₁ w₂
  /-- Dedicated size register stores `src.frontier`. -/
  size_eq : tgt.regs (rMultiSizeReg r d) = src.frontier

private def rMultiResizeMap (r d : ℕ) : Fin 12 → Fin (rMultiRegs r d) :=
  Fin.castAdd 1 ∘ flatScratchEmbed r d 12 (by omega)

private theorem rMultiResizeMap_injective (r d : ℕ) : Function.Injective (rMultiResizeMap r d) :=
  (Fin.castAdd_injective _ _).comp (flatScratchEmbed_injective r d 12 (by omega))

private def rMultiSetupResize (r d : ℕ) : RCode .exact (rMultiRegs r d) :=
  .seq (.op (.copy (rMultiResizeMap r d 0) (Fin.castAdd 1 (multiBaseReg r d)))) <|
  .seq (.op (.copy (rMultiResizeMap r d 9) (Fin.castAdd 1 (multiWidthReg r d)))) <|
  .op (.copy (rMultiResizeMap r d 10) (rMultiSizeReg r d))

/-- Compile a structured resizable program onto the multi-limb layout (`3 * C` digits per source
register), delegating `RCode.rand` to `compileRand`. -/
def compileRCodeMultiWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) :
    RCode (wordBasis isExact) r → RCode .exact (rMultiRegs r (3 * C))
  | .skip => .skip
  | .op o => (RCode.ofCode (compileOpMulti isExact C o)).rename (Fin.castAdd 1)
  | .grow dst =>
    .seq (rMultiSetupResize r (3 * C)) <|
    .seq (growWordCode.rename (rMultiResizeMap r (3 * C))) <|
    .seq (.op (.copy (rMultiResizeMap r (3 * C) 4) (rMultiSizeReg r (3 * C)))) <|
    .seq ((RCode.ofCode (splitWordCode (3 * C))).rename
      (Fin.castAdd 1 ∘ flatScratchEmbed r (3 * C) (3 * C + 5) (by omega))) <|
    .seq ((RCode.ofCode (copyLimbsFrom r (3 * C) 5 (by omega) dst)).rename (Fin.castAdd 1)) <|
    .seq (.op (.const (rMultiResizeMap r (3 * C) 0) 1)) <|
    .op (.exactBin .add (rMultiSizeReg r (3 * C)) (rMultiSizeReg r (3 * C))
      (rMultiResizeMap r (3 * C) 0))
  | .shrink =>
    .seq (rMultiSetupResize r (3 * C)) <|
    .seq (shrinkWordCode.rename (rMultiResizeMap r (3 * C))) <|
    .seq (.op (.const (rMultiResizeMap r (3 * C) 0) 1)) <|
    .op (.exactBin .sub (rMultiSizeReg r (3 * C)) (rMultiSizeReg r (3 * C))
      (rMultiResizeMap r (3 * C) 0))
  | .rand dst s => compileRand dst s
  | .seq c₁ c₂ =>
    .seq (compileRCodeMultiWithRand isExact C compileRand c₁)
      (compileRCodeMultiWithRand isExact C compileRand c₂)
  | .branch t p q =>
    .seq ((RCode.ofCode (compileCondMulti r (3 * C) t)).rename (Fin.castAdd 1)) <|
      .branch (.eq (Fin.castAdd 1 (multiCondReg r (3 * C))) (Fin.castAdd 1 (multiOneReg r (3 * C))))
        (compileRCodeMultiWithRand isExact C compileRand p)
        (compileRCodeMultiWithRand isExact C compileRand q)
  | .loop t body =>
    .seq ((RCode.ofCode (compileCondMulti r (3 * C) t)).rename (Fin.castAdd 1)) <|
      .loop (.eq (Fin.castAdd 1 (multiCondReg r (3 * C))) (Fin.castAdd 1 (multiOneReg r (3 * C))))
        (.seq (compileRCodeMultiWithRand isExact C compileRand body)
          ((RCode.ofCode (compileCondMulti r (3 * C) t)).rename (Fin.castAdd 1)))
  | .loopUntil t body =>
    .seq ((RCode.ofCode (compileCondMulti r (3 * C) t)).rename (Fin.castAdd 1)) <|
      .loopUntil (.eq (Fin.castAdd 1 (multiCondReg r (3 * C)))
          (Fin.castAdd 1 (multiOneReg r (3 * C))))
        (.seq (compileRCodeMultiWithRand isExact C compileRand body)
          ((RCode.ofCode (compileCondMulti r (3 * C) t)).rename (Fin.castAdd 1)))

/-- `@[simp]` equation for `compileRCodeMultiWithRand` on `.rand`. -/
@[simp] theorem compileRCodeMultiWithRand_rand (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (d s : Fin r) :
    compileRCodeMultiWithRand isExact C f (.rand d s) = f d s := by
  unfold compileRCodeMultiWithRand; rfl

/-- Deterministic specialization of `compileRCodeMultiWithRand` (placeholder on `RCode.rand`). -/
def compileRCodeMulti (isExact : Bool) (C : ℕ) {r : ℕ} :
    RCode (wordBasis isExact) r → RCode .exact (rMultiRegs r (3 * C)) :=
  compileRCodeMultiWithRand isExact C fun _ _ =>
    .rand (rMultiSizeReg r (3 * C)) (rMultiSizeReg r (3 * C))

private theorem rMultiRel_frame {r d base w₁ w₂ : ℕ} {src : RData r}
    {x y : RData (rMultiRegs r d)} (hrel : RMultiRel r d base w₁ w₂ src x) (hyb : y.Bounded w₂)
    (hlo : ∀ k : Fin (multiRegs r d), k.val < r * d + 2 → y.regs (Fin.castAdd 1 k) =
      x.regs (Fin.castAdd 1 k))
    (hsz : y.regs (rMultiSizeReg r d) = x.regs (rMultiSizeReg r d))
    (hfr : y.frontier = x.frontier) (hmem : y.mem = x.mem) :
    RMultiRel r d base w₁ w₂ src y where
  src_bounded := hrel.src_bounded
  tgt_bounded := hyb
  data_rel :=
    { tgt_bounded := hyb.1.comap (Fin.castAdd 1)
      src_regs_lt := hrel.data_rel.src_regs_lt
      base_eq := (hlo _ (by simp)).trans hrel.data_rel.base_eq
      width_eq := (hlo _ (by simp)).trans hrel.data_rel.width_eq
      limbs_bounded := fun i a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * d + k.val < r * d := by
          have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
        change y.regs (Fin.castAdd 1 (multiLimb r d i k)) < radix w₂
        rw [hlo _ (by simp; omega)]
        exact hrel.data_rel.limbs_bounded i _ ha
      reg_eq := fun i => (value_congr fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * d + k.val < r * d := by
          have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
        exact hlo _ (by simp; omega)).trans (hrel.data_rel.reg_eq i)
      packed := by change PackedMem _ _ _ _ _ y.mem; rw [hmem]; exact hrel.data_rel.packed }
  frontier_eq := hfr.trans hrel.frontier_eq
  size_eq := hsz.trans hrel.size_eq

private theorem rMultiSetupResize_exec {r d base w₁ w₂ L_peak : ℕ} {src : RData r}
    {tgt : RData (rMultiRegs r d)} (hrel : RMultiRel r d base w₁ w₂ src tgt)
    (hL : tgt.frontier ≤ L_peak) :
    let u1 := tgt.set (rMultiResizeMap r d 0) base
    let u2 := u1.set (rMultiResizeMap r d 9) w₁
    let u3 := u2.set (rMultiResizeMap r d 10) src.frontier
    RDemonicExec w₂ L_peak (rMultiSetupResize r d) tgt 3 (· = u3) ∧
      RMultiRel r d base w₁ w₂ src u3 ∧
      u3.regs (rMultiResizeMap r d 0) = base ∧ u3.regs (rMultiResizeMap r d 9) = w₁ ∧
      u3.regs (rMultiResizeMap r d 10) = src.frontier := by
  let u1 := tgt.set (rMultiResizeMap r d 0) base
  let u2 := u1.set (rMultiResizeMap r d 9) w₁
  let u3 := u2.set (rMultiResizeMap r d 10) src.frontier
  have h1 := rdemonic_copy_eq (B := .exact) (w := w₂) (d :=
    rMultiResizeMap r d 0) hL hrel.data_rel.base_eq
  have h2 := rdemonic_copy_eq (B := .exact) (w := w₂) (d := rMultiResizeMap r d 9) (x := u1) hL
    ((Function.update_of_ne (fun h => by
      have : r * d + 1 = r * d + 4 := congrArg Fin.val h; omega) _ _).trans hrel.data_rel.width_eq)
  have h3 := rdemonic_copy_eq (B := .exact) (w := w₂) (d := rMultiResizeMap r d 10) (x := u2) hL
    ((Function.update_of_ne (fun h => by
      have : multiRegs r d = r * d + 4 + 9 := congrArg Fin.val h
      dsimp only [multiRegs, multiScratchCount] at this; omega) _ _).trans
      ((Function.update_of_ne (fun h => by
        have : multiRegs r d = r * d + 4 := congrArg Fin.val h
        dsimp only [multiRegs, multiScratchCount] at this; omega) _ _).trans hrel.size_eq))
  have hb3 : u3.Bounded w₂ :=
    ((hrel.tgt_bounded.set (hrel.data_rel.base_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.size_eq ▸ hrel.tgt_bounded.regs_fits _)
  have hne : ∀ (j : Fin (rMultiRegs r d)), j.val < r * d + 2 ∨ j.val = multiRegs r d →
      u3.regs j = tgt.regs j := fun j hj => by
    have hneA : ∀ k : Fin 12, j ≠ rMultiResizeMap r d k := fun k hk => by
      have := k.isLt; have hv : j.val = r * d + 4 + k.val := congrArg Fin.val hk
      dsimp only [multiRegs, multiScratchCount] at hj; omega
    simp only [u3, u2, u1, RData.set_regs, Function.update_of_ne (hneA 10),
      Function.update_of_ne (hneA 9), Function.update_of_ne (hneA 0)]
  have hni : ∀ a b : Fin 12, a ≠ b → rMultiResizeMap r d a ≠ rMultiResizeMap r d b :=
    fun _ _ h he => h (rMultiResizeMap_injective r d he)
  exact ⟨h1.seq_eq (h2.seq_eq h3),
    rMultiRel_frame hrel hb3 (fun k hk => hne _ (.inl hk)) (hne _ (.inr rfl)) rfl rfl,
    (Function.update_of_ne (hni 0 10 (by decide)) _ _).trans
      ((Function.update_of_ne (hni 0 9 (by decide)) _ _).trans (by simp)),
    (Function.update_of_ne (hni 9 10 (by decide)) _ _).trans (by simp), by simp⟩

private theorem rMultiStep_ge (C maxBits : ℕ) :
    let d := 3 * C
    4 * C + 3 * d + 69 ≤ multiStepFactor C maxBits := by
  dsimp only [multiStepFactor, divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega

private theorem compileRCodeMulti_grow_exec {r C base S_peak w₁ w₂ : ℕ} (dst : Fin r)
    {x : RData r} {tgt : RData (rMultiRegs r (3 * C))} {Q : RData r → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitS_w₂ : Fits w₂ (x.frontier + 1))
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) (hL : x.frontier + 1 ≤ S_peak)
    (hfitS : Fits w₁ (x.frontier + 1)) (hrel : RMultiRel r (3 * C) base w₁ w₂ x tgt)
    (hp : ∀ m, DemonicGrow w₁ x.frontier 1 x.mem m →
      Q ⟨Function.update x.regs dst x.frontier, m, x.frontier + 1⟩) (maxBits : ℕ) :
    let d := 3 * C
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (.seq (rMultiSetupResize r d) <|
       .seq (growWordCode.rename (rMultiResizeMap r d)) <|
       .seq (.op (.copy (rMultiResizeMap r d 4) (rMultiSizeReg r d))) <|
       .seq ((RCode.ofCode (splitWordCode d)).rename
         (Fin.castAdd 1 ∘ flatScratchEmbed r d (d + 5) (by omega))) <|
       .seq ((RCode.ofCode (copyLimbsFrom r d 5 (by omega) dst)).rename (Fin.castAdd 1)) <|
       .seq (.op (.const (rMultiResizeMap r d 0) 1)) <|
       .op (.exactBin .add (rMultiSizeReg r d) (rMultiSizeReg r d) (rMultiResizeMap r d 0)))
      tgt (multiStepFactor C maxBits)
      fun y => ∃ x', Q x' ∧ RMultiRel r d base w₁ w₂ x' y ∧
        ∀ addr < base, y.mem addr = tgt.mem addr := by
  let d := 3 * C
  let Lp := base + packedWords S_peak w₁ w₂
  have hfp : base + packedWords (x.frontier + 1) w₁ w₂ ≤ Lp :=
    Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  have hfr0 : tgt.frontier ≤ Lp := hrel.frontier_eq ▸
    Nat.add_le_add_left (packedWords_mono (by omega) le_rfl) base
  obtain ⟨hsu, hru, hu0, hu9, hu10⟩ := rMultiSetupResize_exec hrel hfr0
  have hgr := (rdemonic_mono_peak hfp (growWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9 hu10
    hru.frontier_eq hru.data_rel.packed hfitS_w₂ (hfitEnd.of_le hfp))).rename
    (rMultiResizeMap_injective r d)
  have hdelta : packedWords (x.frontier + 1) w₁ w₂ ≤ packedWords x.frontier w₁ w₂ + C :=
    packedWords_succ_le hC
  have hstep := rMultiStep_ge C maxBits
  have hbnd : 3 + (4 * (packedWords (x.frontier + 1) w₁ w₂ - packedWords x.frontier w₁ w₂) + 55 +
      (1 + (2 * d + 6 + (d + 1 + (1 + 1))))) ≤ multiStepFactor C maxBits := by
    dsimp only [d] at hstep ⊢; omega
  refine (hsu.seq_eq (hgr.seq fun z ⟨gz, ⟨hgzb, hgzfr, _, _, _, ⟨nv, hnv, hpack⟩, hgzm⟩, hz⟩ =>
    ?_)).mono hbnd fun _ h => h
  subst hz
  set u3 := _
  let z0 := gz.extend (rMultiResizeMap r d) u3
  have hz0b : z0.Bounded w₂ := hgzb.extend (rMultiResizeMap_injective r d) hru.tgt_bounded
  have hz0fr : z0.frontier ≤ Lp := hgzfr ▸ hfp
  have hne12 : ∀ j : Fin (rMultiRegs r d), j.val < r * d + 2 ∨ j.val = multiRegs r d →
      z0.regs j = u3.regs j := fun j hj => RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
    have := k.isLt; have hv : r * d + 4 + k.val = j.val := congrArg Fin.val hk
    dsimp only [multiRegs, multiScratchCount] at hj; omega
  have hsz : z0.regs (rMultiSizeReg r d) = x.frontier := (hne12 _ (.inr rfl)).trans hru.size_eq
  have hcp := rdemonic_copy_eq (B := .exact) (w := w₂) (d := rMultiResizeMap r d 4) hz0fr hsz
  let z1 := z0.set (rMultiResizeMap r d 4) x.frontier
  have hz1b : z1.Bounded w₂ := hz0b.set (hfitS_w₂.of_le (Nat.le_succ _))
  let hmS : d + 5 ≤ 7 * d + 14 := by omega
  let fS := Fin.castAdd 1 ∘ flatScratchEmbed r d (d + 5) hmS
  have hfS : Function.Injective fS :=
    (Fin.castAdd_injective _ _).comp (flatScratchEmbed_injective r d _ hmS)
  obtain ⟨sp, hsp, hspb, hspval, hspm, _⟩ := splitWordCode_exec hw₂ d (z1.toData.comap fS)
    (by simpa [fS, flatScratchEmbed, rMultiResizeMap, z1] using hfitS_w₂.of_le (Nat.le_succ _))
  have hrsp := (RDemonicExec.of_execWithin_regOnly (L_peak := Lp) (x := z1.comap fS) hz0fr
    (splitWordCode_isRegOnlyCode d) hsp).rename_eq hfS
  let z2 := RData.extend fS ⟨sp.regs, sp.mem, z1.frontier⟩ z1
  obtain ⟨cb, hcb, hcbm, hcbout, hcbfr⟩ := copyBank_execBounded (B := .exact)
    (fun k : Fin d => multiScratch r d ⟨5 + k.val, by dsimp [multiScratchCount]; omega⟩)
    (multiLimb r d dst) (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩)
    (multiLimb_injective r d dst)
    (fun k l he => by
      have := Nat.mul_le_mul_right d dst.isLt; rw [Nat.add_one_mul] at this
      have hv : r * d + 4 + (5 + k.val) = dst.val * d + l.val := congrArg Fin.val he; omega)
    w₂ 0 (z2.toData.comap (Fin.castAdd 1))
  have hrcb := (RDemonicExec.of_execBounded (L_peak := Lp) (x := z2.comap (Fin.castAdd 1)) hz0fr
    (Nat.zero_le _) hcb).rename_eq (Fin.castAdd_injective _ _)
  let z3 := RData.extend (Fin.castAdd 1) ⟨cb.regs, cb.mem, z2.frontier⟩ z2
  have hsz3 : z3.regs (rMultiSizeReg r d) = x.frontier := by
    refine (RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
      have := k.isLt; have : k.val = multiRegs r d := congrArg Fin.val hk; omega).trans ?_
    refine (RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
      have := k.isLt; have : r * d + 4 + k.val = multiRegs r d := congrArg Fin.val hk
      dsimp only [multiRegs, multiScratchCount] at this; omega).trans ?_
    exact (Function.update_of_ne (fun h => by
      have : multiRegs r d = r * d + 8 := congrArg Fin.val h
      dsimp only [multiRegs, multiScratchCount] at this; omega) _ _).trans hsz
  have hc1 := RDemonicExec.const (B := .exact) (w := w₂) (d := rMultiResizeMap r d 0) (v := 1)
    (x := z3) hz0fr (fits_one (by omega))
  let z4 := z3.set (rMultiResizeMap r d 0) 1
  have hne_sz0 : rMultiSizeReg r d ≠ rMultiResizeMap r d 0 := fun h => by
    have : multiRegs r d = r * d + 4 := congrArg Fin.val h
    dsimp only [multiRegs, multiScratchCount] at this; omega
  have hc2 := RDemonicExec.exactBin (f := .add) (d := rMultiSizeReg r d) (i := rMultiSizeReg r d)
    (j := rMultiResizeMap r d 0) (w := w₂) (x := z4) hz0fr (v := x.frontier + 1)
    (by simp [BinOp.evalExact, z4, hne_sz0, hsz3]) hfitS_w₂
  refine hcp.seq_eq (hrsp.seq_eq (hrcb.seq_eq (hc1.seq_eq (hc2.mono le_rfl fun y hy => ?_))))
  subst hy
  have hcap2 : 2 ^ w₁ ≤ radix w₂ ^ d := by
    have hcap := width_le_three_mul_half hw₂ hC
    calc 2 ^ w₁ ≤ 2 ^ (d * (w₂ / 2)) := Nat.pow_le_pow_right Nat.two_pos hcap
      _ = radix w₂ ^ d := by rw [Multiword.radix, ← Nat.pow_mul, Nat.mul_comm]
  have hmod : x.frontier % radix w₂ ^ d = x.frontier :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (hfitS.of_le (Nat.le_succ _)) hcap2)
  have hmap_dst : (multiLimbList r d dst).map (z4.set (rMultiSizeReg r d) (x.frontier + 1)
      |>.toData.comap (Fin.castAdd 1)).regs = (splitWordOut d).map sp.regs := by
    apply List.ext_getElem
    · simp only [List.length_map, multiLimbList, splitWordOut, registers, List.length_ofFn]
    · intro k hk _
      have hk' : k < d := by simpa [assembleIn, registers] using hk
      simp only [multiLimbList, splitWordOut, registers, List.getElem_map, List.getElem_ofFn,
        Data.comap_regs, z4]
      have hlt : dst.val * d + k < r * d := by
        have := Nat.mul_le_mul_right d dst.isLt; rw [Nat.add_one_mul] at this; omega
      change (z4.set (rMultiSizeReg r d) (x.frontier + 1)).regs
        (Fin.castAdd 1 (multiLimb r d dst ⟨k, hk'⟩)) = sp.regs ⟨4 + 1 + k, by omega⟩
      rw [RData.set_regs, Function.update_of_ne (fun h => by
            have : dst.val * d + k = multiRegs r d := congrArg Fin.val h
            dsimp only [multiRegs, multiScratchCount] at this; omega),
        RData.set_regs, Function.update_of_ne (fun h => by
            have : dst.val * d + k = r * d + 4 := congrArg Fin.val h; omega),
        RData.extend_regs_apply (Fin.castAdd_injective _ _)]
      change cb.regs (multiLimb r d dst ⟨k, hk'⟩) = sp.regs ⟨4 + 1 + k, by omega⟩
      rw [hcbout ⟨k, hk'⟩]
      have harg : Fin.castAdd 1
          (multiScratch r d ⟨5 + k, by dsimp [multiScratchCount]; omega⟩) =
          fS ⟨4 + 1 + k, by omega⟩ := by
        ext
        simp [fS, flatScratchEmbed, multiScratch]
      exact (congrArg (Function.extend fS sp.regs z1.regs) harg).trans
        (hfS.extend_apply sp.regs z1.regs ⟨4 + 1 + k, by omega⟩)
  have hpres : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 →
      (∀ l : Fin d, multiLimb r d dst l ≠ j) →
      (z4.set (rMultiSizeReg r d) (x.frontier + 1)).regs (Fin.castAdd 1 j) =
        u3.regs (Fin.castAdd 1 j) := by
    intro j hj hnd
    rw [RData.set_regs, Function.update_of_ne (fun h => by
          have : j.val = multiRegs r d := congrArg Fin.val h
          dsimp only [multiRegs, multiScratchCount] at this; omega),
      RData.set_regs, Function.update_of_ne (fun h => by
          have : j.val = r * d + 4 := congrArg Fin.val h; omega),
      RData.extend_regs_apply (Fin.castAdd_injective _ _)]
    change cb.regs j = u3.regs (Fin.castAdd 1 j)
    rw [hcbfr j hnd, Data.comap_regs,
      show z2.toData.regs (Fin.castAdd 1 j) = z1.regs (Fin.castAdd 1 j) from
        RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
          have : r * d + 4 + k.val = j.val := congrArg Fin.val hk; omega]
    exact (Function.update_of_ne (fun h => by
      have : j.val = r * d + 8 := congrArg Fin.val h; omega) _ _).trans (hne12 _ (.inl hj))
  have hndBW : ∀ (j : Fin (multiRegs r d)), r * d ≤ j.val → ∀ l, multiLimb r d dst l ≠ j := by
    intro j hj l hl
    have := Nat.mul_le_mul_right d dst.isLt; rw [Nat.add_one_mul] at this
    have : dst.val * d + l.val = j.val := congrArg Fin.val hl; omega
  have hz2b : z2.Bounded w₂ :=
    (rdata_bounded_of_data (x := (⟨sp.regs, sp.mem, z1.frontier⟩ : RData (d + 5)))
      (hsp.bounded (hz1b.1.comap fS)) hz1b.frontier_fits
      fun a ha => (congrFun hspm a).trans (hz1b.zero_above ha)).extend hfS hz1b
  have hz3b : z3.Bounded w₂ :=
    (rdata_bounded_of_data (x := (⟨cb.regs, cb.mem, z2.frontier⟩ : RData (multiRegs r d)))
      (hcb.bounded (hz2b.1.comap _)) hz2b.frontier_fits
      fun a ha => (congrFun hcbm a).trans (hz2b.zero_above ha)).extend
      (Fin.castAdd_injective _ _) hz2b
  have hyb : (z4.set (rMultiSizeReg r d) (x.frontier + 1)).Bounded w₂ :=
    (hz3b.set (fits_one (by omega))).set hfitS_w₂
  have hdem := demonicGrow_update (fun a ha => hrel.src_bounded.zero_above ha) hnv
  refine ⟨_, hp _ hdem, ⟨hrel.src_bounded.grow hfitS hdem, hyb,
    ⟨hyb.1.comap _, fun i => by by_cases hi : i = dst <;> simp [hi, hfitS.of_le (Nat.le_succ _),
        hrel.src_bounded.regs_fits],
      (hpres _ (by simp [d]) (hndBW _ (by simp [d]))).trans hru.data_rel.base_eq,
      (hpres _ (by simp [d]) (hndBW _ (by simp [d]))).trans hru.data_rel.width_eq,
      fun i => ?_, fun i => ?_, by
        have hm : (z4.set (rMultiSizeReg r d) (x.frontier + 1)).mem = gz.mem := hcbm.trans hspm
        change PackedMem base (x.frontier + 1) w₁ w₂ (Function.update x.mem x.frontier nv)
          (z4.set (rMultiSizeReg r d) (x.frontier + 1)).mem
        rw [hm]; exact hpack⟩,
    hgzfr, Function.update_self _ _ _⟩, fun a ha =>
      (congrFun (hcbm.trans hspm) a).trans (hgzm a ha)⟩
  · by_cases hi : i = dst
    · subst hi; exact bounded_of_map_eq hmap_dst hspb
    · intro a ha; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      have hlt : i.val * d + k.val < r * d := by
        have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
      change (z4.set (rMultiSizeReg r d) (x.frontier +
        1)).regs (Fin.castAdd 1 (multiLimb r d i k)) <
        radix w₂
      rw [hpres _ (by simp; omega) fun l hl => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
        · have := Nat.mul_le_mul_right d h; rw [Nat.add_one_mul] at this
          have : i.val * d + k.val = dst.val * d + l.val := congrArg Fin.val hl.symm; omega
        · have := Nat.mul_le_mul_right d h; rw [Nat.add_one_mul] at this
          have : dst.val * d + l.val = i.val * d + k.val := congrArg Fin.val hl; omega]
      exact hru.data_rel.limbs_bounded i _ ha
  · by_cases hi : i = dst
    · subst hi
      simpa [fS, flatScratchEmbed, rMultiResizeMap, z1, hmod] using
        (value_of_map_eq hmap_dst).trans hspval
    · simpa [hi] using (value_congr fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * d + k.val < r * d := by
          have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
        exact hpres _ (by dsimp only [d] at hlt ⊢; omega) fun l hl => by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
          · have := Nat.mul_le_mul_right d h; rw [Nat.add_one_mul] at this
            have hv : i.val * d + k.val = dst.val * d + l.val := congrArg Fin.val hl.symm
            dsimp only [d] at this hv; omega
          · have := Nat.mul_le_mul_right d h; rw [Nat.add_one_mul] at this
            have hv : dst.val * d + l.val = i.val * d + k.val := congrArg Fin.val hl
            dsimp only [d] at this hv; omega).trans
        (hru.data_rel.reg_eq i)

private theorem compileRCodeMulti_exec_aux {isExact : Bool} {C r base S_peak w₁ w₂ maxBits T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitS_peak : Fits w₂ S_peak)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {P : RData r → Prop}
    (hbits : rMaxConstBits c ≤ maxBits)
    (hrand : ∀ (_d _s : Fin r) (x : RData r) (t : RData (rMultiRegs r (3 * C)))
      (_Q : RData r → Prop), IsRandFreeR c → False →
      RMultiRel r (3 * C) base w₁ w₂ x t → x.frontier ≤ S_peak → True)
    (hrandExec : ∀ (d s : Fin r) (x : RData r) (t : RData (rMultiRegs r (3 * C))) (Q : RData r →
      Prop),
      ¬IsRandFreeR c →
      RMultiRel r (3 * C) base w₁ w₂ x t → x.frontier ≤ S_peak →
      Fits w₁ (x.regs s) → (∀ v ≤ x.regs s, Q (x.set d v)) →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRand d s) t
        (multiStepFactor C maxBits)
        fun y => ∃ x', Q x' ∧ RMultiRel r (3 * C) base w₁ w₂ x' y ∧ ∀ a < base, y.mem a = t.mem a)
    (h : RDemonicExec w₁ S_peak c src T P) :
    let d := 3 * C
    let K := multiStepFactor C maxBits
    let Lp := base + packedWords S_peak w₁ w₂
    let cc := compileRCodeMultiWithRand isExact C compileRand
    (∀ tgt, RMultiRel r d base w₁ w₂ src tgt →
      RDemonicExec w₂ Lp (cc c) tgt (K * T) fun y =>
        ∃ src', P src' ∧ RMultiRel r d base w₁ w₂ src' y ∧ ∀ a < base, y.mem a = tgt.mem a) ∧
    (∀ t body, c = .loop t body → ∀ tgt, RMultiRel r d base w₁ w₂ src tgt →
      tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 →
      (tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds src.toData) →
      ∃ m, m + (6 * d + 5) ≤ K * T ∧
        RDemonicExec w₂ Lp (.loop (.eq (Fin.castAdd 1 (multiCondReg r d))
            (Fin.castAdd 1 (multiOneReg r d)))
          (.seq (cc body) ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))) tgt m
          fun y => ∃ src', P src' ∧ RMultiRel r d base w₁ w₂ src' y ∧ ∀ a < base, y.mem a =
            tgt.mem a) ∧
    (∀ t body, c = .loopUntil t body → ∀ tgt, RMultiRel r d base w₁ w₂ src tgt →
      tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 →
      (tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds src.toData) →
      ∃ m, m + (6 * d + 5) ≤ K * T ∧
        RDemonicExec w₂ Lp (.loopUntil (.eq (Fin.castAdd 1 (multiCondReg r d))
            (Fin.castAdd 1 (multiOneReg r d)))
          (.seq (cc body) ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))) tgt m
          fun y => ∃ src', P src' ∧ RMultiRel r d base w₁ w₂ src' y ∧ ∀ a < base, y.mem a =
            tgt.mem a) := by
  let d := 3 * C
  let K := multiStepFactor C maxBits
  let Lp := base + packedWords S_peak w₁ w₂
  have hKc : 6 * d + 7 ≤ K := by
    dsimp only [K, multiStepFactor, divModSteps, d]; rw [Nat.add_mul, Nat.mul_add]; omega
  have hleLp : ∀ S, S ≤ S_peak → base + packedWords S w₁ w₂ ≤ Lp := fun S hS =>
    Nat.add_le_add_left (packedWords_mono hS le_rfl) base
  have hcondStep : ∀ (t : Cond r) (x : RData r) (u : RData (rMultiRegs r d)),
      x.frontier ≤ S_peak → RMultiRel r d base w₁ w₂ x u →
      RDemonicExec w₂ Lp ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)) u
        (6 * d + 5) fun v => RMultiRel r d base w₁ w₂ x v ∧ v.mem = u.mem ∧
          v.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
          (v.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x.toData) := by
    intro t x u hL hru
    obtain ⟨v, hv, hrv, hvm, hv1, hviff⟩ := compileCondMulti_execBounded (L := 0) hw₂ t hru.data_rel
    refine ((RDemonicExec.of_execBounded (hru.frontier_eq ▸ hleLp _ hL) (Nat.zero_le _)
      hv).rename_eq
      (Fin.castAdd_injective _ _)).mono le_rfl fun w hw => ?_
    subst hw
    have hwb : (RData.extend (Fin.castAdd 1) ⟨v.regs, v.mem, u.frontier⟩ u).Bounded w₂ :=
      (rdata_bounded_of_data (x := (⟨v.regs, v.mem, u.frontier⟩ : RData (multiRegs r d)))
        hrv.tgt_bounded hru.tgt_bounded.frontier_fits
        fun a ha => (congrFun hvm a).trans (hru.tgt_bounded.zero_above ha)).extend
        (Fin.castAdd_injective _ _) hru.tgt_bounded
    exact ⟨⟨hru.src_bounded, hwb, by
      change MultiRel r d base x.frontier w₁ w₂ x.toData
        ((RData.extend (Fin.castAdd 1) (⟨v.regs, v.mem,
          u.frontier⟩ : RData (multiRegs r d)) u).toData.comap
          (Fin.castAdd 1))
      rw [RData.toData_extend]
      have hce := Data.comap_extend (Fin.castAdd_injective (multiRegs r d) 1) v u.toData
      exact hce.symm ▸ hrv,
      hru.frontier_eq, (RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
        have := k.isLt; have : k.val = multiRegs r d :=
          congrArg Fin.val hk; omega).trans hru.size_eq⟩,
      hvm, (RData.extend_regs_apply (Fin.castAdd_injective _ _) _ _ _).trans hv1,
      by rwa [RData.extend_regs_apply (Fin.castAdd_injective _ _)]⟩
  induction h with
  | skip hL hp =>
    exact ⟨fun tgt hr =>
      .skip (hr.frontier_eq ▸ hleLp _ hL) ⟨_, hp, hr, fun _ _ => rfl⟩, nofun, nofun⟩
  | @op o x x' Q hL he hp =>
    refine ⟨fun tgt hr => ?_, nofun, nofun⟩
    obtain ⟨hb, hop, hfr⟩ := evalResizable_to_op he
    have hfp := hleLp _ hL
    have hbm : maxConstBits (.op o) ≤ maxBits := by cases o <;> exact hbits
    obtain ⟨yd, hyd, hryd, hmem⟩ := compileOpMulti_execBounded hw₂ hC (le_trans hfp hfitEnd.le)
      hbm hr.data_rel hb hop
    refine ((RDemonicExec.of_execBounded (x := tgt.comap (Fin.castAdd 1))
      (hr.frontier_eq ▸ hfp) (le_of_eq hr.frontier_eq.symm) hyd).rename_eq
      (Fin.castAdd_injective _ _)).mono (by omega) fun y hy => ?_
    subst hy
    refine ⟨x', hp, ⟨hr.src_bounded.evalResizable he,
      rdata_bounded_of_data (hryd.tgt_bounded.extend (Fin.castAdd_injective _ _) hr.tgt_bounded.1)
        hr.tgt_bounded.frontier_fits (fun a ha => by
          obtain ⟨_, _, hydx⟩ := hyd
          exact (hydx.mem_eq_of_ge (hr.frontier_eq ▸ ha)).trans (hr.tgt_bounded.zero_above ha)),
      by rw [RData.toData_extend, Data.comap_extend (Fin.castAdd_injective _ _), hfr]; exact hryd,
      hr.frontier_eq.trans (by rw [hfr]),
      (by
        change (RData.extend (Fin.castAdd 1) (⟨yd.regs, yd.mem,
          tgt.frontier⟩ : RData (multiRegs r d)) tgt).regs
          (rMultiSizeReg r d) = x'.frontier
        rw [RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
          have hlt := k.isLt; have hv : k.val = multiRegs r d := congrArg Fin.val hk; omega,
          hr.size_eq, hfr])⟩,
      fun a ha => hmem a ha⟩
  | @grow dst x Q hL hfitS hp =>
    refine ⟨fun tgt hr => ?_, nofun, nofun⟩
    simpa only [compileRCodeMultiWithRand, Nat.mul_one] using
      compileRCodeMulti_grow_exec dst hw₂ hC (hfitS_peak.of_le hL) hfitEnd hL hfitS hr hp maxBits
  | @shrink x Q hL hpos hp =>
    refine ⟨fun tgt hr => ?_, nofun, nofun⟩
    obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (show x.frontier ≠ 0 by omega)
    have hfp := hleLp _ hL
    obtain ⟨hsu, hru, hu0, hu9, hu10⟩ := rMultiSetupResize_exec hr (hr.frontier_eq ▸ hfp)
    have hsh :=
      (rdemonic_mono_peak (hS ▸ hfp) (shrinkWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9
      (hu10.trans hS) (hru.frontier_eq.trans (by rw [hS])) (hS ▸ hru.data_rel.packed))).rename
      (rMultiResizeMap_injective r d)
    have hdelta : packedWords (S + 1) w₁ w₂ ≤ packedWords S w₁ w₂ + C := packedWords_succ_le hC
    have hstep := rMultiStep_ge C maxBits
    refine (hsu.seq_eq (hsh.seq fun z ⟨gz, ⟨hgzb, hgzfr, _, _, _, hpack, hgzm⟩, hz⟩ => ?_)).mono
      (by change 3 + (4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 55 + (1 + 1)) ≤ K * 1
          dsimp only [K, d] at hstep ⊢; omega) fun _ h => h
    subst hz
    set u3 := _
    let z0 := gz.extend (rMultiResizeMap r d) u3
    have hz0b := hgzb.extend (rMultiResizeMap_injective r d) hru.tgt_bounded
    have hne : ∀ j : Fin (rMultiRegs r d), j.val < r * d + 2 ∨ j.val = multiRegs r d →
        z0.regs j = u3.regs j := fun j hj => RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
      have := k.isLt; have hv : r * d + 4 + k.val = j.val := congrArg Fin.val hk
      dsimp only [multiRegs, multiScratchCount] at hj; omega
    have hsz : z0.regs (rMultiSizeReg r d) = S + 1 :=
      ((hne _ (.inr rfl)).trans hru.size_eq).trans hS
    have hzfp : z0.frontier ≤ Lp := hgzfr ▸ hleLp S (by omega)
    have hc1 := RDemonicExec.const (B := .exact) (w := w₂) (d := rMultiResizeMap r d 0) (v := 1)
      (x := z0) hzfp (fits_one (by omega))
    let z1 := z0.set (rMultiResizeMap r d 0) 1
    have hne_sz0 : rMultiSizeReg r d ≠ rMultiResizeMap r d 0 := fun h => by
      have : multiRegs r d = r * d + 4 := congrArg Fin.val h
      dsimp only [multiRegs, multiScratchCount] at this; omega
    have hc2 := RDemonicExec.exactBin (f := .sub) (d := rMultiSizeReg r d) (i := rMultiSizeReg r d)
      (j := rMultiResizeMap r d 0) (w := w₂) (x := z1) hzfp (v := S)
      (by simp [BinOp.evalExact, z1, hne_sz0, hsz]) (hfitS_peak.of_le (by omega))
    refine hc1.seq_eq (hc2.mono le_rfl fun y hy => ?_)
    subst hy
    have hpack' : PackedMem base S w₁ w₂ (clear x.mem S 1) gz.mem :=
      packedMem_congr_src hpack fun a ha => by
        simp only [clear]; rw [ite_eq_right (by omega)]; rfl
    have hyb : (z1.set (rMultiSizeReg r d) S).Bounded w₂ :=
      (hz0b.set (i := rMultiResizeMap r d 0) (v := 1) (fits_one (by omega))).set
        (i := rMultiSizeReg r d) (v := S) (hfitS_peak.of_le (by omega))
    have hlo : ∀ k : Fin (multiRegs r d), k.val < r * d + 2 →
        (z1.set (rMultiSizeReg r d) S).regs (Fin.castAdd 1 k) = u3.regs (Fin.castAdd 1 k) :=
          fun k hk => by
      rw [RData.set_regs, Function.update_of_ne (fun h => by
            have : k.val = multiRegs r d := congrArg Fin.val h
            dsimp only [multiRegs, multiScratchCount] at this; omega),
        RData.set_regs, Function.update_of_ne (fun h => by
            have : k.val = r * d + 4 := congrArg Fin.val h; omega)]
      exact hne _ (.inl hk)
    refine ⟨_, hp, ⟨hr.src_bounded.shrink hpos, hyb,
      ⟨hyb.1.comap _, hr.data_rel.src_regs_lt,
        (hlo _ (by simp [d])).trans hru.data_rel.base_eq,
        (hlo _ (by simp [d])).trans hru.data_rel.width_eq,
        fun i a ha => by
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
          have hlt : i.val * d + k.val < r * d := by
            have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
          change (z1.set (rMultiSizeReg r d) S).regs (Fin.castAdd 1 (multiLimb r d i k)) < radix w₂
          rw [hlo _ (by dsimp only [d] at hlt ⊢; omega)]
          exact hru.data_rel.limbs_bounded i _ ha,
        fun i => (value_congr fun a ha => by
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
          have hlt : i.val * d + k.val < r * d := by
            have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
          exact hlo _ (by dsimp only [d] at hlt ⊢; omega)).trans
          (hru.data_rel.reg_eq i),
        by
          have hfr' : x.frontier - 1 = S := by omega
          rw [hfr']; exact hpack'⟩,
      by
        have hfr' : x.frontier - 1 = S := by omega
        rw [hfr']; exact hgzfr,
      by
        have hfr' : x.frontier - 1 = S := by omega
        rw [hfr']; exact Function.update_self _ _ _⟩, fun a ha => hgzm a ha⟩
  | rand hL hfit hp =>
    exact ⟨fun tgt hr => (hrandExec _ _ _ _ _ (by simp [IsRandFreeR]) hr hL hfit hp).mono
      (by omega) fun _ h => h, nofun, nofun⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun tgt hr => ((ih₁ hbits.1 (fun _ _ _ _ _ _ hf => hf.elim)
      (fun d s x t Q hn => hrandExec d s x t Q fun h =>
        hn h.1)).1 tgt hr).seq (fun u ⟨x₁, hq, hru, hm₁⟩ =>
      ((ih₂ x₁ hq hbits.2 (fun _ _ _ _ _ _ hf => hf.elim)
        (fun d s x t Q hn => hrandExec d s x t Q fun h => hn h.2)).1 u hru).mono le_rfl
        fun y ⟨x₂, hp, hry, hm₂⟩ => ⟨x₂, hp, hry, fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩)
      |>.mono (by rw [Nat.mul_add]) fun _ h => h, nofun, nofun⟩
  | @branch_pos t pos neg x _ Q hc hpos ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    have hL : x.frontier ≤ S_peak := rdemonic_frontier_le hpos
    refine ⟨fun tgt hr => ((hcondStep t x tgt hL hr).seq (fun u ⟨hru, hmu, h1, hiff⟩ =>
      (RDemonicExec.branch_pos (by
          change u.regs (Fin.castAdd 1 (multiCondReg r d)) =
            u.regs (Fin.castAdd 1 (multiOneReg r d))
          rw [h1, hiff.mpr hc])
        ((ih hbits.1 (fun _ _ _ _ _ _ hf => hf.elim)
          (fun d s x t Q hn => hrandExec d s x t Q fun h => hn h.1)).1 u hru)).mono
        le_rfl fun y ⟨x', hp, hry, hmy⟩ =>
          ⟨x', hp, hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩))
      |>.mono (by rw [Nat.mul_add, Nat.mul_one]; dsimp only [K, d] at hKc ⊢; omega) fun _ h =>
        h, nofun, nofun⟩
  | @branch_neg t pos neg x _ Q hc hneg ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    have hL : x.frontier ≤ S_peak := rdemonic_frontier_le hneg
    refine ⟨fun tgt hr => ((hcondStep t x tgt hL hr).seq (fun u ⟨hru, hmu, h1, hiff⟩ =>
      (RDemonicExec.branch_neg (by
          change u.regs (Fin.castAdd 1 (multiCondReg r d)) ≠
            u.regs (Fin.castAdd 1 (multiOneReg r d))
          rw [h1]; exact mt hiff.mp hc)
        ((ih hbits.2 (fun _ _ _ _ _ _ hf => hf.elim)
          (fun d s x t Q hn => hrandExec d s x t Q fun h => hn h.2)).1 u hru)).mono
        le_rfl fun y ⟨x', hp, hry, hmy⟩ =>
          ⟨x', hp, hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩))
      |>.mono (by rw [Nat.mul_add]; dsimp only [K, d] at hKc ⊢; omega) fun _ h => h, nofun, nofun⟩
  | @loop_exit t body x Q hL hc hp =>
    have hinner : ∀ tgt, RMultiRel r d base w₁ w₂ x tgt →
        tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 →
        (tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x.toData) →
        ∃ m, m + (6 * d + 5) ≤ K * 2 ∧
          RDemonicExec w₂ Lp (.loop (.eq (Fin.castAdd 1 (multiCondReg r d))
              (Fin.castAdd 1 (multiOneReg r d)))
            (.seq (compileRCodeMultiWithRand isExact C compileRand body)
              ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))) tgt m
            fun y => ∃ src', Q src' ∧ RMultiRel r d base w₁ w₂ src' y ∧
              ∀ a < base, y.mem a = tgt.mem a :=
      fun tgt hr h1 hiff => ⟨2, by dsimp only [K, d] at hKc ⊢; omega,
        RDemonicExec.loop_exit (hr.frontier_eq ▸ hleLp _ hL)
          (by change tgt.regs _ ≠ tgt.regs _; rw [h1]; exact mt hiff.mp hc) ⟨x, hp, hr, fun _ _ =>
            rfl⟩⟩
    exact ⟨fun tgt hr => ((hcondStep t x tgt hL hr).seq fun u ⟨hru, hmu, h1, hiff⟩ =>
      let ⟨m, hm, he⟩ := hinner u hru h1 hiff
      he.mono (show m ≤ K * 2 - (6 * d + 5) by omega) fun y ⟨x', hp, hry, hmy⟩ =>
        ⟨x', hp, hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩).mono
      (by dsimp only [K, d] at hKc ⊢; omega) fun _ h => h,
      fun _ _ h => by cases h; exact hinner, nofun⟩
  | @loop_iter t body x T₁ T₂ Q R hc hb hl ihb ihl =>
    simp only [rMaxConstBits] at hbits
    have hinner : ∀ tgt, RMultiRel r d base w₁ w₂ x tgt →
        tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 →
        (tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x.toData) →
        ∃ m, m + (6 * d + 5) ≤ K * (T₁ + 2 + T₂) ∧
          RDemonicExec w₂ Lp (.loop (.eq (Fin.castAdd 1 (multiCondReg r d))
              (Fin.castAdd 1 (multiOneReg r d)))
            (.seq (compileRCodeMultiWithRand isExact C compileRand body)
              ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))) tgt m
            fun y => ∃ src', R src' ∧ RMultiRel r d base w₁ w₂ src' y ∧
              ∀ a < base, y.mem a = tgt.mem a := by
      intro tgt hr h1 hiff
      let Mid : RData (rMultiRegs r d) → Prop := fun v =>
        ∃ x₁, Q x₁ ∧ RMultiRel r d base w₁ w₂ x₁ v ∧ (∀ a < base, v.mem a = tgt.mem a) ∧
          v.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
          (v.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x₁.toData)
      have hhc : Cond.Holds (.eq (Fin.castAdd 1 (multiCondReg r d))
          (Fin.castAdd 1 (multiOneReg r d))) tgt.toData := by
        change tgt.regs _ = tgt.regs _; rw [h1, hiff.mpr hc]
      have hstep : RDemonicExec w₂ Lp
          (.seq (compileRCodeMultiWithRand isExact C compileRand body)
            ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))
          tgt (K * T₁ + (6 * d + 5)) Mid :=
        ((ihb hbits hrand hrandExec).1 tgt hr).seq fun u ⟨x₁, hq, hru, hmu⟩ =>
          (hcondStep t x₁ u (rdemonic_frontier_le (hl x₁ hq)) hru).mono le_rfl
            fun v ⟨hrv, hmv, hv1, hviff⟩ =>
              ⟨x₁, hq, hrv, fun a ha => (congrFun hmv a).trans (hmu a ha), hv1, hviff⟩
      cases hT2 : T₂ with
      | zero =>
        refine ⟨K * T₁ + (6 * d + 5) + 2 + 0, by
          rw [Nat.mul_add, Nat.mul_add]; dsimp only [K, d] at hKc ⊢; omega,
          RDemonicExec.loop_iter hhc hstep fun v ⟨x₁, hq, _⟩ =>
            (Nat.not_lt_zero _ (rdemonic_loop_pos (hT2 ▸ hl x₁ hq))).elim⟩
      | succ k =>
        subst hT2
        have hk1 : K * (k + 1) = K * k + K := by rw [Nat.mul_add, Nat.mul_one]
        have htot : K * (T₁ + 2 + (k + 1)) = K * T₁ + K * 2 + (K * k + K) := by
          rw [Nat.mul_add, Nat.mul_add, hk1]
        refine ⟨K * T₁ + (6 * d + 5) + 2 + (K * (k + 1) - (6 * d + 5)), by
          rw [htot, hk1]; omega,
          RDemonicExec.loop_iter hhc hstep fun v ⟨x₁, hq, hrv, hmv, hv1, hviff⟩ =>
            let ⟨m₂, hm₂, he₂⟩ := (ihl x₁ hq hbits hrand hrandExec).2.1 _ _ rfl v hrv hv1 hviff
            he₂.mono (by dsimp only [K, d] at hm₂ ⊢; omega) fun y ⟨x₂, hp, hry, hmy⟩ =>
              ⟨x₂, hp, hry, fun a ha => (hmy a ha).trans (hmv a ha)⟩⟩
    exact ⟨fun tgt hr => ((hcondStep t x tgt (rdemonic_frontier_le hb) hr).seq
      fun u ⟨hru, hmu, h1, hiff⟩ =>
        let ⟨m, hm, he⟩ := hinner u hru h1 hiff
        he.mono (show m ≤ K * (T₁ + 2 + T₂) - (6 * d + 5) by omega) fun y ⟨x', hp, hry, hmy⟩ =>
          ⟨x', hp, hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩).mono
      (by rw [Nat.mul_add, Nat.mul_add]; dsimp only [K, d] at hKc ⊢; omega) fun _ h => h,
      fun _ _ h => by cases h; exact hinner, nofun⟩
  | @loopUntil_exit t body x Q hL hc hp =>
    have hinner : ∀ tgt, RMultiRel r d base w₁ w₂ x tgt →
        tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 →
        (tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x.toData) →
        ∃ m, m + (6 * d + 5) ≤ K * 1 ∧
          RDemonicExec w₂ Lp (.loopUntil (.eq (Fin.castAdd 1 (multiCondReg r d))
              (Fin.castAdd 1 (multiOneReg r d)))
            (.seq (compileRCodeMultiWithRand isExact C compileRand body)
              ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))) tgt m
            fun y => ∃ src', Q src' ∧ RMultiRel r d base w₁ w₂ src' y ∧
              ∀ a < base, y.mem a = tgt.mem a :=
      fun tgt hr h1 hiff => ⟨1, by dsimp only [K, d] at hKc ⊢; omega,
        RDemonicExec.loopUntil_exit (hr.frontier_eq ▸ hleLp _ hL)
          (by change tgt.regs _ = tgt.regs _; rw [h1, hiff.mpr hc]) ⟨x, hp, hr, fun _ _ => rfl⟩⟩
    exact ⟨fun tgt hr => ((hcondStep t x tgt hL hr).seq fun u ⟨hru, hmu, h1, hiff⟩ =>
      let ⟨m, hm, he⟩ := hinner u hru h1 hiff
      he.mono (show m ≤ K * 1 - (6 * d + 5) by omega) fun y ⟨x', hp, hry, hmy⟩ =>
        ⟨x', hp, hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩).mono
      (by dsimp only [K, d] at hKc ⊢; omega) fun _ h => h,
      nofun, fun _ _ h => by cases h; exact hinner⟩
  | @loopUntil_iter t body x T₁ T₂ Q R hc hb hl ihb ihl =>
    simp only [rMaxConstBits] at hbits
    have hinner : ∀ tgt, RMultiRel r d base w₁ w₂ x tgt →
        tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 →
        (tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x.toData) →
        ∃ m, m + (6 * d + 5) ≤ K * (T₁ + 2 + T₂) ∧
          RDemonicExec w₂ Lp (.loopUntil (.eq (Fin.castAdd 1 (multiCondReg r d))
              (Fin.castAdd 1 (multiOneReg r d)))
            (.seq (compileRCodeMultiWithRand isExact C compileRand body)
              ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))) tgt m
            fun y => ∃ src', R src' ∧ RMultiRel r d base w₁ w₂ src' y ∧
              ∀ a < base, y.mem a = tgt.mem a := by
      intro tgt hr h1 hiff
      let Mid : RData (rMultiRegs r d) → Prop := fun v =>
        ∃ x₁, Q x₁ ∧ RMultiRel r d base w₁ w₂ x₁ v ∧ (∀ a < base, v.mem a = tgt.mem a) ∧
          v.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
          (v.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x₁.toData)
      have hhc : ¬ Cond.Holds (.eq (Fin.castAdd 1 (multiCondReg r d))
          (Fin.castAdd 1 (multiOneReg r d))) tgt.toData := by
        change tgt.regs _ ≠ tgt.regs _; rw [h1]; exact mt hiff.mp hc
      have hstep : RDemonicExec w₂ Lp
          (.seq (compileRCodeMultiWithRand isExact C compileRand body)
            ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)))
          tgt (K * T₁ + (6 * d + 5)) Mid :=
        ((ihb hbits hrand hrandExec).1 tgt hr).seq fun u ⟨x₁, hq, hru, hmu⟩ =>
          (hcondStep t x₁ u (rdemonic_frontier_le (hl x₁ hq)) hru).mono le_rfl
            fun v ⟨hrv, hmv, hv1, hviff⟩ =>
              ⟨x₁, hq, hrv, fun a ha => (congrFun hmv a).trans (hmu a ha), hv1, hviff⟩
      cases hT2 : T₂ with
      | zero =>
        refine ⟨K * T₁ + (6 * d + 5) + 2 + 0, by
          rw [Nat.mul_add, Nat.mul_add]; dsimp only [K, d] at hKc ⊢; omega,
          RDemonicExec.loopUntil_iter hhc hstep fun v ⟨x₁, hq, _⟩ =>
            (Nat.not_lt_zero _ (rdemonic_loopUntil_pos (hT2 ▸ hl x₁ hq))).elim⟩
      | succ k =>
        subst hT2
        have hk1 : K * (k + 1) = K * k + K := by rw [Nat.mul_add, Nat.mul_one]
        have htot : K * (T₁ + 2 + (k + 1)) = K * T₁ + K * 2 + (K * k + K) := by
          rw [Nat.mul_add, Nat.mul_add, hk1]
        refine ⟨K * T₁ + (6 * d + 5) + 2 + (K * (k + 1) - (6 * d + 5)), by
          rw [htot, hk1]; omega,
          RDemonicExec.loopUntil_iter hhc hstep fun v ⟨x₁, hq, hrv, hmv, hv1, hviff⟩ =>
            let ⟨m₂, hm₂, he₂⟩ := (ihl x₁ hq hbits hrand hrandExec).2.2 _ _ rfl v hrv hv1 hviff
            he₂.mono (by dsimp only [K, d] at hm₂ ⊢; omega) fun y ⟨x₂, hp, hry, hmy⟩ =>
              ⟨x₂, hp, hry, fun a ha => (hmy a ha).trans (hmv a ha)⟩⟩
    exact ⟨fun tgt hr => ((hcondStep t x tgt (rdemonic_frontier_le hb) hr).seq
      fun u ⟨hru, hmu, h1, hiff⟩ =>
        let ⟨m, hm, he⟩ := hinner u hru h1 hiff
        he.mono (show m ≤ K * (T₁ + 2 + T₂) - (6 * d + 5) by omega) fun y ⟨x', hp, hry, hmy⟩ =>
          ⟨x', hp, hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩).mono
      (by rw [Nat.mul_add, Nat.mul_add]; dsimp only [K, d] at hKc ⊢; omega) fun _ h => h,
      nofun, fun _ _ h => by cases h; exact hinner⟩
  | @mono c x T₁ T₂ Q R _ hT hPQ ih =>
    have hmul : K * T₁ ≤ K * T₂ := Nat.mul_le_mul_left K hT
    exact ⟨fun tgt hr => ((ih hbits hrand hrandExec).1 tgt hr).mono hmul fun _ ⟨x', hq, hrx, hm⟩ =>
        ⟨x', hPQ x' hq, hrx, hm⟩,
      fun t body heq tgt hr h1 hiff =>
        let ⟨m, hm, he⟩ := (ih hbits hrand hrandExec).2.1 t body heq tgt hr h1 hiff
        ⟨m, le_trans hm hmul, he.mono le_rfl fun _ ⟨x', hq, hrx, hmem⟩ =>
          ⟨x', hPQ x' hq, hrx, hmem⟩⟩,
      fun t body heq tgt hr h1 hiff =>
        let ⟨m, hm, he⟩ := (ih hbits hrand hrandExec).2.2 t body heq tgt hr h1 hiff
        ⟨m, le_trans hm hmul, he.mono le_rfl fun _ ⟨x', hq, hrx, hmem⟩ =>
          ⟨x', hPQ x' hq, hrx, hmem⟩⟩⟩

/-- Demonic frontier-bounded simulation of `compileRCodeMultiWithRand` for `2 ≤ w₂` and
`w₁ ≤ C * w₂`, preserving exact live frontier `base + packedWords src'.frontier w₁ w₂` and peak
frontier `base + packedWords S_peak w₁ w₂`. -/
theorem compileRCodeMultiWithRand_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitS_peak : Fits w₂ S_peak)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rMultiRegs r (3 * C))}
    {P : RData r → Prop}
    (hrand : ∀ d s x t (Q : RData r → Prop), RMultiRel r (3 * C) base w₁ w₂ x t → x.frontier ≤
      S_peak →
      Fits w₁ (x.regs s) → (∀ v ≤ x.regs s, Q (x.set d v)) →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRand d s) t
        (multiStepFactor C (rMaxConstBits c))
        fun y => ∃ x', Q x' ∧ RMultiRel r (3 * C) base w₁ w₂ x' y ∧ ∀ a < base, y.mem a = t.mem a)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src tgt) (h : RDemonicExec w₁ S_peak c src T P) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (compileRCodeMultiWithRand isExact C compileRand c) tgt
      (multiStepFactor C (rMaxConstBits c) * T)
      fun y => ∃ src', P src' ∧ RMultiRel r (3 * C) base w₁ w₂ src' y ∧
        ∀ addr < base, y.mem addr = tgt.mem addr :=
  (compileRCodeMulti_exec_aux compileRand hw₂ hC hfitS_peak hfitEnd le_rfl
    (fun _ _ _ _ _ _ hf => hf.elim) (fun d s x t Q _ => hrand d s x t Q) h).1 tgt hrel

/-- Deterministic specialization of `compileRCodeMultiWithRand_exec` for rand-free `RCode`. -/
theorem compileRCodeMulti_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitS_peak : Fits w₂ S_peak)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} (hrf : IsRandFreeR c) {src : RData r}
    {tgt : RData (rMultiRegs r (3 * C))} {P : RData r → Prop}
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src tgt) (h : RDemonicExec w₁ S_peak c src T P) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRCodeMulti isExact C c) tgt
      (multiStepFactor C (rMaxConstBits c) * T)
      fun y => ∃ src', P src' ∧ RMultiRel r (3 * C) base w₁ w₂ src' y ∧
        ∀ addr < base, y.mem addr = tgt.mem addr :=
  (compileRCodeMulti_exec_aux (fun _ _ => .rand _ _) hw₂ hC hfitS_peak hfitEnd le_rfl
    (fun _ _ _ _ _ _ hf => hf.elim) (fun _ _ _ _ _ hn => (hn hrf).elim) h).1 tgt hrel

/-- Runtime-dispatched bidirectional resizable compiler accepting custom `RCode.rand` handlers.
Register layout appends one frontier register `S` and two single-path resize scratch lanes after
`bidirRegs r C`. -/
abbrev rBidirRegs (r C : ℕ) : ℕ := bidirRegs r C + 3

/-- Injective map embedding `rMultiRegs r (3 * C)` into `rBidirRegs r C`, sharing the logical
frontier slot at index `bidirRegs r C`. -/
abbrev rBidirMultiMap (r C : ℕ) (k : Fin (rMultiRegs r (3 * C))) : Fin (rBidirRegs r C) :=
  if hk : k.val < multiRegs r (3 * C) then ⟨k.val, by dsimp [rBidirRegs, bidirRegs]; omega⟩
  else ⟨bidirRegs r C, by dsimp [rBidirRegs]; omega⟩

/-- Injective map embedding `rSingleRegs r` into `rBidirRegs r C`, reusing `bidirSingleMap r C`
and placing the frontier slot and two resize scratch lanes at the top three indices. -/
private abbrev rBidirSingleMap (r C : ℕ) (k : Fin (rSingleRegs r)) : Fin (rBidirRegs r C) :=
  if hk : k.val < singleRegs r then Fin.castAdd 3 (bidirSingleMap r C ⟨k.val, hk⟩)
  else ⟨bidirRegs r C + (k.val - singleRegs r), by
    have := k.isLt; dsimp only [rSingleRegs, rBidirRegs] at this ⊢; omega⟩

private theorem rBidirMultiMap_injective (r C : ℕ) : Function.Injective (rBidirMultiMap r C) := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := a.isLt; have hb := b.isLt; dsimp only [rMultiRegs] at ha hb
  unfold rBidirMultiMap at hv
  split_ifs at hv <;> dsimp only [bidirRegs] at hv <;> exact Fin.ext (by omega)

private theorem rBidirSingleMap_injective (r C : ℕ) : Function.Injective (rBidirSingleMap r C) := by
  intro a b h
  have ha := a.isLt; have hb := b.isLt; dsimp only [rSingleRegs] at ha hb
  unfold rBidirSingleMap at h
  split_ifs at h with h1 h2 h2
  · have h :=
      congrArg Fin.val (bidirSingleMap_injective r C (Fin.castAdd_injective (bidirRegs r C) 3 h))
    exact Fin.ext h
  · have hlt := (bidirSingleMap r C ⟨a.val, h1⟩).isLt
    have hv : (bidirSingleMap r C ⟨a.val, h1⟩).val = bidirRegs r C + (b.val - singleRegs r) :=
      congrArg Fin.val h
    omega
  · have hlt := (bidirSingleMap r C ⟨b.val, h2⟩).isLt
    have hv : bidirRegs r C + (a.val - singleRegs r) = (bidirSingleMap r C ⟨b.val, h2⟩).val :=
      congrArg Fin.val h
    omega
  · have hv : bidirRegs r C + (a.val - singleRegs r) = bidirRegs r C + (b.val - singleRegs r) :=
      congrArg Fin.val h
    exact Fin.ext (by omega)

/-- Runtime-dispatched bidirectional resizable compiler reading `w₂` via `Op.exactWidth` and
routing `w₁ ≤ w₂` to `compileRCodeSingleWithRand` and `w₂ < w₁` to `compileRCodeMultiWithRand`. -/
def compileRCodeWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (randMulti : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (c : RCode (wordBasis isExact) r) : RCode .exact (rBidirRegs r C) :=
  .seq (.op (.exactWidth (Fin.castAdd 3 (Fin.castAdd r
      (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩))))) <|
  .branch (.lt (Fin.castAdd 3 (Fin.castAdd r
        (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)))
      (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r (3 * C)))))
    ((compileRCodeMultiWithRand isExact C randMulti c).rename (rBidirMultiMap r C))
    (.seq ((RCode.ofCode (unpackAllRegsCode r (3 * C))).rename (Fin.castAdd 3)) <|
      .seq ((compileRCodeSingleWithRand isExact randSingle c).rename (rBidirSingleMap r C)) <|
      (RCode.ofCode (packAllRegsCode r (3 * C))).rename (Fin.castAdd 3))

/-- Deterministic runtime-dispatched bidirectional resizable compiler. -/
def compileRCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rBidirRegs r C) :=
  compileRCodeWithRand isExact C
    (fun d s => .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s)))
    (fun _ _ => .rand (rMultiSizeReg r (3 * C)) (rMultiSizeReg r (3 * C))) c

/-- Bidirectional demonic frontier-bounded simulation of `compileRCodeWithRand` across both
`w₁ ≤ w₂` and `w₂ < w₁ ≤ C * w₂`. -/
theorem compileRCodeWithRand_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (randSingle : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (randMulti : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitS_peak : Fits w₂ S_peak)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rBidirRegs r C)}
    {P : RData r → Prop} (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (tgt.comap (rBidirMultiMap r C)))
    (hrS : w₁ ≤ w₂ → ∀ d s x t (Q : RData r → Prop), RSingleRel r base w₁ w₂ x t → x.frontier ≤
      S_peak →
      Fits w₁ (x.regs s) → (∀ v ≤ x.regs s, Q (x.set d v)) →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (randSingle d s) t rSingleStepFactor
        fun y => ∃ x', Q x' ∧ RSingleRel r base w₁ w₂ x' y ∧ ∀ a < base, y.mem a = t.mem a)
    (hrM : ¬IsRandFreeR c → ∀ d s x t (Q : RData r → Prop), RMultiRel r (3 * C) base w₁ w₂ x t →
      x.frontier ≤ S_peak → Fits w₁ (x.regs s) → (∀ v ≤ x.regs s, Q (x.set d v)) →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (randMulti d s) t
        (multiStepFactor C (rMaxConstBits c))
        fun y => ∃ x', Q x' ∧ RMultiRel r (3 * C) base w₁ w₂ x' y ∧ ∀ a < base, y.mem a = t.mem a)
    (h : RDemonicExec w₁ S_peak c src T P) :
    let cost := if w₁ ≤ w₂ then rSingleStepFactor * T + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (rMaxConstBits c) * T + 2
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (compileRCodeWithRand isExact C randSingle randMulti c) tgt cost
      fun y => ∃ src', P src' ∧ y.Bounded w₂ ∧
        RMultiRel r (3 * C) base w₁ w₂ src' (y.comap (rBidirMultiMap r C)) ∧
        ∀ addr < base, y.mem addr = tgt.mem addr := by
  let d := 3 * C
  let Lp := base + packedWords S_peak w₁ w₂
  let wSlot :=
    Fin.castAdd 3 (Fin.castAdd r (multiScratch r d ⟨0, by dsimp [multiScratchCount]; omega⟩))
  have hfr0 : tgt.frontier ≤ Lp := hrel.frontier_eq ▸
    Nat.add_le_add_left (packedWords_mono (rdemonic_frontier_le h) le_rfl) base
  let t1 := tgt.set wSlot w₂
  have h1 : RDemonicExec (B := .exact) w₂ Lp (.op (.exactWidth wSlot)) tgt 1 (· = t1) :=
    .op hfr0 (by
      change (do let v ← some w₂; t1.set wSlot v |> fun _ => tgt.put w₂ wSlot v) = some t1
      exact RData.put_of_fits (fits_self w₂)) rfl
  have ht1b : t1.Bounded w₂ := htb.set (fits_self w₂)
  have hrel1 : RMultiRel r d base w₁ w₂ src (t1.comap (rBidirMultiMap r C)) :=
    rMultiRel_frame hrel (ht1b.comap _)
      (fun k hk => Function.update_of_ne (fun he => by
        have hlt : k.val < multiRegs r (3 * C) := k.isLt
        have hv : k.val = r * (3 * C) + 4 := by
          simpa [rBidirMultiMap, hlt, wSlot, multiScratch, d] using congrArg Fin.val he
        dsimp only [d] at hk; omega) _ _)
      (Function.update_of_ne (fun he => by
        have hv : bidirRegs r C = r * (3 * C) + 4 := by
          simpa [rBidirMultiMap, rMultiSizeReg, wSlot, multiScratch, d] using congrArg Fin.val he
        dsimp only [bidirRegs, multiRegs, multiScratchCount] at hv; omega) _ _) rfl rfl
  have hw_eq : t1.regs (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r d))) = w₁ := by
    have hlt : r * (3 * C) + 1 < multiRegs r (3 * C) := (multiWidthReg r (3 * C)).isLt
    exact (congrArg t1.regs (Fin.ext (by
      simp only [Fin.val_castAdd, rBidirMultiMap, multiWidthReg, hlt, ↓reduceDIte, d]))).symm.trans
      hrel1.data_rel.width_eq
  have ht1_w : t1.regs wSlot = w₂ := by simp [t1]
  by_cases hle : w₁ ≤ w₂
  · rw [ite_eq_left hle]
    have hdm1 : (t1.comap (rBidirMultiMap r C)).toData.comap (Fin.castAdd 1) =
        (t1.comap (Fin.castAdd 3)).toData.comap (Fin.castAdd r) := by
      apply Data.ext
      · funext k; exact congrArg t1.regs (Fin.ext (by simp [rBidirMultiMap, k.isLt]))
      · rfl
    obtain ⟨up, hup, hupb, hupm, huprel⟩ :=
      unpackAllRegsCode_exec hw₂ hle (ht1b.1.comap (Fin.castAdd 3))
      (hdm1 ▸ hrel1.data_rel)
    have hrup := (RDemonicExec.of_execWithin_regOnly (L_peak := Lp) (x := t1.comap (Fin.castAdd 3))
      hfr0 (unpackAllRegsCode_isRegOnlyCode r d) hup).rename_eq (Fin.castAdd_injective _ _)
    let u := RData.extend (Fin.castAdd 3) ⟨up.regs, up.mem, t1.frontier⟩ t1
    have hub : u.Bounded w₂ := (rdata_bounded_of_data
      (x := (⟨up.regs, up.mem, t1.frontier⟩ : RData (bidirRegs r C))) hupb ht1b.frontier_fits
      fun a ha => (congrFun hupm a).trans (ht1b.zero_above ha)).extend
      (Fin.castAdd_injective _ _) ht1b
    have hsu_rel : RSingleRel r base w₁ w₂ src (u.comap (rBidirSingleMap r C)) :=
      ⟨hrel.src_bounded, hub.comap _,
        by
          have : (u.comap (rBidirSingleMap r C)).toData.comap (Fin.castAdd 3) =
              up.comap (bidirSingleMap r C) := by
            apply Data.ext
            · funext k
              have hk := k.isLt
              change u.regs (rBidirSingleMap r C (Fin.castAdd 3 k)) = up.regs (bidirSingleMap r C k)
              have he : rBidirSingleMap r C (Fin.castAdd 3 k) =
                Fin.castAdd 3 (bidirSingleMap r C k) :=
                Fin.ext (by simp [rBidirSingleMap, hk])
              rw [he]; exact RData.extend_regs_apply (Fin.castAdd_injective _ _) _ _ _
            · rfl
          rw [this]; exact huprel,
        hrel.frontier_eq,
        (by
          have hfr_u : u.regs (rBidirSingleMap r C (rSingleSizeReg r)) =
              t1.regs (rBidirMultiMap r C (rMultiSizeReg r d)) := by
            refine (RData.extend_regs_of_forall_ne (⟨up.regs, up.mem,
              t1.frontier⟩ : RData (bidirRegs r C))
              t1 _ fun k hk => by
                have hlt := k.isLt
                have hv : k.val = bidirRegs r C := by
                  simpa [rBidirSingleMap, rSingleSizeReg] using congrArg Fin.val hk
                omega).trans (congrArg t1.regs (Fin.ext (by
                  simp [rBidirSingleMap, rBidirMultiMap, rMultiSizeReg, d])))
          exact hfr_u.trans hrel1.size_eq)⟩
    have hsim :=
      (compileRCodeSingleWithRand_exec randSingle (by omega) hle hfitEnd (hrS hle) hsu_rel
      (rdemonic_post_frontier_le h)).rename (rBidirSingleMap_injective r C)
    have hcond : ¬Cond.Holds (.lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r d))))
      t1.toData := by
      change ¬(t1.regs wSlot < t1.regs _); rw [ht1_w, hw_eq]; omega
    unfold compileRCodeWithRand
    refine (h1.seq_eq (RDemonicExec.branch_neg hcond (hrup.seq_eq
      (hsim.seq (T₂ := r * (3 * d + 8)) fun v ⟨sv, ⟨x', ⟨hp, hx'f⟩, hsvr, hsvm⟩, hv⟩ => ?_)))).mono
      (by dsimp only [rSingleStepFactor, d]; ring_nf; omega) fun _ h => h
    subst hv
    let v0 := sv.extend (rBidirSingleMap r C) u
    have hv0b : v0.Bounded w₂ := hsvr.tgt_bounded.extend (rBidirSingleMap_injective r C) hub
    have hdm2 : (v0.toData.comap (Fin.castAdd 3)).comap (bidirSingleMap r C) =
        sv.toData.comap (Fin.castAdd 3) := by
      apply Data.ext
      · funext k
        exact (congrArg v0.regs (Fin.ext (by simp [rBidirSingleMap, k.isLt]))).trans
          (RData.extend_regs_apply (rBidirSingleMap_injective r C) sv u (Fin.castAdd 3 k))
      · rfl
    obtain ⟨pk, hpk, hpkb, hpkm, hpkrel⟩ := packAllRegsCode_exec hw₂ hC (hv0b.1.comap _)
      (hdm2 ▸ hsvr.data_rel)
    have hv0fr : (v0.comap (Fin.castAdd 3)).frontier ≤ Lp :=
      hsvr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx'f le_rfl) base
    refine ((RDemonicExec.of_execWithin_regOnly (L_peak := Lp) (x := v0.comap (Fin.castAdd 3))
      hv0fr (packAllRegsCode_isRegOnlyCode r d) hpk).rename_eq
      (Fin.castAdd_injective _ _)).mono le_rfl fun y hy => ?_
    subst hy
    have hyb : (RData.extend (Fin.castAdd 3) ⟨pk.regs, pk.mem, v0.frontier⟩ v0).Bounded w₂ :=
      (rdata_bounded_of_data (x := (⟨pk.regs, pk.mem, v0.frontier⟩ : RData (bidirRegs r C)))
        hpkb hv0b.frontier_fits fun a ha => (congrFun hpkm a).trans (hv0b.zero_above ha)).extend
        (Fin.castAdd_injective _ _) hv0b
    have hdm3 : ((RData.extend (Fin.castAdd 3) ⟨pk.regs, pk.mem, v0.frontier⟩ v0).comap
        (rBidirMultiMap r C)).toData.comap (Fin.castAdd 1) = pk.comap (Fin.castAdd r) := by
      apply Data.ext
      · funext k
        have he : rBidirMultiMap r C (Fin.castAdd 1 k) = Fin.castAdd 3 (Fin.castAdd r k) :=
          Fin.ext (by simp [rBidirMultiMap, k.isLt])
        change (RData.extend (Fin.castAdd 3) (⟨pk.regs, pk.mem,
          v0.frontier⟩ : RData (bidirRegs r C)) v0).regs
          (rBidirMultiMap r C (Fin.castAdd 1 k)) = pk.regs (Fin.castAdd r k)
        rw [he]; exact RData.extend_regs_apply (Fin.castAdd_injective _ _) _ _ _
      · rfl
    refine ⟨x', hp, hyb, ⟨hsvr.src_bounded, hyb.comap _, hdm3 ▸ hpkrel, hsvr.frontier_eq, ?_⟩,
      fun a ha => (congrFun hpkm a).trans ((hsvm a ha).trans (congrFun hupm a))⟩
    refine (RData.extend_regs_of_forall_ne (⟨pk.regs, pk.mem,
      v0.frontier⟩ : RData (bidirRegs r C)) v0
      _ fun k hk => by
        have hlt := k.isLt
        have hv : k.val = bidirRegs r C := by
          simpa [rBidirMultiMap, rMultiSizeReg] using congrArg Fin.val hk
        omega).trans ?_
    have he : rBidirMultiMap r C (rMultiSizeReg r (3 * C)) =
        rBidirSingleMap r C (rSingleSizeReg r) :=
      Fin.ext (by simp [rBidirMultiMap, rMultiSizeReg, rBidirSingleMap])
    rw [he]
    exact (RData.extend_regs_apply (rBidirSingleMap_injective r C) _ _ _).trans hsvr.size_eq
  · rw [ite_eq_right hle]
    have hsim := ((compileRCodeMulti_exec_aux randMulti hw₂ hC hfitS_peak hfitEnd le_rfl
      (fun _ _ _ _ _ _ hf => hf.elim) (fun d s x t Q hn => hrM hn d s x t Q) h).1 _ hrel1).rename
      (rBidirMultiMap_injective r C)
    have hcond : Cond.Holds (.lt wSlot (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r d))))
      t1.toData := by
      change t1.regs wSlot < t1.regs _; rw [ht1_w, hw_eq]; omega
    unfold compileRCodeWithRand
    exact (h1.seq_eq (RDemonicExec.branch_pos hcond (hsim.mono le_rfl fun y ⟨mv,
      ⟨x', hp, hmvr, hmvm⟩, hy⟩ =>
      hy ▸ ⟨x', hp, hmvr.tgt_bounded.extend (rBidirMultiMap_injective r C) ht1b,
        by rwa [RData.comap_extend (rBidirMultiMap_injective r C)], hmvm⟩))).mono
      (by omega) fun _ h => h

/-- Deterministic bidirectional demonic simulation of `compileRCode` for rand-free `RCode`,
preserving exact live frontier `base + packedWords src'.frontier w₁ w₂` and peak frontier
`base + packedWords S_peak w₁ w₂`. -/
theorem compileRCode_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitS_peak : Fits w₂ S_peak)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} (hrf : IsRandFreeR c) {src : RData r}
    {tgt : RData (rBidirRegs r C)} {P : RData r → Prop} (htb : tgt.Bounded w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (tgt.comap (rBidirMultiMap r C)))
    (h : RDemonicExec w₁ S_peak c src T P) :
    let cost := if w₁ ≤ w₂ then rSingleStepFactor * T + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (rMaxConstBits c) * T + 2
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRCode isExact C c) tgt cost
      fun y => ∃ src', P src' ∧ y.Bounded w₂ ∧
        RMultiRel r (3 * C) base w₁ w₂ src' (y.comap (rBidirMultiMap r C)) ∧
        ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileRCodeWithRand_exec _ _ hw₂ hC hfitS_peak hfitEnd htb hrel
    (fun hle d s x t Q hrx hL hfit hq => by
      have h := compileRCodeSingle_exec (isExact := isExact) (by omega) hle hfitEnd hrx
        (RDemonicExec.rand (B := wordBasis isExact) hL hfit hq)
      simpa only [compileRCodeSingle, compileRCodeSingleWithRand_rand, Nat.mul_one] using h)
    (fun hn => (hn hrf).elim) h

/-! ## Section 5: Zero-extra-argument front doors and input/output wrappers -/

/-- Write a fixed logical word width `w₁` into the multi-limb width register of `bidirRegs r C`
using scratch slot `0` as temporary. -/
def bakeWidthCode (r C w₁ : ℕ) : Code .exact (bidirRegs r C) :=
  loadWordConstCode (Fin.castAdd r (multiWidthReg r (3 * C)))
    (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)) w₁

/-- Compose a 2-register width initializer `initW` (writing `f w₂` into register `0` using scratch
register `1`) in front of `compileCode isExact C c`, requiring no runtime `w₁` startup argument. -/
def compileWithWidthRule (isExact : Bool) (C : ℕ) {r : ℕ} (initW : Code .exact 2)
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  let emb : Fin 2 → Fin (bidirRegs r C)
    | 0 => Fin.castAdd r (multiWidthReg r (3 * C))
    | 1 => Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)
  .seq (initW.rename emb) (compileCode isExact C c)

/-- Simulation of `compileWithWidthRule` for any register-only width initializer writing `w₁`. -/
theorem compileWithWidthRule_execBounded {isExact : Bool} {C r base S w₁ w₂ T_init n : ℕ}
    {initW : Code .exact 2} (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ →
      ∃ y, ExecWithin w₂ initW x y T_init ∧ y.regs 0 = w₁ ∧ y.mem = x.mem)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r (3 * C))) = base)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := T_init + if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileWithWidthRule isExact C initW c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  let emb : Fin 2 → Fin (bidirRegs r C)
    | 0 => Fin.castAdd r (multiWidthReg r (3 * C))
    | 1 => Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)
  have hemb : Function.Injective emb := by
    intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
    · have : r * (3 * C) + 1 = r * (3 * C) + 4 := congrArg Fin.val hab; omega
    · have : r * (3 * C) + 4 = r * (3 * C) + 1 := congrArg Fin.val hab; omega
  obtain ⟨z, hz, hz0, hzm⟩ := hinit (tgt.comap emb) ⟨fun k => htb.1 _, htb.2⟩
  have h1 := (ExecBounded.of_execWithin_regOnly (L :=
    base + packedWords S w₁ w₂) hreg hz).rename hemb
  let u := z.extend emb tgt
  have hub : u.Bounded w₂ := h1.bounded htb
  have hnot : ∀ j : Fin (multiRegs r (3 * C)), j.val ≠ r * (3 * C) + 1 →
      j.val ≠ r * (3 * C) + 4 → u.regs (Fin.castAdd r j) = tgt.regs (Fin.castAdd r j) := by
    intro j h1n h4n
    exact Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by
      fin_cases k
      · exact h1n (congrArg Fin.val hk).symm
      · exact h4n (congrArg Fin.val hk).symm
  have hrel : MultiRel r (3 * C) base S w₁ w₂ src (u.comap (Fin.castAdd r)) :=
    { tgt_bounded := ⟨fun k => hub.1 _, hub.2⟩
      src_regs_lt := hsrc_lt
      base_eq := (hnot _ (by simp) (by simp)).trans hbase
      width_eq := (hemb.extend_apply z.regs tgt.regs 0).trans hz0
      limbs_bounded := fun i a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * (3 * C) + k.val < r * (3 * C) := by
          have := Nat.mul_le_mul_right (3 * C) i.isLt; rw [Nat.add_one_mul] at this; omega
        rw [Data.comap_regs, hnot _ (by simp; omega) (by simp; omega)]
        exact hlimb_b i _ ha
      reg_eq := fun i => (value_congr fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * (3 * C) + k.val < r * (3 * C) := by
          have := Nat.mul_le_mul_right (3 * C) i.isLt; rw [Nat.add_one_mul] at this; omega
        exact hnot _ (by simp; omega) (by simp; omega)).trans (hlimb_v i)
      packed := by simpa [u, hzm] using hpack }
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileCode_execBounded hw₂ hC hfit hub hrel h
  exact ⟨y, h1.seq hy, hyb, hry, fun a ha => (hym a ha).trans (congrFun hzm a)⟩

/-- Zero-extra-argument wrapper baking a fixed logical width `w₁` directly into the target code. -/
def compileBakeWidthCode (isExact : Bool) (C w₁ : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  compileWithWidthRule isExact C (loadWordConstCode 0 1 w₁) c

/-- Simulation of `compileBakeWidthCode` for any fixed logical width `w₁` fitting in `w₂` bits. -/
theorem compileBakeWidthCode_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r (3 * C))) = base)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := 3 * (Nat.log 2 w₁ + 1) +
      if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileBakeWidthCode isExact C w₁ c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileWithWidthRule_execBounded (loadWordConstCode_isRegOnlyCode 0 1 w₁) hw₂ hC hfit htb
    (fun x _ => let ⟨y, hy, hy0, hym, _⟩ := loadWordConstCode_exec (by decide) w₁ hw₁_fit x
      ⟨y, hy, hy0, hym⟩) hbase hsrc_lt hlimb_b hlimb_v hpack h

private def doubleWidthInit : Code .exact 2 :=
  .seq (.op (.exactWidth 0)) (.op (.exactBin .add 0 0 0))

/-- Zero-extra-argument doubling wrapper simulating logical width `w₁ = 2 * w₂` on target width
`w₂` (`C = 2`, valid for all `3 ≤ w₂`). -/
def compileDoubleCode (isExact : Bool) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r 2) :=
  compileWithWidthRule isExact 2 doubleWidthInit c

/-- Simulation of `compileDoubleCode` (`w₁ = 2 * w₂`, valid for all `3 ≤ w₂`). -/
theorem compileDoubleCode_execBounded {isExact : Bool} {r base S w₂ n : ℕ}
    (hw₂ : 3 ≤ w₂) (hfit : base + packedWords S (2 * w₂) w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r 2)}
    (htb : tgt.Bounded w₂)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r 6)) = base)
    (hsrc_lt : ∀ i : Fin r, Fits (2 * w₂) (src.regs i))
    (hlimb_b : ∀ i : Fin r, Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r 6 i))
    (hlimb_v : ∀ i : Fin r, value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r 6 i) =
      src.regs i)
    (hpack : PackedMem base S (2 * w₂) w₂ src.mem tgt.mem)
    (h : ExecBoundedExact (2 * w₂) S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S (2 * w₂) w₂) (compileDoubleCode isExact c) tgt y
        (multiStepFactor 2 (maxConstBits c) * n + 4) ∧
      y.Bounded w₂ ∧ MultiRel r 6 base S (2 * w₂) w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  have h2w : Fits w₂ (2 * w₂) := by
    change 2 * w₂ < 2 ^ w₂
    clear hfit htb hbase hsrc_lt hlimb_b hlimb_v hpack h
    induction w₂ with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hw₂) with rfl | hk
      · decide
      · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk2
        · decide
        · have := ih (by omega); rw [Nat.pow_succ, Nat.mul_two]; omega
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileWithWidthRule_execBounded (C := 2) (w₁ := 2 * w₂)
    (by exact ⟨trivial, trivial⟩) (by omega) le_rfl hfit htb
    (fun x _ =>
      let x1 := x.set 0 w₂
      have h1 : ExecWithin (B := .exact) w₂ (.op (.exactWidth 0)) x x1 1 :=
        ExecWithin.alu rfl (fits_self w₂)
      have h2 : ExecWithin (B := .exact) w₂ (.op (.exactBin .add 0 0 0)) x1 (x1.set 0 (2 * w₂)) 1 :=
        ExecWithin.alu (by
          simp only [Basis.exact, StandardOp.evalExact, 
            BinOp.evalExact, x1, Data.set_regs, Nat.two_mul]
          rfl) h2w
      ⟨_, h1.seq h2, by simp, rfl⟩) hbase hsrc_lt hlimb_b hlimb_v hpack h
  have hnot : ¬(2 * w₂ ≤ w₂) := by omega
  rw [ite_eq_right hnot] at hy
  exact ⟨y, hy.mono (by omega), hyb, hry, hym⟩

/-- Zero-extra-argument halving wrapper simulating logical width `w₁ = w₂ / 2` directly on the
fast single-register layout (`singleRegs r`, valid for all `2 ≤ w₂`). -/
def compileHalveCode (isExact : Bool) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (singleRegs r) :=
  .seq (.op (.exactWidth (singleWidthReg r))) <|
  .seq (.op (.const (singleScratch r 0) 2)) <|
  .seq (.op (.exactBin .div (singleWidthReg r) (singleWidthReg r) (singleScratch r 0))) <|
  compileCodeSingle isExact c

/-- Simulation of `compileHalveCode` (`w₁ = w₂ / 2`, fast single-register path, `2 ≤ w₂`). -/
theorem compileHalveCode_execBounded {isExact : Bool} {r base S w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hfit : base + packedWords S (w₂ / 2) w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (htb : tgt.Bounded w₂) (hbase : tgt.regs (singleBaseReg r) = base)
    (hsrc_lt : ∀ i : Fin r, Fits (w₂ / 2) (src.regs i))
    (hregs : ∀ i : Fin r, tgt.regs (singleReg r i) = src.regs i)
    (hpack : PackedMem base S (w₂ / 2) w₂ src.mem tgt.mem)
    (h : ExecBoundedExact (w₂ / 2) S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S (w₂ / 2) w₂) (compileHalveCode isExact c) tgt y
        (singleStepFactor * n + 3) ∧
      SingleRel r base S (w₂ / 2) w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S (w₂ / 2) w₂
  let t1 := tgt.set (singleWidthReg r) w₂
  let t2 := t1.set (singleScratch r 0) 2
  let t3 := t2.set (singleWidthReg r) (w₂ / 2)
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.exactWidth (singleWidthReg r))) tgt t1 1 :=
    ExecBounded.alu rfl (fits_self w₂)
  have h2 : ExecBounded (B := .exact) w₂ L (.op (.const (singleScratch r 0) 2)) t1 t2 1 :=
    ExecBounded.const (lt_of_lt_of_le (by decide : 2 <
      2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
  have h3 : ExecBounded (B := .exact) w₂ L
      (.op (.exactBin .div (singleWidthReg r) (singleWidthReg r) (singleScratch r 0))) t2 t3 1 :=
    ExecBounded.alu (by
      have hne : singleWidthReg r ≠ singleScratch r 0 := fun h => by
        have : r + 1 = r + 2 := congrArg Fin.val h; omega
      have htw : t2.regs (singleWidthReg r) = w₂ := by simp [t2, t1, hne]
      have ht2 : t2.regs (singleScratch r 0) = 2 := by simp [t2]
      simp only [Basis.exact, StandardOp.evalExact, BinOp.evalExact]
      change (if t2.regs (singleScratch r 0) = 0 then none
        else some (t2.regs (singleWidthReg r) / t2.regs (singleScratch r 0))) = some (w₂ / 2)
      rw [htw, ht2]
      rfl)
      ((fits_self w₂).of_le (Nat.div_le_self _ _))
  have hneBW : ∀ j : Fin (singleRegs r), j.val ≤ r → t3.regs j = tgt.regs j := fun j hj => by
    have ha : j ≠ singleWidthReg r := fun h => by have : j.val = r + 1 := congrArg Fin.val h; omega
    have hb : j ≠ singleScratch r 0 := fun h => by have : j.val = r + 2 := congrArg Fin.val h; omega
    simp only [t3, t2, t1, Data.set_regs, Function.update_of_ne ha, Function.update_of_ne hb]
  have hrel : SingleRel r base S (w₂ / 2) w₂ src t3 :=
    ⟨(h1.seq (h2.seq h3)).bounded htb, hsrc_lt, (hneBW _ (by simp)).trans hbase,
      by simp [t3], fun i => (hneBW _ (Nat.le_of_lt i.isLt)).trans (hregs i), hpack⟩
  obtain ⟨y, hy, hry, hym⟩ :=
    compileCodeSingle_execBounded (by omega) (Nat.div_le_self _ _) hfit hrel h
  exact ⟨y, (h1.seq (h2.seq (h3.seq hy))).mono (by omega), hry, hym⟩

/-- Standalone packed-input wrapper setting `base = 1` with zero input scan (preserving sublinear
time and leaving `mem 0`, typically the input length `n`, untouched). -/
def standalonePackedCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  .seq (.op (.const (Fin.castAdd r (multiBaseReg r (3 * C))) 1)) (compileCode isExact C c)

/-- Simulation of `standalonePackedCode` starting at `base = 1` with no startup memory scan,
preserving `mem 0`. -/
theorem standalonePackedCode_execBounded {isExact : Bool} {C r S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : 1 + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hw : tgt.regs (Fin.castAdd r (multiWidthReg r (3 * C))) = w₁)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem 1 S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := 1 + if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (1 + packedWords S w₁ w₂) (standalonePackedCode isExact C c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) 1 S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      y.mem 0 = tgt.mem 0 := by
  let t1 := tgt.set (Fin.castAdd r (multiBaseReg r (3 * C))) 1
  have h1 : ExecBounded (B := .exact) w₂ (1 + packedWords S w₁ w₂)
      (.op (.const (Fin.castAdd r (multiBaseReg r (3 * C))) 1)) tgt t1 1 :=
    ExecBounded.const (fits_one (by omega))
  have ht1b := h1.bounded htb
  have hnot : ∀ j : Fin (multiRegs r (3 * C)), j.val ≠ r * (3 * C) →
      t1.regs (Fin.castAdd r j) = tgt.regs (Fin.castAdd r j) := fun j hj =>
    Function.update_of_ne (fun h => hj (congrArg Fin.val h)) _ _
  have hrel : MultiRel r (3 * C) 1 S w₁ w₂ src (t1.comap (Fin.castAdd r)) :=
    { tgt_bounded := ⟨fun k => ht1b.1 _, ht1b.2⟩
      src_regs_lt := hsrc_lt
      base_eq := by simp [t1]
      width_eq := (hnot _ (by simp)).trans hw
      limbs_bounded := fun i a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * (3 * C) + k.val < r * (3 * C) := by
          have := Nat.mul_le_mul_right (3 * C) i.isLt; rw [Nat.add_one_mul] at this; omega
        rw [Data.comap_regs, hnot _ (by simp; omega)]
        exact hlimb_b i _ ha
      reg_eq := fun i => (value_congr fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        have hlt : i.val * (3 * C) + k.val < r * (3 * C) := by
          have := Nat.mul_le_mul_right (3 * C) i.isLt; rw [Nat.add_one_mul] at this; omega
        exact hnot _ (by simp; omega)).trans (hlimb_v i)
      packed := hpack }
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileCode_execBounded hw₂ hC hfit ht1b hrel h
  exact ⟨y, h1.seq hy, hyb, hry, hym 0 Nat.zero_lt_one⟩

/-- Extract logical register `out` from the multi-limb layout into `flatOutReg r C`, yielding its
exact value verbatim whenever `src.regs out < 2 ^ w₂` (and `min v (2 ^ w₂ - 1)` in general). -/
def extractOutputCode (r C : ℕ) (out : Fin r) : Code .exact (multiRegs r (3 * C)) :=
  .seq (copyLimbsTo r (3 * C) out 9 (by omega)) (flatHaltEpilogue r (3 * C))

/-- `extractOutputCode` executes in `30 * C + 16` register-only instructions and yields
`src.regs out` verbatim when `src.regs out < 2 ^ w₂`. -/
theorem extractOutputCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (out : Fin r)
    {src : Data r} {x : Data (multiRegs r (3 * C))} (hrel : MultiRel r (3 * C) base S w₁ w₂ src x)
    (hlt : src.regs out < 2 ^ w₂) :
    ∃ y, ExecWithin w₂ (extractOutputCode r C out) x y (30 * C + 16) ∧
      y.regs (flatOutReg r C) = src.regs out ∧ y.mem = x.mem := by
  let d := 3 * C
  obtain ⟨u, hu, hum, huout, _⟩ := copyLimbsTo_exec (w := w₂) (L := 0) (by omega : 9 + d ≤ _) out x
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  let emb := flatScratchEmbed r d (d + 9) hmA
  have hmap : (assembleIn d).map (u.comap emb).regs = (multiLimbList r d out).map x.regs := by
    apply List.ext_getElem
    · simp [assembleIn, multiLimbList, registers]
    · intro k hk _
      have hk' : k < d := by simpa [assembleIn, registers] using hk
      simpa [assembleIn, multiLimbList, registers, emb, flatScratchEmbed] using huout ⟨k, hk'⟩
  obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂ (u.comap emb)
    (bounded_of_map_eq hmap (hrel.limbs_bounded out))
  refine ⟨z.extend emb u,
    (hu.toExecWithin.seq (hz.rename (flatScratchEmbed_injective r d _ hmA))).mono
    (by dsimp only [d]; omega), ?_, hzm.trans hum⟩
  change Function.extend emb z.regs u.regs (emb (assembleOut d)) = src.regs out
  rw [(flatScratchEmbed_injective r d _ hmA).extend_apply, hzout,
    (value_of_map_eq hmap).trans (hrel.reg_eq out), Nat.min_eq_left (by omega)]

/-- Register count of the linear-time input packer `packInputCode C`. -/
abbrev packRegs (C : ℕ) : ℕ := 14 + 3 * C + 5

/-- Source array base register (`srcBase`) for `packInputCode C`. -/
abbrev packSrcBaseReg (C : ℕ) : Fin (packRegs C) := ⟨14 + 3 * C, by dsimp [packRegs]; omega⟩
/-- Destination packed-region base register (`dstBase`) for `packInputCode C`. -/
abbrev packDstBaseReg (C : ℕ) : Fin (packRegs C) := ⟨15 + 3 * C, by dsimp [packRegs]; omega⟩
/-- Logical word-width register (`w₁`) for `packInputCode C`. -/
abbrev packWidthReg (C : ℕ) : Fin (packRegs C) := ⟨16 + 3 * C, by dsimp [packRegs]; omega⟩
/-- Input element-count register (`n`) for `packInputCode C`. -/
abbrev packCountReg (C : ℕ) : Fin (packRegs C) := ⟨17 + 3 * C, by dsimp [packRegs]; omega⟩

private abbrev packIdxReg (C : ℕ) : Fin (packRegs C) := ⟨18 + 3 * C, by dsimp [packRegs]; omega⟩

private def packSplitMap (C : ℕ) (k : Fin (3 * C + 5)) : Fin (packRegs C) :=
  if hk : k.val < 5 then ⟨k.val, by dsimp [packRegs]; omega⟩
  else ⟨14 + (k.val - 5), by have := k.isLt; dsimp only [packRegs] at ⊢; omega⟩

private theorem packSplitMap_injective (C : ℕ) : Function.Injective (packSplitMap C) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold packSplitMap at hv
  have ha := a.isLt; have hb := b.isLt
  split_ifs at hv <;> simp only [] at hv <;> exact Fin.ext (by omega)

/-- Linear-time packer reading `n` ordinary word-by-word entries starting at `packSrcBaseReg C`
(each `< 2 ^ min w₁ w₂`) and writing them into the disjoint, zero-initialized packed bit-stream
region starting at `packDstBaseReg C`. -/
def packInputCode (C : ℕ) : Code .exact (packRegs C) :=
  let d := 3 * C
  .seq (.op (.const (packIdxReg C) 0)) <|
  .loop (.lt (packIdxReg C) (packCountReg C)) <|
    .seq (.op (.exactBin .add ⟨0, by dsimp [packRegs]; omega⟩ (packSrcBaseReg C) (packIdxReg C))) <|
    .seq (.op (.load ⟨4, by dsimp [packRegs]; omega⟩ ⟨0, by dsimp [packRegs]; omega⟩)) <|
    .seq ((splitWordCode d).rename (packSplitMap C)) <|
    .seq (.op (.copy ⟨0, by dsimp [packRegs]; omega⟩ (packDstBaseReg C))) <|
    .seq (.op (.copy ⟨1, by dsimp [packRegs]; omega⟩ (packIdxReg C))) <|
    .seq (.op (.copy ⟨10, by dsimp [packRegs]; omega⟩ (packWidthReg C))) <|
    .seq ((writeWordLimbsCode d).rename (Fin.castAdd 5)) <|
    .seq (.op (.const ⟨0, by dsimp [packRegs]; omega⟩ 1)) <|
    .op (.exactBin .add (packIdxReg C) (packIdxReg C) ⟨0, by dsimp [packRegs]; omega⟩)

/-- `packInputCode C` packs `n` disjoint word-by-word inputs bounded by `2 ^ min w₁ w₂` into tight
packed bit-stream layout `[dstBase, dstBase + packedWords n w₁ w₂)` in at most
`n * (189 * C + 33) + 3` instructions while accessing only addresses `< L`. -/
theorem packInputCode_execBounded {C srcBase dstBase w₁ w₂ n L : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hL : L ≤ 2 ^ w₂)
    (hsrcL : srcBase + n ≤ L) (hdstL : dstBase + packedWords n w₁ w₂ ≤ L)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ srcBase)
    {x : Data (packRegs C)} (hxb : x.Bounded w₂)
    (hsrc : x.regs (packSrcBaseReg C) = srcBase) (hdst : x.regs (packDstBaseReg C) = dstBase)
    (hw₁ : x.regs (packWidthReg C) = w₁) (hn : x.regs (packCountReg C) = n)
    (hin : ∀ i < n, x.mem (srcBase + i) < 2 ^ min w₁ w₂)
    (hzero : ∀ k < packedWords n w₁ w₂, x.mem (dstBase + k) = 0) :
    ∃ y, ExecBounded w₂ L (packInputCode C) x y (n * (189 * C + 33) + 3) ∧
      y.Bounded w₂ ∧ PackedMem dstBase n w₁ w₂ (fun i => x.mem (srcBase + i)) y.mem ∧
      ∀ a, (a < dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ a) → y.mem a = x.mem a := by
  let d := 3 * C
  have hcap := width_le_three_mul_half hw₂ hC
  have hcap2 : 2 ^ w₁ ≤ radix w₂ ^ d := by
    calc 2 ^ w₁ ≤ 2 ^ (d * (w₂ / 2)) := Nat.pow_le_pow_right Nat.two_pos hcap
      _ = radix w₂ ^ d := by rw [Multiword.radix, ← Nat.pow_mul, Nat.mul_comm]
  let inv (i : ℕ) (z : Data (packRegs C)) : Prop :=
    z.Bounded w₂ ∧ z.regs (packSrcBaseReg C) = srcBase ∧ z.regs (packDstBaseReg C) = dstBase ∧
      z.regs (packWidthReg C) = w₁ ∧ z.regs (packCountReg C) = n ∧ z.regs (packIdxReg C) = i ∧
      PackedMem dstBase n w₁ w₂ (fun j => if j < i then x.mem (srcBase + j) else 0) z.mem ∧
      ∀ a, (a < dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ a) → z.mem a = x.mem a
  let body : Code .exact (packRegs C) :=
    .seq (.op (.exactBin .add ⟨0, by dsimp [packRegs]; omega⟩ (packSrcBaseReg C) (packIdxReg C))) <|
    .seq (.op (.load ⟨4, by dsimp [packRegs]; omega⟩ ⟨0, by dsimp [packRegs]; omega⟩)) <|
    .seq ((splitWordCode d).rename (packSplitMap C)) <|
    .seq (.op (.copy ⟨0, by dsimp [packRegs]; omega⟩ (packDstBaseReg C))) <|
    .seq (.op (.copy ⟨1, by dsimp [packRegs]; omega⟩ (packIdxReg C))) <|
    .seq (.op (.copy ⟨10, by dsimp [packRegs]; omega⟩ (packWidthReg C))) <|
    .seq ((writeWordLimbsCode d).rename (Fin.castAdd 5)) <|
    .seq (.op (.const ⟨0, by dsimp [packRegs]; omega⟩ 1)) <|
    .op (.exactBin .add (packIdxReg C) (packIdxReg C) ⟨0, by dsimp [packRegs]; omega⟩)
  have hbody : ∀ i < n, ∀ z, inv i z →
      ∃ z', ExecBounded w₂ L body z z' (63 * d + 31) ∧ inv (i + 1) z' := by
    intro i hi z ⟨hzb, hzsrc, hzdst, hzw, hzn, hzi, hzpack, hzout⟩
    let v := x.mem (srcBase + i)
    have hv_min : v < 2 ^ min w₁ w₂ := hin i hi
    have hv1 : Fits w₁ v :=
      lt_of_lt_of_le hv_min (Nat.pow_le_pow_right Nat.two_pos (Nat.min_le_left _ _))
    have hv2 : Fits w₂ v :=
      lt_of_lt_of_le hv_min (Nat.pow_le_pow_right Nat.two_pos (Nat.min_le_right _ _))
    let r0 : Fin (packRegs C) := ⟨0, by dsimp [packRegs]; omega⟩
    let r1 : Fin (packRegs C) := ⟨1, by dsimp [packRegs]; omega⟩
    let r4 : Fin (packRegs C) := ⟨4, by dsimp [packRegs]; omega⟩
    let r10 : Fin (packRegs C) := ⟨10, by dsimp [packRegs]; omega⟩
    let z1 := z.set r0 (srcBase + i)
    have h1 : ExecBounded (B :=
      .exact) w₂ L (.op (.exactBin .add r0 (packSrcBaseReg C) (packIdxReg C))) z z1 1 :=
      ExecBounded.alu (by simp [Basis.exact, StandardOp.evalExact, BinOp.evalExact, hzsrc, hzi])
        (show srcBase + i < 2 ^ w₂ by omega)
    let z2 := z1.set r4 v
    have hmem_src : z.mem (srcBase + i) = v := hzout _ (by omega)
    have h2 : ExecBounded (B := .exact) w₂ L (.op (.load r4 r0)) z1 z2 1 := by
      have hl := ExecBounded.load (B := .exact) (w := w₂) (L := L) (d := r4) (a := r0) (x := z1)
        (by simp [z1, r0]; omega)
      simpa [z2, z1, r0, hmem_src] using hl
    obtain ⟨sp, hsp, hspb, hspval, hspm, _⟩ := splitWordCode_exec hw₂ d (z2.comap (packSplitMap C))
      (by simpa [packSplitMap, z2, r4] using hv2)
    have h3 := (ExecBounded.of_execWithin_regOnly (L :=
      L) (splitWordCode_isRegOnlyCode d) hsp).rename
      (packSplitMap_injective C)
    let z3 := sp.extend (packSplitMap C) z2
    have hhi : ∀ j : Fin (packRegs C), 14 + d ≤ j.val → z3.regs j = z.regs j := fun j hj => by
      refine (Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by
        have hklt := k.isLt; have hv : (packSplitMap C k).val = j.val := congrArg Fin.val hk
        unfold packSplitMap at hv; split_ifs at hv <;> simp only [] at hv <;> omega).trans ?_
      have h4 : j ≠ r4 := fun h => by have : j.val = 4 := congrArg Fin.val h; omega
      have h0 : j ≠ r0 := fun h => by have : j.val = 0 := congrArg Fin.val h; omega
      simp only [z2, z1, Data.set_regs, Function.update_of_ne h4, Function.update_of_ne h0]
    let z4 := z3.set r0 dstBase
    let z5 := z4.set r1 i
    let z6 := z5.set r10 w₁
    have hcopyB {d' s' : Fin (packRegs C)} {st : Data (packRegs C)} {val : ℕ} (hs : st.regs s' =
      val) :
        ExecBounded (B := .exact) w₂ L (.op (.copy d' s')) st (st.set d' val) 1 := by
      subst hs; exact ExecBounded.copy
    have h4 := hcopyB (d' :=
      r0) ((hhi (packDstBaseReg C) (by simp [d])).trans hzdst)
    have h5 := hcopyB (d' := r1) (st := z4) ((Function.update_of_ne (fun h => by
      have : 18 + d = 0 := congrArg Fin.val h; omega) _ _).trans
      ((hhi (packIdxReg C) (by simp [d])).trans hzi))
    have h6 := hcopyB (d' := r10) (st := z5) ((Function.update_of_ne (fun h => by
      have : 16 + d = 1 := congrArg Fin.val h; omega) _ _).trans
      ((Function.update_of_ne (fun h => by
        have : 16 + d = 0 := congrArg Fin.val h; omega) _ _).trans
        ((hhi (packWidthReg C) (by simp [d])).trans hzw)))
    have hz6b := (h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq h6).bounded hzb
    have hmap : (limbRegs d).map (z6.comap (Fin.castAdd 5)).regs = (splitWordOut d).map sp.regs :=
      by
      apply List.ext_getElem
      · simp [limbRegs, splitWordOut, registers]
      · intro k hk _
        have hk' : k < d := by simpa [limbRegs] using hk
        simp only [limbRegs, splitWordOut, registers, List.getElem_map, List.getElem_ofFn,
          Data.comap_regs]
        have h10 : Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩) ≠ r10 := fun h => by
          have : 14 + k = 10 := congrArg Fin.val h; omega
        have h1' : Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩) ≠ r1 := fun h => by
          have : 14 + k = 1 := congrArg Fin.val h; omega
        have h0' : Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩) ≠ r0 := fun h => by
          have : 14 + k = 0 := congrArg Fin.val h; omega
        simp only [z6, z5, z4, Data.set_regs, Function.update_of_ne h10, Function.update_of_ne h1',
          Function.update_of_ne h0']
        have : (packSplitMap C ⟨4 + 1 + k, by omega⟩) = Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩) :=
          Fin.ext (by simp [packSplitMap])
        rw [← this]
        exact (packSplitMap_injective C).extend_apply sp.regs z2.regs ⟨4 + 1 + k, by omega⟩
    obtain ⟨w, hw, hwm, _⟩ :=
      writeWordLimbsCode_execBounded (d := d) (x := z6.comap (Fin.castAdd 5))
      hw₂ hcap hi (le_trans hdstL hL) ⟨fun k => hz6b.1 _, hz6b.2⟩ (bounded_of_map_eq hmap hspb)
      (by change z6.regs r0 = dstBase
          have a : r0 ≠ r10 := fun h => by have : 0 = 10 := congrArg Fin.val h; omega
          have b : r0 ≠ r1 := fun h => by have : 0 = 1 := congrArg Fin.val h; omega
          simp [z6, z5, z4, a, b])
      (by change z6.regs r1 = i
          have a : r1 ≠ r10 := fun h => by have : 1 = 10 := congrArg Fin.val h; omega
          simp [z6, z5, a])
      (by change z6.regs r10 = w₁; simp [z6])
    have h7 := (hw.rename (Fin.castAdd_injective (14 + d) 5)).mono_bound hdstL
    let z7 := w.extend (Fin.castAdd 5) z6
    have hhi7 : ∀ j : Fin (packRegs C), 14 + d ≤ j.val → z7.regs j = z.regs j := fun j hj => by
      refine (Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by
        have := k.isLt; have : k.val = j.val := congrArg Fin.val hk; omega).trans ?_
      have h10 : j ≠ r10 := fun h => by have : j.val = 10 := congrArg Fin.val h; omega
      have h1' : j ≠ r1 := fun h => by have : j.val = 1 := congrArg Fin.val h; omega
      have h0' : j ≠ r0 := fun h => by have : j.val = 0 := congrArg Fin.val h; omega
      simp only [z6, z5, z4, Data.set_regs, Function.update_of_ne h10, Function.update_of_ne h1',
        Function.update_of_ne h0']
      exact hhi j hj
    let z8 := z7.set r0 1
    let z9 := z8.set (packIdxReg C) (i + 1)
    have h8 : ExecBounded (B := .exact) w₂ L (.op (.const r0 1)) z7 z8 1 :=
      ExecBounded.const (fits_one (by omega))
    have h9 : ExecBounded (B := .exact) w₂ L (.op (.exactBin .add (packIdxReg C) (packIdxReg C) r0))
        z8 z9 1 :=
      ExecBounded.alu (by
        have hne : packIdxReg C ≠ r0 := fun h => by
          have : (packIdxReg C).val = r0.val := congrArg Fin.val h
          simp only [r0] at this; omega
        have h1_eq : z8.regs r0 = 1 := by simp [z8]
        have hi_eq : z8.regs (packIdxReg C) = i :=
          (Function.update_of_ne hne _ _).trans ((hhi7 (packIdxReg C) (by simp [
            d])).trans hzi)
        simp only [Basis.exact, StandardOp.evalExact, BinOp.evalExact]
        change some (z8.regs (packIdxReg C) + z8.regs r0) = some (i + 1)
        rw [hi_eq, h1_eq])
        (by have hn_fit : n < 2 ^ w₂ := hn ▸ hxb.1 (packCountReg C); change i + 1 < 2 ^ w₂; omega)
    have hstep_all : 1 + (1 + (2 * d + 6 + (1 + (1 + (1 + (61 * d + 18 + (1 + 1))))))) ≤
        63 * d + 31 := by omega
    have hall : ExecBounded w₂ L _ z z9 (63 * d + 31) :=
      (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9)))))))).mono hstep_all
    have hmod : v % radix w₂ ^ d = v := Nat.mod_eq_of_lt (lt_of_lt_of_le hv1 hcap2)
    have hwm' : w.mem = writeWord dstBase w₁ w₂ z.mem i v := by
      have hv_lim : value (radix w₂) (z6.comap (Fin.castAdd 5)) (limbRegs d) = v := by
        simpa [packSplitMap, z2, r4, hmod] using (value_of_map_eq hmap).trans hspval
      rw [hwm, Data.comap_mem, hv_lim]
      exact congrArg (fun m => writeWord dstBase w₁ w₂ m i v) hspm
    have hupd : Function.update (fun j => if j < i then x.mem (srcBase + j) else 0) i v =
        fun j => if j < i + 1 then x.mem (srcBase + j) else 0 := by
      funext j; by_cases hj : j = i
      · subst hj; simp [v]
      · rw [Function.update_of_ne hj]; by_cases hlt : j <
          i <;> simp [hlt, show (j < i + 1) ↔ j < i by omega]
    exact ⟨z9, hall, hall.bounded hzb,
      by simp [z9, z8, packSrcBaseReg, packIdxReg, r0,
        (hhi7 _ (by simp [d])).trans hzsrc],
      by simp [z9, z8, packDstBaseReg, packIdxReg, r0,
        (hhi7 _ (by simp [d])).trans hzdst],
      by simp [z9, z8, packWidthReg, packIdxReg, r0,
        (hhi7 _ (by simp [d])).trans hzw],
      by simp [z9, z8, packCountReg, packIdxReg, r0,
        (hhi7 _ (by simp [d])).trans hzn],
      by simp [z9], hupd ▸ hwm' ▸ hzpack.write (by omega) hi hv1,
      fun a ha => (hwm' ▸ writeWord_outside (by omega) z.mem hi v ha).trans (hzout a ha)⟩
  let x0 := x.set (packIdxReg C) 0
  have h0 : ExecBounded (B := .exact) w₂ L (.op (.const (packIdxReg C) 0)) x x0 1 :=
    ExecBounded.const (fits_zero w₂)
  have hinv0 : inv 0 x0 :=
    ⟨h0.bounded hxb, by simp [x0, packSrcBaseReg, packIdxReg, hsrc],
      by simp [x0, packDstBaseReg, packIdxReg, hdst], by simp [x0, packWidthReg, packIdxReg, hw₁],
      by simp [x0, packCountReg, packIdxReg, hn], by simp [x0],
      packedMem_congr_src (packedMem_zero (by omega) (fun a ha1 ha2 => by
        change x.mem a = 0
        simpa [Nat.add_sub_cancel' ha1] using hzero (a - dstBase) (by omega))) fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hloop : ∀ k ≤ n, ∀ z, inv (n - k) z →
      ∃ y, ExecBounded w₂ L (.loop (.lt (packIdxReg C) (packCountReg C)) body) z y
        (k * (63 * d + 33) + 2) ∧ inv n y := by
    intro k hk z hiz
    induction k generalizing z with
    | zero =>
      have : n - 0 = n := Nat.sub_zero n
      rw [this] at hiz
      exact ⟨z, (ExecBounded.loop_exit (cond := .lt (packIdxReg C) (packCountReg C))
        (by change ¬ z.regs _ < z.regs _; rw [hiz.2.2.2.2.1, hiz.2.2.2.2.2.1]; omega)).mono
        (by omega), hiz⟩
    | succ k ih =>
      have hlt : n - (k + 1) < n := by omega
      obtain ⟨z', hz', hiz'⟩ := hbody (n - (k + 1)) hlt z hiz
      have heq : n - (k + 1) + 1 = n - k := by omega
      obtain ⟨y, hy, hiy⟩ := ih (by omega) z' (heq ▸ hiz')
      exact ⟨y, (ExecBounded.loop_iter (by simp [Cond.Holds, hiz.2.2.2.2.1, hiz.2.2.2.2.2.1, hlt])
        hz' hy).mono (by rw [Nat.add_mul, Nat.one_mul]; omega), hiy⟩
  obtain ⟨y, hy, hiy⟩ := hloop n le_rfl x0 (by simpa using hinv0)
  exact ⟨y, (h0.seq hy).mono (by dsimp only [d]; rw [show 63 * (3 * C) = 189 * C by omega]; omega),
    hiy.1,
    packedMem_congr_src hiy.2.2.2.2.2.2.1 fun i hi => by simp [hi], hiy.2.2.2.2.2.2.2⟩

end Cslib.WordRAM.WordSize

end
