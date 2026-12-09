/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.Basic
public import CslibFrontier.Computability.WordRAM.Tape.Structured
import CslibFrontier.Computability.WordRAM.Resizable.Clocked
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Flat and resizable single-tape bridges

This module connects `Cslib.WordRAM.Tape` to the repository's two single-memory word-RAM models:

1. **Single-word growth equivalence**: `Cslib.WordRAM.Tape.push?_iff_demonicGrow` matches
   existential `WordTape.push?` against `Cslib.WordRAM.Resizable.DemonicGrow` of size `1` under the
   sharp precondition that backing cells at indices `≥ frontier + 1` hold `0`.
2. **Flat single-memory bridge**: `Cslib.WordRAM.Tape.compileFlat` compiles any flat
   `Cslib.WordRAM.Program B r` into a fixed-stride (`2` instructions per flat instruction) program
   over `Cslib.WordRAM.Tape.flatSig`, using a length-`2 ^ w` fixed main tape `.mem`, a single-cell
   canonical fixed output tape `.out`, and an extra zero register `Fin.last r`. Forward simulation
   holds on register- and active-memory-bounded states with exact budget `2 * n` and no fit
   requirement on the initial output slot `outVal`; reverse simulation requires no boundedness
   assumption at all.
3. **Single-tape resizable bridge**: `Cslib.WordRAM.Tape.liftRCode` maps structured
   `Cslib.WordRAM.Resizable.RCode` programs with unchanged instruction count onto
   `Cslib.WordRAM.Tape.singleResizableSig`. `Cslib.WordRAM.Tape.rDemonicExec_to_codeExecPeak`
   transports `rand`-free `RDemonicExec` derivations (assuming `Data.Bounded w (ofRData w x)`,
   without requiring `Fits w x.frontier`) directly into `CodeExecPeak` at the identical step bound
   and peak frontier bound while preserving `Data.Bounded w`;
   `Cslib.WordRAM.Tape.codeExecPeak_to_rDemonicExec` translates in reverse assuming tape cell width
   `w`, zeroed cells at or above the initial frontier, and a peak-frontier bound `L_peak` on the
   postcondition, preserving zeroed cells at or above the final frontier.

## Main definitions

* `Cslib.WordRAM.Tape.liftSingleOp`: lift a single-memory `Cslib.WordRAM.Op` onto one writable tape
  of an arbitrary tape signature.
* `Cslib.WordRAM.Tape.FlatPort`, `Cslib.WordRAM.Tape.flatSig`, `Cslib.WordRAM.Tape.flatStore`:
  two-port fixed read-write signature and canonical length-`2 ^ w` main / single-cell output
  tape-store layout for flat word-RAM execution.
* `Cslib.WordRAM.Tape.liftFlatData`, `Cslib.WordRAM.Tape.liftFlatState`,
  `Cslib.WordRAM.Tape.liftFlatOp`, `Cslib.WordRAM.Tape.compileFlatInstr`,
  `Cslib.WordRAM.Tape.compileFlat`: fixed-stride flat word-RAM translation into `flatSig`.
* `Cslib.WordRAM.Tape.singleResizableSig`, `Cslib.WordRAM.Tape.ofRData`,
  `Cslib.WordRAM.Tape.toRData`, `Cslib.WordRAM.Tape.liftResizableOp`,
  `Cslib.WordRAM.Tape.liftRCode`, `Cslib.WordRAM.Resizable.RCode.IsRandFree`: single-tape resizable
  signature, state conversions, program translation, and syntactic `rand`-freedom predicate.

## Main results

* `Cslib.WordRAM.Tape.push?_iff_demonicGrow`: sharp equivalence between `WordTape.push?` and
  single-word `Cslib.WordRAM.Resizable.DemonicGrow`.
* `Cslib.WordRAM.Tape.liftFlatOp_eval`: exact single-operation evaluation agreement for
  `liftFlatOp` under minimal per-constructor fit preconditions.
* `Cslib.WordRAM.Tape.executes_to_demonicHalts`, `Cslib.WordRAM.Tape.demonicHalts_to_executes`,
  `Cslib.WordRAM.Tape.executes_iff_demonicHalts`: two-way simulation between flat
  `Cslib.WordRAM.Executes` and `DemonicHalts` on `compileFlat`.
* `Cslib.WordRAM.Tape.size_liftRCode`, `Cslib.WordRAM.Tape.liftResizableOp_eval`,
  `Cslib.WordRAM.Tape.rDemonicExec_to_codeExecPeak`,
  `Cslib.WordRAM.Tape.codeExecPeak_to_rDemonicExec`: compiled-size preservation, sharp data-op
  agreement, and two-way peak-bounded structured simulation with `Cslib.WordRAM.Resizable`.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

namespace Tape

/-! ## Single-word growth equivalence -/

/-- Pushing some fitting word onto `t` matches a single-word `Resizable.DemonicGrow` transition
whenever all backing cells at or above `t.frontier + 1` already hold `0`. -/
theorem push?_iff_demonicGrow {t t' : WordTape}
    (hz : ∀ a, t.frontier + 1 ≤ a → t.mem a = 0) :
    (∃ v, t.push? v = some t') ↔
      t'.width = t.width ∧ t'.frontier = t.frontier + 1 ∧
        Resizable.DemonicGrow t.width t.frontier 1 t.mem t'.mem := by
  constructor
  · rintro ⟨v, hpush⟩
    obtain ⟨hv, rfl⟩ := WordTape.push?_eq_some.mp hpush
    refine ⟨rfl, rfl, fun a ha => Function.update_of_ne ha.ne v t.mem, fun a hlo hhi => ?_,
      fun a ha => ?_⟩
    · obtain rfl : a = t.frontier := by omega
      simpa using hv
    · dsimp only
      rw [Function.update_of_ne (by omega)]
      exact hz a ha
  · rintro ⟨hw, hf, hlt, hmid, hhi⟩
    refine ⟨t'.mem t.frontier, WordTape.push?_eq_some.mpr
      ⟨hmid t.frontier le_rfl (Nat.lt_succ_self _), ?_⟩⟩
    ext a
    · exact hw.symm
    · exact hf.symm
    · dsimp only
      rcases lt_trichotomy a t.frontier with h | rfl | h
      · simpa [Function.update_of_ne h.ne] using (hlt a h).symm
      · simp
      · rw [Function.update_of_ne h.ne', hz a h, hhi a h]

/-- Lift a single-memory `Cslib.WordRAM.Op` onto a writable tape `t` of signature `σ`. -/
@[expose] def liftSingleOp {ι : Type*} {σ : TapeSig ι} (t : ι) (ht : (σ t).canWrite = true) :
    WordRAM.Op B r → Op σ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d a => .load d t a
  | .store a s => .store t ht a s

private theorem cond_holds_congr_mem (c : Cond r) (regs : Fin r → ℕ) (mem : ℕ → ℕ) :
    c.Holds ⟨regs, fun _ => 0⟩ ↔ c.Holds ⟨regs, mem⟩ := by
  cases c <;> rfl

/-! ## Two-way bridge with flat `Cslib.WordRAM` -/

/-- Tape ports used to embed flat single-memory `Cslib.WordRAM` into `Cslib.WordRAM.Tape`. -/
inductive FlatPort where
  /-- Fixed-length random-access main memory bank. -/
  | mem
  /-- Single-cell fixed scalar output bank written immediately before halting. -/
  | out
  deriving DecidableEq

/-- Tape capability signature for the flat word-RAM bridge: fixed read-write main memory and
scalar output tapes. -/
@[expose] def flatSig : TapeSig FlatPort
  | .mem => .readWrite .fixed
  | .out => .readWrite .fixed

/-- Build a `FlatPort` tape store holding backing memory `mem` of frontier `2 ^ w` on `.mem` and a
single canonical cell initialized to `outVal` on `.out` (zero-filled at indices `≥ 1`), both with
cell width `w`. -/
@[expose] def flatStore (w : ℕ) (mem : ℕ → ℕ) (outVal : ℕ) : TapeStore FlatPort
  | .mem => ⟨w, 2 ^ w, mem⟩
  | .out => WordTape.ofList w [outVal]

/-- Embed flat machine data into `flatSig` with a length-`2 ^ w` main tape, initial output cell
`outVal`, and trailing zero register `Fin.last r`. -/
@[expose] def liftFlatData (w : ℕ) (x : WordRAM.Data r) (outVal : ℕ) : Data FlatPort (r + 1) :=
  ⟨Fin.snoc x.regs 0, flatStore w x.mem outVal⟩

/-- Embed a flat execution state for `compileFlat`, doubling `pc` to match the two-instruction
stride per flat instruction. -/
@[expose] def liftFlatState (w : ℕ) (s : WordRAM.State r) (outVal : ℕ) : State FlatPort (r + 1) :=
  ⟨2 * s.pc, liftFlatData w s.data outVal⟩

/-- Lift a flat data instruction onto `.mem` of `flatSig`, leaving `Fin.last r` untouched. -/
@[expose] def liftFlatOp (o : WordRAM.Op B r) : Op flatSig B (r + 1) :=
  liftSingleOp .mem rfl (o.rename Fin.castSucc)

/-- Compile one flat instruction into a two-instruction `flatSig` block so every continuing and
halting step takes exactly two tape-machine instructions and jump targets simply double. -/
@[expose] def compileFlatInstr : WordRAM.Instr B r → Program flatSig B (r + 1)
  | .op o => [.op (liftFlatOp o), .op (.copy (Fin.last r) (Fin.last r))]
  | .jump t => [.op (.copy (Fin.last r) (Fin.last r)), .jump (2 * t)]
  | .branch c t => [.op (.copy (Fin.last r) (Fin.last r)), .branch (c.rename Fin.castSucc) (2 * t)]
  | .halt i => [.op (.store .out rfl (Fin.last r) i.castSucc), .halt]
  | .rand dst src => [.rand dst.castSucc src.castSucc, .op (.copy (Fin.last r) (Fin.last r))]

/-- Compile a flat `Cslib.WordRAM.Program` into `flatSig` by concatenating two-instruction
blocks from `compileFlatInstr`. -/
@[expose] def compileFlat (p : WordRAM.Program B r) : Program flatSig B (r + 1) :=
  p.flatMap compileFlatInstr

private theorem compileFlat_getElem? (p : WordRAM.Program B r) (k j : ℕ) (hj : j < 2) :
    (compileFlat p)[2 * k + j]? = p[k]?.bind fun instr => (compileFlatInstr instr)[j]? := by
  have hlen : ∀ instr ∈ p, (compileFlatInstr instr).length = 2 := fun instr _ => by
    cases instr <;> rfl
  by_cases hk : k < p.length
  · rw [compileFlat, Nat.mul_comm 2 k,
      List.getElem?_flatMap_mul_add p compileFlatInstr 2 hlen hk hj,
      List.getElem?_eq_getElem hk, Option.bind_some]
  · have hge : (compileFlat p).length ≤ 2 * k + j := by
      simp only [compileFlat, List.length_flatMap]
      have hsum : (p.map fun instr => (compileFlatInstr instr).length).sum = 2 * p.length := by
        rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul,
          Nat.mul_comm]
      omega
    rw [List.getElem?_eq_none hge, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.bind_none]

private theorem liftFlatData_set (w : ℕ) (x : WordRAM.Data r) (outVal : ℕ) (d : Fin r) (v : ℕ) :
    (liftFlatData w x outVal).set d.castSucc v = liftFlatData w (x.set d v) outVal := by
  refine Data.ext (funext fun i => ?_) rfl
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftFlatData, Data.set, Function.update_of_ne (Fin.castSucc_ne_last d).symm]
  · rcases eq_or_ne j d with rfl | hjd
    · simp [liftFlatData, Data.set]
    · simp [liftFlatData, Data.set, Function.update_of_ne, hjd]

private theorem liftFlatData_write (w : ℕ) (x : WordRAM.Data r) (outVal a v : ℕ) :
    (liftFlatData w x outVal).setTape .mem ⟨w, 2 ^ w, Function.update x.mem a v⟩ =
      liftFlatData w (x.write a v) outVal :=
  Data.ext rfl (funext fun p => by cases p <;> rfl)

private theorem liftFlatData_nop (w : ℕ) (x : WordRAM.Data r) (outVal : ℕ) :
    (liftFlatData w x outVal).set (Fin.last r) ((liftFlatData w x outVal).regs (Fin.last r)) =
      liftFlatData w x outVal :=
  Data.ext (Function.update_eq_self _ _) rfl

private theorem flat_op_fits {w : ℕ} {o : WordRAM.Op B r} {x y : WordRAM.Data r}
    (hregs : ∀ i, Fits w (x.regs i)) (hmem : ∀ a < 2 ^ w, Fits w (x.mem a))
    (h : o.eval w x = some y) :
    (∀ i, Fits w (y.regs i)) ∧ ∀ a < 2 ^ w, Fits w (y.mem a) := by
  have set_ok {d : Fin r} {v : ℕ} (hv : Fits w v) :
      (∀ i, Fits w ((x.set d v).regs i)) ∧ ∀ a < 2 ^ w, Fits w ((x.set d v).mem a) :=
    ⟨fun i => by
      by_cases hid : i = d
      · simpa [hid] using hv
      · simpa [Function.update_of_ne hid] using hregs i, hmem⟩
  match o, h with
  | .const d v, h =>
    obtain ⟨hv, rfl⟩ := WordRAM.Data.put_eq_some.mp h
    exact set_ok hv
  | .copy d s, rfl => exact set_ok (hregs s)
  | .alu f d args, h =>
    obtain ⟨_, -, hv, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp h
    exact set_ok hv
  | .load d a, rfl => exact set_ok (hmem _ (hregs a))
  | .store a s, rfl =>
    exact ⟨hregs, fun b hb => by
      by_cases hba : b = x.regs a
      · simpa [hba] using hregs s
      · simpa [Function.update_of_ne hba] using hmem b hb⟩

/-- Exact single-operation agreement between `liftFlatOp` and `Cslib.WordRAM.Op.eval` under the
minimal per-constructor `w`-bit fit condition on the operand registers and accessed memory cell. -/
theorem liftFlatOp_eval {w outVal : ℕ} {o : WordRAM.Op B r} {x : WordRAM.Data r}
    (hfit : match o with
      | .load _ a => Fits w (x.regs a) ∧ Fits w (x.mem (x.regs a))
      | .store a s => Fits w (x.regs a) ∧ Fits w (x.regs s)
      | _ => True) :
    (liftFlatOp o).eval w (liftFlatData w x outVal) =
      (o.eval w x).map fun y => liftFlatData w y outVal := by
  have put_eq (d : Fin r) (v : ℕ) :
      (liftFlatData w x outVal).put w d.castSucc v =
        (x.put w d v).map fun y => liftFlatData w y outVal := by
    unfold Data.put WordRAM.Data.put
    split_ifs <;> simp [liftFlatData_set]
  cases o with
  | const d v => exact put_eq d v
  | copy d s =>
    simpa [Op.eval, liftFlatOp, liftSingleOp, WordRAM.Op.rename, liftFlatData,
      Fin.snoc_castSucc] using congrArg some (liftFlatData_set w x outVal d (x.regs s))
  | alu f d args =>
    simp only [Op.eval, WordRAM.Op.eval_alu, liftFlatOp, liftSingleOp, WordRAM.Op.rename]
    have hargs : (liftFlatData w x outVal).regs ∘ (Fin.castSucc ∘ args) = x.regs ∘ args := by
      funext k
      simp [liftFlatData]
    rw [hargs]
    cases B.interp w f (x.regs ∘ args) with
    | none => rfl
    | some v => exact put_eq d v
  | load d a =>
    have ha : x.regs a < 2 ^ w := hfit.1
    have hr : ((liftFlatData w x outVal).tapes .mem).read?
        ((liftFlatData w x outVal).regs a.castSucc) = some (x.mem (x.regs a)) := by
      simp [liftFlatData, flatStore, WordTape.read?, ha]
    dsimp only [liftFlatOp, liftSingleOp, WordRAM.Op.rename, Op.eval]
    rw [hr, Option.bind_some, put_eq, WordRAM.Op.eval_load,
      WordRAM.Data.put_of_fits hfit.2]
  | store a s =>
    have ha : x.regs a < 2 ^ w := hfit.1
    have hs : Fits w (x.regs s) := hfit.2
    simpa [Op.eval, liftFlatOp, liftSingleOp, WordRAM.Op.rename, liftFlatData, flatStore,
      WordTape.write?, ha, hs] using liftFlatData_write w x outVal (x.regs a) (x.regs s)

private theorem liftFlatOp_eval_eq_some {w outVal : ℕ} {o : WordRAM.Op B r} {x : WordRAM.Data r}
    {y' : Data FlatPort (r + 1)}
    (h : (liftFlatOp o).eval w (liftFlatData w x outVal) = some y') :
    ∃ y, o.eval w x = some y ∧ y' = liftFlatData w y outVal := by
  match o, h with
  | .const d v, h =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    exact ⟨x.set d v, WordRAM.Data.put_of_fits hv, liftFlatData_set ..⟩
  | .copy d s, rfl =>
    exact ⟨x.set d (x.regs s), rfl, by simpa [liftFlatData] using liftFlatData_set ..⟩
  | .alu f d args, h =>
    obtain ⟨v, hv, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hput
    exact ⟨x.set d v, WordRAM.Op.eval_alu_eq_some.mpr
      ⟨v, by simpa [liftFlatData, Function.comp_def] using hv, hf, rfl⟩, liftFlatData_set ..⟩
  | .load d a, h =>
    obtain ⟨_, hr, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := WordTape.read?_eq_some.mp hr
    obtain ⟨-, rfl⟩ := Data.put_eq_some.mp hput
    exact ⟨x.set d (x.mem (x.regs a)), rfl,
      by simpa [liftFlatData, flatStore] using liftFlatData_set ..⟩
  | .store a s, h =>
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨-, -, rfl⟩ := WordTape.write?_eq_some.mp hw
    exact ⟨x.write (x.regs a) (x.regs s), rfl,
      by simpa [liftFlatData, flatStore] using liftFlatData_write ..⟩

private theorem compileFlat_next_sound {w outVal : ℕ} {p : WordRAM.Program B r}
    {s s' : WordRAM.State r}
    (hregs : ∀ i, Fits w (s.data.regs i)) (hmem : ∀ a < 2 ^ w, Fits w (s.data.mem a))
    (hstep : WordRAM.Next w p s s') :
    (∀ {post b}, DemonicHalts w (compileFlat p) (liftFlatState w s' outVal) post b →
      DemonicHalts w (compileFlat p) (liftFlatState w s outVal) post (b + 2)) ∧
    (∀ i, Fits w (s'.data.regs i)) ∧ ∀ a < 2 ^ w, Fits w (s'.data.mem a) := by
  have heven := compileFlat_getElem? p s.pc 0 (by decide)
  have hodd := compileFlat_getElem? p s.pc 1 (by decide)
  cases hi : p[s.pc]? with
  | none => simp [WordRAM.Next, WordRAM.step, hi] at hstep
  | some instr =>
    simp only [Nat.add_zero, hi] at heven
    rw [hi] at hodd
    cases instr with
    | op o =>
      cases ho : o.eval w s.data with
      | none => simp [WordRAM.Next, WordRAM.step, hi, ho] at hstep
      | some y =>
        simp only [WordRAM.Next, WordRAM.step, hi, ho, WordRAM.Outcome.next.injEq] at hstep
        subst hstep
        have ho' := liftFlatOp_eval (w := w) (o := o) (x := s.data) (outVal := outVal)
          (match o with
          | .load _ a => ⟨hregs a, hmem _ (hregs a)⟩
          | .store a s => ⟨hregs a, hregs s⟩
          | .const .. | .copy .. | .alu .. => trivial)
        rw [ho, Option.map_some] at ho'
        exact ⟨fun hcont => .op heven ho' (.op hodd rfl (by
          simpa [liftFlatState, liftFlatData_nop, Nat.mul_add] using hcont)),
          flat_op_fits hregs hmem ho⟩
    | jump t =>
      simp only [WordRAM.Next, WordRAM.step, hi, WordRAM.Outcome.next.injEq] at hstep
      subst hstep
      exact ⟨fun hcont => .op heven rfl (.jump hodd (by
        simpa [liftFlatState, liftFlatData_nop] using hcont)), hregs, hmem⟩
    | branch c t =>
      simp only [WordRAM.Next, WordRAM.step, hi, WordRAM.Outcome.next.injEq] at hstep
      subst hstep
      refine ⟨fun hcont => .op heven rfl (.branch hodd ?_), hregs, hmem⟩
      simp only [liftFlatState, liftFlatData_nop]
      by_cases hc : c.Holds s.data <;>
        simpa [liftFlatState, liftFlatData, Cond.holds_rename, WordRAM.Data.comap,
          Function.comp_def, cond_holds_congr_mem (mem := s.data.mem), hc, Nat.mul_add] using hcont
    | halt _ | rand _ _ => simp [WordRAM.Next, WordRAM.step, hi] at hstep

private theorem compileFlat_halt_sound {w v outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} (hregs : ∀ i, Fits w (s.data.regs i))
    (hhalt : WordRAM.step w p s = .halt v) :
    DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
      (fun fin => (fin .out).read? 0 = some v) 2 := by
  cases hi : p[s.pc]? with
  | none => simp [WordRAM.step, hi] at hhalt
  | some instr =>
    cases instr with
    | halt i =>
      obtain rfl : s.data.regs i = v := by simpa [WordRAM.step, hi] using hhalt
      have heven := compileFlat_getElem? p s.pc 0 (by decide)
      have hodd := compileFlat_getElem? p s.pc 1 (by decide)
      simp only [Nat.add_zero, hi] at heven
      rw [hi] at hodd
      exact .op (x := (liftFlatData w s.data outVal).setTape .out
        ⟨w, 1, Function.update (WordTape.ofList w [outVal]).mem 0 (s.data.regs i)⟩) heven
        (by simp [Op.eval, liftFlatState, liftFlatData, flatStore, WordTape.ofList,
          WordTape.write?, hregs i])
        (.halt hodd (by simp [Data.setTape, WordTape.read?]))
    | op o =>
      cases ho : o.eval w s.data <;> simp [WordRAM.step, hi, ho] at hhalt
    | jump _ | branch _ _ | rand _ _ => simp [WordRAM.step, hi] at hhalt

/-- Forward simulation from flat `Cslib.WordRAM.Executes` to `DemonicHalts` on `compileFlat` with
exact step budget `2 * n`. Requires registers and memory cells at addresses below `2 ^ w` to fit
in `w` bits, with no fit requirement on `outVal` or cells at or above `2 ^ w`. -/
theorem executes_to_demonicHalts {w v n outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} (hregs : ∀ i, Fits w (s.data.regs i))
    (hmem : ∀ a < 2 ^ w, Fits w (s.data.mem a)) (h : WordRAM.Executes w p s v n) :
    DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
      (fun fin => (fin .out).read? 0 = some v) (2 * n) := by
  obtain ⟨t, m, hr, hhalt, rfl⟩ := h
  have aux : ∀ {m : ℕ} {t : WordRAM.State r}, WordRAM.Runs w p s t m →
      (∀ {post b}, DemonicHalts w (compileFlat p) (liftFlatState w t outVal) post b →
        DemonicHalts w (compileFlat p) (liftFlatState w s outVal) post (b + 2 * m)) ∧
      (∀ i, Fits w (t.data.regs i)) ∧ ∀ a < 2 ^ w, Fits w (t.data.mem a) := by
    intro m t hr
    induction hr with
    | refl => exact ⟨fun hc => hc, hregs, hmem⟩
    | tail _ _ _ _ hstep ih =>
      obtain ⟨hlift, hr', hm'⟩ := ih
      obtain ⟨hnext, hr'', hm''⟩ := compileFlat_next_sound hr' hm' hstep
      exact ⟨fun hc => (hlift (hnext hc)).mono (fun _ _ h => h) (by omega), hr'', hm''⟩
  obtain ⟨hlift, hrt, _⟩ := aux hr
  simpa [Nat.mul_add, Nat.add_comm] using hlift (compileFlat_halt_sound hrt hhalt)

private theorem compileFlat_second_inv {w b outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} {instr : WordRAM.Instr B r} {o : Op flatSig B (r + 1)}
    {x₁ : Data FlatPort (r + 1)} {post : TapeStore FlatPort → Prop}
    (hi : p[s.pc]? = some instr) (hpc : (compileFlatInstr instr)[0]? = some (.op o))
    (heval : o.eval w (liftFlatData w s.data outVal) = some x₁)
    (h1 : DemonicHalts w (compileFlat p) ⟨2 * s.pc + 1, x₁⟩ post b) :
    (∃ v, 1 ≤ b ∧ WordRAM.step w p s = .halt v ∧ Fits w v ∧
      post (Function.update (flatStore w s.data.mem outVal) .out
        ⟨w, 1, Function.update (WordTape.ofList w [outVal]).mem 0 v⟩)) ∨
    ∃ s' b', b = b' + 1 ∧ WordRAM.Next w p s s' ∧
      DemonicHalts w (compileFlat p) (liftFlatState w s' outVal) post b' := by
  have hodd := compileFlat_getElem? p s.pc 1 (by decide)
  rw [hi] at hodd
  cases instr <;> cases h1 <;>
    simp only [hodd, compileFlatInstr, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some, Option.some.injEq, Instr.op.injEq, Instr.jump.injEq, Instr.branch.injEq,
      reduceCtorEq] at hpc ‹(compileFlat p)[2 * s.pc + 1]? = _›
  · rename_i o₀ _ _ _ heval2 h2 hpc2
    subst hpc hpc2
    obtain ⟨y, hy, rfl⟩ := liftFlatOp_eval_eq_some heval
    cases heval2
    exact Or.inr ⟨⟨s.pc + 1, y⟩, _, rfl, WordRAM.step_op hi hy,
      by simpa [liftFlatState, liftFlatData_nop, Nat.mul_add] using h2⟩
  · rename_i t _ _ h2 hpc2
    subst hpc hpc2
    cases heval
    exact Or.inr ⟨⟨t, s.data⟩, _, rfl, WordRAM.step_jump hi,
      by simpa [liftFlatState, liftFlatData_nop] using h2⟩
  · rename_i c t _ _ _ h2 hpc2
    obtain ⟨rfl, rfl, rfl⟩ := And.intro hpc hpc2
    cases heval
    exact Or.inr ⟨⟨if c.Holds s.data then t else s.pc + 1, s.data⟩, _, rfl,
      WordRAM.step_branch hi, by
        rw [liftFlatData_nop] at h2
        by_cases hc : c.Holds s.data <;>
          simpa [liftFlatState, liftFlatData, Cond.holds_rename, WordRAM.Data.comap,
            Function.comp_def, cond_holds_congr_mem (mem := s.data.mem), hc, Nat.mul_add] using h2⟩
  · rename_i i _ hp _
    subst hpc
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp heval
    obtain ⟨-, hfit, rfl⟩ := WordTape.write?_eq_some.mp hw
    exact Or.inl ⟨s.data.regs i, Nat.succ_pos _, WordRAM.step_halt hi,
      by simpa [liftFlatData, flatStore, WordTape.ofList] using hfit,
      by simpa [liftFlatData, flatStore, WordTape.ofList, Data.setTape] using hp⟩

/-- Reverse simulation from `DemonicHalts` on `compileFlat` back to flat `Cslib.WordRAM.Executes`.
Requires no boundedness assumption on the initial state and also certifies that the output fits in
`w` bits. -/
theorem demonicHalts_to_executes {w v b outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r}
    (h : DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
      (fun fin => (fin .out).read? 0 = some v) b) :
    ∃ n, 2 * n ≤ b ∧ WordRAM.Executes w p s v n ∧ Fits w v := by
  induction b using Nat.strong_induction_on generalizing s with
  | _ b ih =>
    have heven := compileFlat_getElem? p s.pc 0 (by decide)
    cases h with
    | halt hpc | grow hpc | jump hpc | branch hpc =>
      cases hi : p[s.pc]? with
      | none => simp_all [liftFlatState]
      | some instr => cases instr <;> simp_all [liftFlatState, compileFlatInstr]
    | op hpc heval h1 =>
      cases hi : p[s.pc]? with
      | none => simp_all [liftFlatState]
      | some instr =>
        simp only [Nat.add_zero, hi, Option.bind_some] at heven
        rw [liftFlatState, heven] at hpc
        rcases compileFlat_second_inv hi hpc heval h1 with
          ⟨u, hb, hhalt, hfit, hp⟩ | ⟨s', b', rfl, hstep, hnext⟩
        · obtain rfl : u = v := by simpa [WordTape.read?] using hp
          exact ⟨1, by omega, .halt hhalt, hfit⟩
        · obtain ⟨n, hn, hex, hfit⟩ := ih b' (by omega) hnext
          exact ⟨n + 1, by omega, hex.head hstep, hfit⟩

/-- Exact two-way halting equivalence between flat `Cslib.WordRAM.Executes` within `b / 2` steps
and `DemonicHalts` on `compileFlat` within budget `b`. -/
theorem executes_iff_demonicHalts {w v b outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} (hregs : ∀ i, Fits w (s.data.regs i))
    (hmem : ∀ a < 2 ^ w, Fits w (s.data.mem a)) :
    (∃ n, 2 * n ≤ b ∧ WordRAM.Executes w p s v n) ↔
      DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
        (fun fin => (fin .out).read? 0 = some v) b :=
  ⟨fun ⟨_, hle, hex⟩ => (executes_to_demonicHalts hregs hmem hex).mono (fun _ _ h => h) hle,
    fun h =>
      let ⟨n, hle, hex, _⟩ := demonicHalts_to_executes h
      ⟨n, hle, hex⟩⟩

/-! ## Two-way bridge with `Cslib.WordRAM.Resizable` -/

/-- Single-tape full-resizability signature hosting `Cslib.WordRAM.Resizable`. -/
@[expose] def singleResizableSig : TapeSig Unit := fun _ => .readWrite .full

/-- Embed `Cslib.WordRAM.Resizable.RData r` into `Data Unit r` with tape cell width `w`. -/
@[expose] def ofRData (w : ℕ) (x : Resizable.RData r) : Data Unit r :=
  ⟨x.regs, fun _ => ⟨w, x.frontier, x.mem⟩⟩

/-- Project `Data Unit r` back to `Cslib.WordRAM.Resizable.RData r`, dropping the tape width. -/
@[expose] def toRData (x : Data Unit r) : Resizable.RData r :=
  ⟨x.regs, (x.tapes ()).mem, (x.tapes ()).frontier⟩

/-- Lift a `Cslib.WordRAM.Op` onto the sole tape of `singleResizableSig`. -/
@[expose] def liftResizableOp : WordRAM.Op B r → Op singleResizableSig B r :=
  liftSingleOp () rfl

/-- Translate structured `Cslib.WordRAM.Resizable.RCode` into `Code singleResizableSig B r`. -/
@[expose] def liftRCode : Resizable.RCode B r → Code singleResizableSig B r
  | .skip => .skip
  | .op o => .op (liftResizableOp o)
  | .seq c₁ c₂ => .seq (liftRCode c₁) (liftRCode c₂)
  | .branch c pos neg => .branch c (liftRCode pos) (liftRCode neg)
  | .loop c body => .loop c (liftRCode body)
  | .loopUntil c body => .loopUntil c (liftRCode body)
  | .rand dst src => .rand dst src
  | .grow dst => .grow dst () rfl
  | .shrink => .op (.shrink () rfl)

end Tape

namespace Resizable

/-- Whether a structured `RCode` contains no `rand` instruction. -/
@[expose] def RCode.IsRandFree : RCode B r → Prop
  | .rand _ _ => False
  | .seq c₁ c₂ | .branch _ c₁ c₂ => c₁.IsRandFree ∧ c₂.IsRandFree
  | .loop _ body | .loopUntil _ body => body.IsRandFree
  | .skip | .op _ | .grow _ | .shrink => True

/-- Decidability of `RCode.IsRandFree`. -/
instance (c : RCode B r) : Decidable c.IsRandFree :=
  go c
where
  go : (x : RCode B r) → Decidable x.IsRandFree
    | .rand _ _ => isFalse id
    | .seq c₁ c₂ | .branch _ c₁ c₂ => @instDecidableAnd _ _ (go c₁) (go c₂)
    | .loop _ body | .loopUntil _ body => go body
    | .skip | .op _ | .grow _ | .shrink => isTrue trivial

end Resizable

namespace Tape

/-- Translating a structured resizable program preserves its compiled instruction count. -/
@[simp]
theorem size_liftRCode (c : Resizable.RCode B r) : (liftRCode c).size = c.size := by
  induction c <;> simp_all [liftRCode, Cslib.Program.Code.size]

private theorem ofRData_setTape (w : ℕ) (x : Resizable.RData r) (f : ℕ) (m : ℕ → ℕ) :
    (ofRData w x).setTape () ⟨w, f, m⟩ = ofRData w ⟨x.regs, m, f⟩ :=
  Data.ext rfl (funext fun () => rfl)

private theorem ofRData_toRData {w : ℕ} {x : Data Unit r} (hw : (x.tapes ()).width = w) :
    ofRData w (toRData x) = x :=
  Data.ext rfl (funext fun () => WordTape.ext hw.symm rfl rfl)

/-- Exact data-instruction agreement between `liftResizableOp` and `Resizable.evalResizable` under
the minimal per-constructor `w`-bit fit condition for in-bounds memory accesses. -/
theorem liftResizableOp_eval {w : ℕ} {o : WordRAM.Op B r} {x : Resizable.RData r}
    (hfit : match o with
      | .load _ a => x.regs a < x.frontier → Fits w (x.mem (x.regs a))
      | .store a s => x.regs a < x.frontier → Fits w (x.regs s)
      | _ => True) :
    (liftResizableOp o).eval w (ofRData w x) =
      (Resizable.evalResizable w o x).map (ofRData w) := by
  have put_eq (d : Fin r) (v : ℕ) :
      (ofRData w x).put w d v = (x.put w d v).map (ofRData w) := by
    unfold Data.put Resizable.RData.put
    split_ifs <;> rfl
  cases o with
  | const d v => exact put_eq d v
  | copy d s => rfl
  | alu f d args =>
    simp only [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, bind, ofRData]
    cases B.interp w f (x.regs ∘ args) with
    | none => rfl
    | some v => exact put_eq d v
  | load d a =>
    by_cases ha : x.regs a < x.frontier <;>
      simp [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, ofRData,
        WordTape.read?, ha, Data.put, hfit, Resizable.RData.set, Data.set]
  | store a s =>
    by_cases ha : x.regs a < x.frontier
    · simpa [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, ofRData,
        WordTape.write?, ha, hfit ha, Resizable.RData.write] using ofRData_setTape w x x.frontier _
    · simp [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, ofRData,
        WordTape.write?, ha]

private theorem liftResizableOp_eval_eq_some {w : ℕ} {o : WordRAM.Op B r} {x y : Data Unit r}
    (hz : ∀ a, (x.tapes ()).frontier ≤ a → (x.tapes ()).mem a = 0)
    (h : (liftResizableOp o).eval w x = some y) :
    Resizable.evalResizable w o (toRData x) = some (toRData y) ∧
      (y.tapes ()).width = (x.tapes ()).width ∧
      ∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0 := by
  have hrest : Resizable.evalResizable w o (toRData x) = some (toRData y) ∧
      ∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0 := by
    cases o with
    | const d v =>
      obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
      exact ⟨Resizable.RData.put_of_fits hv, hz⟩
    | copy d s =>
      cases h
      exact ⟨rfl, hz⟩
    | alu f d args =>
      obtain ⟨v, hv, hput⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hput
      exact ⟨Option.bind_eq_some_iff.mpr ⟨v, hv, Resizable.RData.put_of_fits hf⟩, hz⟩
    | load d a =>
      obtain ⟨v, hr, hput⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, rfl⟩ := WordTape.read?_eq_some.mp hr
      obtain ⟨-, rfl⟩ := Data.put_eq_some.mp hput
      exact ⟨by simp [Resizable.evalResizable, toRData, ha, Resizable.RData.set, Data.set], hz⟩
    | store a s =>
      obtain ⟨t', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ha, -, rfl⟩ := WordTape.write?_eq_some.mp hw
      refine ⟨by simp [Resizable.evalResizable, toRData, ha, Resizable.RData.write, Data.setTape],
        fun b hb => ?_⟩
      simp only [Data.setTape, Function.update_self] at hb ⊢
      rw [Function.update_of_ne (by omega)]
      exact hz b hb
  exact ⟨hrest.1, Op.eval_width_eq h (), hrest.2⟩

private theorem rDemonicExec_join {w L_peak n₂ : ℕ} {c₂ : Resizable.RCode B r}
    {Q P : Resizable.RData r → Prop}
    (ih₂ : ∀ y, Q y → (ofRData w y).Bounded w → CodeExecPeak w (liftRCode c₂) (ofRData w y)
      (fun z peak₂ => P (toRData z) ∧ (z.tapes ()).width = w ∧ peak₂ () ≤ L_peak ∧ z.Bounded w) n₂)
    (y : Data Unit r) (peak₁ : Unit → ℕ)
    (hy : Q (toRData y) ∧ (y.tapes ()).width = w ∧ peak₁ () ≤ L_peak ∧ y.Bounded w) :
    CodeExecPeak w (liftRCode c₂) y (fun z peak₂ => P (toRData z) ∧ (z.tapes ()).width = w ∧
      max (peak₁ ()) (peak₂ ()) ≤ L_peak ∧ z.Bounded w) n₂ := by
  obtain ⟨hq, hw, hp₁, hby⟩ := hy
  rw [← ofRData_toRData hw] at hby ⊢
  exact (ih₂ _ hq hby).mono
    (fun _ _ ⟨hz, hzw, hp₂, hbz⟩ => ⟨hz, hzw, Nat.max_le.mpr ⟨hp₁, hp₂⟩, hbz⟩) le_rfl

/-- Transport a `rand`-free `Cslib.WordRAM.Resizable.RDemonicExec` derivation into `CodeExecPeak`
on `singleResizableSig` with the identical step bound and peak frontier bound, preserving
`y.Bounded w`. Compose with `CodeExecPeak.program_halts` to obtain `DemonicHaltsPeak`. Requires
`(ofRData w x).Bounded w`, without assuming `Fits w x.frontier`. -/
theorem rDemonicExec_to_codeExecPeak {w L_peak n : ℕ} {c : Resizable.RCode B r}
    {x : Resizable.RData r} {post : Resizable.RData r → Prop}
    (hrf : c.IsRandFree) (hx : (ofRData w x).Bounded w)
    (h : Resizable.RDemonicExec w L_peak c x n post) :
    CodeExecPeak w (liftRCode c) (ofRData w x)
      (fun y peak => post (toRData y) ∧ (y.tapes ()).width = w ∧ peak () ≤ L_peak ∧ y.Bounded w)
      n := by
  induction h with
  | skip hL hp => exact .skip ⟨hp, rfl, hL, hx⟩
  | @op o x y _ hL he hp =>
    have he' := (liftResizableOp_eval (w := w) (o := o) (x := x)
      (match o with
      | .load _ a => fun ha => (hx.2 ()).1 _ ha
      | .store _ s => fun _ => hx.1 s
      | .const .. | .copy .. | .alu .. => trivial)).trans (congrArg (Option.map (ofRData w)) he)
    exact .op he' ⟨hp, rfl, hL, Op.eval_bounded hx he'⟩
  | @grow dst x _ hL hfit hp =>
    refine .grow hfit fun v t' hpush => ?_
    obtain ⟨hwt, hft, hgrow⟩ :=
      (push?_iff_demonicGrow (fun a ha => (hx.2 ()).2 a (by omega))).mp ⟨v, hpush⟩
    have hbt := (hx.2 ()).push? hpush
    refine ⟨by simpa [toRData, ofRData, Data.set, Data.setTape, hft] using hp t'.mem hgrow,
      by simpa [ofRData, Data.set, Data.setTape] using hwt,
      by simpa [ofRData, Data.set, Data.setTape, hft] using hL, fun i => ?_, fun () => ?_⟩
    · rcases eq_or_ne i dst with rfl | hid
      · simpa [ofRData, Data.set] using hfit.of_le (Nat.le_succ _)
      · simpa [ofRData, Data.set, Data.setTape, Function.update_of_ne hid] using hx.1 i
    · simpa [Data.set, Data.setTape] using hbt
  | @shrink x _ hL hpos hp =>
    have he' : (Op.shrink (σ := singleResizableSig) (B := B) (r := r) () rfl).eval w
        (ofRData w x) =
        some (ofRData w ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩) := by
      simpa [Op.eval, ofRData, WordTape.pop?, hpos, clear_succ, clear_zero] using
        ofRData_setTape w x (x.frontier - 1) (Function.update x.mem (x.frontier - 1) 0)
    exact .op he' ⟨hp, rfl, hL, Op.eval_bounded hx he'⟩
  | rand => exact hrf.elim
  | seq _ _ ih₁ ih₂ =>
    exact (ih₁ hrf.1 hx).seq (rDemonicExec_join fun y hy hby => ih₂ y hy hrf.2 hby)
  | branch_pos hc _ ih =>
    exact .branch_pos ((cond_holds_congr_mem ..).mpr hc) (ih hrf.1 hx)
  | branch_neg hc _ ih =>
    exact .branch_neg (mt (cond_holds_congr_mem ..).mp hc) (ih hrf.2 hx)
  | loop_exit hL hc hp =>
    exact .loop_exit (mt (cond_holds_congr_mem ..).mp hc) ⟨hp, rfl, hL, hx⟩
  | @loop_iter cond body _ _ _ _ P hc _ _ ihb ihl =>
    refine (CodeExecPeak.loop_iter
      (post := fun y peak => P (toRData y) ∧ (y.tapes ()).width = w ∧ peak () ≤ L_peak ∧
        y.Bounded w)
      ((cond_holds_congr_mem cond _ _).mpr hc) (ihb hrf hx)
      (rDemonicExec_join (c₂ := .loop cond body) fun y hy hby => ihl y hy hrf hby)).mono
      (fun _ _ h => h) (by omega)
  | loopUntil_exit hL hc hp =>
    exact .loopUntil_exit ((cond_holds_congr_mem ..).mpr hc) ⟨hp, rfl, hL, hx⟩
  | @loopUntil_iter cond body _ _ _ _ P hc _ _ ihb ihl =>
    refine (CodeExecPeak.loopUntil_iter
      (post := fun y peak => P (toRData y) ∧ (y.tapes ()).width = w ∧ peak () ≤ L_peak ∧
        y.Bounded w)
      (mt (cond_holds_congr_mem cond _ _).mp hc) (ihb hrf hx)
      (rDemonicExec_join (c₂ := .loopUntil cond body) fun y hy hby => ihl y hy hrf hby)).mono
      (fun _ _ h => h) (by omega)
  | mono _ hT hPQ ih =>
    exact (ih hrf hx).mono (fun _ _ ⟨hp, hw, hpk, hby⟩ => ⟨hPQ _ hp, hw, hpk, hby⟩) hT

private theorem codeExecPeak_join {w L_peak n₂ : ℕ} {c₂ : Resizable.RCode B r}
    {mid post : Data Unit r → (Unit → ℕ) → Prop}
    (hpeak : ∀ y peak, post y peak → (y.tapes ()).width = w →
      (∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0) → peak () ≤ L_peak)
    (ih₂ : ∀ (y : Data Unit r) (peak₁ : Unit → ℕ), mid y peak₁ → (y.tapes ()).width = w →
      (∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0) →
      (∀ (z : Data Unit r) (peak₂ : Unit → ℕ),
        post z (fun t => max (peak₁ t) (peak₂ t)) → (z.tapes ()).width = w →
        (∀ a, (z.tapes ()).frontier ≤ a → (z.tapes ()).mem a = 0) → peak₂ () ≤ L_peak) →
      Resizable.RDemonicExec w L_peak c₂ (toRData y) n₂ fun z =>
        (∃ peak₂ : Unit → ℕ, post (ofRData w z) (fun t => max (peak₁ t) (peak₂ t))) ∧
          ∀ a, z.frontier ≤ a → z.mem a = 0) :
    (∀ y peak₁, mid y peak₁ → (y.tapes ()).width = w →
      (∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0) → peak₁ () ≤ L_peak) ∧
      ∀ y, (∃ peak₁, mid (ofRData w y) peak₁) ∧ (∀ a, y.frontier ≤ a → y.mem a = 0) →
        Resizable.RDemonicExec w L_peak c₂ y n₂ fun z =>
          (∃ peak, post (ofRData w z) peak) ∧ ∀ a, z.frontier ≤ a → z.mem a = 0 := by
  have step (y : Data Unit r) (peak₁ : Unit → ℕ) (hy : mid y peak₁) (hwy : (y.tapes ()).width = w)
      (hzy : ∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0) :=
    ih₂ y peak₁ hy hwy hzy fun z peak₂ hz' hwz hzz => (Nat.max_le.mp (hpeak z _ hz' hwz hzz)).2
  refine ⟨fun y peak₁ hy hwy hzy => ?_, fun y ⟨⟨peak₁, hy⟩, hzy⟩ => ?_⟩
  · obtain ⟨z, ⟨⟨peak₂, hz'⟩, hzz⟩, _⟩ := (step y peak₁ hy hwy hzy).exists_post_frontier_le
    exact (Nat.max_le.mp (hpeak (ofRData w z) _ hz' rfl hzz)).1
  · exact (step (ofRData w y) peak₁ hy rfl hzy).mono le_rfl fun _ ⟨⟨_, hp⟩, hzz⟩ => ⟨⟨_, hp⟩, hzz⟩

private theorem codeExecPeak_grow_inv {w L_peak : ℕ} {dst : Fin r} {x : Data Unit r}
    {post : Data Unit r → (Unit → ℕ) → Prop} (hw : (x.tapes ()).width = w)
    (hz : ∀ a, (x.tapes ()).frontier ≤ a → (x.tapes ()).mem a = 0)
    (hpeak : ∀ y peak, post y peak → (y.tapes ()).width = w →
      (∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0) → peak () ≤ L_peak)
    (hfit : Fits w ((x.tapes ()).frontier + 1))
    (hp : ∀ v t', (x.tapes ()).push? v = some t' →
      let y := (x.setTape () t').set dst (x.tapes ()).frontier
      post y (fun i => (y.tapes i).frontier)) :
    Resizable.RDemonicExec (B := B) w L_peak (.grow dst) (toRData x) 1 fun y =>
      (∃ peak, post (ofRData w y) peak) ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 := by
  have hpush₀ : (x.tapes ()).push? 0 = some
      ⟨(x.tapes ()).width, (x.tapes ()).frontier + 1,
        Function.update (x.tapes ()).mem (x.tapes ()).frontier 0⟩ :=
    WordTape.push?_eq_some.mpr ⟨fits_zero _, rfl⟩
  have hL : (x.tapes ()).frontier + 1 ≤ L_peak := by
    refine hpeak _ _ (hp 0 _ hpush₀) (by simpa [Data.set, Data.setTape] using hw) fun a ha => ?_
    simp only [Data.set, Data.setTape, Function.update_self] at ha ⊢
    rw [Function.update_of_ne (by omega)]
    exact hz a (by omega)
  refine .grow hL hfit fun mem' hgrow => ⟨⟨fun _ => (x.tapes ()).frontier + 1, ?_⟩, hgrow.2.2⟩
  let t' : WordTape := ⟨w, (x.tapes ()).frontier + 1, mem'⟩
  obtain ⟨v, hpush⟩ := (push?_iff_demonicGrow (t := x.tapes ()) (t' := t')
    fun a ha => hz a (by omega)).mpr ⟨hw.symm, rfl, hw.symm ▸ hgrow⟩
  have hy : ofRData w ⟨Function.update x.regs dst (x.tapes ()).frontier, mem',
      (x.tapes ()).frontier + 1⟩ = (x.setTape () t').set dst (x.tapes ()).frontier :=
    Data.ext rfl (funext fun () => rfl)
  simpa only [toRData, hy, Data.set, Data.setTape, t', Function.update_self] using hp v t' hpush

private theorem codeExecPeak_to_rDemonicExec_aux {w L_peak n : ℕ} {c₀ : Code singleResizableSig B r}
    {x : Data Unit r} {post : Data Unit r → (Unit → ℕ) → Prop}
    (h : CodeExecPeak w c₀ x post n) {c : Resizable.RCode B r} (hc : c₀ = liftRCode c)
    (hw : (x.tapes ()).width = w)
    (hz : ∀ a, (x.tapes ()).frontier ≤ a → (x.tapes ()).mem a = 0)
    (hpeak : ∀ y peak, post y peak → (y.tapes ()).width = w →
      (∀ a, (y.tapes ()).frontier ≤ a → (y.tapes ()).mem a = 0) → peak () ≤ L_peak) :
    Resizable.RDemonicExec w L_peak c (toRData x) n fun y =>
      (∃ peak, post (ofRData w y) peak) ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 := by
  induction h generalizing c with
  | skip hp =>
    cases c <;> cases hc
    exact .skip (hpeak _ _ hp hw hz) ⟨⟨_, by rwa [ofRData_toRData hw]⟩, hz⟩
  | @op _ x₁ _ _ heval hp =>
    cases c <;> cases hc
    · obtain ⟨he', hwy, hzy⟩ := liftResizableOp_eval_eq_some hz heval
      have hwy' := hwy.trans hw
      exact .op (hpeak _ _ hp hwy' hzy) he' ⟨⟨_, by rwa [ofRData_toRData hwy']⟩, hzy⟩
    · obtain ⟨_, hpop, rfl⟩ := Option.map_eq_some_iff.mp heval
      obtain ⟨hpos, rfl⟩ := WordTape.pop?_eq_some.mp hpop
      have hx' : ofRData w ⟨x₁.regs, clear (x₁.tapes ()).mem ((x₁.tapes ()).frontier - 1) 1,
          (x₁.tapes ()).frontier - 1⟩ = x₁.setTape () ⟨(x₁.tapes ()).width,
          (x₁.tapes ()).frontier - 1, Function.update (x₁.tapes ()).mem
            ((x₁.tapes ()).frontier - 1) 0⟩ := by
        rw [clear_succ, clear_zero, Nat.add_zero]
        exact Data.ext rfl (funext fun () => WordTape.ext hw.symm rfl rfl)
      have hzy : ∀ a, (x₁.tapes ()).frontier - 1 ≤ a →
          Function.update (x₁.tapes ()).mem ((x₁.tapes ()).frontier - 1) 0 a = 0 := fun a ha => by
        rw [Function.update_apply]
        exact ite_eq_left_iff.mpr fun hne => hz a (by omega)
      have hL := hpeak _ _ hp (by simpa [Data.setTape] using hw) (by simpa [Data.setTape] using hzy)
      exact .shrink hL hpos ⟨⟨fun t => (x₁.tapes t).frontier, hx' ▸ hp⟩, by
        simpa [toRData, clear_succ, clear_zero, Nat.add_zero] using hzy⟩
  | grow hfit hp =>
    cases c <;> cases hc
    exact codeExecPeak_grow_inv hw hz hpeak hfit hp
  | seq _ _ ih₁ ih₂ =>
    cases c <;> cases hc
    obtain ⟨hpk₁, hcont⟩ := codeExecPeak_join hpeak fun y p₁ hy => ih₂ y p₁ hy rfl
    exact .seq (ih₁ rfl hw hz hpk₁) hcont
  | branch_pos hcond _ ih =>
    cases c <;> cases hc
    exact .branch_pos ((cond_holds_congr_mem ..).mp hcond) (ih rfl hw hz hpeak)
  | branch_neg hcond _ ih =>
    cases c <;> cases hc
    exact .branch_neg (mt (cond_holds_congr_mem ..).mpr hcond) (ih rfl hw hz hpeak)
  | loop_exit hcond hp =>
    cases c <;> cases hc
    exact .loop_exit (hpeak _ _ hp hw hz) (mt (cond_holds_congr_mem ..).mpr hcond)
      ⟨⟨_, by rwa [ofRData_toRData hw]⟩, hz⟩
  | loop_iter hcond _ _ ihb ihl =>
    cases c <;> cases hc
    obtain ⟨hpk₁, hcont⟩ :=
      codeExecPeak_join (c₂ := .loop _ _) hpeak fun y p₁ hy => ihl y p₁ hy rfl
    exact (Resizable.RDemonicExec.loop_iter ((cond_holds_congr_mem ..).mp hcond)
      (ihb rfl hw hz hpk₁) hcont).mono (by omega) fun _ h => h
  | loopUntil_exit hcond hp =>
    cases c <;> cases hc
    exact .loopUntil_exit (hpeak _ _ hp hw hz) ((cond_holds_congr_mem ..).mp hcond)
      ⟨⟨_, by rwa [ofRData_toRData hw]⟩, hz⟩
  | loopUntil_iter hcond _ _ ihb ihl =>
    cases c <;> cases hc
    obtain ⟨hpk₁, hcont⟩ := codeExecPeak_join (c₂ := .loopUntil _ _) hpeak
      fun y p₁ hy => ihl y p₁ hy rfl
    exact (Resizable.RDemonicExec.loopUntil_iter (mt (cond_holds_congr_mem ..).mpr hcond)
      (ihb rfl hw hz hpk₁) hcont).mono (by omega) fun _ h => h
  | mono _ hsub hb ih =>
    exact (ih hc hw hz fun y peak hy => hpeak y peak (hsub y peak hy)).mono hb
      fun _ ⟨⟨peak, hp⟩, hzy⟩ => ⟨⟨peak, hsub _ peak hp⟩, hzy⟩

/-- Reverse transport from `CodeExecPeak` on `liftRCode c` back to
`Cslib.WordRAM.Resizable.RDemonicExec` with identical step bound and peak frontier bound `L_peak`,
preserving zeroed cells at or above the final frontier. Requires tape cell width `w`, zeroed cells
at or above the initial frontier, and the peak bound `hpeak`, with no `Fits` or
`Resizable.RCode.IsRandFree` hypothesis. -/
theorem codeExecPeak_to_rDemonicExec {w L_peak n : ℕ} {c : Resizable.RCode B r}
    {x : Data Unit r} {post : Data Unit r → (Unit → ℕ) → Prop}
    (hw : (x.tapes ()).width = w)
    (hz : ∀ a, (x.tapes ()).frontier ≤ a → (x.tapes ()).mem a = 0)
    (h : CodeExecPeak w (liftRCode c) x post n)
    (hpeak : ∀ y peak, post y peak → peak () ≤ L_peak) :
    Resizable.RDemonicExec w L_peak c (toRData x) n fun y =>
      (∃ peak, post (ofRData w y) peak) ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 :=
  codeExecPeak_to_rDemonicExec_aux h rfl hw hz fun y peak hy _ _ => hpeak y peak hy

end Tape

end Cslib.WordRAM

end
