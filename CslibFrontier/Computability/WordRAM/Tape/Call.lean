/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Tape.Adapter

/-!
# Composable subroutine call lowering

This module lowers a flat callee program `Cslib.WordRAM.Tape.Program σ_c B r_c` into a caller
program over signature `σ_p`, basis `B`, and `r_p` registers using per-port virtual tape adapters
from `CslibFrontier.Computability.WordRAM.Tape.Adapter`.

Non-interference (`Cslib.WordRAM.Tape.AdaptersValid`) is stated semantically over owned index sets
on shared backing tapes rather than forcing distinct backing indices. A caller can therefore carve
multiple disjoint writable fixed slices and a disjoint resizable tail slice out of a single caller
tape while also permitting unrestricted aliasing among read-only adapters. Simulation soundness
(`Cslib.WordRAM.Tape.compileCall_sound`) composes directly in `Cslib.WordRAM.Tape.DemonicHaltsPeak`,
preserving `Cslib.WordRAM.Tape.CallFrame` (including `WordTape.Bounded`) and tight per-tape peak
frontiers via `Cslib.WordRAM.Tape.CallPeak`.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec` and `Cslib.WordRAM.Resizable`.

## Main definitions

* `Cslib.WordRAM.Tape.AdaptersValid`: injectivity, register, scratch, and parameter disjointness,
  and disjointness of every writable adapter's owned region from all other adapters on the same tape
  (including read-only ones; read-only adapters may freely overlap).
* `Cslib.WordRAM.Tape.CallFrame`: whole-call preservation relation on caller registers, untouched
  tapes, cell widths, boundedness, non-resizable frontiers, and cells outside writable adapter
  regions.
* `Cslib.WordRAM.Tape.CallPeak`: whole-call caller peak-frontier summary relating callee peaks and
  virtual frontier deltas to caller peaks.
* `Cslib.WordRAM.Tape.compiledInstrWidth`: flat instruction width emitted for a single callee
  instruction under a given adapter family and register map.
* `Cslib.WordRAM.Tape.compileCall`: flat subroutine lowering that clears the mapped callee register
  bank to `0`, expands each instruction via its adapter at cumulative offsets, appends a trailing
  self-loop trap for out-of-bounds control flow, and redirects `Instr.halt` to the exit address.

## Main results

* `Cslib.WordRAM.Tape.length_compileCall`: exact instruction count emitted by `compileCall`,
  independent of `entryPc`.
* `Cslib.WordRAM.Tape.compileCall_sound`: `DemonicHaltsPeak`-to-`DemonicHaltsPeak` simulation of a
  callee inside an enclosing caller program within `r_c + dilation * bound + contBound` steps,
  establishing the callee postcondition on final adapter views together with `CallFrame` and
  `CallPeak`.
-/

public section

namespace Cslib.WordRAM.Tape

/-! ## Call validity, frame preservation, and peak summary -/

/-- Well-formedness and region-disjointness side conditions for compiling a subroutine call with
`adapters` and `regMap` from initial caller register file `initRegs`. Read-only adapters may alias
arbitrarily; distinct adapters sharing a backing tape must own disjoint cell indices whenever at
least one is writable. -/
structure AdaptersValid {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (initRegs : Fin r_p → ℕ) : Prop where
  /-- Distinct callee registers occupy distinct caller registers. -/
  regMap_inj : Function.Injective regMap
  /-- Mapped callee registers do not collide with any adapter's scratch set. -/
  scratch_disjoint_regs : ∀ i (c : Fin r_c), regMap c ∉ (adapters i).scratch
  /-- Mapped callee registers do not collide with any adapter's parameter registers. -/
  param_disjoint_regs : ∀ i (c : Fin r_c), regMap c ∉ (adapters i).paramRegs
  /-- Adapter scratch sets do not overwrite any adapter's parameter registers. -/
  param_disjoint_scratch : ∀ i j {r}, r ∈ (adapters i).paramRegs → r ∉ (adapters j).scratch
  /-- Writable adapters are index-disjoint from all other adapters targeting the same tape. -/
  region_disjoint : ∀ i j, i ≠ j → (σ_c i).canWrite = true →
    (adapters i).target = (adapters j).target →
    ∀ idx, ¬ ((adapters i).owns initRegs idx ∧ (adapters j).owns initRegs idx)

/-- Whole-call frame preservation relating caller machine data `x` on entry to `y` on exit. -/
structure CallFrame {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (x y : Data ι_p r_p) : Prop where
  /-- Caller registers outside `Set.range regMap` and all adapter scratch sets are unchanged. -/
  regs_eq : ∀ r, r ∉ Set.range regMap → (∀ i, r ∉ (adapters i).scratch) → y.regs r = x.regs r
  /-- Caller tapes not targeted by any writable adapter are completely unchanged. -/
  untouched_tapes : ∀ t, (∀ i, (σ_c i).canWrite = true → (adapters i).target ≠ t) →
    y.tapes t = x.tapes t
  /-- Every caller tape retains its initial cell width. -/
  width_eq : ∀ t, (y.tapes t).width = (x.tapes t).width
  /-- Every caller tape remains bounded when it starts bounded. -/
  bounded : ∀ t, (x.tapes t).Bounded → (y.tapes t).Bounded
  /-- Every caller tape without a resizable adapter retains its initial frontier. -/
  frontier_eq : ∀ t,
    (∀ i, (adapters i).target = t → (σ_c i).canGrow = false ∧ (σ_c i).canShrink = false) →
    (y.tapes t).frontier = (x.tapes t).frontier
  /-- Cells outside every writable adapter's owned region on `t` retain their initial values. -/
  unowned_mem_eq : ∀ t idx,
    (∀ i, (σ_c i).canWrite = true → (adapters i).target = t → ¬ (adapters i).owns x.regs idx) →
    (y.tapes t).mem idx = (x.tapes t).mem idx

/-- Whole-call caller peak-frontier summary relating entry state `x`, exit state `y`, callee peak
frontiers `calleePeak`, and caller peak frontiers `callPeak`. -/
structure CallPeak {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_p : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p)
    (x y : Data ι_p r_p) (calleePeak : ι_c → ℕ) (callPeak : ι_p → ℕ) : Prop where
  /-- Each caller tape's call peak bounds both its entry frontier and its exit frontier. -/
  bounds : ∀ t, (x.tapes t).frontier ≤ callPeak t ∧ (y.tapes t).frontier ≤ callPeak t
  /-- Each caller tape lacking any growable adapter keeps its entry frontier as its peak. -/
  nonGrow_eq : ∀ t, (∀ i, (adapters i).target = t → (σ_c i).canGrow = false) →
    callPeak t = (x.tapes t).frontier
  /-- When `i` is the sole resizable adapter targeting `t`, caller peak growth is bounded by `i`'s
  virtual peak increment above entry. -/
  unique_peak_le : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
    callPeak t ≤ (x.tapes t).frontier + (calleePeak i - ((adapters i).view x).frontier)
  /-- When `i` is the sole resizable adapter targeting `t`, the net caller frontier change equals
  `i`'s net virtual frontier change. -/
  unique_frontier_delta : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
    (y.tapes t).frontier + ((adapters i).view x).frontier =
      (x.tapes t).frontier + ((adapters i).view y).frontier

/-! ## Flat call lowering -/

/-- Exact number of flat caller instructions emitted for a single callee instruction under
`adapters` and `regMap`. -/
@[expose] def compiledInstrWidth {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p) :
    Instr σ_c B r_c → ℕ
  | .op (.load d t a) => ((adapters t).load (regMap d) (regMap a)).size
  | .op (.store t ht a s) => ((adapters t).store ht (regMap a) (regMap s)).size
  | .op (.shrink t ht) => ((adapters t).shrink ht).size
  | .op (.tapeLen d t) => ((adapters t).tapeLen (regMap d)).size
  | .op (.tapeWidth d t) => ((adapters t).tapeWidth (regMap d)).size
  | .grow d t ht => ((adapters t).grow (regMap d) ht).size
  | _ => 1

section Lowering

variable {ι_c ι_p : Type*} {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p : ℕ}

private def clearRegs (regMap : Fin r_c → Fin r_p) : Program σ_p B r_p :=
  (List.finRange r_c).map fun i => .op (.const (regMap i) 0)

private def offsetAt (widths : List ℕ) (k : ℕ) : ℕ :=
  (widths.take k).sum

private theorem offsetAt_succ {α : Type*} (w : α → ℕ) {l : List α} {k : ℕ} {a : α}
    (hk : l[k]? = some a) :
    offsetAt (l.map w) (k + 1) = offsetAt (l.map w) k + w a := by
  simp [offsetAt, List.take_add_one, hk]

variable [DecidableEq ι_p] (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p)
variable (regMap : Fin r_c → Fin r_p) (targetPc : ℕ → ℕ) (exitPc : ℕ)

private def lowerInstr (slotPc : ℕ) : Instr σ_c B r_c → Program σ_p B r_p
  | .op (.const d v) => [.op (.const (regMap d) v)]
  | .op (.copy d s) => [.op (.copy (regMap d) (regMap s))]
  | .op (.alu f d args) => [.op (.alu f (regMap d) (regMap ∘ args))]
  | .op (.load d t a) => ((adapters t).load (regMap d) (regMap a)).assemble slotPc
  | .op (.store t ht a s) => ((adapters t).store ht (regMap a) (regMap s)).assemble slotPc
  | .op (.shrink t ht) => ((adapters t).shrink ht).assemble slotPc
  | .op (.tapeLen d t) => ((adapters t).tapeLen (regMap d)).assemble slotPc
  | .op (.tapeWidth d t) => ((adapters t).tapeWidth (regMap d)).assemble slotPc
  | .grow d t ht => ((adapters t).grow (regMap d) ht).assemble slotPc
  | .jump target => [.jump (targetPc target)]
  | .branch (.eq i j) target => [.branch (.eq (regMap i) (regMap j)) (targetPc target)]
  | .branch (.lt i j) target => [.branch (.lt (regMap i) (regMap j)) (targetPc target)]
  | .halt => [.jump exitPc]
  | .rand dst src => [.rand (regMap dst) (regMap src)]

private theorem length_lowerInstr (slotPc : ℕ) (instr : Instr σ_c B r_c) :
    (lowerInstr adapters regMap targetPc exitPc slotPc instr).length =
      compiledInstrWidth adapters regMap instr := by
  rcases instr with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _) | _ | _ <;>
    simp [lowerInstr, compiledInstrWidth]

private def lowerBody : ℕ → Program σ_c B r_c → Program σ_p B r_p
  | _, [] => []
  | curPc, instr :: rest =>
    lowerInstr adapters regMap targetPc exitPc curPc instr ++
      lowerBody (curPc + compiledInstrWidth adapters regMap instr) rest

private theorem length_lowerBody (curPc : ℕ) (l : Program σ_c B r_c) :
    (lowerBody adapters regMap targetPc exitPc curPc l).length =
      (l.map (compiledInstrWidth adapters regMap)).sum := by
  induction l generalizing curPc with
  | nil => rfl
  | cons instr rest ih =>
    simp [lowerBody, length_lowerInstr, ih]

private theorem contains_lowerBody (curPc k : ℕ) {l : Program σ_c B r_c} {instr : Instr σ_c B r_c}
    (hk : l[k]? = some instr) :
    Cslib.Program.Contains (lowerBody adapters regMap targetPc exitPc curPc l)
      (offsetAt (l.map (compiledInstrWidth adapters regMap)) k)
      (lowerInstr adapters regMap targetPc exitPc
        (curPc + offsetAt (l.map (compiledInstrWidth adapters regMap)) k) instr) := by
  induction l generalizing curPc k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      cases hk
      refine ⟨[], lowerBody adapters regMap targetPc exitPc
        (curPc + compiledInstrWidth adapters regMap instr) tl, ?_, rfl⟩
      simp [lowerBody, offsetAt]
    | succ k =>
      obtain ⟨pre, post, hsplit, hlen⟩ := ih (curPc + compiledInstrWidth adapters regMap hd) k hk
      refine ⟨lowerInstr adapters regMap targetPc exitPc curPc hd ++ pre, post, ?_, ?_⟩
      · simp only [lowerBody, hsplit, List.append_assoc, List.map_cons, offsetAt,
          List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      · simp [length_lowerInstr, hlen, offsetAt]

end Lowering

/-- Compile callee program `callee` for inline execution at `entryPc` in a caller program. Emits a
prologue clearing `regMap 0, ..., regMap (r_c - 1)` to `0`, lowers each instruction using
`adapters`, relocates in-range jumps and branches via cumulative instruction offsets, and rewrites
`Instr.halt` to jump to `entryPc + (compileCall adapters regMap callee entryPc).length`.
Out-of-bounds targets, empty callees, and fall-through past the final instruction redirect to a
trailing self-loop `.jump faultPc` placed one slot before the exit address so they diverge instead
of entering the caller continuation. -/
def compileCall {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (callee : Program σ_c B r_c) (entryPc : ℕ) : Program σ_p B r_p :=
  let widths := callee.map (compiledInstrWidth adapters regMap)
  let bodyPc := entryPc + r_c
  let faultPc := bodyPc + widths.sum
  let exitPc := faultPc + 1
  let targetPc k := if k < callee.length then bodyPc + offsetAt widths k else faultPc
  clearRegs regMap ++ lowerBody adapters regMap targetPc exitPc bodyPc callee ++ [.jump faultPc]

/-- Exact instruction count emitted by `compileCall`, matching the exit offset of
`compileCall_sound` and independent of `entryPc`. -/
theorem length_compileCall {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (callee : Program σ_c B r_c) (entryPc : ℕ) :
    (compileCall adapters regMap callee entryPc).length =
      r_c + (callee.map (compiledInstrWidth adapters regMap)).sum + 1 := by
  simp [compileCall, clearRegs, length_lowerBody, Nat.add_assoc]

/-! ## Simulation soundness -/

private theorem contains_trans {α : Type*} {p q r : List α} {a b : ℕ}
    (hpq : Cslib.Program.Contains p a q) (hqr : Cslib.Program.Contains q b r) :
    Cslib.Program.Contains p (a + b) r := by
  obtain ⟨p₁, p₂, rfl, rfl⟩ := hpq
  obtain ⟨q₁, q₂, rfl, rfl⟩ := hqr
  exact ⟨p₁ ++ q₁, q₂ ++ p₂, by simp [List.append_assoc], by simp⟩

private theorem demonicHaltsPeak_pc_lt {ι : Type*} [DecidableEq ι] {w bound : ℕ}
    {σ : TapeSig ι} {B : Basis} {r : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} (h : DemonicHaltsPeak w p s post bound) :
    s.pc < p.length := by
  cases h with
  | halt hpc | op hpc | grow hpc | jump hpc | branch hpc =>
    exact (List.getElem?_eq_some_iff.mp hpc).1

private theorem demonicHaltsPeak_exists_post {ι : Type*} [DecidableEq ι] {w bound : ℕ}
    {σ : TapeSig ι} {B : Basis} {r : ℕ} {p : Program σ B r} {s : State ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop} (h : DemonicHaltsPeak w p s post bound) :
    ∃ fin peak, post fin peak := by
  induction h with
  | halt _ hp => exact ⟨_, _, hp⟩
  | op _ _ _ ih =>
    obtain ⟨fin, _, hp⟩ := ih
    exact ⟨fin, _, hp⟩
  | jump _ _ ih | branch _ _ ih => exact ih
  | grow _ _ _ ih =>
    obtain ⟨fin, _, hp⟩ := ih 0 _ (WordTape.push?_eq_some.mpr ⟨fits_zero _, rfl⟩)
    exact ⟨fin, _, hp⟩

private theorem drop_init_peak {ι : Type*} [DecidableEq ι] {w bound pc : ℕ}
    {σ : TapeSig ι} {B : Basis} {r : ℕ} {p : Program σ B r} {x : Data ι r}
    {post : TapeStore ι → (ι → ℕ) → Prop}
    (h : DemonicHaltsPeak w p ⟨pc, x⟩
      (fun fin pk => post fin (fun t => max (x.tapes t).frontier (pk t))) bound) :
    DemonicHaltsPeak w p ⟨pc, x⟩ post bound :=
  h.le_peak.mono (fun _ pk ⟨hp, hle⟩ => by
    rwa [show (fun t => max (x.tapes t).frontier (pk t)) = pk from
      funext fun t => Nat.max_eq_right (hle t).1] at hp) le_rfl

private theorem assoc_peak {ι_p : Type*} {p₁ p₂ p₃ : ι_p → ℕ} :
    (fun t => max (p₁ t) (max (p₂ t) (p₃ t))) = fun t => max (max (p₁ t) (p₂ t)) (p₃ t) :=
  funext fun _ => (Nat.max_assoc _ _ _).symm

section SimHelpers

variable {ι_c ι_p : Type*} [DecidableEq ι_p] {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p}
variable {B : Basis} {r_c r_p w : ℕ}
variable {adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p} {regMap : Fin r_c → Fin r_p}

private theorem headroom_now [DecidableEq ι_c] {bound : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) {callee : Program σ_c B r_c}
    {s : State ι_c r_c} {regs : Fin r_p → ℕ} {post : TapeStore ι_c → (ι_c → ℕ) → Prop}
    (h : DemonicHaltsPeak w callee s
      (fun fin peak => post fin peak ∧ ∀ i, (adapters i).headroom w regs (peak i)) bound)
    (i : ι_c) : (adapters i).headroom w regs (s.data.tapes i).frontier := by
  obtain ⟨_, peak, ⟨-, hh⟩, hle⟩ := demonicHaltsPeak_exists_post h.le_peak
  exact (adapters i).headroom_mono (hle i).1 (hh i)

private theorem callFrame_refl (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p)
    (regMap : Fin r_c → Fin r_p) (x : Data ι_p r_p) : CallFrame adapters regMap x x :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem callPeak_refl (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (x : Data ι_p r_p) :
    CallPeak adapters x x (fun i => ((adapters i).view x).frontier)
      (fun t => (x.tapes t).frontier) :=
  ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, fun _ _ => Nat.le_add_right _ _, fun _ _ => rfl⟩

private theorem callPeak_of_eq {x y z : Data ι_p r_p} {cp₁ cp₂ : ι_c → ℕ} {pk₂ : ι_p → ℕ}
    (htapes : y.tapes = x.tapes)
    (hviews : (fun j => (adapters j).view y) = fun j => (adapters j).view x)
    (hcp : ∀ j, cp₂ j ≤ cp₁ j) (h₂ : CallPeak adapters y z cp₂ pk₂) :
    CallPeak adapters x z cp₁ pk₂ := by
  have hvi j : ((adapters j).view y).frontier = ((adapters j).view x).frontier := by
    rw [congrFun hviews j]
  refine ⟨fun t => by simpa [htapes] using h₂.bounds t,
    fun t hng => by simpa [htapes] using h₂.nonGrow_eq t hng, fun {t i} ht huniq => ?_,
    fun {t i} ht huniq => by simpa [htapes, hvi i] using h₂.unique_frontier_delta ht huniq⟩
  have h1 := h₂.unique_peak_le ht huniq
  have h2 := hcp i
  rw [htapes, hvi i] at h1
  omega

private theorem callPeak_step {k : ι_c} {x y z : Data ι_p r_p} {cp₂ : ι_c → ℕ} {pk₁ pk₂ : ι_p → ℕ}
    (hother_t : ∀ t, t ≠ (adapters k).target → y.tapes t = x.tapes t)
    (hother_v : ∀ j, j ≠ k → (adapters j).view y = (adapters j).view x)
    (hpk₁_other : ∀ t, t ≠ (adapters k).target → pk₁ t = (x.tapes t).frontier)
    (hmode : ((y.tapes (adapters k).target).frontier = (x.tapes (adapters k).target).frontier ∧
        ((adapters k).view y).frontier = ((adapters k).view x).frontier ∧
        pk₁ (adapters k).target = (x.tapes (adapters k).target).frontier) ∨
      ((σ_c k).canGrow = true ∧
        (y.tapes (adapters k).target).frontier = (x.tapes (adapters k).target).frontier + 1 ∧
        ((adapters k).view y).frontier = ((adapters k).view x).frontier + 1 ∧
        pk₁ (adapters k).target = (y.tapes (adapters k).target).frontier) ∨
      ((σ_c k).canShrink = true ∧
        (y.tapes (adapters k).target).frontier + 1 = (x.tapes (adapters k).target).frontier ∧
        ((adapters k).view y).frontier + 1 = ((adapters k).view x).frontier ∧
        pk₁ (adapters k).target = (x.tapes (adapters k).target).frontier))
    (hle : ((adapters k).view y).frontier ≤ cp₂ k) (h₂ : CallPeak adapters y z cp₂ pk₂) :
    CallPeak adapters x z (fun j => max ((adapters j).view x).frontier (cp₂ j))
      (fun t => max (pk₁ t) (pk₂ t)) := by
  have huniqEq : ∀ {i}, (adapters i).target = (adapters k).target →
      (∀ j, j ≠ i → (adapters j).target = (adapters k).target →
        (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
      ((σ_c k).canGrow = true ∨ (σ_c k).canShrink = true) → i = k := fun _ huniq hres =>
    by_contra fun hik =>
      have ⟨hg, hs⟩ := huniq k (Ne.symm hik) rfl
      hres.elim (fun h => Bool.false_ne_true (hg.symm.trans h))
        (fun h => Bool.false_ne_true (hs.symm.trans h))
  refine ⟨fun t => ?_, fun t hng => ?_, fun {t i} ht huniq => ?_, fun {t i} ht huniq => ?_⟩
  · have hb := h₂.bounds t
    rcases eq_or_ne t (adapters k).target with rfl | hne
    · rcases hmode with ⟨hf, -, hp⟩ | ⟨-, hf, -, hp⟩ | ⟨-, hf, -, hp⟩ <;> omega
    · rw [hother_t t hne] at hb
      rw [hpk₁_other t hne]
      omega
  · have hng₂ := h₂.nonGrow_eq t hng
    rcases eq_or_ne t (adapters k).target with rfl | hne
    · have hk := hng k rfl
      rcases hmode with ⟨hf, -, hp⟩ | ⟨hcg, -⟩ | ⟨-, hf, -, hp⟩
      · omega
      · exact absurd hcg (by simp [hk])
      · omega
    · rw [hother_t t hne] at hng₂
      rw [hpk₁_other t hne, hng₂, Nat.max_self]
  · have hup := h₂.unique_peak_le ht huniq
    rcases eq_or_ne t (adapters k).target with rfl | hne
    · rcases hmode with ⟨hf, hv, hp⟩ | ⟨hcg, hf, hv, hp⟩ | ⟨hcs, hf, hv, hp⟩
      · rcases eq_or_ne i k with rfl | hik
        · omega
        · rw [hother_v i hik] at hup
          omega
      · rcases huniqEq ht huniq (Or.inl hcg) with rfl
        omega
      · rcases huniqEq ht huniq (Or.inr hcs) with rfl
        omega
    · have hik : i ≠ k := fun h => hne (h ▸ ht.symm)
      rw [hother_t t hne, hother_v i hik] at hup
      rw [hpk₁_other t hne]
      omega
  · have hd := h₂.unique_frontier_delta ht huniq
    rcases eq_or_ne t (adapters k).target with rfl | hne
    · rcases hmode with ⟨hf, hv, -⟩ | ⟨hcg, hf, hv, -⟩ | ⟨hcs, hf, hv, -⟩
      · rcases eq_or_ne i k with rfl | hik
        · omega
        · rw [hother_v i hik] at hd
          omega
      · rcases huniqEq ht huniq (Or.inl hcg) with rfl
        omega
      · rcases huniqEq ht huniq (Or.inr hcs) with rfl
        omega
    · have hik : i ≠ k := fun h => hne (h ▸ ht.symm)
      rw [hother_t t hne, hother_v i hik] at hd
      exact hd

private theorem param_regs_eq {x y : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hfr : CallFrame adapters regMap x y) (i : ι_c) {r : Fin r_p}
    (hr : r ∈ (adapters i).paramRegs) : y.regs r = x.regs r :=
  hfr.regs_eq r (fun ⟨c, hc⟩ => hv.param_disjoint_regs i c (hc ▸ hr))
    (fun j => hv.param_disjoint_scratch i j hr)

private theorem callFrame_trans {x y z : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hxy : CallFrame adapters regMap x y) (hyz : CallFrame adapters regMap y z) :
    CallFrame adapters regMap x z := by
  refine ⟨fun r hr hs => (hyz.regs_eq r hr hs).trans (hxy.regs_eq r hr hs),
    fun t ht => (hyz.untouched_tapes t ht).trans (hxy.untouched_tapes t ht),
    fun t => (hyz.width_eq t).trans (hxy.width_eq t),
    fun t h => hyz.bounded t (hxy.bounded t h),
    fun t ht => (hyz.frontier_eq t ht).trans (hxy.frontier_eq t ht), fun t idx hi => ?_⟩
  refine (hyz.unowned_mem_eq t idx fun i hw ht hown => hi i hw ht ?_).trans
    (hxy.unowned_mem_eq t idx hi)
  exact ((adapters i).owns_congr (fun _ => param_regs_eq hv hxy i) idx).mpr hown

private theorem callFrame_of_regs {x y : Data ι_p r_p}
    (hreg : ∀ r, r ∉ Set.range regMap → (∀ i, r ∉ (adapters i).scratch) → y.regs r = x.regs r)
    (htapes : y.tapes = x.tapes) : CallFrame adapters regMap x y :=
  ⟨hreg, fun _ _ => by rw [htapes], fun _ => by rw [htapes], fun _ h => htapes ▸ h,
    fun _ _ => by rw [htapes], fun _ _ _ => by rw [htapes]⟩

private theorem callFrame_of_mutates {i : ι_c} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    (hallow : ∀ r ∈ allowed, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch)
    (hmut : MutatesOnly (adapters i).target (σ_c i) (adapters i).owns allowed x y) :
    CallFrame adapters regMap x y := by
  refine ⟨fun r hr hs => hmut.regs_eq r fun ha => (hallow r ha).elim hr (hs i), fun t ht => ?_,
    fun t => ?_, fun t h => ?_, fun t ht => ?_, fun t idx hi => ?_⟩
  · rcases eq_or_ne t (adapters i).target with rfl | hne
    · exact hmut.readOnly_eq (Bool.eq_false_iff.mpr fun hw => ht i hw rfl)
    · exact hmut.other_tapes t hne
  · rcases eq_or_ne t (adapters i).target with rfl | hne
    · exact hmut.width_eq
    · rw [hmut.other_tapes t hne]
  · rcases eq_or_ne t (adapters i).target with rfl | hne
    · exact hmut.bounded h
    · exact (hmut.other_tapes t hne).symm ▸ h
  · rcases eq_or_ne t (adapters i).target with rfl | hne
    · obtain ⟨hng, hns⟩ := ht i rfl
      exact le_antisymm (hmut.frontier_le hng) (hmut.le_frontier hns)
    · rw [hmut.other_tapes t hne]
  · rcases eq_or_ne t (adapters i).target with rfl | hne
    · cases hcw : (σ_c i).canWrite
      · rw [hmut.readOnly_eq hcw]
      · exact hmut.mem_eq idx (hi i hcw rfl)
    · rw [hmut.other_tapes t hne]

private theorem transport_valid {x y : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hframe : CallFrame adapters regMap x y) :
    AdaptersValid adapters regMap y.regs ∧
      ∀ i pk, (adapters i).headroom w x.regs pk → (adapters i).headroom w y.regs pk := by
  have hparam i r := param_regs_eq hv hframe i (r := r)
  refine ⟨⟨hv.regMap_inj, hv.scratch_disjoint_regs, hv.param_disjoint_regs,
    hv.param_disjoint_scratch, fun i j hij hwi ht idx ⟨hi, hj⟩ =>
      hv.region_disjoint i j hij hwi ht idx
        ⟨((adapters i).owns_congr (hparam i) idx).mpr hi,
         ((adapters j).owns_congr (hparam j) idx).mpr hj⟩⟩,
    fun i pk => (adapters i).headroom_congr (hparam i)⟩

private theorem other_adapter_preserved {i j : ι_c} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    (hij : j ≠ i) (hwi : (σ_c i).canWrite = true) (hv : AdaptersValid adapters regMap x.regs)
    (hallow : ∀ r ∈ allowed, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch)
    (hmut : MutatesOnly (adapters i).target (σ_c i) (adapters i).owns allowed x y) :
    (adapters j).view y = (adapters j).view x ∧ ((adapters j).inv x → (adapters j).inv y) := by
  have hparam : ∀ r ∈ (adapters j).paramRegs, y.regs r = x.regs r := fun r hr =>
    hmut.regs_eq r fun ha => (hallow r ha).elim
      (fun ⟨c, hc⟩ => hv.param_disjoint_regs j c (hc ▸ hr))
      (hv.param_disjoint_scratch j i hr)
  rcases eq_or_ne (adapters i).target (adapters j).target with ht | ht
  · refine (adapters j).view_congr hparam (ht ▸ hmut.width_eq)
      (fun idx hj => ?_) (fun hne idx hj => ?_)
    · rw [← ht]
      exact hmut.mem_eq idx fun hi => hv.region_disjoint i j hij.symm hwi ht idx ⟨hi, hj⟩
    · by_contra hlt
      have hge : min (x.tapes (adapters i).target).frontier (y.tapes (adapters i).target).frontier ≤
          idx := by
        rw [ht]
        omega
      exact hv.region_disjoint i j hij.symm hwi ht idx
        ⟨hmut.frontier_suffix (ht ▸ hne) idx hge, hj⟩
  · have heq : y.tapes (adapters j).target = x.tapes (adapters j).target :=
      hmut.other_tapes _ (Ne.symm ht)
    exact (adapters j).view_congr hparam (by rw [heq]) (fun _ _ => by rw [heq])
      (fun hne => absurd (by rw [heq]) hne)

private theorem clearList_sound {pc contBound : ℕ} (regMap : Fin r_c → Fin r_p)
    {caller : Program σ_p B r_p} {l : List (Fin r_c)} {x : Data ι_p r_p}
    {post : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hp : Cslib.Program.Contains caller pc (l.map fun i => .op (.const (regMap i) 0)))
    (hcont : ∀ y, (∀ i ∈ l, y.regs (regMap i) = 0) →
      (∀ r, (∀ i ∈ l, r ≠ regMap i) → y.regs r = x.regs r) →
      y.tapes = x.tapes → DemonicHaltsPeak w caller ⟨pc + l.length, y⟩ post contBound) :
    DemonicHaltsPeak w caller ⟨pc, x⟩ post (l.length + contBound) := by
  induction l generalizing pc x post with
  | nil =>
    have h0 := hcont x (fun _ h => nomatch h) (fun _ _ => rfl) rfl
    simpa only [List.length_nil, Nat.add_zero, Nat.zero_add] using h0
  | cons a tl ih =>
    have hstep : (Op.const (σ := σ_p) (B := B) (regMap a) 0).eval w x = some (x.set (regMap a) 0) :=
      Data.put_eq_some.mpr ⟨fits_zero w, rfl⟩
    rw [List.length_cons, Nat.add_right_comm]
    refine .op hp.head hstep (ih hp.cons_tail fun y hzero hkeep htapes => ?_)
    have hzAll : ∀ i ∈ a :: tl, y.regs (regMap i) = 0 := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | htl
      · by_cases hmem : ∃ j ∈ tl, regMap i = regMap j
        · obtain ⟨j, hj, heq⟩ := hmem
          exact heq ▸ hzero j hj
        · push Not at hmem
          simpa [Data.set] using hkeep (regMap i) hmem
      · exact hzero i htl
    have hkAll : ∀ r, (∀ i ∈ a :: tl, r ≠ regMap i) → y.regs r = x.regs r := by
      intro r hr
      rw [hkeep r fun i hi => hr i (List.mem_cons_of_mem a hi)]
      simp [Data.set, Function.update_of_ne (hr a List.mem_cons_self)]
    have hc : DemonicHaltsPeak w caller ⟨pc + 1 + tl.length, y⟩ post contBound := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcont y hzAll hkAll htapes
    exact hc.le_peak.mono (fun _ pk ⟨hpost, hle⟩ => by
      rwa [show (fun t => max (x.tapes t).frontier (pk t)) = pk from
        funext fun t => Nat.max_eq_right (htapes ▸ (hle t).1)]) le_rfl

private theorem mul_step_le {a d b c : ℕ} (h : a ≤ d) : a + (d * b + c) ≤ d * (b + 1) + c := by
  rw [Nat.mul_succ]
  omega

private theorem mul_step_le_right {d b c : ℕ} (h : 1 ≤ d) : d * b + c + 1 ≤ d * (b + 1) + c := by
  rw [Nat.mul_succ]
  omega

private theorem views_of_frame_tapes {x y : Data ι_p r_p}
    (hv : AdaptersValid adapters regMap x.regs)
    (hfr : CallFrame adapters regMap x y) (htapes : y.tapes = x.tapes) (j : ι_c) :
    (adapters j).view y = (adapters j).view x ∧ ((adapters j).inv x → (adapters j).inv y) :=
  (adapters j).view_congr (fun _ => param_regs_eq hv hfr j)
    (by rw [htapes]) (fun _ _ => by rw [htapes]) (fun hne => absurd (by rw [htapes]) hne)

private theorem lift_read {slotPc nextPc dilation bound contBound : ℕ}
    {caller : Program σ_p B r_p} {x : Data ι_p r_p} {s : Data ι_c r_c}
    {code : Code σ_p B r_p} {d : Fin r_c} {i : ι_c} {v : ℕ}
    {post : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hsteps : (adapters i).maxSteps ≤ dilation) (hnextPc : slotPc + code.size = nextPc)
    (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (htapes : (fun j => (adapters j).view x) = s.tapes)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hc : Cslib.Program.Contains caller slotPc (code.assemble slotPc))
    (hex : CodeExecPeak w code x (fun y pk =>
      y.regs (regMap d) = v ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ regMap d → r ∉ (adapters i).scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier) (adapters i).maxSteps)
    (hcont : ∀ z, (∀ c, z.regs (regMap c) = Function.update s.regs d v c) →
      (fun j => (adapters j).view z) = s.tapes → (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, (s.tapes j).frontier ≤ cp₂ j) → CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.tapes j).frontier (cp₂ j))
          (fun t => max (x.tapes t).frontier (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, z⟩
        (fun fin pk₂ => post fin (fun t => max (x.tapes t).frontier (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  refine (hex.assemble_sound hc fun z pk₁ ⟨hd, hzt, hkeep, hpk⟩ => ?_).mono (fun _ _ h => h)
    (mul_step_le hsteps)
  have hpkEq : pk₁ = fun t => (x.tapes t).frontier := funext hpk
  subst hpkEq
  rw [hnextPc]
  have hframe := callFrame_of_regs (adapters := adapters) (regMap := regMap)
    (fun r hr hs => hkeep r (fun h => hr ⟨d, h.symm⟩) (hs i)) hzt
  have hvi := views_of_frame_tapes hv hframe hzt
  have hveq : (fun j => (adapters j).view z) = fun j => (adapters j).view x :=
    funext fun j => (hvi j).1
  refine hcont z (fun c => ?_) (hveq.trans htapes) (fun j => (hvi j).2 (hinv j)) hframe
    fun _ _ _ _ h₂ => ?_
  · rcases eq_or_ne c d with rfl | hne
    · simpa using hd
    · rw [Function.update_of_ne hne, hkeep _ (fun h => hne (hv.regMap_inj h))
        (hv.scratch_disjoint_regs i c), hregs c]
  · rw [show (fun t => max (x.tapes t).frontier _) = _ from
      funext fun t => Nat.max_eq_right (hzt ▸ (h₂.bounds t).1)]
    exact callPeak_of_eq hzt hveq (fun j => le_max_right _ _) h₂

private theorem lift_mut [DecidableEq ι_c] {slotPc nextPc dilation bound contBound : ℕ}
    {caller : Program σ_p B r_p} {x : Data ι_p r_p} {s : Data ι_c r_c}
    {code : Code σ_p B r_p} {i : ι_c} {t' : WordTape}
    {post : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hwi : (σ_c i).canWrite = true) (hsteps : (adapters i).maxSteps ≤ dilation)
    (hnextPc : slotPc + code.size = nextPc) (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (htapes : (fun j => (adapters j).view x) = s.tapes)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hc : Cslib.Program.Contains caller slotPc (code.assemble slotPc))
    (hex : CodeExecPeak w code x (fun y pk =>
      (adapters i).view y = t' ∧ (adapters i).inv y ∧
        MutatesOnly (adapters i).target (σ_c i) (adapters i).owns (adapters i).scratch x y ∧
        ((y.tapes (adapters i).target).frontier = (x.tapes (adapters i).target).frontier ∧
            t'.frontier = ((adapters i).view x).frontier ∨
          (σ_c i).canShrink = true ∧
            (y.tapes (adapters i).target).frontier + 1 = (x.tapes (adapters i).target).frontier ∧
            t'.frontier + 1 = ((adapters i).view x).frontier) ∧
        ∀ t, pk t = (x.tapes t).frontier) (adapters i).maxSteps)
    (hcont : ∀ z, (∀ c, z.regs (regMap c) = s.regs c) →
      (fun j => (adapters j).view z) = (s.setTape i t').tapes → (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, ((s.setTape i t').tapes j).frontier ≤ cp₂ j) →
        CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.tapes j).frontier (cp₂ j))
          (fun t => max (x.tapes t).frontier (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, z⟩
        (fun fin pk₂ => post fin (fun t => max (x.tapes t).frontier (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  refine (hex.assemble_sound hc fun z pk₁ ⟨hvi, hinvi, hmut, hfr, hpk⟩ => ?_).mono (fun _ _ h => h)
    (mul_step_le hsteps)
  have hpkEq : pk₁ = fun t => (x.tapes t).frontier := funext hpk
  subst hpkEq
  rw [hnextPc]
  have hallow : ∀ r ∈ (adapters i).scratch, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch :=
    fun _ => Or.inr
  refine hcont z (fun c => (hmut.regs_eq _ (hv.scratch_disjoint_regs i c)).trans (hregs c))
    (funext fun j => ?_) (fun j => ?_) (callFrame_of_mutates hallow hmut)
    fun u cp₂ pk₂ hle h₂ => ?_
  · rcases eq_or_ne j i with rfl | hij
    · simp [Data.setTape, hvi]
    · simp only [Data.setTape, Function.update_of_ne hij, ← congrFun htapes j]
      exact (other_adapter_preserved hij hwi hv hallow hmut).1
  · rcases eq_or_ne j i with rfl | hij
    · exact hinvi
    · exact (other_adapter_preserved hij hwi hv hallow hmut).2 (hinv j)
  · have hlei : ((adapters i).view z).frontier ≤ cp₂ i := by simpa [Data.setTape, hvi] using hle i
    simpa only [← htapes] using callPeak_step hmut.other_tapes
      (fun j hij => (other_adapter_preserved hij hwi hv hallow hmut).1)
      (fun _ _ => rfl)
      (hfr.elim (fun ⟨hf, hvf⟩ => Or.inl ⟨hf, hvi ▸ hvf, rfl⟩)
        (fun ⟨hs, hf, hvf⟩ => Or.inr (Or.inr ⟨hs, hf, hvi ▸ hvf, rfl⟩))) hlei h₂

private theorem lift_scalar {slotPc dilation bound contBound : ℕ}
    {caller : Program σ_p B r_p} {x : Data ι_p r_p} {s : Data ι_c r_c}
    {opP : Op σ_p B r_p} {d : Fin r_c} {v : ℕ} {post : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hv : AdaptersValid adapters regMap x.regs)
    (hinv : ∀ j, (adapters j).inv x) (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (htapes : (fun j => (adapters j).view x) = s.tapes)
    (hpc : caller[slotPc]? = some (.op opP)) (heval : opP.eval w x = some (x.set (regMap d) v))
    (hcont : ∀ z, (∀ c, z.regs (regMap c) = (s.set d v).regs c) →
      (fun j => (adapters j).view z) = s.tapes → (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, (s.tapes j).frontier ≤ cp₂ j) → CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.tapes j).frontier (cp₂ j))
          (fun t => max (x.tapes t).frontier (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨slotPc + 1, z⟩
        (fun fin pk₂ => post fin (fun t => max (x.tapes t).frontier (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  refine (DemonicHaltsPeak.op hpc heval (bound := dilation * bound + contBound) ?_).mono
    (fun _ _ h => h) (mul_step_le_right hdil)
  have hfr : CallFrame adapters regMap x (x.set (regMap d) v) :=
    callFrame_of_regs (fun r hr _ => by
      simp only [Data.set, Function.update_of_ne fun h => hr ⟨d, h.symm⟩]) rfl
  have hvi := views_of_frame_tapes hv hfr rfl
  have hveq : (fun j => (adapters j).view (x.set (regMap d) v)) = fun j => (adapters j).view x :=
    funext fun j => (hvi j).1
  refine hcont (x.set (regMap d) v) (fun c => ?_) (hveq.trans htapes) (fun j => (hvi j).2 (hinv j))
    hfr fun _ _ _ _ h₂ => ?_
  · rcases eq_or_ne c d with rfl | hne
    · simp [Data.set]
    · simp [Data.set, Function.update_of_ne hne, Function.update_of_ne (hv.regMap_inj.ne hne),
        hregs]
  · rw [show (fun t => max (x.tapes t).frontier _) = _ from
      funext fun t => Nat.max_eq_right (h₂.bounds t).1]
    exact callPeak_of_eq (y := x.set (regMap d) v) rfl hveq (fun _ => le_max_right _ _) h₂

private theorem lift_grow [DecidableEq ι_c] {slotPc nextPc dilation bound contBound : ℕ}
    {caller : Program σ_p B r_p} {x : Data ι_p r_p} {s : Data ι_c r_c}
    {d : Fin r_c} {i : ι_c} {ht : (σ_c i).canGrow = true}
    {post : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hsteps : (adapters i).maxSteps ≤ dilation)
    (hnextPc : slotPc + ((adapters i).grow (regMap d) ht).size = nextPc)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (htapes : (fun j => (adapters j).view x) = s.tapes)
    (hhr : (adapters i).headroom w x.regs ((s.tapes i).frontier + 1))
    (hfit : Fits w ((s.tapes i).frontier + 1))
    (hc : Cslib.Program.Contains caller slotPc (((adapters i).grow (regMap d) ht).assemble slotPc))
    (hcont : ∀ v t' y, (s.tapes i).push? v = some t' →
      (∀ c, y.regs (regMap c) = ((s.setTape i t').set d (s.tapes i).frontier).regs c) →
      (fun j => (adapters j).view y) = (s.setTape i t').tapes → (∀ j, (adapters j).inv y) →
      CallFrame adapters regMap x y →
      (∀ u cp₂ pk₂, (∀ j, ((s.setTape i t').tapes j).frontier ≤ cp₂ j) →
        CallPeak adapters y u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.tapes j).frontier (cp₂ j))
          (fun t => max (y.tapes t).frontier (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, y⟩
        (fun fin pk₂ => post fin (fun t => max (y.tapes t).frontier (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  have hti : (adapters i).view x = s.tapes i := congrFun htapes i
  have hex := (adapters i).grow_spec (ht := ht) (hv.scratch_disjoint_regs i d)
    (hv.param_disjoint_regs i d) (hinv i) (hti ▸ hhr) (hti ▸ hfit)
  refine (hex.assemble_sound hc fun y pk₁ ⟨v, t', hsp, hvi, hd, hinvi, hmut, hfr, hpk⟩ => ?_).mono
    (fun _ _ h => h) (mul_step_le hsteps)
  have hpkEq : pk₁ = fun t => (y.tapes t).frontier := funext hpk
  subst hpkEq
  rw [hnextPc]
  have hwi : (σ_c i).canWrite = true := match σ_c i, ht with | .readWrite _, _ => rfl
  have hallow : ∀ r ∈ ({regMap d} ∪ (adapters i).scratch),
      r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch :=
    fun _ hr => hr.elim (fun he => Or.inl ⟨d, he.symm⟩) Or.inr
  have hvf : ((adapters i).view y).frontier = ((adapters i).view x).frontier + 1 :=
    hvi ▸ (WordTape.push?_eq_some.mp hsp).2 ▸ rfl
  refine hcont v t' y (hti ▸ hsp) (fun c => ?_) (funext fun j => ?_) (fun j => ?_)
    (callFrame_of_mutates hallow hmut) fun _ cp₂ _ hle h₂ => ?_
  · rcases eq_or_ne c d with rfl | hcd
    · simp [Data.set, hd, hti]
    · simp only [Data.set, Function.update_of_ne hcd]
      exact (hmut.regs_eq _ fun ha =>
        ha.elim (fun h => hcd (hv.regMap_inj h)) (hv.scratch_disjoint_regs i c)).trans (hregs c)
  · rcases eq_or_ne j i with rfl | hij
    · simp [Data.setTape, hvi]
    · simp only [Data.setTape, Function.update_of_ne hij, ← congrFun htapes j]
      exact (other_adapter_preserved hij hwi hv hallow hmut).1
  · rcases eq_or_ne j i with rfl | hij
    · exact hinvi
    · exact (other_adapter_preserved hij hwi hv hallow hmut).2 (hinv j)
  · have hlei : ((adapters i).view y).frontier ≤ cp₂ i := by simpa [Data.setTape, hvi] using hle i
    simpa only [← htapes] using callPeak_step hmut.other_tapes
      (fun j hij => (other_adapter_preserved hij hwi hv hallow hmut).1)
      (fun t hne => by rw [hmut.other_tapes t hne]) (Or.inr (Or.inl ⟨ht, hfr, hvf, rfl⟩)) hlei h₂

private theorem compileOp_sound [DecidableEq ι_c] {slotPc nextPc dilation bound contBound : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (targetPc : ℕ → ℕ) (exitPc : ℕ) {caller : Program σ_p B r_p} {x : Data ι_p r_p}
    {s y : Data ι_c r_c} {o : Op σ_c B r_c} {post : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hnextPc : slotPc + compiledInstrWidth adapters regMap (.op o) = nextPc)
    (hv : AdaptersValid adapters regMap x.regs) (hinv : ∀ j, (adapters j).inv x)
    (hregs : ∀ c, x.regs (regMap c) = s.regs c)
    (htapes : (fun j => (adapters j).view x) = s.tapes)
    (hhr : ∀ i, (adapters i).headroom w x.regs (s.tapes i).frontier)
    (hc : Cslib.Program.Contains caller slotPc
      (lowerInstr adapters regMap targetPc exitPc slotPc (.op o)))
    (heval : o.eval w s = some y)
    (hcont : ∀ z, (∀ c, z.regs (regMap c) = y.regs c) →
      (fun j => (adapters j).view z) = y.tapes → (∀ j, (adapters j).inv z) →
      CallFrame adapters regMap x z →
      (∀ u cp₂ pk₂, (∀ j, (y.tapes j).frontier ≤ cp₂ j) → CallPeak adapters z u cp₂ pk₂ →
        CallPeak adapters x u (fun j => max (s.tapes j).frontier (cp₂ j))
          (fun t => max (x.tapes t).frontier (pk₂ t))) →
      DemonicHaltsPeak w caller ⟨nextPc, z⟩
        (fun fin pk₂ => post fin (fun t => max (x.tapes t).frontier (pk₂ t)))
        (dilation * bound + contBound)) :
    DemonicHaltsPeak w caller ⟨slotPc, x⟩ post (dilation * (bound + 1) + contBound) := by
  cases o with
  | const d v =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    subst hnextPc
    exact lift_scalar hdil hv hinv hregs htapes hc.head (by simp [Op.eval, Data.put, hf]) hcont
  | copy d src =>
    cases heval
    subst hnextPc
    exact lift_scalar hdil hv hinv hregs htapes hc.head (by simp [Op.eval, hregs]) hcont
  | alu f d args =>
    obtain ⟨v, ha, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    have ha' : B.interp w f (x.regs ∘ regMap ∘ args) = some v := by
      simpa [Function.comp_def, hregs] using ha
    subst hnextPc
    exact lift_scalar hdil hv hinv hregs htapes hc.head (by simp [Op.eval, ha', Data.put, hf]) hcont
  | load d i a =>
    have hti : (adapters i).view x = s.tapes i := congrFun htapes i
    obtain ⟨v, hr, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    exact lift_read (hsteps i) hnextPc hregs htapes hv hinv hc
      ((adapters i).load_spec (hv.scratch_disjoint_regs i d) (hv.param_disjoint_regs i d)
        (hv.scratch_disjoint_regs i a) (hinv i) (hti ▸ hhr i)
        (by simpa [hregs, hti] using hr) hf) hcont
  | tapeLen d i =>
    have hti : (adapters i).view x = s.tapes i := congrFun htapes i
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact lift_read (hsteps i) hnextPc hregs htapes hv hinv hc
      ((adapters i).tapeLen_spec (hv.scratch_disjoint_regs i d) (hv.param_disjoint_regs i d)
        (hinv i) (hti ▸ hhr i) (hti ▸ hf))
      (fun z hrz => hcont z (by simpa [Data.set, hti] using hrz))
  | tapeWidth d i =>
    have hti : (adapters i).view x = s.tapes i := congrFun htapes i
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact lift_read (hsteps i) hnextPc hregs htapes hv hinv hc
      ((adapters i).tapeWidth_spec (hv.scratch_disjoint_regs i d) (hv.param_disjoint_regs i d)
        (hinv i) (hti ▸ hf))
      (fun z hrz => hcont z (by simpa [Data.set, hti] using hrz))
  | store i ht a src =>
    have hti : (adapters i).view x = s.tapes i := congrFun htapes i
    obtain ⟨t', hw, rfl⟩ := Option.map_eq_some_iff.mp heval
    have hvf : t'.frontier = ((adapters i).view x).frontier :=
      hti ▸ (WordTape.write?_eq_some.mp hw).2.2 ▸ rfl
    exact lift_mut ht (hsteps i) hnextPc hregs htapes hv hinv hc
      (((adapters i).store_spec (hv.scratch_disjoint_regs i a) (hv.scratch_disjoint_regs i src)
        (hinv i) (hti ▸ hhr i) (by simpa [hregs, hti] using hw)).mono
        (fun _ _ ⟨h1, h2, h3, hf, hpk⟩ => ⟨h1, h2, h3, Or.inl ⟨hf, hvf⟩, hpk⟩) le_rfl) hcont
  | shrink i ht =>
    have hti : (adapters i).view x = s.tapes i := congrFun htapes i
    have hwi : (σ_c i).canWrite = true := match σ_c i, ht with | .readWrite _, _ => rfl
    obtain ⟨t', hp, rfl⟩ := Option.map_eq_some_iff.mp heval
    have hvf : t'.frontier + 1 = ((adapters i).view x).frontier := by
      obtain ⟨hpos, rfl⟩ := WordTape.pop?_eq_some.mp hp
      rw [hti]
      dsimp only
      omega
    exact lift_mut hwi (hsteps i) hnextPc hregs htapes hv hinv hc
      (((adapters i).shrink_spec (hinv i) (hti ▸ hhr i) (hti ▸ hp)).mono
        (fun _ _ ⟨h1, h2, h3, hf, hpk⟩ => ⟨h1, h2, h3, Or.inr ⟨ht, hf, hvf⟩, hpk⟩) le_rfl) hcont

private theorem headroom_post_eq (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p)
    (initRegs : Fin r_p → ℕ) (tapes : TapeStore ι_c)
    (calleePost : TapeStore ι_c → (ι_c → ℕ) → Prop) :
    (fun (fin : TapeStore ι_c) (pk : ι_c → ℕ) =>
      (calleePost fin (fun j => max (tapes j).frontier (pk j)) ∧
        ∀ j, (adapters j).headroom w initRegs (max (tapes j).frontier (pk j))) ∧
      ∀ j, (adapters j).headroom w initRegs (pk j)) =
    (fun fin pk =>
      calleePost fin (fun j => max (tapes j).frontier (pk j)) ∧
        ∀ j, (adapters j).headroom w initRegs (max (tapes j).frontier (pk j))) :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨⟨hp, hh⟩, _⟩ => ⟨hp, hh⟩, fun ⟨hp, hh⟩ =>
      ⟨⟨hp, hh⟩, fun j => (adapters j).headroom_mono (le_max_right _ _) (hh j)⟩⟩

private theorem headroom_grow_next [DecidableEq ι_c] {bound : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) {callee : Program σ_c B r_c}
    {s : State ι_c r_c} {d : Fin r_c} {i : ι_c} {regs : Fin r_p → ℕ}
    {post : TapeStore ι_c → (ι_c → ℕ) → Prop}
    (hnextFn : ∀ v t', (s.data.tapes i).push? v = some t' →
      DemonicHaltsPeak w callee
        ⟨s.pc + 1, (s.data.setTape i t').set d (s.data.tapes i).frontier⟩
        (fun fin peak => post fin (fun j => max (s.data.tapes j).frontier (peak j)) ∧
          ∀ j, (adapters j).headroom w regs (max (s.data.tapes j).frontier (peak j))) bound) :
    (adapters i).headroom w regs ((s.data.tapes i).frontier + 1) := by
  obtain ⟨t0, hp0⟩ : ∃ t0, (s.data.tapes i).push? 0 = some t0 :=
    ⟨_, WordTape.push?_eq_some.mpr ⟨fits_zero _, rfl⟩⟩
  obtain ⟨_, pk, ⟨-, hpk⟩, hle⟩ := demonicHaltsPeak_exists_post (hnextFn 0 t0 hp0).le_peak
  have hi := (adapters i).headroom_mono (le_trans (hle i).1 (le_max_right _ _)) (hpk i)
  obtain ⟨-, rfl⟩ := WordTape.push?_eq_some.mp hp0
  simpa [Data.set, Data.setTape] using hi

private theorem compileBody_sound [DecidableEq ι_c]
    {bodyPc faultPc exitPc bound contBound dilation : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (initRegs : Fin r_p → ℕ) {callee : Program σ_c B r_c} {caller : Program σ_p B r_p}
    {s : State ι_c r_c} {x : Data ι_p r_p} {calleePost : TapeStore ι_c → (ι_c → ℕ) → Prop}
    {callerPost : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hbody : Cslib.Program.Contains caller bodyPc
      (lowerBody adapters regMap
        (fun k => if k < callee.length then
          bodyPc + offsetAt (callee.map (compiledInstrWidth adapters regMap)) k else faultPc)
        exitPc bodyPc callee))
    (hv : AdaptersValid adapters regMap x.regs)
    (hhrEq : ∀ i pk, (adapters i).headroom w initRegs pk → (adapters i).headroom w x.regs pk)
    (hinv : ∀ i, (adapters i).inv x) (hregs : ∀ c, x.regs (regMap c) = s.data.regs c)
    (htapes : (fun i => (adapters i).view x) = s.data.tapes)
    (hcallee : DemonicHaltsPeak w callee s
      (fun fin peak => calleePost fin peak ∧ ∀ i, (adapters i).headroom w initRegs (peak i)) bound)
    (hcont : ∀ y calleePeak callPeak,
      calleePost (fun i => (adapters i).view y) calleePeak →
      (∀ i, (s.data.tapes i).frontier ≤ calleePeak i) →
      (∀ i, (adapters i).inv y) → CallFrame adapters regMap x y →
      CallPeak adapters x y calleePeak callPeak →
      DemonicHaltsPeak w caller ⟨exitPc, y⟩
        (fun fin contPeak => callerPost fin (fun t => max (callPeak t) (contPeak t))) contBound) :
    DemonicHaltsPeak w caller
      ⟨bodyPc + offsetAt (callee.map (compiledInstrWidth adapters regMap)) s.pc, x⟩
      callerPost (dilation * bound + contBound) := by
  let widths := callee.map (compiledInstrWidth adapters regMap)
  have slotAt {k instr} (h : callee[k]? = some instr) :=
    contains_trans hbody (contains_lowerBody adapters regMap _ exitPc bodyPc k h)
  generalize hpEq :
      (fun fin peak => calleePost fin peak ∧ ∀ i, (adapters i).headroom w initRegs (peak i)) =
      fullPost at hcallee
  induction hcallee generalizing x calleePost callerPost with
  | @halt s _ bound hpc hp =>
    subst hpEq
    have hgo := drop_init_peak (hcont x (fun i => ((adapters i).view x).frontier) _
      (Eq.mp (congrArg (fun f => calleePost f fun i => (f i).frontier) htapes.symm) hp.1)
      (fun i => (congrArg WordTape.frontier (congrFun htapes i)).ge) hinv
      (callFrame_refl adapters regMap x) (callPeak_refl adapters x))
    exact (DemonicHaltsPeak.jump (slotAt hpc).head hgo).mono (fun _ _ h => h)
      (Nat.add_comm contBound 1 ▸ Nat.add_le_add_right (Nat.mul_pos hdil (Nat.succ_pos bound)) _)
  | @jump s target _ _ hpc hnext ih =>
    subst hpEq
    exact (DemonicHaltsPeak.jump (slotAt hpc).head
      (by simpa [demonicHaltsPeak_pc_lt hnext] using ih hv hhrEq hinv hregs htapes hcont rfl)).mono
      (fun _ _ h => h) (mul_step_le_right hdil)
  | @branch s cond target _ _ hpc hnext ih =>
    subst hpEq
    have hlt := demonicHaltsPeak_pc_lt hnext
    have hih := ih hv hhrEq hinv hregs htapes hcont rfl
    let cond' : Cond r_p := cond.casesOn (fun i j => .eq (regMap i) (regMap j))
      (fun i j => .lt (regMap i) (regMap j))
    have hcond : cond'.Holds ⟨x.regs, fun _ => 0⟩ ↔ cond.Holds ⟨s.data.regs, fun _ => 0⟩ := by
      cases cond <;> simp [cond', Cond.holds_eq, hregs]
    refine (DemonicHaltsPeak.branch (c := cond') (by cases cond <;> exact (slotAt hpc).head)
      ?_).mono (fun _ _ h => h) (mul_step_le_right hdil)
    by_cases hbr : cond.Holds ⟨s.data.regs, fun _ => 0⟩
    · simpa [hcond.mpr hbr, hbr, show target < callee.length by simpa [hbr] using hlt] using hih
    · simpa [mt hcond.mp hbr, hbr, offsetAt_succ (compiledInstrWidth adapters regMap) hpc,
        compiledInstrWidth, Nat.add_assoc] using hih
  | @grow s _ i _ _ _ hpc hfit hnextFn ih =>
    subst hpEq
    refine lift_grow (hsteps i) (nextPc := bodyPc + offsetAt widths (s.pc + 1))
      (by simp only [widths, offsetAt_succ _ hpc, compiledInstrWidth, Nat.add_assoc])
      hv hinv hregs htapes (hhrEq i _ (headroom_grow_next adapters hnextFn)) hfit (slotAt hpc)
      fun v t' y hsp hry hty hiy hfy hstep => ?_
    obtain ⟨hv', htr⟩ := transport_valid (w := w) hv hfy
    exact ih v t' hsp hv' (fun j p h => htr j p (hhrEq j p h)) hiy hry hty
      (fun z cp₂ pk₂ hz hle₂ hiz hfz hpk₂ => by
        simpa only [assoc_peak] using hcont z _ _ hz.1 (fun _ => le_max_left _ _) hiz
          (callFrame_trans hv hfy hfz) (hstep z cp₂ pk₂ hle₂ hpk₂))
      (headroom_post_eq adapters initRegs s.data.tapes calleePost)
  | @op s _ _ _ _ hpc heval hrest ih =>
    subst hpEq
    refine compileOp_sound adapters regMap _ exitPc hdil hsteps
      (nextPc := bodyPc + offsetAt widths (s.pc + 1))
      (by simp only [widths, offsetAt_succ _ hpc, Nat.add_assoc]) hv hinv hregs htapes
      (fun j => hhrEq j _ (headroom_now adapters (.op hpc heval hrest) j)) (slotAt hpc) heval
      fun z hrz htz hiz hfz hstep => ?_
    obtain ⟨hv', htr⟩ := transport_valid (w := w) hv hfz
    exact ih hv' (fun j p h => htr j p (hhrEq j p h)) hiz hrz htz
      (fun u cp₂ pk₂ hu hle₂ hiu hfu hpk₂ => by
        simpa only [assoc_peak] using hcont u _ _ hu.1 (fun _ => le_max_left _ _) hiu
          (callFrame_trans hv hfz hfu) (hstep u cp₂ pk₂ hle₂ hpk₂))
      (headroom_post_eq adapters initRegs s.data.tapes calleePost)

end SimHelpers

/-- **Subroutine call soundness.** If `caller` embeds `compileCall adapters regMap callee entryPc`
at `entryPc`, `adapters` and `regMap` satisfy `AdaptersValid`, each adapter starts satisfying `inv`,
and `callee` demonically halts from zeroed registers and the initial adapter views with peaks
satisfying each adapter's `headroom`, then `caller` transitions cleanly from `entryPc` to
`entryPc + (compileCall adapters regMap callee entryPc).length` in at most
`r_c + dilation * bound` steps while preserving `inv`, `CallFrame`, and `CallPeak`. -/
theorem compileCall_sound {ι_c ι_p : Type*} [DecidableEq ι_c] [DecidableEq ι_p]
    {σ_c : TapeSig ι_c} {σ_p : TapeSig ι_p} {B : Basis} {r_c r_p w entryPc bound contBound
      dilation : ℕ}
    (adapters : ∀ i, TapeAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    {callee : Program σ_c B r_c} {caller : Program σ_p B r_p}
    {x : Data ι_p r_p} {calleePost : TapeStore ι_c → (ι_c → ℕ) → Prop}
    {callerPost : TapeStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hvalid : AdaptersValid adapters regMap x.regs) (hinv : ∀ i, (adapters i).inv x)
    (hcontProg : Cslib.Program.Contains caller entryPc (compileCall adapters regMap callee entryPc))
    (hcallee : DemonicHaltsPeak w callee (.init fun i => (adapters i).view x)
      (fun fin peak => calleePost fin peak ∧ ∀ i, (adapters i).headroom w x.regs (peak i)) bound)
    (hcont : ∀ y calleePeak callPeak,
      calleePost (fun i => (adapters i).view y) calleePeak →
      (∀ i, (adapters i).inv y) →
      CallFrame adapters regMap x y →
      CallPeak adapters x y calleePeak callPeak →
      DemonicHaltsPeak w caller ⟨entryPc + (compileCall adapters regMap callee entryPc).length, y⟩
        (fun fin contPeak => callerPost fin (fun t => max (callPeak t) (contPeak t))) contBound) :
    DemonicHaltsPeak w caller ⟨entryPc, x⟩ callerPost (r_c + dilation * bound + contBound) := by
  have hclear : Cslib.Program.Contains caller entryPc (clearRegs regMap) :=
    hcontProg.append_left.append_left
  have hbody := hcontProg.append_left.append_right
  have hlenClear : (clearRegs (σ_p := σ_p) (B := B) regMap).length = r_c := by simp [clearRegs]
  have hlenCall := length_compileCall adapters regMap callee entryPc
  rw [hlenClear] at hbody
  rw [Nat.add_assoc]
  simpa only [List.length_finRange] using clearList_sound (l := List.finRange r_c) regMap hclear
    fun x₀ hzero hkeep htapes => by
      have hfr₀ := callFrame_of_regs (adapters := adapters) (regMap := regMap)
        (fun r hr _ => hkeep r fun i _ h => hr ⟨i, h.symm⟩) htapes
      obtain ⟨hv₀, hhr₀⟩ := transport_valid (w := w) hvalid hfr₀
      have hvi₀ := views_of_frame_tapes hvalid hfr₀ htapes
      have hviews : (fun i => (adapters i).view x₀) = fun i => (adapters i).view x :=
        funext fun i => (hvi₀ i).1
      simpa only [List.length_finRange, offsetAt, State.init, List.take_zero, List.sum_nil,
        Nat.add_zero] using compileBody_sound adapters regMap x.regs hdil hsteps hbody hv₀ hhr₀
          (fun i => (hvi₀ i).2 (hinv i)) (fun c => hzero c (List.mem_finRange c)) hviews hcallee
          fun y cp pk hy _ hiy hfy hpk => by
            simpa only [hlenCall, Nat.add_assoc] using
              hcont y cp pk hy hiy (callFrame_trans hvalid hfr₀ hfy)
                (callPeak_of_eq htapes hviews (fun _ => le_rfl) hpk)

end Cslib.WordRAM.Tape

end
