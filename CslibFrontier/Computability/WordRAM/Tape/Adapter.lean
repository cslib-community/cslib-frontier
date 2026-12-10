/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.WordRAM.Tape.Structured

/-!
# Virtual tape adapters for subroutine calls

This module defines the per-port adapter interface `Cslib.WordRAM.Tape.TapeAdapter` used by
`Cslib.WordRAM.Tape.compileCall` to bind callee tape ports to regions of caller backing tapes. Each
adapter pairs structured `Cslib.WordRAM.Tape.Code` handlers for the six tape operations with a
relational `WordTape` view of a single backing tape `target`, an owned index predicate `owns`, a
geometry invariant `inv`, a downward-closed peak-frontier word-width guard `headroom`, and exact
`Cslib.WordRAM.Tape.CodeExecPeak` simulation proofs recording per-tape peak frontiers.

Three built-in adapters are provided:

* `Cslib.WordRAM.Tape.TapeAdapter.passthrough`: exposes a backing caller tape verbatim over any
  basis `B` with capability weakening along `TapeMode.Le`.
* `Cslib.WordRAM.Tape.TapeAdapter.fixedSlice`: exposes a contiguous fixed slice
  `[regs base, regs base + regs len)` (permitting empty slices with `regs len = 0` and arbitrary
  `regs base`) over any basis receiving a homomorphism from `Basis.additive`, faulting via an
  unconditional out-of-bounds load when the callee index is at least `regs len` (or one step earlier
  at `.tapeLen tmp target` when `¬ Fits w (x.tapes target).frontier`).
* `Cslib.WordRAM.Tape.TapeAdapter.tailSlice`: exposes a resizable suffix
  `[regs base, frontier)` over any basis receiving a homomorphism from `Basis.additive`, guarding
  `shrink` with `regs base < frontier` so a callee cannot shrink below `regs base` (faulting via an
  unconditional out-of-bounds load when empty, or one step earlier at `.tapeLen tmp target` when
  `¬ Fits w (x.tapes target).frontier`).

This module is original infrastructure for tracking issue `#13293` and stays independent of
`Cslib.DataStructure.StateTransitionSpec` and `Cslib.WordRAM.Resizable`.

## Main definitions

* `Cslib.WordRAM.Tape.MutatesOnly`: single-operation frame contract on registers, untouched tapes,
  capability bounds, cell widths, boundedness, unowned cells, and frontier-change suffixes.
* `Cslib.WordRAM.Tape.TapeAdapter`: virtual tape binding pairing compiled `Code` handlers with view,
  owned region, geometry invariant, peak headroom, and local `CodeExecPeak` simulation proofs.
* `Cslib.WordRAM.Tape.TapeAdapter.passthrough`, `Cslib.WordRAM.Tape.TapeAdapter.fixedSlice`,
  `Cslib.WordRAM.Tape.TapeAdapter.tailSlice`: built-in verbatim, fixed-slice, and resizable-tail
  adapters.

## Main results

* `Cslib.WordRAM.Tape.fixedSlice_load_oob`: loading at an index at or above `regs len` through
  `TapeAdapter.fixedSlice` faults in `stepWith`.
* `Cslib.WordRAM.Tape.tailSlice_shrink_underflow`: shrinking a `TapeAdapter.tailSlice` when
  `frontier ≤ regs base` faults in `stepWith`.
-/

public section

namespace Cslib.WordRAM.Tape

/-! ## Adapter contract -/

/-- Single-operation caller-state frame recording that transitioning from `x` to `y` changes only
registers in `allowedRegs`, leaves tapes other than `target` equal, respects capability mode `m`,
preserves `target`'s cell width and `WordTape.Bounded`, preserves cells outside `owns x.regs`, and
shifts `target`'s frontier only across a suffix owned by `owns x.regs`. -/
structure MutatesOnly {ι_p : Type*} {r_p : ℕ} (target : ι_p) (m : TapeMode)
    (owns : (Fin r_p → ℕ) → ℕ → Prop) (allowedRegs : Set (Fin r_p))
    (x y : Data ι_p r_p) : Prop where
  /-- Registers outside `allowedRegs` keep their prior values. -/
  regs_eq : ∀ r, r ∉ allowedRegs → y.regs r = x.regs r
  /-- Caller tapes distinct from `target` are unchanged. -/
  other_tapes : ∀ t, t ≠ target → y.tapes t = x.tapes t
  /-- Read-only adapters leave `target` completely unchanged. -/
  readOnly_eq : m.canWrite = false → y.tapes target = x.tapes target
  /-- Adapters without grow permission never enlarge `target`'s frontier. -/
  frontier_le : m.canGrow = false → (y.tapes target).frontier ≤ (x.tapes target).frontier
  /-- Adapters without shrink permission never decrease `target`'s frontier. -/
  le_frontier : m.canShrink = false → (x.tapes target).frontier ≤ (y.tapes target).frontier
  /-- The backing tape retains its cell width. -/
  width_eq : (y.tapes target).width = (x.tapes target).width
  /-- The backing tape remains bounded when it starts bounded. -/
  bounded : (x.tapes target).Bounded → (y.tapes target).Bounded
  /-- Backing cells outside `owns x.regs` keep their values. -/
  mem_eq : ∀ idx, ¬ owns x.regs idx → (y.tapes target).mem idx = (x.tapes target).mem idx
  /-- Any change to `target`'s frontier lies within a suffix (`min ... ≤ idx`) contained in
  `owns x.regs`. -/
  frontier_suffix : (y.tapes target).frontier ≠ (x.tapes target).frontier →
    ∀ idx, min (x.tapes target).frontier (y.tapes target).frontier ≤ idx → owns x.regs idx

/-- A virtual tape adapter presenting a caller backing tape region as a single callee port of mode
`m` over caller signature `σ_p`, basis `B`, and `r_p` registers. -/
structure TapeAdapter {ι_p : Type*} [DecidableEq ι_p] (σ_p : TapeSig ι_p) (m : TapeMode)
    (B : Basis) (r_p : ℕ) where
  /-- Backing caller tape hosting this virtual port. -/
  target : ι_p
  /-- Caller scratch registers the emitted handlers may overwrite. -/
  scratch : Set (Fin r_p)
  /-- Caller parameter registers read by the adapter and held constant during a call. -/
  paramRegs : Set (Fin r_p)
  /-- Structured handler implementing `Op.load d port a`. -/
  load : Fin r_p → Fin r_p → Code σ_p B r_p
  /-- Structured handler implementing `Op.store port ht a s`. -/
  store : m.canWrite = true → Fin r_p → Fin r_p → Code σ_p B r_p
  /-- Structured handler implementing `Instr.grow d port ht`. -/
  grow : Fin r_p → m.canGrow = true → Code σ_p B r_p
  /-- Structured handler implementing `Op.shrink port ht`. -/
  shrink : m.canShrink = true → Code σ_p B r_p
  /-- Structured handler implementing `Op.tapeLen d port`. -/
  tapeLen : Fin r_p → Code σ_p B r_p
  /-- Structured handler implementing `Op.tapeWidth d port`. -/
  tapeWidth : Fin r_p → Code σ_p B r_p
  /-- Upper bound on the flat steps taken by each succeeding handler invocation. -/
  maxSteps : ℕ
  /-- Abstract callee tape observed in caller machine state `x`. -/
  view : Data ι_p r_p → WordTape
  /-- Slice geometry invariant preserved across the call. -/
  inv : Data ι_p r_p → Prop
  /-- Backing index predicate characterizing cells on `target` owned by this view. -/
  owns : (Fin r_p → ℕ) → ℕ → Prop
  /-- Downward-closed CPU word-width headroom required for callee peak frontier `pk`. -/
  headroom : ℕ → (Fin r_p → ℕ) → ℕ → Prop
  /-- `headroom` is downward-closed in the callee peak frontier. -/
  headroom_mono : ∀ {w regs a b}, a ≤ b → headroom w regs b → headroom w regs a
  /-- `headroom` depends only on `paramRegs`. -/
  headroom_congr : ∀ {w pk regs₁ regs₂}, (∀ r ∈ paramRegs, regs₂ r = regs₁ r) →
    headroom w regs₁ pk → headroom w regs₂ pk
  /-- `owns` depends only on `paramRegs`. -/
  owns_congr : ∀ {regs₁ regs₂}, (∀ r ∈ paramRegs, regs₂ r = regs₁ r) →
    ∀ idx, owns regs₁ idx ↔ owns regs₂ idx
  /-- Preserving `paramRegs`, backing width, owned cells, and avoiding frontier shifts touching
  owned indices preserves both `view` and `inv`. -/
  view_congr : ∀ {x y : Data ι_p r_p},
    (∀ r ∈ paramRegs, y.regs r = x.regs r) →
    (y.tapes target).width = (x.tapes target).width →
    (∀ idx, owns x.regs idx → (y.tapes target).mem idx = (x.tapes target).mem idx) →
    ((y.tapes target).frontier ≠ (x.tapes target).frontier →
      ∀ idx, owns x.regs idx → idx < min (x.tapes target).frontier (y.tapes target).frontier) →
    view y = view x ∧ (inv x → inv y)
  /-- Soundness of `load` whenever the callee read succeeds and fits `w` bits. -/
  load_spec : ∀ {w d a v} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → a ∉ scratch → inv x →
    headroom w x.regs (view x).frontier →
    (view x).read? (x.regs a) = some v → Fits w v →
    CodeExecPeak w (load d a) x
      (fun y pk => y.regs d = v ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier)
      maxSteps
  /-- Soundness of `store` whenever the callee write succeeds. -/
  store_spec : ∀ {w ht a s} {x : Data ι_p r_p} {t' : WordTape},
    a ∉ scratch → s ∉ scratch → inv x →
    headroom w x.regs (view x).frontier →
    (view x).write? (x.regs a) (x.regs s) = some t' →
    CodeExecPeak w (store ht a s) x
      (fun y pk => view y = t' ∧ inv y ∧ MutatesOnly target m owns scratch x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier)
      maxSteps
  /-- Soundness of `grow` whenever the incremented callee frontier fits `w` bits and `headroom`. -/
  grow_spec : ∀ {w d ht} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → inv x →
    headroom w x.regs ((view x).frontier + 1) → Fits w ((view x).frontier + 1) →
    CodeExecPeak w (grow d ht) x (fun y pk =>
      ∃ v t', (view x).push? v = some t' ∧ view y = t' ∧ y.regs d = (view x).frontier ∧
        inv y ∧ MutatesOnly target m owns ({d} ∪ scratch) x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier + 1 ∧
        ∀ t, pk t = (y.tapes t).frontier)
      maxSteps
  /-- Soundness of `shrink` whenever the callee pop succeeds. -/
  shrink_spec : ∀ {w ht} {x : Data ι_p r_p} {t' : WordTape},
    inv x → headroom w x.regs (view x).frontier → (view x).pop? = some t' →
    CodeExecPeak w (shrink ht) x
      (fun y pk => view y = t' ∧ inv y ∧ MutatesOnly target m owns scratch x y ∧
        (y.tapes target).frontier + 1 = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier)
      maxSteps
  /-- Soundness of `tapeLen` whenever the virtual frontier fits `w` bits and `headroom`. -/
  tapeLen_spec : ∀ {w d} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → inv x →
    headroom w x.regs (view x).frontier → Fits w (view x).frontier →
    CodeExecPeak w (tapeLen d) x (fun y pk =>
      y.regs d = (view x).frontier ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier)
      maxSteps
  /-- Soundness of `tapeWidth` whenever the virtual cell width fits `w` bits. -/
  tapeWidth_spec : ∀ {w d} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → inv x → Fits w (view x).width →
    CodeExecPeak w (tapeWidth d) x (fun y pk =>
      y.regs d = (view x).width ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier)
      maxSteps

private theorem subtape_write? {tape tape' t' : WordTape} {base len i v : ℕ}
    (hw : tape.write? (base + i) v = some tape')
    (hsw : (tape.subtape base len).write? i v = some t') :
    tape'.subtape base len = t' := by
  obtain ⟨-, -, rfl⟩ := WordTape.write?_eq_some.mp hw
  obtain ⟨hi, -, rfl⟩ := WordTape.write?_eq_some.mp hsw
  dsimp only [WordTape.subtape] at hi
  ext j
  · rfl
  · rfl
  · dsimp only [WordTape.subtape]
    split
    · rename_i hj
      rcases eq_or_ne j i with rfl | hne
      · simp
      · have hne' : base + j ≠ base + i := by omega
        rw [Function.update_of_ne hne', Function.update_of_ne hne,
          ite_eq_left_iff.mpr fun h => absurd hj h]
    · rename_i hj
      have hne : j ≠ i := by omega
      rw [Function.update_of_ne hne, ite_eq_right_iff.mpr fun h => absurd h hj]

private theorem subtape_push? {tape tape' : WordTape} {base v : ℕ}
    (hbase : base ≤ tape.frontier) (hp : tape.push? v = some tape') :
    ∃ t', (tape.subtape base (tape.frontier - base)).push? v = some t' ∧
      tape'.subtape base (tape'.frontier - base) = t' := by
  obtain ⟨hv, rfl⟩ := WordTape.push?_eq_some.mp hp
  refine ⟨_, WordTape.push?_eq_some.mpr ⟨hv, rfl⟩, ?_⟩
  ext j
  · rfl
  · dsimp only [WordTape.subtape]
    omega
  · dsimp only [WordTape.subtape]
    rcases lt_trichotomy j (tape.frontier - base) with hlt | rfl | hgt
    · have hne : base + j ≠ tape.frontier := by omega
      simp [show j < tape.frontier + 1 - base by omega, hlt, Nat.ne_of_lt hlt, hne]
    · simp [show tape.frontier - base < tape.frontier + 1 - base by omega,
        show base + (tape.frontier - base) = tape.frontier by omega]
    · simp [show ¬ j < tape.frontier + 1 - base by omega, show ¬ j < tape.frontier - base by omega,
        Nat.ne_of_gt hgt]

private theorem subtape_pop? {tape tape' t' : WordTape} {base : ℕ}
    (hbase : base < tape.frontier) (hp : tape.pop? = some tape')
    (hsp : (tape.subtape base (tape.frontier - base)).pop? = some t') :
    tape'.subtape base (tape'.frontier - base) = t' := by
  obtain ⟨-, rfl⟩ := WordTape.pop?_eq_some.mp hp
  obtain ⟨-, rfl⟩ := WordTape.pop?_eq_some.mp hsp
  ext j
  · rfl
  · dsimp only [WordTape.subtape]
    omega
  · dsimp only [WordTape.subtape]
    by_cases hlt : j < tape.frontier - base - 1
    · have h1 : j < tape.frontier - 1 - base := by omega
      have h2 : j < tape.frontier - base := by omega
      have hne1 : base + j ≠ tape.frontier - 1 := by omega
      have hne2 : j ≠ tape.frontier - base - 1 := by omega
      simp [h1, h2, hne1, hne2]
    · have h1 : ¬ j < tape.frontier - 1 - base := by omega
      rcases eq_or_ne j (tape.frontier - base - 1) with rfl | hne
      · simp [h1]
      · simp [h1, show ¬ j < tape.frontier - base by omega, hne]

local macro "mapAddBinOp" φ:term:arg op:term:arg d:term:arg a:term:arg b:term:arg : term =>
  `((Op.alu (B := .additive) ⟨.bin $op, by decide⟩ $d ![$a, $b]).mapOp $φ)

local macro "oobFaultCode" tmp:term:arg target:term:arg : term =>
  `(.seq (.op (.tapeLen $tmp $target)) (.op (.load $tmp $target $tmp)))

section Helpers

variable {ι_p : Type*} {r_p : ℕ}

private theorem eval_set_reg {x : Data ι_p r_p} {d : Fin r_p} {v : ℕ}
    {s : Set (Fin r_p)} :
    (x.set d v).regs d = v ∧ (x.set d v).tapes = x.tapes ∧
      (∀ r, r ≠ d → r ∉ s → (x.set d v).regs r = x.regs r) ∧
      ∀ t, (x.tapes t).frontier = (x.tapes t).frontier :=
  ⟨by simp [Data.set], rfl, fun _ hne _ => by simp [Data.set, Function.update_of_ne hne],
    fun _ => rfl⟩

private theorem passthrough_view_congr {target : ι_p} {x y : Data ι_p r_p}
    (hw : (y.tapes target).width = (x.tapes target).width)
    (hmem : ∀ idx, True → (y.tapes target).mem idx = (x.tapes target).mem idx)
    (hfr : (y.tapes target).frontier ≠ (x.tapes target).frontier →
      ∀ idx, True → idx < min (x.tapes target).frontier (y.tapes target).frontier) :
    y.tapes target = x.tapes target ∧ (True → True) := by
  have hf : (y.tapes target).frontier = (x.tapes target).frontier := by
    by_contra hne
    have := hfr hne (min (x.tapes target).frontier (y.tapes target).frontier) trivial
    omega
  refine ⟨?_, fun _ => trivial⟩
  ext i
  · exact hw
  · exact hf
  · exact hmem i trivial

private theorem fixedSlice_view_congr {target : ι_p} {base len : Fin r_p} {x y : Data ι_p r_p}
    (hr : ∀ r ∈ ({base, len} : Set (Fin r_p)), y.regs r = x.regs r)
    (hw : (y.tapes target).width = (x.tapes target).width)
    (hmem : ∀ idx, x.regs base ≤ idx ∧ idx < x.regs base + x.regs len →
      (y.tapes target).mem idx = (x.tapes target).mem idx)
    (hfr : (y.tapes target).frontier ≠ (x.tapes target).frontier →
      ∀ idx, x.regs base ≤ idx ∧ idx < x.regs base + x.regs len →
        idx < min (x.tapes target).frontier (y.tapes target).frontier) :
    (y.tapes target).subtape (y.regs base) (y.regs len) =
      (x.tapes target).subtape (x.regs base) (x.regs len) ∧
      ((x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.tapes target).frontier) →
        y.regs len = 0 ∨ y.regs base + y.regs len ≤ (y.tapes target).frontier) := by
  have hb := hr base (Set.mem_insert base {len})
  have hl := hr len (Set.mem_insert_of_mem base rfl)
  refine ⟨?_, fun hinv => ?_⟩
  · ext i
    · exact hw
    · simp [WordTape.subtape, hl]
    · simp only [WordTape.subtape, hb, hl]
      split
      · exact hmem (x.regs base + i) ⟨by omega, by omega⟩
      · rfl
  · rcases eq_or_ne (x.regs len) 0 with h0 | hpos
    · exact Or.inl (hl.trans h0)
    · have hle := hinv.resolve_left hpos
      refine Or.inr ?_
      rw [hb, hl]
      by_cases hf : (y.tapes target).frontier = (x.tapes target).frontier
      · omega
      · have := hfr hf (x.regs base + x.regs len - 1) ⟨by omega, by omega⟩
        omega

private theorem tailSlice_view_congr {target : ι_p} {base : Fin r_p} {x y : Data ι_p r_p}
    (hr : ∀ r ∈ ({base} : Set (Fin r_p)), y.regs r = x.regs r)
    (hw : (y.tapes target).width = (x.tapes target).width)
    (hmem : ∀ idx, x.regs base ≤ idx → (y.tapes target).mem idx = (x.tapes target).mem idx)
    (hfr : (y.tapes target).frontier ≠ (x.tapes target).frontier →
      ∀ idx, x.regs base ≤ idx → idx < min (x.tapes target).frontier (y.tapes target).frontier) :
    (y.tapes target).subtape (y.regs base) ((y.tapes target).frontier - y.regs base) =
      (x.tapes target).subtape (x.regs base) ((x.tapes target).frontier - x.regs base) ∧
      (x.regs base ≤ (x.tapes target).frontier → y.regs base ≤ (y.tapes target).frontier) := by
  have hb := hr base rfl
  have hf : (y.tapes target).frontier = (x.tapes target).frontier := by
    by_contra hne
    have := hfr hne (max (x.regs base) (min (x.tapes target).frontier (y.tapes target).frontier))
      (le_max_left _ _)
    omega
  refine ⟨?_, fun hinv => by omega⟩
  ext i
  · exact hw
  · simp [WordTape.subtape, hb, hf]
  · simp only [WordTape.subtape, hb, hf]
    split
    · exact hmem (x.regs base + i) (by omega)
    · rfl

variable [DecidableEq ι_p] {σ_p : TapeSig ι_p} {B : Basis} {w : ℕ}

private theorem mutatesOnly_write {target : ι_p} {m : TapeMode}
    {owns : (Fin r_p → ℕ) → ℕ → Prop} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    {tape' : WordTape} {idx v : ℕ} (ht : m.canWrite = true)
    (hown : owns x.regs idx) (hw : (x.tapes target).write? idx v = some tape')
    (hreg : ∀ r, r ∉ allowed → y.regs r = x.regs r)
    (htape : y.tapes = Function.update x.tapes target tape') :
    MutatesOnly target m owns allowed x y := by
  have hbd : (x.tapes target).Bounded → (y.tapes target).Bounded := fun hb => by
    simpa [htape] using hb.write? hw
  obtain ⟨-, -, rfl⟩ := WordTape.write?_eq_some.mp hw
  refine ⟨hreg, fun t hne => by simp [htape, Function.update_of_ne hne],
    fun hro => absurd ht (by simp [hro]), fun _ => by simp [htape], fun _ => by simp [htape],
    by simp [htape], hbd, fun j hj => ?_, fun hne => absurd (by simp [htape]) hne⟩
  have hji : j ≠ idx := fun h => hj (h ▸ hown)
  simp [htape, Function.update_of_ne hji]

private theorem mutatesOnly_push {target : ι_p} {m : TapeMode}
    {owns : (Fin r_p → ℕ) → ℕ → Prop} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    {tape' : WordTape} {v : ℕ} (ht : m.canGrow = true)
    (hsuf : ∀ idx, (x.tapes target).frontier ≤ idx → owns x.regs idx)
    (hp : (x.tapes target).push? v = some tape')
    (hreg : ∀ r, r ∉ allowed → y.regs r = x.regs r)
    (htape : y.tapes = Function.update x.tapes target tape') :
    MutatesOnly target m owns allowed x y := by
  have hbd : (x.tapes target).Bounded → (y.tapes target).Bounded := fun hb => by
    simpa [htape] using hb.push? hp
  have hcw : m.canWrite = true := match m, ht with | .readWrite _, _ => rfl
  obtain ⟨-, rfl⟩ := WordTape.push?_eq_some.mp hp
  refine ⟨hreg, fun t hne => by simp [htape, Function.update_of_ne hne],
    fun hro => absurd hcw (by simp [hro]), fun hng => absurd ht (by simp [hng]),
    fun _ => by simp [htape], by simp [htape], hbd, fun j hj => ?_, fun _ j hj => ?_⟩
  · have hne : j ≠ (x.tapes target).frontier := fun h => hj (hsuf _ h.ge)
    simp [htape, Function.update_of_ne hne]
  · simp only [htape, Function.update_self] at hj
    exact hsuf j (by omega)

private theorem mutatesOnly_pop {target : ι_p} {m : TapeMode}
    {owns : (Fin r_p → ℕ) → ℕ → Prop} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    {tape' : WordTape} (ht : m.canShrink = true)
    (hsuf : ∀ idx, (x.tapes target).frontier - 1 ≤ idx → owns x.regs idx)
    (hp : (x.tapes target).pop? = some tape')
    (hreg : ∀ r, r ∉ allowed → y.regs r = x.regs r)
    (htape : y.tapes = Function.update x.tapes target tape') :
    MutatesOnly target m owns allowed x y := by
  have hbd : (x.tapes target).Bounded → (y.tapes target).Bounded := fun hb => by
    simpa [htape] using hb.pop? hp
  have hcw : m.canWrite = true := match m, ht with | .readWrite _, _ => rfl
  obtain ⟨hpos, rfl⟩ := WordTape.pop?_eq_some.mp hp
  refine ⟨hreg, fun t hne => by simp [htape, Function.update_of_ne hne],
    fun hro => absurd hcw (by simp [hro]), fun _ => by simp [htape],
    fun hns => absurd ht (by simp [hns]), by simp [htape], hbd, fun j hj => ?_, fun _ j hj => ?_⟩
  · have hne : j ≠ (x.tapes target).frontier - 1 := fun h => hj (hsuf _ h.ge)
    simp [htape, Function.update_of_ne hne]
  · simp only [htape, Function.update_self] at hj
    exact hsuf j (by omega)

private theorem eval_add (φ : Basis.additive.Hom B) {d a b : Fin r_p} {x : Data ι_p r_p}
    (hfit : Fits w (x.regs a + x.regs b)) :
    (mapAddBinOp φ .add d a b : Op σ_p B r_p).eval w x = some (x.set d (x.regs a + x.regs b)) := by
  rw [Op.eval_mapOp]
  simp [Op.eval, Basis.additive, Basis.restrict, StandardOp.eval, Data.put, hfit]

private theorem eval_tailSub (φ : Basis.additive.Hom B) {d base : Fin r_p}
    {x : Data ι_p r_p} {f b : ℕ} (hd : x.regs d = f) (hb : x.regs base = b)
    (hfit : f - b < 2 ^ w) :
    (mapAddBinOp φ .sub d d base : Op σ_p B r_p).eval w x = some (x.set d (f - b)) := by
  rw [Op.eval_mapOp]
  simp [Op.eval, Basis.additive, Basis.restrict, StandardOp.eval, Data.put, hd, hb, hfit, Fits]

private theorem exec_two {o₁ o₂ : Op σ_p B r_p} {x y z : Data ι_p r_p}
    {post : Data ι_p r_p → Prop} (h₁ : o₁.eval w x = some y) (h₂ : o₂.eval w y = some z)
    (ht : y.tapes = x.tapes) (hp : post z) :
    CodeExecPeak w (.seq (.op o₁) (.op o₂)) x
      (fun u pk => post u ∧ ∀ t, pk t = (x.tapes t).frontier) 2 :=
  CodeExecPeak.seq (mid := fun y' pk => y' = y ∧ ∀ t, pk t = (x.tapes t).frontier)
    (post := fun u pk => post u ∧ ∀ t, pk t = (x.tapes t).frontier)
    (CodeExecPeak.op h₁ ⟨rfl, fun _ => rfl⟩) fun _ _ ⟨hy, hpk⟩ => by
      subst hy
      exact CodeExecPeak.op h₂ ⟨hp, fun t => by simp [hpk t, ht]⟩

private theorem exec_subtape_load {target : ι_p} (φ : Basis.additive.Hom B)
    {base tmp d a : Fin r_p} {x : Data ι_p r_p} {len v : ℕ}
    (hlen : len = 0 ∨ x.regs base + len ≤ (x.tapes target).frontier)
    (hbw : len = 0 ∨ x.regs base + len ≤ 2 ^ w)
    (hr : ((x.tapes target).subtape (x.regs base) len).read? (x.regs a) = some v)
    (hfit : Fits w v) :
    CodeExecPeak w (.seq (.op (mapAddBinOp φ .add tmp base a : Op σ_p B r_p))
      (.op (.load d target tmp))) x
      (fun y pk => y.regs d = v ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier) 2 := by
  obtain ⟨hltA, rfl⟩ := WordTape.read?_eq_some.mp hr
  dsimp only [WordTape.subtape] at hltA ⊢
  have hle := hlen.resolve_left (by omega)
  have hltW := hbw.resolve_left (by omega)
  have hr' : (x.tapes target).read? (x.regs base + x.regs a) = some ((x.tapes target).mem _) :=
    WordTape.read?_eq_some.mpr ⟨by omega, rfl⟩
  have hfit' : Fits w ((x.tapes target).mem (x.regs base + x.regs a)) := by
    dsimp only [WordTape.subtape] at hfit
    simpa [hltA] using hfit
  refine (exec_two (post := fun y => y.regs d = (x.tapes target).mem (x.regs base + x.regs a) ∧
      y.tapes = x.tapes ∧ ∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r)
    (eval_add φ (show x.regs base + x.regs a < 2 ^ w by omega))
    (z := (x.set tmp (x.regs base + x.regs a)).set d
      ((x.tapes target).mem (x.regs base + x.regs a)))
    (by simp [Op.eval, Data.set, hr', Data.put, hfit']) rfl ?_).mono
    (fun _ _ ⟨⟨h1, h2, h3⟩, hpk⟩ => ⟨by simpa [hltA] using h1, h2, h3, hpk⟩) le_rfl
  exact ⟨by simp [Data.set], rfl, fun r hrd hrt => by
    simp [Data.set, Function.update_of_ne hrd, Function.update_of_ne hrt]⟩

private theorem exec_subtape_store {target : ι_p} {m : TapeMode} (ht : m.canWrite = true)
    (ht' : (σ_p target).canWrite = true) (φ : Basis.additive.Hom B)
    {base tmp a s : Fin r_p} {owns : (Fin r_p → ℕ) → ℕ → Prop} {x : Data ι_p r_p}
    {len : ℕ} {t' : WordTape} (hs_s : s ≠ tmp) (hown : owns x.regs (x.regs base + x.regs a))
    (hlen : len = 0 ∨ x.regs base + len ≤ (x.tapes target).frontier)
    (hbw : len = 0 ∨ x.regs base + len ≤ 2 ^ w)
    (hw : ((x.tapes target).subtape (x.regs base) len).write? (x.regs a) (x.regs s) = some t') :
    CodeExecPeak w (.seq (.op (mapAddBinOp φ .add tmp base a : Op σ_p B r_p))
      (.op (.store target ht' tmp s))) x
      (fun y pk => (∃ tape', y = (x.set tmp (x.regs base + x.regs a)).setTape target tape' ∧
        tape'.subtape (x.regs base) len = t' ∧ tape'.frontier = (x.tapes target).frontier ∧
        MutatesOnly target m owns {tmp} x y) ∧ ∀ t, pk t = (x.tapes t).frontier) 2 := by
  obtain ⟨hltA, hfv, -⟩ := WordTape.write?_eq_some.mp hw
  dsimp only [WordTape.subtape] at hltA hfv
  have hle := hlen.resolve_left (by omega)
  have hltW := hbw.resolve_left (by omega)
  obtain ⟨tape', hw'⟩ : ∃ tape',
      (x.tapes target).write? (x.regs base + x.regs a) (x.regs s) = some tape' :=
    ⟨_, WordTape.write?_eq_some.mpr ⟨by omega, hfv, rfl⟩⟩
  have hst := Function.update_of_ne hs_s (x.regs base + x.regs a) x.regs
  have hf' : tape'.frontier = (x.tapes target).frontier :=
    (WordTape.write?_eq_some.mp hw').2.2 ▸ rfl
  exact exec_two (eval_add φ (show x.regs base + x.regs a < 2 ^ w by omega))
    (z := (x.set tmp (x.regs base + x.regs a)).setTape target tape')
    (by simp [Op.eval, Data.set, hst, hw']) rfl
    ⟨tape', rfl, subtape_write? hw' hw, hf',
      mutatesOnly_write ht hown hw'
        (fun r hr => by simp [Data.set, Data.setTape, Function.update_of_ne hr]) rfl⟩

private theorem exec_tapeWidth {target : ι_p} {d : Fin r_p} {s : Set (Fin r_p)} {x : Data ι_p r_p}
    {bound : ℕ} (hb : 1 ≤ bound) (hfit : Fits w (x.tapes target).width) :
    CodeExecPeak w (.op (.tapeWidth (σ := σ_p) (B := B) d target)) x
      (fun y pk => y.regs d = (x.tapes target).width ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ s → y.regs r = x.regs r) ∧ ∀ t, pk t = (x.tapes t).frontier) bound :=
  (CodeExecPeak.op (y := x.set d (x.tapes target).width)
    (by simpa [Op.eval, Data.put] using hfit) eval_set_reg).mono (fun _ _ h => h) hb

private theorem passthrough_store_spec {target : ι_p} {m : TapeMode}
    {ht : m.canWrite = true} (hwrite : (σ_p target).canWrite = true) {a s : Fin r_p}
    {x : Data ι_p r_p} {t' : WordTape}
    (hw : (x.tapes target).write? (x.regs a) (x.regs s) = some t') :
    CodeExecPeak w (.op (.store (σ := σ_p) (B := B) target hwrite a s)) x
      (fun y pk => y.tapes target = t' ∧ True ∧
        MutatesOnly target m (fun _ _ => True) ∅ x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier) 1 := by
  have hf : t'.frontier = (x.tapes target).frontier := (WordTape.write?_eq_some.mp hw).2.2 ▸ rfl
  exact .op (y := x.setTape target t') (by simp [Op.eval, hw])
    ⟨by simp [Data.setTape], trivial, mutatesOnly_write ht trivial hw (fun _ _ => rfl) rfl,
      by simp [Data.setTape, hf], fun _ => rfl⟩

private theorem passthrough_grow_spec {target : ι_p} {m : TapeMode}
    {d : Fin r_p} {ht : m.canGrow = true} (hgrow : (σ_p target).canGrow = true) {x : Data ι_p r_p}
    (hfit : Fits w ((x.tapes target).frontier + 1)) :
    CodeExecPeak w (.grow (σ := σ_p) (B := B) d target hgrow) x
      (fun y pk => ∃ v t', (x.tapes target).push? v = some t' ∧ y.tapes target = t' ∧
        y.regs d = (x.tapes target).frontier ∧ True ∧
        MutatesOnly target m (fun _ _ => True) ({d} ∪ ∅) x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier + 1 ∧
        ∀ t, pk t = (y.tapes t).frontier) 1 :=
  .grow hfit fun v t' hp => by
    have hf : t'.frontier = (x.tapes target).frontier + 1 :=
      (WordTape.push?_eq_some.mp hp).2 ▸ rfl
    exact ⟨v, t', hp, by simp [Data.set, Data.setTape], by simp [Data.set], trivial,
      mutatesOnly_push ht (fun _ _ => trivial) hp
        (fun r hr => by
          simp [Data.set, Data.setTape, Function.update_of_ne (fun h => hr (Or.inl h))]) rfl,
      by simp [Data.set, Data.setTape, hf], fun _ => rfl⟩

private theorem passthrough_shrink_spec {target : ι_p} {m : TapeMode}
    {ht : m.canShrink = true} (hshrink : (σ_p target).canShrink = true) {x : Data ι_p r_p}
    {t' : WordTape} (hp : (x.tapes target).pop? = some t') :
    CodeExecPeak w (.op (.shrink (σ := σ_p) (B := B) target hshrink)) x
      (fun y pk => y.tapes target = t' ∧ True ∧
        MutatesOnly target m (fun _ _ => True) ∅ x y ∧
        (y.tapes target).frontier + 1 = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier) 1 := by
  have hf : t'.frontier + 1 = (x.tapes target).frontier := by
    obtain ⟨hpos, rfl⟩ := WordTape.pop?_eq_some.mp hp
    dsimp only
    omega
  exact .op (y := x.setTape target t') (by simp [Op.eval, hp])
    ⟨by simp [Data.setTape], trivial,
      mutatesOnly_pop ht (fun _ _ => trivial) hp (fun _ _ => rfl) rfl,
      by simp [Data.setTape, hf], fun _ => rfl⟩

private theorem fixedSlice_load_spec {target : ι_p} (φ : Basis.additive.Hom B)
    {base len tmp d a : Fin r_p} {x : Data ι_p r_p} {v : ℕ}
    (hinv : x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.tapes target).frontier)
    (hh : x.regs len = 0 ∨ x.regs base + x.regs len ≤ 2 ^ w)
    (hr : ((x.tapes target).subtape (x.regs base) (x.regs len)).read? (x.regs a) = some v)
    (hfit : Fits w v) :
    CodeExecPeak w (σ := σ_p)
      (.branch (.lt a len)
        (.seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.load d target tmp)))
        (oobFaultCode tmp target)) x
      (fun y pk => y.regs d = v ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier) 3 :=
  .branch_pos
    (by simpa [Cond.holds_eq, WordTape.subtape] using (WordTape.read?_eq_some.mp hr).1)
    (exec_subtape_load φ hinv hh hr hfit)

private theorem fixedSlice_store_spec {target : ι_p} {m : TapeMode}
    (φ : Basis.additive.Hom B) {base len tmp a s : Fin r_p} (hbt : base ≠ tmp) (hlt : len ≠ tmp)
    {ht : m.canWrite = true} (hwrite : (σ_p target).canWrite = true) {x : Data ι_p r_p}
    {t' : WordTape} (hs_s : s ∉ ({tmp} : Set (Fin r_p)))
    (hinv : x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.tapes target).frontier)
    (hh : x.regs len = 0 ∨ x.regs base + x.regs len ≤ 2 ^ w)
    (hw : ((x.tapes target).subtape (x.regs base) (x.regs len)).write? (x.regs a) (x.regs s) =
      some t') :
    CodeExecPeak w (σ := σ_p)
      (.branch (.lt a len)
        (.seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.store target hwrite tmp s)))
        (oobFaultCode tmp target)) x
      (fun y pk => (y.tapes target).subtape (y.regs base) (y.regs len) = t' ∧
        (y.regs len = 0 ∨ y.regs base + y.regs len ≤ (y.tapes target).frontier) ∧
        MutatesOnly target m (fun regs idx => regs base ≤ idx ∧ idx < regs base + regs len)
          {tmp} x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier) 3 := by
  have hltA : x.regs a < x.regs len := (WordTape.write?_eq_some.mp hw).1
  have hle := hinv.resolve_left (by omega)
  have hbt' := Function.update_of_ne hbt (x.regs base + x.regs a) x.regs
  have hlt' := Function.update_of_ne hlt (x.regs base + x.regs a) x.regs
  exact .branch_pos (by simpa [Cond.holds_eq] using hltA)
    ((exec_subtape_store (owns := fun regs idx => regs base ≤ idx ∧ idx < regs base + regs len)
      ht hwrite φ hs_s ⟨by omega, by omega⟩ hinv hh hw).mono
      (fun _ _ ⟨⟨tape', hy, hsub, hf', hmut⟩, hpk⟩ => by
        subst hy
        exact ⟨by simpa [Data.set, Data.setTape, hbt', hlt'] using hsub,
          Or.inr (by simp [Data.set, Data.setTape, hbt', hlt', hf', hle]), hmut,
          by simp [Data.set, Data.setTape, hf'], hpk⟩) le_rfl)

private theorem tailSlice_load_spec {target : ι_p} (φ : Basis.additive.Hom B)
    {base tmp d a : Fin r_p} {x : Data ι_p r_p} {v : ℕ}
    (hinv : x.regs base ≤ (x.tapes target).frontier)
    (hh : Fits w (x.regs base + ((x.tapes target).frontier - x.regs base)))
    (hr : ((x.tapes target).subtape (x.regs base)
      ((x.tapes target).frontier - x.regs base)).read? (x.regs a) = some v)
    (hfit : Fits w v) :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.load d target tmp))) x
      (fun y pk => y.regs d = v ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier) 3 := by
  dsimp only [Fits] at hh
  exact (exec_subtape_load φ (Or.inr (by omega)) (Or.inr (by omega)) hr hfit).mono
    (fun _ _ h => h) (by omega)

private theorem tailSlice_store_spec {target : ι_p} {m : TapeMode}
    (φ : Basis.additive.Hom B) {base tmp a s : Fin r_p} (hbt : base ≠ tmp) {ht : m.canWrite = true}
    (hwrite : (σ_p target).canWrite = true) {x : Data ι_p r_p} {t' : WordTape}
    (hs_s : s ∉ ({tmp} : Set (Fin r_p)))
    (hinv : x.regs base ≤ (x.tapes target).frontier)
    (hh : Fits w (x.regs base + ((x.tapes target).frontier - x.regs base)))
    (hw : ((x.tapes target).subtape (x.regs base)
      ((x.tapes target).frontier - x.regs base)).write? (x.regs a) (x.regs s) = some t') :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.store target hwrite tmp s))) x
      (fun y pk => (y.tapes target).subtape (y.regs base)
          ((y.tapes target).frontier - y.regs base) = t' ∧
        y.regs base ≤ (y.tapes target).frontier ∧
        MutatesOnly target m (fun regs idx => regs base ≤ idx) {tmp} x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier) 3 := by
  dsimp only [Fits] at hh
  have hbt' := Function.update_of_ne hbt (x.regs base + x.regs a) x.regs
  exact (exec_subtape_store (owns := fun regs idx => regs base ≤ idx)
    ht hwrite φ hs_s (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hw).mono
    (fun _ _ ⟨⟨tape', hy, hsub, hf', hmut⟩, hpk⟩ => by
      subst hy
      exact ⟨by simpa [Data.set, Data.setTape, hbt', hf'] using hsub,
        by simp [Data.set, Data.setTape, hbt', hf', hinv], hmut,
        by simp [Data.set, Data.setTape, hf'], hpk⟩) (by omega)

private theorem tailSlice_grow_spec {target : ι_p} {m : TapeMode}
    (φ : Basis.additive.Hom B) {base tmp d : Fin r_p} {ht : m.canGrow = true}
    (hgrow : (σ_p target).canGrow = true) {x : Data ι_p r_p}
    (hd_p : d ∉ ({base} : Set (Fin r_p))) (hinv : x.regs base ≤ (x.tapes target).frontier)
    (hh : Fits w (x.regs base + ((x.tapes target).frontier - x.regs base + 1))) :
    CodeExecPeak w (σ := σ_p)
      (.seq (.grow d target hgrow) (.op (mapAddBinOp φ .sub d d base))) x
      (fun y pk => ∃ v t',
        ((x.tapes target).subtape (x.regs base)
          ((x.tapes target).frontier - x.regs base)).push? v = some t' ∧
        (y.tapes target).subtape (y.regs base) ((y.tapes target).frontier - y.regs base) = t' ∧
        y.regs d = (x.tapes target).frontier - x.regs base ∧
        y.regs base ≤ (y.tapes target).frontier ∧
        MutatesOnly target m (fun regs idx => regs base ≤ idx) ({d} ∪ {tmp}) x y ∧
        (y.tapes target).frontier = (x.tapes target).frontier + 1 ∧
        ∀ t, pk t = (y.tapes t).frontier) 3 := by
  dsimp only [Fits] at hh
  have hfitF : Fits w ((x.tapes target).frontier + 1) := Nat.lt_of_le_of_lt (by omega) hh
  have hbd : base ≠ d := fun h => hd_p (h ▸ rfl)
  refine (CodeExecPeak.seq (n₂ := 1)
    (mid := fun y pk => ∃ v tape', (x.tapes target).push? v = some tape' ∧
      y = (x.setTape target tape').set d (x.tapes target).frontier ∧
      ∀ t, pk t = (y.tapes t).frontier)
    (CodeExecPeak.grow hfitF fun v tape' hp => ⟨v, tape', hp, rfl, fun _ => rfl⟩)
    fun _ _ ⟨v, tape', hp, hy, hpk₁⟩ => ?_).mono (fun _ _ h => h) (by omega)
  subst hy
  obtain ⟨t', hsp, hview⟩ := subtape_push? hinv hp
  have hf' : tape'.frontier = (x.tapes target).frontier + 1 :=
    (WordTape.push?_eq_some.mp hp).2 ▸ rfl
  let x1 := (x.setTape target tape').set d (x.tapes target).frontier
  have hbd1 : x1.regs base = x.regs base := by simp [x1, Data.set, Data.setTape, hbd]
  have hsub := eval_tailSub (σ_p := σ_p) (w := w) φ (d := d) (base := base) (x := x1)
    (f := (x.tapes target).frontier) (b := x.regs base) (by simp [x1, Data.set]) hbd1 (by omega)
  have hbd2 : (x1.set d ((x.tapes target).frontier - x.regs base)).regs base = x.regs base := by
    simp [Data.set, Function.update_of_ne hbd, hbd1]
  have ht2 : (x1.set d ((x.tapes target).frontier - x.regs base)).tapes target = tape' := by
    simp [Data.set, x1, Data.setTape]
  have hinv2 : x.regs base ≤ tape'.frontier := by omega
  exact CodeExecPeak.op hsub ⟨v, t', hsp, by rwa [hbd2, ht2], by simp [Data.set],
    by rwa [hbd2, ht2],
    mutatesOnly_push ht (fun _ hi => by omega) hp
      (fun r hr => by
        simp [Data.set, x1, Data.setTape, Function.update_of_ne (fun h => hr (Or.inl h))]) rfl,
    by rw [ht2, hf'], fun t => by simp [hpk₁ t, x1, Data.set]⟩

private theorem tailSlice_shrink_spec {target : ι_p} {m : TapeMode}
    {base tmp : Fin r_p} (hbt : base ≠ tmp) {ht : m.canShrink = true}
    (hshrink : (σ_p target).canShrink = true)
    {x : Data ι_p r_p} {t' : WordTape} (hinv : x.regs base ≤ (x.tapes target).frontier)
    (hh : Fits w (x.regs base + ((x.tapes target).frontier - x.regs base)))
    (hp : ((x.tapes target).subtape (x.regs base)
      ((x.tapes target).frontier - x.regs base)).pop? = some t') :
    CodeExecPeak w (σ := σ_p) (B := B)
      (.seq (.op (.tapeLen tmp target))
        (.branch (.lt base tmp) (.op (.shrink target hshrink))
          (.op (.load tmp target tmp)))) x
      (fun y pk => (y.tapes target).subtape (y.regs base)
          ((y.tapes target).frontier - y.regs base) = t' ∧
        y.regs base ≤ (y.tapes target).frontier ∧
        MutatesOnly target m (fun regs idx => regs base ≤ idx) {tmp} x y ∧
        (y.tapes target).frontier + 1 = (x.tapes target).frontier ∧
        ∀ t, pk t = (x.tapes t).frontier) 3 := by
  obtain ⟨hpos, -⟩ := WordTape.pop?_eq_some.mp hp
  dsimp only [WordTape.subtape, Fits] at hpos hh
  have hfitF : Fits w (x.tapes target).frontier := Nat.lt_of_le_of_lt (by omega) hh
  have hbt' := Function.update_of_ne hbt (x.tapes target).frontier x.regs
  obtain ⟨tape', hp'⟩ : ∃ tape', (x.tapes target).pop? = some tape' :=
    ⟨_, WordTape.pop?_eq_some.mpr ⟨by omega, rfl⟩⟩
  have hf' : tape'.frontier + 1 = (x.tapes target).frontier := by
    obtain ⟨-, rfl⟩ := WordTape.pop?_eq_some.mp hp'
    dsimp only
    omega
  have hlenEv : (Op.tapeLen (σ := σ_p) (B := B) tmp target).eval w x =
      some (x.set tmp (x.tapes target).frontier) := Data.put_eq_some.mpr ⟨hfitF, rfl⟩
  refine CodeExecPeak.seq (n₁ := 1) (n₂ := 2)
    (mid := fun y pk => y = x.set tmp (x.tapes target).frontier ∧ ∀ t, pk t = (x.tapes t).frontier)
    (CodeExecPeak.op hlenEv ⟨rfl, fun _ => rfl⟩) fun _ _ ⟨hy, hpk₁⟩ => ?_
  subst hy
  have hltBT : (x.set tmp (x.tapes target).frontier).regs base <
      (x.set tmp (x.tapes target).frontier).regs tmp := by
    simp only [Data.set, hbt', Function.update_self]
    omega
  have hinv2 : x.regs base ≤ tape'.frontier := by omega
  exact .branch_pos (by simpa [Cond.holds_eq] using hltBT)
    (CodeExecPeak.op (y := (x.set tmp (x.tapes target).frontier).setTape target tape')
      (by simp [Op.eval, Data.set, hp'])
      ⟨by simpa [Data.set, Data.setTape, hbt'] using subtape_pop? (by omega) hp' hp,
        by simpa [Data.set, Data.setTape, hbt'] using hinv2,
        mutatesOnly_pop ht (fun _ hi => by omega) hp'
          (fun r hr => by simp [Data.set, Data.setTape, Function.update_of_ne hr]) rfl,
        by simp [Data.set, Data.setTape, hf'], fun t => by simp [hpk₁ t, Data.set]⟩)

private theorem tailSlice_tapeLen_spec {target : ι_p} (φ : Basis.additive.Hom B)
    {base tmp d : Fin r_p} {x : Data ι_p r_p} (hd_p : d ∉ ({base} : Set (Fin r_p)))
    (hinv : x.regs base ≤ (x.tapes target).frontier)
    (hh : Fits w (x.regs base + ((x.tapes target).frontier - x.regs base))) :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (.tapeLen d target)) (.op (mapAddBinOp φ .sub d d base))) x
      (fun y pk => y.regs d = (x.tapes target).frontier - x.regs base ∧ y.tapes = x.tapes ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.tapes t).frontier) 3 := by
  dsimp only [Fits] at hh
  have hfitF : Fits w (x.tapes target).frontier := Nat.lt_of_le_of_lt (by omega) hh
  have hbd : base ≠ d := fun h => hd_p (h ▸ rfl)
  let x1 := x.set d (x.tapes target).frontier
  have hsub := eval_tailSub (σ_p := σ_p) (w := w) φ (d := d) (base := base) (x := x1)
    (f := (x.tapes target).frontier) (b := x.regs base) (by simp [x1, Data.set])
    (by simp [x1, Data.set, hbd]) (by omega)
  have hlenEv : (Op.tapeLen (σ := σ_p) (B := B) d target).eval w x = some x1 :=
    Data.put_eq_some.mpr ⟨hfitF, rfl⟩
  refine (exec_two (post := fun y => y.regs d = (x.tapes target).frontier - x.regs base ∧
      y.tapes = x.tapes ∧ ∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r)
    hlenEv hsub rfl ?_).mono (fun _ _ ⟨⟨h1, h2, h3⟩, hpk⟩ => ⟨h1, h2, h3, hpk⟩) (by omega)
  exact ⟨by simp [Data.set], rfl, fun r hrd _ => by
    simp [Data.set, x1, Function.update_of_ne hrd]⟩

end Helpers

/-! ## Built-in adapters -/

namespace TapeAdapter

/-- Verbatim adapter binding a callee port of mode `m` directly to caller tape `target` with
capability weakening `hcompat`. Works over any operation basis `B` with step dilation `1`. -/
@[expose] def passthrough {ι_p : Type*} [DecidableEq ι_p] {σ_p : TapeSig ι_p}
    (target : ι_p) (m : TapeMode) (hcompat : m.Le (σ_p target)) (B : Basis) (r_p : ℕ) :
    TapeAdapter σ_p m B r_p where
  target := target
  scratch := ∅
  paramRegs := ∅
  load d a := .op (.load d target a)
  store ht a s :=
    let ⟨hwrite, _, _⟩ := hcompat
    .op (.store target (hwrite ht) a s)
  grow d ht :=
    let ⟨_, hgrow, _⟩ := hcompat
    .grow d target (hgrow ht)
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hcompat
    .op (.shrink target (hshrink ht))
  tapeLen d := .op (.tapeLen d target)
  tapeWidth d := .op (.tapeWidth d target)
  maxSteps := 1
  view x := x.tapes target
  inv _ := True
  owns _ _ := True
  headroom _ _ _ := True
  headroom_mono _ _ := trivial
  headroom_congr _ _ := trivial
  owns_congr _ _ := Iff.rfl
  view_congr _ := by exact passthrough_view_congr
  load_spec _ _ _ _ _ hr hfit := by
    exact .op (Option.bind_eq_some_iff.mpr ⟨_, hr, Data.put_eq_some.mpr ⟨hfit, rfl⟩⟩) eval_set_reg
  store_spec {_ ht _ _ _ _} _ _ _ _ := by
    exact passthrough_store_spec (ht := ht) _
  grow_spec {_ _ ht _} _ _ _ _ := by
    exact passthrough_grow_spec (ht := ht) _
  shrink_spec {_ ht _ _} _ _ := by
    exact passthrough_shrink_spec (ht := ht) _
  tapeLen_spec _ _ _ _ hfit := by exact .op (Data.put_eq_some.mpr ⟨hfit, rfl⟩) eval_set_reg
  tapeWidth_spec _ _ _ := by exact exec_tapeWidth le_rfl

/-- Fixed contiguous slice adapter exposing `[regs base, regs base + regs len)` inside caller tape
`target` with capability mode `m ≤ .readWrite .fixed`; empty slices (`regs len = 0`) are permitted
with arbitrary `regs base`. Accessing an index `a ≥ regs len` branches to `.tapeLen tmp target`
followed by an unconditional out-of-bounds read on `target`, faulting in `stepWith` (one step
earlier at `.tapeLen tmp target` when `¬ Fits w (x.tapes target).frontier`). -/
@[expose] def fixedSlice {ι_p : Type*} [DecidableEq ι_p] {σ_p : TapeSig ι_p} {B : Basis} {r_p : ℕ}
    (target : ι_p) (m : TapeMode) (hm : m.Le (.readWrite .fixed)) (hcompat : m.Le (σ_p target))
    (φ : Basis.additive.Hom B) (base len tmp : Fin r_p) (hbt : base ≠ tmp) (hlt : len ≠ tmp) :
    TapeAdapter σ_p m B r_p where
  target := target
  scratch := {tmp}
  paramRegs := {base, len}
  load d a :=
    .branch (.lt a len)
      (.seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.load d target tmp)))
      (oobFaultCode tmp target)
  store ht a s :=
    let ⟨hwrite, _, _⟩ := hcompat
    .branch (.lt a len)
      (.seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.store target (hwrite ht) tmp s)))
      (oobFaultCode tmp target)
  grow _ ht :=
    let ⟨_, hgrow, _⟩ := hm
    nomatch hgrow ht
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hm
    nomatch hshrink ht
  tapeLen d := .op (.copy d len)
  tapeWidth d := .op (.tapeWidth d target)
  maxSteps := 3
  view x := (x.tapes target).subtape (x.regs base) (x.regs len)
  inv x := x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.tapes target).frontier
  owns regs idx := regs base ≤ idx ∧ idx < regs base + regs len
  headroom w regs _ := regs len = 0 ∨ regs base + regs len ≤ 2 ^ w
  headroom_mono _ h := h
  headroom_congr hr h :=
    hr base (Set.mem_insert base {len}) ▸ hr len (Set.mem_insert_of_mem base rfl) ▸ h
  owns_congr hr _ :=
    hr base (Set.mem_insert base {len}) ▸ hr len (Set.mem_insert_of_mem base rfl) ▸ Iff.rfl
  view_congr := by exact fixedSlice_view_congr
  load_spec _ _ _ := by exact fixedSlice_load_spec φ
  store_spec {_ ht _ _ _ _} _ := by exact fixedSlice_store_spec φ hbt hlt (ht := ht) _
  grow_spec {_ _ ht} :=
    let ⟨_, hgrow, _⟩ := hm
    nomatch hgrow ht
  shrink_spec {_ ht} :=
    let ⟨_, _, hshrink⟩ := hm
    nomatch hshrink ht
  tapeLen_spec _ _ _ _ _ := by
    exact (CodeExecPeak.op rfl eval_set_reg).mono (fun _ _ h => h) (by decide)
  tapeWidth_spec _ _ _ := by exact exec_tapeWidth (by decide)

/-- Resizable tail slice adapter exposing `[regs base, frontier)` inside caller tape `target` under
capability weakening `hcompat`. On `shrink`, the adapter reads `frontier` with `.tapeLen tmp target`
and checks `regs base < frontier`, executing an unconditional out-of-bounds read on `target` if the
tail is empty (or faulting earlier at `.tapeLen tmp target` when
`¬ Fits w (x.tapes target).frontier`). -/
@[expose] def tailSlice {ι_p : Type*} [DecidableEq ι_p] {σ_p : TapeSig ι_p} {B : Basis} {r_p : ℕ}
    (target : ι_p) (m : TapeMode) (hcompat : m.Le (σ_p target)) (φ : Basis.additive.Hom B)
    (base tmp : Fin r_p) (hbt : base ≠ tmp) : TapeAdapter σ_p m B r_p where
  target := target
  scratch := {tmp}
  paramRegs := {base}
  load d a :=
    .seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.load d target tmp))
  store ht a s :=
    let ⟨hwrite, _, _⟩ := hcompat
    .seq (.op (mapAddBinOp φ .add tmp base a)) (.op (.store target (hwrite ht) tmp s))
  grow d ht :=
    let ⟨_, hgrow, _⟩ := hcompat
    .seq (.grow d target (hgrow ht)) (.op (mapAddBinOp φ .sub d d base))
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hcompat
    .seq (.op (.tapeLen tmp target))
      (.branch (.lt base tmp) (.op (.shrink target (hshrink ht))) (.op (.load tmp target tmp)))
  tapeLen d :=
    .seq (.op (.tapeLen d target)) (.op (mapAddBinOp φ .sub d d base))
  tapeWidth d := .op (.tapeWidth d target)
  maxSteps := 3
  view x := (x.tapes target).subtape (x.regs base) ((x.tapes target).frontier - x.regs base)
  inv x := x.regs base ≤ (x.tapes target).frontier
  owns regs idx := regs base ≤ idx
  headroom w regs pk := Fits w (regs base + pk)
  headroom_mono hab hb := hb.of_le (Nat.add_le_add_left hab _)
  headroom_congr hr h := hr base rfl ▸ h
  owns_congr hr _ := hr base rfl ▸ Iff.rfl
  view_congr := by exact tailSlice_view_congr
  load_spec _ _ _ := by exact tailSlice_load_spec φ
  store_spec {_ ht _ _ _ _} _ := by exact tailSlice_store_spec φ hbt (ht := ht) _
  grow_spec {_ _ ht _} _ hd_p hinv hh _ := by exact tailSlice_grow_spec φ (ht := ht) _ hd_p hinv hh
  shrink_spec {_ ht _ _} := by exact tailSlice_shrink_spec hbt (ht := ht) _
  tapeLen_spec _ hd_p hinv hh _ := by exact tailSlice_tapeLen_spec φ hd_p hinv hh
  tapeWidth_spec _ _ _ := by exact exec_tapeWidth (by decide)

end TapeAdapter

/-! ## Slice fault lemmas -/

/-- Loading through `TapeAdapter.fixedSlice` at an index `x.regs a ≥ x.regs len` transitions to
`.fault` in `stepWith` within at most three steps. -/
theorem fixedSlice_load_oob {ι_p : Type*} [DecidableEq ι_p] {σ_p : TapeSig ι_p} {B : Basis}
    {r_p w pc : ℕ} {target : ι_p} {m : TapeMode} (hm : m.Le (.readWrite .fixed))
    (hcompat : m.Le (σ_p target)) (φ : Basis.additive.Hom B)
    {base len tmp d a : Fin r_p} (hbt : base ≠ tmp) (hlt : len ≠ tmp)
    (fill : ι_p → ℕ) {caller : Program σ_p B r_p} {x : Data ι_p r_p}
    (hc : Cslib.Program.Contains caller pc
      (((TapeAdapter.fixedSlice target m hm hcompat φ base len tmp hbt hlt).load d a).assemble pc))
    (hoob : x.regs len ≤ x.regs a) :
    stepWith w fill caller ⟨pc, x⟩ = .next ⟨pc + 1, x⟩ ∧
      (stepWith w fill caller ⟨pc + 1, x⟩ = .fault ∨
        (stepWith w fill caller ⟨pc + 1, x⟩ = .next ⟨pc + 2, x.set tmp (x.tapes target).frontier⟩ ∧
          stepWith w fill caller ⟨pc + 2, x.set tmp (x.tapes target).frontier⟩ = .fault)) := by
  dsimp only [TapeAdapter.fixedSlice, Code.assemble, Cslib.Program.Code.assemble, flatMachine,
    Atom.toInstr, Cslib.Program.Code.size, List.cons_append, List.nil_append] at hc
  have h0 : caller[pc]? = some (.branch (.lt a len) (pc + 4)) := hc.head
  have h1 : caller[pc + 1]? = some (.op (.tapeLen tmp target)) := hc.cons_tail.head
  have h2 : caller[pc + 2]? = some (.op (.load tmp target tmp)) := hc.cons_tail.cons_tail.head
  refine ⟨by simp [stepWith, h0, Nat.not_lt.mpr hoob], ?_⟩
  by_cases hfit : Fits w (x.tapes target).frontier
  · exact Or.inr ⟨by simp [stepWith, h1, Op.eval, Data.put, hfit],
      by simp [stepWith, h2, Op.eval, Data.set, WordTape.read?]⟩
  · exact Or.inl (by simp [stepWith, h1, Op.eval, Data.put, hfit])

/-- Shrinking through `TapeAdapter.tailSlice` when `(x.tapes target).frontier ≤ x.regs base`
transitions to `.fault` in `stepWith` within at most three steps, preventing underflow into caller
cells below `regs base`. -/
theorem tailSlice_shrink_underflow {ι_p : Type*} [DecidableEq ι_p] {σ_p : TapeSig ι_p} {B : Basis}
    {r_p w pc : ℕ} {target : ι_p} {m : TapeMode} (hcompat : m.Le (σ_p target))
    (ht : m.canShrink = true) (φ : Basis.additive.Hom B)
    {base tmp : Fin r_p} (hbt : base ≠ tmp)
    (fill : ι_p → ℕ) {caller : Program σ_p B r_p} {x : Data ι_p r_p}
    (hc : Cslib.Program.Contains caller pc
      (((TapeAdapter.tailSlice target m hcompat φ base tmp hbt).shrink ht).assemble pc))
    (hfront : (x.tapes target).frontier ≤ x.regs base) :
    stepWith w fill caller ⟨pc, x⟩ = .fault ∨
    (stepWith w fill caller ⟨pc, x⟩ = .next ⟨pc + 1, x.set tmp (x.tapes target).frontier⟩ ∧
      stepWith w fill caller ⟨pc + 1, x.set tmp (x.tapes target).frontier⟩ =
        .next ⟨pc + 2, x.set tmp (x.tapes target).frontier⟩ ∧
      stepWith w fill caller ⟨pc + 2, x.set tmp (x.tapes target).frontier⟩ = .fault) := by
  dsimp only [TapeAdapter.tailSlice, Code.assemble, Cslib.Program.Code.assemble, flatMachine,
    Atom.toInstr, Cslib.Program.Code.size, List.cons_append, List.nil_append] at hc
  have h0 : caller[pc]? = some (.op (.tapeLen tmp target)) := hc.head
  have h1 : caller[pc + 1]? = some (.branch (.lt base tmp) (pc + 4)) := hc.cons_tail.head
  have h2 : caller[pc + 2]? = some (.op (.load tmp target tmp)) := hc.cons_tail.cons_tail.head
  by_cases hfit : Fits w (x.tapes target).frontier
  · have hnot : ¬ (x.set tmp (x.tapes target).frontier).regs base <
        (x.set tmp (x.tapes target).frontier).regs tmp := by
      simp [Data.set, Function.update_of_ne hbt, hfront]
    exact Or.inr ⟨by simp [stepWith, h0, Op.eval, Data.put, hfit],
      by simp [stepWith, h1, hnot],
      by simp [stepWith, h2, Op.eval, Data.set, WordTape.read?]⟩
  · exact Or.inl (by simp [stepWith, h0, Op.eval, Data.put, hfit])

end Cslib.WordRAM.Tape

end
