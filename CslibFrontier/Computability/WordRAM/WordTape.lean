/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs

/-!
# Random-access word tapes and capability modes

Each *tape* (`Cslib.WordRAM.WordTape`) is a zero-indexed, random-access array of unsigned
fixed-width natural-number cells, not a sequential tape with a moving head. The name follows the
analogy with multi-tape Turing machines, where an algorithm holds several separate storage banks
with distinct access permissions.

`Cslib.WordRAM.WordTape` is standalone storage decoupled from CPU parameters (register counts,
operation bases, and machine word widths) and completely independent of
`Cslib.DataStructure.StateTransitionSpec`. In particular, a tape's allocated length `frontier` is
not capped by `2 ^ width`. Narrow cell banks such as single-bit arrays can exceed `2 ^ width`
cells when indexed by a wider address register.

This module is original infrastructure for tracking issue `#13293`, consumed by the planned
`CslibFrontier/Computability/WordRAM/Tape/` modules. It does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.ResizeMode`: resize policy for writable tapes (`fixed` or `full`).
* `Cslib.WordRAM.TapeMode`: tape capability combining read-only access with writable resize modes.
* `Cslib.WordRAM.TapeMode.canWrite`, `Cslib.WordRAM.TapeMode.canGrow`,
  `Cslib.WordRAM.TapeMode.canShrink`: boolean capability predicates gating tape operations.
* `Cslib.WordRAM.TapeMode.Le`: pointwise implication ordering on tape capabilities.
* `Cslib.WordRAM.WordTape`: zero-indexed word array recording cell bit-width, allocated frontier,
  and backing map.
* `Cslib.WordRAM.WordTape.Bounded`: invariant that every live cell fits in `width` bits and every
  cell at or above `frontier` is zero, with no upper bound on `frontier`.
* `Cslib.WordRAM.WordTape.empty`, `Cslib.WordRAM.WordTape.ofList`, `Cslib.WordRAM.WordTape.toList`,
  `Cslib.WordRAM.WordTape.bitSpace`: tape constructors, list projection, and allocated bit space.
* `Cslib.WordRAM.WordTape.read?`, `Cslib.WordRAM.WordTape.write?`, `Cslib.WordRAM.WordTape.push?`,
  `Cslib.WordRAM.WordTape.pop?`, `Cslib.WordRAM.WordTape.subtape`: pure bounds- and width-checked
  tape operations and contiguous slice extraction.
* `Cslib.WordRAM.TapeSig`, `Cslib.WordRAM.TapeStore`, `Cslib.WordRAM.TapeStore.Bounded`,
  `Cslib.WordRAM.TapeSig.Le`: indexed families of tape capabilities and tapes.

## Main results

* `Cslib.WordRAM.TapeMode.Le.antisymm`: equal capability predicates identify the `TapeMode`.
* `Cslib.WordRAM.WordTape.ext_of_zero_above`: two tapes zero at and above their frontiers
  that agree on width, frontier, and live cells are equal.
* `Cslib.WordRAM.WordTape.bounded_ofList_iff`, `Cslib.WordRAM.WordTape.toList_ofList`,
  `Cslib.WordRAM.WordTape.ofList_toList`: boundedness characterization for `ofList` and round-trip
  correspondence between `List ℕ` and zero-above-frontier tapes of a given width.
* `Cslib.WordRAM.WordTape.Bounded.write?`, `Cslib.WordRAM.WordTape.Bounded.push?`,
  `Cslib.WordRAM.WordTape.Bounded.pop?`, `Cslib.WordRAM.WordTape.Bounded.subtape`: preservation of
  `WordTape.Bounded` across writes, single-cell pushes, pops, and subtapes.
* `Cslib.WordRAM.WordTape.read?_write?_self`, `Cslib.WordRAM.WordTape.read?_write?_ne`,
  `Cslib.WordRAM.WordTape.read?_push?_lt`, `Cslib.WordRAM.WordTape.read?_push?_self`,
  `Cslib.WordRAM.WordTape.pop?_push?`, `Cslib.WordRAM.WordTape.read?_subtape`: read-after-write,
  read-after-push, push-then-pop cancellation when `mem frontier = 0`, and subtape read agreement.
-/

public section

namespace Cslib.WordRAM

/-! ## Tape capabilities -/

/-- Whether a writable tape keeps a constant allocated frontier or may both grow and shrink.
Expansion-only (`growOnly`) resizing is deferred to a future change. -/
inductive ResizeMode where
  /-- The allocated frontier cannot change. -/
  | fixed
  /-- Cells may be appended at and popped from the allocated frontier. -/
  | full
  deriving DecidableEq, Repr

/-- Access capability of a tape. Pairing `ResizeMode` exclusively with `readWrite` makes a
read-only resizable tape unrepresentable. -/
inductive TapeMode where
  /-- Cells may be read only; writes and frontier changes are disallowed. -/
  | readOnly
  /-- Cells may be read and written, with frontier changes governed by `resize`. -/
  | readWrite (resize : ResizeMode)
  deriving DecidableEq, Repr

namespace TapeMode

/-- Whether mode `m` permits writing to existing allocated cells. -/
@[expose] def canWrite : TapeMode → Bool
  | .readOnly => false
  | .readWrite _ => true

/-- Whether mode `m` permits increasing the allocated frontier. -/
@[expose] def canGrow : TapeMode → Bool
  | .readWrite .full => true
  | _ => false

/-- Whether mode `m` permits decreasing the allocated frontier. -/
@[expose] def canShrink : TapeMode → Bool
  | .readWrite .full => true
  | _ => false

/-- Capability `m₁` is at most capability `m₂` when every operation permitted by `m₁` is also
permitted by `m₂`. -/
@[expose] def Le (m₁ m₂ : TapeMode) : Prop :=
  (m₁.canWrite = true → m₂.canWrite = true) ∧
  (m₁.canGrow = true → m₂.canGrow = true) ∧
  (m₁.canShrink = true → m₂.canShrink = true)

/-- Decidability of `TapeMode.Le`. -/
instance (m₁ m₂ : TapeMode) : Decidable (m₁.Le m₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Capability ordering is reflexive. -/
theorem Le.refl (m : TapeMode) : m.Le m := ⟨id, id, id⟩

/-- Capability ordering is transitive. -/
theorem Le.trans {m₁ m₂ m₃ : TapeMode} (h₁₂ : m₁.Le m₂) (h₂₃ : m₂.Le m₃) : m₁.Le m₃ :=
  ⟨h₂₃.1 ∘ h₁₂.1, h₂₃.2.1 ∘ h₁₂.2.1, h₂₃.2.2 ∘ h₁₂.2.2⟩

/-- Capability ordering is antisymmetric. -/
theorem Le.antisymm {m₁ m₂ : TapeMode} (h₁₂ : m₁.Le m₂) (h₂₁ : m₂.Le m₁) : m₁ = m₂ := by
  rcases m₁ with _ | (_ | _) <;> rcases m₂ with _ | (_ | _) <;>
    simp_all [Le, canWrite, canGrow]

end TapeMode

/-! ## Word tapes -/

/-- A zero-indexed, random-access array of unsigned `width`-bit words with `frontier` allocated
cells backed by `mem`. `frontier` is intentionally unrestricted by `width`. -/
@[ext]
structure WordTape where
  /-- Cell width in bits. -/
  width : ℕ
  /-- Number of allocated cells, occupying indices `0, …, frontier - 1`. -/
  frontier : ℕ
  /-- Zero-indexed cell backing map. -/
  mem : ℕ → ℕ

namespace WordTape

/-- A tape is bounded when every allocated cell holds a `width`-bit word (`Fits t.width`) and
every cell at or above `frontier` is `0`. No upper bound is placed on `frontier`. -/
@[expose] def Bounded (t : WordTape) : Prop :=
  (∀ a < t.frontier, Fits t.width (t.mem a)) ∧ (∀ a, t.frontier ≤ a → t.mem a = 0)

/-- Every cell at or above `t.frontier` in a bounded tape holds `0`. -/
theorem Bounded.zero_above {t : WordTape} (ht : t.Bounded) {a : ℕ} (ha : t.frontier ≤ a) :
    t.mem a = 0 :=
  ht.2 a ha

/-- Every cell of a bounded tape fits in `t.width` bits, including zeroed cells past `frontier`. -/
theorem Bounded.mem_fits {t : WordTape} (ht : t.Bounded) (a : ℕ) : Fits t.width (t.mem a) := by
  by_cases ha : a < t.frontier
  · exact ht.1 a ha
  · rw [ht.2 a (Nat.not_lt.mp ha)]
    exact fits_zero t.width

/-- Two tapes that are zero at and above their frontiers are equal if they agree on width,
frontier, and allocated cell values. -/
theorem ext_of_zero_above {t₁ t₂ : WordTape}
    (h₁ : ∀ a, t₁.frontier ≤ a → t₁.mem a = 0) (h₂ : ∀ a, t₂.frontier ≤ a → t₂.mem a = 0)
    (hw : t₁.width = t₂.width) (hf : t₁.frontier = t₂.frontier)
    (hmem : ∀ a < t₁.frontier, t₁.mem a = t₂.mem a) : t₁ = t₂ := by
  ext a
  · exact hw
  · exact hf
  · by_cases ha : a < t₁.frontier
    · exact hmem a ha
    · have ha' : t₁.frontier ≤ a := Nat.not_lt.mp ha
      rw [h₁ a ha', h₂ a (hf ▸ ha')]

/-! ### Constructors, views, and operations -/

/-- The empty tape of cell width `width`, with frontier `0` and all backing cells zeroed. -/
@[expose] def empty (width : ℕ) : WordTape :=
  ⟨width, 0, fun _ => 0⟩

/-- Build a tape of cell width `width` containing the elements of `xs`, zero-filled beyond
`xs.length`. -/
@[expose] def ofList (width : ℕ) (xs : List ℕ) : WordTape :=
  ⟨width, xs.length, fun a => xs.getD a 0⟩

/-- Read the allocated prefix `0, …, t.frontier - 1` as a list. -/
@[expose] def toList (t : WordTape) : List ℕ :=
  List.ofFn fun i : Fin t.frontier => t.mem i.val

/-- Total allocated storage in bits (`t.frontier * t.width`). -/
@[expose] def bitSpace (t : WordTape) : ℕ :=
  t.frontier * t.width

/-- Read cell `a` if `a < t.frontier`, returning `none` out of bounds. -/
@[expose] def read? (t : WordTape) (a : ℕ) : Option ℕ :=
  if a < t.frontier then some (t.mem a) else none

/-- Write `v` to cell `a` if `a < t.frontier` and `v` fits in `t.width` bits. -/
@[expose] def write? (t : WordTape) (a v : ℕ) : Option WordTape :=
  if a < t.frontier ∧ Fits t.width v then
    some ⟨t.width, t.frontier, Function.update t.mem a v⟩
  else
    none

/-- Append a single cell initialized to `v` at `t.frontier` if `v` fits in `t.width` bits. -/
@[expose] def push? (t : WordTape) (v : ℕ) : Option WordTape :=
  if Fits t.width v then
    some ⟨t.width, t.frontier + 1, Function.update t.mem t.frontier v⟩
  else
    none

/-- Shrink `t.frontier` by `1` when nonempty and clear the released cell to `0`. -/
@[expose] def pop? (t : WordTape) : Option WordTape :=
  if 1 ≤ t.frontier then
    some ⟨t.width, t.frontier - 1, Function.update t.mem (t.frontier - 1) 0⟩
  else
    none

/-- Extract a length-`len` slice of `t` starting at `base`, preserving `t.width` and zeroing cells
at or above `len`. -/
@[expose] def subtape (t : WordTape) (base len : ℕ) : WordTape :=
  ⟨t.width, len, fun i => if i < len then t.mem (base + i) else 0⟩

/-! ### Interface characterizations -/

/-- The empty tape of any width is bounded. -/
@[simp]
theorem bounded_empty (width : ℕ) : (empty width).Bounded :=
  ⟨(fun _ h => nomatch h), fun _ _ => rfl⟩

/-- `ofList width xs` is bounded iff every element of `xs` fits in `width` bits. -/
@[simp]
theorem bounded_ofList_iff {width : ℕ} {xs : List ℕ} :
    (ofList width xs).Bounded ↔ ∀ v ∈ xs, Fits width v := by
  constructor
  · intro h v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    simpa [ofList, List.getElem?_eq_getElem hi] using h.1 i hi
  · refine fun h => ⟨fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [ofList] at ha ⊢
      simpa [List.getElem?_eq_getElem ha] using h xs[a] (List.getElem_mem ha)
    · dsimp only [ofList] at ha ⊢
      simp [List.getElem?_eq_none ha]

/-- The list projection has length `t.frontier`. -/
@[simp]
theorem length_toList (t : WordTape) : t.toList.length = t.frontier :=
  List.length_ofFn

/-- Indexing into `t.toList` returns the corresponding cell of `t.mem`. -/
@[simp]
theorem getElem_toList (t : WordTape) (i : ℕ) (hi : i < t.toList.length) :
    t.toList[i] = t.mem i :=
  List.getElem_ofFn hi

/-- Converting a list to a tape and back yields the original list. -/
@[simp]
theorem toList_ofList (width : ℕ) (xs : List ℕ) : (ofList width xs).toList = xs := by
  apply List.ext_getElem
  · simp [ofList]
  · intro i _ hi
    simp [ofList, hi]

/-- Rebuilding a tape that is zero at and above its frontier from its list projection recovers the
exact tape. -/
theorem ofList_toList {t : WordTape} (hz : ∀ a, t.frontier ≤ a → t.mem a = 0) :
    ofList t.width t.toList = t := by
  refine ext_of_zero_above (fun a ha => ?_) hz rfl (length_toList t) (fun a ha => ?_)
  · dsimp only [ofList] at ha ⊢
    simp [List.getElem?_eq_none ha]
  · dsimp only [ofList] at ha ⊢
    simp [List.getElem?_eq_getElem ha]

/-- `read?` succeeds iff `a` is below `t.frontier`, returning `t.mem a`. -/
theorem read?_eq_some {t : WordTape} {a v : ℕ} :
    t.read? a = some v ↔ a < t.frontier ∧ t.mem a = v := by
  simp [read?]

/-- `write?` succeeds iff `a < t.frontier` and `v` fits in `t.width` bits. -/
theorem write?_eq_some {t t' : WordTape} {a v : ℕ} :
    t.write? a v = some t' ↔
      a < t.frontier ∧ Fits t.width v ∧ ⟨t.width, t.frontier, Function.update t.mem a v⟩ = t' := by
  simp [write?, and_assoc]

/-- `push?` succeeds iff `v` fits in `t.width` bits. -/
theorem push?_eq_some {t t' : WordTape} {v : ℕ} :
    t.push? v = some t' ↔
      Fits t.width v ∧ ⟨t.width, t.frontier + 1, Function.update t.mem t.frontier v⟩ = t' := by
  simp [push?]

/-- `pop?` succeeds iff `t` has at least one allocated cell. -/
theorem pop?_eq_some {t t' : WordTape} :
    t.pop? = some t' ↔
      1 ≤ t.frontier ∧
        ⟨t.width, t.frontier - 1, Function.update t.mem (t.frontier - 1) 0⟩ = t' := by
  simp [pop?]

/-! ### Invariant preservation and read laws -/

/-- Any value returned by `read?` on a bounded tape fits in `t.width` bits. -/
theorem Bounded.read?_fits {t : WordTape} (ht : t.Bounded) {a v : ℕ} (h : t.read? a = some v) :
    Fits t.width v := by
  obtain ⟨ha, rfl⟩ := read?_eq_some.mp h
  exact ht.1 a ha

/-- A successful `write?` preserves `WordTape.Bounded`. -/
theorem Bounded.write? {t t' : WordTape} (ht : t.Bounded) {a v : ℕ} (h : t.write? a v = some t') :
    t'.Bounded := by
  obtain ⟨ha, hv, rfl⟩ := write?_eq_some.mp h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases eq_or_ne b a with rfl | hba
    · simpa using hv
    · simpa [Function.update_of_ne hba] using ht.1 b hb
  · have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha hb)
    simp [Function.update_of_ne hba, ht.2 b hb]

/-- A successful `push?` preserves `WordTape.Bounded`. -/
theorem Bounded.push? {t t' : WordTape} (ht : t.Bounded) {v : ℕ} (h : t.push? v = some t') :
    t'.Bounded := by
  obtain ⟨hv, rfl⟩ := push?_eq_some.mp h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · dsimp only at hb ⊢
    rcases eq_or_ne b t.frontier with rfl | hbf
    · simpa using hv
    · simpa [Function.update_of_ne hbf] using ht.1 b (by omega)
  · dsimp only at hb ⊢
    have hbf : b ≠ t.frontier := by omega
    simp [Function.update_of_ne hbf, ht.2 b (by omega)]

/-- A successful `pop?` preserves `WordTape.Bounded`. -/
theorem Bounded.pop? {t t' : WordTape} (ht : t.Bounded) (h : t.pop? = some t') : t'.Bounded := by
  obtain ⟨hf, rfl⟩ := pop?_eq_some.mp h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · dsimp only at hb ⊢
    have hbf : b ≠ t.frontier - 1 := by omega
    simpa [Function.update_of_ne hbf] using ht.1 b (by omega)
  · dsimp only at hb ⊢
    rcases eq_or_ne b (t.frontier - 1) with rfl | hbf
    · simp
    · simp [Function.update_of_ne hbf, ht.2 b (by omega)]

/-- Extracting any contiguous `subtape` from a bounded tape yields a bounded tape. No upper bound
on `base + len` is required because `Bounded` fixes every cell at or above `t.frontier` to `0`. -/
theorem Bounded.subtape {t : WordTape} (ht : t.Bounded) (base len : ℕ) :
    (t.subtape base len).Bounded := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [WordTape.subtape] at hi ⊢
    simpa [hi] using ht.mem_fits (base + i)
  · dsimp only [WordTape.subtape] at hi ⊢
    simp [Nat.not_lt.mpr hi]

/-- Reading back the cell just written by a successful `write?` yields the written value. -/
theorem read?_write?_self {t t' : WordTape} {a v : ℕ} (h : t.write? a v = some t') :
    t'.read? a = some v := by
  obtain ⟨ha, -, rfl⟩ := write?_eq_some.mp h
  simp [read?, ha]

/-- A successful `write?` at `a` leaves `read?` unchanged at every address `b ≠ a`. -/
theorem read?_write?_ne {t t' : WordTape} {a b v : ℕ} (h : t.write? a v = some t') (hab : b ≠ a) :
    t'.read? b = t.read? b := by
  obtain ⟨-, -, rfl⟩ := write?_eq_some.mp h
  simp [read?, Function.update_of_ne hab]

/-- A successful `push?` preserves `read?` on every previously allocated address. -/
theorem read?_push?_lt {t t' : WordTape} {a v : ℕ} (h : t.push? v = some t')
    (ha : a < t.frontier) : t'.read? a = t.read? a := by
  obtain ⟨-, rfl⟩ := push?_eq_some.mp h
  have hne : a ≠ t.frontier := Nat.ne_of_lt ha
  have ha' : a < t.frontier + 1 := Nat.lt_succ_of_lt ha
  simp [read?, ha, ha', Function.update_of_ne hne]

/-- Reading at the prior frontier after a successful `push? v` yields `some v`. -/
theorem read?_push?_self {t t' : WordTape} {v : ℕ} (h : t.push? v = some t') :
    t'.read? t.frontier = some v := by
  obtain ⟨-, rfl⟩ := push?_eq_some.mp h
  simp [read?]

/-- Pushing a fitting word onto a tape whose cell at `t.frontier` is `0` and immediately popping
returns the original tape. -/
theorem pop?_push? {t : WordTape} (hz : t.mem t.frontier = 0) {v : ℕ} (hv : Fits t.width v) :
    (t.push? v).bind WordTape.pop? = some t := by
  simp only [push?, hv, ↓reduceIte, Option.bind_some, pop?, Nat.le_add_left, Nat.add_sub_cancel,
    Function.update_idem, ← hz, Function.update_eq_self]

/-- Reading an in-range offset `i < len` of `t.subtape base len` agrees with `t.read? (base + i)`
whenever `base + i < t.frontier`. -/
theorem read?_subtape {t : WordTape} {base len i : ℕ} (hi : i < len) (h : base + i < t.frontier) :
    (t.subtape base len).read? i = t.read? (base + i) := by
  simp [read?, subtape, hi, h]

end WordTape

/-! ## Indexed tape signatures and stores -/

/-- Assignment of an access mode to each tape index in `ι`. -/
abbrev TapeSig (ι : Type*) := ι → TapeMode

/-- Indexed family of independent word tapes. -/
abbrev TapeStore (ι : Type*) := ι → WordTape

/-- Every tape in the store satisfies `WordTape.Bounded`. -/
@[expose] def TapeStore.Bounded {ι : Type*} (s : TapeStore ι) : Prop :=
  ∀ i, (s i).Bounded

/-- Pointwise capability inclusion between two tape signatures on the same index type. -/
@[expose] def TapeSig.Le {ι : Type*} (σ₁ σ₂ : TapeSig ι) : Prop :=
  ∀ i, (σ₁ i).Le (σ₂ i)

/-- Pointwise signature ordering is reflexive. -/
theorem TapeSig.Le.refl {ι : Type*} (σ : TapeSig ι) : σ.Le σ :=
  fun i => TapeMode.Le.refl (σ i)

/-- Pointwise signature ordering is transitive. -/
theorem TapeSig.Le.trans {ι : Type*} {σ₁ σ₂ σ₃ : TapeSig ι}
    (h₁₂ : σ₁.Le σ₂) (h₂₃ : σ₂.Le σ₃) : σ₁.Le σ₃ :=
  fun i => (h₁₂ i).trans (h₂₃ i)

end Cslib.WordRAM

end
