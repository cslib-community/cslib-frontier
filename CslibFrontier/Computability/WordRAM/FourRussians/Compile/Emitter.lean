/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Table
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Width

/-!
# Prefix Indexing, Certified Table Banks, and Lookup Emitters

Defines `prefixIndex`, certified multi-table storage banks (`TableBank`), and table-lookup
code emitters (`LookupEmitter`), together with the computable `StorageBackend.wordAligned` and
existential `StorageBackend.exists_lookupEmitter` witnesses.

## Main definitions

* `Cslib.WordRAM.FourRussians.prefixIndex`: `2 ^ k + x` prefix-sentinel encoding into
  `[1, 2 ^ (k + 1))`.
* `Cslib.WordRAM.FourRussians.TableBank`, `Cslib.WordRAM.FourRussians.TableBank.Ok`,
  `Cslib.WordRAM.FourRussians.TableBank.Rep`, `Cslib.WordRAM.FourRussians.TableBank.region`,
  `Cslib.WordRAM.FourRussians.TableBank.env`: multi-table storage bank and invariants.
* `Cslib.WordRAM.FourRussians.LookupEmitter`,
  `Cslib.WordRAM.FourRussians.StorageBackend.wordAligned`,
  `Cslib.WordRAM.FourRussians.LookupEmitter.wordAligned`: lookup code emitter interface and
  word-aligned backend witness.

## Main results

* `Cslib.WordRAM.FourRussians.StorageBackend.exists_lookupEmitter`: every `StorageBackend` admits a
  `LookupEmitter`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure

/-! ## §1. `prefixIndex` -/

/-- Prefix-sentinel index `2 ^ k + x` mapping `(k, x)` for `x < 2 ^ k` into `[1, 2 ^ (k + 1))`. -/
@[expose] def prefixIndex (k x : ℕ) : ℕ := 2 ^ k + x

/-- For `k ≤ kMax` and `x < 2 ^ k`, `prefixIndex k x` lies strictly below `2 ^ (kMax + 1)`. -/
theorem prefixIndex_lt {k x kMax : ℕ} (hk : k ≤ kMax) (hx : x < 2 ^ k) :
    prefixIndex k x < 2 ^ (kMax + 1) := by
  have h1 : prefixIndex k x < 2 ^ (k + 1) := by
    unfold prefixIndex
    rw [pow_succ']
    omega
  exact h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hk 1))

/-! ## §2. `TableBank`, `LookupEmitter`, & Word-Aligned Backend -/

/-- Collection of `q` precomputed lookup tables stored below `tableEnd`. -/
structure TableBank (S : StorageBackend) (q : ℕ) where
  /-- Physical layout of each sub-table. -/
  layouts : Fin q → TableLayout
  /-- Width cap `kMax` of each sub-table. -/
  caps : Fin q → ℕ
  /-- Semantic `BitOp` implemented by each sub-table. -/
  ops : Fin q → BitOp
  /-- Frontier above all table regions. -/
  tableEnd : ℕ

/-- Structural admissibility of `B : TableBank S q` at word width `w`. -/
@[expose] def TableBank.Ok {S : StorageBackend} {q : ℕ} (B : TableBank S q) (w : ℕ) : Prop :=
  Fits w B.tableEnd ∧
    ∀ i, (B.layouts i).wordWidth = w ∧ (B.layouts i).Ok S.toStorageOps B.tableEnd ∧
      (B.layouts i).numEntries = 2 ^ (B.caps i + 1) ∧ B.caps i + 1 < w

/-- Semantic invariant asserting that `mem` stores every table entry `k ≤ B.caps i`. -/
@[expose] def TableBank.Rep {S : StorageBackend} {q : ℕ}
    (B : TableBank S q) (mem : ℕ → ℕ) : Prop :=
  ∀ i k (x : Fin (2 ^ k)), k ≤ B.caps i →
    S.read (B.layouts i) mem (prefixIndex k x.val) = B.ops i k x

/-- Union of memory addresses occupied by all sub-tables of `B`. -/
@[expose] def TableBank.region {S : StorageBackend} {q : ℕ} (B : TableBank S q) : Set ℕ :=
  ⋃ i, S.toStorageOps.region (B.layouts i)

/-- Flattened read-only environment: `4 * q` layout words followed by `tableEnd`. -/
@[expose] def TableBank.env {S : StorageBackend} {q : ℕ} (B : TableBank S q) :
    Fin (4 * q + 1) → ℕ :=
  Fin.addCases
    (fun u => tableLayoutWords (B.layouts ⟨u.val / 4, Nat.div_lt_of_lt_mul u.isLt⟩)
      ⟨u.val % 4, Nat.mod_lt _ (by omega)⟩)
    (fun _ => B.tableEnd)

theorem TableBank.env_layout {S : StorageBackend} {q : ℕ} (B : TableBank S q)
    (i : Fin q) (j : Fin 4) :
    B.env (Fin.castAdd 1 ⟨4 * i.val + j.val, by omega⟩) =
      tableLayoutWords (B.layouts i) j := by
  have hi := i.isLt
  have hj := j.isLt
  have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
  have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
  simp only [TableBank.env, Fin.addCases_left]
  rw [show (⟨(4 * i.val + j.val) / 4, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin q) = i from
      Fin.ext hdiv,
    show (⟨(4 * i.val + j.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = j from
      Fin.ext hmod]

@[simp] theorem TableBank.env_end {S : StorageBackend} {q : ℕ} (B : TableBank S q) :
    B.env (Fin.natAdd (4 * q) 0) = B.tableEnd := by
  simp [TableBank.env, Fin.addCases_right]

theorem TableBank.env_bounded {S : StorageBackend} {q w : ℕ} {B : TableBank S q}
    (hok : B.Ok w) (u : Fin (4 * q + 1)) : Fits w (B.env u) := by
  refine Fin.addCases (fun v => ?_)
    (fun _ => by simpa [TableBank.env, Fin.addCases_right] using hok.1) u
  simp only [TableBank.env, Fin.addCases_left]
  obtain ⟨hw, ⟨_, heb, hfr⟩, hnum, hcap⟩ := hok.2 ⟨v.val / 4, Nat.div_lt_of_lt_mul v.isLt⟩
  have h4 : ∀ j : Fin 4,
      Fits w (tableLayoutWords (B.layouts ⟨v.val / 4, Nat.div_lt_of_lt_mul v.isLt⟩) j) := by
    intro j
    fin_cases j
    · change Fits w (tableLayoutWords _ 0)
      rw [tableLayoutWords_coord_0]
      exact (Nat.le_trans (Nat.le_add_right _ _) hfr).trans_lt hok.1
    · change Fits w (tableLayoutWords _ 1)
      rw [tableLayoutWords_coord_1, hnum]
      exact Nat.pow_lt_pow_right Nat.one_lt_two hcap
    · change Fits w (tableLayoutWords _ 2)
      rw [tableLayoutWords_coord_2]
      exact (heb.trans hw.le).trans_lt Nat.lt_two_pow_self
    · change Fits w (tableLayoutWords _ 3)
      rw [tableLayoutWords_coord_3, hw]
      exact Nat.lt_two_pow_self
  exact h4 ⟨v.val % 4, Nat.mod_lt _ (by omega)⟩

/-- Computable inline table-lookup code emitter for a `StorageBackend S`. -/
structure LookupEmitter (S : StorageBackend) where
  /-- Number of scratch registers required. -/
  nScr : ℕ
  /-- Upper bound on instructions executed. -/
  cost : ℕ
  /-- Emit lookup code computing `S.read L d.mem (prefixIndex k x)` into `dst`. -/
  emit : ∀ {r : ℕ}, (layout : Fin 4 → Fin r) → (frontier rk rx dst : Fin r) →
    (scr : Fin nScr → Fin r) → Code .standard r
  /-- Emitted lookup code never reads the word width. -/
  not_readsWidth : ∀ {r} lay fr rk rx dst scr, ¬(emit (r := r) lay fr rk rx dst scr).ReadsWidth
  /-- Frontier-bounded execution contract for `emit`. -/
  execBounded : ∀ {r w} (lay : Fin 4 → Fin r) (fr rk rx dst : Fin r) (scr : Fin nScr → Fin r)
    (L : TableLayout) (kMax k : ℕ) (x : Fin (2 ^ k)) (d : Data r),
    Function.Injective scr →
    (∀ j, scr j ≠ fr ∧ scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ lay u) →
    d.Bounded w → d.regs ∘ lay = tableLayoutWords L → L.wordWidth = w →
    L.Ok S.toStorageOps (d.regs fr) → L.numEntries = 2 ^ (kMax + 1) → kMax + 1 < w →
    k ≤ kMax → d.regs rk = k → d.regs rx = x.val →
    ∃ y, ExecBounded w (d.regs fr) (emit lay fr rk rx dst scr) d y cost ∧
      y.mem = d.mem ∧ y.regs dst = S.read L d.mem (prefixIndex k x.val) ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg

/-- 3-instruction prefix index encoder `dst := 2 ^ rk + rx`. -/
private def prefixIndexCode {r : ℕ} (rx rk dst : Fin r) : Code .standard r :=
  .seq (.op (.const dst 1))
    (.seq (.op (Op.bin .shiftLeft dst dst rk)) (.op (Op.bin .add dst dst rx)))

private theorem prefixIndexCode_not_readsWidth {r : ℕ} (rx rk dst : Fin r) :
    ¬(prefixIndexCode rx rk dst).ReadsWidth := by
  intro h
  simp only [prefixIndexCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin] at h
  rcases h with h | h | h <;> cases h

private theorem prefixIndexCode_execBounded {r w L k : ℕ} (rx rk dst : Fin r) (x : Fin (2 ^ k))
    (d : Data r) (hdk : dst ≠ rk) (hdx : dst ≠ rx)
    (hk1 : k + 1 < w) (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    ExecBounded w L (prefixIndexCode rx rk dst) d (d.set dst (prefixIndex k x.val)) 3 := by
  have h1f : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
  have h2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpfx_lt : prefixIndex k x.val < 2 ^ (k + 1) := by
    unfold prefixIndex
    rw [pow_succ']
    omega
  have hpfx : Fits w (prefixIndex k x.val) := hpfx_lt.trans (Nat.pow_lt_pow_right (by omega) hk1)
  have hshl : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have h1 : ExecBounded (B := .standard) w L (.op (.const dst 1)) d (d.set dst 1) 1 :=
    .const h1f
  have h2 : ExecBounded (B := .standard) w L (.op (Op.bin .shiftLeft dst dst rk)) (d.set dst 1)
      ((d.set dst 1).set dst (2 ^ k)) 1 := by
    have hrk' : (d.set dst 1).regs rk = k := by simp [Data.set, hdk.symm, hrk]
    simpa only [BinOp.eval, hrk', Data.set_regs, Function.update_self, hshl] using
      ExecBounded.bin (w := w) (L := L) (f := .shiftLeft) (d := dst)
        (i := dst) (j := rk) (x := d.set dst 1)
        (by simpa only [BinOp.eval, hrk', Data.set_regs, Function.update_self, hshl] using h2k)
  rw [Data.set_set] at h2
  have h3 : ExecBounded (B := .standard) w L (.op (Op.bin .add dst dst rx))
      (d.set dst (2 ^ k)) ((d.set dst (2 ^ k)).set dst (prefixIndex k x.val)) 1 := by
    have hrx' : (d.set dst (2 ^ k)).regs rx = x.val := by simp [Data.set, hdx.symm, hrx]
    simpa only [BinOp.eval, hrx', Data.set_regs, Function.update_self, prefixIndex] using
      ExecBounded.bin (w := w) (L := L) (f := .add) (d := dst) (i := dst) (j := rx)
        (x := d.set dst (2 ^ k))
        (by simpa only [BinOp.eval, hrx', Data.set_regs, Function.update_self, prefixIndex]
          using hpfx)
  rw [Data.set_set] at h3
  exact h1.seq (h2.seq h3)

end Cslib.WordRAM.FourRussians
end

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

private abbrev wordAlignedOps : StorageOps where
  words numEntries _ _ := numEntries
  read L mem i := mem (L.base + i)
  write L mem i v := Function.update mem (L.base + i) v
  lookupCost := 1
  writeCost := 1
  lookupProg := fun (L, i) => Memory.read (L.base + i)
  writeProg := fun ((L, i), v) => Memory.write (L.base + i) v

private theorem wordAligned_addr_lt {L : TableLayout} {fr i : ℕ}
    (hok : L.Ok wordAlignedOps fr) (hi : i < L.numEntries) : L.base + i < fr :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hok.2.2

private theorem wordAligned_realizes_lookup :
    RealizesBounded .exact wordAlignedOps.lookupProg
      (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (L, i) s => L.wordWidth = w ∧ L.Ok wordAlignedOps s.frontier ∧ i < L.numEntries)
      (fun _ _ => 0) := by
  realize
  exact (wordAligned_addr_lt h.2.1 h.2.2).trans (h.1 ▸ hmem.frontier_fits)

private theorem wordAligned_realizes_write :
    RealizesBounded .exact wordAlignedOps.writeProg
      (appendWords (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
        (WordEncoding.encode (α := ℕ))) (WordEncoding.encode (α := Unit))
      (fun w ((L, i), v) s => L.wordWidth = w ∧ L.Ok wordAlignedOps s.frontier ∧
        i < L.numEntries ∧ v < 2 ^ L.entryBits) (fun _ _ => 0) := by
  realize
  exact (wordAligned_addr_lt h.2.1 h.2.2.1).trans (h.1 ▸ hmem.frontier_fits)

public section

/-- Word-aligned backend storing entry `i < L.numEntries` at address `L.base + i` with
`1`-query lookup and write. -/
def StorageBackend.wordAligned : StorageBackend where
  toStorageOps := wordAlignedOps
  read_congr {_ _ _ _} _ hi hmem := hmem _ ⟨Nat.le_add_right _ _, by
    dsimp only [wordAlignedOps]
    omega⟩
  read_write_self {_ _ _ _} _ _ _ _ := Function.update_self ..
  read_write_of_ne {_ _ _ _ _} _ _ _ _ hne := Function.update_of_ne (by omega) ..
  realizes_lookup := wordAligned_realizes_lookup
  triple_lookup {_ _ _} hok hi := Memory.FramedTriple.read (wordAligned_addr_lt hok hi) ⟨rfl, rfl⟩
  realizes_write := wordAligned_realizes_write
  triple_write {L i v s} hok hi hv hwf :=
    let ⟨_, hkw, _⟩ := hok
    have ha := wordAligned_addr_lt hok hi
    have hfit : Fits L.wordWidth v := hv.trans_le (Nat.pow_le_pow_right two_pos hkw)
    Memory.FramedTriple.write ha hfit ⟨Nat.le_add_right _ _, by
      dsimp only [wordAlignedOps]
      omega⟩ ⟨rfl, hwf.step (o := .write (L.base + i) v) ⟨ha, hfit⟩, rfl⟩

/-- `StorageBackend.wordAligned` allocates `numEntries` machine words. -/
@[simp] theorem StorageBackend.wordAligned_words (n k w : ℕ) :
    StorageBackend.wordAligned.words n k w = n := by rfl
/-- `StorageBackend.wordAligned` reads address `L.base + i`. -/
@[simp] theorem StorageBackend.wordAligned_read (L : TableLayout) (mem : ℕ → ℕ) (i : ℕ) :
    StorageBackend.wordAligned.read L mem i = mem (L.base + i) := by rfl
/-- `StorageBackend.wordAligned` writes `v` at address `L.base + i`. -/
@[simp] theorem StorageBackend.wordAligned_write (L : TableLayout) (mem : ℕ → ℕ) (i v : ℕ) :
    StorageBackend.wordAligned.write L mem i v = Function.update mem (L.base + i) v := by rfl
/-- `StorageBackend.wordAligned` performs lookups in `1` memory query. -/
@[simp] theorem StorageBackend.wordAligned_lookupCost :
    StorageBackend.wordAligned.lookupCost = 1 := by rfl
/-- `StorageBackend.wordAligned` performs writes in `1` memory query. -/
@[simp] theorem StorageBackend.wordAligned_writeCost :
    StorageBackend.wordAligned.writeCost = 1 := by rfl
/-- `StorageBackend.wordAligned` executes `writeProg` as `Memory.write (L.base + i) v`. -/
@[simp] theorem StorageBackend.wordAligned_writeProg (L : TableLayout) (i v : ℕ) :
    StorageBackend.wordAligned.writeProg ((L, i), v) = Memory.write (L.base + i) v := by rfl
/-- `TableLayout.Ok` specialized to `StorageBackend.wordAligned`. -/
@[simp] theorem StorageBackend.wordAligned_ok (L : TableLayout) (fr : ℕ) :
    L.Ok StorageBackend.wordAligned.toStorageOps fr ↔
      0 < L.wordWidth ∧ L.entryBits ≤ L.wordWidth ∧ L.base + L.numEntries ≤ fr := by rfl

/-- Every `StorageBackend.wordAligned` write issues at least one memory query. -/
theorem StorageBackend.wordAligned_one_le_writeMem (x : (TableLayout × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (StorageBackend.wordAligned.writeProg x) s := by
  rcases x with ⟨⟨L, i⟩, v⟩
  simp [StorageBackend.wordAligned_writeProg, memoryCost, Memory.write,
    StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift,
    StateTransitionSpec.totalCost_cons, StateTransitionSpec.totalCost_nil, Memory.charge]

end
end Cslib.WordRAM.FourRussians

public section
namespace Cslib.WordRAM.FourRussians
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure

private theorem wordAligned_execBounded {r w : ℕ} (lay : Fin 4 → Fin r)
    (fr rk rx dst : Fin r) (scr : Fin 1 → Fin r) (L : TableLayout) (kMax k : ℕ)
    (x : Fin (2 ^ k)) (d : Data r)
    (hscr : ∀ j, scr j ≠ fr ∧ scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ lay u)
    (hd : d.Bounded w) (hlay : d.regs ∘ lay = tableLayoutWords L)
    (hok : L.Ok StorageBackend.wordAligned.toStorageOps (d.regs fr))
    (hnum : L.numEntries = 2 ^ (kMax + 1)) (hk1w : kMax + 1 < w) (hk : k ≤ kMax)
    (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    ∃ y, ExecBounded w (d.regs fr)
        (.seq (prefixIndexCode rx rk (scr 0))
          (.seq (.op (Op.bin .add (scr 0) (lay 0) (scr 0))) (.op (.load dst (scr 0)))))
        d y 5 ∧
      y.mem = d.mem ∧
      y.regs dst = StorageBackend.wordAligned.read L d.mem (prefixIndex k x.val) ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  let s := scr 0
  obtain ⟨_, hsrk, hsrx, _, hslay⟩ := hscr 0
  have hk1 : k + 1 < w := by omega
  have h1 := prefixIndexCode_execBounded (w := w) (L := d.regs fr) (k := k)
    rx rk s x d hsrk hsrx hk1 hrk hrx
  set d₁ := d.set s (prefixIndex k x.val)
  have hlt_num : prefixIndex k x.val < L.numEntries := by
    rw [hnum]
    exact prefixIndex_lt hk x.isLt
  have hok' := (StorageBackend.wordAligned_ok L (d.regs fr)).mp hok
  have hl0 : d₁.regs (lay 0) = L.base := by
    rw [Data.set_regs, Function.update_of_ne (hslay 0).symm]
    exact (congrFun hlay 0).trans (tableLayoutWords_coord_0 L)
  have haddr_lt : L.base + prefixIndex k x.val < d.regs fr :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt_num L.base) hok'.2.2
  have haddr_fit : Fits w (L.base + prefixIndex k x.val) := haddr_lt.trans (hd.1 fr)
  have hs1 : d₁.regs s = prefixIndex k x.val := by simp [d₁, Data.set]
  set d₂ := d₁.set s (L.base + prefixIndex k x.val)
  have h2 : ExecBounded (B := .standard) w (d.regs fr) (.op (Op.bin .add s (lay 0) s))
      d₁ d₂ 1 := by
    simpa [d₂, BinOp.eval, hs1, hl0] using ExecBounded.bin (w := w) (L := d.regs fr) (f := .add)
      (d := s) (i := lay 0) (j := s) (x := d₁) (by simpa [BinOp.eval, hs1, hl0] using haddr_fit)
  have hload_lt : d₂.regs s < d.regs fr := by simpa [d₂, Data.set] using haddr_lt
  have h3 : ExecBounded (B := .standard) w (d.regs fr) (.op (.load dst s))
      d₂ (d₂.set dst (d₂.mem (d₂.regs s))) 1 :=
    ExecBounded.load (B := .standard) (w := w) (L := d.regs fr) (d := dst) (a := s) hload_lt
  refine ⟨d₂.set dst (d₂.mem (d₂.regs s)), h1.seq (h2.seq h3), rfl, ?_, ?_⟩
  · simp [d₂, d₁, Data.set, StorageBackend.wordAligned_read]
  · intro reg hdst hreg
    have hsr : s ≠ reg := fun h => hreg 0 h
    simp [d₂, d₁, Data.set, hdst, hsr.symm]

/-- Computable 5-instruction, 1-scratch lookup emitter for `StorageBackend.wordAligned`. -/
def LookupEmitter.wordAligned : LookupEmitter StorageBackend.wordAligned where
  nScr := 1
  cost := 5
  emit lay _ rk rx dst scr :=
    let s := scr 0
    .seq (prefixIndexCode rx rk s)
      (.seq (.op (Op.bin .add s (lay 0) s)) (.op (.load dst s)))
  not_readsWidth _ _ rk rx _ scr h := by
    rcases h with h | h | h
    · exact prefixIndexCode_not_readsWidth rx rk (scr 0) h
    · cases h
    · cases h
  execBounded {r w} lay fr rk rx dst scr L kMax k x d _ hscr hd hlay _ hok hnum hcap hk hrk
      hrx := by
    exact wordAligned_execBounded lay fr rk rx dst scr L kMax k x d hscr hd hlay hok hnum hcap
      hk hrk hrx

/-- `LookupEmitter.wordAligned` uses one scratch register. -/
@[simp] theorem LookupEmitter.wordAligned_nScr : LookupEmitter.wordAligned.nScr = 1 := by
  unfold LookupEmitter.wordAligned
  rfl

/-- `LookupEmitter.wordAligned` executes in at most `5` steps. -/
@[simp] theorem LookupEmitter.wordAligned_cost : LookupEmitter.wordAligned.cost = 5 := by
  unfold LookupEmitter.wordAligned
  rfl

private theorem emitter_cases_inj {n r : ℕ} {fr : Fin r} {scr : Fin n → Fin r}
    (hscr : Function.Injective scr) (hfr : ∀ j, scr j ≠ fr) :
    Function.Injective (Fin.cases fr scr) :=
  (show (Fin.cases fr scr : Fin (n + 1) → Fin r) = Fin.cons fr scr from funext fun _ => rfl) ▸
    Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hfr j hj, hscr⟩

private theorem emitter_append_src {r n : ℕ} {fr : Fin r} {scr : Fin (5 + (1 + n + 1)) → Fin r}
    {lay : Fin 4 → Fin r} {d d₁ d₂ : Data r} {L : TableLayout} {k : ℕ} {x : Fin (2 ^ k)}
    (hscr : Function.Injective scr) (hlay : d.regs ∘ lay = tableLayoutWords L)
    (h1_lay : ∀ u : Fin 4, d₁.regs (scr ⟨u.val, by omega⟩) = d.regs (lay u))
    (hd₂ : d₂ = d₁.set (scr 4) (prefixIndex k x.val)) :
    (d₂.comap (Fin.cases fr scr)).regs ∘ (fun m : Fin 5 => (Fin.castAdd (1 + n + 1) m).succ) =
      appendWords tableLayoutWords WordEncoding.encode (L, prefixIndex k x.val) := by
  have h4 : (4 : Fin (5 + (1 + n + 1))).val = 4 :=
    Nat.mod_eq_of_lt (by omega : 4 < 5 + (1 + n + 1))
  refine funext (Fin.addCases (m := 4) (n := 1) (fun u => ?_) (fun u => ?_))
  · have hne : scr ⟨u.val, by omega⟩ ≠ scr 4 :=
      hscr.ne (Fin.ne_of_val_ne (h4.symm ▸ u.isLt.ne))
    simp only [Function.comp_def, Data.comap, Fin.cases_succ, hd₂, Data.set_regs,
      show Fin.castAdd (1 + n + 1) (Fin.castAdd 1 u) = ⟨u.val, by omega⟩ from rfl,
      Function.update_of_ne hne, h1_lay u, appendWords, Function.Embedding.trans_apply,
      Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Fin.appendEquiv, Equiv.coe_fn_mk,
      Prod.map_apply, WordEncoding.width, Fin.append_left]
    exact congrFun hlay u
  · fin_cases u
    have h4' : Fin.castAdd (1 + n + 1) (Fin.natAdd 4 (0 : Fin 1)) = (4 : Fin (5 + (1 + n + 1))) :=
      Fin.ext h4.symm
    simp only [Function.comp_def, Data.comap, Fin.cases_succ, hd₂, Data.set_regs, appendWords,
      Function.Embedding.trans_apply, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
      Fin.appendEquiv, Equiv.coe_fn_mk, Prod.map_apply, Equiv.funUnique_symm_apply,
      WordEncoding.encode, Fin.append_right]
    rw [show (Fin.natAdd 4 (⟨0, Nat.zero_lt_one⟩ : Fin 1)) = Fin.natAdd 4 (0 : Fin 1) from rfl,
      h4', Function.update_self]
    rfl

private theorem emitter_post_step {r n val : ℕ} {fr dst : Fin r}
    {scr : Fin (5 + (1 + n + 1)) → Fin r} {d d₂ : Data r} {y₃ : Data ((5 + (1 + n + 1)) + 1)}
    (hmap_inj : Function.Injective (Fin.cases fr scr))
    (hpres₂ : ∀ reg, (∀ u : Fin 4, scr ⟨u.val, by omega⟩ ≠ reg) → scr 4 ≠ reg →
      d₂.regs reg = d.regs reg)
    (hy₃_fr : y₃.regs 0 = d.regs fr) (hscr5_val : y₃.regs ⟨6, by omega⟩ = val) :
    let y := (y₃.extend (Fin.cases fr scr) d₂).set dst
      ((y₃.extend (Fin.cases fr scr) d₂).regs (scr 5))
    y.regs dst = val ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro y
  have hscr5 : Fin.cases fr scr ⟨6, by omega⟩ = scr 5 :=
    congrArg scr (Fin.ext (Nat.mod_eq_of_lt (by omega : 5 < 5 + (1 + n + 1))).symm)
  refine ⟨?_, fun reg hdst hscr_ne => ?_⟩
  · rw [Data.set_regs, Function.update_self, ← hscr5,
      Data.extend_regs_of_eq hmap_inj _ _ _ _ rfl, hscr5_val]
  · dsimp only [y, Data.set_regs]
    rw [Function.update_of_ne hdst]
    by_cases hrf : reg = fr
    · subst hrf
      exact (Data.extend_regs_of_eq hmap_inj y₃ d₂ 0 reg rfl).trans hy₃_fr
    · rw [Data.extend_regs_of_notMem _ _ fun ⟨k', hk'⟩ =>
          Fin.cases (motive := fun k' => Fin.cases fr scr k' = reg → False)
            (fun h => hrf h.symm) (fun j h => hscr_ne j (by simpa using h)) k' hk']
      exact hpres₂ reg (fun u => hscr_ne _) (hscr_ne 4)

private theorem emitter_emitR_disj (n : ℕ) :
    let fr₀ : Fin ((5 + (1 + n + 1)) + 1) := 0
    let src₀ : Fin 5 → Fin ((5 + (1 + n + 1)) + 1) := fun k => (Fin.castAdd (1 + n + 1) k).succ
    let tmp₀ : Fin (1 + n + 1) → Fin ((5 + (1 + n + 1)) + 1) := fun j => (Fin.natAdd 5 j).succ
    Function.Injective tmp₀ ∧ (∀ i j, src₀ i ≠ tmp₀ j) ∧
      (∀ j, tmp₀ j ≠ fr₀) ∧ (∀ i, src₀ i ≠ fr₀) :=
  ⟨fun _ _ h => Fin.natAdd_injective _ _ (Fin.succ_inj.mp h),
   fun i j h => Fin.castAdd_ne_natAdd i j (Fin.succ_inj.mp h),
   fun _ => Fin.succ_ne_zero _, fun _ => Fin.succ_ne_zero _⟩

private theorem exists_lookupEmitter_exec {S : StorageBackend} {n C : ℕ}
    (emitR : ∀ {r : ℕ}, Fin r → (Fin 5 → Fin r) → (Fin (1 + n + 1) → Fin r) →
      Code .standard r)
    (hrun₀ : Realizes.SpecBounded .standard S.lookupProg
      (appendWords tableLayoutWords (WordEncoding.encode (α := ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, i) s => L.wordWidth = w ∧ L.Ok S.toStorageOps s.frontier ∧ i < L.numEntries)
      (fun _ _ => 0) n C emitR)
    {r w : ℕ} (lay : Fin 4 → Fin r) (fr rk rx dst : Fin r) (scr : Fin (5 + (1 + n + 1)) → Fin r)
    (L : TableLayout) (kMax k : ℕ) (x : Fin (2 ^ k)) (d : Data r)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ fr ∧ scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ lay u)
    (hd : d.Bounded w) (hlay : d.regs ∘ lay = tableLayoutWords L) (hw : L.wordWidth = w)
    (hok : L.Ok S.toStorageOps (d.regs fr)) (hnum : L.numEntries = 2 ^ (kMax + 1))
    (hcap : kMax + 1 < w) (hk : k ≤ kMax) (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    let lay' : Fin 4 → Fin r := fun u => scr ⟨u.val, by omega⟩
    let fr₀ : Fin ((5 + (1 + n + 1)) + 1) := 0
    let src₀ : Fin 5 → Fin ((5 + (1 + n + 1)) + 1) := fun k => (Fin.castAdd (1 + n + 1) k).succ
    let tmp₀ : Fin (1 + n + 1) → Fin ((5 + (1 + n + 1)) + 1) := fun j => (Fin.natAdd 5 j).succ
    ∃ y, ExecBounded w (d.regs fr) (.seq (copyBank lay lay' (scr 0))
        (.seq (prefixIndexCode rx rk (scr 4))
          (.seq ((emitR fr₀ src₀ tmp₀).rename (Fin.cases fr scr)) (.op (.copy dst (scr 5))))))
        d y (9 + C * (S.lookupCost + 1)) ∧
      y.mem = d.mem ∧ y.regs dst = S.read L d.mem (prefixIndex k x.val) ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro lay' fr₀ src₀ tmp₀
  obtain ⟨hd1, hd2, hd3, hd4⟩ := emitter_emitR_disj n
  have hmap_inj := emitter_cases_inj hscr fun j => (hdis j).1
  obtain ⟨d₁, hcpW, hm1, h1_lay, h1_pres⟩ := copyBank_exec lay lay' (scr 0)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val (hscr h)))
    (fun a b => ((hdis ⟨b.val, by omega⟩).2.2.2.2 a).symm) w d
  have hcp :=
    ExecBounded.of_execWithin_regOnly (L := d.regs fr) (copyBank_isRegOnlyCode _ _ _) hcpW
  have hpi := prefixIndexCode_execBounded (L := d.regs fr) rx rk (scr 4) x d₁ (hdis 4).2.1
    (hdis 4).2.2.1 (lt_of_le_of_lt (Nat.succ_le_succ hk) hcap)
    (by rw [h1_pres rk fun u => (hdis ⟨u.val, by omega⟩).2.1, hrk])
    (by rw [h1_pres rx fun u => (hdis ⟨u.val, by omega⟩).2.2.1, hrx])
  let d₂ := d₁.set (scr 4) (prefixIndex k x.val)
  have hpres₂ : ∀ reg, (∀ u : Fin 4, lay' u ≠ reg) → scr 4 ≠ reg → d₂.regs reg = d.regs reg :=
    fun reg hnl hni => by rw [Data.set_regs, Function.update_of_ne hni.symm, h1_pres reg hnl]
  have hfr₂ : d₂.regs fr = d.regs fr :=
    hpres₂ fr (fun u => (hdis ⟨u.val, by omega⟩).1) (hdis 4).1
  have hpfx_num := (prefixIndex_lt hk x.isLt).trans_eq hnum.symm
  have hms : memoryState fr₀ (d₂.comap (Fin.cases fr scr)) = memoryState fr d₂ := rfl
  have hfr_comap : (d₂.comap (Fin.cases fr scr)).regs fr₀ = d.regs fr := hfr₂
  have htr := hw ▸ S.triple_lookup (s := memoryState fr₀ (d₂.comap (Fin.cases fr scr)))
    (by simpa only [memoryState, hfr_comap] using hok) hpfx_num
  obtain ⟨hvh, _, hcs⟩ := Memory.triple_iff.mp htr
  obtain ⟨y₃, hy₃, hst₃, hout₃, _⟩ := (hrun₀ fr₀ src₀ tmp₀ hd1 hd2 hd3 hd4).2
    w (L, prefixIndex k x.val) (d₂.comap (Fin.cases fr scr))
    (((hcp.seq hpi).bounded hd).comap (Fin.cases fr scr))
    (emitter_append_src hscr hlay h1_lay rfl)
    ⟨hw, by simpa only [memoryState, hfr_comap] using hok, hpfx_num⟩ hvh
  have hy₃_fr : y₃.regs fr₀ = d.regs fr :=
    (congrArg Memory.State.frontier (hst₃.trans hcs.2.2)).trans hfr_comap
  have hout0 : y₃.regs ⟨6, by omega⟩ = S.read L d.mem (prefixIndex k x.val) := by
    have ho := hout₃ 0
    rw [hcs.2.1] at ho
    rw [show (tmp₀ (Fin.castAdd (n + 1) 0) : Fin ((5 + (1 + n + 1)) + 1)) = ⟨6, by omega⟩ from
      Fin.ext (by simp [tmp₀])] at ho
    simpa [WordEncoding.encode, hms, memoryState, d₂, Data.set, hm1] using ho
  obtain ⟨hy_dst, hy_pres⟩ := emitter_post_step (dst := dst) hmap_inj hpres₂ hy₃_fr hout0
  exact ⟨(y₃.extend (Fin.cases fr scr) d₂).set dst ((y₃.extend (Fin.cases fr scr) d₂).regs (scr 5)),
    (hcp.seq (hpi.seq ((hy₃_fr ▸ ExecBounded.rename hmap_inj hy₃).seq ExecBounded.copy))).mono
      (by nlinarith only [memoryCost_eq_totalCost w _ _ ▸ htr.cost_le]),
    by simpa [hms, memoryState, Data.extend, d₂, Data.set, hm1] using
      congrArg Memory.State.mem (hst₃.trans hcs.2.2), hy_dst, hy_pres⟩

/-- Every `StorageBackend` admits a `LookupEmitter` (derived from `S.realizes_lookup`). -/
theorem StorageBackend.exists_lookupEmitter (S : StorageBackend) :
    Nonempty (LookupEmitter S) := by
  obtain ⟨n, C, emitR, hrun₀⟩ := S.realizes_lookup.mapSimulates .exactStandard
  let fr₀ : Fin ((5 + (1 + n + 1)) + 1) := 0
  let src₀ : Fin 5 → Fin ((5 + (1 + n + 1)) + 1) := fun k => (Fin.castAdd (1 + n + 1) k).succ
  let tmp₀ : Fin (1 + n + 1) → Fin ((5 + (1 + n + 1)) + 1) := fun j => (Fin.natAdd 5 j).succ
  obtain ⟨hd1, hd2, hd3, hd4⟩ := emitter_emitR_disj n
  have hnw₀ : ¬(emitR fr₀ src₀ tmp₀).ReadsWidth := (hrun₀ fr₀ src₀ tmp₀ hd1 hd2 hd3 hd4).1
  refine ⟨⟨5 + (1 + n + 1), 9 + C * (S.lookupCost + 1), fun lay fr rk rx dst scr =>
    .seq (copyBank lay (fun u => scr ⟨u.val, by omega⟩) (scr 0))
      (.seq (prefixIndexCode rx rk (scr 4))
        (.seq ((emitR fr₀ src₀ tmp₀).rename (Fin.cases fr scr)) (.op (.copy dst (scr 5))))),
    fun lay fr rk rx dst scr => not_or.mpr ⟨copyBank_not_readsWidth _ _ _,
      not_or.mpr ⟨prefixIndexCode_not_readsWidth rx rk (scr 4),
        not_or.mpr ⟨mt (Code.readsWidth_rename _ _).mp hnw₀, id⟩⟩⟩,
    exists_lookupEmitter_exec emitR hrun₀⟩⟩

end Cslib.WordRAM.FourRussians
